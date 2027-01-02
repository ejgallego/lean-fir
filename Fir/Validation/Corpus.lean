module

public import Fir.Validation.Protocol
public import Fir.Validation.Corpus.PreConversion1
public import Fir.Validation.Corpus.PreConversion2
public import Fir.Validation.Corpus.PreConversion3
public import Fir.Validation.Corpus.Conversion
public import Fir.Validation.Corpus.PostConversion1
public import Fir.Validation.Corpus.PostConversion2
public import Fir.Validation.Corpus.PostConversion3
public import Fir.Validation.Corpus.PostConversion4
public import Fir.Validation.Corpus.FixedWidth
public import Fir.Validation.Corpus.ResetReuse
public import Fir.Validation.Corpus.ByteArrayMk
meta import Fir.Validation.Protocol
meta import Fir.Validation.Corpus.PreConversion1
meta import Fir.Validation.Corpus.PreConversion2
meta import Fir.Validation.Corpus.PreConversion3
meta import Fir.Validation.Corpus.Conversion
meta import Fir.Validation.Corpus.PostConversion1
meta import Fir.Validation.Corpus.PostConversion2
meta import Fir.Validation.Corpus.PostConversion3
meta import Fir.Validation.Corpus.PostConversion4
meta import Fir.Validation.Corpus.FixedWidth
meta import Fir.Validation.Corpus.ResetReuse
meta import Fir.Validation.Corpus.ByteArrayMk

public section

namespace Fir.Validation.Corpus

private def preConversionCases : Array Case :=
  preConversionCases1 ++ preConversionCases2 ++ preConversionCases3

private def postConversionCases : Array Case :=
  postConversionCases1 ++ postConversionCases2 ++
  postConversionCases3 ++ postConversionCases4

private partial def datumRequiresBits64 : ValidationDatum → Bool
  | .usize value => value.toNat ≥ (1 <<< 32)
  | .seq values => values.any datumRequiresBits64
  | .ctor _ _ fields => fields.any datumRequiresBits64
  | _ => false

/-- Whether a case's arguments, native result, or explicit target semantics
depend on a 64-bit `USize`/`ISize` word width (`bits64`-only) rather than being
portable across both `bits32` (Wasm32) and `bits64` (x86_64 / `wasm32-lean64`). -/
private def caseRequiresBits64 (validationCase : Case) : Bool :=
  validationCase.tags.contains "semantic-lean64" ||
    validationCase.tags.contains "isize" ||
    validationCase.args.any datumRequiresBits64

private def withWordSizeTags (validationCase : Case) : Case :=
  let extra :=
    if caseRequiresBits64 validationCase then #["bits64", "bits64-only"]
    else #["bits32", "bits64"]
  let tags := extra.foldl (init := validationCase.tags) fun acc tag =>
    if acc.contains tag then acc else acc.push tag
  { validationCase with tags }

private def rawCases : Array Case :=
  preConversionCases ++ signedEntryCases ++ signedResultCases ++
    conversionCases ++ postConversionCases ++ expandResetReuseCases ++
    byteArrayMkCases ++
    int8Cases ++ int16Cases ++ int32Cases ++ int64Cases ++ isizeCases ++
      signedCrossConversionCases

def cases : Array Case :=
  rawCases.map withWordSizeTags

/-- Source-reachable final-impure forms whose execution coverage the corpus must preserve. -/
def requiredFinalExecutedForms : Array String :=
  #["box", "cases", "ctor", "dec", "del", "extern", "fap", "fvar", "inc", "isShared",
    "join", "jump", "lit", "oproj", "oset", "pap", "return", "setTag", "sproj", "sset",
    "unbox", "uproj", "uset"]

/--
Administrative transitions observed in well-typed LCNF emitted by the source
compiler.  `admin:yield-apply` remains a recognized machine transition, but the
compiler normalizes curried applications into arity-respecting calls rather
than emitting the over-application needed to reach it.
-/
def requiredSourceAdministrativeStepKinds : Array String :=
  #["admin:invoke-name", "admin:invoke-value", "admin:yield-bind",
    "admin:yield-cache", "admin:yield-done"]

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "fixed-width-unsigned-external").size == 110

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "usize-external").size == 40

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "fixed-width-unsigned-conversion").size == 55

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "small-word-nat-conversion").size == 15

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "fixed-width-cross-conversion").size == 40

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "fixed-width-signed-external").size == 140

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "fixed-width-signed-conversion").size == 65

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "int8").size == 53

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "int16").size == 53

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "int32").size == 53

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "int64").size == 53

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "isize").size == 53

#guard System.Platform.numBits == 64

#guard cases.all fun validationCase => validationCase.tags.contains "bits64"

#guard cases.all fun validationCase =>
  !(validationCase.tags.contains "bits32" && caseRequiresBits64 validationCase)

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "bits32").size + 129 == cases.size

#guard (cases.filter fun validationCase =>
  validationCase.tags.contains "expand-reset-reuse").size == 4

#guard cases.all fun validationCase => !validationCase.requiredExecutedLcnfForms.isEmpty

#guard cases.all fun validationCase =>
  validationCase.requiredAdministrativeStepKinds.all fun kind =>
    validationCase.requiredAdministrativeStepKinds.foldl
      (fun count candidate => if candidate == kind then count + 1 else count) 0 == 1

#guard cases.all fun validationCase =>
  validationCase.requiredAdministrativeStepKinds.all
    requiredSourceAdministrativeStepKinds.contains

#guard requiredSourceAdministrativeStepKinds.all fun kind =>
  cases.any fun validationCase =>
    validationCase.requiredAdministrativeStepKinds.contains kind

#guard cases.all fun validationCase =>
  validationCase.effectProjections.all fun projection =>
    validationCase.requiredExternals.contains projection.external &&
    validationCase.requiredExecutedExternals.contains projection.external

#guard cases.all fun validationCase =>
  (checkArgumentAliases validationCase.argSchemas validationCase.args
    validationCase.argumentAliases).isOk

#guard cases.all fun validationCase =>
  (checkNestedArgumentAliases validationCase.argSchemas validationCase.args
    validationCase.argumentAliases validationCase.nestedArgumentAliases).isOk

#guard cases.all fun validationCase =>
  match validationCase.requiredExecutedLcnfFormTrace with
  | none => true
  | some trace =>
      validationCase.requiredExecutedLcnfForms.all trace.contains &&
      validationCase.requiredExecutedLcnfFormCounts.all fun requirement =>
        let observed := trace.foldl (init := 0) fun count form =>
          if form == requirement.form then count + 1 else count
        observed == requirement.minimum &&
          requirement.maximum == some observed

#guard cases.all fun validationCase =>
  validationCase.requiredExecutedExternalCounts.all fun requirement =>
    requirement.maximum == some requirement.minimum

#guard cases.all fun validationCase =>
  validationCase.requiredExternals.all fun external =>
    validationCase.requiredExecutedExternalCounts.any fun requirement =>
      requirement.external == external

#guard cases.all fun validationCase =>
  validationCase.requiredExternals.isEmpty ||
    validationCase.requiredExecutedExternalTrace.isSome

#guard cases.all fun validationCase =>
  match validationCase.requiredExecutedExternalTrace with
  | none => true
  | some trace =>
      trace.all validationCase.requiredExecutedExternals.contains &&
      validationCase.requiredExecutedExternals.all trace.contains &&
      validationCase.requiredExecutedExternalCounts.all fun requirement =>
        let observed := trace.foldl (init := 0) fun count external =>
          if external == requirement.external then count + 1 else count
        observed == requirement.minimum &&
          requirement.maximum == some observed

#guard requiredFinalExecutedForms.all fun form =>
  cases.any fun validationCase => validationCase.requiredExecutedLcnfForms.contains form

def findCase? (id : String) : Option Case :=
  cases.find? (·.id == id)

def caseIds : Array String :=
  cases.map (·.id)

def descriptors : Array CaseDescriptor :=
  cases.map Case.descriptor

end Fir.Validation.Corpus
