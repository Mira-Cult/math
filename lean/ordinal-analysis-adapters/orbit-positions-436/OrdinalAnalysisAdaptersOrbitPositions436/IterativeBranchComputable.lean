import OrdinalAnalysisAdaptersOrbitPositions436.IterativeNumericCover
import OrdinalAnalysisAdaptersOrbitPositions436.RawNumericDecode
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

/-- Each limit tag provides a recursive numerical child-tag selector.
Only fixed raw expressions are evaluated here; no recursive source
proof enumerator enters. -/
structure RecursiveTagChildren {I:Index}(C:CoherentTags I):Prop where
  limitComp : ∀ i f,C.kind i=.limit f→Computable f

def encodedInput (p:Nat×Nat):BranchInput:=
  if p.1=0 then .num p.2 else .high (uncode p.2)
def inputNat (p:Nat×Nat):Nat:=if p.1=0 then p.2 else 0
def inputHigh (p:Nat×Nat):Nat:=if p.1=0 then 0 else p.2

theorem inputNatExact (p:Nat×Nat):(encodedInput p).numValue=inputNat p:=by
  by_cases h:p.1=0 <;>simp [encodedInput,inputNat,h,BranchInput.numValue]
theorem inputHighExact (p:Nat×Nat):code (encodedInput p).highValue=inputHigh p:=by
  by_cases h:p.1=0 <;>simp [encodedInput,inputHigh,h,BranchInput.highValue,ParameterFreeReaders.Buchholz.code,code_uncode]

theorem inputNatComp:Computable inputNat:=
  (ifComp (boolEqComp Computable.fst (Computable.const 0)) Computable.snd (Computable.const 0)).of_eq
    (fun p=>by by_cases h:p.1=0 <;>simp [inputNat,h])
theorem inputHighComp:Computable inputHigh:=
  (ifComp (boolEqComp Computable.fst (Computable.const 0)) (Computable.const 0) Computable.snd).of_eq
    (fun p=>by by_cases h:p.1=0 <;>simp [inputHigh,h])

def repeatCode (i a:Nat)(n:Nat):Nat:=Nat.rec 0 (fun _ t=>rawConsCode i a t) n
theorem repeatCodeExact (i:Nat)(a:RawTerm)(n:Nat):
    repeatCode i (code a) n=code (repeatRaw i a n):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change rawConsCode i (code a) (repeatCode i (code a) n)=rawConsCode i (code a) (code (repeatRaw i a n))
    rw [ih]

theorem repeatCodeComp (i a:Nat):Computable (repeatCode i a):=
  Computable.nat_rec Computable.id (Computable.const 0)
    ((rawConsCodeComp (Computable.const i) (Computable.const a)
      (Computable.snd.comp Computable.snd)).to₂)

def branchEncoded {I:Index}(C:CoherentTags I)(a:RawTerm)(p:Nat×Nat):Nat:=
  code (branch C a (encodedInput p))
theorem branchEncodedNum {I:Index}(C:CoherentTags I)(a:RawTerm)(n:Nat):
    branchEncoded C a (0,n)=code (branch C a (.num n)):=rfl
theorem branchEncodedHigh {I:Index}(C:CoherentTags I)(a t:RawTerm):
    branchEncoded C a (1,code t)=code (branch C a (.high t)):=by
  simp [branchEncoded,encodedInput,uncode_code]

def highSequenceCode {I:Index}(C:CoherentTags I)(a:RawTerm)(μ n:Nat):Nat:=
  Nat.rec (code (unit I)) (fun _ x=>rawConsCode μ (branchEncoded C a (1,x)) 0) n
theorem highSequenceCodeExact {I:Index}(C:CoherentTags I)(a:RawTerm)(μ n:Nat):
    highSequenceCode C a μ n=code (highSequence C a μ n):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change rawConsCode μ (branchEncoded C a (1,highSequenceCode C a μ n)) 0=_
    rw [ih,branchEncodedHigh]
    rfl
theorem highSequenceCodeComp {I:Index}(C:CoherentTags I)(a:RawTerm)(μ:Nat)
    (h:Computable (branchEncoded C a)):Computable (highSequenceCode C a μ):=
  Computable.nat_rec Computable.id (Computable.const (code (unit I)))
    ((rawConsCodeComp (Computable.const μ)
      (h.comp ((Computable.const 1).pair (Computable.snd.comp Computable.snd)))
      (Computable.const 0)).to₂)

/-- Exact total recursive evaluation of every fixed generalized raw
branch expression, including the entire finite high iteration. -/
theorem fixedBranchComputable {I:Index}(C:CoherentTags I)(rc:RecursiveTagChildren C)(a:RawTerm):
    Computable (branchEncoded C a):=by
  induction a with
  | zero=>exact (Computable.const (α:=Nat×Nat) (0:Nat)).of_eq (fun p=>by simp [branchEncoded,branch,ParameterFreeReaders.Buchholz.code])
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      apply (rawConsCodeComp (Computable.const i) (Computable.const (code a)) it).of_eq
      intro p
      unfold branchEncoded
      rw [branch]
      rfl
    | zero=>
      cases a with
      | zero=>
        cases h:C.kind i with
        | zero=>
          exact (Computable.const 0).of_eq (fun p=>by simp [branchEncoded,branch,h,ParameterFreeReaders.Buchholz.code])
        | succ μ=>
          exact inputHighComp.of_eq (fun p=>by rw [branchEncoded,branch,h,inputHighExact])
        | limit f=>
          exact (rawConsCodeComp ((rc.limitComp i f h).comp inputNatComp)
            (Computable.const 0) (Computable.const 0)).of_eq
              (fun p=>by rw [branchEncoded,branch,h,inputNatExact];rfl)
      | cons j b t=>
        cases h:domain C (.cons j b t) with
        | empty=>
          exact (Computable.const 0).of_eq (fun p=>by simp [branchEncoded,branch,h,ParameterFreeReaders.Buchholz.code])
        | successor=>
          apply ((repeatCodeComp i (code (branch C (.cons j b t) (.num 0)))).comp
            (succComp.comp inputNatComp)).of_eq
          intro p
          rw [branchEncoded,branch,h,inputNatExact,repeatCodeExact]
        | numeric=>
          exact (rawConsCodeComp (Computable.const i) ia (Computable.const 0)).of_eq
            (fun p=>by
              change rawConsCode i (branchEncoded C (.cons j b t) p) 0=code (branch C (.cons i (.cons j b t) .zero) (encodedInput p))
              conv => rhs; rw [branch,h]
              rfl)
        | high μ=>
          by_cases hb:I.before μ i=true
          · exact (rawConsCodeComp (Computable.const i) ia (Computable.const 0)).of_eq
              (fun p=>by
                change rawConsCode i (branchEncoded C (.cons j b t) p) 0=code (branch C (.cons i (.cons j b t) .zero) (encodedInput p))
                conv => rhs; rw [branch,h]; simp only [hb,ite_true]
                rfl)
          · have hloop:Computable (fun p:Nat×Nat=>highSequenceCode C (.cons j b t) μ (inputNat p)):=
              (highSequenceCodeComp C _ μ ia).comp inputNatComp
            have hchild:Computable (fun p:Nat×Nat=>branchEncoded C (.cons j b t)
                (1,highSequenceCode C (.cons j b t) μ (inputNat p))):=
              ia.comp ((Computable.const 1).pair hloop)
            apply (rawConsCodeComp (Computable.const i) hchild (Computable.const 0)).of_eq
            intro p
            change rawConsCode i (branchEncoded C (.cons j b t) (1,highSequenceCode C (.cons j b t) μ (inputNat p))) 0=
              code (branch C (.cons i (.cons j b t) .zero) (encodedInput p))
            rw [highSequenceCodeExact,branchEncodedHigh]
            conv => rhs; rw [branch,h]; simp only [hb,Bool.false_eq_true,ite_false,inputNatExact]
            rfl

#print axioms fixedBranchComputable
end NativeLongAsk.OrderSemantic.OrbitPosition
