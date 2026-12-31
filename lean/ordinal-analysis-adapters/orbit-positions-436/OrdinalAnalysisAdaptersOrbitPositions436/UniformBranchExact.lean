import OrdinalAnalysisAdaptersOrbitPositions436.UniformBranchStep
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)

theorem seedBranchExact {I:Index}(C:CoherentTags I)(i:Nat)(p:Nat×Nat):
    seedBranchNum C i p=code (branch C (principal i .zero) (encodedInput p)):=by
  rw [principal,branch]
  cases h:C.kind i with
  | zero=>simp [seedBranchNum,seedDomain,h,ParameterFreeReaders.Buchholz.code]
  | succ μ=>
    have h1:μ+3≠1:=by omega
    have h2:μ+3≠2:=by omega
    simp [seedBranchNum,seedDomain,h,h1,h2,inputHighExact]
  | limit f=>simp [seedBranchNum,seedDomain,limitValue,h,inputNatExact,rawConsCode,principal,
      ParameterFreeReaders.Buchholz.code]

theorem loopPartialExact {I:Index}(C:CoherentTags I)(c:MachineCode)(a:RawTerm)(μ:Nat)
    (h:∀ p,branchCall c (code a) p=Part.some (branchEncoded C a p))(n:Nat):
    loopPartial I c (code a) μ n=Part.some (code (highSequence C a μ n)):=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (loopPartial I c (code a) μ n).bind (fun x=>(branchCall c (code a) (1,x)).map
      (fun y=>rawConsCode μ y 0))=_
    rw [ih]
    simp only [Part.bind_some,h,branchEncodedHigh,Part.map_some]
    rfl

/-- Correctness and totality of the actual universal recursive code, by
syntax induction with finite high iteration. The self-reference is a
programming-device theorem about partial recursion, not proof search. -/
theorem branchFixedExact {I:Index}(C:CoherentTags I)(c:MachineCode)
    (H:∀ n p,branchCall c n p=codeStep C c n p)(a:RawTerm)(p:Nat×Nat):
    branchCall c (code a) p=Part.some (branchEncoded C a p):=by
  induction a generalizing p with
  | zero=>rw [H];simp [codeStep,ParameterFreeReaders.Buchholz.code,branchEncoded,branch]
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      rw [H]
      simp only [codeStep,rawCodeNonzero,decide_false,Bool.false_eq_true,ite_false,rawRightCode,
        Bool.not_false,ite_true,rawLeftCode,rawTagCode]
      rw [it,Part.map_some]
      change Part.some (rawConsCode i (code a) (branchEncoded C (.cons j b t) p))=
        Part.some (code (branch C (.cons i a (.cons j b t)) (encodedInput p)))
      rw [branch];rfl
    | zero=>
      rw [H]
      simp only [codeStep,rawCodeNonzero,decide_false,Bool.false_eq_true,ite_false,rawRightCode,
        ParameterFreeReaders.Buchholz.code.eq_1,decide_true,Bool.not_true,rawLeftCode,rawTagCode]
      cases a with
      | zero=>
        simp only [ParameterFreeReaders.Buchholz.code.eq_1,decide_true,ite_true]
        rw [seedBranchExact]
        rfl
      | cons j b t=>
        simp only [rawCodeNonzero,decide_false,Bool.false_eq_true,ite_false,domainNumExact]
        cases h:domain C (.cons j b t) with
        | empty=>
          simp only [h,domainCode,decide_true,ite_true]
          change Part.some 0=Part.some (code (branch C (.cons i (.cons j b t) .zero) (encodedInput p)))
          rw [branch,h];rfl
        | successor=>
          simp only [h,domainCode,decide_false,Bool.false_eq_true,ite_false,decide_true,ite_true]
          rw [ia,Part.map_some,branchEncodedNum,repeatCodeExact]
          change Part.some (code (repeatRaw i (branch C (.cons j b t) (.num 0)) (inputNat p+1)))=
            Part.some (code (branch C (.cons i (.cons j b t) .zero) (encodedInput p)))
          rw [branch,h,inputNatExact]
        | numeric=>
          simp [h,domainCode]
          rw [ia,Part.map_some]
          change Part.some (rawConsCode i (branchEncoded C (.cons j b t) p) 0)=
            Part.some (code (branch C (.cons i (.cons j b t) .zero) (encodedInput p)))
          rw [branch,h];rfl
        | high μ=>
          have h0:μ+3≠0:=by omega
          have h1:μ+3≠1:=by omega
          have h2:μ+3≠2:=by omega
          simp only [h,domainCode,h0,h1,h2,decide_false,Bool.false_eq_true,ite_false,Bool.false_or,Nat.add_sub_cancel]
          by_cases hb:I.before μ i=true
          · simp only [hb,ite_true]
            rw [ia,Part.map_some]
            change Part.some (rawConsCode i (branchEncoded C (.cons j b t) p) 0)=
              Part.some (code (branch C (.cons i (.cons j b t) .zero) (encodedInput p)))
            rw [branch,h];simp only [hb,ite_true];rfl
          · simp only [hb,Bool.false_eq_true,ite_false]
            rw [loopPartialExact C c (.cons j b t) μ ia]
            simp only [Part.bind_some,ia,Part.map_some,branchEncodedHigh]
            change Part.some (rawConsCode i (code (highChild C (.cons j b t) μ (inputNat p))) 0)=
              Part.some (code (branch C (.cons i (.cons j b t) .zero) (encodedInput p)))
            rw [branch,h]
            simp only [hb,Bool.false_eq_true,ite_false,inputNatExact]
            rfl

/-- Joint recursive computation on all raw numerical expressions and
all encoded branch inputs, including malformed domain arguments. -/
theorem branchUniformComp {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Computable (fun p:Nat×Nat×Nat=>branchEncoded C (uncode p.1) p.2):=by
  obtain ⟨c,H⟩:=branchFixedCode C U R
  have h:Partrec (fun p:Nat×Nat×Nat=>branchCall c p.1 p.2):=
    branchCallPart (Computable.const c) Computable.fst Computable.snd
  apply h.of_eq_tot
  intro p
  have q:=branchFixedExact C c H (uncode p.1) p.2
  rw [code_uncode] at q
  rw [q]
  exact Part.mem_some_iff.mpr rfl

#print axioms branchFixedExact
#print axioms branchUniformComp
end NativeLongAsk.OrderSemantic.OrbitPosition
