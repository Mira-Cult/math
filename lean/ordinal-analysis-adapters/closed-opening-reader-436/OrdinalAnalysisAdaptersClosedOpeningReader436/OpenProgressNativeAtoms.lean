import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDSetReverse
import ParameterFreeReadersCoding.PRGraphEquations

/-! Exact interpretation of the concrete native comparison alphabet.
Zero denotes the supplied literal PR predicate; one is the live
threshold predicate. Positive even symbols are the actual coded PR
graphs, and malformed symbols/arity combinations are false. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed
open L2Logic.ACA0.DefinableSets
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressNativeAtoms : Ops M := modelOps parity s
local instance instModelOpenProgressNativeAtoms : Model M := modelPRA parity s
local notation "A" => modelArithmetic parity s
local notation "P" => thresholdPred parity s
local notation "Q" => bundledRows parity s

theorem falseAtomRead (sym k : Nat)
    (h : ∀ w args,args.length=k→thresholdTruth R base 1 w sym args=false)
    (xs : Fin k→M) : ¬s.arithRel ES HE sym (List.ofFn xs) := by
  let ρ : Nat→M := fun i=>if h:i<k then xs ⟨i,h⟩ else s.zero ES HE
  have hv : (vars k).map (fun t=>s.termValue ES HE t ρ)=List.ofFn xs := by
    rw [varsValueEnv parity s]
    congr 1
    funext i
    simp [ρ,i.isLt]
  have d : ParametricProof B (thresholdTruth R base 1) [.arith sym (vars k) false] :=
    .arithmetic _ _ _ (fun w env=>h w _ (by simp [vars]))
  have he := s.evalProof ES HE _ (UniformInitial.ofParametric s.valuation d) ρ
  rw [s.evalArithNeg,hv] at he
  exact he

theorem checkAtomRead {k : Nat} (sym : Nat) (p : PR k)
    (ht : ∀ w args, args.length=k→
      (thresholdTruth R base 1 w sym args=true ↔ p.eval (fun i=>args[i.val]?.getD 0)=1))
    (xs : Fin k→M) :
    s.arithRel ES HE sym (List.ofFn xs) ↔ eval p xs=Aperture.PRA.O := by
  let ρ : Nat→M := fun i=>if h:i<k then xs ⟨i,h⟩ else s.zero ES HE
  let f := Formula.arith sym (vars k) true
  let g := graphAtom p (vars k) (.num 1)
  have hlen (env : Nat→Nat) : ((vars k).map (NTerm.eval env)).length=k := by simp [vars]
  have ht' (w : Nat) (env : Nat→Nat) :
      thresholdTruth R base 1 w sym ((vars k).map (NTerm.eval env))=true ↔
      thresholdTruth R base 1 w (graphSymbol p) (1::(vars k).map (NTerm.eval env))=true :=
    (ht w _ (hlen env)).trans ((thresholdGraphParity (R:=R) parity w p _ _ (hlen env)).trans (by exact eq_comm)).symm
  have fToG : ParametricProof B (thresholdTruth R base 1) [f.neg,g] := by
    apply ParametricProof.arithmeticClause
    · intro a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a;trivial
      · rcases List.mem_cons.mp e with e|e
        · subst a;trivial
        · contradiction
    · intro w env
      by_cases hb : thresholdTruth R base 1 w sym ((vars k).map (NTerm.eval env))=true
      · exact ⟨graphSymbol p,.num 1::vars k,true,by simp [g,graphAtom],(ht' w env).mp hb⟩
      · exact ⟨sym,vars k,false,by simp [f,Formula.neg],Bool.eq_false_iff.mpr hb⟩
  have gToF : ParametricProof B (thresholdTruth R base 1) [g.neg,f] := by
    apply ParametricProof.arithmeticClause
    · intro a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a;trivial
      · rcases List.mem_cons.mp e with e|e
        · subst a;trivial
        · contradiction
    · intro w env
      by_cases hb : thresholdTruth R base 1 w (graphSymbol p) (1::(vars k).map (NTerm.eval env))=true
      · exact ⟨sym,vars k,true,by simp [f],(ht' w env).mpr hb⟩
      · exact ⟨graphSymbol p,.num 1::vars k,false,by simp [g,graphAtom,Formula.neg],Bool.eq_false_iff.mpr hb⟩
  have hf : s.Eval ES HE f ρ↔s.Eval ES HE g ρ := by
    constructor
    · intro h
      obtain ⟨a,ha,hv⟩:=s.evalSequent ES HE _ (UniformInitial.ofParametric s.valuation fToG) ρ
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with rfl|rfl
      · exact False.elim ((s.evalNeg ES HE _ _).mp hv h)
      · exact hv
    · intro h
      obtain ⟨a,ha,hv⟩:=s.evalSequent ES HE _ (UniformInitial.ofParametric s.valuation gToF) ρ
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
      rcases ha with rfl|rfl
      · exact False.elim ((s.evalNeg ES HE _ _).mp hv h)
      · exact hv
  have hv : (vars k).map (fun t=>s.termValue ES HE t ρ)=List.ofFn xs := by
    rw [varsValueEnv parity s]
    congr 1
    funext i
    simp [ρ,i.isLt]
  have hF : s.Eval ES HE f ρ↔s.arithRel ES HE sym (List.ofFn xs) := by
    unfold f
    rw [s.evalArith,hv]
  have hG : s.Eval ES HE g ρ↔eval p xs=Aperture.PRA.O := by
    unfold g
    rw [evalGraphAtom parity s p _ _ ρ xs hv,modelEvalGraph parity s,s.termValueNum,←modelOne parity s]
    exact eq_comm
  exact hF.symm.trans (hf.trans hG)

theorem prCheckDef {k : Nat} (p : PR k) :
    Def A P Q k (fun xs=>eval p xs=Aperture.PRA.O) := by
  let es : Fin (k+1)→Expr M k := Fin.cases (.constant Aperture.PRA.O) (fun i=>.at i)
  apply (Def.subst es (actualPRDef parity s p)).congr
  intro xs
  change (Aperture.PRA.O=eval p (fun i=>xs i)) ↔ _
  exact eq_comm

theorem falseAtomDef (sym k : Nat)
    (h : ∀ w args,args.length=k→thresholdTruth R base 1 w sym args=false) :
    Def A P Q k (fun xs=>s.arithRel ES HE sym (List.ofFn xs)) :=
  (Def.neg (Def.eq (Expr.zero : Expr M k) Expr.zero)).congr (fun xs=>by
    constructor
    · intro h;exact False.elim (h rfl)
    · intro h';exact False.elim (falseAtomRead parity s sym k h xs h'))

theorem graphAtomDef {k : Nat} (p : PR k) :
    Def A P Q (k+1) (fun xs=>s.arithRel ES HE (graphSymbol p) (List.ofFn xs)) := by
  apply (actualPRDef parity s p).congr
  intro xs
  rw [List.ofFn_succ]
  change xs 0=eval p (fun i=>xs i.succ) ↔ modelGraph parity s p (fun i=>xs i.succ) (xs 0)
  exact (modelEvalGraph parity s p _ _).symm
end

section Concrete
noncomputable section
variable {R : Nat→Nat→Prop} {B : Bank}
variable (top : PR 2)

def nativeBaseTruth : Nat→List Nat→Bool :=
  combinedTruth (fun sym xs=>match sym,xs with | 0,[x,y]=>Aperture.Bridge.test top x y==1 | _,_=>false)

theorem nativeBaseParity : GraphParity (nativeBaseTruth top) := combinedGraphParity _

variable (s : Seed B (thresholdTruth R (nativeBaseTruth top) 1))
local notation "parity" => nativeBaseParity top
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressNativeAtoms2 : Ops M := modelOps parity s
local instance instModelOpenProgressNativeAtoms2 : Model M := modelPRA parity s

theorem nativeZeroTruth (w : Nat) (args : List Nat) (ha : args.length=2) :
    thresholdTruth R (nativeBaseTruth top) 1 w 0 args=true ↔
      top.eval (fun i=>args[i.val]?.getD 0)=1 := by
  cases args with
  | nil=>simp at ha
  | cons x xs=>
    cases xs with
    | nil=>simp at ha
    | cons y ys=>
      have ey : ys=[] := by
        have hl : ys.length=0 := by simp only [List.length_cons] at ha;omega
        exact List.length_eq_zero_iff.mp hl
      subst ys
      simp [thresholdTruth,nativeBaseTruth,combinedTruth,Aperture.Bridge.test]
      have hvec : cons x (cons y Fin.elim0)=(fun i : Fin 2=>[x,y][i.val]?.getD 0) :=
        funext (fun i=>Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i)
      rw [hvec]

theorem nativeZeroRead (x y : M) :
    s.arithRel ES HE 0 [x,y] ↔ at2 top x y=Aperture.PRA.O := by
  let xs : Fin 2→M := push x (push y Fin.elim0)
  have h := checkAtomRead parity s 0 top (nativeZeroTruth (R:=R) top) xs
  simp only [List.ofFn_succ,List.ofFn_zero] at h
  exact h

theorem nativeAtoms : AtomDictionary parity s := by
  intro sym k
  by_cases h1 : sym=1
  · subst sym
    by_cases hk : k=1
    · subst k
      refine (Def.left (Expr.at (0 : Fin 1))).congr ?_
      intro xs
      change thresholdPred parity s (xs 0) ↔ s.arithRel ES HE 1 (List.ofFn xs)
      rw [List.ofFn_succ,List.ofFn_zero]
      rfl
    · apply falseAtomDef parity s
      intro w args ha
      unfold thresholdTruth
      simp only [ite_true]
      cases args with
      | nil=>rfl
      | cons x xs =>
        cases xs with
        | nil=>simp at ha;exact False.elim (hk ha.symm)
        | cons=>rfl
  by_cases h0 : sym=0
  · subst sym
    by_cases hk : k=2
    · subst k
      apply (prCheckDef parity s top).congr
      intro xs
      exact (checkAtomRead parity s 0 top (nativeZeroTruth (R:=R) top) xs).symm
    · apply falseAtomDef parity s
      intro w args ha
      cases args with
      | nil=>rfl
      | cons x xs=>
        cases xs with
        | nil=>rfl
        | cons y ys=>
          cases ys with
          | nil=>simp at ha;exact False.elim (hk ha.symm)
          | cons=>rfl
  by_cases ho : sym%2=1
  · apply falseAtomDef parity s
    intro w args _
    simp only [thresholdTruth,h1,↓reduceIte,nativeBaseTruth,combinedTruth,ho,or_true]
    cases args <;> simp [h0]
  have he : sym%2=0 := by omega
  cases k with
  | zero =>
    apply falseAtomDef parity s
    intro w args ha
    have hnil := List.length_eq_zero_iff.mp ha
    subst args
    simp [thresholdTruth,h1,nativeBaseTruth,combinedTruth,h0,ho,graphTruth]
  | succ k=>
    let v := Aperture.Batch.decode (sym/2-1)
    by_cases hv : v.1=k
    · cases hd : Aperture.Graded.PrimitiveDescent.Index.decodePR k v.2 with
      | none=>
        apply falseAtomDef parity s
        intro w args ha
        cases args with
        | nil=>simp at ha
        | cons y xs=>
          have hl : xs.length=k := by simpa using ha
          subst k
          have hd' : Aperture.Graded.PrimitiveDescent.Index.decodePR xs.length v.2=none := by rw [hl];exact hd
          simp only [thresholdTruth,h1,↓reduceIte,nativeBaseTruth,combinedTruth,h0,ho,or_self,graphTruth,show Aperture.Batch.decode (sym/2-1)=v from rfl,ite_eq_left hl.symm,hd']
      | some p=>
        have hs := Aperture.Graded.PrimitiveDescent.Index.decode_canonical hd
        have hv' := Aperture.Batch.encoded (sym/2-1)
        change Aperture.Batch.encode v.1 v.2=sym/2-1 at hv'
        rw [hv,←hs] at hv'
        have equ : sym=graphSymbol p := by
          unfold graphSymbol
          rw [Aperture.Graded.PrimitiveDescent.Index.serialFast_eq]
          omega
        subst sym
        exact graphAtomDef parity s p
    · apply falseAtomDef parity s
      intro w args ha
      cases args with
      | nil=>simp at ha
      | cons y xs=>
        have hl : xs.length=k := by simpa using ha
        simp [thresholdTruth,h1,nativeBaseTruth,combinedTruth,h0,ho,graphTruth,hl,show Aperture.Batch.decode (sym/2-1)=v from rfl,hv]

#print axioms nativeAtoms
#print axioms nativeZeroRead
end
end Concrete
end ParameterFreeReaders.Buchholz.ID.OpenProgress
