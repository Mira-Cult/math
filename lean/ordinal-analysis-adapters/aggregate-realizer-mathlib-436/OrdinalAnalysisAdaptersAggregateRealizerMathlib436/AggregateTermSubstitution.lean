import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTermTypeSubstitution
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateJoinComputability

/-! Total-recursive simultaneous native term substitutions, preserving
both term and type binder depths. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

def mixedDeps {P : Type} (tm ty : P→P) (a : P×Term) : List (P×Term) :=
  let (tag,_,_,_,x,y):=termFields a.2
  if tag=0 then [] else
  if tag=1 then [(tm a.1,y)] else
  if tag=2 then [(a.1,x),(a.1,y)] else
  if tag=3 then [(ty a.1,y)] else [(a.1,x)]

theorem mixedDepsDecrease {P : Type} (tm ty : P→P) (a b : P×Term)
    (h : b∈mixedDeps tm ty a) : termCode b.2<termCode a.2 := by
  rcases a with ⟨p,t⟩
  have H:=termChildCodesLt t
  cases t <;> simp [mixedDeps,termFields,termTag] at h H ⊢
  all_goals rcases h with rfl|rfl <;> tauto

theorem mixedDepsComputable {P : Type} [Primcodable P] {tm ty : P→P}
    (htm : Computable tm) (hty : Computable ty) : Computable (mixedDeps tm ty) := by
  let F := termFieldsPrim.comp (Primrec.snd : Primrec (fun x : P×Term=>x.2))
  have ht := Primrec.fst.comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).comp F
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (Computable.const [])
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp
      (oneListPrim.to_comp.comp ((htm.comp Computable.fst).pair hb.to_comp))
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp
        (twoListPrim.to_comp.comp (Computable.fst.pair ha.to_comp) (Computable.fst.pair hb.to_comp))
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp
          (oneListPrim.to_comp.comp ((hty.comp Computable.fst).pair hb.to_comp))
          (oneListPrim.to_comp.comp (Computable.fst.pair ha.to_comp)))))

def liftTermSub {P : Type} (r : P→Nat→Term) (p : Nat×Nat×P) (i : Nat) : Term :=
  if i<p.1 then .var i else ((r p.2.2 (i-p.1)).ren (·+p.1)).tyRen (·+p.2.1)

def termBinder {P : Type} (p : Nat×Nat×P) : Nat×Nat×P := (p.1+1,p.2)
def typeBinder {P : Type} (p : Nat×Nat×P) : Nat×Nat×P := (p.1,p.2.1+1,p.2.2)

theorem liftTermSubUnder {P : Type} (r : P→Nat→Term) (p : Nat×Nat×P) :
    Term.upSub (liftTermSub r p)=liftTermSub r (termBinder p) := by
  funext i
  cases i with
  | zero=>simp [Term.upSub,liftTermSub,termBinder]
  | succ i=>
    unfold Term.upSub liftTermSub termBinder
    simp only [Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
    split
    · rfl
    · rw [←termRen_tyRen,termRen_comp]
      congr

theorem liftTermSubTypeUnder {P : Type} (r : P→Nat→Term) (p : Nat×Nat×P) :
    (fun i=>(liftTermSub r p i).tyRen (·+1))=liftTermSub r (typeBinder p) := by
  funext i
  unfold liftTermSub typeBinder
  split
  · rfl
  · rw [termTyRen_comp]
    congr

theorem liftTermSubComputable {P : Type} [Primcodable P] {r : P→Nat→Term}
    (hr : Computable₂ r) : Computable₂ (liftTermSub r) := by
  unfold liftTermSub
  exact computableIte (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide.to_comp
    (termVarPR.to_comp.comp Computable.snd)
    (shiftTyTermComputable.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (shiftTermComputable.comp (Computable.fst.comp Computable.fst)
        (hr.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
          (Primrec.nat_sub.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to_comp)))

theorem termSubStep {P : Type} (r : P→Nat→Term) (a : (Nat×Nat×P)×Term) :
    a.2.sub (liftTermSub r a.1) =
      rebuildTerm (liftTermSub r) a
        ((mixedDeps termBinder typeBinder a).map (fun b=>b.2.sub (liftTermSub r b.1))) := by
  rcases a with ⟨p,t⟩
  cases t <;> simp [Term.sub,rebuildTerm,mixedDeps,termFields,termSlot,liftTermSubUnder,liftTermSubTypeUnder]

theorem termSubComputable {P : Type} [Primcodable P] {r : P→Nat→Term}
    (hr : Computable₂ r) :
    Computable (fun a : (Nat×Nat×P)×Term=>a.2.sub (liftTermSub r a.1)) :=
  FiniteBranchingFold.structuralComputable (mixedDeps termBinder typeBinder) (fun _=>.var 0)
    (rebuildTerm (liftTermSub r))
    (mixedDepsComputable ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).to_comp
      (Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd))).to_comp)
    (Computable.const _) (rebuildTermComputable (liftTermSubComputable hr))
    (fun a=>termCode a.2) (termCodePrim.to_comp.comp Computable.snd) _ (mixedDepsDecrease _ _) (termSubStep r)

theorem termSubPlainComputable {P : Type} [Primcodable P] {r : P→Nat→Term}
    (hr : Computable₂ r) : Computable (fun a : P×Term=>a.2.sub (r a.1)) := by
  have H := (termSubComputable hr).comp (((Computable.const 0).pair ((Computable.const 0).pair Computable.fst)).pair Computable.snd)
  refine H.of_eq fun p=>?_
  congr
  funext i
  simp [liftTermSub,show (fun x : Nat=>x+0)=id from rfl,termRen_id,termTyRen_id]
  change ((r p.1 i).ren id).tyRen id = r p.1 i
  rw [termRen_id,termTyRen_id]

#print axioms termSubPlainComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis
