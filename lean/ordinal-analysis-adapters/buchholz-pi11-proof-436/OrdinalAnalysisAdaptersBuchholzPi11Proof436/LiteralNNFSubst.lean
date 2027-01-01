import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFReadback
import L2Logic.RelationExistential
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open L2Logic.Arithmetized L2Logic.L2
open L2Logic.ACA0.Context PALogic.PRRepresentation LogicCommon.Hilbert

namespace FormEquiv
variable {T : L2Form→Prop}
theorem refl (P : L2Form) : FormEquiv T P P := ⟨(under T []).imp_id _,(under T []).imp_id _⟩
theorem symm {P Q : L2Form} (h : FormEquiv T P Q) : FormEquiv T Q P := ⟨h.backward,h.forward⟩
theorem trans {P Q R : L2Form} (h : FormEquiv T P Q) (h' : FormEquiv T Q R) : FormEquiv T P R :=
  ⟨introImp (h'.mp (h.mp (hyp (by simp)))),introImp (h.mpr (h'.mpr (hyp (by simp))))⟩

theorem allRel {m n : Nat} (R : Relation (m+1)) (S : Relation (n+1))
    (ts : Fin m→PATerm) (us : Fin n→PATerm)
    (h : ∀ t : PATerm,FormEquiv T (R.compile (Fin.cases t ts)) (S.compile (Fin.cases t us))) :
    FormEquiv T ((Relation.all R).compile ts) ((Relation.all S).compile us) := by
  constructor
  · apply introImp
    apply Relation.allCompileIntroFresh S us []
    intro y _ _ _
    exact (h (.var y)).mp (Relation.allCompileElim R ts _ (hyp (by simp)))
  · apply introImp
    apply Relation.allCompileIntroFresh R ts []
    intro y _ _ _
    exact (h (.var y)).mpr (Relation.allCompileElim S us _ (hyp (by simp)))

theorem exRel {m n : Nat} (R : Relation (m+1)) (S : Relation (n+1))
    (ts : Fin m→PATerm) (us : Fin n→PATerm)
    (h : ∀ t : PATerm,FormEquiv T (R.compile (Fin.cases t ts)) (S.compile (Fin.cases t us))) :
    FormEquiv T ((Relation.ex R).compile ts) ((Relation.ex S).compile us) :=
  (allRel (.neg R) (.neg S) ts us (fun t=>(h t).neg)).neg
end FormEquiv

theorem termSucccAdd (t : PATerm) (j k : Nat) :
    termSuccc (termSuccc t j) k=termSuccc t (j+k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [termSuccc,ih]

theorem numSuccc (j k : Nat) : termSuccc (.num j) k=PALogic.Spec.PA.Term.num (j+k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [termSuccc,ih,PALogic.Spec.PA.Term.num]

theorem ntermAtAdd {n : Nat} (ts : Fin n→PATerm) (t : NTerm) (k : Nat) :
    ntermAt ts (t.add k)=termSuccc (ntermAt ts t) k := by
  cases k
  · cases t <;> rfl
  · rename_i k
    cases t with
    | var i=>rfl
    | num j=>exact (numSuccc j (k+1)).symm
    | shifted i j=>
      simp only [NTerm.add,ntermAt,termSucccAdd]
      congr 1
      omega

theorem termAtConsZero {n : Nat} (ts : Fin n→PATerm) (t : PATerm) :
    termAt (Fin.cases t ts) 0=t := rfl

theorem termAtConsSucc {n : Nat} (ts : Fin n→PATerm) (t : PATerm) (i : Nat) :
    termAt (Fin.cases t ts) (i+1)=termAt ts i := by
  unfold termAt
  by_cases h:i<n
  · rw [dite_eq_left (by omega : i+1<n+1),dite_eq_left h]
    rfl
  · rw [dite_eq_right (by omega : ¬i+1<n+1),dite_eq_right h]

theorem ntermAtShift {n : Nat} (ts : Fin n→PATerm) (t : PATerm) (v : NTerm) :
    ntermAt (Fin.cases t ts) (v.rename Nat.succ)=ntermAt ts v := by
  cases v <;> simp [ntermAt,NTerm.rename,termAtConsSucc]

theorem ntermSubValue {m n : Nat} (ts : Fin m→PATerm) (us : Fin n→PATerm) (σ : Nat→NTerm)
    (h : ∀ i,termAt ts i=ntermAt us (σ i)) (v : NTerm) :
    ntermAt ts v=ntermAt us (v.subst σ) := by
  cases v with
  | var i=>exact h i
  | num k=>rfl
  | shifted i k=>
    change termSuccc (termAt ts i) (k+1)=ntermAt us ((σ i).add (k+1))
    rw [h,ntermAtAdd]

theorem subLiftValue {m n : Nat} (ts : Fin m→PATerm) (us : Fin n→PATerm) (σ : Nat→NTerm)
    (h : ∀ i,termAt ts i=ntermAt us (σ i)) (v : PATerm) (i : Nat) :
    termAt (Fin.cases v ts) i=ntermAt (Fin.cases v us) (subLift σ i) := by
  cases i with
  | zero=>rfl
  | succ i=>rw [termAtConsSucc,subLift,ntermAtShift,h]

def arithTermList (p : PR 2) (op : PR 3) (s : Nat) (ts : List PATerm) : L2Form :=
  graph (runtimePredicatePR p op s ts.length) (fun i=>ts[i.val]) (.num 1)

theorem arithTermListMap {n : Nat} (p : PR 2) (op : PR 3) (s : Nat)
    (ts : Fin n→PATerm) (args : List NTerm) :
    arithTermList p op s (args.map (ntermAt ts))=
      graph (runtimePredicatePR p op s args.length) (fun i=>ntermAt ts args[i.val]) (.num 1) := by
  unfold arithTermList
  simp only [List.getElem_map]
  have aux (k : Nat) (h : k=args.length) :
      graph (runtimePredicatePR p op s k) (fun i=>ntermAt ts (args.get ⟨i.val,h ▸ i.isLt⟩)) (.num 1)=
        graph (runtimePredicatePR p op s args.length) (fun i=>ntermAt ts args[i.val]) (.num 1) := by
    subst k
    rfl
  exact aux _ (List.length_map (ntermAt ts))

theorem nnfSubst {T : L2Form→Prop} (p : PR 2) (op : PR 3) (f : Formula) :
    ∀ {m n : Nat} (ts : Fin m→PATerm) (us : Fin n→PATerm) (σ : Nat→NTerm),
    (∀ i,termAt ts i=ntermAt us (σ i)) →
    FormEquiv T ((nnfRelation p op f m).compile ts) ((nnfRelation p op (f.subst σ) n).compile us) := by
  induction f with
  | arith s args b=>
    intro m n ts us σ h
    apply (directNNFReadback p op _ _ _).trans
    apply FormEquiv.trans _ (directNNFReadback p op _ _ _).symm
    simp only [directNNF,Formula.subst]
    rw [← arithTermListMap,← arithTermListMap,List.map_map]
    have he : args.map (ntermAt ts)=args.map (ntermAt us ∘ NTerm.subst σ) := by
      apply List.map_congr_left
      intro v _
      exact ntermSubValue ts us σ h v
    rw [he]
    exact FormEquiv.refl _
  | row i v b=>
    intro m n ts us σ h
    apply (directNNFReadback p op _ _ _).trans
    apply FormEquiv.trans _ (directNNFReadback p op _ _ _).symm
    simp only [directNNF,Formula.subst]
    rw [ntermSubValue ts us σ h]
    exact FormEquiv.refl _
  | conj f g ih jh=>
    intro m n ts us σ h
    exact (ih ts us σ h).and (jh ts us σ h)
  | disj f g ih jh=>
    intro m n ts us σ h
    exact (ih ts us σ h).neg.imp (jh ts us σ h)
  | all f ih=>
    intro m n ts us σ h
    exact FormEquiv.allRel _ _ ts us (fun v=>ih _ _ _ (subLiftValue ts us σ h v))
  | ex f ih=>
    intro m n ts us σ h
    exact FormEquiv.exRel _ _ ts us (fun v=>ih _ _ _ (subLiftValue ts us σ h v))

#print axioms nnfSubst
end ParameterFreeReaders.Buchholz.ID.Candidates
