import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostArgVisible
set_option autoImplicit false
set_option maxHeartbeats 250000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteTrace.LazyNumeric
open Aperture.Tier
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

theorem nonzeroCandidate (B : Base) : Candidate (fun v : Q B=>v≠Z) :=
  ⟨fun _ h=>h,fun fam _=>by change Join fam≠Z;unfold Join nodeM;exact Aperture.PRA.Equations.nz _⟩

theorem allLowSeen {g k : Nat} {u : Ty} (h : TypeFacts B g u) (hb : g+2≤B.level) (hk : k≤g)
    {Y : Type} {a : Y→Assign.Map} (α : Y→Dict (Rel B)) (ρ : Y→Names)
    (hα : ∀ y,EnvRep B g (α y) (ρ y))
    (hρ : ∀ j i,j≤g→Atom a (kindSort j) (fun y=>ρ y j i))
    (hr : Rich a) {v : Y→Q B} (tv : Term a v) :
    Form B.table a (fun y=>∀ X x,NameRep B k X x→NameGood B k X→HSem B g u (push (α y) k x) (v y)) := by
  let bound := kindBound g k hb hk
  apply Form.every (s:=kindSort k) bound
  let V (y : Nat×Y) := NameGood B k y.1
  let X := Atom.fresh (kindSort k) a
  let hv : Form B.table (ext (kindSort k) a) V := nameGoodSeen k bound (hr.next _) X
  let e : {y : Nat×Y // V y}→Assign.Map := fun y=>ext (kindSort k) a y.val
  let α' (y : {y : Nat×Y // V y}) :=
    push (α y.val.2) k (chosenObj k bound y.val.1 y.property.valid)
  let ρ' (y : {y : Nat×Y // V y}):=pushNames (ρ y.val.2) k y.val.1
  have hα' : ∀ y,EnvRep B g (α' y) (ρ' y) :=
    fun y=>pushRepLow hk (hα y.val.2) (chosenRep k bound y.val.1 y.property.valid)
  let pull : {y : Nat×Y // V y}→Nat×Y := Subtype.val
  have hρ' : ∀ j i,j≤g→Atom e (kindSort j) (fun y=>ρ' y j i) :=
    pushNamesAtoms (atomPullback pull X) (fun j i hj=>atomPullback pull ((hρ j i hj).old (s:=kindSort k)))
  have hbody : Form B.table e (fun y=>HSem B g u (α' y) (v y.val.2)) :=
    h.visible α' ρ' hα' hρ' (richPullback pull (hr.next _)) (termPullback (a:=ext (kindSort k) a) pull (tv.old (s:=kindSort k)))
  have hguard := formGuardDep (Q:=fun (y : Nat×Y) (hV : V y)=>HSem B g u (push (α y.2) k (chosenObj k bound y.1 hV.valid)) (v y.2)) hv hbody
  apply (Form.arr hv hguard).iffOf
  intro y
  constructor
  · intro hh x hx hg
    obtain ⟨hV,hs⟩:=hh hg
    have hrep:=chosenRep k bound y.1 hV.valid
    exact (h.coherent _ _ _ (pushRepLow hk (hα y.2) hrep) (pushRepLow hk (hα y.2) hx)) ▸ hs
  · intro hh hV
    exact ⟨hV,hh _ (chosenRep k bound y.1 hV.valid) hV⟩

theorem appLowSeen {g k f : Nat} {u : Ty} (h : TypeFacts B g u) (hb : g+2≤B.level)
    (hk : k+1≤g)
    {Y : Type} {a : Y→Assign.Map} (α : Y→Dict (Rel B)) (ρ : Y→Names)
    (hα : ∀ y,EnvRep B g (α y) (ρ y))
    (hρ : ∀ j i,j≤g→Atom a (kindSort j) (fun y=>ρ y j i))
    (hr : Rich a) {v : Y→Q B} (tv : Term a v) :
    Form B.table a (fun y=>HSem B g (.app k f u) (α y) (v y)) := by
  let hj:=Nat.le_trans (Nat.le_succ k) hk
  let low := kindBound g k hb hj
  let high := kindBound g (k+1) hb hk
  have body : Form B.table a (fun y=>∃ A,ArgSpec B g hb u (α y) k hj A∧
      AppName B k (ρ y (k+1) f) A (v y)) := by
    apply Form.some (s:=kindSort k) low
    let A:=Atom.fresh (kindSort k) a
    exact Form.conj (argSpecSeen h hb hj (fun y=>α y.2) (fun y=>ρ y.2)
      (fun y=>hα y.2) (fun j i hj=>(hρ j i hj).old) (hr.next _) A)
      (appNameSeen k high (hρ (k+1) f hk).old A tv.old)
  apply body.iffOf
  intro y
  have rep := (hα y).1 (k+1) f hk
  constructor
  · rintro ⟨A,hA,hv⟩
    have ar := argSpecRep h hb hj (hα y) hA
    change (α y (k+1) f) (arg (HSem B g u) (α y) k) (v y)
    rw [rep.2 A _ ar]
    exact hv
  · intro hv
    obtain ⟨A,hA⟩:=argSpecExists h hb hj (hα y)
    have ar := argSpecRep h hb hj (hα y) hA
    change (α y (k+1) f) (arg (HSem B g u) (α y) k) (v y) at hv
    rw [rep.2 A _ ar] at hv
    exact ⟨A,hA,hv⟩

theorem higherTypeFacts (g : Nat) (hb : g+2≤B.level) (t : Ty) : TypeFacts B g t := by
  induction t with
  | ground=>
    exact ⟨fun _ _ _ _ _=>rfl,by intro Y a α ρ hα hρ hr v tv;exact (same tv (Term.fixed hr Z)).neg,
      fun _ _ _ _=>nonzeroCandidate B⟩
  | var i=>
    constructor
    · intro α β ρ ha hc
      have e := ha.1 0 i (Nat.zero_le _)
      have f := hc.1 0 i (Nat.zero_le _)
      exact e.trans f.symm
    · intro Y a α ρ hα hρ hr v tv
      apply (memSeen (hρ 0 i (Nat.zero_le _)) tv).iffOf
      intro y
      have eq : α y 0 i=Mem B (ρ y 0 i) := (hα y).1 0 i (Nat.zero_le _)
      change Mem B (ρ y 0 i) (v y)↔α y 0 i (v y)
      rw [eq]
    · intro α ρ hα hg
      exact hg 0 i
  | arr a b ia ib=>
    constructor
    · intro α β ρ ha hc
      change Arrow (HSem B g a α) (HSem B g b α)=Arrow (HSem B g a β) (HSem B g b β)
      rw [ia.coherent _ _ _ ha hc,ib.coherent _ _ _ ha hc]
    · intro Y a' α ρ hα hρ hr v tv
      change Form B.table a' (fun y=>Arrow (HSem B g a (α y)) (HSem B g b (α y)) (v y))
      apply Form.conj (same tv (Term.fixed hr Z)).neg
      apply allQ
      let tx:=Term.here B a'
      apply Form.arr (ia.visible (fun y=>α y.2) (fun y=>ρ y.2) (fun y=>hα y.2)
        (fun i j h=>(hρ i j h).old) (hr.next .nat) tx)
      apply appliesSeen _ (hr.next .nat) tv.old tx
      intro W e m x lift hr' tx'
      exact ib.visible (fun w=>α (m w).2) (fun w=>ρ (m w).2) (fun w=>hα (m w).2)
        (fun i j h=>lift ((hρ i j h).old)) hr' tx'
    · intro α ρ hα hg
      exact arrowCandidate (ib.candidate α ρ hα hg)
  | app k f u ih=>
    by_cases hk:k+1≤g
    · let hj:=Nat.le_trans (Nat.le_succ k) hk
      constructor
      · intro α β ρ ha hc
        obtain ⟨A,hA⟩:=argSpecExists ih hb hj ha
        have hB:=(argSpecCongr ih hb hj ha hc).mp hA
        have ar:=argSpecRep ih hb hj ha hA
        have br:=argSpecRep ih hb hj hc hB
        change (α (k+1) f) (arg (HSem B g u) α k)=(β (k+1) f) (arg (HSem B g u) β k)
        rw [(ha.1 (k+1) f hk).2 A _ ar,(hc.1 (k+1) f hk).2 A _ br]
      · exact appLowSeen ih hb hk
      · intro α ρ ha hg
        obtain ⟨A,hA⟩:=argSpecExists ih hb hj ha
        have ar:=argSpecRep ih hb hj ha hA
        have good:=argGood ih hb hj ha hg ar
        exact hg (k+1) f A _ ar good
    · have hn : g<k+1 := Nat.lt_of_not_ge hk
      constructor
      · intro α β ρ ha hc
        change α (k+1) f (arg (HSem B g u) α k)=β (k+1) f (arg (HSem B g u) β k)
        rw [ha.2 (k+1) f hn,hc.2 (k+1) f hn]
        rfl
      · intro Y a α ρ ha hρ hr v tv
        apply ((same tv (Term.fixed hr Z)).neg).iffOf
        intro y
        change v y≠Z↔α y (k+1) f (arg (HSem B g u) (α y) k) (v y)
        rw [(ha y).2 (k+1) f hn]
        rfl
      · intro α ρ ha hg
        change Candidate (α (k+1) f (arg (HSem B g u) α k))
        rw [ha.2 (k+1) f hn]
        exact nonzeroCandidate B
  | all k u ih=>
    by_cases hk:k≤g
    · constructor
      · intro α β ρ ha hc
        funext v;apply propext
        change (v≠Z∧(if k≤g then ∀ X x,NameRep B k X x→NameGood B k X→HSem B g u (push α k x) v else _))↔_
        change (v≠Z ∧ (if k≤g then ∀ X x,NameRep B k X x→NameGood B k X→HSem B g u (push α k x) v else _)) ↔ (v≠Z ∧ (if k≤g then ∀ X x,NameRep B k X x→NameGood B k X→HSem B g u (push β k x) v else _))
        simp only [ite_eq_left hk]
        constructor
        · rintro ⟨hn,h⟩;refine ⟨hn,?_⟩
          intro X x hr hg
          exact (ih.coherent _ _ _ (pushRepLow hk ha hr) (pushRepLow hk hc hr)) ▸ h X x hr hg
        · rintro ⟨hn,h⟩;refine ⟨hn,?_⟩
          intro X x hr hg
          exact (ih.coherent _ _ _ (pushRepLow hk hc hr) (pushRepLow hk ha hr)) ▸ h X x hr hg
      · intro Y a α ρ ha hρ hr v tv
        change Form B.table a (fun y=>v y≠Z∧(if k≤g then ∀ X x,NameRep B k X x→NameGood B k X→HSem B g u (push (α y) k x) (v y) else _))
        simp only [ite_eq_left hk]
        exact Form.conj (same tv (Term.fixed hr Z)).neg (allLowSeen ih hb hk α ρ ha hρ hr tv)
      · intro α ρ hα hg
        change Candidate (fun v=>v≠Z ∧ (if k≤g then ∀ X x,NameRep B k X x→NameGood B k X→HSem B g u (push α k x) v else _))
        simp only [ite_eq_left hk]
        refine ⟨fun _ hv=>hv.1,?_⟩
        intro fam hm
        refine ⟨(nonzeroCandidate B).2 fam (fun n=>by obtain ⟨r,v,hv,h⟩:=hm n;exact ⟨r,v,hv,h.1⟩),?_⟩
        intro X x hr hgood
        have hxg:=(nameGoodExact (kindBound g k hb hk) hr).mp hgood
        exact (ih.candidate _ _ (pushRepLow hk hα hr) (pushGood hg hxg)).2 fam
          (fun n=>by obtain ⟨r,v,hv,h⟩:=hm n;exact ⟨r,v,hv,h.2 X x hr hgood⟩)
    · have hn : g<k := Nat.lt_of_not_ge hk
      constructor
      · intro α β ρ ha hc
        change (fun v=>v≠Z∧(if k≤g then _ else HSem B g u (push α k (defaultObj B k)) v))=_
        change (fun v=>v≠Z∧(if k≤g then _ else HSem B g u (push α k (defaultObj B k)) v)) = (fun v=>v≠Z∧(if k≤g then _ else HSem B g u (push β k (defaultObj B k)) v))
        simp only [ite_eq_right hk]
        rw [ih.coherent _ _ _ (pushRepHigh hn ha) (pushRepHigh hn hc)]
      · intro Y a α ρ ha hρ hr v tv
        change Form B.table a (fun y=>v y≠Z∧(if k≤g then _ else HSem B g u (push (α y) k (defaultObj B k)) (v y)))
        simp only [ite_eq_right hk]
        exact Form.conj (same tv (Term.fixed hr Z)).neg
          (ih.visible (fun y=>push (α y) k (defaultObj B k)) ρ (fun y=>pushRepHigh hn (ha y)) hρ hr tv)
      · intro α ρ ha hg
        change Candidate (fun v=>v≠Z∧(if k≤g then _ else HSem B g u (push α k (defaultObj B k)) v))
        simp only [ite_eq_right hk]
        refine ⟨fun _ hv=>hv.1,?_⟩
        intro fam hm
        exact ⟨(nonzeroCandidate B).2 fam (fun n=>by obtain ⟨r,v,hv,h⟩:=hm n;exact ⟨r,v,hv,h.1⟩),
          (ih.candidate _ _ (pushRepHigh hn ha) (pushGood hg (defaultGood B k))).2 fam
            (fun n=>by obtain ⟨r,v,hv,h⟩:=hm n;exact ⟨r,v,hv,h.2⟩)⟩

#print axioms higherTypeFacts
end
end FiniteOrderAnalysis.HenkinCostAccessibility
