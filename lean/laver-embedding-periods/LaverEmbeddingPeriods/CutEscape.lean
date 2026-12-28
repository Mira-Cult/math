import LaverEmbeddingPeriods.DiscreteImage
import LaverEmbeddingPeriods.LiftSupply

/-! Escape from countable boundedness and ordinary elementary cuts.
No choice of a sequence of formulas, cuts or realizations. -/
set_option autoImplicit false
open LaverCopy.SetImage

namespace LaverCopy.Traces
universe u v
variable {V : Type u} {Index : Type v} {m : Rel V} {d : V → V → V}
    {D N M C cap c : V} {L o : Index → V} {F : V → V} {f : Nat → V}

def CountablyBounded (m : Rel V) (cap : V) :=
  ∀ f : Nat → V, (∀ i, m (f i) cap) → ∃ b, m b cap ∧ ∀ i, m (f i) b

theorem Tower.chain_set (W : Tower m d D cap L o) (cf : CountablyBounded m cap)
    (fc : ∀ i, m (f i) cap) :
    ∃ C t, m C D ∧ (∀ x, m x C ↔ ∃ i, x=f i) ∧ m t cap ∧ Joins m C t := by
  obtain ⟨b,bc,allb⟩ := cf f fc
  have bD := W.low b bc
  have ob := W.ord.child bc
  obtain ⟨C,cD,h⟩ := W.subsets b bD (fun x => ∃ i, x=f i)
  have code (x : V) : m x C ↔ ∃ i, x=f i := by
    rw [h]
    exact ⟨And.right,fun e => ⟨by obtain ⟨i,rfl⟩ := e; exact allb i,e⟩⟩
  obtain ⟨t,_,ht⟩ := W.subsets b bD (fun y => ∃ x, m x C ∧ m y x)
  have union : Joins m C t := by
    intro y
    rw [ht]
    exact ⟨And.right,fun e => ⟨by
      obtain ⟨x,xc,yx⟩ := e
      exact ob.1 _ ((h x).mp xc).1 _ yx,e⟩⟩
  have sub : SetImage.Sub m t b := fun y yt => ((ht y).mp yt).1
  have trans : Transitive m t := by
    intro y yt z zy
    obtain ⟨x,xc,yx⟩ := (union _).mp yt
    have ox := ob.child ((h x).mp xc).1
    exact (union _).mpr ⟨x,xc,ox.1 _ yx _ zy⟩
  have ot : Ordinal m t :=
    ⟨trans,fun x xt => ⟨(ob.2 _ (sub x xt)).1,
      fun y yt => (ob.2 _ (sub x xt)).2 _ (sub y yt)⟩⟩
  refine ⟨C,t,cD,code,?_,union⟩
  rcases ot.sub_cases ob W.wf W.ext sub with eq|lt
  · rw [←eq]; exact bc
  · exact W.ord.1 _ bc _ lt

theorem chain_step (ord : Ordinal m cap) (wf : WellFounded m)
    (fc : ∀ i, m (f i) cap) (rise : ∀ i, m (f i) (f (i+1)))
    (code : ∀ x, m x C ↔ ∃ i, x=f i) :
    Discrete m C (f 0) ∧ ∀ i, Adj m C (f i) (f (i+1)) := by
  have growing (i j : Nat) (le : i≤j) : SetImage.Sub m (f i) (f j) := by
    induction le with
    | refl => exact incl _
    | @step j _ ih => exact incl_trans ih ((ord.child (fc _)).1 _ (rise j))
  have step (i : Nat) : Adj m C (f i) (f (i+1)) := by
    refine ⟨rise _,fun z zc iz => ?_⟩
    obtain ⟨j,rfl⟩ := (code z).mp zc
    by_cases le : j≤i
    · exact False.elim (no_self wf _ (growing j i le _ iz))
    · exact growing (i+1) j (by omega)
  refine ⟨fun y yc => ?_,step⟩
  obtain ⟨j,rfl⟩ := (code _).mp yc
  cases j with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr ⟨f j,(code _).mpr ⟨j,rfl⟩,step j⟩

/-- The special orbit is external. Coding its range and its union
suffices to force escape: F cannot move the union upwards while
sending every member of the range to its immediate successor. -/
theorem Tower.escape (W : Tower m d D cap L o) (cf : CountablyBounded m cap)
    (act : LayerMap m D L o M F) (sg : Segment m cap (read m D F) c)
    (ne : read m D F ≠ read m D id) :
    ∃ x, m x cap ∧ SetImage.Sub m cap (F x) := by
  have a := act.1
  have e := a.2.2.2.1
  have tr := a.2.2.1
  have cc : m c cap := sg.1.elim id
    (fun eq => False.elim (ne ((W.is_identity act sg).mp eq)))
  apply Classical.byContradiction
  intro avoid
  have inside (x : V) (xc : m x cap) : m (F x) cap := by
    have ox := e.ordinal W.trans tr (W.low _ xc) (W.ord.child xc)
    rcases W.ord.sub_or_lt ox W.wf W.ext with sub|lt
    · exact False.elim (avoid ⟨x,xc,sub⟩)
    · exact lt
  let orbit := fun i : Nat => Nat.rec (motive:=fun _ => V) c (fun _ x => F x) i
  have next (i : Nat) : F (orbit i) = orbit (i+1) := rfl
  have allc (i : Nat) : m (orbit i) cap ∧ SetImage.Sub m c (orbit i) := by
    induction i with
    | zero => exact ⟨cc,incl _⟩
    | succ i ih =>
      have after := inside _ ih.1
      have lt := ((sg.2 _ ih.1).mpr ih.2).2.2
      exact ⟨after,incl_trans ih.2 ((W.ord.child after).1 _ lt)⟩
  have members (i : Nat) := (allc i).1
  have rise (i : Nat) : m (orbit i) (orbit (i+1)) :=
    ((sg.2 _ (members i)).mpr (allc i).2).2.2
  obtain ⟨C,t,cD,code,tc,join⟩ := W.chain_set cf members
  obtain ⟨disc,step⟩ := chain_step W.ord W.wf members rise code
  have included (i : Nat) := (code _).mpr ⟨i,rfl⟩
  have sub := image_below W.ext W.wf W.trans tr e cD (W.low _ tc)
    included disc step next join
  have ct : m c t := (join _).mpr ⟨orbit 1,included 1,rise 0⟩
  have moved := ((sg.2 _ tc).mpr ((W.ord.child tc).1 _ ct)).2.2
  exact no_self W.wf t (sub _ moved)

#print axioms Tower.chain_set
#print axioms chain_step
#print axioms Tower.escape

/-- No left embedding quantified here: just ordinary elementary layers
high enough to include any parameter and exceed an ordinal. -/
def Cuts (m : Rel V) (D cap : V) (L o : Index → V) :=
  ∀ z b, m z D → m b cap → ∃ i, m z (L i) ∧ m b (o i) ∧ Elementary m (L i) D id

theorem Tower.covers (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (tr : Transitive m M) (base : Elementary m D M id) (E : Elementary m D M F)
    {i : Index} (high : SetImage.Sub m cap (F (o i))) :
    SetImage.Sub m D (F (L i)) := by
  obtain ⟨p,mono,labels⟩ := rank
  have od (j : Index) := W.low _ (W.level j)
  have gt := (base.2 (linkRank p) (fun _ => o i) (fun _ => od i)).mp
    ((rank_code W.trans _ p).mpr mono)
  have up : MonotoneIn m M p := (rank_code tr _ _).mp gt
  intro z zD
  obtain ⟨j,zj,_⟩ := W.joint z z zD zD
  have sub := up _ _ _ _ (base.1 _ (od j)) (base.1 _ (W.layer j))
    (E.1 _ (od i)) (E.1 _ (W.layer i))
    (map_label base (od j) (W.layer j) (labels j))
    (map_label E (od i) (W.layer i) (labels i))
    (incl_trans (W.ord.1 _ (W.level j)) high)
  exact sub z zj

theorem Tower.escapingCuts (W : Tower m d D cap L o) (rank : Ranked m D L o)
    (cf : CountablyBounded m cap) (cuts : Cuts m D cap L o) :
    EscapingCuts m d D N cap L := by
  intro M F c r sg ne z zD
  obtain ⟨x,xc,high⟩ := W.escape cf (W.act rank r.tr r.incl r.ele) sg ne
  obtain ⟨i,zi,xi,cut⟩ := cuts z x zD xc
  have od := W.low _ (W.level i)
  have ox := r.ele.ordinal W.trans r.tr od (W.ord.child (W.level i))
  have below := ox.1 _ ((r.ele.member (W.low _ xc) od).mp xi)
  exact ⟨i,zi,cut,W.covers rank r.tr r.incl r.ele (incl_trans high below)⟩

#print axioms Tower.covers
#print axioms Tower.escapingCuts

end LaverCopy.Traces
