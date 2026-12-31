import OrdinalAnalysisAdaptersBuchholzMathlib436.RelativePsiLabelOrder
set_option autoImplicit false
universe u
namespace ClassicalBuchholz.RelativeInterpretation
open Ordinal Order ClassicalBuchholz ParameterFreeReaders.Buchholz.Relative
open scoped Ordinal
variable {X : Type u} {r : X→X→Prop}
noncomputable section

def LowEmbedding.ofRank (shift : Nat) (rank : X→Ord)
    (hb : ∀ x, rank x<marker (shift+1)) (h : ∀ x y,r x y → rank x<rank y) :
    LowEmbedding X r where
  shift := shift
  val x := ω ^ rank x
  principal x := principal_pow _
  below x := by
    rw [←marker_opow (show 0<shift+1 by omega)]
    exact (isNormal_opow one_lt_omega0).strictMono (hb x)
  strict x y hxy := (isNormal_opow one_lt_omega0).strictMono (h x y hxy)

def intervalLow (shift : Nat) (o : Ord) (h : o≤marker (shift+1)) :
    LowEmbedding (Set.Iio o) (fun x y=>x.val<y.val) :=
  LowEmbedding.ofRank shift Subtype.val (fun x=>(show x.val<o from x.property).trans_le h) (fun _ _ h=>h)

theorem U_interval_WF (shift : Nat) (o : Ord) (h : o≤marker (shift+1)) :
    WellFounded (Label.before : Label (fun x y : Set.Iio o=>x.val<y.val)→_→Prop) :=
  U_WF (intervalLow shift o h)

theorem labelTagEq {a b : Label r} (h : a.n=b.n)
    {w u : Word X} (hw : a.data=some w) (hu : b.data=some u) : a.tag=b.tag := by simp [Label.tag,h,hw,hu]
theorem labelTrans (hr : ∀ x y z,r x y → r y z → r x z) {a b c : Label r}
    (h : a.before b) (k : b.before c) : a.before c := by
  rcases h with h|⟨h,w,u,hw,hu,hc⟩
  · rcases k with k|⟨k,v,z,hv,hz,hd⟩
    · exact .inl (h.trans k)
    · exact .inl (h.trans_eq (labelTagEq k hv hz))
  · rcases k with k|⟨k,v,z,hv,hz,hd⟩
    · exact .inl ((labelTagEq h hw hu).trans_lt k)
    · have e : u=v:=Option.some.inj (hu.symm.trans hv)
      subst v
      exact .inr ⟨h.trans k,w,z,hw,hz,before_trans hr hc hd⟩
end
end ClassicalBuchholz.RelativeInterpretation

namespace ClassicalBuchholz.URemainder
open Ordinal Set ClassicalBuchholz.RelativeInterpretation
noncomputable section
universe v
variable {o : Ord} {Tail : Type v} {less : Tail→Tail→Prop}

theorem combinedWF (shift : Nat) (h : o≤ClassicalBuchholz.marker (shift+1))
    (hw : WellFounded less) : WellFounded (Extended.before less : ELabel o Tail→ELabel o Tail→Prop) := by
  have pre : ∀ a : ParameterFreeReaders.Buchholz.Relative.Label (fun x y : Set.Iio o=>x.val<y.val),
      Acc (Extended.before less : ELabel o Tail→ELabel o Tail→Prop) (.prefix a) := by
    intro a
    induction a using (U_interval_WF shift o h).induction with
    | h a ih=>
      constructor
      intro b hb
      cases b with
      | «prefix» b=>exact ih b hb
      | separator=>exact False.elim hb
      | tail=>exact False.elim hb
  have sep : Acc (Extended.before less : ELabel o Tail→ELabel o Tail→Prop) .separator := by
    constructor
    intro b hb
    cases b with
    | «prefix» b=>exact pre b
    | separator=>exact False.elim hb
    | tail=>exact False.elim hb
  constructor
  intro a
  cases a with
  | «prefix» a=>exact pre a
  | separator=>exact sep
  | tail a=>
    induction a using hw.induction with
    | h a ih=>
      constructor
      intro b hb
      cases b with
      | «prefix» b=>exact pre b
      | separator=>exact sep
      | tail b=>exact ih b hb

theorem combinedTrans (ht : ∀ a b c,less a b→less b c→less a c)
    (a b c : ELabel o Tail) (h : a.before less b) (k : b.before less c) : a.before less c := by
  cases a <;> cases b <;> cases c
  all_goals first
    | exact False.elim h
    | exact False.elim k
    | trivial
    | exact labelTrans (fun (x y z : Set.Iio o) a b=>a.trans b) h k
    | exact ht _ _ _ h k
#print axioms U_interval_WF
#print axioms combinedWF
#print axioms combinedTrans
end
end ClassicalBuchholz.URemainder
