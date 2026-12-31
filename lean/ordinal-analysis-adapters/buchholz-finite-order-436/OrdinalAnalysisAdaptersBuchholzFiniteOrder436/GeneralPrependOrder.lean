import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralPrependEval
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Prepend
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open ClassicalBuchholz.GeneralObject.Padding
noncomputable section
variable {B : Base}
local notation "literal" => Aperture.PRA.lit
local notation "pv" => GeneralNumeric.prependTopValid
local notation "pc" => GeneralNumeric.prependTopRawCmp

theorem preRel (p : PR 2) (v : PR 1) (bottom : Nat) (a b : Q B)
    (ha : Valid (pv v bottom) a) (hb : Valid (pv v bottom) b) :
    below (pc (GeneralNumeric.pad p v)) a b ↔
      if idx a=0 then if idx b=0 then part a<part b else True
      else idx b≠0 ∧ below p (part a) (part b) := by
  rw [preCmp]
  rcases (preValid v bottom a).mp ha with ⟨hi,ha'⟩|⟨hi,_,ha'⟩ <;>
    rcases (preValid v bottom b).mp hb with ⟨hj,hb'⟩|⟨hj,_,hb'⟩
  · simp [hi,hj,Numerics.no_lt_zero]
  · have hh : (0:Q B)<S 0 := Numerics.lt_s (Numerics.zero_le _)
    simp [hi,hj,hh]
  · simp [hi,hj,Numerics.no_lt_zero,S_ne_zero]
  · rw [hi,hj,paddedRelation]
    simp [ha',hb',S_ne_zero,Numerics.irreflexive]

theorem preWF (p : PR 2) (v : PR 1) (bottom : Nat) (o : Ordered p v B) :
    NoBad B (Restrict (Valid (pv v bottom)) (below (pc (GeneralNumeric.pad p v)))) := by
  rintro ⟨A,⟨a,ha⟩,step⟩
  let keepL (x : Q B) := idx x=0 ∧ Valid (pv v bottom) x
  let keepR (x : Q B) := idx x≠0 ∧ Valid (pv v bottom) x
  have iv : VisibleMap B idx := fun hr t=>
    Term.one Aperture.Code.first (Term.one GeneralNumeric.prependSwap t)
  have xv : VisibleMap B part := fun hr t=>
    Term.one Aperture.Code.second (Term.one GeneralNumeric.prependSwap t)
  have lv : UnaryVisible B keepL := fun hr t=>Form.conj (same (iv hr t) (Term.fixed hr 0))
    (validSeen (pv v bottom) hr t)
  have rv : UnaryVisible B keepR := fun hr t=>Form.conj (same (iv hr t) (Term.fixed hr 0)).neg
    (validSeen (pv v bottom) hr t)
  by_cases hL : ∃ x,Mem B A x ∧ keepL x
  · obtain ⟨b,hb,hbl⟩ := hL
    obtain ⟨C,hC⟩ := (unaryPredicate (mapImageVisible A (keep:=keepL) lv xv)).comprehension B.enough
    have cv (x : Q B) : Mem B C x ↔ mapImage B A keepL part x := by
      simpa only [Mem,lit_raw] using hC (raw x)
    apply natNoBad B
    refine ⟨C,⟨part b,(cv _).mpr ⟨b,hb,hbl,rfl⟩⟩,?_⟩
    intro x hx
    obtain ⟨p',hp',hkp',rfl⟩ := (cv x).mp hx
    obtain ⟨q,hq,hqV,_,hqp⟩ := step p' hp'
    have hh := (preRel p v bottom q p' hqV hkp'.2).mp hqp
    have hq0 : idx q=0 := by
      by_contra he
      rw [ite_eq_right he] at hh
      exact hh.1 hkp'.1
    rw [ite_eq_left hq0,ite_eq_left hkp'.1] at hh
    exact ⟨part q,(cv _).mpr ⟨q,hq,⟨hq0,hqV⟩,rfl⟩,hh⟩
  · obtain ⟨b,hb,hv,_,_⟩ := step a ha
    have hR (x : Q B) (hx : Mem B A x) (hv : Valid (pv v bottom) x) : keepR x :=
      ⟨fun he=>hL ⟨x,hx,he,hv⟩,hv⟩
    obtain ⟨C,hC⟩ := (unaryPredicate (mapImageVisible A (keep:=keepR) rv xv)).comprehension B.enough
    have cv (x : Q B) : Mem B C x ↔ mapImage B A keepR part x := by
      simpa only [Mem,lit_raw] using hC (raw x)
    have partV (x : Q B) (hx : keepR x) : Valid v (part x) :=
      (((preValid v bottom x).mp hx.2).resolve_left (fun h=>hx.1 h.1)).2.2
    apply o.wf
    refine ⟨C,⟨part b,(cv _).mpr ⟨b,hb,hR b hb hv,rfl⟩⟩,?_⟩
    intro x hx
    obtain ⟨p',hp',hkp',rfl⟩ := (cv x).mp hx
    obtain ⟨q,hq,hqV,_,hqp⟩ := step p' hp'
    have hqR := hR q hq hqV
    have hh := (preRel p v bottom q p' hqV hkp'.2).mp hqp
    rw [ite_eq_right hqR.1] at hh
    exact ⟨part q,(cv _).mpr ⟨q,hq,hqR,rfl⟩,partV q hqR,partV p' hkp',hh.2⟩

theorem prependOrdered (p : PR 2) (v : PR 1) (bottom : Nat) (hb : bottom≠0)
    (o : Ordered p v B) :
    Ordered (pc (GeneralNumeric.pad p v)) (pv v bottom) B where
  irrefl a ha h := by
    have hh := (preRel p v bottom a a ha ha).mp h
    by_cases he : idx a=0
    · rw [ite_eq_left he,ite_eq_left he] at hh
      exact Numerics.irreflexive _ hh
    · rw [ite_eq_right he] at hh
      exact o.irrefl _ (((preValid v bottom a).mp ha).resolve_left (fun h=>he h.1)).2.2 hh.2
  trans a b c ha hb' hc h g := by
    have h' := (preRel p v bottom a b ha hb').mp h
    have g' := (preRel p v bottom b c hb' hc).mp g
    apply (preRel p v bottom a c ha hc).mpr
    by_cases ha0 : idx a=0 <;> by_cases hb0 : idx b=0 <;> by_cases hc0 : idx c=0 <;>
      simp [ha0,hb0,hc0] at h' g' ⊢
    · exact Numerics.lt_trans h' g'
    · exact o.trans _ _ _
        (((preValid v bottom a).mp ha).resolve_left (fun h=>ha0 h.1)).2.2
        (((preValid v bottom b).mp hb').resolve_left (fun h=>hb0 h.1)).2.2
        (((preValid v bottom c).mp hc).resolve_left (fun h=>hc0 h.1)).2.2 h' g'
  total a b ha hb' := by
    by_cases ha0 : idx a=0 <;> by_cases hb0 : idx b=0
    · rcases Numerics.trichotomy (part a) (part b) with h|he|h
      · exact Or.inl ((preRel p v bottom a b ha hb').mpr (by simp [ha0,hb0,h]))
      · exact Or.inr (Or.inl (partsInjective (ha0.trans hb0.symm) he))
      · exact Or.inr (Or.inr ((preRel p v bottom b a hb' ha).mpr (by simp [ha0,hb0,h])))
    · exact Or.inl ((preRel p v bottom a b ha hb').mpr (by simp [ha0,hb0]))
    · exact Or.inr (Or.inr ((preRel p v bottom b a hb' ha).mpr (by simp [ha0,hb0])))
    · have va := ((preValid v bottom a).mp ha).resolve_left (fun h=>ha0 h.1)
      have vb := ((preValid v bottom b).mp hb').resolve_left (fun h=>hb0 h.1)
      rcases o.total _ _ va.2.2 vb.2.2 with h|he|h
      · exact Or.inl ((preRel p v bottom a b ha hb').mpr (by simp [ha0,hb0,h]))
      · exact Or.inr (Or.inl (partsInjective (va.1.trans vb.1.symm) he))
      · exact Or.inr (Or.inr ((preRel p v bottom b a hb' ha).mpr (by simp [ha0,hb0,h])))
  topValid := (preValid v bottom 0).mpr (Or.inr ⟨(topParts (B:=B)).1,
    by rw [(topParts (B:=B)).2]; exact Ne.symm (literal_ne_zero hb),
    (topParts (B:=B)).2.symm ▸ o.topValid⟩)
  top a ha hn := by
    have ht : Valid (pv v bottom) (0:Q B) :=
      (preValid v bottom 0).mpr (Or.inr ⟨(topParts (B:=B)).1,
        by rw [(topParts (B:=B)).2]; exact Ne.symm (literal_ne_zero hb),
        (topParts (B:=B)).2.symm ▸ o.topValid⟩)
    apply (preRel p v bottom a 0 ha ht).mpr
    have htop := topParts (B:=B)
    by_cases he : idx a=0
    · simp [he,htop.1,S_ne_zero]
    · have va := ((preValid v bottom a).mp ha).resolve_left (fun h=>he h.1)
      have hp : part a≠0 := by
        intro hh
        exact hn (partsInjective (va.1.trans htop.1.symm) (hh.trans htop.2.symm))
      simp [he,htop.1,htop.2,S_ne_zero,o.top _ va.2.2 hp]
  wf := preWF p v bottom o

#print axioms prependOrdered
end
end ClassicalBuchholz.GeneralObject.Prepend
