import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelRelabel
import ParameterFreeReaders.BuchholzRelativeSupport
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace ClassicalBuchholz.RelativeWordHost
open ParameterFreeReaders.Buchholz.Relative
open Aperture.Bridge Aperture.Batch Aperture.PRA
open FiniteOrderAnalysis.HenkinRelativeWordOrder.Literal

theorem positiveMap (f : Nat→Nat) (w : Word Nat) (h : positive w) : positive (map f w) := by
  induction w with
  | zero=>trivial
  | atom a w ih=>exact ih h
  | pos i a w ia iw=>exact ⟨h.1,ia h.2.1,iw h.2.2⟩

theorem mapUCodeSupport (f : Nat→Nat) (t b : Nat) :
    at2 supportPR b (mapUCode f t)=1 ↔ ∃ a,at2 supportPR a t=1 ∧ f a=b := by
  have e:=codeLabelDecode t
  have hp:=decodeLabelPositive t
  cases h:decodeLabel t with
  | mk j u =>
    rw [h] at e hp
    cases u with
    | none =>
      change labelCode j none=t at e
      have nr : mapUCode f t=labelCode j none := by unfold mapUCode;rw [h];rfl
      rw [nr,←e]
      exact ⟨fun hb=>False.elim (supportLabelNone j b hb),fun ⟨a,ha,_⟩=>False.elim (supportLabelNone j a ha)⟩
    | some w=>
      change labelCode j (some w)=t at e
      have hw:positive w:=hp w rfl
      have nr:mapUCode f t=labelCode j (some (map f w)):=by unfold mapUCode;rw [h];rfl
      rw [nr,←e,supportLabelSome j b _ (positiveMap f w hw),map_support,List.mem_map]
      constructor
      · rintro ⟨a,ha,eq⟩
        exact ⟨a,(supportLabelSome j a w hw).mpr ha,eq⟩
      · rintro ⟨a,ha,eq⟩
        exact ⟨a,(supportLabelSome j a w hw).mp ha,eq⟩

theorem mapUCodeLeftInverse (f g : Nat→Nat) (t : Nat)
    (h : ∀ a,at2 supportPR a t=1→g (f a)=a) : mapUCode g (mapUCode f t)=t := by
  have e:=codeLabelDecode t
  have hp:=decodeLabelPositive t
  cases hd:decodeLabel t with
  | mk j u =>
    rw [hd] at e hp
    cases u with
    | none=>
      change labelCode j none=t at e
      unfold mapUCode
      rw [hd,decodeLabelEncode _ _ (by intro w e;cases e)]
      exact e
    | some w=>
      change labelCode j (some w)=t at e
      have hw:positive w:=hp w rfl
      have hw':positive (map f w):=positiveMap f w hw
      have hh:∀ a∈Support w,g (f a)=a:=fun a ha=>h a (e ▸ (supportLabelSome j a w hw).mpr ha)
      unfold mapUCode
      rw [hd,decodeLabelEncode _ _ (by intro u hu;injection hu with eu;exact eu ▸ hw')]
      change labelCode j (some (map g (map f w)))=t
      rw [←map_comp]
      have m : map (g∘f) w=map id w:=map_congr_support w hh
      rw [m,map_id,e]

theorem mapUCodeValid (r s : PR 3) (p q : Nat) (f : Nat→Nat) (t : Nat)
    (irrR : ∀ a,¬baseRel r p a a) (irrS : ∀ a,¬baseRel s q a a)
    (h : ∀ a b,at2 supportPR a t=1→at2 supportPR b t=1→baseRel r p a b→baseRel s q (f a) (f b))
    (hv : at2 (validPR r) p t=1) : at2 (validPR s) q (mapUCode f t)=1 := by
  have e:=codeLabelDecode t
  have hp:=decodeLabelPositive t
  cases hd:decodeLabel t with
  | mk j u=>
    rw [hd] at e hp
    cases u with
    | none=>
      change labelCode j none=t at e
      unfold mapUCode
      rw [hd]
      exact (validLabelNone s q j).mpr ((validLabelNone r p j).mp (e.symm ▸ hv))
    | some w=>
      change labelCode j (some w)=t at e
      have hw:positive w:=hp w rfl
      have h1:at2 (validPR r) p (labelCode j (some w))=1:=e.symm ▸ hv
      obtain ⟨hj,hwL⟩:=(validLabelSome r p j w hw irrR).mp h1
      have hc:∀ a∈Support w,∀ b∈Support w,baseRel r p a b→baseRel s q (f a) (f b) :=
        fun a ha b hb z=>h a b (e ▸ (supportLabelSome j a w hw).mpr ha) (e ▸ (supportLabelSome j b w hw).mpr hb) z
      unfold mapUCode
      rw [hd]
      exact (validLabelSome s q j (map f w) (positiveMap f w hw) irrS).mpr ⟨hj,map_legal_local w hwL hc⟩

theorem optionPositiveMap (f : Nat→Nat) (o : Option (Word Nat))
    (h : ∀ w,o=some w→positive w) :
    ∀ w,o.map (map f)=some w→positive w := by
  intro w hw
  cases o with
  | none => cases hw
  | some u =>
    simp only [Option.map_some,Option.some.injEq] at hw
    exact hw ▸ positiveMap f u (h u rfl)

theorem mapUCodeBeforeForward (r s : PR 3) (p q : Nat) (f : Nat→Nat) (t u : Nat)
    (irrR : ∀ a,¬baseRel r p a a) (irrS : ∀ a,¬baseRel s q a a)
    (h : ∀ a b,at2 supportPR a t=1→at2 supportPR b u=1→baseRel r p a b→baseRel s q (f a) (f b))
    (hv : at3 (labelBeforePR r) p t u=1) : at3 (labelBeforePR s) q (mapUCode f t) (mapUCode f u)=1 := by
  let a:=decodeLabel t
  let b:=decodeLabel u
  have ea:labelCode a.1 a.2=t:=codeLabelDecode t
  have eb:labelCode b.1 b.2=u:=codeLabelDecode u
  have ha:=decodeLabelPositive t
  have hb:=decodeLabelPositive u
  have h' : at3 (labelBeforePR r) p (labelCode a.1 a.2) (labelCode b.1 b.2)=1 := by rw [ea,eb];exact hv
  have hh := (labelCompare r p a.1 b.1 a.2 b.2 ha hb irrR).mp h'
  change at3 (labelBeforePR s) q (labelCode a.1 (a.2.map (map f))) (labelCode b.1 (b.2.map (map f)))=1
  apply (labelCompare s q a.1 b.1 (a.2.map (map f)) (b.2.map (map f))
    (optionPositiveMap f _ ha) (optionPositiveMap f _ hb) irrS).mpr
  rcases hh with k|⟨e,k⟩
  · exact .inl k
  · refine .inr ⟨e,?_⟩
    rcases k with ⟨w,wa,wb⟩|⟨w,v,wa,wb,lt⟩
    · exact .inl ⟨map f w,by rw [wa,Option.map_some],by rw [wb];rfl⟩
    · refine .inr ⟨map f w,map f v,by rw [wa,Option.map_some],by rw [wb,Option.map_some],?_⟩
      apply map_before_local f lt
      intro x hx y hy z
      have wcode:labelCode a.1 (some w)=t:=(congrArg (labelCode a.1) wa.symm).trans ea
      have vcode:labelCode b.1 (some v)=u:=(congrArg (labelCode b.1) wb.symm).trans eb
      exact h x y (wcode ▸ (supportLabelSome _ _ w (ha w wa)).mpr hx)
        (vcode ▸ (supportLabelSome _ _ v (hb v wb)).mpr hy) z

theorem mapUCodeBeforeExact (r s : PR 3) (p q : Nat) (f g : Nat→Nat) (t u : Nat)
    (irrR : ∀ a,¬baseRel r p a a) (irrS : ∀ a,¬baseRel s q a a)
    (invT : ∀ a,at2 supportPR a t=1→g (f a)=a)
    (invU : ∀ a,at2 supportPR a u=1→g (f a)=a)
    (h : ∀ a b,at2 supportPR a t=1→at2 supportPR b u=1→
      (baseRel r p a b↔baseRel s q (f a) (f b))) :
    at3 (labelBeforePR s) q (mapUCode f t) (mapUCode f u)=1 ↔ at3 (labelBeforePR r) p t u=1 := by
  constructor
  · intro lt
    have reflect : ∀ a b,at2 supportPR a (mapUCode f t)=1→at2 supportPR b (mapUCode f u)=1→
        baseRel s q a b→baseRel r p (g a) (g b) := by
      intro a b ha hb rel
      obtain ⟨x,hx,rfl⟩ := (mapUCodeSupport f t a).mp ha
      obtain ⟨y,hy,rfl⟩ := (mapUCodeSupport f u b).mp hb
      rw [invT x hx,invU y hy]
      exact (h x y hx hy).mpr rel
    have back := mapUCodeBeforeForward s r q p g _ _ irrS irrR reflect lt
    rw [mapUCodeLeftInverse f g t invT,mapUCodeLeftInverse f g u invU] at back
    exact back
  · exact mapUCodeBeforeForward r s p q f t u irrR irrS (fun a b ha hb z=>(h a b ha hb).mp z)

theorem mapUCodeValidExact (r s : PR 3) (p q : Nat) (f g : Nat→Nat) (t : Nat)
    (irrR : ∀ a,¬baseRel r p a a) (irrS : ∀ a,¬baseRel s q a a)
    (invT : ∀ a,at2 supportPR a t=1→g (f a)=a)
    (h : ∀ a b,at2 supportPR a t=1→at2 supportPR b t=1→
      (baseRel r p a b↔baseRel s q (f a) (f b))) :
    at2 (validPR s) q (mapUCode f t)=1 ↔ at2 (validPR r) p t=1 := by
  constructor
  · intro v
    have reflect : ∀ a b,at2 supportPR a (mapUCode f t)=1→at2 supportPR b (mapUCode f t)=1→
        baseRel s q a b→baseRel r p (g a) (g b) := by
      intro a b ha hb rel
      obtain ⟨x,hx,rfl⟩ := (mapUCodeSupport f t a).mp ha
      obtain ⟨y,hy,rfl⟩ := (mapUCodeSupport f t b).mp hb
      rw [invT x hx,invT y hy]
      exact (h x y hx hy).mpr rel
    have back:=mapUCodeValid s r q p g _ irrS irrR reflect v
    rw [mapUCodeLeftInverse f g t invT] at back
    exact back
  · exact mapUCodeValid r s p q f t irrR irrS (fun a b ha hb z=>(h a b ha hb).mp z)

#print axioms mapUCodeSupport
#print axioms mapUCodeLeftInverse
#print axioms mapUCodeValidExact
#print axioms mapUCodeBeforeExact
end ClassicalBuchholz.RelativeWordHost

