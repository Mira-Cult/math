import OrderGradedTyping

/-! Grade preservation for the exact existing join dictionaries and
operator formation terms, including reversed legal type-beta edges. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderGradedTyping
open OrderPotential OrderFormation

theorem Conversion.appL {g : Nat} {Δ : List Kind} {k l : Kind} {a b c : Ty}
    (h : Conversion g Δ (.arr k l) a b) (hc : Graded g Δ c k) :
    Conversion g Δ l (.app a c) (.app b c) := by
  induction h with
  | refl ha => exact .refl (.app ha hc)
  | edge e ha hb => exact .edge (.appL e) (.app ha hc) (.app hb hc)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

theorem Conversion.all {g : Nat} {Δ : List Kind} {k : Kind} {a b : Ty}
    (h : Conversion g (k::Δ) .star a b) (hk : AllowedKind g k) :
    Conversion g Δ .star (.all k a) (.all k b) := by
  induction h with
  | refl ha => exact .refl (.all hk ha)
  | edge e ha hb => exact .edge (.all e) (.all hk ha) (.all hk hb)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

theorem dictConv {g : Nat} {Δ : List Kind} {k : Kind} {a b : Ty} (h : Conversion g Δ k a b) :
    Conversion g Δ .star (dict k a) (dict k b) := by
  induction k generalizing Δ a b with
  | star =>
    obtain ⟨ha,hb⟩ := h.endpoints
    exact .trans (h.arrL (.arr ha ha)) ((Conversion.trans (h.arrL ha) (h.arrR hb)).arrR hb)
  | arr k l ik il =>
    have hk := (allowedChildren h.endpoints.1.allowed).1
    have h' := h.ren (Γ:=k::Δ) (·+1) (fun _ _ x=>x)
    have e := il (h'.appL (.var (i:=0) rfl hk))
    exact (e.arrR (dictGraded (.var rfl hk))).all hk

theorem joinGTyped {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind} (h : Graded g Δ t k) :
    GTyped g Δ (dictContext Δ) (joinTerm t) (dict k (potential t)) := by
  induction h with
  | var e a => exact .var (dictLookup e) (dictGraded (.var e a))
  | arr ha hb ia ib =>
    rename_i Δ a b
    let af := potential a
    let bf := potential b
    have ga : Graded g Δ af .star := potentialGraded ha
    have gf : Graded g Δ (.arr af bf) .star := .arr ga (potentialGraded hb)
    have j : GTyped g Δ (af :: (.arr af bf) :: (.arr af bf) :: dictContext Δ)
        ((joinTerm b).ren (·+3)) (dict .star bf) :=
      ib.ren (·+3) (by intro i A hi; simpa using hi)
    exact .lam gf (.lam gf (.lam ga
      (.app (.app j (.app (.var rfl gf) (.var rfl ga))) (.app (.var rfl gf) (.var rfl ga)))))
  | all hk h ih =>
    rename_i Δ k b
    let pt := potential (.all k b)
    let d := dict k (.var 0)
    let C := d :: pt.ren (·+1) :: pt.ren (·+1) :: (dictContext Δ).map (fun a=>a.ren (·+1))
    have gt : Graded g Δ pt .star := potentialGraded (.all hk h)
    have gd : Graded g (k::Δ) d .star := dictGraded (.var rfl hk)
    have j : GTyped g (k::Δ) C ((joinTerm b).ren (fun | 0 => 0 | i+1 => i+3))
        (dict .star (potential b)) := by
      apply ih.ren
      intro i A hi
      cases i with
      | zero => simpa [dictContext,C,d] using hi
      | succ i => simpa [dictContext,C] using hi
    have vf : GTyped g (k::Δ) C (.var 2) (pt.ren (·+1)) := .var rfl (gt.weak k)
    have vh : GTyped g (k::Δ) C (.var 1) (pt.ren (·+1)) := .var rfl (gt.weak k)
    have vd : GTyped g (k::Δ) C (.var 0) d := .var rfl gd
    have sf : GTyped g (k::Δ) C (.spec (.var 2) (.var 0)) (.arr d (potential b)) := by
      rw [←allShiftSpec k (potential b)]; exact .spec vf (.var rfl hk)
    have sh : GTyped g (k::Δ) C (.spec (.var 1) (.var 0)) (.arr d (potential b)) := by
      rw [←allShiftSpec k (potential b)]; exact .spec vh (.var rfl hk)
    exact .lam gt (.lam gt (.gen hk (.lam gd (.app (.app j (.app sf vd)) (.app sh vd)))))
  | lam hkl h ih =>
    rename_i Δ k b l
    have hk := (allowedChildren hkl).1
    have hfrom : Graded g (k::Δ) (.app ((potential (.lam k b)).ren (·+1)) (.var 0)) l :=
      .app ((potentialGraded (.lam hkl h)).weak k) (.var rfl hk)
    have target := potentialGraded h
    have step : TyStep (.app ((potential (.lam k b)).ren (·+1)) (.var 0)) (potential b) := by
      have e := TyStep.beta k ((potential b).ren (upRen (·+1))) (.var 0)
      rw [upPlug] at e
      exact e
    have e : Conversion g (k::Δ) l _ _ := .edge step hfrom target
    exact .gen hk (.lam (dictGraded (.var rfl hk)) (.conv ih (dictConv e.symm)))
  | app hf ha iff ia =>
    rename_i Δ f a k l
    change GTyped g Δ (dictContext Δ) (.app (.spec (joinTerm f) (potential a)) (joinTerm a))
      (dict l (.app (potential f) (potential a)))
    have f' := GTyped.spec iff (potentialGraded ha)
    rw [arrowDictSpec] at f'
    exact .app f' ia

theorem inContextJoinG {g : Nat} (s : Signature) {t : Ty} {k : Kind} (h : Graded g s.kinds t k) :
    GTyped g s.kinds (targetContext s) (inContext s (joinTerm t)) (dict k (potential t)) := by
  apply (joinGTyped h).ren
  intro i A hi
  simp [targetContext,List.getElem?_append_right,hi]

theorem joinAtGTyped {g : Nat} {s : Signature} (hs : signatureOK g s=true) {p q : Term}
    (hp : GTyped g s.kinds (targetContext s) p (potential s.result))
    (hq : GTyped g s.kinds (targetContext s) q (potential s.result)) :
    GTyped g s.kinds (targetContext s) (joinAt s p q) (potential s.result) :=
  .app (.app (inContextJoinG s (signatureResult hs)) hp) hq

theorem assemblePotentialGTyped {g : Nat} {s : Signature} (r : Rule g s)
    (p : (i : Fin (premises s r.val).length) → Term)
    (h : ∀ i, GTyped g ((premises s r.val).get i).kinds
      (targetContext ((premises s r.val).get i)) (p i) (potential ((premises s r.val).get i).result)) :
    GTyped g s.kinds (targetContext s) (assemblePotential s r.val p) (potential s.result) := by
  obtain ⟨r,hr⟩ := r
  have hs : signatureOK g s = true := by simp [ruleCheck] at hr; exact hr.1.1
  have hpre : (premises s r).all (signatureOK g)=true := by simp [ruleCheck] at hr; exact List.all_eq_true.mpr hr.1.2
  have hl : localCheck g s r = true := by simp [ruleCheck] at hr; exact hr.2
  cases r with
  | var i =>
    have e : s.context[i]?=some s.result := by simpa [localCheck] using hl
    have hi : i<s.context.length := (List.getElem?_eq_some_iff.mp e).choose
    have ee : s.context[i]=s.result := by simpa [List.getElem?_eq_getElem hi] using e
    exact .var (by simp [targetContext,List.getElem?_append_left,hi,ee]) (potentialGraded (signatureResult hs))
  | lam a b =>
    simp [localCheck] at hl; rw [hl.1]
    exact .lam (potentialGraded (inferSound hl.2)) (h ⟨0,by simp [premises]⟩)
  | app a => exact .app (h ⟨0,by simp [premises]⟩) (h ⟨1,by simp [premises]⟩)
  | gen k b =>
    have hkg : AllowedKind g k := by
      have ga := signatureResult hs
      have e : s.result=.all k b := by simpa [localCheck] using hl
      rw [e] at ga
      cases ga with | all a _ => exact a
    simp [localCheck] at hl; rw [hl]
    let t := p ⟨0,by simp [premises]⟩
    have hbody : GTyped g (k::s.kinds) (targetContext ⟨k::s.kinds,s.context.map (fun a=>a.ren (·+1)),b⟩)
        t (potential b) := h ⟨0,by simp [premises]⟩
    have moved : GTyped g (k::s.kinds)
        (dict k (.var 0) :: (targetContext s).map (fun a=>a.ren (·+1)))
        (t.ren (moveDictionary s.context.length)) (potential b) := by
      apply hbody.ren
      intro i A hi
      rw [genContext] at hi
      rw [targetContextShift]
      simpa using moveDictionaryLookup ((s.context.map potential).map (fun a=>a.ren (·+1)))
        ((dictContext s.kinds).map (fun a=>a.ren (·+1))) (dict k (.var 0)) i A hi
    exact .gen hkg (.lam (dictGraded (.var rfl hkg)) moved)
  | spec k b a =>
    simp [localCheck] at hl; rw [hl.1]
    have ka := inferSound hl.2
    have hs := GTyped.spec (h ⟨0,by simp [premises]⟩) (potentialGraded ka)
    rw [specDict] at hs
    exact .app hs (inContextJoinG s ka)
  | conv a =>
    have premOK : signatureOK g ⟨s.kinds,s.context,a⟩=true := by simpa [premises] using hpre
    have ga := potentialGraded (signatureResult premOK)
    have gb := potentialGraded (signatureResult hs)
    simp [localCheck,reductionsExact] at hl
    have e : Conversion g s.kinds .star (potential a) (potential s.result) := by
      rcases hl with (eq|fwd)|rev
      · subst a; exact .refl gb
      · exact .edge (potentialStep fwd) ga gb
      · exact .symm (.edge (potentialStep rev) gb ga)
    exact .conv (h ⟨0,by simp [premises]⟩) e

#print axioms joinGTyped
#print axioms assemblePotentialGTyped
#print axioms joinAtGTyped
end NativeLongAsk.OrderGradedTyping
