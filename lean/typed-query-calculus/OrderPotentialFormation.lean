import OrderPotentialTerms

set_option autoImplicit false
namespace NativeLongAsk
namespace OrderFormation
open OrderPotential

def targetContext (s : Signature) : List Ty :=
  s.context.map potential ++ dictContext s.kinds

def moveDictionary (m i : Nat) : Nat :=
  if i < m then i+1 else if i=m then 0 else i

theorem moveDictionaryLookup (xs ys : List Ty) (d : Ty) (i : Nat) (a : Ty)
    (h : (xs ++ d::ys)[i]? = some a) :
    (d::xs++ys)[moveDictionary xs.length i]? = some a := by
  unfold moveDictionary
  split
  next hi =>
    simp [List.getElem?_append_left, hi] at h ⊢
    exact h
  next hi =>
    split
    next eq =>
      subst i
      simpa [List.getElem?_append_right] using h
    next neq =>
      have gt : xs.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hi) (Ne.symm neq)
      cases i with
      | zero => omega
      | succ j =>
        have le : xs.length ≤ j := Nat.le_of_lt_succ gt
        rw [List.getElem?_append_right (by omega)] at h
        have eq : j+1-xs.length = (j-xs.length)+1 := by omega
        rw [eq] at h
        simpa [List.getElem?_append_right, le] using h

theorem genContext (s : Signature) (k : Kind) (b : Ty) :
    targetContext ⟨k::s.kinds,s.context.map (fun a=>a.ren (·+1)),b⟩ =
      (s.context.map potential).map (fun a=>a.ren (·+1)) ++
        dict k (.var 0) :: (dictContext s.kinds).map (fun a=>a.ren (·+1)) := by
  simp [targetContext, dictContext, List.map_map, potentialRen]

theorem targetContextShift (s : Signature) :
    (targetContext s).map (fun a=>a.ren (·+1)) =
      (s.context.map potential).map (fun a=>a.ren (·+1)) ++
      (dictContext s.kinds).map (fun a=>a.ren (·+1)) := by
  simp [targetContext]

def inContext (s : Signature) (t : Term) : Term :=
  t.ren (fun i => s.context.length+i)

theorem inContextTyped (s : Signature) {t : Term} {a : Ty}
    (h : Typed s.kinds (dictContext s.kinds) t a) :
    Typed s.kinds (targetContext s) (inContext s t) a := by
  apply typedRen h
  intro i A hi
  simp [targetContext, List.getElem?_append_right, hi]

theorem inContextJoin (s : Signature) {t : Ty} {k : Kind} (h : Kinded s.kinds t k) :
    Typed s.kinds (targetContext s) (inContext s (joinTerm t)) (dict k (potential t)) :=
  inContextTyped s (joinTyped h)

def joinAt (s : Signature) (p q : Term) : Term :=
  .app (.app (inContext s (joinTerm s.result)) p) q

theorem joinAtTyped {g : Nat} {s : Signature} (hs : signatureOK g s = true)
    {p q : Term} (hp : Typed s.kinds (targetContext s) p (potential s.result))
    (hq : Typed s.kinds (targetContext s) q (potential s.result)) :
    Typed s.kinds (targetContext s) (joinAt s p q) (potential s.result) :=
  .app (.app (inContextJoin s (signatureResult hs).kinded) hp) hq

theorem joinAtPure (s : Signature) {p q : Term} (hp : Pure p) (hq : Pure q) :
    Pure (joinAt s p q) :=
  .app (.app (pureRen (joinPure _) _) hp) hq

theorem specDict (k : Kind) (b a : Ty) :
    (Ty.arr (dict k (.var 0)) (potential b)).plug (potential a) =
      .arr (dict k (potential a)) (potential (b.plug a)) := by
  change Ty.arr ((dict k (.var 0)).plug (potential a))
    ((potential b).plug (potential a)) = _
  rw [dictPlug, potentialPlug]
  rfl

/-- The actual potential rule term, operating on already aggregated
premise terms. No source-expression roster occurs. -/
def assemblePotential (s : Signature) (r : Shape) :
    ((i : Fin (premises s r).length) → Term) → Term :=
  match r with
  | .var i => fun _=>.var i
  | .lam a _ => fun p=>.lam (potential a) (p ⟨0,by simp [premises]⟩)
  | .app _ => fun p=>.app (p ⟨0,by simp [premises]⟩) (p ⟨1,by simp [premises]⟩)
  | .gen k _ => fun p=>.gen k (.lam (dict k (.var 0))
      ((p ⟨0,by simp [premises]⟩).ren (moveDictionary s.context.length)))
  | .spec _ _ a => fun p=>.app (.spec (p ⟨0,by simp [premises]⟩) (potential a))
      (inContext s (joinTerm a))
  | .conv _ => fun p=>p ⟨0,by simp [premises]⟩

theorem assemblePotentialPure (s : Signature) (r : Shape)
    (p : (i : Fin (premises s r).length) → Term)
    (h : ∀ i, Pure (p i)) : Pure (assemblePotential s r p) := by
  cases r with
  | var => exact .var _
  | lam => exact .lam (h ⟨0,by simp [premises]⟩)
  | app => exact .app (h ⟨0,by simp [premises]⟩) (h ⟨1,by simp [premises]⟩)
  | gen => exact .gen (.lam (pureRen (h ⟨0,by simp [premises]⟩) _))
  | spec => exact .app (.spec (h ⟨0,by simp [premises]⟩)) (pureRen (joinPure _) _)
  | conv => exact h ⟨0,by simp [premises]⟩

theorem assemblePotentialTyped {g : Nat} {s : Signature} (r : Rule g s)
    (p : (i : Fin (premises s r.val).length) → Term)
    (h : ∀ i, Typed ((premises s r.val).get i).kinds
      (targetContext ((premises s r.val).get i)) (p i)
      (potential ((premises s r.val).get i).result)) :
    Typed s.kinds (targetContext s) (assemblePotential s r.val p) (potential s.result) := by
  obtain ⟨r,hr⟩ := r
  have hs : signatureOK g s = true := by simp [ruleCheck] at hr; exact hr.1.1
  have hlocal : localCheck g s r = true := by simp [ruleCheck] at hr; exact hr.2
  cases r with
  | var i =>
    have e : s.context[i]? = some s.result := by simpa [localCheck] using hlocal
    have hi : i<s.context.length := List.getElem?_eq_some_iff.mp e |>.choose
    apply Typed.var
    have ee : s.context[i] = s.result := by
      simpa [List.getElem?_eq_getElem hi] using e
    simp [targetContext, List.getElem?_append_left, hi, ee]
  | lam a b =>
    simp [localCheck] at hlocal
    rw [hlocal.1]
    exact .lam (potentialKinded (inferSound hlocal.2).kinded) (h ⟨0,by simp [premises]⟩)
  | app a =>
    exact .app (h ⟨0,by simp [premises]⟩) (h ⟨1,by simp [premises]⟩)
  | gen k b =>
    simp [localCheck] at hlocal
    rw [hlocal]
    let t := p ⟨0,by simp [premises]⟩
    have hbody : Typed (k::s.kinds)
        (targetContext ⟨k::s.kinds,s.context.map (fun a=>a.ren (·+1)),b⟩) t (potential b) :=
      h ⟨0,by simp [premises]⟩
    have moved : Typed (k::s.kinds)
        (dict k (.var 0) :: (targetContext s).map (fun a=>a.ren (·+1)))
        (t.ren (moveDictionary s.context.length)) (potential b) := by
      apply typedRen hbody
      intro i A hi
      rw [genContext] at hi
      rw [targetContextShift]
      have q := moveDictionaryLookup
        ((s.context.map potential).map (fun a=>a.ren (·+1)))
        ((dictContext s.kinds).map (fun a=>a.ren (·+1))) (dict k (.var 0)) i A hi
      simpa using q
    exact .gen (.lam (dictKinded (.var rfl)) moved)
  | spec k b a =>
    simp [localCheck] at hlocal
    rw [hlocal.1]
    have ka := (inferSound hlocal.2).kinded
    have hs := Typed.spec (h ⟨0,by simp [premises]⟩) (potentialKinded ka)
    rw [specDict] at hs
    exact .app hs (inContextJoin s ka)
  | conv a =>
    simp [localCheck, reductionsExact] at hlocal
    have e : TyEq a s.result := by
      rcases hlocal with (eq|fwd)|rev
      · subst a; exact .refl _
      · exact .edge fwd
      · exact .symm (.edge rev)
    exact .conv (h ⟨0,by simp [premises]⟩) (potentialEq e)
      (potentialKinded (signatureResult hs).kinded)

#print axioms assemblePotentialTyped
#print axioms assemblePotentialPure
end OrderFormation
end NativeLongAsk
