import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaMobile
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! Inserting one physical binder shifts exposed slot ages but not a
saved name's private de Bruijn variables. -/

def later (z i : M) := less i z i (S i)
def ageChild (u : M) := eqv (head (F u)) (tagAt 1 O) (S (G u)) (G u)
def ageBody (x z l r : M) :=
  eqv (head x) (tagAt 1 Z) (arrow l r)
    (eqv (head x) (tagAt 1 O) (uni l)
      (eqv (F (head x)) (lit 4) (tagged (colour x) (later z (age x)) (lo x)) x))
def ageFinish (u : M) := ageBody (F (F u)) (G (F u)) (F (G u)) (G (G u))
def ageRec : Recursor := ⟨Z,ageChild sym,G sym,ageFinish sym⟩
def ageShift (z x : M) := ageRec.go x z

declare_model_quote qageShift for ageShift [a, b] at v

theorem ageFinishE (u : M) : at1 (ageFinish sym) u = ageFinish u := by
  simp only [ageFinish,ageBody,later,omega_quote]

theorem ageChildE (u : M) : at1 (ageChild sym) u = ageChild u := by
  simp only [ageChild,omega_quote]

theorem ageTree (z t a b : M) : ageShift z (tree t a b) =
    ageBody (tree t a b) z
      (ageShift (eqv t (tagAt 1 O) (S z) z) a) (ageShift z b) := by
  unfold ageShift
  rw [Recursor.fork,show ageRec.join = ageFinish sym from rfl,
    show ageRec.leftEnv = ageChild sym from rfl,show ageRec.rightEnv = G sym from rfl,
    ageFinishE,ageChildE,quoteG,qSym]
  simp only [ageFinish,ageChild,tagTree,fstPair,sndPair]

theorem ageRigid (z a : M) : ageShift z (rigid a) = rigid a := by
  simp only [rigid,ageTree,ageBody,tagTree,eqvTags,show (3:Nat) ≠ 1 by decide,↓reduceIte]
  simp only [tagAt,fstPair,Exec.eqvLit,show (3:Nat) ≠ 4 by decide,↓reduceIte]

theorem ageTagged (z c i a : M) : ageShift z (tagged c i a) = tagged c (later z i) a := by
  simp only [tagged,ageTree,ageBody,tagTree,eqvTags,show (4:Nat) ≠ 1 by decide,↓reduceIte]
  simp only [colour,age,tagTree,tagAt,fstPair,sndPair,loTree,eqvHit _ _ rfl]

theorem ageArrow (z a b : M) : ageShift z (arrow a b) = arrow (ageShift z a) (ageShift z b) := by
  rw [arrow,ageTree,eqvMiss _ _ arU,ageBody,tagTree,eqvHit _ _ rfl]

theorem ageUni (z a : M) : ageShift z (uni a) = uni (ageShift (S z) a) := by
  rw [uni,ageTree,eqvHit _ _ rfl,ageBody,tagTree,eqvMiss _ _ (Ne.symm arU),eqvHit _ _ rfl]

theorem mobileValid {z x : M} (h : mobile z x) : valid x := by
  apply byMobile (fun a _ _ => valid a) (by unfold valid mobile mobileN;cert_matrix)
    (fun _ t => t) (by cert_matrix) _ _ _ _ h Z
  · intro a z e; exact mobileRigid _ _
  · intro c i a z e _
    exact (mobileTagged ..).mpr (.inr (Equations.nz _))
  · intro a b z e _ _ u v
    exact (mobileArrow ..).mpr ⟨u,v⟩
  · intro a z e _ u;exact (mobileUni ..).mpr u

theorem heightAge {x : M} (h : valid x) (z : M) : height (ageShift z x) = height x := by
  refine byMobile (fun a _ j => height (ageShift j a) = height a)
    (by unfold height ageShift;cert_matrix)
    (fun t j => eqv t (tagAt 1 O) (S j) j)
    ⟨eqv (F sym) (tagAt 1 O) (S (G sym)) (G sym),by intro u;simp only [omega_quote]⟩ ?_ ?_ ?_ ?_ h z
  · intro a k j;rw [ageRigid]
  · intro c i a k j _;rw [ageTagged,heightTagged,heightTagged]
  · intro a b k j _ _ u v
    rw [eqvMiss _ _ arU] at u v
    rw [ageArrow,heightArrow,heightArrow,u,v]
  · intro a k j _ u
    rw [eqvHit _ _ rfl] at u
    rw [ageUni,heightUni,heightUni,u]

/-! A single change-of-label operation covers hereditary
substitution and pure variable raising. -/
def changeAt (t x : M) :=
  cond (F t) (machine.plug x (F (G t)) (G (G t))) (machine.shift x (F (G t)) (G (G t)))
def changeUp (t : M) := pairN (F t) (pairN (S (F (G t))) (G (G t)))
def plugging (i a : M) := pairN Z (pairN i a)
def raising (i a : M) := pairN O (pairN i a)

theorem changePlug (i a x : M) : changeAt (plugging i a) x = machine.plug x i a := by
  simp only [plugging,changeAt,fstPair,sndPair,condZ]
theorem changeShift (i a x : M) : changeAt (raising i a) x = machine.shift x i a := by
  simp only [raising,changeAt,fstPair,sndPair,O,condS]

theorem changeRigid (t a : M) : changeAt t (rigid a) = rigid (changeAt t a) := by
  simp only [changeAt,plugRigid,shiftRigid]
  by_cases u : F t = Z
  · rw [u,condZ,condZ]
  · rw [← pos u,condS,condS]

theorem changeTagged (t c i a : M) :
    changeAt t (tagged c i a) = tagged c i (changeAt t a) := by
  simp only [changeAt,plugTagged,shiftTagged]
  by_cases u : F t = Z
  · rw [u,condZ,condZ]
  · rw [← pos u,condS,condS]

theorem changeArrow (t a b : M) :
    changeAt t (arrow a b) = arrow (changeAt (changeUp t) a) (changeAt (changeUp t) b) := by
  simp only [changeAt,plugArrow,shiftArrow,changeUp,fstPair,sndPair]
  by_cases u : F t = Z
  · rw [u,condZ,condZ,condZ]
  · rw [← pos u,condS,condS,condS]

theorem changeUni (t a : M) :
    changeAt t (uni a) = uni (changeAt (changeUp t) a) := by
  simp only [changeAt,plugUni,shiftUni,changeUp,fstPair,sndPair]
  by_cases u : F t = Z
  · rw [u,condZ,condZ]
  · rw [← pos u,condS,condS]

declare_model_quote qchangeAt for changeAt [t, x] unfolding [changeAt, Printer.plug, Printer.shift, Printer.act]

@[omega_quote] theorem qchangeUp (t : PR 1) (u : M) :
    at1 (changeUp t) u = changeUp (at1 t u) := by simp only [changeUp,omega_quote]

theorem changeLaws {z x : M} (h : mobile z x) (t : M) :
    mobile z (changeAt t x) ∧ height (changeAt t x) = height x ∧
      changeAt t (ageShift z x) = ageShift z (changeAt t x) := by
  refine byMobile (fun a k j => mobile k (changeAt j a) ∧ height (changeAt j a) = height a ∧
      changeAt j (ageShift k a) = ageShift k (changeAt j a))
    (by unfold mobile mobileN height ageShift changeAt Printer.plug Printer.shift Printer.act;cert_matrix)
    (fun _ j => changeUp j)
    ⟨changeUp (G sym),by intro u;simp only [omega_quote]⟩ ?_ ?_ ?_ ?_ h t
  · intro a k j
    rw [changeRigid,ageRigid,ageRigid,heightRigid,heightRigid,changeRigid]
    exact ⟨mobileRigid ..,rfl,rfl⟩
  · intro c i a k j e
    rw [changeTagged,ageTagged,ageTagged,heightTagged,heightTagged,changeTagged]
    exact ⟨(mobileTagged ..).mpr e,rfl,rfl⟩
  · intro a b k j _ _ u v
    rw [changeArrow,mobileArrow,heightArrow,heightArrow,ageArrow,ageArrow,changeArrow,
      u.2.1,v.2.1,u.2.2,v.2.2]
    exact ⟨⟨u.1,v.1⟩,rfl,rfl⟩
  · intro a k j _ u
    rw [changeUni,mobileUni,heightUni,heightUni,ageUni,ageUni,changeUni,u.2.1,u.2.2]
    exact ⟨(mobileSucc ..).mp u.1,rfl,rfl⟩


theorem mobilePlug {z x : M} (h : mobile z x) (i a : M) :
    mobile z (machine.plug x i a) := by
  simpa only [changePlug] using (changeLaws h (plugging i a)).1

theorem mobileShift {z x : M} (h : mobile z x) (i a : M) :
    mobile z (machine.shift x i a) := by
  simpa only [changeShift] using (changeLaws h (raising i a)).1

theorem heightPlug {x : M} (h : valid x) (i a : M) :
    height (machine.plug x i a) = height x := by
  simpa only [changePlug] using (changeLaws h (plugging i a)).2.1

theorem heightShift {x : M} (h : valid x) (i a : M) :
    height (machine.shift x i a) = height x := by
  simpa only [changeShift] using (changeLaws h (raising i a)).2.1

theorem agePlug {z x : M} (h : mobile z x) (i a : M) :
    machine.plug (ageShift z x) i a = ageShift z (machine.plug x i a) := by
  simpa only [changePlug] using (changeLaws h (plugging i a)).2.2

theorem ageDeBruijn {z x : M} (h : mobile z x) (i a : M) :
    machine.shift (ageShift z x) i a = ageShift z (machine.shift x i a) := by
  simpa only [changeShift] using (changeLaws h (raising i a)).2.2

#print axioms changeLaws
#print axioms heightAge
end Aperture.PRA.Finite.Expr
