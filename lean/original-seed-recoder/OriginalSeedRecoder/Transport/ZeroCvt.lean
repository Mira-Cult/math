import OriginalSeedRecoder.Transport.ZeroChange
import OriginalSeedRecoder.Transport.ZeroContext

/-! A conversion certificate is one packed quadruple of arithmetic
operands, a one-hole expression and a context index. Both orientations
of a displayed equation use the same witness. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
variable {M : Type} [Ops M] [Model M]

def cvt (x y f j : M) := pairN x (pairN y (pairN f j))

def oriented (g x y f j a b : M) :=
  (a = eqt x x ∧ b = token) ∨
  (a = eqt (sn x) (sn y) ∧ b = eqt x y) ∨
  (a = eqt (sn x) (number Z) ∧ b = bot) ∨
  (a = opened f (sum x (number Z)) ∧ b = opened f x) ∨
  (a = opened f (sum x (sn y)) ∧ b = opened f (sn (sum x y))) ∨
  (a = opened f (times x (number Z)) ∧ b = opened f (number Z)) ∨
  (a = opened f (times x (sn y)) ∧ b = opened f (sum (times x y) x)) ∨
  (At j g (eqt x y) ∧ a = opened f x ∧ b = opened f y)

def Cast (d g a b u : M) :=
  let x := F u
  let y := F (G u)
  let f := F (G (G u))
  let j := G (G (G u))
  Numeric d x ∧ Numeric d y ∧ (oriented g x y f j a b ∨ oriented g x y f j b a)

def castPlug (u i r : M) := cvt (machine.plug (F u) i r) (machine.plug (F (G u)) i r)
    (machine.plug (F (G (G u))) (S i) r) (G (G (G u)))

def NoBot (g : M) := ∀ j, ¬At j g bot

theorem cvtIff {d g x y f j a b : M} :
    Cast d g a b (cvt x y f j) ↔
    Numeric d x ∧ Numeric d y ∧ (oriented g x y f j a b ∨ oriented g x y f j b a) := by
  simp only [Cast,cvt,fstPair,sndPair]

theorem oriented.plug {g x y f j a b : M} (h : oriented g x y f j a b) (i r : M) :
    oriented (slots g i r) (machine.plug x i r) (machine.plug y i r)
      (machine.plug f (S i) r) j (machine.plug a i r) (machine.plug b i r) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨m,rfl,rfl⟩
  · exact .inl ⟨plugEqt ..,plugToken ..⟩
  · refine .inr (.inl ⟨?_,plugEqt ..⟩);rw [plugEqt,plugSn,plugSn]
  · refine .inr (.inr (.inl ⟨?_,plugBot ..⟩));rw [plugEqt,plugSn,Printer.plugNum]
  · refine .inr (.inr (.inr (.inl ⟨?_,plugOpened ..⟩)))
    rw [plugOpened,plugSum,Printer.plugNum]
  · refine .inr (.inr (.inr (.inr (.inl ⟨?_,?_⟩))))
    · rw [plugOpened,plugSum,plugSn]
    · rw [plugOpened,plugSn,plugSum]
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨?_,?_⟩)))))
    · rw [plugOpened,plugTimes,Printer.plugNum]
    · rw [plugOpened,Printer.plugNum]
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨?_,?_⟩))))))
    · rw [plugOpened,plugTimes,plugSn]
    · rw [plugOpened,plugSum,plugTimes]
  · have e := inSlots m i r
    rw [plugEqt] at e
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨e,plugOpened ..,plugOpened ..⟩))))))

theorem Cast.plug {d t g a b u i r : M} (h : Cast d g a b u) (c : Change d t i r) :
    Cast t (slots g i r) (machine.plug a i r) (machine.plug b i r) (castPlug u i r) := by
  apply cvtIff.mpr
  exact ⟨h.1.plug c,h.2.1.plug c,h.2.2.imp (fun h => h.plug _ _) (fun h => h.plug _ _)⟩

omit [Model M] in
theorem Cast.flip {d g a b u : M} (h : Cast d g a b u) : Cast d g b a u :=
  ⟨h.1,h.2.1,h.2.2.symm⟩

theorem oriented.closed {g x y f j a b : M}
    (h : oriented g x y f j a b) (xn : literal x) (yn : literal y) (safe : NoBot g) : a = b := by
  rw [xn,yn] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨m,rfl,rfl⟩
  · exact eqtSame _
  · rw [snN,snN]
    by_cases e : data x = data y
    · rw [e,eqtSame,eqtSame]
    · rw [eqtDiff (fun q => e (Equations.inj _ _ q)),eqtDiff e]
  · rw [snN,eqtDiff (Equations.nz _)]
  · rw [sumNN,addZ]
  · rw [snN,sumNN,sumNN,snN,addS]
  · rw [timesNN,prodZero]
  · rw [snN,timesNN,timesNN,sumNN,prodSucc]
  · by_cases e : data x = data y
    · rw [e]
    · rw [eqtDiff e] at m;exact False.elim (safe j m)

theorem Cast.closed {g a b u : M} (h : Cast Z g a b u) (safe : NoBot g) : a = b :=
  h.2.2.elim (fun k => k.closed h.1.closed h.2.1.closed safe)
    (fun k => (k.closed h.1.closed h.2.1.closed safe).symm)

#print axioms Cast.closed
#print axioms Cast.plug
end Aperture.PRA.Finite.Expr
