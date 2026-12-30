import OriginalSeedRecoder.Transport.ReviewCanonForm

/-! A primitive-recursive normalizer fixed point is inherited by each
    immediate subformula, including the body of a comprehension. Numeric
    term generation needs precisely the last inversion, not an extra test. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}

theorem norm28 (h : dataN 28 d = d) : normF (G (G (G d))) = G (G (G d)) := by
  have p := congrArg (fun z => G (G (G z))) h
  simp only [dataN,sndPair] at p;exact p
theorem norm28.left (h : dataN 28 d = d) : normT (F (G d)) = F (G d) := by
  have p := congrArg (fun z => F (G z)) h
  simp only [dataN,sndPair,fstPair] at p;exact p
theorem norm28.right (h : dataN 28 d = d) : normT (F (G (G d))) = F (G (G d)) := by
  have p := congrArg (fun z => F (G (G z))) h
  simp only [dataN,sndPair,fstPair] at p;exact p

theorem normPart {m : Nat} (lo : m ≤ 8) (h : normF (pairN (lit m) a) = pairN (lit m) a) :
    FormData m a = a := by
  rw [formShape lo,Checker.pairEq] at h
  exact h.2

theorem normNeg (h : normF (pairN (lit 3) a) = pairN (lit 3) a) : normF a = a :=
  normPart (by decide : 3 ≤ 8) h

theorem normImp (h : normF (bin 4 a b) = bin 4 a b) :
    normF a = a ∧ normF b = b := by
  have m := normPart (by decide : 4 ≤ 8) h
  simp only [FormData,fstPair,sndPair,Checker.pairEq] at m
  exact m

theorem normAnd (h : normF (bin 5 a b) = bin 5 a b) :
    normF a = a ∧ normF b = b := by
  have m := normPart (by decide : 5 ≤ 8) h
  simp only [FormData,fstPair,sndPair,Checker.pairEq] at m
  exact m

theorem normOr (h : normF (bin 6 a b) = bin 6 a b) :
    normF a = a ∧ normF b = b := by
  have m := normPart (by decide : 6 ≤ 8) h
  simp only [FormData,fstPair,sndPair,Checker.pairEq] at m
  exact m

theorem normAll (h : normF (bin 7 a b) = bin 7 a b) :
    normF b = b := by
  have m := normPart (by decide : 7 ≤ 8) h
  simp only [FormData,fstPair,sndPair,Checker.pairEq] at m
  exact m.2

theorem normEx (h : normF (bin 8 a b) = bin 8 a b) :
    normF b = b := by
  have m := normPart (by decide : 8 ≤ 8) h
  simp only [FormData,fstPair,sndPair,Checker.pairEq] at m
  exact m.2

theorem normNumChild (h : normT x = x) (e : F x = Z) : normN (G x) = G x := by
  have p := h
  conv at p =>
    lhs
    arg 1
    rw [←pair_decode x]
  rw [Checker.normTermM,e,condZ] at p
  have b := congrArg G p
  rw [sndPair] at b;exact b

theorem normMem (h : normF (bin 2 t (pairN x y)) = bin 2 t (pairN x y)) (e : F x = Z) :
    normN (G x) = G x := by
  have m := normPart (by decide : 2 ≤ 8) h
  simp only [FormData,fstPair,sndPair,Checker.pairEq] at m
  exact normNumChild m.2.1 e


theorem normEx' (h : lit 8 ≤ₚ r)
    (a : normF (pairN r (pairN t x)) = pairN r (pairN t x)) : normF x = x := by
  obtain ⟨i,b,rfl⟩ := Checker.formTag _ _ a
  have e : i = 8 := by
    by_cases q : i = 8
    · exact q
    exfalso
    have l := Exec.ltLit (M:=M) (show i < 8 by omega)
    exact ltNe (leTrans l h) rfl
  subst i
  exact normEx a

#print axioms normEx'
#print axioms normMem
#print axioms norm28
end Relay
end Aperture.PRA.Finite.Expr.Plain
