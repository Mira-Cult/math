import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaAndSound
import ArithmeticCoding.IndexedCourse
/-! Build a finite table of elementary numerical receipts with scalar
recursion. The reverse word layout is the existing indexed-course
ABI; lookup uses the literal PR program for every input code. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

def tableStep {Γ} (g : Term Γ FTy) : Term Γ (.arr .nat (.arr .nat .nat)) :=
  .lam (.lam (.app .succ (bin (pair (.proj 0) (.proj 1))
    (.app (g.rename (fun {_} i=>.there (.there i))) (.var .here)) (.var (.there .here)))))

def tableCode {Γ} (n : Term Γ .nat) (g : Term Γ FTy) : Term Γ .nat :=
  .recN n .zero (tableStep g)

def revTable (g : Nat→Nat) : Nat→List Nat
  | 0=>[]
  | n+1=>g n::revTable g n

theorem revTableAt (g : Nat→Nat) (n i : Nat) (h : i<n) :
    (revTable g n)[n-1-i]?=some (g i) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases e:n=i
    · subst i; simp [revTable]
    · have h' : i<n:=by omega
      have eq : n+1-1-i=(n-1-i)+1:=by omega
      rw [eq]
      exact ih h'

theorem tableStepExact {Γ} (g : Term Γ FTy) (f : Nat→Nat) (ρ : DEnv Γ) (z i : Nat) :
    (tableStep g).den f ρ z i=encode (g.den f ρ i) z+1 := by
  let r : Ren Γ (.nat::.nat::Γ):=fun {_} j=>.there (.there j)
  let δ : DEnv (.nat::.nat::Γ):=extendD (extendD ρ z) i
  change (bin (pair (.proj 0) (.proj 1)) (.app (g.rename r) (.var .here)) (.var (.there .here))).den f δ+1=_
  rw [bin_den]
  change test (pair (.proj 0) (.proj 1)) ((g.rename r).den f δ i) z+1=_
  rw [Term.rename_den r g f ρ δ (fun {_} _=>rfl)]
  unfold test
  rw [runPair]
  rfl

theorem tableCodeExact {Γ} (n : Term Γ .nat) (g : Term Γ FTy) (f : Nat→Nat) (ρ : DEnv Γ) :
    (tableCode n g).den f ρ=pack (revTable (g.den f ρ) (n.den f ρ)) := by
  unfold tableCode
  change Nat.rec (motive:=fun _=>Nat) 0 (fun i z=>(tableStep g).den f ρ z i) (n.den f ρ)=_
  have eq : (fun i z=>(tableStep g).den f ρ z i)=fun i z=>encode (g.den f ρ i) z+1:=by
    funext i z;exact tableStepExact g f ρ z i
  rw [eq]
  generalize n.den f ρ=N
  induction N with
  | zero=>rfl
  | succ N ih=>simp [revTable,pack,ih]

def lookupCode {Γ} (z n i : Term Γ .nat) : Term Γ .nat :=
  .prim (lookupPrev (.proj 0) (.proj 1) (.proj 2) : PR 3)
    (Fin.cases z (Fin.cases n (fun _=>i)))

def tableLookup (z n i : Nat) : Nat := ((unpack z)[n-1-i]?).getD 0

theorem lookupCodeExact {Γ} (z n i : Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (lookupCode z n i).den f ρ=tableLookup (z.den f ρ) (n.den f ρ) (i.den f ρ) := by
  unfold lookupCode tableLookup
  change (lookupPrev (.proj 0) (.proj 1) (.proj 2) : PR 3).eval _=_
  rw [lookupPrevExact]
  rfl

theorem tableLookupExact (g : Nat→Nat) (n i : Nat) (h : i<n) :
    tableLookup (pack (revTable g n)) n i=g i := by
  unfold tableLookup
  rw [unpack_pack,revTableAt g n i h]
  rfl

#print axioms tableCodeExact
#print axioms tableLookupExact
end Ground.Elementary.Functional
