import OrdinalAnalysisAdaptersGroundReaderFunctional436.RPRInElementary
import OrdinalAnalysisAdaptersGroundReaderFunctional436.StrongMajorization
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary
open Aperture.Bridge Aperture.Code Aperture.Batch Ground.Small.Op Ground.RelativeFrontend Ground.Elementary.Functional

def sumTerm {Γ : List Ty} : (n : Nat)→(Fin n→Term Γ .nat)→Term Γ .nat
  | 0,_=>.zero
  | n+1,ts=>bin plus (ts 0) (sumTerm n (fun i=>ts i.succ))
theorem plusDen {Γ : List Ty} (a b : Term Γ .nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (bin plus a b).den f ρ=a.den f ρ+b.den f ρ := by
  rw [bin_den,runPlus,Nat.add_comm]

theorem sumTermCovers {Γ : List Ty} (n : Nat) (ts : Fin n→Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) (i : Fin n) : (ts i).den f ρ≤(sumTerm n ts).den f ρ := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    rw [sumTerm,plusDen]
    refine Fin.cases ?_ (fun j=>?_) i
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih (fun i=>ts i.succ) j) (Nat.le_add_left _ _)

theorem sumTermCompare {Γ : List Ty} (n : Nat) (ts : Fin n→Term Γ .nat)
    (f g : Nat→Nat) (ρ δ : DEnv Γ) (h : ∀ i,(ts i).den f ρ≤(ts i).den g δ) :
    (sumTerm n ts).den f ρ≤(sumTerm n ts).den g δ := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    rw [sumTerm,plusDen,plusDen]
    exact Nat.add_le_add (h 0) (ih (fun i=>ts i.succ) (fun i=>h i.succ))

def primitiveMajor {Γ : List Ty} {n : Nat} (p : PR n) (ts : Fin n→Term Γ .nat) : Term Γ .nat :=
  fromRPR (.lam .zero) (majorize (RPR.embed p)) (fun _=>sumTerm n ts)

theorem primitiveMajorDen {Γ : List Ty} {n : Nat} (p : PR n) (ts : Fin n→Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (primitiveMajor p ts).den f ρ=val (majorize (RPR.embed p)) (fun _=>0) ((sumTerm n ts).den f ρ) := by
  unfold primitiveMajor val
  rw [fromRPR_den]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) i

theorem primitiveMajorBound {Γ : List Ty} {n : Nat} (p : PR n)
    (ts us : Fin n→Term Γ .nat) (f g : Nat→Nat) (ρ δ : DEnv Γ)
    (h : ∀ i,(ts i).den f ρ≤(us i).den g δ) :
    (Term.prim p ts).den f ρ≤(primitiveMajor p us).den g δ := by
  rw [primitiveMajorDen]
  change p.eval (fun i=>(ts i).den f ρ)≤_
  rw [←RPR.embed_eval p (fun _=>0)]
  exact majorBound (RPR.embed p) (fun _=>0) (fun _=>0) (fun _ _ _=>Nat.le_refl _)
    (fun _=>Nat.le_refl _) _ _ (fun i=>Nat.le_trans (h i) (sumTermCovers n us g δ i))

theorem primitiveMajorCompare {Γ : List Ty} {n : Nat} (p : PR n)
    (ts : Fin n→Term Γ .nat) (f g : Nat→Nat) (ρ δ : DEnv Γ)
    (h : ∀ i,(ts i).den f ρ≤(ts i).den g δ) :
    (primitiveMajor p ts).den f ρ≤(primitiveMajor p ts).den g δ := by
  rw [primitiveMajorDen,primitiveMajorDen]
  exact majorMonotone (RPR.embed p) (fun _=>0) (fun _ _ _=>Nat.le_refl _) _ _
    (sumTermCompare n ts f g ρ δ h)

#print axioms primitiveMajorBound
#print axioms primitiveMajorCompare
end Ground.Elementary
