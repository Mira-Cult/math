import OrdinalAnalysisAdaptersGroundReaderFunctional436.PrimitiveMajorization
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ground.Elementary
open Aperture.Bridge Aperture.Code Ground.RelativeFrontend Functional

def recMajor {Γ : List Ty} (n z : Term Γ .nat) (s : Term Γ (.arr .nat (.arr .nat .nat))) :=
  let r : Ren Γ (.nat::.nat::Γ):=fun {_} i=>.there (.there i)
  Term.recN n (bin plus n z) (.lam (.lam
    (bin plus (.var (.there .here)) (.app (.app (s.rename r) (.var (.there .here))) (n.rename r)))))

def foldMajor (N Z : Nat) (S : Nat→Nat→Nat) : Nat→Nat :=
  iterate (fun a=>a+S a N) (N+Z)

theorem recMajorDen {Γ : List Ty} (n z : Term Γ .nat) (s : Term Γ (.arr .nat (.arr .nat .nat)))
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (recMajor n z s).den f ρ=foldMajor (n.den f ρ) (z.den f ρ) (s.den f ρ) (n.den f ρ) := by
  let N:=n.den f ρ
  let Z:=z.den f ρ
  let S:=s.den f ρ
  let r : Ren Γ (.nat::.nat::Γ):=fun {_} i=>.there (.there i)
  have step (i a : Nat) :
      (bin plus (.var (.there .here)) (.app (.app (s.rename r) (.var (.there .here))) (n.rename r))).den f
        (extendD (A:=.nat) (extendD (A:=.nat) ρ a) i)=a+S a N := by
    rw [plusDen]
    change a+(s.rename r).den f (extendD (extendD ρ a) i) a
      ((n.rename r).den f (extendD (extendD ρ a) i))=_
    rw [Term.rename_den r s f ρ _ (fun {_} _=>rfl),Term.rename_den r n f ρ _ (fun {_} _=>rfl)]
  unfold recMajor
  change Nat.rec (motive:=fun _=>Nat) ((bin plus n z).den f ρ)
    (fun i a=>(bin plus (.var (.there .here)) (.app (.app (s.rename r) (.var (.there .here))) (n.rename r))).den f
        (extendD (A:=.nat) (extendD (A:=.nat) ρ a) i)) N = _
  rw [plusDen]
  change Nat.rec (motive:=fun _=>Nat) (N+Z) _ N=_
  simp only [step,foldMajor]
  have aux (k : Nat) : Nat.rec (motive:=fun _=>Nat) (N+Z) (fun _ a=>a+S a N) k=
      iterate (fun a=>a+S a N) (N+Z) k := by
    induction k with
    | zero=>rfl
    | succ k ih=>change _+S _ N=_+S _ N; rw [ih]
  exact aux N

theorem foldMajorInflates (N Z : Nat) (S : Nat→Nat→Nat) (i : Nat) :
    N≤foldMajor N Z S i := by
  unfold foldMajor
  exact Nat.le_trans (Nat.le_add_right _ _) (iterateInflate _ (fun _=>Nat.le_add_right _ _) _ _)

theorem foldMajorCount (N Z : Nat) (S : Nat→Nat→Nat) {i j : Nat} (h : i≤j) :
    foldMajor N Z S i≤foldMajor N Z S j :=
  iterateCountMono _ (fun _=>Nat.le_add_right _ _) _ _ _ h

theorem recRawBound (n z N Z : Nat) (s S : Nat→Nat→Nat)
    (hn : n≤N) (hz : z≤Z) (hs : Strong (.arr .nat (.arr .nat .nat)) s S) :
    Nat.rec (motive:=fun _=>Nat) z (fun i a=>s a i) n≤foldMajor N Z S N := by
  have aux : ∀ k≤N,Nat.rec (motive:=fun _=>Nat) z (fun i a=>s a i) k≤foldMajor N Z S k := by
    intro k
    induction k with
    | zero=>intro _; exact Nat.le_trans hz (Nat.le_add_left _ _)
    | succ k ih=>
      intro hk
      have prev:=ih (by omega)
      have stepBound:=strongApp (strongApp hs prev) (show k≤N by omega)
      change s (Nat.rec (motive:=fun _=>Nat) z (fun i a=>s a i) k) k≤S (foldMajor N Z S k) N at stepBound
      change s (Nat.rec (motive:=fun _=>Nat) z (fun i a=>s a i) k) k≤
        foldMajor N Z S k+S (foldMajor N Z S k) N
      exact Nat.le_trans stepBound (Nat.le_add_left _ _)
  exact Nat.le_trans (aux n hn) (foldMajorCount N Z S hn)

theorem recMajorCompare (n z N Z : Nat) (s S : Nat→Nat→Nat)
    (hn : n≤N) (hz : z≤Z) (hs : Strong (.arr .nat (.arr .nat .nat)) s S) :
    foldMajor n z s n≤foldMajor N Z S N := by
  have aux (k : Nat) : foldMajor n z s k≤foldMajor N Z S k := by
    induction k with
    | zero=>exact Nat.add_le_add hn hz
    | succ k ih=>
      have h:=strongApp (strongApp hs ih) hn
      change s (foldMajor n z s k) n≤S (foldMajor N Z S k) N at h
      exact Nat.add_le_add ih h
  exact Nat.le_trans (aux n) (foldMajorCount N Z S hn)

#print axioms recRawBound
#print axioms recMajorCompare
end Ground.Elementary
