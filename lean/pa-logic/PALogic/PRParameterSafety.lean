import PALogic.PRPositiveComposition
/-! Generic capture-safety for a parameter below the fresh binder
maximum of the actual positive-composition PR graph compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation
open PALogic.Spec.PA PALogic.PAControls Aperture.Bridge
open PALogic.Spec.TraceEncoding

private theorem quantifySafe (lo m x y : Nat) (p : Form) (h : y<lo)
    (pSafe : SafeSubst x (.var y) p) :
    SafeSubst x (.var y) (quantify lo m p) := by
  induction m generalizing lo with
  | zero=>exact pSafe
  | succ m ih=>
    simp [quantify,Form.ex,SafeSubst,Term.vars,show lo≠y from by omega,ih (lo+1) (by omega)]

private theorem conjListSafe (ps : List Form) (x y : Nat)
    (h : ∀ p∈ps,SafeSubst x (.var y) p) : SafeSubst x (.var y) (conjList ps) := by
  induction ps with
  | nil=>trivial
  | cons a ps ih =>
    cases ps with
    | nil => exact h a (by simp)
    | cons b qs =>
      exact ⟨h a (by simp),ih (fun p hp=>h p (List.mem_cons_of_mem _ hp))⟩

theorem compileSafeBelow {n : Nat} (p : PR n) (hp : PositiveComp p)
    (ts : Fin n→Term) (out : Term) (x y : Nat) (h11 : y≠11)
    (hy : y<bound ts out) :
    SafeSubst x (.var y) (compile p ts out) := by
  induction p generalizing out with
  | zero => trivial
  | succ => trivial
  | proj _ => trivial
  | @comp n m b gs ih jh =>
    obtain ⟨hm,hb,hg⟩ := hp
    let lo := bound ts out
    let zs : Fin m→Term := fun i=>.var (lo+i.val)
    have hiF : y<bound zs out := by
      have hh := boundArg zs out (⟨0,hm⟩ : Fin m) lo (by simp [zs,Term.vars])
      change y<lo at hy
      omega
    have hiG (i : Fin m) : y<bound ts (zs i) := by
      have hh := boundOut ts (zs i) (lo+i.val) (by simp [zs,Term.vars])
      change y<lo at hy
      omega
    change SafeSubst x (.var y) (quantify lo m (.and (conjList (List.ofFn fun i=>compile (gs i) ts (zs i))) (compile b zs out)))
    apply quantifySafe _ _ _ _ _ hy
    constructor
    · apply conjListSafe
      intro p e
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
      exact jh i (hg i) ts (zs i) (hiG i)
    · exact ih hb zs out hiF
  | @recN n b r ih jh =>
    obtain ⟨hb,hr⟩ := hp
    let lo := bound ts out
    let args : Fin (n+2)→Term := Fin.cases (.var (lo+3)) (Fin.cases (.var (lo+2)) (fun i=>ts i.succ))
    have hiB : y<bound (fun i : Fin n=>ts i.succ) (.var (lo+3)) := by
      have z := boundOut (fun i : Fin n=>ts i.succ) (.var (lo+3)) (lo+3) (by simp [Term.vars])
      change y<lo at hy
      omega
    have hiR : y<bound args (.var (lo+4)) := by
      have z := boundOut args (.var (lo+4)) (lo+4) (by simp [Term.vars])
      change y<lo at hy
      omega
    have ne (i : Nat) : bound ts out+i≠y := by omega
    have ne0 : bound ts out≠y := by omega
    simp [compile,recSyntax,Form.ex,Form.and,Form.bAll,Form.bEx,SafeSubst,Term.vars,
      betaForm,Ne.symm h11,ne,ne0]
    exact Or.inr (Or.inr ⟨Or.inr (ih hb (fun i : Fin n=>ts i.succ) (.var (lo+3)) hiB),
      Or.inr (Or.inr (Or.inr (jh hr args (.var (lo+4)) hiR)))⟩)

#print axioms compileSafeBelow
end PALogic.PRRepresentation
