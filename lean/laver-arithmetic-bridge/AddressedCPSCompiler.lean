import NativeChurchBuilders
import AddressedGradePrune

/-! Literal typed CPS translation of the original addressed source
program. The data-valued compiler consumes the actual Check tree;
it constructs a NativeLongAsk term and its RawTypedFwd typing proof.
The external oracle is still an explicit native argument; implementing
it with a chronological checked prefix is a separate stage. -/
namespace NativeQuery.AddressedCPSCompiler
open Aperture.Tier (rename bump)
open Aperture.Tier.Native.Ask (Check Source)
open Aperture.Pure.Oracle (E IsValue)
open NativeLongAsk (Term Ty CN levelKind)
open NativeLongAsk.Ty
open NativeQuery.AddressedTypeTranslation NativeQuery.AddressedTypeRename NativeQuery.AddressedTypeConversion
open NativeQuery.NativeTypedBuilders
open NativeQuery.NativeChurchBuilders

def trCtx (g : Nat) (κ : List Nat) (Γ : List ATy) := Γ.map (translate g κ)

theorem highBump (g : Nat) (κ : List Nat) (j : Nat) (a : ATy) (hj : ¬ j ≤ g) :
    translate g κ (rename (bump j) a) = translate g κ a := by
  have h : ContextMap g κ κ (bump j) id := by
    intro l hl i
    have ne : j ≠ l := by omega
    simp [bump,ne]
  exact (translateRename _ _ _ _ _ _ h).trans (ren_id _)

theorem trCtxBump (g : Nat) (κ : List Nat) (j : Nat) (Γ : List ATy) :
    trCtx g (j::κ) (Γ.map (rename (bump j))) =
      (trCtx g κ Γ).map (fun a => a.ren (·+1)) := by
  unfold trCtx
  rw [List.map_map,List.map_map]
  exact List.map_congr_left (fun a _ => translateBump _ _ _ _)

theorem trCtxHigh (g : Nat) (κ : List Nat) (j : Nat) (Γ : List ATy) (hj : ¬ j ≤ g) :
    trCtx g κ (Γ.map (rename (bump j))) = trCtx g κ Γ := by
  unfold trCtx
  rw [List.map_map]
  exact List.map_congr_left (fun a _ => highBump _ _ _ _ hj)

def slot {g : Nat} {κ : List Nat} {Γ : List ATy} {a : ATy}
    (i : Nat) (h : Γ[i]? = some a) : Tm g κ (trCtx g κ Γ) (translate g κ a) :=
  Tm.var i (by unfold trCtx; rw [List.getElem?_map,h]; rfl)

structure Output (g : Nat) (κ : List Nat) (Γ : List ATy) (t : E) (a : ATy) where
  computation : Tm g κ (trCtx g κ Γ) (M (translate g κ a))
  value : IsValue t → Tm g κ (trCtx g κ Γ) (translate g κ a)

def ofValue {g : Nat} {κ : List Nat} {Γ : List ATy} {t : E} {a : ATy}
    (v : Tm g κ (trCtx g κ Γ) (translate g κ a)) : Output g κ Γ t a :=
  ⟨eta v (translateKind _ _ _),fun _ => v⟩

def compile {g : Nat} {Γ : List ATy} {t : E} {a : ATy}
    (d : Check g Γ t a) (κ : List Nat) : Output g κ Γ t a :=
  match d with
  | .ret (i := i) h => ofValue (slot i h)
  | .lam (a := a) d =>
    ofValue (Tm.lam (translateKind g a κ) (compile d κ).computation)
  | .zero => ofValue (numeral 0)
  | .succ (i := i) h =>
    ⟨eta (succNum (slot i h)) (cnKind _ _),fun e => False.elim e⟩
  | .call (i := i) (j := j) hf hx =>
    ⟨Tm.app (slot i hf) (slot j hx),fun e => False.elim e⟩
  | .bind (a := a) (c := c) d e =>
    ⟨bind (compile d κ).computation
      (Tm.lam (translateKind g a κ) (compile e κ).computation)
      (translateKind g a κ) (translateKind g c κ),fun e => False.elim e⟩
  | .recN (i := i) (j := j) (l := l) (a := a) hz hh hn =>
    ⟨recN (slot i hz) (slot j hh) (slot l hn) (translateKind g a κ),fun e => False.elim e⟩
  | .gen (j := j) (Γ := Γ) (a := a) hv d =>
    if hj : j ≤ g then by
      let x := (compile d (j::κ)).value hv
      have x' : Tm g (j::κ) ((trCtx g κ Γ).map (fun a => a.ren (·+1)))
          (translate g (j::κ) a) := by rw [←trCtxBump]; exact x
      have y := Tm.gen j hj x'
      apply ofValue
      rw [translate,ite_eq_left hj]
      exact y
    else by
      let x := (compile d κ).value hv
      have x' : Tm g κ (trCtx g κ Γ) (translate g κ a) := by
        rw [←trCtxHigh g κ j Γ hj]; exact x
      apply ofValue
      rw [translate,ite_eq_right hj]
      exact x'
  | .spec (j := j) (a := a) x hj hv d => by
    let v := (compile d κ).value hv
    have v' : Tm g κ (trCtx g κ Γ) (.all (levelKind j) (translate g (j::κ) a)) := by
      rw [←show translate g κ (.all j a) = NativeLongAsk.Ty.all (levelKind j) (translate g (j::κ) a) from by simp [translate,hj]]
      exact v
    exact ofValue (Tm.conv (Tm.spec j v' (argument g κ j x) (argumentKind _ _ _ _ hj))
      (instFwd _ _ hj _ _ _))
termination_by structural d

def compiledSource {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    Tm (n-2) [] [.arr CN (M CN)] (M CN) :=
  (compile (NativeQuery.AddressedGradePrune.gradeRestricted i).typed []).computation

/-- Every literal accepted Stock proof of the original represented WO
formula has an actual native CPS term with its numerical-oracle slot.
This statement is typing, not yet chronological runtime correctness. -/
theorem nativeCPS {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    NativeLongAsk.FinitePlan.Numeric.RawTypedFwd (n-2+2) (context (n-2) [])
      [.arr CN (M CN)] (compiledSource i).term (M CN) :=
  (compiledSource i).typed

#print axioms compile
#print axioms compiledSource
#print axioms nativeCPS
end NativeQuery.AddressedCPSCompiler
