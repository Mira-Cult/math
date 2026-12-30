import MarkerPathSound
import NativeMacroPRCore

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

/-- Literal canonical guard and diagonal schedule in arbitrary models. -/
theorem nativeStatusModel (macroCode : PR 3) (tf cf : PR 1) (q i c : X)
    (h : at3 (statusPR (nativeInterface macroCode tf cf)) q i c ≠ Z) :
    at1 tf q = O ∧ at1 cf c = O ∧
      at3 (statusPR (nativeInterface macroCode tf cf)) q i c =
        at3 macroCode q (G i) c := by
  classical
  have e : at3 (statusPR (nativeInterface macroCode tf cf)) q i c =
    at3 (canonicalMacro macroCode tf cf) q (G i) c := by
    unfold at3 statusPR nativeInterface
    rw [Equations.comp]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j <;>
      simp only [Fin.cases_zero,Fin.cases_succ,Equations.proj,oneE,Aperture.PRA.push,gE] <;> rfl
  rw [e] at h ⊢
  have e' : at3 (canonicalMacro macroCode tf cf) q (G i) c =
      if at1 tf q = O then
        if at1 cf c = O then at3 macroCode q (G i) c else Z
      else Z := by
    unfold at3 canonicalMacro
    simp only [eqIfModel,oneE,constModel,Equations.proj,Equations.zero,Aperture.PRA.push,Fin.cases_zero]
    rfl
  rw [e'] at h ⊢
  by_cases ht : at1 tf q = O
  · by_cases hc : at1 cf c = O
    · simp [ht,hc]
    · simp [ht,hc] at h
  · simp [ht] at h

/-- Every internally indexed row in the successful actual marker
word corresponds to one admitted actual numerical macroCode, with both
canonical-syntax flags and all first-step guard facts. -/
theorem nativePathGuard (qu src tf cf : PR 1) (w q i : X) 
    (hi : i <ₚ width w) (h : ck (nativeInterface (macroPR qu src) tf cf) w q ≠ Z) :
    let I := nativeInterface (macroPR qu src) tf cf
    let p := P (ckAt I i w q)
    let c := G (slot i w)
    let n := G (F (slot i w))
    at1 tf p = O ∧ at1 cf c = O ∧
    at1 qu p = O ∧ l (l c) = p ∧ at1 src (l c) = O ∧
    l (r (r (l c))) = at1 (labelReplyPR (.proj 0)) n ∧
    ckAt I (S i) w q = at3 (macroPR qu src) p n c := by
  dsimp only
  let I := nativeInterface (macroPR qu src) tf cf
  have e := ckPrefixRawStep I w q i hi h
  have hz := ckPrefixLive I w q (S i) hi h
  rw [e] at hz
  obtain ⟨ht,hc,he⟩ := nativeStatusModel (macroPR qu src) tf cf _ _ _ hz
  rw [he] at hz
  obtain ⟨hq,hb,hs,hl⟩ := macroInitialGuard qu src _ _ _ hz
  exact ⟨ht,hc,hq,hb,hs,hl,e.trans he⟩

#print axioms nativeStatusModel
#print axioms nativePathGuard
end NativeLongAsk.FinitePlan.Numeric
