import OperationalCommon.WOObstruction.StockSponsorLiveWOObstruction
import OperationalCommon.WOBare.StockSponsorLiveWOBare


/-!
**Search terms** · no analytic Stock proof of an opened witness demand or
closed represented well-order, all k, literal offending cut and exact
ordered route even in Z₂. No well-foundedness or consistency premise.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


open Formula (represent exVec Terms conjunction)
open Tier.Source
variable {k : Nat}

theorem conj (n : Nat) (f : Fin n → Fm) (a : ∀ i, fits true (f i)) :
    fits true (conjunction n f) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have b := ih (fun i => f i.succ) (fun _ => a _)
    simp [conjunction,fits,small,one,(a 0).1,(a 0).2,b.1,b.2]

theorem bound (n : Nat) (a : Fm) (u : fits true a) : fits true (exVec n a) := by
  induction n generalizing a with
  | zero => exact u
  | succ n ih => exact ih _ ⟨u.1,u.2⟩

theorem representation {n : Nat} (p : PR n) (xs : Terms n) (y : NumTm) :
    fits true (represent p xs y) := by
  induction p generalizing y with
  | zero | succ | proj => exact ⟨rfl,rfl⟩
  | @comp n m f gs hf hg =>
    rw [represent]
    apply bound
    have a := conj m _ (fun i => hg i (fun j => Formula.shift m (xs j)) (.var i))
    have b := hf (fun i => .var i) (Formula.shift m y)
    simp [fits,small,one,a.1,a.2,b.1,b.2]
  | recN b f a z =>
    have h := a (fun j => Formula.shift 1 (xs j.succ)) (.var 0)
    have w := z (Formula.terms (.var 1) (Formula.terms (.var 2)
      (fun j => Formula.shift 3 (xs j.succ)))) (.var 0)
    simp [fits,represent,small,one,pos,Bridge.graph,Fm.memN,h.1,h.2,w.1,w.2]

theorem outputFalse (p : PR 2) : fits false (output p) := by
  have h : fits true (Formula.formula p) := representation _ _ _
  simp [fits,output,matrix,small,one,Bridge.graph,Fm.memN,h.1,h.2]

theorem packetTrue : fits true packet := ⟨rfl,rfl⟩

theorem sentenceFalse (p : PR 2) : fits false (sentence p) := by
  rw [shape]
  have h := outputFalse p
  simp [fits,opened,one,pos,small,packetTrue.1,packetTrue.2,h.1,h.2]

theorem find {C : Ctx} {q : Pf} {s : Z3Source.Seq} (a : infer C q = some s)
    (u : ¬ Valid s) : ∃ path, locate small q = some path ∧ Found small C q path := by
  cases e : locate small q with
  | none => exact False.elim (u (sound a e))
  | some t => exact ⟨t,rfl,atPath _ _ _ _ e⟩

theorem needed (i : Target.Input k) :
    ∃ path, locate small i.proof = some path ∧ Found small (Ctx.empty k) i.proof path := by
  apply find i.checked
  intro a
  exact a (by simp [Model.side]) (by simpa [Model.side,sentence] using sentenceFalse i.code)

theorem openNeeded {C : Ctx} {q : Pf} {p : PR 2}
    (a : infer C q = some (Cursor.goal p .start)) :
    ∃ path, locate small q = some path ∧ Found small C q path := by
  apply find a
  intro h
  exact h (by simpa [Model.side,Cursor.goal] using packetTrue)
    (by simpa [Model.side,Cursor.goal] using outputFalse p)

#print axioms needed
#print axioms openNeeded

end Pivot

end StockSponsor.Live.WOEditor
