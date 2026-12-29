import OperationalCommon.WOPilot.StockSponsorLiveWOPilotSnapshot
import OperationalCommon.WOFrom.StockSponsorLiveWOFromCells

set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.Live.WOEditor.Fibres
namespace Motor.Pilot
open Aperture
open Bridge (PR test)
open Z3Source (Pf NumTm Tm Ctx Fm infer)
open Names (numeral)
open Dialogue (History Facts)
open Dialogue (Proper ready)
open Model (holds add)
variable {k n x y : Nat} {p : PR 2} {Q : Pf} {H : History} {xs : List Fm} {a : Fm}

inductive Display : List Fm → History → Prop where
  | nil : Display [] []
  | enter {n x : Nat} {xs : List Fm} {H : History} : Display xs H → Display (entry n x :: xs) ((n,x)::H)
  | retain {xs : List Fm} {H : History} : Display xs H → Display (WOEditor.packet :: xs) H

theorem Display.facts (H : History) : Display (Facts H) H := by
  induction H with
  | nil => exact .nil
  | cons z _ e => exact .enter e

theorem Display.point (n x y : Nat) : Display (WOEditor.point n x y) [(n+1,y),(n,x)] :=
  .enter (.retain (.enter .nil))

theorem Display.proper (e : Display xs H) (h : 2 ≤ k) : Proper k xs := by
  induction e with
  | nil => simp [Proper,Model.side]
  | enter _ ih => exact add.mpr ⟨entryOK h _ _,ih⟩
  | retain _ ih => exact add.mpr ⟨packetOK h,ih⟩

theorem Display.contains (e : Display xs H) (b : (n,x) ∈ H) : entry n x ∈ xs := by
  induction e with
  | nil => contradiction
  | enter _ ih =>
    rcases List.mem_cons.mp b with c|c
    · cases c
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih c)
  | retain _ ih => exact List.mem_cons_of_mem _ (ih b)

/-- Realize Dialogue.idHead and Dialogue.init in the original proof syntax. -/
def includeAfter (a : Fm) (xs : List Fm) : Pf :=
  xs.foldr (fun b q => .unfocusL 1 (.wkL b q)) (.id a)

def getCell (a : Fm) : List Fm → Pf
  | [] => .id a
  | b::bs => if a = b then includeAfter a bs else .wkL b (getCell a bs)

def includeAll (xs : List Fm) (q : Pf) : Pf := xs.foldr Pf.wkL q

theorem includeAfterOK (u : a.wf (context k) = true) (e : Proper k xs) :
    infer (context k) (includeAfter a xs) = some ⟨a::xs,[a]⟩ := by
  unfold includeAfter
  induction xs with
  | nil => simp only [List.foldr_nil,infer,u,↓reduceIte]
  | cons b l ih =>
    obtain ⟨c,d⟩ := add.mp e
    simp only [List.foldr_cons,infer,c,ih d,↓reduceIte,Z3Source.insertAt?,Option.map_some]

theorem getCellOK (e : Proper k xs) (u : a ∈ xs) :
    infer (context k) (getCell a xs) = some ⟨xs,[a]⟩ := by
  induction xs with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨c,d⟩ := add.mp e
    rw [getCell]
    split
    · next w => subst b; exact includeAfterOK c d
    · next w => simp only [infer,c,↓reduceIte,ih d ((List.mem_cons.mp u).resolve_left w)]

theorem includeAllOK (e : Proper k xs) (u : infer (context k) Q = some ⟨[],[a]⟩) :
    infer (context k) (includeAll xs Q) = some ⟨xs,[a]⟩ := by
  unfold includeAll
  induction xs with
  | nil => exact u
  | cons _ _ ih => simp only [List.foldr_cons,infer,(add.mp e).1,↓reduceIte,ih (add.mp e).2]

#print axioms getCellOK
end Motor.Pilot
end StockSponsor.Live.WOEditor.Fibres
