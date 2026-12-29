import OperationalCommon.WOPilot.StockSponsorLiveWOPilotCells
import OperationalCommon.WOProduce.StockSponsorLiveWOProduce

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

def certifyList (xs : List Fm) (n x y : Nat) (q : Pf) : Pf :=
  .andR (getCell (entry n x) xs) (.andR (getCell (entry (n+1) y) xs) (includeAll xs q))

def finishList (p : PR 2) (xs : List Fm) (n x y : Nat) (q : Pf) : Pf :=
  .exR .nat (firstBody p) (.num (numeral n))
    (.exR .nat (secondBody p n) (.num (numeral x))
    (.exR .nat (thirdBody p n x) (.num (numeral y)) (certifyList xs n x y q)))

theorem assembled (h : 2 ≤ k) (e : Display xs H)
    (l : (n,x) ∈ H) (r : (n+1,y) ∈ H)
    (u : infer (Ctx.empty k) Q = some ⟨[],[negated p x y]⟩) :
    infer (context k) (finishList p xs n x y Q) = some ⟨xs,[output p]⟩ := by
  have z := e.proper h
  have a : (Fm.ex .nat (firstBody p)).wf (context k) = true := (WOEditor.scope h p).2
  have b : (Fm.ex .nat (secondBody p n)).wf (context k) = true := instanceOK h n a
  have c : (Fm.ex .nat (thirdBody p n x)).wf (context k) = true := instanceOK h x b
  have w : infer (context k) Q = some ⟨[],[negated p x y]⟩ := Room.grow (Room.empty .real) u
  refine WOEditor.emit h _ n a (WOEditor.emit h _ x b (WOEditor.emit h _ y c ?_))
  rw [instantiate]
  simp only [certifyList,infer,getCellOK z (e.contains l),getCellOK z (e.contains r),
    includeAllOK z w,decide_true,Bool.and_self,↓reduceIte]

def printList (p : PR 2) (xs : List Fm) (n x y : Nat) : Option Pf :=
  (Tile.arithmetic p x y).map (finishList p xs n x y)

theorem printListOK (h : 2 ≤ k) (e : Display xs H)
    (l : (n,x) ∈ H) (r : (n+1,y) ∈ H) (b : test p y x ≠ 1) :
    ∃ Q, printList p xs n x y = some Q ∧ infer (context k) Q = some ⟨xs,[output p]⟩ := by
  obtain ⟨q,v,c,_⟩ := Tile.terminal h p n x y b
  exact ⟨_,by rw [printList,v]; rfl,assembled h e l r c⟩

theorem equivalent (h : 2 ≤ k) (p : PR 2) (H : History) :
    (∃ q, infer (context k) q = some ⟨Facts H,[output p]⟩) ↔ Failure p H := by
  constructor
  · rintro ⟨_,a⟩
    exact mustFail a
  rintro ⟨n,x,y,l,r,b⟩
  obtain ⟨q,_,u⟩ := printListOK h (Display.facts H) l r b
  exact ⟨q,u⟩

#print axioms assembled
#print axioms equivalent
end Motor.Pilot
end StockSponsor.Live.WOEditor.Fibres
