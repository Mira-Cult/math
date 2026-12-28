import PaidScripts.Graph.Numeric
import ResourceAccounting

/-! Historical graph-backed legal mark core. Width-calibrated within
and its dependent trans proof are left to the future calibrated module. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture
open Aperture.Bridge (test)
open Aperture.KB (pack before Word)
open Graph (Legal index)

structure Mark (g : Nat) where
  width : Nat
  history : Word
  legal : Legal (index g width history)

namespace Mark
variable {g w : Nat}

def code (m : Mark g) := index g m.width m.history
def localCode (m : Mark g) := Batch.encode m.width (pack m.history)
def Lower (y x : Mark g) := test Graded.Wide.literal y.code x.code = 1

theorem external (y x : Mark g) :
    y.Lower x ↔ before (g::y.width::y.history) (g::x.width::x.history) := by
  rw [Lower,code,code,Graph.Numeric.yes,Graph.lt_iff y.legal x.legal,Graph.index_word,Graph.index_word]

theorem lower {y x : Mark g} (h : y.width < x.width) : y.Lower x := by
  rw [external]
  simp [before,h]

def top (g w : Nat) : Mark g := ⟨w,[],Graph.live (t := Graded.start) rfl⟩

def coins (g w m d : Nat) : Mark g :=
  ⟨w,[m,d],(Graph.index_legal ..).mpr rfl⟩

theorem smaller {m d a b : Nat} :
    (coins g w m d).Lower (coins g w a b) ↔ m < a ∨ m = a ∧ d < b := by
  rw [external]
  simp [coins,before]

theorem under (g w m d : Nat) : (coins g w m d).Lower (top g w) := by
  rw [external]
  simp [coins,top,before]

def dial (g w : Nat) (p : Dial) (b : Backed p.queue) :=
  coins g w (Wallet.balance ⟨p.queue,b⟩) p.debt

theorem spend (g w : Nat) {p q : Dial} (b : Backed p.queue)
    (c : Backed q.queue) (h : Falls q p) :
    (dial g w q c).Lower (dial g w p b) := by
  obtain ⟨n,e,a⟩ := h
  rw [dial,dial,smaller,Wallet.paid b e]
  cases n with
  | zero => exact .inr ⟨rfl,a rfl⟩
  | succ => exact .inl (Nat.lt_add_of_pos_right (Nat.succ_pos _))

#print axioms external
#print axioms coins
#print axioms spend
end Mark
end StockSponsor.Live.Gentzen
