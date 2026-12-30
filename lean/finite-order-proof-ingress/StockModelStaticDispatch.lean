import SourceProofTransport.Sponsor.StockSponsorCases
import StockSponsorPRACoding
import StockPRAStockFields

/-! Numeric compiler case selection, for actual static Branch.dispatch
over its finite authored table (induction is on the fixed host table,
not on a model value interpreted as a host natural). -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelStaticDispatch
open Bridge Code
open StockSponsor.Static (Branch dispatch wrapResult)
open StockSponsor.PRA (lit_ne_zero lit_zero)
variable {M : Type} [Ops M] [Model M]

def wrap (bit w : M) : M :=
  cond (F w) (pairN Z (G w)) (pairN (F w) (pairN bit (G w)))

def label : Nat → M → M
  | 0,i => pairN Z i
  | n+1,i => pairN O (label n i)

theorem either_entry (flag : PR 1) (l r : Branch) (x : M) :
    at1 (Branch.either flag l r).entry x =
      cond (at1 flag x) (pairN Z (at1 l.entry x)) (pairN O (at1 r.entry x)) := by
  let v := push x Fin.elim0
  have z0 : eval (Aperture.Code.constant 0) v = Z := Equations.zero _
  have z1 : eval (Aperture.Code.constant 1) v = O := by
    change eval (inc .zero) v = _
    rw [incE,Equations.zero]
    rfl
  change eval (Branch.either flag l r).entry v = _
  unfold Branch.either
  rw [chooseE,pairE,pairE,z0,z1]
  rfl

theorem either_turn (flag : PR 1) (l r : Branch) (x : M) :
    at1 (Branch.either flag l r).turn x =
      cond (F (F x))
        (wrap Z (at1 l.turn (pairN (G (F x)) (G x))))
        (wrap O (at1 r.turn (pairN (G (F x)) (G x)))) := by
  let v := push x Fin.elim0
  have v0 : v 0 = x := rfl
  have z0 : eval (Aperture.Code.constant 0) v = Z := Equations.zero _
  have z1 : eval (Aperture.Code.constant 1) v = O := by
    change eval (inc .zero) v = _
    rw [incE,Equations.zero]
    rfl
  change eval (Branch.either flag l r).turn v = _
  unfold Branch.either wrapResult wrap Code.left Code.right
  simp only [chooseE,oneE,pairE,Equations.proj,v0,fE,gE,z0,z1]

theorem chosen_entry (table : List Branch) (n : Nat) (flag : PR 1) (b : Branch) (x : M)
    (tag : at1 flag x = lit n) (pick : table[n]? = some b) :
    at1 (dispatch flag table).entry x = label n (at1 b.entry x) := by
  induction table generalizing n flag with
  | nil => simp at pick
  | cons h t ih =>
    cases n with
    | zero =>
      have hd : h = b := by simpa using pick
      rw [dispatch,either_entry,tag,lit_zero,condZ,label,hd]
    | succ n =>
      rw [dispatch,either_entry,tag,condNZ (lit_ne_zero n),label]
      apply congrArg (pairN O)
      exact ih n (one pred flag) (by
        unfold at1
        rw [oneE]
        change P (at1 flag x) = _
        rw [tag]
        exact predS _) pick

theorem wrapped_done (bit a : M) : wrap bit (pairN Z a) = pairN Z a := by
  rw [wrap,fstPair,sndPair,condZ]
theorem wrapped_call (bit a s : M) : wrap bit (pairN (S a) s) = pairN (S a) (pairN bit s) := by
  rw [wrap,fstPair,sndPair,condS]

theorem chosen_call (table : List Branch) (n : Nat) (flag : PR 1) (b : Branch) (pc vv a k : M)
    (pick : table[n]? = some b) (call : at1 b.turn (pairN pc vv) = pairN (S a) k) :
    at1 (dispatch flag table).turn (pairN (label n pc) vv) = pairN (S a) (label n k) := by
  induction table generalizing n flag with
  | nil => simp at pick
  | cons h t ih =>
    cases n with
    | zero =>
      have hd : h = b := by simpa using pick
      rw [dispatch,either_turn,label,label,fstPair,fstPair,sndPair,sndPair,condZ,hd,call,wrapped_call]
    | succ n =>
      rw [dispatch,either_turn,label,label,fstPair,fstPair,sndPair,sndPair,condNZ (show (O : M) ≠ Z from Equations.nz _),
        ih n (one pred flag) pick,wrapped_call]

theorem chosen_return (table : List Branch) (n : Nat) (flag : PR 1) (b : Branch) (pc vv a : M)
    (pick : table[n]? = some b) (done : at1 b.turn (pairN pc vv) = pairN Z a) :
    at1 (dispatch flag table).turn (pairN (label n pc) vv) = pairN Z a := by
  induction table generalizing n flag with
  | nil => simp at pick
  | cons h t ih =>
    cases n with
    | zero =>
      have hd : h = b := by simpa using pick
      rw [dispatch,either_turn,label,fstPair,fstPair,sndPair,sndPair,condZ,hd,done,wrapped_done]
    | succ n =>
      rw [dispatch,either_turn,label,fstPair,fstPair,sndPair,sndPair,condNZ (show (O : M) ≠ Z from Equations.nz _),
        ih n (one pred flag) pick,wrapped_done]

#print axioms chosen_entry
#print axioms chosen_call
#print axioms chosen_return
end Aperture.PRA.StockModelStaticDispatch
