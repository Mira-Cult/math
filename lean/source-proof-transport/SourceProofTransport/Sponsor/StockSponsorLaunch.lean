import SourceProofTransport.Sponsor.StockSponsorIssue
import SourceProofTransport.Sponsor.StockSponsorBook

/-!
**Search terms** · effective launch | source-issued sponsor |
well-founded syntactic comparison | initial desk | general bad roof |
all inferred proofs | administrative debt
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedFront.ScopeCredit
open ScopedSem (Algebra Objects Stack eval visible padding selectedD)
open RichGentzen.Internal (Typed opened room)
open StockArithmeticTerminal (bad badRoof badPositive badNegative)

def inspectPair (b : E) : Plan :=
  .split (.both (bad b) (.use (.slot 0) (.slot 2)) (.use (.slot 1) (.slot 3)))

def sink : E → V
  | .conj a b => .fn (inspectPair b) [sink a,sink b]
  | _ => stop

def desk : Signed → V
  | .pos _ => stop
  | .neg a => sink a

def seats (F : Frame) : Store := F.map (fun r => desk r.sign)

theorem sinkN (k : Nat) (ρ : Scope) (a : E) : N (port k ρ a) (sink a) := by
  induction a with
  | conj a b ih jh =>
    apply splitN
    intro l r hl hr
    exact Funded.both (bad b) (hl _ ih) (hr _ jh)
  | _ => exact stopN _

theorem seats_fit (k : Nat) (ρ : Scope) (F : Frame) : Fits k ρ F (seats F) := by
  constructor
  intro l m h
  have e : get (seats F) h.slot = desk m := by
    unfold seats get
    rw [List.getElem?_map,h.hit]
    rfl
  rw [e]
  cases m with
  | pos => exact stopN _
  | neg a => exact sinkN k ρ a

/-- Certificates have finite formation trees with local side conditions.
In a withdrawal the old certificate proves membership and the new
bill alone supplies the next comparison. -/
inductive Note : Bill → Type where
  | initial {k : Nat} {F : Frame} {b : Plan} :
      well k (bracket F) = true → Grant k F b → Note (b.fill (seats F))
  | child {p q : Bill} : Note p → Child q p → Note q

theorem Note.valid {b : Bill} (n : Note b) : Funded b := by
  induction n with
  | @initial k F _ w u =>
    exact u.safe (well_iff.mp w) _ (ScopedSem.free_typed (algebra k) k) _ (seats_fit _ _ F)
  | child _ e ih => exact e.inherit ih

def launch (hk : 1 < k) (u : Handle R k F) : Bill :=
  (write hk (.authored u)).fill (seats F)

/-- The initial proof data need no semantic premise, badness hypothesis,
provider argument, or prefix of the run. -/
def certificate (hk : 1 < k) (u : Handle R k F) : Note (launch hk u) :=
  .initial u.sorted (issue hk (.authored u))

theorem launch_valid (hk : 1 < k) (u : Handle R k F) : Funded (launch hk u) :=
  (certificate hk u).valid

abbrev OrdinalCode := {b : Bill // Nonempty (Note b)}

def OrdinalCode.lt (x y : OrdinalCode) := Child x.val y.val

theorem ord_wf : WellFounded OrdinalCode.lt :=
  InvImage.wf (fun x : OrdinalCode => (⟨x.val,x.property.elim Note.valid⟩ : Ticket)) earlier_wf

def debit {b : Bill} (x : Note b) {c : Bill} (w : b.next? = some c) : Note c :=
  .child x (selectedChild w)

theorem spent {a b : Bill} {n : Nat} (x : Nonempty (Note a)) (w : Spends n a b) :
    Nonempty (Note b) := by
  induction w with
  | nil => exact x
  | step e _ ih => exact ih (x.elim (fun v => ⟨debit v e⟩))

#print axioms certificate
#print axioms launch_valid
#print axioms ord_wf

end StockSponsor
