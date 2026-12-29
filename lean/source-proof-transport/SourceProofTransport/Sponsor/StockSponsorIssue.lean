import SourceProofTransport.Sponsor.StockSponsorGrant

/-!
**Search terms** · finite launch certificate | issue by syntax |
unconditional source funding | all rule heads | all six theory providers |
unrestricted Gen | lexical price | occurrence descent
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

mutual
def Arg.mass : Arg → Nat
  | .slot _ | .unit => 1
  | .pair x y => x.mass + y.mass + 1
  | .fn p => p.mass + 1
  | .one p x => p.mass + x.mass + 1
  | .two p x y => p.mass + x.mass + y.mass + 1
def Plan.mass : Plan → Nat
  | .stop => 1
  | .reserve p | .route _ p | .split p => p.mass + 1
  | .both _ p q => p.mass + q.mass + 1
  | .use x y => x.mass + y.mass + 1
  | .push x p => x.mass + p.mass + 1
end

abbrev Smaller (R : Root) (hk : 1 < k) (p : Plan) :=
  ∀ {J : Frame} (d : Code R k J), Plan.mass (write hk d) < Plan.mass p → Grant k J (write hk d)

def issueInstruction (hk : 1 < k) (i : Instr (Code R k) k F)
    (sub : Smaller R hk (instruction (write hk) i)) :
    Grant k F (instruction (write hk) i) := by
  cases i with
  | thin m c => exact .route m (sub c (by simp [Plan.mass,instruction,thin] <;> omega))
  | cut a _ _ h l r =>
    exact .bind a (.ofCheck h)
      (sub l (by simp [Plan.mass,Arg.mass,instruction,cut] <;> omega)) (sub r (by simp [Plan.mass,Arg.mass,instruction,cut] <;> omega))
  | andT _ _ _ _ h p => exact .split h (sub p (by simp [Plan.mass,Arg.mass,instruction,splitAt] <;> omega))
  | andF _ _ _ _ h l r =>
    exact .pair h
      (sub l (by simp [Plan.mass,Arg.mass,instruction,offer,give] <;> omega))
      (sub r (by simp [Plan.mass,Arg.mass,instruction,offer,give] <;> omega))
  | fresh _ _ n _ h hf p => exact .gen n h hf (sub p (by simp [Plan.mass,Arg.mass,instruction,family,give] <;> omega))
  | notT _ _ h p => exact .deny h (sub p (by simp [Plan.mass,Arg.mass,instruction,extend] <;> omega))
  | notF _ _ h p => exact .affirm h (sub p (by simp [Plan.mass,Arg.mass,instruction,extend] <;> omega))
  | allT _ _ t _ h ht p => exact .spec t h (.ofCheck ht) (sub p (by simp [Plan.mass,Arg.mass,instruction,extend] <;> omega))
  | betaT _ _ _ _ h p => exact .betaP h (sub p (by simp [Plan.mass,Arg.mass,instruction,aliasAt] <;> omega))
  | betaF _ _ _ _ h p => exact .betaN h (sub p (by simp [Plan.mass,Arg.mass,instruction,aliasAt] <;> omega))
  | bot h => exact .halt h
  | ident _ _ h j => exact .linkAt h j
  | clashE l h => exact .via _ h (fromLine l)
  | impossible _ l => exact .endAt _ (fromLine l)

/-- The induction for a provider goes through its *mounted actual body*,
so it does not need to undo a scope map on a live environment. -/
def issueMount (hk : 1 < k) (m : Mount k C F) (t : Full.ITree k C)
    (sub : Smaller R hk (.reserve (literal t))) : Grant k F (.reserve (literal t)) := by
  have same : write hk (m.install (Code.ready (R:=R) t)) = literal t :=
    write_mount hk _ _
  have u := sub (m.install (.ready t)) (by rw [same]; simp [Plan.mass])
  rw [same] at u
  exact .cap u

def issueHead (hk : 1 < k) (h : Head R k F) (ok : h.Compiled)
    (sub : Smaller R hk (head hk (write hk) h)) :
    Grant k F (head hk (write hk) h) := by
  cases h with
  | rule i => exact issueInstruction hk i sub
  | ident l r => exact .linkAt l r
  | demand l m => exact issueMount hk m (material hk l) sub
  | guard g m => exact issueMount hk m (guardBody hk g).body sub
  | uncompiled => exact False.elim ok

def issueWithin (hk : 1 < k) :
    (n : Nat) → ∀ {F : Frame} (c : Code R k F),
      Plan.mass (write hk c) < n → Grant k F (write hk c)
  | 0,_,_,h => (Nat.not_lt_zero _ h).elim
  | n+1,_,c,h => by
    rw [write_eq hk c] at h ⊢
    apply issueHead hk _ (selectedCompiled hk c)
    intro J d less
    exact issueWithin hk n d (Nat.lt_of_lt_of_le less (Nat.le_of_lt_succ h))
termination_by structural n _ _ _ => n

/-- Actual certificate data for every original or generated code.
It is built *before* supplying even an initial store. -/
def issue (hk : 1 < k) (c : Code R k F) : Grant k F (write hk c) :=
  issueWithin hk (Plan.mass (write hk c)+1) c (Nat.lt_succ_self _)

theorem open_price (hk : 1 < k) (c : Code R k F) : Safe k F (write hk c) :=
  (issue hk c).safe

#print axioms issue
#print axioms open_price

end StockSponsor
