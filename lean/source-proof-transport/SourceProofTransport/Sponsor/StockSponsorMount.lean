import SourceProofTransport.Sponsor.StockSponsorDepth

/-!
**Search terms** · mounted price | specialization | no credit on transport |
one head expansion | physical role | beta cast | selected alias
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

open StockScopeReady (Ren thinMap lineMap)
open StockLazyUnifiedFront (sourceScopes)

theorem write_mount (hk : 1 < k) (m : Mount k F D) (c : Code R k F) :
    write hk (m.install c) = write hk c := by
  induction m with
  | named => rfl
  | paint _ _ ih | cast _ _ ih => exact ih c

theorem write_specialize (hk : 1 < k) {s n : Nat} {a t : E} {r : Role}
    (p : Code R k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F))
    (hf : bound (bracket F) ≤ n) (ha : a.roof ≤ n)
    (ht : t.kind k [] = some (.obj s)) :
    write hk ((sourceScopes R k).specialize p hf ha ht) = write hk p := rfl

theorem write_transport (hk : 1 < k) (e : F = D) (p : Code R k F) :
    write hk (codeTransport e p) = write hk p := by cases e; rfl

theorem write_paint (hk : 1 < k) (ρ : Ren k) (p : Code R k F) :
    write hk (.paint ρ p) = write hk p := rfl

theorem thin_slots (ρ : Ren k) (m : ThinMap F D) :
    routeIndices (thinMap ρ m) = routeIndices m := by
  induction m with
  | nil => rfl
  | cons p m ih => exact congrArg (List.cons p.slot) ih

theorem line_slots (ρ : Ren k) {x y : E} (p : ILine k F x y) :
    (lineMap ρ p).hypotheses = p.hypotheses := by
  induction p <;> simp only [lineMap,ILine.hypotheses, *] <;> first | rfl | assumption

theorem instruction_paint (hk : 1 < k) (ρ : Ren k) (i : Instr (Code R k) k F) :
    instruction (write hk) (i.paintHead ρ Code.paint) = instruction (write hk) i := by
  cases i <;> simp only [Instr.paintHead,instruction,chargeLine,write_transport,
    thin_slots,line_slots,write_paint] <;> try rfl
  case impossible l =>
    exact congrArg (fun xs => Plan.reserve (.use (lineArgs xs (.one .stop .unit)) .unit))
      (line_slots ρ l)

theorem head_paint (hk : 1 < k) (ρ : Ren k) (h : Head R k F) :
    head hk (write hk) (h.paint ρ) = head hk (write hk) h := by
  cases h with
  | rule i => exact instruction_paint hk ρ i
  | _ => rfl

theorem head_cast (hk : 1 < k) (e : F = D) (h : Head R k F) :
    head hk (write hk) (h.cast e) = head hk (write hk) h := by
  cases e
  cases h <;> rfl

/-- A uniform equation for all code, including every intermediate
sleeve, the two internal issuers and any iterated mounted body. -/
theorem write_eq (hk : 1 < k) (c : Code R k F) :
    write hk c = head hk (write hk) (revealHead hk c) := by
  induction c with
  | authored u => exact authored_eq hk ⟨_,u⟩
  | ready p => cases p <;> rfl
  | recipe r => cases r <;> rfl
  | sleeve s _ _ => cases s <;> rfl
  | paint ρ p ih =>
    rw [write_paint,ih,revealHead,head_paint]
  | cast e p ih =>
    change write hk p = head hk (write hk) ((revealHead hk p).cast e)
    rw [ih,head_cast]
  | _ => rfl

#print axioms write_specialize
#print axioms write_mount
#print axioms write_eq

end StockSponsor
