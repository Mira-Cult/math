import SourceProofTransport.Lazy.StockLazyUnifiedMountedView

set_option warningAsError true
namespace StockLazyUnifiedFront.ScopeCredit
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockLazyLogicalPlan (Walk PaidHop SealedHead Route Children makeRows prepare)
open StockCanonicalArc (Hop Wanted)

variable {R : Root} {k : Nat} {hk : 1 < k}

def Sleeve.slot {F D : Frame} : Sleeve k F D → Nat
  | .notT _ _ h | .notF _ _ h | .andT _ _ _ _ h
    | .fresh _ _ _ _ h _ | .allT _ _ _ _ h _ => h.slot

def instrSlot {A : Frame → Type} {F : Frame} : Instr A k F → Option Nat
  | .notT _ _ h _ | .notF _ _ h _ | .andT _ _ _ _ h _ | .andF _ _ _ _ h _ _
    | .fresh _ _ _ _ h _ _ | .allT _ _ _ _ h _ _ | .betaT _ _ _ _ h _
    | .betaF _ _ _ _ h _ | .bot h | .clashE _ h => some h.slot
  | _ => none

def headSlot {F : Frame} : Head R k F → Option Nat
  | .rule i => instrSlot i
  | _ => none

theorem head_slot_paint {F : Frame} (h : Head R k F) (B : StockScopeReady.Ren k) :
    headSlot (h.paint B) = headSlot h := by
  cases h with
  | rule i => cases i <;> rfl
  | _ => rfl

theorem mounted_head_slot {A F : Frame} (p : Code R k A) (m : Mount k A F) :
    headSlot (revealHead hk (m.install p)) = headSlot (revealHead hk p) := by
  induction m with
  | named => rfl
  | paint B q ih =>
    change headSlot ((revealHead hk (q.install p)).paint B) = _
    rw [head_slot_paint]
    exact ih p
  | cast e q ih =>
    cases e
    change headSlot ((revealHead hk (q.install p)).cast rfl) = _
    cases h : revealHead hk (q.install p) <;> simpa only [Head.cast,headSlot,h] using ih p

theorem sleeve_principal_slot {F : Frame} {site : Site} {n : Nat} {h : Hop}
    (p : PaidHop k site n F h)
    (s : Sleeve k F (makeRows site F n (StockLazyLogicalPlan.Op.added h.op) ++ F))
    (actual : sleeve p = some s) :
    some (Sleeve.slot s) = h.principal := by
  cases h with
  | mk op i =>
    cases op <;> simp only [sleeve] at actual <;> cases actual
    all_goals first
      | exact (principalSlot p.focus rfl).symm
      | rcases p with ⟨f,h⟩
        cases f with
        | free _ no => contradiction
        | found j m r selected shape q got =>
          have e : m = pos (.all _ _) := (Option.some.inj shape).symm
          subst m
          simpa [StockLazyWitnessExec.fromHop,Sleeve.slot] using congrArg some got |>.trans selected.symm

theorem plain_sleeve_slot {F D : Frame} (s : Sleeve k F D) (tail : Code R k D) :
    headSlot (revealHead hk (Code.sleeve s tail)) = some (Sleeve.slot s) := by
  cases s <;> rfl

theorem mounted_sleeve_slot {F D A : Frame} {site : Site} {n : Nat} {h : Hop}
    (p : PaidHop k site n F h) (s : Sleeve k F D)
    (sEq : D = makeRows site F n (StockLazyLogicalPlan.Op.added h.op) ++ F)
    (actual : sleeve p = some (sEq ▸ s)) (tail : Code R k D) (m : Mount k F A) :
    headSlot (revealHead hk (m.install (Code.sleeve s tail))) = h.principal := by
  cases sEq
  rw [mounted_head_slot]
  rw [plain_sleeve_slot]
  exact sleeve_principal_slot p s actual

/-- The source proof under the compiler's exact one-route build does
not change when the route is later mounted. -/
theorem fromPlan_eigen_exact_route {F : Frame} {u : Handle R k F} (book : SealedHead R k F u)
    (W : Wanted) (arcs : book.arcs = [W]) (noneGuard : book.guard = none)
    (code : Code R k F) (built : fromPlan book = some code) :
    ∃ d : Route R k F u W, unary d.trace (.view d.view) = some code := by
  rcases book with ⟨qs,issued,proof,all⟩
  change qs = [W] at arcs
  change issued = none at noneGuard
  subst qs
  subst issued
  cases all with
  | cons d rest =>
    cases rest
    refine ⟨d,?_⟩
    simpa [fromPlan,Option.bind_eq_bind,Children.choose] using built

/-- Same compiler-selected source view and source-owned guard, with
the true shared-prefix/fork build retained in the result. -/
theorem fromPlan_witness_exact_route {F : Frame} {u : Handle R k F} (book : SealedHead R k F u)
    (W : Wanted) (arcs : book.arcs = [W]) (request : StockLogicalInput23.GuardRequest)
    (issued : book.guard = some request) (code : Code R k F) (built : fromPlan book = some code) :
    ∃ (d : Route R k F u W) (gate : StockLazyLogicalPlan.GuardAperture R k F u book),
      book.guardAperture = some gate ∧
      merge gate.actual d.trace (Code.guard ⟨F,u,book,gate,rfl⟩) (.view d.view) = some code := by
  rcases book with ⟨qs,old,proof,all⟩
  change qs = [W] at arcs
  change old = some request at issued
  subst qs
  subst old
  cases all with
  | cons d rest =>
    cases rest
    generalize h : SealedHead.guardAperture _ = value at built
    cases value with
    | none => simp [fromPlan,Option.bind_eq_bind,Children.choose,h] at built
    | some gate =>
      exact ⟨d,gate,rfl,by simpa [fromPlan,Option.bind_eq_bind,Children.choose,h] using built⟩

#print axioms mounted_sleeve_slot
#print axioms fromPlan_eigen_exact_route
#print axioms fromPlan_witness_exact_route
end StockLazyUnifiedFront.ScopeCredit

