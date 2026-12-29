import SourceProofTransport.Source.StockCompGoodRosters
import SourceProofTransport.Source.StockCompCanonicalDirect
import SourceProofTransport.Source.StockNatChangeIngress
import SourceProofTransport.Source.StockNatCovOfFrame
import SourceProofTransport.Source.StockExtClosedGrammar

/-! Both actual Nat Comp directional plans from the original seal.
The design performs no opaque semantic proof search. The kernel resolves
the exact pinned private definitions through these local notation aliases. -/
namespace StockCompNatDirections
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockTheoryLeafEnvelope (Request nominal)
open StockCompSourceEntrance StockCompGoodRosters StockNatChangeIngress
open StockNatMatrixCov StockNatCovFrame StockNatCovInduction StockShapeWell
open StockIndOriginalGuardTable StockIndInitialNumbers
open StockCompCanonicalDirect (Code)
open Lean in
local macro "compImpl(" t:ident ")" : term => do
  pure (← StockCompCanonicalDirect.internalIdent t.getId)

open Lean in
local macro "compUnfold" t:ident : tactic => do
  let id ← StockCompCanonicalDirect.internalIdent t.getId
  `(tactic| unfold $id:ident)

def four (x y : E) : Br :=
  [pos (.number y),pos (.eq x y),pos (.number x),pos (.conj (.number y) (.eq x y))]

def observed (r : Request) (a : Fm) (v : Bool) : Br :=
  four (x r .nat a) (y r .nat a) ++ Hi r .nat a v

theorem shiftedExact (r : Request) :
    shifted r = r.ports.filterMap (fun p => match p.coordinate with
      | .guard s i => some (GuardCell.mk s (if s = .nat then i+1 else i)
          (nominal r.scope s i) (r.target.length-p.index))
      | _ => none) := by
  unfold shifted StockIndOriginalGuardTable.old
  rw [List.map_filterMap]
  congr 1
  funext p
  cases h : p.coordinate with
  | left i | right i => simp
  | guard s i => by_cases ss : s = .nat <;> simp [ss]

theorem oldExact {r : Request} {C P : Br} (T : Table r) (W : C = P++r.target) :
    compImpl(oldNat) r C = some (shifted r) := by
  have keep : C.drop (C.length-r.target.length) = r.target := by
    rw [W,List.length_append,Nat.add_sub_cancel,List.drop_left]
  have ok : ¬ (C.length < r.target.length ∨ C.drop (C.length-r.target.length) ≠ r.target) := by
    rw [keep]
    simp only [not_false_eq_true,not_or,ne_eq,not_true_eq_false,and_true]
    rw [W,List.length_append]
    omega
  have chk : (shifted r).all (fun g => decide (0 < g.fromTail ∧ g.fromTail ≤ C.length) &&
      StockSealedRelationTermSelf.atPort C (C.length-g.fromTail) (pos (E.guard g.sort g.tag))) = true := by
    apply List.all_eq_true.mpr
    intro g m
    obtain ⟨g0,M,tag⟩ := List.mem_map.mp m
    have O := allOld T M
    have up : g0.fromTail ≤ C.length := by rw [W,List.length_append]; have e := O.upper; omega
    have face : C[C.length-g0.fromTail]? = some (pos (E.guard g0.sort g0.tag)) := by
      rw [W,StockNatCovNumFrame.indexCarry P r.target O.upper]
      exact O.face
    rw [← tag]
    by_cases t : g0.sort = .nat <;>
      simp [t,StockSealedRelationTermSelf.atPort,O.lower,up,face]
  let gs := r.ports.filterMap (fun p => match p.coordinate with
      | .guard s i => some (GuardCell.mk s (if s = .nat then i+1 else i)
          (nominal r.scope s i) (r.target.length-p.index))
      | _ => none)
  change (if C.length < r.target.length ∨ C.drop (C.length-r.target.length) ≠ r.target then none else
    if gs.all (fun g => decide (0 < g.fromTail ∧ g.fromTail ≤ C.length) &&
      StockSealedRelationTermSelf.atPort C (C.length-g.fromTail) (pos (E.guard g.sort g.tag))) then some gs else none) = _
  have E : gs = shifted r := (shiftedExact r).symm
  rw [ite_eq_right ok,E,chk]
  rfl

theorem shiftedRecipe (r : Request) (i : Nat) :
    (do let q ← (shifted r).find? (fun g => decide (g.sort = SortTy.nat ∧ g.index = i+1))
        return selfCell q.tag q.fromTail) = recipe r i := by
  let f : GuardCell → GuardCell := fun g => if g.sort = SortTy.nat then {g with index := g.index+1} else g
  have eq : (fun (g : GuardCell) => decide (g.sort = SortTy.nat ∧ g.index = i+1)) ∘ f =
      (fun (g : GuardCell) => decide (g.sort = SortTy.nat ∧ g.index = i)) := by
    funext g
    change decide ((f g).sort = .nat ∧ (f g).index = i+1) = _
    by_cases h : g.sort = .nat <;> simp [f,h]
  change ((List.find? _ ((old r).map f)).bind _) = _
  rw [List.find?_map,eq]
  unfold recipe select
  cases q : (old r).find? (fun g => decide (g.sort = SortTy.nat ∧ g.index = i)) with
  | none => rfl
  | some u =>
    simp only [Option.map_some,Option.bind_some]
    by_cases h : u.sort = .nat <;> simp [f,h]

theorem ingress {r : Request} {a : Fm} (h : Original r .nat a) (v : Bool) :
    let C0 := Hi r .nat a v
    let C' := observed r a v
    ∃ p proof, compImpl(natDirection) r a (x r .nat a) (y r .nat a) v C0 11 3 0 =
      some (.andT (.number (x r .nat a)) (.conj (.number (y r .nat a)) (.eq (x r .nat a) (y r .nat a)))
        (.andT (.number (y r .nat a)) (.eq (x r .nat a) (y r .nat a)) (.request (.nat C' p)))) ∧
      solve r.context.length C' p = some proof ∧ proof.audit r.context.length C' = true := by
  let X := x r .nat a
  let Y := y r .nat a
  let C0 := Hi r .nat a v
  let P := four X Y
  let C' := P++C0
  obtain ⟨tx,ty,_,top⟩ := scopes h v
  obtain ⟨_,_,cross0,posA,negA⟩ := exactPorts r .nat a v
  have test0 : StockSealedRelationTermSelf.atPort C0 11 (pos (.equality .nat X Y)) = true :=
    decide_eq_true cross0
  obtain ⟨B,e⟩ := inherited r .nat a v
  have ei : C0 = B++r.target := e
  have tail' : C' = (P++B)++r.target := by rw [List.append_assoc]; change P++C0 = P++(B++r.target); rw [ei]
  have hk : 1 < r.context.length := h.level
  have gate : Gate r X Y C' (P++B) := ⟨h.ports.table,hk,tail',tx,ty,rfl,rfl,rfl⟩
  obtain ⟨cells,sel,_,cap⟩ := legacyGate gate
  let H0 := moved r X Y C' cells
  let H := if v then H0.rev else H0
  have cov : Good r.context.length (r.context.push .nat) C' H := by
    cases v
    · exact cap
    · exact cap.flip
  have ww : well r.context.length C' = true := by
    have nx := StockFiniteFormulaType.number hk tx
    have ny := StockFiniteFormulaType.number hk ty
    have e := OK.eq tx ty
    exact well_iff.mpr (consPos (consPos (consPos (consPos (well_iff.mp top) (.conj ny e)) nx) e) ny)
  have pX : bodyX r .nat a v = l H a := by
    have goal := StockGroundSource.formOpen (nominal r.scope) (StockIndPrepareTotal.groundNominal r) .nat
      (StockCompGoodRosters.l r .nat a v) (by cases v <;> trivial) a
    rw [← StockNatCovBinders.pushEq] at goal
    cases v <;> exact goal
  have pY : bodyY r .nat a v = StockNatCovInduction.r H a := by
    have goal := StockGroundSource.formOpen (nominal r.scope) (StockIndPrepareTotal.groundNominal r) .nat
      (u r .nat a v) (by cases v <;> trivial) a
    rw [← StockNatCovBinders.pushEq] at goal
    cases v <;> exact goal
  have ports : Ports H a C' 7 4 := by
    refine ⟨?_,?_⟩
    · change C0[3]? = some (pos (StockNatCovInduction.l H a))
      rwa [← pX]
    · change C0[0]? = some (neg (StockNatCovInduction.r H a))
      rwa [← pY]
  obtain ⟨plan,proof,compiled,material,audited⟩ := StockNatCovOfFrame.solveOriginalScope cov ww h.body ports
  refine ⟨plan,proof,?_,material,audited⟩
  have old := oldExact h.ports.table ei
  have pr : (fun i => do
    let q ← (shifted r).find? (fun g => decide (g.sort = SortTy.nat ∧ g.index = i+1))
    return selfCell q.tag q.fromTail) = recipe r := funext (shiftedRecipe r)
  compUnfold natDirection
  change (if !(StockSealedRelationTermSelf.atPort C0 11 (pos (E.equality .nat X Y))) then none else _) = _
  rw [test0]
  change (compImpl(oldNat) r C0).bind _ = _
  rw [old]
  change (((List.range (r.context.depth .nat)).mapM
    (fun i => do
      let q ← (shifted r).find? (fun (g : GuardCell) => decide (g.sort = SortTy.nat ∧ g.index = i+1))
      return selfCell q.tag q.fromTail))).bind _ = _
  rw [pr,sel]
  change (prepare H a C' 7 4).bind _ = _
  rw [compiled]
  rfl

end StockCompNatDirections
