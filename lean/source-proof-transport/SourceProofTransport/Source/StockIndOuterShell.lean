import SourceProofTransport.Source.StockIndInvShell

/-! Original proof constructor enclosing the shared Ind invariant branch.
Stationary right and successor checks are local proof duties, not a final
audit, and the route itself never evaluates either stationary literal. -/
namespace StockIndOuterShell
open Z3Source RichGentzen RichGentzen.Signed
open StockIndMatrixEnvelope StockIndPrepareTotal StockIndCheckedShell StockIndPlugRoute
open StockIndDirectionShell StockGroundTarget
open StockTheoryLeafEnvelope (Request)
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody)
open StockPALeavesSymbolicSix (rightT)

theorem chain {k : Nat} {C H J : Br} {f g : Tree → Tree}
    (s : Shell k C H f) (u : Shell k H J g) : Shell k C J (fun x => f (g x)) := by
  induction s with
  | here _ => exact u
  | notT a h _ ih => exact .notT a h (ih u)
  | notF a h _ ih => exact .notF a h (ih u)
  | andT a b h _ ih => exact .andT a b h (ih u)
  | andFL a b q h ok _ ih => exact .andFL a b q h ok (ih u)
  | andFR a b q h ok _ ih => exact .andFR a b q h ok (ih u)
  | allT s a x h ok _ ih => exact .allT s a x h ok (ih u)
  | fresh s a n h ok _ ih => exact .fresh s a n h ok (ih u)
  | betaT s a x h _ ih => exact .betaT s a x h (ih u)
  | betaF s a x h _ ih => exact .betaF s a x h (ih u)

theorem condLeft {k : Nat} {C H : Br} {f : Tree → Tree} {a b : E} {p : Tree}
    (m : pos (.arr a b) ∈ C) (right : p.check k (rightT a b C) = true)
    (s : Shell k (leftT a b C) H f) : Shell k C H (fun q => impT a b (f q) p) := by
  have ok : (Tree.notF b p).check k (neg (.neg b)::neg (.conj a (.neg b))::C) = true := by
    simp [Tree.check,rightT] at right ⊢
    exact right
  exact .notT (.conj a (.neg b)) m (.andFL a (.neg b) (.notF b p) (List.Mem.head _) ok s)

theorem condLeftRoute {C H : Br} {f : Tree → Tree} {a b : E} {p t : Tree} {path : Site}
    (s : Route (leftT a b C) H t path f) :
    Route C H (impT a b t p) ([0,0]++path) (fun q => impT a b (f q) p) :=
  .notT (.conj a (.neg b)) (.andFL a (.neg b) (.notF b p) s)

def Step (P S : E) : E := .all 0 (E.arr (.number (.slot 0)) (E.arr P S))
def Raw (P : E) : E := .arr (.number (.slot 0)) P
def Goal (P : E) : E := .all 0 (Raw P)
def W (P : E) : E := .abs 0 (WBody P)
def Guard (P : E) : E := .conj (.invariant (W P)) (.induct (W P))
def sample (r : Request) (P S Z : E) : E := .p 0 (bound (outerRoof r P S Z))
def callA (r : Request) (P S Z : E) : E := .ap (W P) (sample r P S Z)
def pa (r : Request) (P S Z : E) : E := instBody P (sample r P S Z)
def na (r : Request) (P S Z : E) : E := .number (sample r P S Z)
def H (r : Request) (P S Z : E) : Br :=
  rightF (na r P S Z) (pa r P S Z)
    (neg (.arr (na r P S Z) (pa r P S Z))::outerRoof r P S Z)
def V (r : Request) (P S Z : E) : Br :=
  pos (.arr (Guard P) (callA r P S Z))::H r P S Z
def park (r : Request) (P S Z : E) : Br :=
  neg (.invariant (W P))::invRoof r P S Z
def yes (r : Request) (P S Z : E) : Tree :=
  let F := rightT (Guard P) (callA r P S Z) (V r P S Z)
  let a := sample r P S Z
  let n := na r P S Z
  let p := pa r P S Z
  .betaT 0 (WBody P) a (.andT n p
    (StockCanonicalSpec.identity p (pos n::pos p::pos (.conj n p)::F)))

def top (r : Request) (P S Z : E) (T u : Tree) : Tree :=
  let F := outerRoof r P S Z
  let a := sample r P S Z
  let n := na r P S Z
  let p := pa r P S Z
  impF Z (.arr (Step P S) (Goal P)) (impF (Step P S) (Goal P)
    (.fresh 0 (Raw P) (bound F) (impF n p
      (.allT 1 (testBody a) (W P) (impT (Guard P) (callA r P S Z)
        (.andF (.invariant (W P)) (.induct (W P)) u T) (yes r P S Z))))))

theorem topDraft (r : Request) (φ : Fm) (P S Z : E) (T : Tree) :
    (blueprint r φ P S Z T).draft =
      top r P S Z T (invCase r φ P (park r P S Z)).draft := rfl

def pathTop : Site := List.replicate 14 0
theorem topRoster (r : Request) (φ : Fm) (P S Z : E) (T : Tree) :
    (blueprint r φ P S Z T).holes =
      ((invCase r φ P (park r P S Z)).holes.map (fun h => {h with path := pathTop ++ h.path})) := by
  simp only [blueprint,gImpF,gImpT,gAndF,one,two,attach,ready,List.map_nil,List.append_nil,List.map_map]
  rfl

theorem openRaw (P x : E) (cl : ClosedAt 0 x) :
    E.plug x 0 (Raw P) = E.arr (.number x) (instBody P x) := by
  let M := plugAction x cl
  change M.act 0 (E.arr (.number (.slot 0)) P) = _
  have s : M.act 0 (.slot 0) = x := rfl
  simp only [E.arr,M.neg,M.conj,mapNumber,s]
  rfl

theorem openTester (P x : E) (cl : ClosedAt 0 x) (ww : ClosedAt 0 (W P)) :
    E.plug (W P) 0 (testBody x) = E.arr (Guard P) (.ap (W P) x) := by
  let M := plugAction (W P) ww
  change M.act 0 (testBody x) = _
  have s : M.act 0 (.slot 0) = W P := rfl
  have held : M.act 0 (x.up 0) = x := by rw [closedUp cl]; exact closedPlug cl _
  simp only [testBody,E.arr,M.neg,M.conj,mapInv,mapInd,M.ap,s,held,Guard]

theorem topRoute {r : Request} {P S Z : E} {T u : Tree} {J : Br} {path : Site}
    {f : Tree → Tree} (ww : ClosedAt 0 (W P))
    (next : Route (park r P S Z) J u path f) :
    Route r.target J (top r P S Z T u) (pathTop++path) (fun v => top r P S Z T (f v)) := by
  unfold top pathTop
  apply impRoute
  apply impRoute
  apply Route.fresh
  change Route (neg (E.plug (sample r P S Z) 0 (Raw P))::outerRoof r P S Z) _ _ _ _
  rw [openRaw P (sample r P S Z) trivial]
  apply impRoute
  apply Route.allT
  change Route (pos (E.plug (W P) 0 (testBody (sample r P S Z)))::H r P S Z) _ _ _ _
  rw [openTester P (sample r P S Z) trivial ww]
  apply condLeftRoute
  exact .andFL _ _ T next

theorem topShell {k : Nat} {r : Request} {P S Z : E} {T : Tree}
    (ww : OK k [] (W P) (.obj 1))
    (start : neg (.arr Z (.arr (Step P S) (Goal P))) ∈ r.target)
    (passive : (yes r P S Z).check k (rightT (Guard P) (callA r P S Z) (V r P S Z)) = true)
    (step : T.check k (neg (.induct (W P))::invRoof r P S Z) = true) :
    Shell k r.target (park r P S Z) (top r P S Z T) := by
  apply impShell start
  apply impShell (List.Mem.head _)
  apply Shell.fresh _ _ _ (List.Mem.head _) (Nat.le_refl _)
  change Shell k (neg (E.plug (sample r P S Z) 0 (Raw P))::outerRoof r P S Z) _ _
  rw [openRaw P (sample r P S Z) trivial]
  apply impShell (List.Mem.head _)
  apply Shell.allT _ _ _ (show pos (.all 1 (testBody (sample r P S Z))) ∈ H r P S Z from
    List.Mem.tail _ (List.Mem.head _)) ww
  change Shell k (pos (E.plug (W P) 0 (testBody (sample r P S Z)))::H r P S Z) _ _
  rw [openTester P (sample r P S Z) trivial (closedOfOK ww)]
  apply condLeft (List.Mem.head _) passive
  exact .andFL _ _ T (List.Mem.head _) step (.here _)

end StockIndOuterShell
