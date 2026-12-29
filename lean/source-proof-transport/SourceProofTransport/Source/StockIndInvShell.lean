import SourceProofTransport.Source.StockIndDirectionShell

/-! A generic signed Inv shell with the two independent actual covariance
routes, before constructing the surrounding Stock Ind proof. -/
namespace StockIndInvShell
open Z3Source RichGentzen RichGentzen.Signed
open StockIndMatrixEnvelope StockIndCovFrameWitness StockIndCheckedShell StockIndPlugRoute
open StockIndDirectionShell StockTesterGoodGuards StockGroundTarget
open StockTheoryLeafEnvelope (Request)
open StockPALeavesSymbolicThree (impF rightF invMatrix)

def raw (P : E) : E := invMatrix (.abs 0 (WBody P))
def a (_P : E) (C : Br) : E := .p 0 (bound C)
def D (P : E) (C : Br) : Br := neg (.all 0 (E.plug (a P C) 1 (raw P)))::C
def b (P : E) (C : Br) : E := .p 0 (bound (D P C))
def eqAt (P : E) (C : Br) : E := .eq (a P C) (b P C)
def leftPrincipal (P : E) (C : Br) : E :=
  E.arr (.ap (.abs 0 (WBody P)) (a P C)) (.ap (.abs 0 (WBody P)) (b P C))
def rightPrincipal (P : E) (C : Br) : E :=
  E.arr (.ap (.abs 0 (WBody P)) (b P C)) (.ap (.abs 0 (WBody P)) (a P C))
def Core (P : E) (C : Br) : E := .conj (leftPrincipal P C) (rightPrincipal P C)
def F (P : E) (C : Br) : Br :=
  rightF (eqAt P C) (Core P C) (neg (.arr (eqAt P C) (Core P C))::D P C)

def common (P : E) (C : Br) (u : Tree) : Tree :=
  .fresh 0 (.all 0 (raw P)) (bound C) (.fresh 0 (E.plug (a P C) 1 (raw P)) (bound (D P C))
    (impF (eqAt P C) (Core P C) u))

def L (r : Request) (φ : Fm) (P : E) (C : Br) :=
  exterior r φ P (a P C) (b P C) (a P C) (b P C) false (neg (leftPrincipal P C)::F P C)
def R (r : Request) (φ : Fm) (P : E) (C : Br) :=
  exterior r φ P (b P C) (a P C) (a P C) (b P C) true (neg (rightPrincipal P C)::F P C)
def qL (r : Request) (φ : Fm) (P : E) (C : Br) :=
  dirCov r φ P (a P C) (b P C) (a P C) (b P C) false (neg (leftPrincipal P C)::F P C)
def qR (r : Request) (φ : Fm) (P : E) (C : Br) :=
  dirCov r φ P (b P C) (a P C) (a P C) (b P C) true (neg (rightPrincipal P C)::F P C)
def tailPath : Site := [0,0,0,0,0,0,1]

theorem draft (r : Request) (φ : Fm) (P : E) (C : Br) :
    (invCase r φ P C).draft =
      common P C (.andF (leftPrincipal P C) (rightPrincipal P C) (L r φ P C .bot) (R r φ P C .bot)) := by
  simp only [invCase,gAndF,gImpF,one,two,directionDraft]
  rfl

theorem rows (r : Request) (φ : Fm) (P : E) (C : Br) :
    (invCase r φ P C).holes =
      [⟨[0,0,0,0,0,0]++tailPath,qL r φ P C⟩,
       ⟨[0,0,0,0,0,1]++tailPath,qR r φ P C⟩] := by
  simp only [invCase,gAndF,gImpF,one,two,directionOwnsExactHole,attach,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append]
  rfl

theorem rawOpen (P : E) (C : Br) (w : ClosedAt 0 (.abs 0 (WBody P))) :
    E.plug (b P C) 0 (E.plug (a P C) 1 (raw P)) = E.arr (eqAt P C) (Core P C) :=
  openInv w trivial

theorem commonShell {k : Nat} {P : E} {C : Br} (w : ClosedAt 0 (.abs 0 (WBody P)))
    (n : neg (E.invariant (.abs 0 (WBody P))) ∈ C) :
    Shell k C (F P C) (common P C) := by
  unfold common
  apply Shell.fresh _ _ _ n (Nat.le_refl _)
  apply Shell.fresh _ _ _ (List.Mem.head _) (Nat.le_refl _)
  change Shell k (neg (E.plug (b P C) 0 (E.plug (a P C) 1 (raw P))) :: D P C) _ _
  rw [rawOpen P C w]
  exact impShell (List.Mem.head _) (.here (F P C))

theorem commonRoute {P : E} {C H : Br} {p : Tree} {path : Site} {f : Tree → Tree}
    (w : ClosedAt 0 (.abs 0 (WBody P))) (next : Route (F P C) H p path f) :
    Route C H (common P C p) ([0,0,0,0,0] ++ path) (fun u => common P C (f u)) := by
  unfold common
  apply Route.fresh
  apply Route.fresh
  change Route (neg (E.plug (b P C) 0 (E.plug (a P C) 1 (raw P))) :: D P C) H _ _ _
  rw [rawOpen P C w]
  exact impRoute next

theorem branchChecks {k : Nat} (hk : 1 < k) (r : Request) (φ : Fm) (P : E) (C : Br) :
    Shell k (neg (leftPrincipal P C)::F P C) (qL r φ P C).roof (L r φ P C) ∧
    Shell k (neg (rightPrincipal P C)::F P C) (qR r φ P C).roof (R r φ P C) := by
  have ca : OK k [] (a P C) (.obj 0) := .p (by omega)
  have cb : OK k [] (b P C) (.obj 0) := .p (by omega)
  have inF : pos (eqAt P C) ∈ F P C := List.Mem.tail _ (List.Mem.head _)
  refine ⟨directionShell ⟨hk,ca,cb,List.Mem.head _,?_,rfl⟩,
          directionShell ⟨hk,cb,ca,List.Mem.head _,?_,rfl⟩⟩
  · exact decide_eq_true (List.Mem.tail _ inF)
  · exact decide_eq_true (List.Mem.tail _ inF)

theorem branchPair {r : Request} {φ : Fm} {P : E} {C : Br}
    (w : ClosedAt 0 (.abs 0 (WBody P))) :
    Route C (qL r φ P C).roof (invCase r φ P C).draft ([0,0,0,0,0,0]++tailPath)
      (fun x => common P C (.andF (leftPrincipal P C) (rightPrincipal P C) (L r φ P C x) (R r φ P C .bot))) ∧
    (∀ x, Route C (qR r φ P C).roof
      (common P C (.andF (leftPrincipal P C) (rightPrincipal P C) (L r φ P C x) (R r φ P C .bot)))
      ([0,0,0,0,0,1]++tailPath)
      (fun y => common P C (.andF (leftPrincipal P C) (rightPrincipal P C) (L r φ P C x) (R r φ P C y)))) := by
  have l : Route (neg (leftPrincipal P C)::F P C) (qL r φ P C).roof (L r φ P C .bot)
      tailPath (L r φ P C) := by
    simpa only [directionDraft,qL,L,tailPath] using
      (directionRoute (r := r) (φ := φ) (P := P) (a := a P C) (b := b P C)
        (e₁ := a P C) (e₂ := b P C) (rev := false) (C := neg (leftPrincipal P C)::F P C) trivial trivial)
  have rr : Route (neg (rightPrincipal P C)::F P C) (qR r φ P C).roof (R r φ P C .bot)
      tailPath (R r φ P C) := by
    simpa only [directionDraft,qR,R,tailPath] using
      (directionRoute (r := r) (φ := φ) (P := P) (a := b P C) (b := a P C)
        (e₁ := a P C) (e₂ := b P C) (rev := true) (C := neg (rightPrincipal P C)::F P C) trivial trivial)
  have h := independentArms l rr
  rw [draft]
  exact ⟨commonRoute w h.1,fun x => commonRoute w (h.2 x)⟩

end StockIndInvShell
