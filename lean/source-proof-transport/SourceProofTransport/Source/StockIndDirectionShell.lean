import SourceProofTransport.Source.StockIndCheckedShell
import SourceProofTransport.Source.StockIndPrepareRoster
import SourceProofTransport.Source.StockTesterGoodGuards

/-! An actual symbolic Inv branch with its exact authored covariance
hole. Unlike a final audit, this verifies the stationary arithmetic
sibling and supplies the ordered opening path before seeing a fill. -/
namespace StockIndDirectionShell
open Z3Source RichGentzen RichGentzen.Signed
open StockIndMatrixEnvelope StockIndCovFrameWitness StockIndPlugRoute
open StockIndCheckedShell StockGroundTarget StockLocalNumberCheck StockTesterGoodGuards
open StockTheoryLeafEnvelope (Request)
open StockPALeavesSymbolicThree (impF rightF numberFrom)

theorem opens (P a : E) (h : ClosedAt 0 a) :
    E.plug a 0 (WBody P) = E.conj (.number a) (instBody P a) := by
  let M := plugAction a h
  change M.act 0 (.conj (.number (.slot 0)) P) = _
  have z : M.act 0 (.slot 0) = a := rfl
  simp only [M.conj,mapNumber,z]
  rfl

theorem impShell {k : Nat} {C H : Br} {f : Tree → Tree} {a b : E}
    (src : neg (.arr a b) ∈ C) (next : Shell k (rightF a b C) H f) :
    Shell k C H (fun u => impF a b (f u)) := by
  exact .notF (.conj a (.neg b)) src
    (.andT a (.neg b) (List.Mem.head _)
      (.notT b (List.Mem.tail _ (List.Mem.head _)) next))

theorem impRoute {C H : Br} {p : Tree} {path : Site} {f : Tree → Tree} {a b : E}
    (next : Route (rightF a b C) H p path f) :
    Route C H (impF a b p) ([0,0,0] ++ path) (fun q => impF a b (f q)) :=
  .notF (.conj a (.neg b)) (.andT a (.neg b) (.notT b next))

def middle (P a b : E) (C : Br) : Br :=
  let W := E.abs 0 (WBody P)
  let na := E.number a
  let nb := E.number b
  let pa := instBody P a
  let pb := instBody P b
  [neg (.conj nb pb),pos na,pos pa,pos (.conj na pa)] ++ rightF (.ap W a) (.ap W b) C

def exterior (r : Request) (φ : Fm) (P a b e₁ e₂ : E) (rev : Bool) (C : Br) (u : Tree) : Tree :=
  let q := dirCov r φ P a b e₁ e₂ rev C
  let W := E.abs 0 (WBody P)
  let na := E.number a
  let nb := E.number b
  let pa := instBody P a
  let pb := instBody P b
  impF (.ap W a) (.ap W b) (.betaT 0 (WBody P) a (.andT na pa
    (.betaF 0 (WBody P) b (.andF nb pb (numberFrom (neg nb::middle P a b C) a b q.line) u))))

theorem directionDraft (r : Request) (φ : Fm) (P a b e₁ e₂ : E) (rev : Bool) (C : Br) :
    (invDirection r φ P a b e₁ e₂ rev C).draft = exterior r φ P a b e₁ e₂ rev C .bot := rfl

structure Header (k : Nat) (r : Request) (φ : Fm) (P a b e₁ e₂ : E) (rev : Bool) (C : Br) : Prop where
  level : 1 < k
  aType : OK k [] a (.obj 0)
  bType : OK k [] b (.obj 0)
  signed : neg (.arr (.ap (.abs 0 (WBody P)) a) (.ap (.abs 0 (WBody P)) b)) ∈ C
  line : (dirCov r φ P a b e₁ e₂ rev C).line.check k C = true
  ends : (dirCov r φ P a b e₁ e₂ rev C).line.ends = (a,b)

theorem directionShell {k : Nat} {r : Request} {φ : Fm} {P a b e₁ e₂ : E} {rev : Bool} {C : Br}
    (h : Header k r φ P a b e₁ e₂ rev C) :
    Shell k C (dirCov r φ P a b e₁ e₂ rev C).roof (exterior r φ P a b e₁ e₂ rev C) := by
  let q := dirCov r φ P a b e₁ e₂ rev C
  let W := E.abs 0 (WBody P)
  let na := E.number a
  let nb := E.number b
  let pa := instBody P a
  let pb := instBody P b
  let F := middle P a b C
  let G := rightF (.ap W a) (.ap W b) C
  have numIn : pos na ∈ neg nb::F :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have lineIn : q.line.check k (neg nb::F) = true := by
    apply lineMono q.line _ h.line
    intro f hf
    simp only [F,middle,rightF,List.cons_append,List.nil_append]
    repeat apply List.Mem.tail
    exact hf
  have numOut : (numberFrom (neg nb::F) a b q.line).check k (neg nb::F) = true :=
    numberFromChecked numIn (List.Mem.head _) h.aType h.bType h.level lineIn h.ends
  apply impShell h.signed
  apply Shell.betaT _ _ _ (show pos (.ap W a) ∈ G from List.Mem.tail _ (List.Mem.head _))
  rw [opens P a (closedOfOK h.aType)]
  apply Shell.andT _ _ (List.Mem.head _)
  apply Shell.betaF _ _ _ (show neg (.ap W b) ∈ pos na::pos pa::pos (.conj na pa)::G from
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  rw [opens P b (closedOfOK h.bType)]
  exact .andFR nb pb _ (List.Mem.head _) numOut (.here q.roof)

theorem directionRoute {r : Request} {φ : Fm} {P a b e₁ e₂ : E} {rev : Bool} {C : Br}
    (ha : ClosedAt 0 a) (hb : ClosedAt 0 b) :
    Route C (dirCov r φ P a b e₁ e₂ rev C).roof (invDirection r φ P a b e₁ e₂ rev C).draft
      [0,0,0,0,0,0,1] (exterior r φ P a b e₁ e₂ rev C) := by
  let q := dirCov r φ P a b e₁ e₂ rev C
  rw [directionDraft]
  apply impRoute
  apply Route.betaT
  rw [opens P a ha]
  apply Route.andT
  apply Route.betaF
  rw [opens P b hb]
  exact .andFR _ _ _ (.here q.roof)

end StockIndDirectionShell
