import SourceProofTransport.Source.StockIndInitialNumbers
import SourceProofTransport.Source.StockSourceRoofWell
import SourceProofTransport.Source.StockIndPrepareTotal

/-! Generic actual initial() no-refusal from source-owned guard roster
and the checked directional correlation. -/
namespace StockIndInitialGood
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockNatMatrixCov StockIndMatrixEnvelope
open StockNatCovFrame StockNatCovGuardFrame StockNatCovNumFrame StockNatCovInduction
open StockIndOriginalGuardTable StockIndInitialNumbers
open StockLocalNumberCheck StockGroundTarget StockGroundSource StockFiniteFormulaType

structure Initial (q : Cov) : Prop where
  minimum : 1 < q.owner.context.length
  authored : q.owner.rule = .ind q.matrix
  body : q.body = form (enter (nominal q.owner.scope) .nat) q.matrix
  header : q.valid q.owner.context.length = true
  inherited : ∃ P, q.roof = P++q.owner.target
  left : OK q.owner.context.length [] q.left (.obj 0)
  right : OK q.owner.context.length [] q.point (.obj 0)
  guards : Table q.owner

def moved (r : Request) (q : Cov) (oldCells : List Cell) : Frame :=
  let ν := nominal r.scope
  let tail := q.roof.length-2
  let left := selfBasis q.left tail
  let other : Basis := ⟨q.point,q.left,tail,q.line⟩
  ⟨StockNominalShells.push ν .nat q.left,StockNominalShells.push ν .nat q.point,
   ⟨left,other,q.line⟩::oldCells,
   (old r).map (fun g => if g.sort = SortTy.nat then {g with index := g.index+1} else g)⟩

theorem headerParts {q : Cov} (I : Initial q) :
    q.roof[0]? = some (neg (instBody q.body q.point)) ∧ q.roof[2]? = some (pos (.number q.left)) ∧
    q.roof[3]? = some (pos (instBody q.body q.left)) ∧ q.line.ends = (q.left,q.point) ∧
    q.line.check q.owner.context.length q.roof = true := by
  have flags := Bool.and_eq_true_iff.mp I.header
  obtain ⟨n,b,p,_,d⟩ := of_decide_eq_true (p := q.roof[0]? = some (neg (instBody q.body q.point)) ∧
    q.roof[2]? = some (pos (.number q.left)) ∧ q.roof[3]? = some (pos (instBody q.body q.left)) ∧
    q.roof[11]? = some (pos (.eq q.eqLeft q.eqRight)) ∧ q.line.ends = (q.left,q.point)) flags.1
  exact ⟨n,b,p,d,flags.2⟩

theorem admissible {q : Cov} (I : Initial q) :
    ∃ H, initial q = some H ∧ Good q.owner.context.length (q.owner.context.push .nat) q.roof H ∧
      Ports H q.matrix q.roof 3 0 := by
  let r := q.owner
  let k := r.context.length
  let ν := nominal r.scope
  have k0 : 0 < k := by have h := I.minimum; change 1 < k at h; omega
  have allow : r.context.allows .nat = true := decide_eq_true k0
  obtain ⟨cells,run,each⟩ := allNat I.guards allow
  let H := moved r q cells
  obtain ⟨P,cpt⟩ := I.inherited
  have same : q.roof.drop (q.roof.length-r.target.length) = r.target := by
    rw [cpt,List.length_append,Nat.add_sub_cancel]
    simp only [List.drop_left]
    rfl
  have gate : ¬ (q.body ≠ form (enter ν .nat) q.matrix ∨ r.rule ≠ .ind q.matrix ∨
      ¬ q.valid k ∨ q.roof.drop (q.roof.length-r.target.length) ≠ r.target) := by
    intro contradiction'
    rcases contradiction' with h | h | h | h
    · exact h I.body
    · exact h I.authored
    · exact h I.header
    · exact h same
  have selected : initial q = some H := by
    unfold initial
    change (if q.body ≠ form (enter ν .nat) q.matrix ∨ r.rule ≠ .ind q.matrix ∨
      ¬ q.valid k ∨ q.roof.drop (q.roof.length-r.target.length) ≠ r.target then none
      else ((List.range (r.context.depth .nat)).mapM (recipe r)).bind (fun xs => some (moved r q xs))) = _
    rw [ite_eq_right gate,run]
    rfl
  obtain ⟨minus,numHere,plus,orientation,check⟩ := headerParts I
  have length2 : 2 < q.roof.length := (List.getElem?_eq_some_iff.mp numHere).choose
  have firstL : BasisOK k q.roof (selfBasis q.left (q.roof.length-2)) :=
    selfOkay I.left length2 numHere
  have firstR : BasisOK k q.roof ⟨q.point,q.left,q.roof.length-2,q.line⟩ := by
    exact ⟨firstL.live,firstL.whereAt,check,orientation,I.left,I.right⟩
  have fitting := StockSourceRoofWell.frame r.context ν (StockKnownNumberTotal.nominalGround r.scope)
  have closed := StockIndPrepareTotal.groundNominal r
  have sameDepth : (r.context.push .nat).depth .nat = r.context.depth .nat+1 := by
    rw [Z3Source.OpenWf.depth allow]
    simp [Z3Source.under]
  have number : NumFrame k q.roof H ((r.context.push .nat).depth .nat) := by
    rw [sameDepth]
    intro i hi
    cases i with
    | zero =>
      exact ⟨_,rfl,firstL,firstR,rfl,rfl,check,orientation⟩
    | succ j =>
      have jold : j < q.owner.context.depth .nat := by change j < r.context.depth .nat; omega
      obtain ⟨b,e,O⟩ := each j jold
      have a := O.l.later P
      have b' := O.r'.later P
      have ch := lineMono b.across (fun _ h => List.mem_append_right P h) O.across
      rw [← cpt] at a b' ch
      exact ⟨b,e,a,b',O.left,O.right,ch,O.oriented⟩
  have sameSet : ∀ {s : SortTy}, s ≠ .nat → ∀ i, H.namesL s i = H.namesR s i := by
    intro s ne i
    change StockNominalShells.push ν .nat q.left s i = StockNominalShells.push ν .nat q.point s i
    rw [StockNominalShells.pushOther _ _ _ _ _ ne,StockNominalShells.pushOther _ _ _ _ _ ne]
  have gs : ∀ {s : SortTy} {i : Nat}, s ≠ .nat → (r.context.push .nat).allows s = true →
      i < (r.context.push .nat).depth s → GuardOK H q.roof s i (H.namesL s i) := by
    intro s i ne S0 Si
    rw [Ctx.allows_push] at S0
    rw [Z3Source.OpenWf.depth S0] at Si
    have bound : i < r.context.depth s := by simpa [Z3Source.under,ne] using Si
    obtain ⟨w,W,ws,wi⟩ := oldFound I.guards s i S0 bound
    have O := allOld I.guards W
    have dst : w.tag = H.namesL s i := by
      change w.tag = StockNominalShells.push ν .nat q.left s i
      rw [O.tag,ws,wi,StockNominalShells.pushOther _ _ _ _ _ ne]
    have nn : w.sort ≠ .nat := fun e => ne (ws.symm.trans e)
    have kept : w ∈ H.guards := by
      change w ∈ (old r).map (fun g => if g.sort = SortTy.nat then {g with index := g.index+1} else g)
      exact List.mem_map.mpr ⟨w,W,ite_eq_right nn⟩
    have carry : q.roof[q.roof.length-w.fromTail]? = some (pos (.guard s (H.namesL s i))) := by
      rw [cpt,indexCarry P r.target O.upper,← dst,← ws]
      exact O.face
    have up : w.fromTail ≤ q.roof.length := by
      rw [cpt,List.length_append]; have u := O.upper; omega
    exact ⟨w,kept,ws,wi,dst,O.lower,up,carry⟩
  have leftOpen : instBody q.body q.left = form H.namesL q.matrix := by
    rw [I.body]
    change _ = form (StockNominalShells.push ν .nat q.left) q.matrix
    rw [StockNatCovBinders.pushEq]
    exact formOpen ν closed .nat q.left (closedOfOK I.left) q.matrix
  have rightOpen : instBody q.body q.point = form H.namesR q.matrix := by
    rw [I.body]
    change _ = form (StockNominalShells.push ν .nat q.point) q.matrix
    rw [StockNatCovBinders.pushEq]
    exact formOpen ν closed .nat q.point (closedOfOK I.right) q.matrix
  refine ⟨H,selected,⟨I.minimum,Ctx.push_length _ _,pushFit fitting I.left,pushFit fitting I.right,
    pushClosed closed (closedOfOK I.left),pushClosed closed (closedOfOK I.right),sameSet,gs,number⟩,?_⟩
  exact ⟨by rwa [← leftOpen],by rwa [← rightOpen]⟩

end StockIndInitialGood
