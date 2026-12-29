import SourceProofTransport.Source.StockIndMemberServeLocal
import SourceProofTransport.Source.StockIndPrepareRoster

/-! Two exact source-prepared member demands, checked modularly without
kernel reducing the actual returned proof at root. -/
set_option maxHeartbeats 65000
set_option pp.maxSteps 320
namespace StockIndMemberSourceFields
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockIndMatrixEnvelope StockNatMatrixCov
open StockGroundTarget StockNatMemberTotal StockPreparedNatPair StockLinkedNumberTotal
open StockIndPrepareRoster StockIndMemberServeLocal

def source : Root := ⟨StockIndMemberSymbolic.Smoke.c,StockIndMemberSymbolic.Smoke.source⟩

theorem sourceExists : (reserve source []).isSome = true := by decide

def sealed : Sealed source [] :=
  ⟨(reserve source []).get sourceExists, Option.eq_some_of_isSome sourceExists⟩

def phi : Fm := .memN (.var 0) 0
def nu : Names := nominal sealed.request.scope
def L : E := form (enter nu .nat) phi
def S : E := form (enter nu .nat) phi.substSucc
def Z : E := form nu (phi.subst .nat 0 (.num .zero))
def work (rev : Bool) : Cov := pair sealed.request phi L S Z rev

theorem firstSource (p : Prepared sealed.request) :
    p.plan.holes.map SiteHole.work = [work false,work true] :=
  actualWorks sealed p phi rfl

theorem exactMatrix (rev : Bool) : (work rev).matrix = phi := rfl

def frame (rev : Bool) : Frame :=
  let q := work rev
  let t := q.roof.length-2
  let d : Cell := ⟨selfBasis q.left t,⟨q.point,q.left,t,q.line⟩,q.line⟩
  let g : GuardCell := ⟨.real,0,nu .real 0,q.owner.target.length⟩
  ⟨StockNominalShells.push nu .nat q.left,StockNominalShells.push nu .nat q.point,[d],[g]⟩

theorem initialExact (rev : Bool) : initial (work rev) = some (frame rev) := by
  cases rev <;> rfl

def n : NumTm := .var 0
def C (rev : Bool) : Br := (work rev).roof
def k (rev : Bool) : Nat := (work rev).owner.context.length
def D (rev : Bool) : Line := (work rev).line
def R (rev : Bool) : E := (frame rev).namesL .real 0
def a (rev : Bool) : E := num (frame rev).namesL n
def b (rev : Bool) : E := num (frame rev).namesR n
def Q (rev : Bool) : NatPair := memberNeed (frame rev) n 0 (C rev) (D rev)

theorem k2 (rev : Bool) : 1 < k rev := by cases rev <;> decide
theorem wf (rev : Bool) : well (k rev) (C rev) = true := by cases rev <;> decide
theorem same (rev : Bool) : R rev = (frame rev).namesR .real 0 := by cases rev <;> rfl
theorem good (rev : Bool) : (frame rev).guardAt .real 0 (C rev) (R rev) = true := by cases rev <;> decide
theorem dExact (rev : Bool) : scopedLine (frame rev) n = some (D rev) := by cases rev <;> rfl
theorem closed (rev : Bool) : ClosedAt 0 (R rev) := by cases rev <;> trivial
theorem aOK (rev : Bool) : OK (k rev) [] (a rev) (.obj 0) := by cases rev <;> constructor <;> decide
theorem bOK (rev : Bool) : OK (k rev) [] (b rev) (.obj 0) := by cases rev <;> constructor <;> decide
theorem plus (rev : Bool) : (C rev)[3]? = some (pos (.ap (R rev) (a rev))) := by cases rev <;> rfl
theorem minus (rev : Bool) : (C rev)[0]? = some (neg (.ap (R rev) (b rev))) := by cases rev <;> rfl
theorem leftVal (rev : Bool) : (Q rev).l.value = a rev := by cases rev <;> rfl
theorem rightVal (rev : Bool) : (Q rev).r.value = b rev := by cases rev <;> rfl
theorem wfQ (rev : Bool) : well (k rev) (Q rev).roof = true := by cases rev <;> decide
theorem checkD (rev : Bool) : (D rev).check (k rev) (Q rev).roof = true := by cases rev <;> decide
theorem endsD (rev : Bool) : (D rev).ends = (a rev,b rev) := by cases rev <;> rfl

def basis (rev right : Bool) : StockScopedLinkedNumber.Basis :=
  ⟨a rev,6,if right then D rev else .refl (a rev)⟩
def plan (rev right : Bool) : NumPlan := if right then (Q rev).r else (Q rev).l
theorem basisAt (rev right : Bool) :
    (plan rev right).layout[0]? = some (basis rev right) := by cases rev <;> cases right <;> rfl
theorem basisRow (rev right : Bool) :
    (Q rev).roof[(basis rev right).port]? = some (pos (.number (basis rev right).atSource)) := by
  cases rev <;> cases right <;> rfl
theorem basisChecked (rev right : Bool) :
    (basis rev right).toTarget.check (k rev) (Q rev).roof = true := by
  cases right
  · cases rev <;> decide
  · cases rev <;> decide
theorem basisEnds (rev right : Bool) :
    (basis rev right).toTarget.ends = ((basis rev right).atSource,(plan rev right).decode .nat 0) := by
  cases rev <;> cases right <;> rfl
theorem basisType (rev right : Bool) :
    OK (k rev) [] (plan rev right |>.decode .nat 0) (.obj 0) := by
  cases right
  · exact aOK rev
  · exact bOK rev

theorem supported (rev right : Bool) : Base (k rev) (plan rev right) (Q rev).roof := by
  intro i hi
  have z : i = 0 := by
    have e : (plan rev right).term = .var 0 := by cases rev <;> cases right <;> rfl
    rw [e] at hi
    simpa [StockScopedNumber.uses] using hi
  subst i
  exact ⟨basis rev right,basisAt rev right,basisRow rev right,basisChecked rev right,
    basisEnds rev right,aOK rev,basisType rev right⟩

/-- All certificate fields are inferred from the two original saved
work requests and their exact source guard and result positions. -/
theorem originalInputs (rev : Bool) : Inputs (work rev) (frame rev) n 0 (D rev) :=
  ⟨initialExact rev, exactMatrix rev,k2 rev,wf rev,same rev,good rev,dExact rev,
    closed rev,aOK rev,bOK rev,plus rev,minus rev,
    ⟨leftVal rev,rightVal rev,wfQ rev,checkD rev,endsD rev,supported rev false,supported rev true⟩⟩

theorem eachDirection (rev : Bool) :
    ∃ t, serveCov (work rev) = some t ∧ t.audit (k rev) (C rev) = true :=
  dispatch (originalInputs rev)

/-- Transport to the actual ordered sites in any original Prepared
sender, without reducing its parked proof or recomputing its proof work. -/
theorem actualCovariances (p : Prepared sealed.request) :
    ∃ a b x y, p.plan.holes = [a,b] ∧
    serveCov a.work = some x ∧ serveCov b.work = some y ∧
    x.audit a.work.owner.context.length a.work.roof = true ∧
    y.audit b.work.owner.context.length b.work.roof = true := by
  obtain ⟨x,fx,ax⟩ := eachDirection false
  obtain ⟨y,fy,ay⟩ := eachDirection true
  have own := firstSource p
  cases hp : p.plan.holes with
  | nil => simp [hp] at own
  | cons a tail =>
    cases tail with
    | nil => simp [hp] at own
    | cons b tail =>
      cases tail with
      | nil =>
        simp [hp] at own
        obtain ⟨ea,eb⟩ := own
        exact ⟨a,b,x,y,rfl,ea ▸ fx,eb ▸ fy,ea ▸ ax,eb ▸ ay⟩
      | cons e tail => simp [hp] at own

end StockIndMemberSourceFields
