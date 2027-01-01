import GradedClockACAProof.RawCertificateOpen
import GradedClockACAProof.ModelBuild
import GradedClockACAProof.ModelCertificateInduction
import GradedClockACAProof.ClosedOpening
import GradedClockArithmetic.ClosedOpening.ModelCertificateCases

/-! Global decorated-board proof in the original Π¹₁-CA₀ Hilbert
calculus, obtained from the actual typed continuation calculation
and the finite banks. All arithmetic values range over the saturated
term model; no proof or reply enumeration is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Aperture.Graded.Port.Numerical.GeneralUpper
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open L2Logic L2Logic.ACA0.Context L2Logic.ACA0.ArithmeticHenkin
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open ModelValue ModelGuard ModelControl ModelTypedPool ModelBuildRules
open ModelBuildConsume ModelCertificateInduction ModelPort ModelNumber
open ModelWire ModelWireControl RawCertificateOpen
open scoped Aperture.PRA.Packed

theorem firstMem (n d H k : Nat) (positive : 0<k) :
    CertificateInduction.layer n d H ∈ Layers.tower n d H k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Layers.tower]
    cases k with
    | zero => simp [CertificateInduction.layer,Layers.level,Layers.tower]
    | succ k => exact List.mem_append_left _ (ih (by omega))

variable {Θ : L2.Form → Prop} (Dg : SetDiagram Θ)
local notation "Db" => Dg.toLogicalDiagram
local notation "N" => Number Db
local notation "B" => predicateAssignment Db
local notation "Truth[" n "," d "," H "]" => ModelLogical.Rel B (ConeForm.T (boardNextPR n d) H)

/-- The actual checked closure rows only use their certified earlier
stored folds. Their inside computation is proved independently of
the outer fold soundness being established. -/
theorem closureLaw (n d H : Nat)
    (tables : ∀ l ∈ Layers.tower n d H n,Dg.Has l.setup)
    (q : Plan) (a : Form) (valid : q.valid n d=true) (base : q.base=true) (goal : q.goal=a)
    (body : Fold.bodyOK d a) (r : N) (age : letI := numberOps Db; lit q.depth=S r)
    (values prior : N)
    (captured : letI := numberOps Db; FoldModel.captures n d r prior q.pool values)
    (old : letI := numberOps Db; ∀ u,u≤ₚprior→∀ b,Fold.bodyOK d b→∀ x r,
      FoldModel.certified n d (FoldModel.row b r x) u → Law Dg n d H b x r) :
    letI := numberOps Db
    Law Dg n d H a (frame 4 (pairN (lit (planEncode q)) (pairN (lit q.pool.length) values))) r := by
  letI := numberOps Db
  letI := numberModel Db
  let C := closedCone Dg n d H
  have sup (b : Form) (h : .val (.fold b) ∈ q.pool) : Fold.bodyOK d b := by
    have e := entrySupport q valid (.fold b) h
    exact e
  obtain ⟨xs,eq,pool,stable⟩ := capturedInside («B»:=B) (T:=Truth[n,d,H]) (n:=n) (d:=d)
    (fun _=>0) r prior values q.pool sup old captured
  have len := lengthEq pool
  change Value B (Truth[n,d,H]) n d (fun _=>0) (.closed a) _ r
  rw [eq,len]
  intro Y k hk
  rw [openingCode]
  change Truth[n,d,H] (closure q xs) (put 4 Z k)
  apply closureOpen C
  have shifted := raisePool C true (fun _=>0) Y r q.pool xs (entrySupport q valid) pool
  rw [stable,←age,←base] at shifted
  have run := ModelBuild.buildGood Dg n d H tables q valid (extendNames Y (fun _=>0)) _ shifted
    (fun hf=>False.elim (by rw [base] at hf; contradiction))
  apply run
  intro y hy
  apply hk
  rw [Sem,base,goal,plainRead true a body.1,age] at hy
  exact (valueNames a 1 body.2.1 _ _ (fun i hi=>by
    have e : i=0 := by omega
    subst i
    rfl) _ _).mp hy

/-- All certificate cases, including malformed but accepted cache
fields and nonzero model directions, must be handled before invoking
the actual arithmetic induction. -/
theorem foldSound (n d H : Nat) (positive : 0<n)
    (tables : ∀ l ∈ Layers.tower n d H n,Dg.Has l.setup) :
    letI := numberOps Db
    FoldSound B (Truth[n,d,H]) n d := by
  letI := numberOps Db
  letI := numberModel Db
  let C := closedCone Dg n d H
  have I : FullInduction B := fullInduction Db (ZValue Db).symm (fun t=>(succValue Db t).symm)
  have setup := tables _ (firstMem n d H n positive)
  have all := certificateInduction Dg n d H setup (by
    intro t earlier a body x r cert
    cases FoldModel.localCase n d a r x t body cert with
    | number v cache bodyEq shape =>
      rw [shape,bodyEq]
      -- actual raw number opening with arbitrary cache
      exact numberOpeningRaw I C r v cache
    | closure q values prior shape valid base age goal small cap =>
      rw [shape]
      exact closureLaw Dg n d H tables q a valid base goal body r age values prior cap
        (fun u le=>earlier u (leTrans (leSucc le) small))
    | guard height m direction age child cache prior shape map small ok =>
      rw [shape]
      exact guardOpeningRaw C a body r age child height m direction cache map
        (earlier prior small a body child age ok)
    | paired w j direction age child cache prior blank budget shape map small ok =>
      rw [shape]
      exact pairOpeningRaw C a body w blank budget r age j direction child cache map
        (earlier prior small a body child age ok))
  intro a body U x r premise
  obtain ⟨t,cert⟩ := premise
  exact all t a body x r cert

theorem startModel (n d H : Nat) (positive : 0<n)
    (tables : ∀ l ∈ Layers.tower n d H n,Dg.Has l.setup) :
    letI := numberOps Db
    Truth[n,d,H] (dot : N) (put 0 Z Z) := by
  letI := numberOps Db
  letI := numberModel Db
  let C := closedCone Dg n d H
  have sound := foldSound Dg n d H positive tables
  let U := fun _ : Nat=>0
  have port : EntrySem B (Truth[n,d,H]) n d false U Z .port (protect (lit d) dot) :=
    ⟨protectValue C .out trivial U Z _ (dotOut U),
      protectValue C Form.request ⟨⟨numeralSupported d,trivial⟩,trivial⟩ U Z _ (dotRequest C U)⟩
  have pool : PoolSem B (Truth[n,d,H]) n d false U Z [.port] [protect (lit d) dot] := ⟨port,trivial⟩
  apply C
  intro a
  rw [Physical.startBuild,launch]
  have empty : (lit (Graded.Code.pool []) : N) = Physical.poolModel [] := by
    change lit (Aperture.Batch.encode 0 0) = pairN (lit 0) (lit 0)
    rw [litPair]
  rw [empty,Physical.prependPool]
  change pays (Truth[n,d,H]) (out (dot:N) (put 1 (pairN (at1 launchPlanPR a)
    (Physical.poolModel [protect (lit d) dot])) (put 9 Z Z)))
  rcases ModelBuild.launchCases n d a with ⟨i,hi,eq,plan,valid⟩ | ⟨large,_,_⟩
  · rw [plan]
    apply paysOut
    have run := ModelBuild.buildGood Dg n d H tables (Plan.initial i) valid U _ pool (fun _=>sound)
    apply run
    intro x hx
    exact observeT C x Z hx
  · apply paysOut
    apply C
    intro v
    rw [Physical.overwidth _ _ _ _ _ _ _ large]
    exact blocked C

/-- Native start proof using only the actual finite table equations.
The ambient extra theory is arbitrary (in particular empty).
This isolates the exact finite comprehension requirements from the
model calculation. -/
theorem startFromTables (n d H : Nat) (positive : 0<n) :
    D Θ ((Layers.tower n d H n).map Pi11CA0.Tests.Layer.setup)
      ((ConeForm.T (boardNextPR n d) H).compile Root.initial) := by
  apply extractSetAt
  intro Dg h
  let Dbase := Dg.toLogicalDiagram
  letI := numberOps Dbase
  letI := numberModel Dbase
  have tables : ∀ l∈Layers.tower n d H n,Dg.Has l.setup :=
    fun l hl=>h _ (List.mem_map.mpr ⟨l,hl,rfl⟩)
  have g := startModel Dg n d H positive tables
  have litNum (i : Nat) : mkNumber Dbase (.num i)=lit i := by
    induction i with
    | zero => exact (ZValue Dbase).symm
    | succ i ih => exact (succValue Dbase _).symm.trans (congrArg S ih)
  have code : (lit (Graded.Code.stack [.launch]) : Number Dbase) = put 0 Z Z := by
    change lit (Aperture.Batch.encode (Aperture.Batch.encode 0 0) 0 + 1) = consN (pairN (lit 0) (lit 0)) (lit 0)
    change S (lit (Aperture.Batch.encode (Aperture.Batch.encode 0 0) 0)) = S (pairN (pairN (lit 0) (lit 0)) (lit 0))
    rw [litPair,litPair]
  have e : (fun i=>mkNumber Dbase (Root.initial i)) = Aperture.Graded.ArrowFloor.Candidate.args2 dot (put 0 Z Z) := by
    funext i
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i
    · exact litNum _
    · exact (litNum _).trans code
  rw [e]
  exact g


theorem startDerives (n d : Nat) (positive : 0<n) : Pi11CA0.Derives (ObjectOrder.startGoal n d) := by
  unfold ObjectOrder.startGoal
  apply Layers.discharge n d 1 n (Γ:=[])
  · simp
  · intro X h
    change X ∈ ((ConeForm.T (boardNextPR n d) 1).compile Root.initial).freeSetVars at h
    rw [Relation.compileSetNames,ConeForm.T_setNames] at h
    simp at h
    omega
  exact startFromTables (Θ:=Pi11CA0.Extra) n d 1 positive

/-- Literal checked object well-order proof at every fixed external
level and width, for the original numerical order including padding. -/
theorem derives (n d : Nat) : Pi11CA0.Derives (ObjectOrder.sentence n d) :=
  ObjectOrder.fromStart n d (startDerives n d)

theorem checked (n d : Nat) : ∃ c,Pi11CA0.check c (ObjectOrder.sentence n d)=true :=
  (Pi11CA0.derivesIffCheck _).mp (derives n d)

#print axioms startFromTables
#print axioms checked
end Aperture.Graded.Port.Numerical.GeneralUpper
