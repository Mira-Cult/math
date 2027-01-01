import GradedClockACAProof.ModelBuildConsume
import GradedClocks.ClosedOpening.Numerical.BuildCases

/-! Every legal Build choice is covered. The induction is on the
actual finite external fuel. Inside stored folds the certificate
soundness premise is not used; the inside mask interprets captured
folds by their opening law instead. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Aperture.Graded.Port.Numerical.ModelBuild
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open L2Logic L2Logic.ACA0.ArithmeticHenkin
open ModelValue ModelGuard ModelControl ModelTypedPool ModelBuildRules ModelBuildConsume
open scoped Aperture.PRA.Packed

variable {Θ : L2.Form → Prop} (Dg : SetDiagram Θ)
local notation "Db" => Dg.toLogicalDiagram
local notation "N" => Number Db
local notation "B" => predicateAssignment Db
local notation "Truth[" n "," d "," H "]" => ModelLogical.Rel B (ConeForm.T (boardNextPR n d) H)

private theorem buildAux (n d H : Nat)
    (tables : ∀ l ∈ Layers.tower n d H n,Dg.Has l.setup) (j : Nat) (q : Plan)
    (size : q.fuel=j) (valid : q.valid n d = true) (U : Nat → Nat) (xs : List N)
    (pool : letI := numberOps Db
      PoolSem B (Truth[n,d,H]) n d q.base U (lit q.depth) q.pool xs)
    (sound : letI := numberOps Db; q.base=false→FoldSound B (Truth[n,d,H]) n d) :
    letI := numberOps Db
    BuildGood B (Truth[n,d,H]) n d q U xs := by
  letI := numberOps Db
  letI := numberModel Db
  let C := closedCone Dg n d H
  have I : FullInduction B := fullInduction Db (ZValue Db).symm (fun t=>(succValue Db t).symm)
  induction j using Nat.strongRecOn generalizing q U xs with
  | ind j ih =>
    intro x k hk
    apply C
    intro a
    have len := lengthEq pool
    have pLen : F (Physical.poolModel xs)=lit q.pool.length := by rw [Physical.poolLength,len]
    obtain ⟨i,_,_,step⟩ := Physical.buildActual n d x k (Physical.poolModel xs) a q q.pool.length pLen
    change pays (Truth[n,d,H]) (at2 (boardNextPR n d) (pairN x
      (put 1 (pairN (lit (planEncode q)) (Physical.poolModel xs)) k)) a)
    rw [step]
    cases e : q.build n d q.pool.length i with
    | none => exact blocked C
    | some move =>
      have casesM := Aperture.Graded.Port.Numerical.buildCases e
      cases casesM with
      | pick i has =>
        obtain ⟨ent,got,offers⟩ : ∃ ent,q.pool[i]?=some ent∧ent.offers q.goal := by
          unfold Plan.has at has
          cases h : q.pool[i]? with
          | none => simp [h] at has
          | some ent => exact ⟨ent,rfl,by simpa [h] using has⟩
        obtain ⟨v,hv,sem⟩ := atEntry pool got
        exact pickRead C xs i hv (hk v (offered sem offers))
      | bind t fuel mask child tv =>
        cases goal : q.goal with
        | out | slot _ => simp [Plan.childBind,goal] at child
        | arr a b =>
          have eq : t=q.lambda a b := by simpa [Plan.childBind,goal] using child.symm
          subst t
          have smaller : (q.lambda a b).fuel<j := by simp [Plan.lambda,Plan.child,←size]; omega
          have run : ∀ y,Sem B (Truth[n,d,H]) n d q.base U (lit q.depth) a y →
              BuildGood B (Truth[n,d,H]) n d (q.lambda a b) U (y::xs) := by
            intro y hy
            exact ih _ smaller _ rfl tv U _ ⟨hy,pool⟩ sound
          have g := arrowClosure C q a b xs U (arrMask q valid goal) run
          apply paysOut
          apply hk
          rw [goal]
          exact protectSem C q.base U _ _ (goal ▸ goalSupport q valid) _ g
        | closed a =>
          have eq : t=q.enter a := by simpa [Plan.childBind,goal] using child.symm
          subst t
          have outer : q.base=false := by
            cases b:q.base with
            | false => rfl
            | true => have h:=mask b; simp [goal,Form.plain] at h
          have ok : Supported d (.closed a) := goal ▸ goalSupport q valid
          have smaller : (q.enter a).fuel<j := by simp [Plan.enter,←size]; omega
          have run : ∀ Y,BuildGood B (Truth[n,d,H]) n d (q.enter a) (extendNames Y U)
              (xs.map (Physical.shiftedSlot d)) := by
            intro Y
            have p := raisePool C q.base U Y (lit q.depth) q.pool xs
              (entrySupport q valid) pool
            rw [outer] at p
            exact ih _ smaller _ rfl tv (extendNames Y U) _ p (fun _=>sound outer)
          have g := ordinaryClosure C q a xs U ok.1 run
          apply paysOut
          apply hk
          rw [goal]
          exact protectSem C q.base U _ _ ok _ g
        | fold a =>
          have eq : t=q.store a := by simpa [Plan.childBind,goal] using child.symm
          subst t
          have outer : q.base=false := by
            cases b:q.base with
            | false => rfl
            | true => have h:=mask b; simp [goal,Form.plain] at h
          have ok : Fold.bodyOK d a := by have s := goalSupport q valid; rw [goal] at s; exact s
          have p := pool
          rw [outer] at p
          have cap := freezeCertified U (lit q.depth) q.pool xs p
          have cert := FoldModel.closureCertificate I n d a (lit q.depth) (Physical.packModel xs)
            (q.store a) ok tv rfl rfl rfl cap
          have len' : (q.store a).pool.length = xs.length := by simp [Plan.store,len]
          rw [len'] at cert
          have g : Value B (Truth[n,d,H]) n d U (.fold a) (closure (q.store a) xs) (lit q.depth) := cert
          apply paysOut
          apply hk
          rw [goal,Sem,outer,falseRead]
          exact protectValue C (.fold a) ok U _ _ g
      | feed a fuel mask lv rv =>
        have sl : (q.child (.arr a q.goal)).fuel<j := by simp [Plan.child,←size]; omega
        have sr : (q.child a).fuel<j := by simp [Plan.child,←size]; omega
        have left := ih _ sl _ rfl lv U xs pool sound
        have right := ih _ sr _ rfl rv U xs pool sound
        apply paysOut
        apply left x
        intro f hf
        apply secondBuild C
        apply right f
        intro y hy
        have hf' := protectSem C q.base U (lit q.depth) (.arr a q.goal)
          (goalSupport _ lv) f hf
        have am := arrMask (q.child (.arr a q.goal)) lv rfl
        change q.base=true→a.plain ∧ q.goal.plain at am
        rw [Sem,arrRead _ _ _ am] at hf'
        exact hf' y hy k hk
      | «seal» f a b fuel mask body fv sealOK height =>
        have smaller : (q.child f).fuel<j := by simp [Plan.child,←size]; omega
        have left := ih _ smaller _ rfl fv U xs pool sound
        apply paysOut
        apply left x
        intro f hf
        exact sealResult Dg n d H q _ a b U body fv sealOK height mask tables sound f k hf hk
      | replay f b fuel mask body fv replayOK =>
        have smaller : (q.child f).fuel<j := by simp [Plan.child,←size]; omega
        have left := ih _ smaller _ rfl fv U xs pool sound
        apply paysOut
        apply left x
        intro f hf
        exact replayResult Dg n d H q _ b U body fv replayOK mask sound f k hf hk

theorem buildGood (n d H : Nat) (tables : ∀ l ∈ Layers.tower n d H n,Dg.Has l.setup)
    (q : Plan) (valid : q.valid n d = true) (U : Nat → Nat) (xs : List N)
    (pool : letI := numberOps Db
      PoolSem B (Truth[n,d,H]) n d q.base U (lit q.depth) q.pool xs)
    (sound : letI := numberOps Db; q.base=false→FoldSound B (Truth[n,d,H]) n d) :
    letI := numberOps Db
    BuildGood B (Truth[n,d,H]) n d q U xs :=
  buildAux Dg n d H tables _ q rfl valid U xs pool sound

#print axioms buildGood
end Aperture.Graded.Port.Numerical.ModelBuild
