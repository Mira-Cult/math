import ParameterFreeReaders.FailureReader

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

/-- A bounded descending-sequence inspector. The recursion builds
a continuation; it does not query every possible step eagerly. -/
def FuelTy : Ty := .arr .nat (.arr .nat .nat)
def fuelBase : Term := .lam (.lam (.var 1))

def fuelStep (readCode succCode cmpCode : Nat) : Term :=
  let next := Term.prim readCode (.prim succCode (.var 1) (.num 0)) (.num 0)
  let yes := Term.app (.app (.var 6) (.prim succCode (.var 5) (.num 0))) (.var 3)
  let body := lazyChoose (.prim cmpCode (.var 0) (.var 1)) yes (.var 3)
  .lam (.lam (.lam (.lam (.app (.lam body) next))))

theorem fuelBaseLevel : LevelTyped 0 [] fuelBase FuelTy := by
  exact .lam (natAtLevel 0) (.lam (natAtLevel 0) (.var rfl (natAtLevel 0)))

theorem fuelStepLevel (readCode succCode cmpCode : Nat) :
    LevelTyped 0 [] (fuelStep readCode succCode cmpCode)
      (.arr .nat (.arr FuelTy FuelTy)) := by
  let N := natAtLevel 0
  let F := arrowAtLevel N (arrowAtLevel N N)
  unfold fuelStep
  apply LevelTyped.lam N
  apply LevelTyped.lam F
  apply LevelTyped.lam N
  apply LevelTyped.lam N
  apply LevelTyped.app
  · apply LevelTyped.lam N
    apply lazyChooseLevel
    · exact .prim (.var rfl N) (.var rfl N)
    · exact .var rfl N
    · exact .app (.app (.var rfl F) (.prim (.var rfl N) .num)) (.var rfl N)
  · exact .prim (.prim (.var rfl N) .num) .num

def FuelResult (lt : Nat → Nat → Prop) (g : Nat → Nat) (fuel i v : Nat) : Candidate :=
  fun ans => g i=v → v<fuel → FailureAnswer lt g ans

def FuelCandidate (op : Op) (lt : Nat → Nat → Prop) (g : Nat → Nat) (fuel : Nat) : Candidate :=
  NumAll op (fun i => NumAll op (fun v => FuelResult lt g fuel i v))

theorem fuelBaseReal (op : Op) (lt : Nat → Nat → Prop) (g : Nat → Nat) (E : List Value) :
    RealComp op (FuelCandidate op lt g 0) fuelBase E := by
  apply evalNumLam
  intro i
  apply evalNumLam
  intro v
  exact ⟨.num i,.var rfl,fun _ h => False.elim (by omega)⟩

theorem fuelStepReal (op : Op) (lt : Nat → Nat → Prop) (g : Nat → Nat)
    (readCode succCode cmpCode : Nat)
    (hread : ∀ i, op readCode i 0=g i)
    (hsucc : ∀ i, op succCode i 0=i+1)
    (hyes : ∀ a b, lt a b → op cmpCode a b=1)
    (hno : ∀ a b, ¬lt a b → op cmpCode a b=0)
    (hbound : ∀ a b, lt a b → a<b) (E : List Value) :
    RealComp op (NumAll op (fun f => Arr op (FuelCandidate op lt g f)
      (FuelCandidate op lt g (f+1)))) (fuelStep readCode succCode cmpCode) E := by
  unfold fuelStep
  apply evalNumLam
  intro f
  apply evalLam
  intro prev hp
  apply evalNumLam
  intro i
  apply evalNumLam
  intro v
  let Ep := [.num v,.num i,prev,.num f]++E
  let y := g (i+1)
  let Ey := .num y::Ep
  let next := Term.prim readCode (.prim succCode (.var 1) (.num 0)) (.num 0)
  let yes := Term.app (.app (.var 6) (.prim succCode (.var 5) (.num 0))) (.var 3)
  let no := Term.var 3
  let cond := Term.prim cmpCode (.var 0) (.var 1)
  have hnext : Eval op next Ep (.num y) := by
    change Eval op _ _ (.num (g (i+1)))
    rw [← hread (i+1),← hsucc i]
    exact .prim (.prim (.var rfl) .num) .num
  have hbody : RealComp op (FuelResult lt g (f+1) i v) (lazyChoose cond yes no) Ey := by
    by_cases hlt : lt y v
    · have hcond : Eval op cond Ey (.num 1) := by
        rw [← hyes y v hlt]; exact .prim (.var rfl) (.var rfl)
      let E' := [.num 0,.lam no Ey,.num 0]++Ey
      have hj : Eval op (.prim succCode (.var 5) (.num 0)) E' (.num (i+1)) := by
        rw [← hsucc i]; exact .prim (.var rfl) .num
      have hr : RealComp op (FuelResult lt g f (i+1) y) yes E' := by
        exact evalNumApp (evalNumApp (evalVar (i:=6) rfl hp) hj) (.var rfl)
      obtain ⟨w,hw,hgood⟩ := hr
      refine ⟨w,lazyChooseOne hcond hw,?_⟩
      intro he hv
      exact hgood rfl (by have := hbound y v hlt; omega)
    · have hc : Eval op cond Ey (.num 0) := by
        rw [← hno y v hlt]; exact .prim (.var rfl) (.var rfl)
      refine ⟨.num i,lazyChooseZero hc (.var rfl),?_⟩
      intro he hv
      exact ⟨i,rfl,by simpa [y,he] using hlt⟩
  obtain ⟨w,hw,hgood⟩ := hbody
  exact ⟨w,.app .lam hnext (.beta hw),hgood⟩

/-- The concrete failure-predicate TI instance at the natural
ordering. Its progressiveness argument is unused: the bounded
natural-number inspection directly realizes the conclusion. -/
def fuelTI (readCode succCode cmpCode : Nat) : Term :=
  .lam (.lam (.lam (.lam (.lam
    (.app (.var 0) (.lam
      (.app (.app (.recur (.prim succCode (.var 4) (.num 0)) fuelBase
        (fuelStep readCode succCode cmpCode)) (.var 2)) (.var 4))))))))

theorem fuelTILevel (readCode succCode cmpCode : Nat) :
    LevelTyped 0 [] (fuelTI readCode succCode cmpCode)
      (.arr (CReverse .nat (RowReaders.J .nat) FailureType) (.arr .nat (.arr .nat FailureType))) := by
  let N := natAtLevel 0
  let JN := J_atLevel N
  let F := arrowAtLevel N (arrowAtLevel JN N)
  let C := CReverse_atLevel N JN F
  unfold fuelTI
  apply LevelTyped.lam C
  apply LevelTyped.lam N
  apply LevelTyped.lam N
  apply LevelTyped.lam N
  apply LevelTyped.lam JN
  apply LevelTyped.app (.var rfl JN)
  apply LevelTyped.lam N
  apply LevelTyped.app
  · apply LevelTyped.app
    · exact .recur (.prim (.var rfl N) .num) (fuelBaseLevel.closedInContext _)
        ((fuelStepLevel readCode succCode cmpCode).closedInContext _)
    · exact .var rfl N
  · exact .var rfl N

theorem fuelTIReal (op : Op) (lt : Nat → Nat → Prop) (g : Nat → Nat)
    (readCode succCode cmpCode : Nat)
    (hread : ∀ i, op readCode i 0=g i)
    (hsucc : ∀ i, op succCode i 0=i+1)
    (hyes : ∀ a b, lt a b → op cmpCode a b=1)
    (hno : ∀ a b, ¬lt a b → op cmpCode a b=0)
    (hbound : ∀ a b, lt a b → a<b) :
    let R := FailureAnswer lt g
    let B : Nat → Candidate := fun _ v => v=.num 0
    let F := FailurePredicate op R g
    RealComp op (Arr op (CRev op B (RelationCandidate op R lt) F)
      (NumAll op (fun v => Arr op (B v) (F v)))) (fuelTI readCode succCode cmpCode) [] := by
  dsimp only
  unfold fuelTI
  apply evalLam
  intro prog hprog
  apply evalNumLam
  intro v
  apply evalLam
  intro b hb
  apply evalNumLam
  intro i
  apply evalLam
  intro eq heq
  apply evalApp (evalVar rfl heq)
  apply evalLam
  intro token ht
  let E := [token,eq,.num i,b,.num v,prog]
  have hcounter : Eval op (.prim succCode (.var 4) (.num 0)) E (.num (v+1)) := by
    rw [← hsucc v]; exact .prim (.var rfl) .num
  obtain ⟨base,hbase,hb⟩ := fuelBaseReal op lt g E
  obtain ⟨step,hstep,hs⟩ := fuelStepReal op lt g readCode succCode cmpCode hread hsucc hyes hno hbound E
  have it : ∀ k f a, FuelCandidate op lt g f a →
      ∃ w, Iterate op step f k a w ∧ FuelCandidate op lt g (f+k) w := by
    intro k
    induction k with
    | zero => intro f a ha; exact ⟨a,.zero,by simpa using ha⟩
    | succ k ih =>
      intro f a ha
      obtain ⟨s,hsa,hsp⟩ := applyNum hs f
      obtain ⟨b,hba,hbb⟩ := applyReal hsp ha
      obtain ⟨w,hw,hw'⟩ := ih (f+1) b hbb
      exact ⟨w,.succ hsa hba hw,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hw'⟩
  obtain ⟨state,hstate,hs⟩ := it (v+1) 0 base hb
  have hr : RealComp op (FuelCandidate op lt g (v+1))
      (.recur (.prim succCode (.var 4) (.num 0)) fuelBase (fuelStep readCode succCode cmpCode)) E :=
    ⟨state,.recur hcounter hbase hstep hstate,by simpa using hs⟩
  have hout : RealComp op (FuelResult lt g (v+1) i v)
      (.app (.app (.recur (.prim succCode (.var 4) (.num 0)) fuelBase (fuelStep readCode succCode cmpCode))
        (.var 2)) (.var 4)) E := evalNumApp (evalNumApp hr (.var rfl)) (.var rfl)
  obtain ⟨w,hw,hgood⟩ := hout
  exact ⟨w,hw,hgood ht.2 (by omega)⟩

#print axioms fuelTILevel
#print axioms fuelTIReal

end ParameterFreeReaders.ObjectID
