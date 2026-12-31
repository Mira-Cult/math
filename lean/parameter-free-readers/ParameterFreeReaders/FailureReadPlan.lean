import ParameterFreeReaders.ArithmeticTruth
import ParameterFreeReaders.RowLevel

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

/-- A returned numerical index is a witness that the requested
strict comparison failed on the oracle sequence. -/
def FailureAnswer (lt : Nat → Nat → Prop) (g : Nat → Nat) : Candidate :=
  fun v => ∃ i, v=.num i ∧ ¬lt (g (i+1)) (g i)

def RelationCandidate (op : Op) (R : Candidate) (lt : Nat → Nat → Prop) : Nat → Nat → Candidate :=
  fun a b => RowRealizability.J op R (fun v => v=.num 0 ∧ lt a b)

def FailurePredicate (op : Op) (R : Candidate) (g : Nat → Nat) (v : Nat) : Candidate :=
  NumAll op (fun i => Arr op (RowRealizability.J op R (fun a => a=.num 0 ∧ g i=v)) R)

def FailureType : Ty := .arr .nat (.arr (RowReaders.J .nat) .nat)

/-- A literal typed numerical read expression. The semantic read contract
can be established either for a direct addressed value or for a decoded
presentation, without changing the failure continuation. -/
structure ReadPlan where
  term : Term → Term
  level : ∀ {m Γ t}, LevelTyped m Γ t .nat → LevelTyped m Γ (term t) .nat

def ReadPlan.direct (readCode : Nat) : ReadPlan where
  term := fun t => .prim readCode t (.num 0)
  level := fun h => .prim h .num

theorem ReadPlan.directEval (readCode : Nat) (op : Op) (g : Nat → Nat)
    (hr : ∀ i, op readCode i 0=g i) {e t i} (h : Eval op t e (.num i)) :
    Eval op ((ReadPlan.direct readCode).term t) e (.num (g i)) := by
  rw [← hr i]
  exact .prim h .num

def ReadPlan.decoded (readCode decoderCode : Nat) : ReadPlan where
  term := fun t => .prim decoderCode (.prim readCode t (.num 0)) (.num 0)
  level := fun h => .prim (.prim h .num) .num

theorem ReadPlan.decodedEval (readCode decoderCode : Nat) (op : Op)
    (g decode : Nat → Nat)
    (hr : ∀ i, op readCode i 0=g i)
    (hd : ∀ i, op decoderCode i 0=decode i)
    {e t i} (h : Eval op t e (.num i)) :
    Eval op ((ReadPlan.decoded readCode decoderCode).term t) e (.num (decode (g i))) := by
  rw [← hd (g i),← hr i]
  exact .prim (.prim h .num) .num

/-- The actual progressiveness witness. The equality premise is a
negative witness; invoking it supplies the correct oracle-position
equality or already produces a failing index. At the next position,
either the real comparison fails or the supplied predecessor
continuation is invoked. No ordinal or proof predicate is consulted. -/
def plannedFailureProgress (read : ReadPlan) (succCode cmpCode : Nat) (guard : Term) : Term :=
  let next : Term := read.term (.prim succCode (.var 2) (.num 0))
  let yes : Term := app2 (app3 (.var 7) (.var 3) trueAtomTerm guard)
    (.prim succCode (.var 6) (.num 0)) trueAtomTerm
  let afterNext : Term := lazyChoose (.prim cmpCode (.var 0) (.var 6)) yes (.var 4)
  .lam (.lam (.lam (.lam (.lam (.app (.var 0)
    (.lam (.app (.lam afterNext) next)))))))

theorem plannedFailureProgressLevelTyped {m B read succCode cmpCode guard}
    (hb : AtLevel m B) (hg : LevelTyped m [] guard B) :
    LevelTyped m [] (plannedFailureProgress read succCode cmpCode guard)
      (CReverse B (RowReaders.J .nat) FailureType) := by
  let hn := natAtLevel m
  let hj := J_atLevel hn
  let hF := arrowAtLevel hn (arrowAtLevel hj hn)
  let hH := HReverse_atLevel hb hj hF
  let E := [RowReaders.J .nat,.nat,HReverse B (RowReaders.J .nat) FailureType,B,.nat]
  -- E here is [eq,i,h,b,v]; callback adds the canonical equality witness.
  let Ecb := Ty.nat::E
  let Ey := Ty.nat::Ecb
  let Ey' := Ty.nat::(.arr .nat .nat)::Ty.nat::Ey
  have hy : LevelTyped m Ey'
      (app2 (app3 (.var 7) (.var 3) trueAtomTerm guard)
        (.prim succCode (.var 6) (.num 0)) trueAtomTerm) .nat :=
    .app (.app (.app (.app (.app (.var rfl hH) (.var rfl hn))
      ((trueAtomLevelTyped m).closedInContext _)) (hg.closedInContext _))
      (.prim (.var rfl hn) .num)) ((trueAtomLevelTyped m).closedInContext _)
  have hc : LevelTyped m Ey (.prim cmpCode (.var 0) (.var 6)) .nat :=
    .prim (.var rfl hn) (.var rfl hn)
  have hb' : LevelTyped m Ecb (.app (.lam (lazyChoose (.prim cmpCode (.var 0) (.var 6))
      (app2 (app3 (.var 7) (.var 3) trueAtomTerm guard)
        (.prim succCode (.var 6) (.num 0)) trueAtomTerm) (.var 4)))
      (read.term (.prim succCode (.var 2) (.num 0)))) .nat :=
    .app (.lam hn (lazyChooseLevel hc (.var rfl hn) hy))
      (read.level (.prim (.var rfl hn) .num))
  have hbody : LevelTyped m E (.app (.var 0) (.lam (.app
      (.lam (lazyChoose (.prim cmpCode (.var 0) (.var 6))
        (app2 (app3 (.var 7) (.var 3) trueAtomTerm guard)
          (.prim succCode (.var 6) (.num 0)) trueAtomTerm) (.var 4)))
      (read.term (.prim succCode (.var 2) (.num 0)))))) .nat :=
    .app (.var rfl hj) (.lam hn hb')
  exact .lam hn (.lam hb (.lam hH (.lam hn (.lam hj hbody))))

theorem plannedFailureProgressReal (op : Op) (lt : Nat → Nat → Prop) (g : Nat → Nat)
    (B : Nat → Candidate) (read : ReadPlan) (succCode cmpCode : Nat) (guard : Term)
    (hread : ∀ {e t i}, Eval op t e (.num i) → Eval op (read.term t) e (.num (g i)))
    (hsucc : ∀ i, op succCode i 0=i+1)
    (hyes : ∀ a b, lt a b → op cmpCode a b=1)
    (hno : ∀ a b, ¬lt a b → op cmpCode a b=0)
    (hg : ∀ i E, RealComp op (B (g i)) guard E) (E : List Value) :
    RealComp op (CRev op B (RelationCandidate op (FailureAnswer lt g) lt)
      (FailurePredicate op (FailureAnswer lt g) g)) (plannedFailureProgress read succCode cmpCode guard) E := by
  let R := FailureAnswer lt g
  let L := RelationCandidate op R lt
  let F := FailurePredicate op R g
  unfold plannedFailureProgress CRev
  apply evalNumLam
  intro v
  apply evalLam
  intro b hb
  apply evalLam
  intro h hh
  apply evalNumLam
  intro i
  apply evalLam
  intro eq heq
  apply evalApp (evalVar rfl heq)
  apply evalLam
  intro token ht
  have ev : g i=v := ht.2
  let j := i+1
  let y := g j
  let Ecb := [token,eq,.num i,h,b,.num v]++E
  let Ey := .num y::Ecb
  have hnext : Eval op (read.term (.prim succCode (.var 2) (.num 0)))
      Ecb (.num y) := by
    change Eval op _ _ (.num (g (i+1)))
    apply hread
    rw [←hsucc i]
    exact .prim (.var rfl) .num
  let cond := Term.prim cmpCode (.var 0) (.var 6)
  let yes := app2 (app3 (.var 7) (.var 3) trueAtomTerm guard)
    (.prim succCode (.var 6) (.num 0)) trueAtomTerm
  let no := Term.var 4
  have hbody : RealComp op R (lazyChoose cond yes no) Ey := by
    by_cases hp : lt y v
    · have hcond : Eval op cond Ey (.num 1) := by
        rw [←hyes y v hp]
        exact .prim (.var rfl) (.var rfl)
      let Ey' := [.num 0,.lam no Ey,.num 0]++Ey
      have hsucc' : Eval op (.prim succCode (.var 6) (.num 0)) Ey' (.num j) := by
        change Eval op _ _ (.num (i+1))
        rw [←hsucc i]
        exact .prim (.var rfl) .num
      have hy : RealComp op R yes Ey' := by
        unfold yes
        have hyF : RealComp op (F y) (app3 (.var 7) (.var 3) trueAtomTerm guard) Ey' := by
          apply evalApp
          · apply evalApp
            · exact evalNumApp (F:=fun u => Arr op (L u v) (Arr op (B u) (F u)))
                (evalVar (i:=7) (e:=Ey') rfl hh) (.var (i:=3) rfl)
            · exact trueAtomReal op R _ ⟨rfl,hp⟩ _
          · exact hg j _
        exact evalApp (evalNumApp (F:=fun u => Arr op
          (RowRealizability.J op R (fun a => a=.num 0 ∧ g u=y)) R) hyF hsucc')
          (trueAtomReal op R _ ⟨rfl,rfl⟩ _)
      obtain ⟨w,hw,hr⟩ := hy
      exact ⟨w,lazyChooseOne hcond hw,hr⟩
    · have hcond : Eval op cond Ey (.num 0) := by
        rw [←hno y v hp]
        exact .prim (.var rfl) (.var rfl)
      have hr : R (.num i) := ⟨i,rfl,by simpa [y,j,ev] using hp⟩
      exact ⟨_,lazyChooseZero hcond (.var rfl),hr⟩
  obtain ⟨w,hw,hr⟩ := hbody
  exact ⟨w,.app .lam hnext (.beta hw),hr⟩

/-- Link a closed transfinite-induction realizer to an addressed
counterexample reader. All of the runtime terms are literal, so the
separate chronological compiler can be applied directly. -/
def plannedFailureReader (ti guard : Term) (read : ReadPlan) (succCode cmpCode : Nat) : Term :=
  .app (.lam (.app (.lam (app2 (app3 (.var 1)
    (plannedFailureProgress read succCode cmpCode guard) (.var 0) guard) (.num 0) trueAtomTerm))
    (read.term (.num 0)))) ti

theorem plannedFailureReaderLevelTyped {m B ti guard read succCode cmpCode}
    (hb : AtLevel m B) (hg : LevelTyped m [] guard B)
    (ht : LevelTyped m [] ti (.arr (CReverse B (RowReaders.J .nat) FailureType)
      (.arr .nat (.arr B FailureType)))) :
    LevelTyped m [] (plannedFailureReader ti guard read succCode cmpCode) .nat := by
  let hn := natAtLevel m
  let hj := J_atLevel hn
  let hF := arrowAtLevel hn (arrowAtLevel hj hn)
  let hC := CReverse_atLevel hb hj hF
  let hT := arrowAtLevel hC (arrowAtLevel hn (arrowAtLevel hb hF))
  exact .app (.lam hT (.app (.lam hn (.app (.app (.app (.app (.app
    (.var rfl hT) ((plannedFailureProgressLevelTyped hb hg).closedInContext _))
    (.var rfl hn)) (hg.closedInContext _)) .num) ((trueAtomLevelTyped m).closedInContext _)))
    (read.level .num))) ht

theorem plannedFailureReaderReal (op : Op) (lt : Nat → Nat → Prop) (g : Nat → Nat)
    (B : Nat → Candidate) (ti guard : Term) (read : ReadPlan) (succCode cmpCode : Nat)
    (hread : ∀ {e t i}, Eval op t e (.num i) → Eval op (read.term t) e (.num (g i)))
    (hsucc : ∀ i, op succCode i 0=i+1)
    (hyes : ∀ a b, lt a b → op cmpCode a b=1)
    (hno : ∀ a b, ¬lt a b → op cmpCode a b=0)
    (hg : ∀ i E, RealComp op (B (g i)) guard E)
    (hti : RealComp op (Arr op
      (CRev op B (RelationCandidate op (FailureAnswer lt g) lt)
        (FailurePredicate op (FailureAnswer lt g) g))
      (NumAll op (fun v => Arr op (B v) (FailurePredicate op (FailureAnswer lt g) g v)))) ti []) :
    ∃ i, RowRealizability.Eval op (plannedFailureReader ti guard read succCode cmpCode) [] (.num i) ∧
      ¬lt (g (i+1)) (g i) := by
  let R := FailureAnswer lt g
  let L := RelationCandidate op R lt
  let F := FailurePredicate op R g
  have h : RealComp op R (plannedFailureReader ti guard read succCode cmpCode) [] := by
    unfold plannedFailureReader
    apply evalApp (A:=Arr op (CRev op B L F) (NumAll op (fun v => Arr op (B v) (F v))))
    · apply evalLam
      intro t ht
      have e0 : Eval op (read.term (.num 0)) [t] (.num (g 0)) := by
        exact hread .num
      apply evalApp (A:=fun a => a=.num (g 0)) (hx:=⟨_,e0,rfl⟩)
      apply evalLam
      intro a ha
      subst a
      have hgF : RealComp op (F (g 0)) (app3 (.var 1)
          (plannedFailureProgress read succCode cmpCode guard) (.var 0) guard) [.num (g 0),t] := by
        apply evalApp
        · exact evalNumApp (F:=fun v => Arr op (B v) (F v))
            (evalApp (evalVar (i:=1) rfl ht)
              (plannedFailureProgressReal op lt g B read succCode cmpCode guard hread hsucc hyes hno hg _))
            (.var (i:=0) rfl)
        · exact hg 0 _
      exact evalApp (evalNumApp (F:=fun u => Arr op
        (RowRealizability.J op R (fun a => a=.num 0 ∧ g u=g 0)) R) hgF .num)
        (trueAtomReal op R _ ⟨rfl,rfl⟩ _)
    · exact hti
  obtain ⟨v,hv,i,he,hbad⟩ := h
  subst v
  exact ⟨i,hv,hbad⟩

#print axioms plannedFailureReaderLevelTyped
#print axioms plannedFailureReaderReal

end ParameterFreeReaders.ObjectID
