import TraversalEval

/-! Exact tagged constructor behavior of the auxiliary native traversal.
The terms being traversed have the separately defined pure closure
semantics. Here only their actual selected query trace is analyzed. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderTraversalShape

instance closedDec (d : Nat) (t : Shape) : Decidable (S.ClosedAt d t) :=
  match t with
  | .var i => inferInstanceAs (Decidable (i<d))
  | .lam b => closedDec (d+1) b
  | .app a b => @instDecidableAnd _ _ (closedDec d a) (closedDec d b)
  | .gen b | .spec b | .ask b => closedDec d b

theorem applyBetaClosed {f a : Shape} (hf : S.ClosedAt 0 f) (ha : S.ClosedAt 0 a) :
    S.ClosedAt 0 (applyBeta f a) := by
  cases f <;> simp only [applyBeta,S.ClosedAt]
  case lam b =>
    change S.ClosedAt 1 b at hf
    unfold S.plug
    apply S.closedSubBound hf
    intro i hi
    have e : i=0 := by omega
    subst i
    exact ha
  all_goals omega

theorem envAssignClosed {e : List Shape} (h : ∀ x∈e,S.ClosedAt 0 x) :
    ∀ i, S.ClosedAt 0 (envAssign e i) := by
  intro i
  unfold envAssign
  cases eq : e[i]? with
  | none => exact of_decide_eq_true rfl
  | some x => exact h x (List.mem_of_getElem? eq)

mutual
theorem realizeClosed (v : SValue) : S.ClosedAt 0 (realize v) := by
  cases v with
  | closure b e =>
    change S.ClosedAt 1 (b.sub (Shape.upSub (envAssign (realizeEnv e))))
    apply S.closedSub
    intro i; cases i with
    | zero => exact Nat.zero_lt_one
    | succ i => exact S.closedRen (envAssignClosed (realizeEnvClosed e) i) (·+1) (fun j hj=>by omega)
  | poly b e => exact S.closedSub _ _ _ (envAssignClosed (realizeEnvClosed e))
  | zero => decide
  | one => decide
  | plus => decide
  | plusLeft a => exact applyBetaClosed (by decide) (realizeClosed a)
  | times => decide
  | timesLeft a => exact applyBetaClosed (by decide) (realizeClosed a)
  | power => decide
  | sum => decide
  | add a b => exact applyBetaClosed (applyBetaClosed (by decide) (realizeClosed a)) (realizeClosed b)
  | product a b => exact applyBetaClosed (applyBetaClosed (by decide) (realizeClosed a)) (realizeClosed b)
  | exp a => exact applyBetaClosed (by decide) (realizeClosed a)
  | indexed f => exact applyBetaClosed (by decide) (realizeClosed f)
theorem realizeEnvClosed (e : List SValue) : ∀ x∈realizeEnv e,S.ClosedAt 0 x := by
  cases e with
  | nil => simp [realizeEnv]
  | cons a e =>
    intro x h
    rcases List.mem_cons.mp h with e'|e'
    · subst x; exact realizeClosed a
    · exact realizeEnvClosed e x e'
end

/-- A Church numeral is a closed shape (no type annotations enter). -/
def iter (n : Nat) (f x : Shape) : Shape :=
  match n with | 0=>x | n+1=>.app f (iter n f x)

theorem iterShape (n : Nat) : shape (iterateBody n)=iter n (.var 1) (.var 0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterateBody,iter,shape,ih]

theorem numShape (n : Nat) : S.num n = .gen (.lam (.lam (iter n (.var 1) (.var 0)))) := by
  change Shape.gen (.lam (.lam (shape (iterateBody n)))) = _
  rw [iterShape]

theorem iterSub (n : Nat) (f x : Shape) (s : Nat → Shape) :
    (iter n f x).sub s=iter n (f.sub s) (x.sub s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iter,Shape.sub,ih]

theorem iterConst (n : Nat) {a b : Shape} (ha : S.Value a) (hb : S.Value b) (hc : S.ClosedAt 0 b) :
    S.Silent (iter n (.lam b) a) (if n=0 then a else b) := by
  induction n with
  | zero => simp [iter]; exact .refl _
  | succ n ih =>
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    have hv : S.Value (if n=0 then a else b) := by split <;> assumption
    apply (ih.appR (.lam b)).trans
    have e : S.plug b (if n=0 then a else b)=b := S.subClosedZero hc _
    exact .next (.beta hv) (e.symm ▸ S.Silent.refl b)

def selectS (n a b : Shape) : Shape := .app (.app (.spec n) (.lam b)) a

theorem selectNum (n : Nat) {a b : Shape} (ha : S.Value a) (hb : S.Value b) (hc : S.ClosedAt 0 b) :
    S.Silent (selectS (S.num n) a b) (if n=0 then a else b) := by
  rw [selectS,numShape]
  apply S.Silent.next (S.Step.appL (.appL (.typeBeta _)))
  apply S.Silent.next (S.Step.appL (.beta (.lam b)))
  have h1 : S.ClosedAt 0 (.lam b) :=
    by
      have h := S.closedRen (e:=1) hc id (fun i hi=>False.elim (Nat.not_lt_zero _ hi))
      change S.ClosedAt 1 b
      simpa only [S.renClosedZero hc id] using h
  have e : S.plug (.lam (iter n (.var 1) (.var 0))) (.lam b) = .lam (iter n (.lam b) (.var 0)) := by
    unfold S.plug
    simp only [Shape.sub,iterSub,Shape.upSub]
    rw [show (.lam b : Shape).ren (·+1)=.lam b from S.renClosedZero h1 _]
  rw [e]
  apply S.Silent.next (.beta ha)
  have e' : S.plug (iter n (.lam b) (.var 0)) a=iter n (.lam b) a := by
    rw [S.plug,iterSub,S.subClosedZero h1]; rfl
  rw [e']
  exact iterConst n ha hb hc

theorem numClosed (n : Nat) : S.ClosedAt 0 (S.num n) := by
  rw [numShape]; change S.ClosedAt 2 (iter n (.var 1) (.var 0))
  induction n with
  | zero => decide
  | succ n ih => exact ⟨by decide,ih⟩

@[simp] theorem shapeNumSub (n : Nat) (f : Nat → Shape) :
    (shape (NativeLongAsk.numeral n)).sub f = S.num n := S.subClosedZero (numClosed n) f
@[simp] theorem shapeNumRen (n : Nat) (f : Nat → Nat) :
    (shape (NativeLongAsk.numeral n)).ren f = S.num n := S.renClosedZero (numClosed n) f
@[simp] theorem shapeNumSub' (n : Nat) (f : Nat → Shape) :
    (S.num n).sub f = S.num n := S.subClosedZero (numClosed n) f
@[simp] theorem shapeNumRen' (n : Nat) (f : Nat → Nat) :
    (S.num n).ren f = S.num n := S.renClosedZero (numClosed n) f

def probeS (tag : Nat) (child : Shape) : Shape :=
  .lam (.ask (.lam (.app (selectS (.var 0) (.lam (S.num tag)) child) (S.num 0))))
def binaryChildS (a b : Shape) : Shape :=
  .lam (.ask (.lam (.app (selectS (.var 0) a b) (S.num 0))))
def indexedChildS (f : Shape) : Shape :=
  .lam (.ask (.lam (.app (.app f (.var 0)) (S.num 0))))

theorem binaryShape (tag : Nat) (a b : Shape) (ha : S.ClosedAt 0 a) (hb : S.ClosedAt 0 b) :
    applyBeta (applyBeta (shape (OrderTraversal.binary tag)) a) b =
      probeS tag (binaryChildS a b) := by
  simp [applyBeta,OrderTraversal.binary,OrderTraversal.probe,OrderTraversal.binaryChild,
    OrderTraversal.select,OrderTraversal.leaf,probeS,binaryChildS,selectS,shape,shapeRen,Term.ren,upRen,
    Shape.ren,Shape.sub,Shape.upSub,S.plug, S.renClosedZero ha,S.renClosedZero hb,
    S.subClosedZero ha,S.subClosedZero hb]
  all_goals try simp [← S.num, S.subClosedZero (numClosed _)]

theorem powerShape (a : Shape) (ha : S.ClosedAt 0 a) :
    applyBeta (shape OrderTraversal.power) a=probeS 4 a := by
  simp [applyBeta,OrderTraversal.power,OrderTraversal.probe,OrderTraversal.select,OrderTraversal.leaf,
    probeS,selectS,shape,shapeRen,Term.ren,upRen,Shape.ren,Shape.sub,Shape.upSub,S.plug,
    S.renClosedZero ha,S.subClosedZero ha]
  all_goals try simp [← S.num, S.subClosedZero (numClosed _)]

theorem indexedShape (f : Shape) (hf : S.ClosedAt 0 f) :
    applyBeta (shape OrderTraversal.indexed) f=probeS 5 (indexedChildS f) := by
  simp [applyBeta,OrderTraversal.indexed,OrderTraversal.probe,OrderTraversal.indexedChild,
    OrderTraversal.select,OrderTraversal.leaf,probeS,indexedChildS,selectS,shape,shapeRen,Term.ren,upRen,
    Shape.ren,Shape.sub,Shape.upSub,S.plug,S.renClosedZero hf,S.subClosedZero hf]
  all_goals try simp [← S.num, S.subClosedZero (numClosed _)]

inductive ReplyRun : Shape → List Nat → Shape → Prop where
  | silent {a b} : S.Silent a b → ReplyRun a [] b
  | step {a b c d n ns} : S.Silent a b → S.Step b (some n) c →
      ReplyRun c ns d → ReplyRun a (n::ns) d

theorem ReplyRun.prepend {a b c ns} (h : S.Silent a b) (k : ReplyRun b ns c) :
    ReplyRun a ns c := by
  cases k with
  | silent h' => exact .silent (h.trans h')
  | step h' s r => exact .step (h.trans h') s r

theorem ReplyRun.append {a b c ns ms} (h : ReplyRun a ns b) (k : ReplyRun b ms c) :
    ReplyRun a (ns++ms) c := by
  induction h with
  | silent h => exact k.prepend h
  | step h s r ih => exact .step h s (ih k)

theorem numValue (n : Nat) : S.Value (S.num n) := .gen _
theorem leafClosed (n : Nat) : S.ClosedAt 0 (.lam (S.num n)) := by
  exact (show S.ClosedAt 1 (S.num n) from by
    have h := S.closedRen (e:=1) (numClosed n) id (fun i hi=>False.elim (Nat.not_lt_zero _ hi))
    simpa only [S.renClosedZero (numClosed n) id] using h)

theorem closedMono {a : Shape} (h : S.ClosedAt 0 a) (n : Nat) : S.ClosedAt n a := by
  have h' := S.closedRen (e:=n) h id (fun i hi=>False.elim (Nat.not_lt_zero _ hi))
  simpa only [S.renClosedZero h id] using h'

theorem binaryChoice (a b : Shape) (ha : S.ClosedAt 0 a) (hb : S.ClosedAt 0 b)
    (va : S.Value a) (vb : S.Value b) (n : Nat) :
    ReplyRun (.app (binaryChildS a b) (S.num 0)) [n]
      (.app (if n=0 then a else b) (S.num 0)) := by
  let cont := Shape.lam (.app (selectS (.var 0) a b) (S.num 0))
  have hc : S.ClosedAt 0 cont := by
    change S.ClosedAt 1 (.app (selectS (.var 0) a b) (S.num 0))
    exact ⟨⟨⟨Nat.zero_lt_one,closedMono hb 2⟩,closedMono ha 1⟩,closedMono (numClosed 0) 1⟩
  have e : S.plug (.ask cont) (S.num 0)=.ask cont := S.subClosedZero (show S.ClosedAt 0 (.ask cont) from hc) _
  -- The outer argument is discarded, the selected reply is then bound.
  have start : S.Silent (.app (binaryChildS a b) (S.num 0)) (.ask cont) := by
    exact .next (.beta (numValue 0)) (e.symm ▸ .refl _)
  apply ReplyRun.step start (S.Step.reply n (.lam _))
  apply ReplyRun.silent
  apply S.Silent.next (.beta (numValue n))
  have e' : S.plug (.app (selectS (.var 0) a b) (S.num 0)) (S.num n)
      = .app (selectS (S.num n) a b) (S.num 0) := by
    simp [S.plug,selectS,Shape.sub,S.subClosedZero ha,S.subClosedZero hb,Shape.upSub]
  rw [e']
  exact (selectNum n va vb hb).appL _

theorem probeChoice (tag : Nat) (child : Shape) (hc : S.ClosedAt 0 child)
    (hv : S.Value child) (n : Nat) :
    ReplyRun (.app (probeS tag child) (S.num 0)) [n]
      (.app (if n=0 then .lam (S.num tag) else child) (S.num 0)) := by
  exact binaryChoice (.lam (S.num tag)) child (leafClosed tag) hc (.lam _) hv n

theorem probeTag (tag : Nat) (child : Shape) (hc : S.ClosedAt 0 child)
    (hv : S.Value child) :
    ReplyRun (.app (probeS tag child) (S.num 0)) [0] (S.num tag) := by
  have h := probeChoice tag child hc hv 0
  simp at h
  apply h.append
  apply ReplyRun.silent
  apply S.Silent.next (.beta (numValue 0))
  rw [show S.plug (S.num tag) (S.num 0)=S.num tag from S.subClosedZero (numClosed tag) _]
  exact .refl _

theorem indexedChoice (f : Shape) (hf : S.ClosedAt 0 f) (n : Nat) :
    ReplyRun (.app (indexedChildS f) (S.num 0)) [n]
      (.app (.app f (S.num n)) (S.num 0)) := by
  let cont := Shape.lam (.app (.app f (.var 0)) (S.num 0))
  have hc : S.ClosedAt 0 cont := by
    change S.ClosedAt 1 (.app (.app f (.var 0)) (S.num 0))
    exact ⟨⟨closedMono hf 1,Nat.zero_lt_one⟩,closedMono (numClosed 0) 1⟩
  have e : S.plug (.ask cont) (S.num 0)=.ask cont :=
    S.subClosedZero (show S.ClosedAt 0 (.ask cont) from hc) _
  have start : S.Silent (.app (indexedChildS f) (S.num 0)) (.ask cont) :=
    .next (.beta (numValue 0)) (e.symm ▸ .refl _)
  apply ReplyRun.step start (S.Step.reply n (.lam _))
  apply ReplyRun.silent
  apply S.Silent.next (.beta (numValue n))
  rw [show S.plug (.app (.app f (.var 0)) (S.num 0)) (S.num n)
      = .app (.app f (S.num n)) (S.num 0) from by simp [S.plug,Shape.sub,S.subClosedZero hf]]
  exact .refl _

theorem binaryChildClosed (a b : Shape) (ha : S.ClosedAt 0 a) (hb : S.ClosedAt 0 b) :
    S.ClosedAt 0 (binaryChildS a b) := by
  change S.ClosedAt 2 (.app (selectS (.var 0) a b) (S.num 0))
  exact ⟨⟨⟨by decide,closedMono hb 3⟩,closedMono ha 2⟩,closedMono (numClosed 0) 2⟩

theorem indexedChildClosed (f : Shape) (hf : S.ClosedAt 0 f) :
    S.ClosedAt 0 (indexedChildS f) := by
  change S.ClosedAt 2 (.app (.app f (.var 0)) (S.num 0))
  exact ⟨⟨closedMono hf 2,by decide⟩,closedMono (numClosed 0) 2⟩

theorem binaryRun (tag n : Nat) (a b : SValue) :
    ReplyRun (.app (applyBeta (applyBeta (shape (OrderTraversal.binary tag)) (realize a)) (realize b)) (S.num 0))
      [1,n] (.app (realize (if n=0 then a else b)) (S.num 0)) := by
  rw [binaryShape tag _ _ (realizeClosed a) (realizeClosed b)]
  have h := probeChoice tag (binaryChildS (realize a) (realize b))
    (binaryChildClosed _ _ (realizeClosed a) (realizeClosed b)) (.lam _) 1
  simp at h
  have hc := binaryChoice _ _ (realizeClosed a) (realizeClosed b) (realizeValue a) (realizeValue b) n
  have h' := h.append hc
  by_cases e:n=0 <;> simpa [e] using h'

theorem indexedRun {f v : SValue} (n : Nat) (h : SRun (.app f (eraseVal (OrderSemantic.numeral n))) v) :
    ReplyRun (.app (applyBeta (shape OrderTraversal.indexed) (realize f)) (S.num 0))
      [1,n] (.app (realize v) (S.num 0)) := by
  rw [indexedShape _ (realizeClosed f)]
  have p := probeChoice 5 (indexedChildS (realize f)) (indexedChildClosed _ (realizeClosed f)) (.lam _) 1
  simp at p
  have p' := p.append (indexedChoice _ (realizeClosed f) n)
  have e : realize (eraseVal (OrderSemantic.numeral n))=S.num n := by
    change Shape.gen ((Shape.lam (.lam (shape (iterateBody n)))).sub (envAssign []))=S.num n
    rw [numShape,iterShape]
    simp [Shape.sub,iterSub,Shape.upSub,Shape.ren]
  have s := h.traversalEval
  rw [realizeTask,e] at s
  exact p'.append (.silent (s.appL _))

#print axioms realizeClosed
#print axioms selectNum
#print axioms binaryShape
#print axioms powerShape
#print axioms indexedShape
#print axioms binaryChoice
#print axioms probeTag
#print axioms binaryRun
#print axioms indexedRun
end NativeLongAsk.OrderSemantic
