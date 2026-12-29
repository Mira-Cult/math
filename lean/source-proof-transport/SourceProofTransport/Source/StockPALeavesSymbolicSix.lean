import SourceProofTransport.Source.StockPALeavesSymbolicThree

/-! Private, unrun candidate. Compile symbolic term syntax to literal
Number tester proofs; compose PA3 with the remaining three authored PA
tags. The public Tree.audit is the independent checker. -/
namespace StockPALeavesSymbolicSix
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody natOuter roof sourceCtx sourceSeq tally)

abbrev Finish := Br → Tree

def rightT (a b : E) (C : Br) : Br :=
  [pos b, neg (.neg b), neg (.conj a (.neg b))] ++ C

/-- A finite built tester, not a source callback. 'arg' is a capture-safe
context, initially the identity. All displayed inputs to the callbacks
are closed by target slots (ambient free names are permitted). -/
structure Tester where
  head : E
  arg : E → E
  drawn : Bool
  start : Br → Finish → Tree
  step : E → Br → Finish → Tree
  move : E → E → Line → Br → Finish → Tree

def Tester.view (q : Tester) (v : E) : E := .ap q.head (q.arg v)
def Tester.witness (q : Tester) : E :=
  if q.drawn then .abs 0 (q.view (.slot 0)) else q.head

def enterT (q : Tester) (v : E) (C : Br) (done : Finish) : Tree :=
  if q.drawn then .betaT 0 (q.view (.slot 0)) v (done (pos (q.view v) :: C))
  else done C

def enterF (q : Tester) (v : E) (C : Br) (done : Finish) : Tree :=
  if q.drawn then .betaF 0 (q.view (.slot 0)) v (done (neg (q.view v) :: C))
  else done C

def close (q : Tester) (v : E) : Tree := .clash q.head (q.arg v)

/-- Leaves the separately chosen positive result visible at the next roof. -/
def moveBase (Q a b : E) (d : Line) (C : Br) (done : Finish) : Tree :=
  let aa := E.ap Q a
  let bb := E.ap Q b
  let ab := E.arr aa bb
  let ba := E.arr bb aa
  let pair := E.conj ab ba
  let eq := E.eq a b
  let i := invMatrix Q
  let i' := E.plug a 1 i
  let D := pos (E.arr eq pair) :: pos (E.all 0 i') :: C
  let F := pos ab :: pos ba :: rightT eq pair D
  .allT 0 (.all 0 i) a (.allT 0 i' b
    (impT eq pair (.clashE d) (.andT ab ba
      (impT aa bb (.clash Q a) (done (rightT aa bb F))))))

def stepBase (Q a : E) (C : Br) (done : Finish) : Tree :=
  let body := E.arr (.ap (Q.up 0) (.slot 0)) (.ap (Q.up 0) (.succ (.slot 0)))
  let aa := E.ap Q a
  let bb := E.ap Q (.succ a)
  .allT 0 body a (impT aa bb (.clash Q a)
    (done (rightT aa bb (pos (E.arr aa bb) :: C))))

def base (Q : E) : Tester :=
  ⟨Q,id,false,fun C done => done C, stepBase Q,moveBase Q⟩

abbrev Program := Tester → Br → Finish → Tree

def shift (p : Tester) (a : E) (oldA : Br → Finish → Tree) : Tester :=
  ⟨p.head,fun v => p.arg (.add a v),true,
   fun C done => oldA C (fun D => p.move a (.add a .zero) (.sym (.addZ a)) D done),
   fun v C done => p.step (.add a v) C (fun D =>
      p.move (.succ (.add a v)) (.add a (.succ v)) (.sym (.addS a v)) D done),
   fun u v d C done => p.move (.add a u) (.add a v) (.add (.refl a) d) C done⟩

def scale (p : Tester) (a : E) (makeA : Program) : Tester :=
  ⟨p.head,fun v => p.arg (.mul a v),true,
   fun C done => p.start C (fun D => p.move .zero (.mul a .zero) (.sym (.mulZ a)) D done),
   fun v C done =>
     let carry := E.mul a v
     -- Current +view(carry) is the actual predecessor premise, not
     -- a second Number support. The new Shift targets p, not this Scale.
     let sub := shift p carry (fun D k => k D)
     makeA sub C (fun D =>
       p.move (.add carry a) (.mul a (.succ v)) (.sym (.mulS a v)) D done),
   fun u v d C done => p.move (.mul a u) (.mul a v) (.mul (.refl a) d) C done⟩

def stepRaw (w : E) : E :=
  E.arr (.ap (w.up 0) (.slot 0)) (.ap (w.up 0) (.succ (.slot 0)))

def invBranch (p : Tester) (C : Br) : Tree :=
  let w := p.witness
  let raw := invMatrix w
  let aN := bound C
  let a := E.p 0 aN
  let rawA := E.plug a 1 raw
  let A := neg (.all 0 rawA) :: C
  let bN := bound A
  let b := E.p 0 bN
  let aa := E.ap w a
  let bb := E.ap w b
  let ab := E.arr aa bb
  let ba := E.arr bb aa
  let eq := E.eq a b
  let pair := E.conj ab ba
  let F := rightF eq pair (neg (E.arr eq pair) :: A)
  let f := rightF aa bb (neg ab :: F)
  let r := rightF bb aa (neg ba :: F)
  let fw := enterT p a f (fun f' => enterF p b f' (fun f'' =>
    p.move a b (.hyp a b) f'' (fun _ => close p b)))
  let rv := enterT p b r (fun r' => enterF p a r' (fun r'' =>
    p.move b a (.sym (.hyp a b)) r'' (fun _ => close p a)))
  .fresh 0 (.all 0 raw) aN
    (.fresh 0 rawA bN (impF eq pair (.andF ab ba (impF aa bb fw) (impF bb aa rv))))

def indBranch (p : Tester) (C : Br) : Tree :=
  let w := p.witness
  let z := E.ap w .zero
  let O := neg z :: C
  let at0 := enterF p .zero O (fun D => p.start D (fun _ => close p .zero))
  let A := neg (stepBody w) :: C
  let aN := bound A
  let a := E.p 0 aN
  let aa := E.ap w a
  let bb := E.ap w (.succ a)
  let F := rightF aa bb (neg (E.arr aa bb) :: A)
  let next := enterT p a F (fun F' => enterF p (.succ a) F' (fun F'' =>
    p.step a F'' (fun _ => close p (.succ a))))
  .andF z (stepBody w) at0 (.fresh 0 (stepRaw w) aN (impF aa bb next))

def guardBranch (p : Tester) (C : Br) : Tree :=
  let i := E.invariant p.witness
  let j := E.induct p.witness
  .andF i j (invBranch p (neg i :: C)) (indBranch p (neg j :: C))

/-- Exactly the authored old Number guard of x, specialized at this tester. -/
def fromOldNumber (x : E) : Program := fun p C done =>
  let w := p.witness
  let G := E.conj (E.invariant w) (E.induct w)
  let atX := E.ap w x
  let F := pos (E.arr G atX) :: C
  .allT 1 (testBody x) w
    (impT G atX (guardBranch p (leftT G atX F))
      (enterT p x (rightT G atX F) done))

/-- Dispatch on proper syntax. All fallback objects in this fragment
must have a genuine current Number guard; the checker cannot infer one. -/
def numProgram (v : E) : Program :=
  match v with
  | .zero => fun q C done => q.start C done
  | .succ a => fun q C done =>
      numProgram a q C (fun D => q.step a D done)
  | .add a b => fun q C done =>
      numProgram b (shift q a (numProgram a q)) C done
  | .mul a b => fun q C done =>
      numProgram b (scale q a (numProgram a)) C done
  | a => fromOldNumber a
termination_by structural v

def number (C : Br) (v : E) : Tree :=
  let n := bound C
  let w := E.p 1 n
  let i := E.invariant w
  let j := E.induct w
  let G := E.conj i j
  let z := E.ap w .zero
  let M := E.ap w v
  let F := [pos z,pos (stepBody w),pos i,pos j] ++ rightF G M (neg (E.arr G M) :: C)
  let q := base w
  .fresh 1 (testBody v) n
    (impF G M (.andT i j (.andT z (stepBody w)
      (numProgram v q F (fun _ => close q v)))))

def eqProof (C : Br) (a b : E) (d : Line) (wrongLine : Bool) : Tree :=
  let na := E.number a
  let nb := E.number b
  let r := E.eq a b
  .andF na (.conj nb r) (number (neg na :: C) a)
    (.andF nb r (number (neg nb :: neg (.conj nb r) :: C) b)
      (.clashE (if wrongLine then .sym d else d)))

def succInj (C : Br) (wrongLine : Bool := false) : Tree :=
  let sx := E.succ (.slot 1)
  let sy := E.succ (.slot 0)
  let raw := E.arr (E.equality .nat sx sy) (E.equality .nat (.slot 1) (.slot 0))
  natOuter C (.all 0 (E.arr (E.number (.slot 0)) raw)) (fun x D =>
    natOuter D (E.plug x 1 raw) (fun y F =>
      let a := E.succ x
      let b := E.succ y
      let r := E.eq a b
      let h := E.equality .nat a b
      let g := E.equality .nat x y
      let G := [pos (E.number b),pos r,pos (E.number a),pos (.conj (E.number b) r)] ++ rightF h g F
      let small := E.eq x y
      let nx := E.number x
      let ny := E.number y
      let px := StockCanonicalSpec.identity nx (neg nx :: G)
      let py := StockCanonicalSpec.identity ny (neg ny :: neg (.conj ny small) :: G)
      let d := Line.inj x y (.hyp a b)
      impF h g (.andT (E.number a) (.conj (E.number b) r)
        (.andT (E.number b) r (.andF nx (.conj ny small) px
          (.andF ny small py (.clashE (if wrongLine then .sym d else d))))))))

def arithmeticSucc (mul : Bool) (C : Br) (wrongLine : Bool := false) : Tree :=
  let lhs := fun x y => if mul then E.mul x (.succ y) else E.add x (.succ y)
  let rhs := fun x y => if mul then E.add (.mul x y) x else E.succ (.add x y)
  let raw := E.equality .nat (lhs (.slot 1) (.slot 0)) (rhs (.slot 1) (.slot 0))
  natOuter C (.all 0 (E.arr (E.number (.slot 0)) raw)) (fun x D =>
    natOuter D (E.plug x 1 raw) (fun y F =>
      eqProof F (lhs x y) (rhs x y)
        (if mul then .mulS x y else .addS x y) wrongLine))

def kit (C : Br) : PAAxiom → Tree
  | .succNeZero => StockPALeavesSymbolicThree.succNe C
  | .succInj => succInj C
  | .addZero => StockPALeavesSymbolicThree.addZ C
  | .addSucc => arithmeticSucc false C
  | .mulZero => StockPALeavesSymbolicThree.mulZ C
  | .mulSucc => arithmeticSucc true C

def accepts (ax : PAAxiom) : Bool := (kit (roof ax) ax).audit sourceCtx.length (roof ax)

example : infer sourceCtx (.pa .succInj) = some (sourceSeq .succInj) := by decide
example : infer sourceCtx (.pa .addSucc) = some (sourceSeq .addSucc) := by decide
example : infer sourceCtx (.pa .mulSucc) = some (sourceSeq .mulSucc) := by decide

def challengeRoof (keepY : Bool) : Br :=
  let x := E.p 0 10
  let y := E.p 0 11
  [neg (E.number (.mul x (.succ y))),pos (E.number x)] ++
    (if keepY then [pos (E.number y)] else [])

def challenge (keepY : Bool) : Bool :=
  let C := challengeRoof keepY
  (number C (.mul (.p 0 10) (.succ (.p 0 11)))).audit 2 C

-- Independent executable assertions, not a claimed compiled result.
#guard challenge true
#guard !(challenge false)
#guard accepts .succInj
#guard accepts .addSucc
#guard accepts .mulSucc
#guard !((succInj (roof .succInj) true).audit 2 (roof .succInj))
#guard !((arithmeticSucc false (roof .addSucc) true).audit 2 (roof .addSucc))
#guard !((arithmeticSucc true (roof .mulSucc) true).audit 2 (roof .mulSucc))
#guard tally (kit (roof .succInj) .succInj) == (122,4)
#guard tally (kit (roof .addSucc) .addSucc) == (318,31)
#guard tally (kit (roof .mulSucc) .mulSucc) == (524,69)

end StockPALeavesSymbolicSix
