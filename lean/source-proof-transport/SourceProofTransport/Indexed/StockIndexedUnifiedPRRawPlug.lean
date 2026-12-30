import SourceProofTransport.Indexed.StockIndexedUnifiedPRTableAt

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRRawPlug
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact)
open StockIndexedUnifiedPRArithmetic
open StockIndexedUnifiedPRTable
open StockIndexedUnifiedPRTableAt

theorem triGap (a b : Nat) (lt : a < b) : tri a+a+1 ≤ tri b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases e : a=b
    · simp [tri,e]
    · have h := ih (by omega)
      simp only [tri]
      omega

theorem nodeSlack (tag x : Nat) (xs : List Nat) (m : x ∈ xs) :
    x+1 < nodeCode tag xs := by
  have h := inVecStrict x xs m
  have j := leEncodeRight tag (vec xs)
  change x+1 < encode tag (vec xs)+1
  omega

theorem combinedKey (a b d e : Nat) (room : a+1 < b) (offset : e ≤ 1) :
    encode a (d+e) < encode b d := by
  have h := triGap (a+(d+e)) (b+d) (by omega)
  unfold encode
  omega

def plugStep : PR 3 :=
  let key := PR.proj 0
  let tab := PR.proj 1
  let val := PR.proj 2
  let w := one first key
  let depth := one second key
  let f := field w
  let under := priorPR key (pair (f 2) (inc depth)) tab
  let child := fun i => priorPR key (pair (f i) depth) tab
  let u := fun tag => unary tag (child 1)
  let v := fun tag => node2 tag (child 1) (child 2)
  matchTag w 1 (eqIf (f 1) depth val w)
    (matchTag w 3 (u 3)
    (matchTag w 4 (v 4)
    (matchTag w 5 (v 5)
    (matchTag w 6 (node2 6 (f 1) under)
    (matchTag w 8 (v 8)
    (matchTag w 9 (v 9)
    (matchTag w 10 (u 10)
    (matchTag w 11 (v 11)
    (matchTag w 12 (node2 12 (f 1) under) w)))))))))

def plugModel (key tab val : Nat) : Nat :=
  let w := (decode key).1
  let dep := (decode key).2
  let f := inspectWord w
  let child := fun i => inspectWord tab (key-(encode (f i) dep+1))
  let under := inspectWord tab (key-(encode (f 2) (dep+1)+1))
  let u := fun tag => nodeCode tag [child 1]
  let v := fun tag => nodeCode tag [child 1,child 2]
  let t := f 0
  if t = 1 then if f 1 = dep then val else w
  else if t = 3 then u 3
  else if t = 4 then v 4
  else if t = 5 then v 5
  else if t = 6 then nodeCode 6 [f 1,under]
  else if t = 8 then v 8
  else if t = 9 then v 9
  else if t = 10 then u 10
  else if t = 11 then v 11
  else if t = 12 then nodeCode 12 [f 1,under]
  else w

theorem plugRun (k t v : Nat) : run3 plugStep k t v = plugModel k t v := by
  unfold run3 plugStep plugModel
  simp only [matchTagRun,runEq,runInc,runOne,runFirst,runSecond,runPair,fieldRun,priorEval,
    unaryExact,node2Exact,PR.eval]
  rfl

def PlugRel (t : E) (w r : Nat) : Prop :=
  ∀ a d, encode (termWord a) d = w → r = termWord (t.plug d a)

set_option linter.unusedSimpArgs false in
theorem plugLocal (t : E) (w tab : Nat) (sub : OnTable (PlugRel t) w tab) :
    PlugRel t w (run3 plugStep w tab (termWord t)) := by
  intro a d e
  subst w
  rw [plugRun]
  have below (child : E) (e : Nat) (room : termWord child+1 < termWord a) (off : e ≤ 1) :=
    sub _ (combinedKey _ _ d e room off) child (d+e) rfl
  cases a
  case slot j =>
    by_cases eq : j=d <;> simp [plugModel,decoded,termWord,inspectNode,E.plug,eq]
  case succ a =>
    have h := below a 0 (nodeSlack 3 _ _ (by simp)) (by decide)
    simp only [termWord,Nat.add_zero] at h
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h]
  case add a b =>
    have h := below a 0 (nodeSlack 4 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 4 _ _ (by simp)) (by decide)
    simp only [termWord,Nat.add_zero] at h j
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h,j]
  case mul a b =>
    have h := below a 0 (nodeSlack 5 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 5 _ _ (by simp)) (by decide)
    simp only [termWord,Nat.add_zero] at h j
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h,j]
  case abs s a =>
    have h := below a 1 (nodeSlack 6 _ _ (by simp)) (by decide)
    simp only [termWord] at h
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h]
  case eq a b =>
    have h := below a 0 (nodeSlack 8 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 8 _ _ (by simp)) (by decide)
    simp only [termWord,Nat.add_zero] at h j
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h,j]
  case ap a b =>
    have h := below a 0 (nodeSlack 9 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 9 _ _ (by simp)) (by decide)
    simp only [termWord,Nat.add_zero] at h j
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h,j]
  case neg a =>
    have h := below a 0 (nodeSlack 10 _ _ (by simp)) (by decide)
    simp only [termWord,Nat.add_zero] at h
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h]
  case conj a b =>
    have h := below a 0 (nodeSlack 11 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 11 _ _ (by simp)) (by decide)
    simp only [termWord,Nat.add_zero] at h j
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h,j]
  case all s a =>
    have h := below a 1 (nodeSlack 12 _ _ (by simp)) (by decide)
    simp only [termWord] at h
    simp [plugModel,decoded,termWord,inspectNode,E.plug,h]
  all_goals simp [plugModel,decoded,termWord,inspectNode,E.plug]

def plugPR : PR 2 := appendAt plugStep

theorem plugFromWord (a t : E) (d : Nat) :
    test plugPR (encode (termWord a) d) (termWord t) = termWord (t.plug d a) :=
  courseAtExact plugStep (termWord t) (PlugRel t) (plugLocal t) _ a d rfl

#print axioms plugFromWord
end StockIndexedUnifiedPRRawPlug
