import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.Numeric
import ArithmeticCoding.PairingOrder
import PRALogic.CertificateBuilder

/-!
# Numerical PRA certificate production

Search terms · tagged tree and forest | arity-independent serialization |
course-of-values recursion | transitivity chain | equality path

The external tree format keeps the published rule alphabet and gives
each node and each child-list cell its own constructor. The empty forest
is zero. Parsing the shape therefore requires no information about the
number of premises of a rule. The PRA output uses a fixed-length vector
whose length is recovered from the rule.

The second program compiles nonempty paths of variable names. Each
extension uses hypothesis, weakening and transitivity. Its course table
carries the last variable, hypothesis list and complete certificate code.
The terms are primitive recursive. The large intermediate Cantor encodings
make the table construction unsuitable as a practical evaluator.
-/
set_option autoImplicit false

namespace Aperture.PRA.Object.Certificates.Numerical
open Aperture.Bridge Aperture.Batch Aperture.Code Aperture.KB

private def left {m : Nat} (e : PR m) := one first e
private def right {m : Nat} (e : PR m) := one second e

private theorem proj₀ (a b : Nat) :
    (.proj 0 : PR 2).eval (cons a (cons b Fin.elim0)) = a := rfl
private theorem proj₁ (a b : Nat) :
    (.proj 1 : PR 2).eval (cons a (cons b Fin.elim0)) = b := rfl

private def prev (key : PR 2) : PR 2 := lookupPrev (.proj 1) (.proj 0) key

private theorem runPrev (s key : PR 2) (n : Nat)
    (lt : test key n (pack (valueTable s n)) < n) :
    test (prev key) n (pack (valueTable s n)) =
      unary (coursePR s) (test key n (pack (valueTable s n))) := by
  rw [coursePRExact]
  exact lookupPrevValue _ _ _ _ s rfl lt

namespace Tree

def cell (tag a b : Nat) : Nat := encode tag (encode a b) + 1

def forest : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, cs => cell 1 (cs 0) (forest (fun i => cs i.succ))

def write : Proof → Nat
  | .node r cs => cell 0 r.code (forest (fun i => write (cs i)))

private def tag := hd (.proj 0 : PR 2)
private def a := left (tl (.proj 0 : PR 2))
private def b := right (tl (.proj 0 : PR 2))
private def step : PR 2 :=
  chooseZero (.proj 0) .zero (pair (chooseZero tag a (prev a)) (prev b))

def program := coursePR step

private theorem evalTag (t u v w : Nat) : test tag (cell t u v) w = t := by
  simp only [tag, test, runHd, proj₀, cell, Nat.add_sub_cancel, decoded]

private theorem evalA (t u v w : Nat) : test a (cell t u v) w = u := by
  simp only [a, left, test, runOne, runFirst, runTl, proj₀, cell, Nat.add_sub_cancel, decoded]

private theorem evalB (t u v w : Nat) : test b (cell t u v) w = v := by
  simp only [b, right, test, runOne, runSecond, runTl, proj₀, cell, Nat.add_sub_cancel, decoded]

private theorem evalCell (t u v : Nat) :
    unary program (cell t u v) =
      encode (if t = 0 then u else unary program u) (unary program v) := by
  let n := cell t u v
  let w := pack (valueTable step n)
  have ha : test a n w = u := evalA _ _ _ _
  have hb : test b n w = v := evalB _ _ _ _
  have hk : encode u v < n := Nat.lt_succ_of_le (encode_leRight _ _)
  have ia := runPrev step a n (ha.symm ▸ Nat.lt_of_le_of_lt (encode_leLeft _ _) hk)
  have ib := runPrev step b n (hb.symm ▸ Nat.lt_of_le_of_lt (encode_leRight _ _) hk)
  change test (prev a) n w = unary program (test a n w) at ia
  change test (prev b) n w = unary program (test b n w) at ib
  rw [ha] at ia
  rw [hb] at ib
  have active : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
  rw [program, coursePRExact]
  change test (chooseZero (.proj 0) .zero (pair (chooseZero tag a (prev a)) (prev b))) n w = _
  unfold test
  rw [runChoose,proj₀,ite_eq_right active,runPair,runChoose]
  change encode (if test tag n w = 0 then test a n w else test (prev a) n w)
    (test (prev b) n w) = _
  rw [ia,ib,ha,show test tag n w = t from evalTag _ _ _ _]
  rfl

private theorem evalForest {k : Nat} (cs : Fin k → Nat) :
    unary program (forest cs) = arrayCode (fun i => unary program (cs i)) := by
  induction k with
  | zero =>
    rw [forest,program,coursePRExact]
    unfold test step
    rw [runChoose,proj₀,ite_eq_left rfl]
    rfl
  | succ k ih =>
    rw [forest,evalCell,ite_eq_right (by decide),arrayCode,ih]

theorem eval (p : Proof) : unary program (write p) = p.code := by
  induction p with
  | node r cs ih =>
    rw [write,evalCell,ite_eq_left rfl,evalForest,Proof.code]
    exact congrArg (encode r.code) (congrArg arrayCode (funext ih))

open Aperture.Graded.PrimitiveDescent.Index (collect collect_exact)

/-- A direct parser for the external format. The recursive call on
each child uses a smaller fuel value. The final canonicality check
also validates the tags and excludes surplus children. -/
private def fields (n : Nat) := decodeFast (decodeFast (n-1)).2

private theorem readFields (t u v : Nat) : fields (cell t u v) = (u,v) := by
  simp [fields,cell,decodeFast_eq,decoded]

private def children : (k : Nat) → Nat → Fin k → Nat
  | 0, _ => Fin.elim0
  | k+1, c => Fin.cases (fields c).1 (children k (fields c).2)

private theorem childrenExact {k} (v : Fin k → Nat) : children k (forest v) = v := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [forest,children,readFields,ih]
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem childLt {k} (v : Fin k → Nat) (i : Fin k) : v i < forest v := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [forest,cell]
    apply Nat.lt_succ_of_le
    apply Nat.le_trans _ (encode_leRight _ _)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact encode_leLeft _ _
    · exact Nat.le_trans (Nat.le_of_lt (ih (fun a => v a.succ) j)) (encode_leRight _ _)

private def parse : Nat → Nat → Option Proof
  | 0, _ => none
  | f+1, c => do
    let r ← Rule.read (fields c).1
    let cs ← collect r.premises.length
      (fun i => parse f (children r.premises.length (fields c).2 i))
    return .node r cs

private theorem parseExact (p : Proof) (fuel : Nat) (h : write p < fuel) :
    parse fuel (write p) = some p := by
  induction p generalizing fuel with
  | node r cs ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ fuel =>
      have lt (i : Fin r.premises.length) : write (cs i) < fuel := by
        rw [write,cell] at h
        apply Nat.lt_of_lt_of_le (childLt (fun j => write (cs j)) i)
        exact Nat.le_trans (encode_leRight _ _) (Nat.le_trans (encode_leRight _ _)
          (Nat.le_of_lt (Nat.lt_of_succ_lt_succ h)))
      simp only [write,parse,readFields,Rule.read_exact]
      change (do
        let ds ← collect r.premises.length
          (fun i => parse fuel (children r.premises.length (forest (fun j => write (cs j))) i))
        pure (Proof.node r ds)) = _
      rw [childrenExact,collect_exact _ cs (fun i => ih i _ (lt i))]
      rfl

def read (n : Nat) : Option Proof := do
  let p ← parse (n+1) n
  if write p = n then return p else none

theorem readWrite (p : Proof) : read (write p) = some p := by
  rw [read,parseExact p _ (Nat.lt_succ_self _)]
  simp

theorem canonical {n p} (h : read n = some p) : write p = n :=
  canonicalFilter write _ n p h

private theorem vectorLe {k} (v w : Fin k → Nat) (h : ∀ i, v i ≤ w i) :
    arrayCode v ≤ forest w := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [arrayCode,forest,cell]
    apply Nat.le_succ_of_le
    apply Nat.le_trans _ (encode_leRight _ _)
    exact encode_mono (h 0) (ih _ _ (fun i => h i.succ))

/-- Even a leaf has a different code. Identity cannot be this encoder. -/
theorem strict (p : Proof) : p.code < write p := by
  induction p with
  | node r cs ih =>
    rw [write,Proof.code,cell]
    apply Nat.lt_succ_of_le
    apply Nat.le_trans _ (encode_leRight _ _)
    exact encode_mono (Nat.le_refl _) (vectorLe _ _ (fun i => Nat.le_of_lt (ih i)))

end Tree

namespace Chain

/-- A derivation by a nonempty path of variable names. Its hypotheses
are precisely the directed edges in list order, duplicates included.
No formula, sequent, proof tree or proof code is part of the input. -/
inductive Path where
  | vertex (x : Nat)
  | extend (x : Nat) (tail : Path)

def Path.first : Path → Nat
  | .vertex x | .extend x _ => x

def Path.last : Path → Nat
  | .vertex x => x
  | .extend _ p => p.last

def edge (x y : Nat) : Fm := .eq (.var x) (.var y)

def Path.edges : Path → List Fm
  | .vertex _ => []
  | .extend x p => edge x p.first :: p.edges

def Path.goal (p : Path) : Aperture.PRA.Object.Certificates.Judgment := ⟨p.edges, edge p.first p.last⟩

def Path.vertices : Path → List Nat
  | .vertex x => [x]
  | .extend x p => x :: p.vertices

def ofList : List Nat → Option Path
  | [] => none
  | x::xs => some (match ofList xs with
    | none => .vertex x
    | some p => .extend x p)

theorem ofList_vertices (p : Path) : ofList p.vertices = some p := by
  induction p with
  | vertex => rfl
  | extend x p ih => simp only [Path.vertices,ofList,ih]

theorem vertices_ofList (xs : List Nat) :
    (ofList xs).elim [] Path.vertices = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [ofList]
    cases h : ofList xs <;> rw [h] at ih <;> exact congrArg (List.cons x) ih

/-- One transitivity step, retaining the old assumptions by weakening.
The original certificate checker checks the inclusion of contexts. -/
def extendProof (x : Nat) (p : Path) (d : Checked p.goal) :
    Checked (Path.extend x p).goal :=
  let Γ := (Path.extend x p).edges
  let h := Checked.hyp Γ (edge x p.first) (List.mem_cons_self ..)
  let w := Checked.assemble (.weaken p.edges Γ (edge p.first p.last))
    (List.all_eq_true.mpr fun q hq => (includes_exact Γ q).mpr (List.mem_cons_of_mem _ hq))
    (fun i => Fin.cases d (fun j => Fin.elim0 j) i)
  Checked.assemble (.trans Γ (.var x) (.var p.first) (.var p.last)) rfl
    (fun i => Fin.cases h (fun j => Fin.cases w (fun k => Fin.elim0 k) j) i)

def build : (p : Path) → Checked p.goal
  | .vertex x => Checked.refl [] (.var x)
  | .extend x p => extendProof x p (build p)

theorem rawAccepted (p : Path) :
    rawCheck (encode (build p).proof.code (JudgCode p.goal)) = true :=
  (build p).raw_check_true

private def row : List (PR 2) → PR 2
  | [] => .zero
  | x::xs => inc (pair x (row xs))

private theorem runRow (l : List (PR 2)) (xs) :
    (row l).eval xs = listCode (l.map (fun e => e.eval xs)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [row,runInc,runPair,ih,List.map_cons,listCode]

private def varCode (x : PR 2) := pair .zero x
private def eqCode (x y : PR 2) := pair .zero (pair (varCode x) (varCode y))

/-- Information needed by a parent inference. -/
private def record (p : Path) :=
  encode p.last (encode (contextCode p.edges) (build p).proof.code)

private def base (x : PR 2) :=
  pair x (pair .zero (pair (row [constant 2, .zero, varCode x]) .zero))

private def extend (x y old : PR 2) :=
  let z := left old
  let Γ := left (right old)
  let child := right (right old)
  let Δ := inc (pair (eqCode x y) Γ)
  let hyp := pair (row [.zero, Δ, eqCode x y]) .zero
  let weak := pair (row [constant 1, Γ, Δ, eqCode y z]) (pair child .zero)
  let trans := row [constant 4, Δ, varCode x, varCode y, varCode z]
  pair z (pair Δ (pair trans (pair hyp (pair weak .zero))))

private theorem runBase (x : PR 2) (xs) :
    (base x).eval xs = record (.vertex (x.eval xs)) := by
  simp only [base,runPair,runRow,List.map_cons,List.map_nil,runConstant,varCode]
  rfl

private theorem runExtend (x y old : PR 2) (xs) (p : Path)
    (hy : y.eval xs = p.first) (ho : old.eval xs = record p) :
    (extend x y old).eval xs = record (.extend (x.eval xs) p) := by
  simp only [extend,runPair,runRow,List.map_cons,List.map_nil,runConstant,
    varCode,eqCode,left,right,runOne,runFirst,runSecond,runInc,ho,hy,record,decoded]
  rfl

private def key := tl (.proj 0 : PR 2)
private def step : PR 2 :=
  let x := hd (.proj 0 : PR 2)
  chooseZero key (base x) (extend x (hd key) (prev key))

private theorem stepVertex (x w : Nat) :
    test step (pack [x]) w = record (.vertex x) := by
  simp only [test,step,runChoose,key,runTl,proj₀,pack,Nat.add_sub_cancel,decoded,
    ite_true, runBase,runHd]

private theorem vertices_first (p : Path) :
    (decode (pack p.vertices - 1)).1 = p.first := by
  cases p <;> simp [Path.vertices,pack,decoded,Path.first]

private theorem vertices_pos (p : Path) : 0 < pack p.vertices := by
  cases p <;> simp [Path.vertices,pack]

private theorem stepExtend (x : Nat) (p : Path) (w : Nat)
    (ho : test (prev key) (pack (x :: p.vertices)) w = record p) :
    test step (pack (x :: p.vertices)) w = record (.extend x p) := by
  unfold step test
  have he : test key (pack (x :: p.vertices)) w = pack p.vertices := by
    simp only [test,key,runTl,proj₀,pack,Nat.add_sub_cancel,decoded]
  unfold test at he
  rw [runChoose,he,ite_eq_right (Nat.ne_of_gt (vertices_pos p))]
  rw [runExtend _ _ _ _ p _ ho]
  · simp only [runHd,proj₀,pack,Nat.add_sub_cancel,decoded]
  · rw [runHd,he,vertices_first]

private theorem runPath (p : Path) :
    unary (coursePR step) (pack p.vertices) = record p := by
  induction p with
  | vertex x => rw [coursePRExact]; exact stepVertex _ _
  | extend x p ih =>
    let n := pack (x :: p.vertices)
    let w := pack (valueTable step n)
    have he : test key n w = pack p.vertices := by
      simp only [test,key,n,runTl,proj₀,pack,Nat.add_sub_cancel,decoded]
    have lt : pack p.vertices < n := Nat.lt_succ_of_le (encode_leRight _ _)
    have hp := runPrev step key n (he.symm ▸ lt)
    change test (prev key) n w = unary (coursePR step) (test key n w) at hp
    rw [he,ih] at hp
    rw [coursePRExact]
    exact stepExtend _ _ _ hp

/-- Zero denotes the empty (ill-formed) path. A positive input denotes
a nonempty list of vertices. Zero on output denotes failure. -/
def program : PR 1 :=
  chooseZero (.proj 0) .zero (inc (right (right (coursePR step))))

theorem reject : unary program 0 = 0 := rfl

theorem produce (p : Path) : unary program (pack p.vertices) = (build p).proof.code + 1 := by
  unfold program unary
  rw [runChoose]
  change (if pack p.vertices = 0 then _ else _) = _
  rw [ite_eq_right (Nat.ne_of_gt (vertices_pos p)),runInc]
  unfold right
  rw [runOne,runSecond,runOne,runSecond]
  change (decode (decode (unary (coursePR step) (pack p.vertices))).2).2 + 1 = _
  rw [runPath,record,decoded,decoded]

theorem empty_iff (n : Nat) : ofList (unpack n) = none ↔ n = 0 := by
  constructor
  · intro h
    have e := vertices_ofList (unpack n)
    rw [h] at e
    exact (pack_unpack n).symm.trans (congrArg pack e.symm)
  · rintro rfl
    rw [unpack,ofList]

end Chain

/-! ### Literal evaluation certificates

For a fixed PR expression on numerals we can assemble the actual finite
derivation without choosing a proof from semantic completeness. This
constructor follows the structural calculation in
`Aperture.PRA.Packed.evalStandard` with explicit equality, congruence and
defining-equation rules. It makes no uniform PR evaluator claim. -/

def numeral : Nat → Tm
  | 0 => .zero
  | n+1 => (numeral n).succ

private abbrev EqProof (t u : Tm) := Checked ⟨[], .eq t u⟩

private def join {t u v : Tm} (d : EqProof t u) (e : EqProof u v) : EqProof t v :=
  Checked.assemble (.trans [] t u v) rfl
    (fun i => Fin.cases d (fun j => Fin.cases e (fun k => Fin.elim0 k) j) i)

private def congruent {k : Nat} (f : PR k) (v w : Fin k → Tm)
    (d : ∀ i, EqProof (v i) (w i)) : EqProof (.op f v) (.op f w) :=
  Checked.assemble (.cong [] f v w) rfl fun i => by
    rcases i with ⟨i, hi⟩
    simp only [Rule.premises, List.get_eq_getElem, List.getElem_ofFn]
    exact d _

abbrev Evaluation {k : Nat} (f : PR k) (xs : Fin k → Nat) :=
  Checked ⟨[], .eq (.op f (fun i => numeral (xs i))) (numeral (f.eval xs))⟩

private def iterateEval {k : Nat} (b : PR k) (s : PR (k+2))
    (base : ∀ xs, Evaluation b xs) (step : ∀ xs, Evaluation s xs)
    (xs : Fin k → Nat) : (n : Nat) → Evaluation (.recN b s) (cons n xs)
  | 0 => by
    have e : (fun i => numeral (cons 0 xs i)) = push .zero (fun i => numeral (xs i)) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    unfold Evaluation
    rw [e]
    exact join (Checked.assemble (.recZ [] b s _) rfl (fun i => Fin.elim0 i)) (base xs)
  | n+1 => by
    let v := fun i => numeral (xs i)
    let r := (PR.recN b s).eval (cons n xs)
    have e (m : Nat) : (fun i => numeral (cons m xs i)) = push (numeral m) v :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    have d := iterateEval b s base step xs n
    unfold Evaluation at d ⊢
    rw [e] at d
    rw [e]
    have g := congruent s
      (push (.op (.recN b s) (push (numeral n) v)) (push (numeral n) v))
      (push (numeral r) (push (numeral n) v))
      (fun i => Fin.cases d (fun j => Checked.refl [] _) i)
    have e' : push (numeral r) (push (numeral n) v) =
        (fun i => numeral (cons r (cons n xs) i)) :=
      funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    rw [e'] at g
    exact join (Checked.assemble (.recS [] b s (numeral n) v) rfl (fun i => Fin.elim0 i))
      (join g (step (cons r (cons n xs))))

def evaluate {k : Nat} : (f : PR k) → (xs : Fin k → Nat) → Evaluation f xs
  | .zero, xs => Checked.assemble (.zero [] (fun i => numeral (xs i))) rfl (fun i => Fin.elim0 i)
  | .succ, xs => by
    have h : (fun i : Fin 1 => numeral (xs i)) = push (numeral (xs 0)) Fin.elim0 :=
      funext fun i => Fin.cases rfl (fun j => Fin.elim0 j) i
    unfold Evaluation
    rw [h]
    exact Checked.refl [] _
  | .proj i, xs =>
    Checked.assemble (.proj [] i (fun j => numeral (xs j))) rfl (fun a => Fin.elim0 a)
  | .comp f gs, xs =>
    let v := fun i => numeral (xs i)
    let u := fun i => (gs i).eval xs
    join (Checked.assemble (.comp [] f gs v) rfl (fun i => Fin.elim0 i))
      (join (congruent f (fun i => .op (gs i) v) (fun i => numeral (u i))
        (fun i => evaluate (gs i) xs)) (evaluate f u))
  | .recN b s, xs => by
    have h : xs = cons (xs 0) (fun i => xs i.succ) :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    rw [h]
    exact iterateEval b s (evaluate b) (evaluate s) _ _

end Aperture.PRA.Object.Certificates.Numerical
