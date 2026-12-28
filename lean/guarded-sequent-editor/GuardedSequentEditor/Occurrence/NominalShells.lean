import GuardedSequentEditor.Occurrence.LogicalBase

/-! Unrun proof-only nominal apertures and the four literal binder shells.
The structural and propositional emitter remains independent. The full
adaptive compiler must run these shells with the authored source child,
exact per-occurrence frame lenses, and a separately checked witness guard. -/
namespace StockNominalShells
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal

def push (ν : Names) (s : SortTy) (u : E) : Names :=
  fun t i => if t = s then
    if i = 0 then u else ν t (i-1)
  else ν t i

def guardsAt (ν : Names) (c : Ctx) : Br :=
  (List.range c.length).flatMap fun lev =>
    let s := SortTy.ofLevel lev
    (List.range (c.depth s)).map fun i => pos (.guard s (ν s i))

def bracket (ν : Names) (c : Ctx) (q : Seq) : Br :=
  guardsAt ν c ++ q.ant.map (fun a => pos (form ν a)) ++
    q.suc.map (fun a => neg (form ν a))

theorem rootBracket (c : Ctx) (q : Seq) :
    bracket names c q = translate c q := rfl

theorem pushHere (ν : Names) (s : SortTy) (u : E) : push ν s u s 0 = u := by
  simp [push]

theorem pushOlder (ν : Names) (s : SortTy) (u : E) (i : Nat) :
    push ν s u s (i+1) = ν s i := by
  simp [push]

theorem pushOther (ν : Names) (s t : SortTy) (u : E) (i : Nat) (h : t ≠ s) :
    push ν s u t i = ν t i := by
  simp [push, h]

/-- Same syntactic insertion law as plug_inert, for the target's lifting. -/
theorem upInert {k : Nat} {R : List Nat} {w : E} {K : Kind}
    (h : OK k R w K) (d : Nat) (hd : R.length ≤ d) : w.up d = w := by
  induction h generalizing d with
  | @slot R j s atSlot _ =>
    have b := (List.getElem?_eq_some_iff.mp atSlot).choose
    simp [E.up, Nat.lt_of_lt_of_le b hd]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.up, ih d hd]
  | abs _ _ ih | all _ _ ih => simp [E.up, ih _ (Nat.succ_le_succ hd)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.up, ih d hd, jh d hd]

/-- The existing target plug does not decrement slots. This commutation
holds when the opening argument is itself closed against every lift. -/
theorem plugUp (w : E) (hw : ∀ i, w.up i = w) (a : E)
    (i d : Nat) (h : i ≤ d) :
    E.plug w (d+1) (a.up i) = (E.plug w d a).up i := by
  induction a generalizing i d with
  | slot j =>
    by_cases lo : j < i
    · simp [E.up, E.plug, lo, show j ≠ d+1 by omega, show j ≠ d by omega]
    · by_cases atD : j = d
      · subst j
        simp [E.up, E.plug, lo, hw]
      · simp [E.up, E.plug, lo, atD]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.up, E.plug, ih i d h]
  | abs _ _ ih | all _ _ ih => simp [E.up, E.plug, ih (i+1) (d+1) (Nat.succ_le_succ h)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.up, E.plug, ih i d h, jh i d h]

def G0 (s : SortTy) : E := .guard s (.slot 0)
def G (s : SortTy) (w : E) : E := E.plug w 0 (G0 s)
def B (a w : E) : E := E.plug w 0 a

def allBody (s : SortTy) (a : E) : E := .arr (G0 s) a
def exBody (s : SortTy) (a : E) : E := .conj (G0 s) a

/-- After AllL specialization, the authored child uses the inserted +B
and the guard sibling separately proves -G in the correlated bracket. -/
def allL (s : SortTy) (a w : E) (guardProof bodyProof : CutTree) : CutTree :=
  let g := G s w
  let b := B a w
  .allT s.level (allBody s a) w
    (.notT (.conj g (.neg b)) (.andF g (.neg b) guardProof (.notF b bodyProof)))

def allR (s : SortTy) (a : E) (n : Nat) (p : CutTree) : CutTree :=
  let u := E.p s.level n
  let g := G s u
  let b := B a u
  .fresh s.level (allBody s a) n
    (.notF (.conj g (.neg b)) (.andT g (.neg b) (.notT b p)))

/-- For ExL the actual Fresh check is at (-U)::C, not before NotT. -/
def exL (s : SortTy) (a : E) (n : Nat) (p : CutTree) : CutTree :=
  let u := E.p s.level n
  let g := G s u
  let b := B a u
  .notT (.all s.level (.neg (exBody s a)))
    (.fresh s.level (.neg (exBody s a)) n
      (.notF (.conj g b) (.andT g b p)))

def exR (s : SortTy) (a w : E) (guardProof bodyProof : CutTree) : CutTree :=
  let g := G s w
  let b := B a w
  .notF (.all s.level (.neg (exBody s a)))
    (.allT s.level (.neg (exBody s a)) w
      (.notT (.conj g b) (.andF g b guardProof bodyProof)))

end StockNominalShells
#print axioms StockNominalShells.rootBracket
#print axioms StockNominalShells.upInert
#print axioms StockNominalShells.plugUp
