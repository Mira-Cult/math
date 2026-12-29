import SourceProofTransport.Source.StockLinkedNumberTotal

/-! Private unrun specialization to the actual legacy PA symbolic
target-term fold. No opaque target capture is decomposed here: all
nonconstant leaves below are true authored scoped nominal Number guards. -/
namespace StockPA6NumberTotal
open Z3Source RichGentzen RichGentzen.Signed
open StockGroundTarget StockLocalNumberCheck StockTesterGoodCore StockTesterGoodGuards
open StockPALeavesSymbolicThree (impF rightF testBody stepBody)
open StockPALeavesSymbolicSix (base shift scale numProgram close)

inductive Symbolic (C : Br) : E → Prop where
  | var (i : Nat) (old : pos (E.number (.p 0 i)) ∈ C) : Symbolic C (.p 0 i)
  | zero : Symbolic C .zero
  | succ {a} (h : Symbolic C a) : Symbolic C (.succ a)
  | add {a b} (ha : Symbolic C a) (hb : Symbolic C b) : Symbolic C (.add a b)
  | mul {a b} (ha : Symbolic C a) (hb : Symbolic C b) : Symbolic C (.mul a b)

theorem symbolicOK {k C v} (hk : 0 < k) (h : Symbolic C v) : OK k [] v (.obj 0) := by
  induction h with
  | var i _ => exact .p hk
  | zero => exact .zero hk
  | succ _ ih => exact .succ ih
  | add _ _ ih jh => exact .add ih jh
  | mul _ _ ih jh => exact .mul ih jh

theorem symbolicProgramGood {k C v} (hk : 1 < k) (h : Symbolic C v) :
    RecipeGood k C v (numProgram v) := by
  have k0 : 0 < k := by omega
  induction h with
  | var i old =>
    intro Δ q hΔ hq D f hD tail
    exact fromOldChecked hq hk hD (.p k0) (retain (chain hΔ hD) _ old) tail
  | zero =>
    intro Δ q _ hq D f hD tail
    exact hq.startOK hD tail
  | @succ a ha ih =>
    intro Δ q hΔ hq D f hD tail
    simp only [numProgram]
    apply ih hΔ hq hD
    intro F hF m
    exact hq.stepOK (chain hD hF) (symbolicOK k0 ha) m (continuesLater hF tail)
  | @add a b ha hb ih jh =>
    intro Δ q hΔ hq D f hD tail
    simp only [numProgram]
    exact jh hΔ (shiftGood hq (symbolicOK k0 ha) (ih hΔ hq) k0) hD tail
  | @mul a b ha hb ih jh =>
    intro Δ q hΔ hq D f hD tail
    simp only [numProgram]
    have ingredient : RecipeGood k Δ a (numProgram a) := by
      intro F q' hF hq'
      exact ih (chain hΔ hF) hq'
    exact jh hΔ (scaleGood hq (symbolicOK k0 ha) ingredient k0) hD tail

/-- Exact local checker for the PA Number recipe, rather than for a new
wrapped or semantically equivalent proof. -/
theorem numberChecked {k C v} (hk : 1 < k) (h : Symbolic C v)
    (m : neg (E.number v) ∈ C) :
    (StockPALeavesSymbolicSix.number C v).check k C = true := by
  let w := E.p 1 (bound C)
  let i := E.invariant w
  let j := E.induct w
  let G := E.conj i j
  let z := E.ap w .zero
  let M := E.ap w v
  let D := neg (E.arr G M)::C
  let H := rightF G M D
  let F := [pos z,pos (stepBody w),pos i,pos j] ++ H
  let q := base w
  have hF : Above C F := chain (chain (more C [neg (E.arr G M)]) (rightFAbove G M D))
    (more H [pos z,pos (stepBody w),pos i,pos j])
  have wOK : OK k [] w (.obj 1) := .p hk
  have tq : TesterGood k F q := baseGood wOK (by simp [F,i])
    (by simp [F]) (by simp [F,z])
  have go : (numProgram v q F (fun _ => close q v)).check k F = true :=
    symbolicProgramGood hk h hF tq (same F) (fun E hE hp =>
      closeChecked hp (retain hE _ (by simp [F,H,rightF,q,base,StockPALeavesSymbolicSix.Tester.view,M])))
  have stepDone :
      (Tree.andT z (stepBody w) (numProgram v q F (fun _ => close q v))).check k
        (pos i::pos j::H) = true :=
    andTChecked (by simp [j,E.induct,z,stepBody]) go
  have both :
      (Tree.andT i j (.andT z (stepBody w) (numProgram v q F (fun _ => close q v)))).check k H = true :=
    andTChecked (by simp [H,rightF,G]) stepDone
  have hcore : (impF G M (.andT i j (.andT z (stepBody w)
      (numProgram v q F (fun _ => close q v))))).check k D = true :=
    StockCanonicalSpec.impF_check (List.Mem.head _) both
  unfold StockPALeavesSymbolicSix.number
  apply freshChecked m (Nat.le_refl _)
  change Tree.check k (neg (E.plug w 0 (testBody v)) :: C) _ = true
  rw [openedTest (closedOfOK wOK) (closedOfOK (symbolicOK (k := k) (Nat.zero_lt_of_lt hk) h))]
  exact hcore

theorem numberAudit {k C v} (hk : 1 < k) (h : Symbolic C v)
    (m : neg (E.number v) ∈ C) (hw : well k C = true) :
    (StockPALeavesSymbolicSix.number C v).audit k C = true := by
  simp [Tree.audit,hw,numberChecked hk h m]

end StockPA6NumberTotal
