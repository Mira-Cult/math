import SourceProofTransport.Source.StockNatCovGuardFrame

/-! Finite signed formula-frame invariant, exact old columns, one
transported Nat cell, and same-sort vs cross-sort binder extension. -/
namespace StockNatCovFrame
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget StockGroundSource
open StockNatMatrixCov StockNatCovNumFrame StockNatCovGuardFrame
open StockFiniteFormulaType

structure Good (k : Nat) (c : Ctx) (C : Br) (H : Frame) : Prop where
  minimum : 1 < k
  length : c.length = k
  L : Fits k [] c H.namesL
  R : Fits k [] c H.namesR
  closedL : ∀ s i, ClosedAt 0 (H.namesL s i)
  closedR : ∀ s i, ClosedAt 0 (H.namesR s i)
  stable : ∀ {s : SortTy}, s ≠ .nat → ∀ i, H.namesL s i = H.namesR s i
  guards : ∀ {s : SortTy} {i : Nat}, s ≠ .nat → c.allows s = true → i < c.depth s →
    GuardOK H C s i (H.namesL s i)
  nums : NumFrame k C H (c.depth .nat)

theorem Good.later {k c C H} (G : Good k c C H) (P : Br) : Good k c (P++C) H :=
  ⟨G.minimum,G.length,G.L,G.R,G.closedL,G.closedR,G.stable,
    fun ne a b => passPrefix (G.guards ne a b) P,G.nums.prefix P⟩

theorem Good.flip {k c C H} (G : Good k c C H) : Good k c C H.rev := by
  refine ⟨G.minimum,G.length,G.R,G.L,G.closedR,G.closedL,fun hk j => (G.stable hk j).symm,?_,G.nums.rev⟩
  intro s i ne fitting at'
  change GuardOK H.rev C s i (H.namesR s i)
  rw [← G.stable ne i]
  exact StockNatCovGuardFrame.flip (G.guards ne fitting at')

theorem pushFit {k : Nat} {c : Ctx} {ν : Names} {s : SortTy} {w : E}
    (H : Fits k [] c ν) (wOK : OK k [] w (.obj s.level)) :
    Fits k [] (c.push s) (StockNominalShells.push ν s w) := by
  intro t i allow loc
  rw [Ctx.allows_push] at allow
  rw [Z3Source.OpenWf.depth allow] at loc
  by_cases same : t = s
  · subst t
    cases i with
    | zero => rw [StockNominalShells.pushHere]; exact wOK
    | succ j =>
      have a : j < c.depth s := by simpa [Z3Source.under] using loc
      rw [StockNominalShells.pushOlder]
      exact H s j allow a
  · rw [StockNominalShells.pushOther ν s t w i same]
    exact H t i allow (by simpa [Z3Source.under,same] using loc)

theorem pushClosed {ν : Names} {s : SortTy} {w : E}
    (H : ∀ t i, ClosedAt 0 (ν t i)) (nw : ClosedAt 0 w) :
    ∀ t i, ClosedAt 0 (StockNominalShells.push ν s w t i) := by
  intro t i
  by_cases e : t = s
  · subst t
    cases i with
    | zero => rw [StockNominalShells.pushHere]; exact nw
    | succ j => rw [StockNominalShells.pushOlder]; exact H s j
  · rw [StockNominalShells.pushOther ν s t w i e]
    exact H t i

theorem Good.push {k c C H} (G : Good k c C H) (s : SortTy) (n port : Nat)
    (fit : s.level < k) (use : port < C.length)
    (exactGuard : C[port]? = some (pos (.guard s (.p s.level n)))) :
    Good k (c.push s) C (H.enter s (.p s.level n) C port) := by
  let w := E.p s.level n
  let q := H.enter s w C port
  have typedW : OK k [] w (.obj s.level) := .p fit
  have pk : c.allows .nat = true := by
    have b := G.minimum
    exact decide_eq_true (by change 0 < c.length; rw [G.length]; omega)
  have depthEq : (c.push s).depth .nat = Z3Source.under s .nat (c.depth .nat) :=
    by
      rw [Z3Source.OpenWf.depth pk]
      by_cases sn : s = .nat
      · subst s; rfl
      · simp [Z3Source.under,sn,Ne.symm sn]
  refine ⟨G.minimum,(Ctx.push_length c s).trans G.length,pushFit G.L typedW,pushFit G.R typedW,
    pushClosed G.closedL trivial,pushClosed G.closedR trivial,?_,?_,?_⟩
  · intro t ne i
    change StockNominalShells.push H.namesL s w t i = StockNominalShells.push H.namesR s w t i
    by_cases e : t = s
    · subst t
      cases i with
      | zero => simp only [StockNominalShells.pushHere]
      | succ j => simpa only [StockNominalShells.pushOlder] using G.stable ne j
    · simpa only [StockNominalShells.pushOther _ _ _ _ _ e] using G.stable ne i
  · intro t i ne allow loc
    rw [Ctx.allows_push] at allow
    rw [Z3Source.OpenWf.depth allow] at loc
    change GuardOK q C t i (StockNominalShells.push H.namesL s w t i)
    by_cases e : t = s
    · subst t
      cases i with
      | zero =>
        rw [StockNominalShells.pushHere]
        exact born use exactGuard
      | succ j =>
        have val : j < c.depth s := by simpa [Z3Source.under] using loc
        rw [StockNominalShells.pushOlder]
        simpa only [Z3Source.under,↓reduceIte] using
          (older (s := s) (w := w) (g := port) (G.guards ne allow val))
    · rw [StockNominalShells.pushOther _ _ _ _ _ e]
      have val : i < c.depth t := by simpa [Z3Source.under,e] using loc
      simpa only [Z3Source.under,Ne.symm e,ite_false] using
        (older (s := s) (w := w) (g := port) (G.guards ne allow val))
  · rw [depthEq]
    by_cases sN : s = .nat
    · subst s
      simp only [Z3Source.under,↓reduceIte]
      exact G.nums.enterNat port _ typedW use exactGuard
    · simp only [Z3Source.under,sN,ite_false]
      exact G.nums.enterOther port _ sN

theorem higherStable {k c C H} (G : Good k c C H) {s : SortTy} {x : Tm}
    (h : x.has c s = true) (pos : s ≠ .nat) : obj H.namesL x = obj H.namesR x := by
  obtain ⟨_,ty⟩ := (Z3Source.OpenWf.tm_has x c s).mp h
  subst s
  cases x with
  | num a => exact False.elim (pos rfl)
  | setVar t j => exact G.stable pos j

end StockNatCovFrame
