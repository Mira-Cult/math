import StockSponsorPRATreeCheck
import StockSponsorTheoryLeafPR

/-!
**Search terms** · arbitrary PRA model | LocalAll | close_rec_local_M |
foldLeft_rev_eq_foldr | Rep_Static_firstSlot_M | LineRec endsPR slotsPR |
annotateLinePR | colliding_hypotheses_regression | TreeRec fromTreeM_rec |
treeCodePlanPR treeCodeOkPR treeCodeSpecPR treeCodeExpandPR | Provider.leafPR_M

Stage B shared engine over `StockSponsorPRAStaticMachine` and `StockSponsorPRATreeCheck`:
1. **`LocalAll` and `close_rec_local_M`:** Eliminates hand-written `WaitOk` predicates for ALL
   `Static.close` recursions (`LineRec`, `TreeRec`, `FmRec`, `TmRec`, `DescRec`, `planPR`,
   `Matrix`, `Relation`) at arbitrary fixed call bound `b : Nat` by replaying prior replies
   from the shadow stack's `aux` accumulator.
2. **Universal `Calc` / `Rep` / `Task` / `foldRight` / `StockSponsor_*` evaluation laws** in
   arbitrary PRA models `[Ops M] [Model M]`.
3. **Pilots 1 & 2 (`LineRec.run endsPR`, `LineRec.run slotsPR`, `Rep.Static_assembleLine`)**,
   explicit-slot line annotation `annotateLinePR`, and the **colliding-hypotheses regression**
   (`colliding_hypotheses_regression`) demonstrating slot preservation under specialization
   when fresh first-match lookup flips `1 ↦ 0`.
4. **Pilot 3 (`TreeRec.run treeRules` = `fromTreePR`)**: termination + exact 12-case unfolding
   `fromTreeM_rec` + non-zero guarantee `fromTreeM_ne_zero` for every checked `Tree`.
5. **Single common `Provider.treePR → fromTree → Plan.reserve` wrapper** (`treePR_hit_M`,
   `leafPR_M`) so `make0..make5` stop at `ProviderSound` (`treeCheckM ... target = O`).
6. **Complete tree-backed `CodeBackend` expansion engine** (`codeTreeM`, `codeTreeResM`,
   `treeCodePlanPR`, `treeCodeOkPR`, `treeCodeSpecPR`, `treeCodeExpandPR`) proving
   `plan_nz`, `spec_plan`, `spec_ok`, and `expand_sound` ONCE for all checked trees.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR test)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl
  left right constant consCode iterate)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero)
open Aperture.PRA.StockWordFields (push_model const_model tail_model head_model field_model)
open Aperture.PRA.StockRawAppend (value_model app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (tailPR valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRRawRoles (lenPR big)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open StockIndexedUnifiedPRTableAt (three tableAt appendAt)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawPlug (plugPR)
open StockIndexedUnifiedPRRawPaint (lookupPR paintPR)
open StockIndexedUnifiedPRRawPaintRows (mapVec roofPR)
open StockSponsor.Graph.Numeric (scan rev cat)
open StockSponsor.Static (Calc Clause Branch Task Rep Pack code args0 args1 args2 args3 args4
  tick period close combine branch dispatch join wrapResult readTag foldStep caseTag binary
  endsPR slotsPR treeRules fromTree)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

local macro "peel_tag" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| repeat first
    | rw [ite_eq_left (rfl : (lit _ : _) = lit _)] $(loc)?
    | rw [ite_eq_right (lit_ne (by decide))] $(loc)?)

private theorem tail_lt_of_ne_zero' {x : M} (hx : x ≠ Z) : Aperture.PRA.tail x <ₚ x := by
  have h := consGrows (Aperture.PRA.head x) (Aperture.PRA.tail x)
  rwa [cons_eta x hx] at h

private theorem leSucc_cancel {a b : M} (h : S a ≤ₚ S b) : a ≤ₚ b := by
  rcases leOrLt a b with h1 | h1
  · exact h1
  · exfalso; exact lt_not_le h h1

private theorem lit_ge12_of_ne {x : M}
    (c0 : x ≠ lit 0) (c1 : x ≠ lit 1) (c2 : x ≠ lit 2) (c3 : x ≠ lit 3)
    (c4 : x ≠ lit 4) (c5 : x ≠ lit 5) (c6 : x ≠ lit 6) (c7 : x ≠ lit 7)
    (c8 : x ≠ lit 8) (c9 : x ≠ lit 9) (c10 : x ≠ lit 10) (c11 : x ≠ lit 11) :
    (lit 12 : M) ≤ₚ x := by
  rcases leOrLt (lit 12 : M) x with h | h
  · exact h
  · exfalso
    have hstep : ∀ k : Nat, x <ₚ lit k → ∃ j : Nat, j < k ∧ x = lit j := by
      intro k; induction k with
      | zero => intro hlt; exact False.elim (lt_not_le hlt (leZ _))
      | succ k ihk =>
        intro hlt; rw [lit_succ] at hlt; have hle := leSucc_cancel hlt
        by_cases he : x = lit k
        · exact ⟨k, Nat.lt_succ_self k, he⟩
        · have hlt' : x <ₚ lit k := by
            rcases leOrLt (lit k : M) x with h1 | h1
            · exact False.elim (he (le_antisym_M hle h1))
            · exact h1
          obtain ⟨j, hj, eqj⟩ := ihk hlt'; exact ⟨j, Nat.lt_succ_of_lt hj, eqj⟩
    obtain ⟨j, hj, heq⟩ := hstep 12 h
    match j, hj with
    | 0, _ => exact c0 heq | 1, _ => exact c1 heq | 2, _ => exact c2 heq | 3, _ => exact c3 heq
    | 4, _ => exact c4 heq | 5, _ => exact c5 heq | 6, _ => exact c6 heq | 7, _ => exact c7 heq
    | 8, _ => exact c8 heq | 9, _ => exact c9 heq | 10, _ => exact c10 heq | 11, _ => exact c11 heq

/-! ### 1. Universal `LocalAll` and `close_rec_local_M` (WaitOk-free `Static.close` induction) -/

/-- Universal local clause derivation where every subcall's reply is universally quantified
over all answers satisfying `SubPost`. Composes directly with `Clause.bind`, `Branch.either`,
`dispatch`, and feeds directly into `close_rec_local_M` without hand-writing `WaitOk`. -/
inductive LocalAll (turn : PR 1) (SubPre : M → Prop) (SubPost : M → M → Prop)
    (Out : M → Prop) : M → Nat → Prop where
  | ret {s y n} : at1 turn s = doneM y → Out y → LocalAll turn SubPre SubPost Out s n
  | sub {s x k n} : at1 turn s = callM x k → SubPre x →
      (∀ a : M, SubPost x a → LocalAll turn SubPre SubPost Out (pairN k a) n) →
      LocalAll turn SubPre SubPost Out s (n + 1)

omit [Model M] in
theorem LocalAll.weaken {turn : PR 1} {Pre₁ Pre₂ : M → Prop} {Post₁ Post₂ : M → M → Prop}
    {Out₁ Out₂ : M → Prop} {s : M} {n m : Nat}
    (e : LocalAll turn Pre₁ Post₁ Out₁ s n)
    (hPre : ∀ x, Pre₁ x → Pre₂ x)
    (hPost : ∀ x y, Post₂ x y → Post₁ x y)
    (hOut : ∀ y, Out₁ y → Out₂ y) (hle : n ≤ m) :
    LocalAll turn Pre₂ Post₂ Out₂ s m := by
  induction e generalizing m with
  | ret eq hout => exact .ret eq (hOut _ hout)
  | sub eq hpr _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .sub eq (hPre _ hpr) (fun a ha => ih a (hPost _ _ ha) (by omega))

omit [Model M] in
/-- Convert `LocalAll` into a concrete `LocalM` given a concrete oracle `f` satisfying `SubPost`. -/
theorem LocalAll.toLocalM {turn : PR 1} {SubPre : M → Prop} {SubPost : M → M → Prop}
    {Out : M → Prop} {s : M} {n : Nat}
    (e : LocalAll turn SubPre SubPost Out s n)
    (f : M → M) (hf : ∀ x, SubPre x → SubPost x (f x)) :
    ∃ y : M, Out y ∧ LocalM turn (fun a ans => SubPre a ∧ ans = f a) s y n := by
  induction e with
  | ret eq hout => exact ⟨_, hout, .ret eq⟩
  | sub eq hpr _ ih =>
    obtain ⟨y, hout, hloc⟩ := ih (f _) (hf _ hpr)
    exact ⟨y, hout, .sub eq ⟨hpr, rfl⟩ hloc⟩

/-- Replay `j` completed replies stored LIFO in `aux` starting from `pairN (at1 entry x) Z`.
Returns `pairN ok state` where `ok = O` iff every intermediate turn returned `callM x_i k_i`
with `at3 Post cfg x_i y_i = O`, and `state` is `(k_j, y_j)` (`(entry x, Z)` for `j = 0`). -/
def replayStatePR (entry turn : PR 1) (Post : PR 3) : Nat → PR 3
  | 0 => pair (inc .zero) (pair (one entry (.proj 1)) .zero)
  | j + 1 =>
    let cfg := PR.proj 0
    let x := PR.proj 1
    let aux := PR.proj 2
    let y := one Aperture.Code.first aux
    let prev := three (replayStatePR entry turn Post j) cfg x (one Aperture.Code.second aux)
    let prevOk := one Aperture.Code.first prev
    let prevSt := one Aperture.Code.second prev
    let r := one turn prevSt
    let tag := one Aperture.Code.first r
    let kNext := one Aperture.Code.second r
    let xCh := one pred tag
    let stepOk := pAnd prevOk (pAnd (chooseZero tag .zero (inc .zero)) (three Post cfg xCh y))
    pair stepOk (pair kNext y)

private theorem replayStateM_zero (entry turn : PR 1) (Post : PR 3) (cfg x aux : M) :
    at3 (replayStatePR entry turn Post 0) cfg x aux = pairN O (pairN (at1 entry x) Z) := by
  unfold at3 replayStatePR
  have hp1 : push cfg (push x (push aux Fin.elim0)) 1 = x := rfl
  rw [pairE, incE, pairE, oneE, Equations.proj, Equations.zero, hp1]; rfl

private theorem replayStateM_succ (entry turn : PR 1) (Post : PR 3) (j : Nat) (cfg x y aux' : M) :
    let prev := at3 (replayStatePR entry turn Post j) cfg x aux'
    let r := at1 turn (G prev)
    at3 (replayStatePR entry turn Post (j + 1)) cfg x (pairN y aux') =
      pairN (if Aperture.PRA.F prev = O ∧
        (if cond (Aperture.PRA.F r) Z O = O ∧ at3 Post cfg (Aperture.PRA.P (Aperture.PRA.F r)) y = O
         then (O : M) else Z) = O then O else Z)
        (pairN (G r) y) := by
  intro prev r
  unfold at3 replayStatePR
  have hp0 : push cfg (push x (push (pairN y aux') Fin.elim0)) 0 = cfg := rfl
  have hp1 : push cfg (push x (push (pairN y aux') Fin.elim0)) 1 = x := rfl
  have hp2 : push cfg (push x (push (pairN y aux') Fin.elim0)) 2 = pairN y aux' := rfl
  simp only [pairE, pAndE, chooseE, threeE, oneE, incE, Equations.proj,
    Equations.zero, hp0, hp1, hp2, fE, gE, fstPair, sndPair]
  rfl

private theorem replayState_walk {entry turn : PR 1} {Post : PR 3} {SubPre : M → Prop}
    {Out : M → Prop} {cfg x : M} {b : Nat} :
    ∀ (j : Nat), j ≤ b → ∀ (aux : M),
      LocalAll turn SubPre (fun a y => at3 Post cfg a y = O) Out (pairN (at1 entry x) Z) b →
      Aperture.PRA.F (at3 (replayStatePR entry turn Post j) cfg x aux) = O →
      LocalAll turn SubPre (fun a y => at3 Post cfg a y = O) Out
        (G (at3 (replayStatePR entry turn Post j) cfg x aux)) (b - j) := by
  intro j
  induction j with
  | zero =>
    intro _ aux hloc _
    rw [replayStateM_zero, sndPair, Nat.sub_zero]; exact hloc
  | succ j ih =>
    intro hj aux hloc hok
    have haux : aux = pairN (Aperture.PRA.F aux) (G aux) := (StockPairRaw.pair_eta aux).symm
    rw [haux, replayStateM_succ] at hok ⊢
    rw [fstPair] at hok; rw [sndPair]
    simp only [ite_one_iff] at hok
    obtain ⟨hokPrev, hnzCond, hPostY⟩ := hok
    have hlocPrev := ih (Nat.le_of_succ_le hj) (G aux) hloc hokPrev
    have hnz : Aperture.PRA.F (at1 turn (G (at3 (replayStatePR entry turn Post j) cfg x (G aux)))) ≠ Z := by
      intro ez; rw [ez, condZ] at hnzCond; exact zeroNeOne hnzCond
    have hsubEq : b - j = (b - (j + 1)) + 1 := by omega
    rw [hsubEq] at hlocPrev
    cases hlocPrev with
    | ret hret _ =>
      rw [hret] at hnz; exact False.elim (hnz (fstPair Z _))
    | sub hcall _ hnext =>
      rw [hcall] at hPostY ⊢
      rw [callM, fstPair, predS] at hPostY
      rw [callM, sndPair]
      exact hnext (Aperture.PRA.F aux) hPostY

/-- Universal WaitOk PR for `close_rec_local_M`: dispatches on `rem = lit (b - 1 - j)` for
`j = 0 .. b - 1` and checks `at2 Pre cfg x = O`, `replayState j = (O, st)`, and
`at1 turn st = callM xCh k`. -/
def replayWaitArms (entry turn : PR 1) (Pre : PR 2) (Post : PR 3) (b : Nat) : Nat → PR 3
  | 0 => .zero
  | m + 1 =>
    let j := b - (m + 1)
    let cfg := PR.proj 0
    let fr := PR.proj 1
    let xCh := PR.proj 2
    let x := one Aperture.Code.first (one Aperture.Code.first fr)
    let rem := one Aperture.Code.second (one Aperture.Code.first fr)
    let k := one Aperture.Code.first (one Aperture.Code.second fr)
    let aux := one Aperture.Code.first (one Aperture.Code.second (one Aperture.Code.second fr))
    let stPair := three (replayStatePR entry turn Post j) cfg x aux
    let okJ := pAnd (two Pre cfg x)
      (pAnd (one Aperture.Code.first stPair)
        (pEq (one turn (one Aperture.Code.second stPair)) (pair (inc xCh) k)))
    chooseZero (eqIf rem (constN m) (inc .zero) .zero) (replayWaitArms entry turn Pre Post b m) okJ

private theorem replayWaitArms_iff (entry turn : PR 1) (Pre : PR 2) (Post : PR 3) (b : Nat) :
    ∀ (m : Nat) (cfg x rem k aux expCh xCh : M),
      at3 (replayWaitArms entry turn Pre Post b m) cfg (shadowFrameM x rem k aux expCh) xCh = O ↔
        ∃ r : Nat, r < m ∧ rem = lit r ∧ at2 Pre cfg x = O ∧
          let st := at3 (replayStatePR entry turn Post (b - (r + 1))) cfg x aux
          Aperture.PRA.F st = O ∧ at1 turn (G st) = callM xCh k := by
  intro m
  induction m with
  | zero =>
    intro cfg x rem k aux expCh xCh
    unfold at3 replayWaitArms; rw [Equations.zero]
    exact ⟨fun e => False.elim (zeroNeOne e), fun ⟨_, h, _⟩ => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    intro cfg x rem k aux expCh xCh
    unfold at3 replayWaitArms shadowFrameM
    let frM := pairN (pairN x rem) (pairN k (pairN aux expCh))
    have hp0 : push cfg (push frM (push xCh Fin.elim0)) 0 = cfg := rfl
    have hp1 : push cfg (push frM (push xCh Fin.elim0)) 1 = frM := rfl
    have hp2 : push cfg (push frM (push xCh Fin.elim0)) 2 = xCh := rfl
    have hrem : eval (one Aperture.Code.second (one Aperture.Code.first (.proj 1)))
        (push cfg (push frM (push xCh Fin.elim0))) = rem := by
      rw [oneE, oneE, Equations.proj, hp1, fE, gE, fstPair, sndPair]
    rw [chooseE]
    by_cases hm : rem = lit m
    · rw [eqIfSame _ _ _ _ _ (by rw [hrem, constN, const_model]; exact hm), incE, Equations.zero, condS]
      simp only [pAndE, pEqE, twoE, threeE, oneE, pairE, incE, Equations.proj,
        hp0, hp1, hp2, frM, fE, gE, fstPair, sndPair, ite_one_iff]
      constructor
      · rintro ⟨hpre, hst1, hst2⟩
        exact ⟨m, Nat.lt_succ_self m, hm, hpre, hst1, hst2⟩
      · rintro ⟨r, hlt, hr, hpre, hst1, hst2⟩
        have hrm : r = m := Classical.byContradiction fun hne => lit_ne hne (hr.symm.trans hm)
        subst hrm; exact ⟨hpre, hst1, hst2⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [hrem, constN, const_model]; exact hm), Equations.zero, condZ]
      change at3 (replayWaitArms entry turn Pre Post b m) cfg (shadowFrameM x rem k aux expCh) xCh = O ↔ _
      rw [ih]
      constructor
      · rintro ⟨r, hlt, hr⟩; exact ⟨r, Nat.lt_succ_of_lt hlt, hr⟩
      · rintro ⟨r, hlt, hr, hrest⟩
        have hlt' : r < m := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
          · exact h
          · exact False.elim (hm hr)
        exact ⟨r, hlt', hr, hrest⟩

/-- **WaitOk-free arbitrary-PRA-model recursion theorem for `StockSponsor.Static.close`!**
Given ANY `entry turn : PR 1`, fixed call bound `b : Nat`, rank `h : PR 1`, coded precondition
`Pre : PR 2`, and coded postcondition `Post : PR 3`: if every `x` with `at2 Pre cfg x = O`
has a `LocalAll` trace of length `≤ b` whose subcalls strictly decrease `h` and preserve `Pre`,
then `close` terminates AND satisfies `Post` for EVERY (possibly nonstandard) `x : M`! -/
theorem close_rec_local_M (entry turn : PR 1) (b : Nat) (h : PR 1)
    (Pre : PR 2) (Post : PR 3) (cfg : M)
    (hLocal : ∀ x : M, at2 Pre cfg x = O →
      LocalAll turn
        (fun a => at1 h a <ₚ at1 h x ∧ at2 Pre cfg a = O)
        (fun a y => at3 Post cfg a y = O)
        (fun y => at3 Post cfg x y = O)
        (pairN (at1 entry x) Z) b) :
    ∀ x : M, at2 Pre cfg x = O →
      Terminates entry turn b h x ∧ at3 Post cfg x (closeVal entry turn b h x) = O := by
  let WaitOk := replayWaitArms entry turn Pre Post b b
  refine close_rec_M entry turn b h Pre Post WaitOk cfg ?_ ?_
  · intro x hpre
    have hloc := hLocal x hpre
    cases hloc with
    | ret htd hpy => exact .inl ⟨_, htd, hpy⟩
    | @sub _ x1 k1 b' htc hsub _ =>
      right
      refine ⟨Nat.succ_pos b', x1, k1, htc, hsub.1, hsub.2, ?_⟩
      rw [replayWaitArms_iff]
      refine ⟨b', Nat.lt_succ_self b', rfl, hpre, ?_⟩
      have h0 : b' + 1 - (b' + 1) = 0 := Nat.sub_self _
      dsimp only
      rw [h0, replayStateM_zero, fstPair, sndPair]
      exact ⟨rfl, htc⟩
  · intro x rem k aux expCh xCh y hw hpy
    rw [replayWaitArms_iff] at hw
    obtain ⟨r, hrb, rfl, hpre, hstOk, hstCall⟩ := hw
    have hjle : b - (r + 1) ≤ b := Nat.sub_le b (r + 1)
    have hloc1 := replayState_walk (b - (r + 1)) hjle aux (hLocal x hpre) hstOk
    have hremEq : b - (b - (r + 1)) = r + 1 := by omega
    rw [hremEq] at hloc1
    cases hloc1 with
    | ret hret _ =>
      rw [hret] at hstCall
      have hbad := congrArg Aperture.PRA.F hstCall
      rw [doneM, callM, fstPair, fstPair] at hbad
      exact False.elim (Equations.nz _ hbad.symm)
    | @sub _ x1 k1 _ hcall _ hnext =>
      have hxe : xCh = x1 := by
        have h1 := congrArg Aperture.PRA.F (hstCall.symm.trans hcall)
        rw [callM, callM, fstPair, fstPair] at h1
        have := congrArg Aperture.PRA.P h1; rwa [predS, predS] at this
      have hke : k = k1 := by
        have h2 := congrArg G (hstCall.symm.trans hcall)
        rw [callM, callM, sndPair, sndPair] at h2
        exact h2
      have hloc2 := hnext y (hxe ▸ hpy)
      rw [← hke] at hloc2
      cases hloc2 with
      | ret htd hpOut => exact .inl ⟨_, htd, hpOut⟩
      | @sub _ x2 k2 r' htc hsub _ =>
        right
        have hrnz : (lit (r' + 1) : M) ≠ Z := by rw [lit_succ]; exact Equations.nz _
        refine ⟨hrnz, x2, k2, htc, hsub.1, hsub.2, ?_⟩
        rw [replayWaitArms_iff]
        have hrp : Aperture.PRA.P (lit (r' + 1) : M) = lit r' := by rw [lit_succ, predS]
        refine ⟨r', Nat.lt_trans (Nat.lt_succ_self r') hrb, hrp, hpre, ?_⟩
        have hidx : b - (r' + 1) = (b - (r' + 1 + 1)) + 1 := by omega
        dsimp only
        rw [hidx, replayStateM_succ, fstPair, sndPair]
        have hstNZ : cond (Aperture.PRA.F (callM xCh k)) (Z : M) O = O := by
          rw [callM, fstPair, condS]
        have hstP : Aperture.PRA.P (Aperture.PRA.F (callM xCh k)) = xCh := by
          rw [callM, fstPair, predS]
        have hstG : G (callM xCh k) = k := by rw [callM, sndPair]
        rw [hstCall, hstNZ, hstP, hstG]
        exact ⟨ite_one_iff.mpr ⟨hstOk, ite_one_iff.mpr ⟨rfl, hpy⟩⟩, htc⟩

/-! ### Compositional `LocalAll` combinators for `Clause`, `Branch`, `dispatch`, `Task` -/

theorem pure_all_M {f : PR 1} {SubPre : M → Prop} {SubPost : M → M → Prop} {Out : M → Prop}
    {x : M} {n : Nat} (h : Out (at1 f x)) :
    LocalAll (pair (constant 0) (left (.proj 0))) SubPre SubPost Out (pairN (at1 f x) Z) n := by
  refine .ret ?_ h
  unfold at1 doneM
  have hp0 : push (pairN (eval f (push x Fin.elim0)) Z) Fin.elim0 0 =
      pairN (eval f (push x Fin.elim0)) Z := rfl
  rw [pairE, constant_eval, lit_zero, leftE, Equations.proj, hp0, fstPair]

theorem invoke_all_M {f : PR 1}
    {SubPre : M → Prop} {SubPost : M → M → Prop} {Out : M → Prop}
    {x : M} {n : Nat} (hpre : SubPre (at1 f x))
    (hout : ∀ y, SubPost (at1 f x) y → Out y) :
    LocalAll (chooseZero (left (.proj 0)) (pair (constant 0) (right (.proj 0)))
        (pair (left (.proj 0)) (constant 0)))
      SubPre SubPost Out (pairN (at1 (inc f) x) Z) (n + 1) := by
  have hentry : at1 (inc f) x = S (at1 f x) := by unfold at1; rw [incE]
  rw [hentry]
  refine .sub (x := at1 f x) (k := Z) ?_ hpre (fun a ha => .ret ?_ (hout a ha))
  · unfold at1 callM
    have hp0 : push (pairN (S (eval f (push x Fin.elim0))) Z) Fin.elim0 0 =
        pairN (S (eval f (push x Fin.elim0))) Z := rfl
    rw [chooseE, leftE, Equations.proj, hp0, fstPair, condS, pairE, leftE, Equations.proj, hp0,
      fstPair, constant_eval, lit_zero]
  · unfold at1 doneM
    have hp0 : push (pairN Z a) Fin.elim0 0 = pairN Z a := rfl
    rw [chooseE, leftE, Equations.proj, hp0, fstPair, condZ, pairE, constant_eval, lit_zero,
      rightE, Equations.proj, hp0, sndPair]

theorem right_join_all_M {p mid q : PR 1} {SubPre : M → Prop} {SubPost : M → M → Prop}
    {Out : M → Prop} {i j : M} {n : Nat}
    (e : LocalAll q SubPre SubPost Out (pairN i j) n) :
    LocalAll (join p mid q) SubPre SubPost Out (pairN (pairN O i) j) n := by
  generalize h : pairN i j = v at e
  induction e generalizing i j with
  | @ret s y n eq hout =>
    subst h
    refine .ret ?_ hout
    unfold at1 join wrapResult
    have hp0 : push (pairN (pairN O i) j) Fin.elim0 0 = pairN (pairN O i) j := rfl
    have hq : eval (one q (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN O i) j) Fin.elim0) = pairN Z y := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]; exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
      chooseE, leftE, hq, fstPair, condZ, pairE, constant_eval, lit_zero, rightE, hq, sndPair]; rfl
  | @sub s x k n eq hpr _ ih =>
    subst h
    refine .sub (x := x) (k := pairN O k) ?_ hpr (fun a ha => ih a ha rfl)
    unfold at1 join wrapResult
    have hp0 : push (pairN (pairN O i) j) Fin.elim0 0 = pairN (pairN O i) j := rfl
    have hq : eval (one q (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN O i) j) Fin.elim0) = pairN (S x) k := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]; exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
      chooseE, leftE, hq, fstPair, condS, pairE, leftE, hq, fstPair,
      pairE, constant_eval, lit_one, rightE, hq, sndPair]; rfl

theorem left_join_all_M {p mid q : PR 1} {SubPre : M → Prop} {SubPost : M → M → Prop}
    {Mid Out : M → Prop} {c i j : M} {n d : Nat}
    (e : LocalAll p SubPre SubPost Mid (pairN i j) n)
    (tl : ∀ y : M, Mid y → LocalAll q SubPre SubPost Out (pairN (at1 mid (pairN c y)) Z) d) :
    LocalAll (join p mid q) SubPre SubPost Out (pairN (pairN Z (pairN c i)) j) (n + d) := by
  generalize h : pairN i j = v at e
  induction e generalizing i j with
  | @ret s y n eq hmid =>
    subst h
    have q' := right_join_all_M (p := p) (mid := mid) (tl y hmid)
    have same : at1 (join p mid q) (pairN (pairN Z (pairN c i)) j) =
        at1 (join p mid q) (pairN (pairN O (at1 mid (pairN c y))) Z) := by
      unfold at1 join wrapResult
      have hl : push (pairN (pairN Z (pairN c i)) j) Fin.elim0 0 = pairN (pairN Z (pairN c i)) j := rfl
      have hr : push (pairN (pairN O (at1 mid (pairN c y))) Z) Fin.elim0 0 =
          pairN (pairN O (at1 mid (pairN c y))) Z := rfl
      have hfirst : eval (one p (pair (right (right (left (.proj 0)))) (right (.proj 0))))
          (push (pairN (pairN Z (pairN c i)) j) Fin.elim0) = pairN Z y := by
        rw [oneE, pairE, rightE, rightE, leftE, rightE, Equations.proj, hl, fstPair, sndPair, sndPair, sndPair]
        exact eq
      have hsecL : eval (one q (pair (one mid (pair (left (right (left (.proj 0))))
          (right (one p (pair (right (right (left (.proj 0)))) (right (.proj 0))))))) (constant 0)))
          (push (pairN (pairN Z (pairN c i)) j) Fin.elim0) =
          at1 q (pairN (at1 mid (pairN c y)) Z) := by
        rw [oneE, pairE, oneE, pairE, leftE, rightE, leftE, Equations.proj, hl, fstPair, sndPair, fstPair,
          rightE, hfirst, sndPair, constant_eval, lit_zero]
      have hsecR : eval (one q (pair (right (left (.proj 0))) (right (.proj 0))))
          (push (pairN (pairN O (at1 mid (pairN c y))) Z) Fin.elim0) =
          at1 q (pairN (at1 mid (pairN c y)) Z) := by
        rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hr, fstPair, sndPair, sndPair]
      change eval (join p mid q) (push (pairN (pairN Z (pairN c i)) j) Fin.elim0) =
        eval (join p mid q) (push (pairN (pairN O (at1 mid (pairN c y))) Z) Fin.elim0)
      unfold join wrapResult
      rw [chooseE, leftE, leftE, Equations.proj, hl, fstPair, fstPair, condZ,
        chooseE, leftE, hfirst, fstPair, condZ,
        chooseE, leftE, hsecL,
        chooseE, leftE, leftE, Equations.proj, hr, fstPair, fstPair, condO,
        chooseE, leftE, hsecR]
      simp only [pairE, constant_eval, leftE, rightE, hsecL, hsecR]
    cases q' with
    | ret run hout => exact .ret (same.trans run) hout
    | sub run hpr hnext =>
      exact .sub (same.trans run) hpr (fun a ha =>
        (hnext a ha).weaken (fun _ h => h) (fun _ _ h => h) (fun _ h => h) (Nat.le_add_left _ _))
  | @sub s x k n eq hpr _ ih =>
    subst h
    rw [Nat.succ_add]
    refine .sub (x := x) (k := pairN Z (pairN c k)) ?_ hpr (fun a ha => ih a ha rfl)
    unfold at1 join wrapResult
    have hl : push (pairN (pairN Z (pairN c i)) j) Fin.elim0 0 = pairN (pairN Z (pairN c i)) j := rfl
    have hfirst : eval (one p (pair (right (right (left (.proj 0)))) (right (.proj 0))))
        (push (pairN (pairN Z (pairN c i)) j) Fin.elim0) = pairN (S x) k := by
      rw [oneE, pairE, rightE, rightE, leftE, rightE, Equations.proj, hl, fstPair, sndPair, sndPair, sndPair]
      exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hl, fstPair, fstPair, condZ,
      chooseE, leftE, hfirst, fstPair, condS, pairE, leftE, hfirst, fstPair,
      pairE, constant_eval, lit_zero, pairE, leftE, rightE, leftE, Equations.proj, hl,
      fstPair, sndPair, fstPair, rightE, hfirst, sndPair]; rfl

theorem clause_bind_all_M {pEntry pTurn qEntry qTurn : PR 1} {np nq : Nat}
    {SubPre : M → Prop} {SubPost : M → M → Prop} {Mid Out : M → Prop} {x : M}
    (hf : LocalAll pTurn SubPre SubPost Mid (pairN (at1 pEntry x) Z) np)
    (hg : ∀ y : M, Mid y →
      LocalAll qTurn SubPre SubPost Out (pairN (at1 qEntry (pairN x y)) Z) nq) :
    LocalAll (join pTurn qEntry qTurn) SubPre SubPost Out
      (pairN (at1 (pair (constant 0) (pair (.proj 0) pEntry)) x) Z) (np + nq) := by
  have hentry : at1 (pair (constant 0) (pair (.proj 0) pEntry)) x = pairN Z (pairN x (at1 pEntry x)) := by
    unfold at1
    have hp0 : push x Fin.elim0 0 = x := rfl
    rw [pairE, constant_eval, lit_zero, pairE, Equations.proj, hp0]
  rw [hentry]; exact left_join_all_M hf hg

theorem clause_before_all_M {pEntry pTurn hPR : PR 1} {np : Nat}
    {SubPre : M → Prop} {SubPost : M → M → Prop} {Out : M → Prop} {x : M}
    (hf : LocalAll pTurn SubPre SubPost Out (pairN (at1 pEntry (at1 hPR x)) Z) np) :
    LocalAll pTurn SubPre SubPost Out (pairN (at1 (one pEntry hPR) x) Z) np := by
  have hentry : at1 (one pEntry hPR) x = at1 pEntry (at1 hPR x) := by unfold at1; rw [oneE]; rfl
  rwa [hentry]

def BranchAllM (b : Branch) (u : M) (SubPre : M → Prop) (SubPost : M → M → Prop)
    (Out : M → Prop) : Prop :=
  LocalAll b.turn SubPre SubPost Out (pairN (at1 b.entry u) Z) b.bound

theorem branch_left_all_M {flag : PR 1} {l q : Branch} {SubPre : M → Prop}
    {SubPost : M → M → Prop} {Out : M → Prop} {i j : M} {n : Nat}
    (e : LocalAll l.turn SubPre SubPost Out (pairN i j) n) :
    LocalAll (Branch.either flag l q).turn SubPre SubPost Out (pairN (pairN Z i) j) n := by
  generalize h : pairN i j = v at e
  induction e generalizing i j with
  | @ret s y n eq hout =>
    subst h; refine .ret ?_ hout
    unfold at1 Branch.either wrapResult
    have hp0 : push (pairN (pairN Z i) j) Fin.elim0 0 = pairN (pairN Z i) j := rfl
    have hl : eval (one l.turn (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN Z i) j) Fin.elim0) = pairN Z y := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]; exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condZ,
      chooseE, leftE, hl, fstPair, condZ, pairE, constant_eval, lit_zero, rightE, hl, sndPair]; rfl
  | @sub s x k n eq hpr _ ih =>
    subst h; refine .sub (x := x) (k := pairN Z k) ?_ hpr (fun a ha => ih a ha rfl)
    unfold at1 Branch.either wrapResult
    have hp0 : push (pairN (pairN Z i) j) Fin.elim0 0 = pairN (pairN Z i) j := rfl
    have hl : eval (one l.turn (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN Z i) j) Fin.elim0) = pairN (S x) k := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]; exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condZ,
      chooseE, leftE, hl, fstPair, condS, pairE, leftE, hl, fstPair,
      pairE, constant_eval, lit_zero, rightE, hl, sndPair]; rfl

theorem branch_right_all_M {flag : PR 1} {l q : Branch} {SubPre : M → Prop}
    {SubPost : M → M → Prop} {Out : M → Prop} {i j : M} {n : Nat}
    (e : LocalAll q.turn SubPre SubPost Out (pairN i j) n) :
    LocalAll (Branch.either flag l q).turn SubPre SubPost Out (pairN (pairN O i) j) n := by
  generalize h : pairN i j = v at e
  induction e generalizing i j with
  | @ret s y n eq hout =>
    subst h; refine .ret ?_ hout
    unfold at1 Branch.either wrapResult
    have hp0 : push (pairN (pairN O i) j) Fin.elim0 0 = pairN (pairN O i) j := rfl
    have hr : eval (one q.turn (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN O i) j) Fin.elim0) = pairN Z y := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]; exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
      chooseE, leftE, hr, fstPair, condZ, pairE, constant_eval, lit_zero, rightE, hr, sndPair]; rfl
  | @sub s x k n eq hpr _ ih =>
    subst h; refine .sub (x := x) (k := pairN O k) ?_ hpr (fun a ha => ih a ha rfl)
    unfold at1 Branch.either wrapResult
    have hp0 : push (pairN (pairN O i) j) Fin.elim0 0 = pairN (pairN O i) j := rfl
    have hr : eval (one q.turn (pair (right (left (.proj 0))) (right (.proj 0))))
        (push (pairN (pairN O i) j) Fin.elim0) = pairN (S x) k := by
      rw [oneE, pairE, rightE, leftE, rightE, Equations.proj, hp0, fstPair, sndPair, sndPair]; exact eq
    rw [chooseE, leftE, leftE, Equations.proj, hp0, fstPair, fstPair, condO,
      chooseE, leftE, hr, fstPair, condS, pairE, leftE, hr, fstPair,
      pairE, constant_eval, lit_one, rightE, hr, sndPair]; rfl

theorem dispatch_hit_all_M {flag : PR 1} {xs : List Branch} {l : Branch}
    {SubPre : M → Prop} {SubPost : M → M → Prop} {Out : M → Prop} {a : M} {i : Nat}
    (h : at1 flag a = lit i) (e : xs[i]? = some l)
    (t : BranchAllM l a SubPre SubPost Out) :
    BranchAllM (dispatch flag xs) a SubPre SubPost Out := by
  induction xs generalizing flag i with
  | nil => simp at e
  | cons x xs ih =>
    rw [dispatch]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst x
      unfold BranchAllM at t ⊢
      have hentry : at1 (Branch.either flag l (dispatch (one pred flag) xs)).entry a =
          pairN Z (at1 l.entry a) := by
        unfold at1 Branch.either; rw [chooseE]
        change cond (at1 flag a) (eval (pair (constant 0) l.entry) (push a Fin.elim0)) _ = _
        rw [h, lit_zero, condZ, pairE, constant_eval, lit_zero]
      rw [hentry]
      exact (branch_left_all_M t).weaken (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
        (Nat.le_max_left _ _)
    | succ i =>
      simp only [List.getElem?_cons_succ] at e
      have hnz : at1 flag a ≠ Z := by rw [h, lit_succ]; exact Equations.nz _
      have hrec := ih (flag := one pred flag) (i := i)
        (by unfold at1; rw [onePredE]; change Aperture.PRA.P (at1 flag a) = _; rw [h, lit_succ, predS]) e
      unfold BranchAllM at hrec ⊢
      have hentry : at1 (Branch.either flag x (dispatch (one pred flag) xs)).entry a =
          pairN O (at1 (dispatch (one pred flag) xs).entry a) := by
        unfold at1 Branch.either; rw [chooseE]
        change cond (at1 flag a) _ (eval (pair (constant 1) (dispatch (one pred flag) xs).entry) (push a Fin.elim0)) = _
        rw [condNZ hnz, pairE, constant_eval, lit_one]
      rw [hentry]
      exact (branch_right_all_M hrec).weaken (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
        (Nat.le_max_right _ _)

theorem dispatch_oob_all_M {flag : PR 1} {xs : List Branch}
    {SubPre : M → Prop} {SubPost : M → M → Prop} {Out : M → Prop} {a : M}
    (h : lit xs.length ≤ₚ at1 flag a) (hout : Out Z) :
    BranchAllM (dispatch flag xs) a SubPre SubPost Out := by
  induction xs generalizing flag with
  | nil =>
    unfold BranchAllM dispatch
    refine .ret ?_ hout
    unfold at1 doneM; rw [constant_eval]
    have h0 : StockSponsor.Static.done 0 = 0 := rfl
    rw [h0, lit_zero, pairN, addZ, addZ, triZ]
  | cons x xs ih =>
    have hnz : at1 flag a ≠ Z := fun ez => by
      rw [ez, List.length_cons, lit_succ] at h; exact lt_not_le h (leZ _)
    have hle' : lit xs.length ≤ₚ at1 (one pred flag) a := by
      have h1 : S (lit xs.length : M) ≤ₚ S (Aperture.PRA.P (at1 flag a)) := by
        rw [pos hnz, ← lit_succ]; exact h
      have hp : at1 (one pred flag) a = Aperture.PRA.P (at1 flag a) := by
        unfold at1; rw [onePredE]
      rw [hp]; exact leSucc_cancel h1
    have hrec := ih hle'
    unfold BranchAllM at hrec ⊢
    rw [dispatch]
    have hentry : at1 (Branch.either flag x (dispatch (one pred flag) xs)).entry a =
        pairN O (at1 (dispatch (one pred flag) xs).entry a) := by
      unfold at1 Branch.either; rw [chooseE]
      change cond (at1 flag a) _ (eval (pair (constant 1) (dispatch (one pred flag) xs).entry) (push a Fin.elim0)) = _
      rw [condNZ hnz, pairE, constant_eval, lit_one]
    rw [hentry]
    exact (branch_right_all_M hrec).weaken (fun _ h => h) (fun _ _ h => h) (fun _ h => h)
      (Nat.le_max_right _ _)

/-! ### 2. Universal `Calc`, `Rep`, `foldRight`, `Static_firstSlot`, and `StockSponsor_*` laws -/

theorem Calc_input_M {X : Type} (u : X → Nat) (x : M) :
    at1 (StockSponsor.Static.input u).pr x = x := by
  unfold at1 StockSponsor.Static.input; rw [Equations.proj]; rfl

theorem Calc_K_M {X : Type} {u : X → Nat} (n : Nat) (x : M) :
    at1 (StockSponsor.Static.K (u := u) n).pr x = lit n := by
  unfold at1 StockSponsor.Static.K; exact constant_eval n _

theorem Calc_succ_M {X : Type} {u v : X → Nat} (p : Calc u v) (x : M) :
    at1 p.succ.pr x = S (at1 p.pr x) := by
  unfold at1 Calc.succ; rw [incE]

theorem Calc_zip_M {X : Type} {u v w : X → Nat} (p : Calc u v) (q : Calc u w) (x : M) :
    at1 (p.zip q).pr x = pairN (at1 p.pr x) (at1 q.pr x) := by
  unfold at1 Calc.zip; rw [pairE]

theorem Calc_fst_M {X : Type} {u v w : X → Nat} (p : Calc u (fun x => Aperture.Batch.encode (v x) (w x))) (x : M) :
    at1 p.fst.pr x = Aperture.PRA.F (at1 p.pr x) := by
  unfold at1 Calc.fst; rw [leftE]

theorem Calc_snd_M {X : Type} {u v w : X → Nat} (p : Calc u (fun x => Aperture.Batch.encode (v x) (w x))) (x : M) :
    at1 p.snd.pr x = G (at1 p.pr x) := by
  unfold at1 Calc.snd; rw [rightE]

theorem Calc_before_M {X Y : Type} {s : Y → Nat} {u v : X → Nat}
    (p : Calc u v) (g : Y → X) (h : Calc s (fun y => u (g y))) (x : M) :
    at1 (p.before g h).pr x = at1 p.pr (at1 h.pr x) := by
  unfold at1 Calc.before; rw [oneE]; rfl

omit [Model M] in
theorem Calc_change_M {X : Type} {u v w : X → Nat} (p : Calc u v) (e : ∀ x, v x = w x) (x : M) :
    at1 (p.change e).pr x = at1 p.pr x := rfl

theorem Calc_map_M {X : Type} {u v w : X → Nat} (p : Calc u v) (f : PR 1)
    (h : ∀ x, Aperture.Code.unary f (v x) = w x) (x : M) :
    at1 (p.map f h).pr x = at1 f (at1 p.pr x) := by
  unfold at1 Calc.map; rw [oneE]; rfl

theorem Calc_combine_M {X : Type} {u v w t : X → Nat} (p : Calc u v) (q : Calc u w)
    (f : PR 2) (h : ∀ x, test f (v x) (w x) = t x) (x : M) :
    at1 (p.combine q f h).pr x = at2 f (at1 p.pr x) (at1 q.pr x) := by
  unfold at1 Calc.combine; rw [twoE]

theorem Calc_cons_M {X : Type} {u a : X → Nat} {l : X → List Nat}
    (p : Calc u a) (q : Calc u (fun x => StockIndexedUnifiedPRScaffold.vec (l x))) (x : M) :
    at1 (p.cons q).pr x = consN (at1 p.pr x) (at1 q.pr x) := by
  unfold at1 Calc.cons; rw [consCodeE]

theorem Calc_len_M {X : Type} {u : X → Nat} {l : X → List Nat}
    (p : Calc u (fun x => StockIndexedUnifiedPRScaffold.vec (l x))) (x : M) :
    at1 p.len.pr x = at1 lenPR (at1 p.pr x) := by
  unfold Calc.len; exact Calc_map_M p lenPR _ x

theorem Calc_plus_M {X : Type} {u v w : X → Nat} (p : Calc u v) (q : Calc u w) (x : M) :
    at1 (p.plus q).pr x = at1 p.pr x ⊕ₚ at1 q.pr x := by
  unfold at1 Calc.plus; rw [addE]

theorem Calc_minus_M {X : Type} {u v w : X → Nat} (p : Calc u v) (q : Calc u w) (x : M) :
    at1 (p.minus q).pr x = at1 p.pr x ⊖ₚ at1 q.pr x := by
  unfold at1 Calc.minus; rw [subE]

theorem Calc_pick_M {X : Type} {u a b c d : X → Nat}
    (p : Calc u a) (q : Calc u b) (yes : Calc u c) (no : Calc u d) (x : M) :
    at1 (p.pick q yes no).pr x = if at1 p.pr x = at1 q.pr x then at1 yes.pr x else at1 no.pr x := by
  unfold Calc.pick
  by_cases h : at1 p.pr x = at1 q.pr x
  · rw [ite_eq_left h]; unfold at1; exact eqIfSame _ _ _ _ _ h
  · rw [ite_eq_right h]; unfold at1; exact eqIfDiff _ _ _ _ _ h

theorem Calc_atField_M {X : Type} {u v : X → Nat} (p : Calc u v) (i : Nat) (x : M) :
    at1 (p.atField i).pr x = fieldM (at1 p.pr x) i := by
  unfold at1 Calc.atField; exact fieldE p.pr i _

theorem args0_M {X : Type} {u : X → Nat} (t : Nat) (x : M) :
    at1 (args0 (u := u) t).pr x = node0M t := by
  unfold args0; rw [Calc_succ_M, Calc_zip_M, Calc_K_M, Calc_K_M, lit_zero]; rfl

theorem args1_M {X : Type} {u a : X → Nat} (t : Nat) (ha : Calc u a) (x : M) :
    at1 (args1 t ha).pr x = node1M t (at1 ha.pr x) := by
  unfold args1; simp only [Calc_succ_M, Calc_zip_M, Calc_K_M, lit_zero]; rfl

theorem args2_M {X : Type} {u a b : X → Nat} (t : Nat) (ha : Calc u a) (hb : Calc u b) (x : M) :
    at1 (args2 t ha hb).pr x = node2M t (at1 ha.pr x) (at1 hb.pr x) := by
  unfold args2; simp only [Calc_succ_M, Calc_zip_M, Calc_K_M, lit_zero]; rfl

theorem args3_M {X : Type} {u a b c : X → Nat} (t : Nat)
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) (x : M) :
    at1 (args3 t ha hb hc).pr x = node3M t (at1 ha.pr x) (at1 hb.pr x) (at1 hc.pr x) := by
  unfold args3; simp only [Calc_succ_M, Calc_zip_M, Calc_K_M, lit_zero]; rfl

theorem args4_M {X : Type} {u a b c d : X → Nat} (t : Nat)
    (ha : Calc u a) (hb : Calc u b) (hc : Calc u c) (hd : Calc u d) (x : M) :
    at1 (args4 t ha hb hc hd).pr x = node4M t (at1 ha.pr x) (at1 hb.pr x) (at1 hc.pr x) (at1 hd.pr x) := by
  unfold args4; simp only [Calc_succ_M, Calc_zip_M, Calc_K_M, lit_zero]; rfl

theorem Rep_ofInput_M {X A : Type} [Pack A] (a : X → A) (x : M) :
    at1 (Rep.ofInput a).out.pr x = x := Calc_input_M _ x

theorem Rep_K_M {X : Type} {u : X → Nat} (n : Nat) (x : M) :
    at1 (Rep.K (u := u) n).out.pr x = lit n := Calc_K_M n x

theorem Rep_nil_M {X A : Type} [Pack A] {u : X → Nat} (x : M) :
    at1 (Rep.nil (u := u) (A := A)).out.pr x = Z := (Calc_K_M 0 x).trans lit_zero

theorem Rep_cons_M {X A : Type} [Pack A] {u : X → Nat} {a : X → A} {l : X → List A}
    (p : Rep u a) (q : Rep u l) (x : M) :
    at1 (p.cons q).out.pr x = consN (at1 p.out.pr x) (at1 q.out.pr x) := Calc_cons_M p.out q.out x

theorem Rep_pair_M {X A B : Type} [Pack A] [Pack B] {u : X → Nat} {a : X → A} {b : X → B}
    (p : Rep u a) (q : Rep u b) (x : M) :
    at1 (p.pair q).out.pr x = pairN (at1 p.out.pr x) (at1 q.out.pr x) := Calc_zip_M p.out q.out x

theorem Rep_first_M {X A B : Type} [Pack A] [Pack B] {u : X → Nat} {c : X → A × B}
    (p : Rep u c) (x : M) : at1 p.first.out.pr x = Aperture.PRA.F (at1 p.out.pr x) := by
  unfold at1 Rep.first; rw [leftE]

theorem Rep_second_M {X A B : Type} [Pack A] [Pack B] {u : X → Nat} {c : X → A × B}
    (p : Rep u c) (x : M) : at1 p.second.out.pr x = G (at1 p.out.pr x) := by
  unfold at1 Rep.second; rw [rightE]

omit [Model M] in
theorem Rep_change_M {X A : Type} [Pack A] {u : X → Nat} {a a' : X → A}
    (p : Rep u a) (e : ∀ x, a x = a' x) (x : M) :
    at1 (p.change e).out.pr x = at1 p.out.pr x := rfl

theorem Rep_via_M {X Y A : Type} [Pack A] {t : Y → Nat} {u : X → Nat} {a : X → A}
    (p : Rep u a) (g : Y → X) (h : Calc t (fun y => u (g y))) (x : M) :
    at1 (p.via g h).out.pr x = at1 p.out.pr (at1 h.pr x) := Calc_before_M p.out g h x

theorem Rep_extract_M {X A : Type} [Pack A] {u v : X → Nat}
    (p : Calc u v) (i : Nat) (a : X → A) (e : ∀ x, StockIndexedUnifiedPRArithmetic.inspectWord (v x) i = code (a x))
    (x : M) : at1 (Rep.extract p i a e).out.pr x = fieldM (at1 p.pr x) i := Calc_atField_M p i x

theorem Rep_append_M {X A : Type} [Pack A] {u : X → Nat} {l m : X → List A}
    (p : Rep u l) (q : Rep u m) (x : M) :
    at1 (p.append q).out.pr x = app (at1 p.out.pr x) (at1 q.out.pr x) := by
  rw [Rep.append, Calc_combine_M]; exact catM_eq_app _ _

theorem Rep_List_reverse_M {X A : Type} [Pack A] {u : X → Nat} {l : X → List A}
    (p : Rep u l) (x : M) :
    at1 p.List_reverse.out.pr x = revM (at1 p.out.pr x) Z := by
  rw [Rep.List_reverse, Calc_combine_M, Calc_K_M, lit_zero]; rfl

theorem Rep_ofCode_M {X A B : Type} [Pack A] [Pack B] {u : X → Nat}
    (t : A → B) (f : Rep code t) {a : X → A} (h : Rep u a) (x : M) :
    at1 (Rep.ofCode t f h).out.pr x = at1 f.out.pr (at1 h.out.pr x) := Rep_via_M f a h.out x

theorem binary_M (p : PR 1) (a b : M) : at2 (binary p) a b = at1 p (pairN a b) := by
  unfold at2 at1 binary
  have hp0 : push a (push b Fin.elim0) 0 = a := rfl
  have hp1 : push a (push b Fin.elim0) 1 = b := rfl
  rw [oneE, pairE, Equations.proj, Equations.proj, hp0, hp1]; rfl

/-! ### Universal `Rep.foldRight` theorem `foldLeft_rev_eq_foldr` in arbitrary PRA models -/

private theorem scan_app_inv (w s : M) :
    ∀ t : M,
      Aperture.PRA.F (run scan t (pairN w s)) = Aperture.PRA.F (run scan t (pairN w Z)) ∧
      G (run scan t (pairN w s)) = app (G (run scan t (pairN w Z))) s := by
  refine Model.induction (fun t =>
      Aperture.PRA.F (run scan t (pairN w s)) = Aperture.PRA.F (run scan t (pairN w Z)) ∧
      G (run scan t (pairN w s)) = app (G (run scan t (pairN w Z))) s)
    (by unfold run app StockRawAppend.table StockRawAppend.flow StockRawAppend.seed G; pra_matrix) ?_ ?_
  · rw [runZ, runZ, fstPair, fstPair, sndPair, sndPair, app_zero]; exact ⟨rfl, rfl⟩
  · intro t ⟨ihF, ihG⟩
    rw [runS, runS]
    let u := Aperture.PRA.F (run scan t (pairN w Z))
    let v1 := G (run scan t (pairN w s))
    let v0 := G (run scan t (pairN w Z))
    have h1 : run scan t (pairN w s) = pairN u v1 := by
      dsimp only [u, v1]; rw [← ihF, StockPairRaw.pair_eta]
    have h0 : run scan t (pairN w Z) = pairN u v0 := (StockPairRaw.pair_eta _).symm
    rw [h1, h0]
    by_cases hz : u = Z
    · rw [hz, scan_Z, scan_Z, fstPair, fstPair, sndPair, sndPair]; exact ⟨rfl, ihG⟩
    · rw [← cons_eta u hz, scan_cons, scan_cons, fstPair, fstPair, sndPair, sndPair]
      exact ⟨rfl, by dsimp only [v1, v0]; rw [ihG, app_cons]⟩

theorem revM_app_eq (w s : M) : revM w s = app (revM w Z) s := by
  rw [revM_eval, revM_eval]; exact (scan_app_inv w s w).2

theorem lenPR_app (x y : M) : at1 lenPR (app x y) = at1 lenPR x ⊕ₚ at1 lenPR y := by
  let q : PR 2 := eqIf (one lenPR (two appPR (.proj 0) (.proj 1)))
    (add (one lenPR (.proj 0)) (one lenPR (.proj 1))) .zero (inc .zero)
  have hq : ∀ w : M, at2 q w y = Z ↔ at1 lenPR (app w y) = at1 lenPR w ⊕ₚ at1 lenPR y := by
    intro w; unfold at2 q
    have hp0 : push w (push y Fin.elim0) 0 = w := rfl
    have hp1 : push w (push y Fin.elim0) 1 = y := rfl
    by_cases h : at1 lenPR (app w y) = at1 lenPR w ⊕ₚ at1 lenPR y
    · rw [eqIfSame _ _ _ _ _ (by simp only [oneE, twoE, addE, Equations.proj, hp0, hp1, app_exact]; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by simp only [oneE, twoE, addE, Equations.proj, hp0, hp1, app_exact]; exact h),
        incE, Equations.zero]
      exact ⟨fun e => False.elim (Equations.nz Z e), fun he => False.elim (h he)⟩
  refine (hq x).mp (strong_induction q y (fun w ih => ?_) x)
  rw [hq]
  by_cases hz : w = Z
  · rw [hz, app_zero, lenPR_Z, addZero]
  · have htl := tail_lt_of_ne_zero' hz
    conv => lhs; rw [← cons_eta w hz, app_cons, lenPR_cons, (hq _).mp (ih _ htl)]
    conv => rhs; rw [← cons_eta w hz, lenPR_cons, addSucc]

private theorem foldStep_fst_eq_tail (p : PR 1) (u a : M) :
    ∀ k : M, Aperture.PRA.F (run (foldStep p) k (pairN u a)) = run tailPR k u := by
  refine Model.induction (fun k => Aperture.PRA.F (run (foldStep p) k (pairN u a)) = run tailPR k u)
    (by unfold run; pra_matrix) ?_ ?_
  · rw [runZ, runZ, fstPair]
  · intro k ihk
    rw [runS, runS, tail_model, ← ihk]
    let st := run (foldStep p) k (pairN u a)
    have hst : st = pairN (Aperture.PRA.F st) (G st) := (StockPairRaw.pair_eta st).symm
    change Aperture.PRA.F (at1 (foldStep p) st) = Aperture.PRA.tail (Aperture.PRA.F st)
    by_cases hz : Aperture.PRA.F st = Z
    · rw [hst, hz]; unfold at1 foldStep
      have hp0 : push (pairN Z (G st)) Fin.elim0 0 = pairN Z (G st) := rfl
      rw [pairE, tailE, leftE, Equations.proj, hp0, fstPair, fstPair]
    · conv => lhs; rw [hst, ← cons_eta (Aperture.PRA.F st) hz, foldStep_cons, fstPair]

theorem foldLeft_app (p : PR 1) (u v a : M) :
    run (foldStep p) (at1 lenPR (app u v)) (pairN (app u v) a) =
      run (foldStep p) (at1 lenPR v) (pairN v (G (run (foldStep p) (at1 lenPR u) (pairN u a)))) := by
  rw [lenPR_app, addComm, run_add]
  have hpref : ∀ t : M, t ≤ₚ at1 lenPR u →
      Aperture.PRA.F (run (foldStep p) t (pairN (app u v) a)) =
        app (Aperture.PRA.F (run (foldStep p) t (pairN u a))) v ∧
      G (run (foldStep p) t (pairN (app u v) a)) =
        G (run (foldStep p) t (pairN u a)) := by
    refine Model.induction (fun t => t ≤ₚ at1 lenPR u →
        Aperture.PRA.F (run (foldStep p) t (pairN (app u v) a)) =
          app (Aperture.PRA.F (run (foldStep p) t (pairN u a))) v ∧
        G (run (foldStep p) t (pairN (app u v) a)) =
          G (run (foldStep p) t (pairN u a)))
      (by unfold LEq run app StockRawAppend.table StockRawAppend.flow StockRawAppend.seed G; pra_matrix) ?_ ?_
    · intro _; rw [runZ, runZ, fstPair, fstPair, sndPair, sndPair]; exact ⟨rfl, rfl⟩
    · intro t ih hSt
      have ht : t ≤ₚ at1 lenPR u := leTrans (leStep t) hSt
      obtain ⟨ihF, ihG⟩ := ih ht
      have hnz : Aperture.PRA.F (run (foldStep p) t (pairN u a)) ≠ Z := by
        rw [foldStep_fst_eq_tail]; exact run_tail_ne_zero hSt
      let rem := Aperture.PRA.F (run (foldStep p) t (pairN u a))
      let acc := G (run (foldStep p) t (pairN u a))
      have hst1 : run (foldStep p) t (pairN (app u v) a) = pairN (app rem v) acc := by
        dsimp only [rem, acc]; rw [← ihF, ← ihG, StockPairRaw.pair_eta]
      have hst0 : run (foldStep p) t (pairN u a) = pairN rem acc := (StockPairRaw.pair_eta _).symm
      have hl : at1 (foldStep p) (pairN (app rem v) acc) =
          pairN (app (Aperture.PRA.tail rem) v) (at1 p (pairN (Aperture.PRA.head rem) acc)) := by
        have h1 : app rem v = consN (Aperture.PRA.head rem) (app (Aperture.PRA.tail rem) v) := by
          rw [← app_cons, cons_eta rem hnz]
        rw [h1]; exact foldStep_cons p _ _ _
      have hr : at1 (foldStep p) (pairN rem acc) =
          pairN (Aperture.PRA.tail rem) (at1 p (pairN (Aperture.PRA.head rem) acc)) := by
        have h1 : rem = consN (Aperture.PRA.head rem) (Aperture.PRA.tail rem) := (cons_eta rem hnz).symm
        conv => lhs; rw [h1]
        exact foldStep_cons p _ _ _
      rw [runS, runS, hst1, hst0, hl, hr, fstPair, fstPair, sndPair, sndPair]
      exact ⟨rfl, rfl⟩
  obtain ⟨hF, hG⟩ := hpref (at1 lenPR u) (leR _)
  have hFz : Aperture.PRA.F (run (foldStep p) (at1 lenPR u) (pairN u a)) = Z := by
    rw [foldStep_fst_eq_tail]; exact run_tail_len u
  rw [hFz, app_zero] at hF
  have hmid : run (foldStep p) (at1 lenPR u) (pairN (app u v) a) =
      pairN v (G (run (foldStep p) (at1 lenPR u) (pairN u a))) := by
    rw [← StockPairRaw.pair_eta (run (foldStep p) (at1 lenPR u) (pairN (app u v) a)), hF, hG]
  rw [← run_add, addComm, run_add, hmid]

/-- **Universal `Rep.foldRight` theorem in arbitrary PRA models:**
running `foldStep p` over `revM xs Z` computes the exact right fold `foldrM (binary p) xs a`! -/
theorem foldLeft_rev_eq_foldr (p : PR 1) (xs a : M) :
    G (run (foldStep p) (at1 lenPR (revM xs Z)) (pairN (revM xs Z) a)) = foldrM (binary p) xs a := by
  let lhsPR : PR 2 :=
    let r := two rev (.proj 0) .zero
    one Aperture.Code.second (two (iterate (foldStep p)) (one lenPR r) (pair r (.proj 1)))
  let q : PR 2 := eqIf lhsPR (two (foldrPR (binary p)) (.proj 0) (.proj 1)) .zero (inc .zero)
  have hlhs : ∀ w : M, at2 lhsPR w a =
      G (run (foldStep p) (at1 lenPR (revM w Z)) (pairN (revM w Z) a)) := by
    intro w; unfold at2 lhsPR
    have hp0 : push w (push a Fin.elim0) 0 = w := rfl
    have hp1 : push w (push a Fin.elim0) 1 = a := rfl
    rw [oneE, gE, twoE, iterate_eq_run, oneE, pairE, twoE, Equations.proj, Equations.proj, Equations.zero,
      hp0, hp1]; rfl
  have hq : ∀ w : M, at2 q w a = Z ↔
      G (run (foldStep p) (at1 lenPR (revM w Z)) (pairN (revM w Z) a)) = foldrM (binary p) w a := by
    intro w; unfold at2 q
    have hp0 : push w (push a Fin.elim0) 0 = w := rfl
    have hp1 : push w (push a Fin.elim0) 1 = a := rfl
    by_cases h : G (run (foldStep p) (at1 lenPR (revM w Z)) (pairN (revM w Z) a)) = foldrM (binary p) w a
    · rw [eqIfSame _ _ _ _ _ (by rw [← at2, hlhs, twoE, Equations.proj, Equations.proj, hp0, hp1]; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [← at2, hlhs, twoE, Equations.proj, Equations.proj, hp0, hp1]; exact h),
        incE, Equations.zero]
      exact ⟨fun e => False.elim (Equations.nz Z e), fun he => False.elim (h he)⟩
  refine (hq xs).mp (strong_induction q a (fun w ih => ?_) xs)
  rw [hq]
  by_cases hz : w = Z
  · rw [hz, revM_Z, foldLeft_Z, sndPair, foldrM_Z]
  · have htl := tail_lt_of_ne_zero' hz
    have hih := (hq _).mp (ih _ htl)
    conv => lhs; rw [← cons_eta w hz, revM_cons, revM_app_eq, foldLeft_app, foldLeft_cons, foldLeft_Z, sndPair, hih]
    conv => rhs; rw [← cons_eta w hz, foldrM_cons, binary_M]

theorem Rep_foldLeft_M {X A B : Type} [Pack A] [Pack B] {u : X → Nat}
    (f : A → B → B) (p : Rep code (fun z : A × B => f z.1 z.2))
    {l : X → List A} {a : X → B} (items : Rep u l) (init : Rep u a) (x : M) :
    at1 (Rep.foldLeft f p items init).out.pr x =
      G (run (foldStep p.out.pr) (at1 lenPR (at1 items.out.pr x))
        (pairN (at1 items.out.pr x) (at1 init.out.pr x))) := by
  unfold at1 Rep.foldLeft
  rw [rightE, twoE, iterate_eq_run, pairE]
  have hlen : eval items.length.out.pr (push x Fin.elim0) = at1 lenPR (at1 items.out.pr x) := by
    unfold Rep.length StockSponsor.Static.fromCalc; exact Calc_len_M items.out x
  rw [hlen]; rfl

theorem Rep_foldRight_M {X A B : Type} [Pack A] [Pack B] {u : X → Nat}
    (f : A → B → B) (p : Rep code (fun z : A × B => f z.1 z.2))
    {l : X → List A} {a : X → B} (items : Rep u l) (init : Rep u a) (x : M) :
    at1 (Rep.foldRight f p items init).out.pr x =
      foldrM (binary p.out.pr) (at1 items.out.pr x) (at1 init.out.pr x) := by
  rw [Rep.foldRight, Rep_change_M, Rep_foldLeft_M, Rep_List_reverse_M]
  exact foldLeft_rev_eq_foldr p.out.pr _ _

/-- Exact arbitrary-model semantics of `Rep.Static_firstSlot`. -/
theorem Rep_Static_firstSlot_M {X : Type} {u : X → Nat}
    {s : X → RichGentzen.Signed} {c : X → RichGentzen.Br}
    (p : Rep u s) (q : Rep u c) (x : M) :
    at1 (Rep.Static_firstSlot p q).out.pr x = firstSlotM (at1 p.out.pr x) (at1 q.out.pr x) := by
  unfold Rep.Static_firstSlot Static.firstSlot
  dsimp only
  rw [Rep_change_M, Rep_foldRight_M, tabulate_eval, Rep_K_M, lit_zero]
  let sv := at1 p.out.pr x
  let cv := at1 q.out.pr x
  let hStepRep := (Rep.ofInput (id : (RichGentzen.Signed × RichGentzen.Signed) × Nat →
    (RichGentzen.Signed × RichGentzen.Signed) × Nat)).first.first.ifSign
    (Rep.ofInput (id : (RichGentzen.Signed × RichGentzen.Signed) × Nat →
    (RichGentzen.Signed × RichGentzen.Signed) × Nat)).first.second
    (Rep.K 0) ((Rep.ofInput (id : (RichGentzen.Signed × RichGentzen.Signed) × Nat →
    (RichGentzen.Signed × RichGentzen.Signed) × Nat)).second.sum (Rep.K 1))
  let stepF : PR 2 := binary hStepRep.out.pr
  let mapF : PR 2 := binary ((Rep.item (A := RichGentzen.Signed) u).pair (p.param RichGentzen.Signed)).out.pr
  have hstep : ∀ (a b j : M), at2 stepF (pairN a b) j = if a = b then Z else S j := by
    intro a b j
    rw [binary_M]
    dsimp only [hStepRep]
    unfold Rep.ifSign Rep.pick Rep.sum StockSponsor.Static.fromCalc Rep.nat
    rw [Calc_change_M, Calc_pick_M, Rep_first_M, Rep_first_M, Rep_second_M, Rep_first_M,
      Rep_ofInput_M, Rep_K_M, lit_zero, Calc_plus_M, Rep_second_M, Rep_ofInput_M,
      Rep_K_M, lit_one, fstPair, fstPair, sndPair, sndPair, O, addS, addZ]
  have hmap : ∀ (t : M), at2 mapF t x = pairN t sv := by
    intro t
    rw [binary_M, Rep_pair_M]
    have hi : at1 (Rep.item (A := RichGentzen.Signed) u).out.pr (pairN t x) = t := by
      unfold Rep.item; rw [Calc_fst_M, Calc_input_M, fstPair]
    have hp : at1 (p.param RichGentzen.Signed).out.pr (pairN t x) = sv := by
      unfold Rep.param; rw [Rep_via_M, Calc_snd_M, Calc_input_M, sndPair]
    rw [hi, hp]
  -- Strong induction on `cv`
  let qPR : PR 2 := eqIf (two (foldrPR stepF) (two (mapVec mapF) (.proj 0) (.proj 1)) .zero)
    (two firstSlotPR (one p.out.pr (.proj 1)) (.proj 0)) .zero (inc .zero)
  have hqPR : ∀ w : M, at2 qPR w x = Z ↔
      foldrM stepF (at2 (mapVec mapF) w x) Z = firstSlotM sv w := by
    intro w; unfold at2 qPR
    have hp0 : push w (push x Fin.elim0) 0 = w := rfl
    have hp1 : push w (push x Fin.elim0) 1 = x := rfl
    by_cases h : foldrM stepF (at2 (mapVec mapF) w x) Z = firstSlotM sv w
    · rw [eqIfSame _ _ _ _ _ (by
        rw [twoE, twoE, twoE, oneE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]
        exact h), Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by
        rw [twoE, twoE, twoE, oneE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]
        exact h), incE, Equations.zero]
      exact ⟨fun e => False.elim (Equations.nz Z e), fun he => False.elim (h he)⟩
  refine (hqPR cv).mp (strong_induction qPR x (fun w ih => ?_) cv)
  rw [hqPR]
  by_cases hz : w = Z
  · rw [hz, mapVec_Z, foldrM_Z, firstSlotM_Z]
  · have htl := tail_lt_of_ne_zero' hz
    have hih := (hqPR _).mp (ih _ htl)
    conv => lhs; rw [← cons_eta w hz, mapVec_cons, foldrM_cons, hmap, hstep, hih]
    conv => rhs; rw [← cons_eta w hz, firstSlotM_cons]

/-! ### `Rep_E_*_M`, `Rep_Signed_*_M`, `Rep_Arg_*_M`, `Rep_Plan_*_M`, `Rep_StockSponsor_*_M` -/

theorem Rep_E_p_M {X : Type} {u a b : X → Nat} (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.E_p hb).out.pr x = ePM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 0 ha.out hb.out x
theorem Rep_E_zero_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.E_zero (u := u)).out.pr x = eZeroM := args0_M 2 x
theorem Rep_E_succ_M {X : Type} {u : X → Nat} {a : X → RichGentzen.E} (ha : Rep u a) (x : M) :
    at1 ha.E_succ.out.pr x = eSuccM (at1 ha.out.pr x) := args1_M 3 ha.out x
theorem Rep_E_add_M {X : Type} {u : X → Nat} {a b : X → RichGentzen.E} (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.E_add hb).out.pr x = eAddM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 4 ha.out hb.out x
theorem Rep_E_mul_M {X : Type} {u : X → Nat} {a b : X → RichGentzen.E} (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.E_mul hb).out.pr x = eMulM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 5 ha.out hb.out x
theorem Rep_E_abs_M {X : Type} {u s : X → Nat} {a : X → RichGentzen.E} (hs : Rep u s) (ha : Rep u a) (x : M) :
    at1 (hs.E_abs ha).out.pr x = eAbsM (at1 hs.out.pr x) (at1 ha.out.pr x) := args2_M 6 hs.out ha.out x
theorem Rep_E_bot_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.E_bot (u := u)).out.pr x = eBotM := args0_M 7 x
theorem Rep_E_eq_M {X : Type} {u : X → Nat} {a b : X → RichGentzen.E} (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.E_eq hb).out.pr x = eEqM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 8 ha.out hb.out x
theorem Rep_E_ap_M {X : Type} {u : X → Nat} {a b : X → RichGentzen.E} (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.E_ap hb).out.pr x = eApM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 9 ha.out hb.out x
theorem Rep_E_neg_M {X : Type} {u : X → Nat} {a : X → RichGentzen.E} (ha : Rep u a) (x : M) :
    at1 ha.E_neg.out.pr x = eNegM (at1 ha.out.pr x) := args1_M 10 ha.out x
theorem Rep_E_conj_M {X : Type} {u : X → Nat} {a b : X → RichGentzen.E} (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.E_conj hb).out.pr x = eConjM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 11 ha.out hb.out x
theorem Rep_E_all_M {X : Type} {u s : X → Nat} {a : X → RichGentzen.E} (hs : Rep u s) (ha : Rep u a) (x : M) :
    at1 (hs.E_all ha).out.pr x = eAllM (at1 hs.out.pr x) (at1 ha.out.pr x) := args2_M 12 hs.out ha.out x
theorem Rep_E_plug_M {X : Type} {u d : X → Nat} {t a : X → RichGentzen.E}
    (ht : Rep u t) (hd : Rep u d) (ha : Rep u a) (x : M) :
    at1 (ht.E_plug hd ha).out.pr x = plugM (at1 ht.out.pr x) (at1 hd.out.pr x) (at1 ha.out.pr x) := by
  unfold Rep.E_plug; rw [Calc_combine_M, Calc_zip_M]; rfl

theorem Rep_Signed_pos_M {X : Type} {u : X → Nat} {a : X → RichGentzen.E} (ha : Rep u a) (x : M) :
    at1 ha.Signed_pos.out.pr x = sPosM (at1 ha.out.pr x) := args1_M 17 ha.out x
theorem Rep_Signed_neg_M {X : Type} {u : X → Nat} {a : X → RichGentzen.E} (ha : Rep u a) (x : M) :
    at1 ha.Signed_neg.out.pr x = sNegM (at1 ha.out.pr x) := args1_M 18 ha.out x

theorem Rep_Arg_slot_M {X : Type} {u a : X → Nat} (ha : Rep u a) (x : M) :
    at1 ha.Arg_slot.out.pr x = argSlotM (at1 ha.out.pr x) := args1_M 0 ha.out x
theorem Rep_Arg_unit_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.Arg_unit (u := u)).out.pr x = argUnitM := args0_M 1 x
theorem Rep_Arg_pair_M {X : Type} {u : X → Nat} {a b : X → StockSponsor.Arg}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.Arg_pair hb).out.pr x = argPairM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 2 ha.out hb.out x
theorem Rep_Arg_fn_M {X : Type} {u : X → Nat} {a : X → StockSponsor.Plan} (ha : Rep u a) (x : M) :
    at1 ha.Arg_fn.out.pr x = argFnM (at1 ha.out.pr x) := args1_M 3 ha.out x
theorem Rep_Arg_one_M {X : Type} {u : X → Nat} {a : X → StockSponsor.Plan} {b : X → StockSponsor.Arg}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.Arg_one hb).out.pr x = argOneM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 4 ha.out hb.out x
theorem Rep_Arg_two_M {X : Type} {u : X → Nat} {a : X → StockSponsor.Plan} {b c : X → StockSponsor.Arg}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (x : M) :
    at1 (ha.Arg_two hb hc).out.pr x = argTwoM (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) :=
  args3_M 5 ha.out hb.out hc.out x

theorem Rep_Plan_stop_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.Plan_stop (u := u)).out.pr x = planStopM := args0_M 6 x
theorem Rep_Plan_reserve_M {X : Type} {u : X → Nat} {a : X → StockSponsor.Plan} (ha : Rep u a) (x : M) :
    at1 ha.Plan_reserve.out.pr x = planReserveM (at1 ha.out.pr x) := args1_M 7 ha.out x
theorem Rep_Plan_use_M {X : Type} {u : X → Nat} {a b : X → StockSponsor.Arg}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.Plan_use hb).out.pr x = planUseM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 9 ha.out hb.out x
theorem Rep_Plan_push_M {X : Type} {u : X → Nat} {a : X → StockSponsor.Arg} {b : X → StockSponsor.Plan}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.Plan_push hb).out.pr x = planPushM (at1 ha.out.pr x) (at1 hb.out.pr x) := args2_M 10 ha.out hb.out x
theorem Rep_Plan_split_M {X : Type} {u : X → Nat} {a : X → StockSponsor.Plan} (ha : Rep u a) (x : M) :
    at1 ha.Plan_split.out.pr x = planSplitM (at1 ha.out.pr x) := args1_M 12 ha.out x

theorem Rep_StockSponsor_send_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.StockSponsor_send (u := u)).out.pr x = sendM := by
  change at1 ((Rep.K (u := u) 0).Arg_slot.Plan_use (Rep.K 1).Arg_slot).out.pr x = sendM
  unfold sendM
  simp only [Rep_Plan_use_M, Rep_Arg_slot_M, Rep_K_M, lit_zero, lit_one]

theorem Rep_StockSponsor_take_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.StockSponsor_take (u := u)).out.pr x = takeM := by
  change at1 ((Rep.K (u := u) 1).Arg_slot.Plan_use (Rep.K 0).Arg_slot).out.pr x = takeM
  unfold takeM
  simp only [Rep_Plan_use_M, Rep_Arg_slot_M, Rep_K_M, lit_zero, lit_one]

theorem Rep_StockSponsor_give_M {X : Type} {u : X → Nat} {a : X → StockSponsor.Arg}
    (ha : Rep u a) (x : M) :
    at1 ha.StockSponsor_give.out.pr x = giveM (at1 ha.out.pr x) := by
  change at1 (Rep.StockSponsor_send.Arg_one ha).out.pr x = giveM (at1 ha.out.pr x)
  unfold giveM
  simp only [Rep_Arg_one_M, Rep_StockSponsor_send_M]

theorem Rep_StockSponsor_denyOut_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.StockSponsor_denyOut (u := u)).out.pr x = denyOutM := by
  change at1 ((Rep.K (u := u) 1).Arg_slot.Plan_use
    (Rep.StockSponsor_take.Arg_one (Rep.K 0).Arg_slot.StockSponsor_give)).out.pr x = denyOutM
  unfold denyOutM
  simp only [Rep_Plan_use_M, Rep_Arg_slot_M, Rep_Arg_one_M, Rep_StockSponsor_take_M,
    Rep_StockSponsor_give_M, Rep_K_M, lit_zero, lit_one]

theorem Rep_StockSponsor_affirmOut_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.StockSponsor_affirmOut (u := u)).out.pr x = affirmOutM := by
  change at1 ((Rep.K (u := u) 0).Arg_slot.StockSponsor_give.Plan_use (Rep.K 1).Arg_slot).out.pr x = affirmOutM
  unfold affirmOutM
  simp only [Rep_Plan_use_M, Rep_Arg_slot_M, Rep_StockSponsor_give_M, Rep_K_M, lit_zero, lit_one]

theorem Rep_StockSponsor_selectBody_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.StockSponsor_selectBody (u := u)).out.pr x = selectBodyM := by
  change at1 ((Rep.K (u := u) 1).Arg_slot.Plan_use
    (Rep.StockSponsor_send.Arg_one (Rep.K 0).Arg_slot)).out.pr x = selectBodyM
  unfold selectBodyM
  simp only [Rep_Plan_use_M, Rep_Arg_slot_M, Rep_Arg_one_M, Rep_StockSponsor_send_M,
    Rep_K_M, lit_zero, lit_one]

theorem Rep_StockSponsor_passLine_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.StockSponsor_passLine (u := u)).out.pr x = passLineM := by
  change at1 ((Rep.K (u := u) 1).Arg_slot.Plan_use (Rep.K 2).Arg_slot).out.pr x = passLineM
  unfold passLineM
  simp only [Rep_Plan_use_M, Rep_Arg_slot_M, Rep_K_M, lit_succ, lit_zero]; rfl

theorem Rep_StockSponsor_useLine_M {X : Type} {u : X → Nat} (x : M) :
    at1 (Rep.StockSponsor_useLine (u := u)).out.pr x = useLineM := by
  change at1 ((Rep.Arg_unit (u := u)).StockSponsor_give.Plan_use (Rep.K 1).Arg_slot).out.pr x = useLineM
  unfold useLineM
  simp only [Rep_Plan_use_M, Rep_StockSponsor_give_M, Rep_Arg_unit_M, Rep_Arg_slot_M, Rep_K_M, lit_one]

theorem Rep_StockSponsor_haltAt_M {X : Type} {u a : X → Nat} (ha : Rep u a) (x : M) :
    at1 ha.StockSponsor_haltAt.out.pr x = haltAtM (at1 ha.out.pr x) := by
  change at1 (ha.Arg_slot.Plan_use (Rep.Plan_stop.Arg_one Rep.Arg_unit)).Plan_reserve.out.pr x =
    haltAtM (at1 ha.out.pr x)
  unfold haltAtM
  simp only [Rep_Plan_reserve_M, Rep_Plan_use_M, Rep_Arg_slot_M, Rep_Arg_one_M, Rep_Plan_stop_M, Rep_Arg_unit_M]

theorem Rep_StockSponsor_link_M {X : Type} {u a b : X → Nat} (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.StockSponsor_link hb).out.pr x = linkM (at1 ha.out.pr x) (at1 hb.out.pr x) := by
  change at1 (ha.Arg_slot.Plan_use hb.Arg_slot).Plan_reserve.out.pr x =
    linkM (at1 ha.out.pr x) (at1 hb.out.pr x)
  unfold linkM
  simp only [Rep_Plan_reserve_M, Rep_Plan_use_M, Rep_Arg_slot_M]

theorem Rep_StockSponsor_extend_M {X : Type} {u a : X → Nat} {b c : X → StockSponsor.Plan}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (x : M) :
    at1 (ha.StockSponsor_extend hb hc).out.pr x =
      extendM (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) := by
  change at1 ((hb.Arg_one ha.Arg_slot).Plan_push hc).Plan_reserve.out.pr x =
    extendM (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x)
  unfold extendM
  simp only [Rep_Plan_reserve_M, Rep_Plan_push_M, Rep_Arg_one_M, Rep_Arg_slot_M]

theorem Rep_StockSponsor_splitAt_M {X : Type} {u a : X → Nat} {b : X → StockSponsor.Plan}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.StockSponsor_splitAt hb).out.pr x = splitAtM (at1 ha.out.pr x) (at1 hb.out.pr x) := by
  change at1 (ha.Arg_slot.Plan_use hb.Plan_split.Arg_fn).Plan_reserve.out.pr x =
    splitAtM (at1 ha.out.pr x) (at1 hb.out.pr x)
  unfold splitAtM
  simp only [Rep_Plan_reserve_M, Rep_Plan_use_M, Rep_Arg_slot_M, Rep_Arg_fn_M, Rep_Plan_split_M]

theorem Rep_StockSponsor_offer_M {X : Type} {u a : X → Nat} {b c : X → StockSponsor.Plan}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (x : M) :
    at1 (ha.StockSponsor_offer hb hc).out.pr x =
      offerM (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x) := by
  change at1 ((hb.Arg_fn.Arg_pair hc.Arg_fn).StockSponsor_give.Plan_use ha.Arg_slot).Plan_reserve.out.pr x =
    offerM (at1 ha.out.pr x) (at1 hb.out.pr x) (at1 hc.out.pr x)
  unfold offerM
  simp only [Rep_Plan_reserve_M, Rep_Plan_use_M, Rep_StockSponsor_give_M, Rep_Arg_pair_M,
    Rep_Arg_fn_M, Rep_Arg_slot_M]

theorem Rep_StockSponsor_family_M {X : Type} {u a : X → Nat} {b : X → StockSponsor.Plan}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.StockSponsor_family hb).out.pr x = familyM (at1 ha.out.pr x) (at1 hb.out.pr x) := by
  change at1 (hb.Arg_fn.StockSponsor_give.Plan_use ha.Arg_slot).Plan_reserve.out.pr x =
    familyM (at1 ha.out.pr x) (at1 hb.out.pr x)
  unfold familyM
  simp only [Rep_Plan_reserve_M, Rep_Plan_use_M, Rep_StockSponsor_give_M, Rep_Arg_fn_M, Rep_Arg_slot_M]

theorem Rep_StockSponsor_aliasAt_M {X : Type} {u a : X → Nat} {b : X → StockSponsor.Plan}
    (ha : Rep u a) (hb : Rep u b) (x : M) :
    at1 (ha.StockSponsor_aliasAt hb).out.pr x = aliasAtM (at1 ha.out.pr x) (at1 hb.out.pr x) := by
  change at1 (ha.Arg_slot.Plan_push hb).Plan_reserve.out.pr x =
    aliasAtM (at1 ha.out.pr x) (at1 hb.out.pr x)
  unfold aliasAtM
  simp only [Rep_Plan_reserve_M, Rep_Plan_push_M, Rep_Arg_slot_M]

/-! ### 3. Pilots 1 & 2 (`LineRec.run endsPR`, `LineRec.run slotsPR`, `Static_assembleLine`) -/

private theorem readTag_left_M (a b : M) : at1 (readTag (left (.proj 0))) (pairN a b) = fieldM a 0 := by
  unfold at1 readTag
  have hp0 : push (pairN a b) Fin.elim0 0 = pairN a b := rfl
  rw [headE, leftE, Equations.proj, hp0, fstPair]
  by_cases hz : a = Z
  · rw [hz, head_zero, fieldM_Z]
  · conv => rhs; rw [← cons_eta a hz, fieldM_cons_zero]

private theorem memM_eq_zero_or_one (s xs : M) : memM s xs = Z ∨ memM s xs = O := by
  let q : PR 2 :=
    let m := two memPR (.proj 1) (.proj 0)
    chooseZero m .zero (eqIf m (inc .zero) .zero (inc .zero))
  have hq : ∀ w : M, at2 q w s = Z ↔ memM s w = Z ∨ memM s w = O := by
    intro w; unfold at2 q
    have hp0 : push w (push s Fin.elim0) 0 = w := rfl
    have hp1 : push w (push s Fin.elim0) 1 = s := rfl
    rw [chooseE, twoE, Equations.proj, Equations.proj, hp0, hp1]
    change cond (memM s w) _ _ = Z ↔ _
    by_cases h0 : memM s w = Z
    · conv => lhs; rw [h0]
      rw [condZ, Equations.zero]; exact ⟨fun _ => .inl h0, fun _ => rfl⟩
    · rw [condNZ h0]
      by_cases h1 : memM s w = O
      · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
          Equations.zero]
        exact ⟨fun _ => .inr h1, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
          incE, Equations.zero]
        exact ⟨fun ez => False.elim (Equations.nz Z ez), fun h => False.elim (h.elim h0 h1)⟩
  refine (hq xs).mp (strong_induction q s (fun w ih => ?_) xs)
  rw [hq]
  by_cases hz : w = Z
  · rw [hz, memM_Z]; exact .inl rfl
  · rw [← cons_eta w hz, memM_cons]
    by_cases he : Aperture.PRA.head w = s
    · rw [ite_eq_left he]; exact .inr rfl
    · rw [ite_eq_right he]; exact (hq _).mp (ih _ (tail_lt_of_ne_zero' hz))

private theorem memM_of_ne_zero {s xs : M} (h : memM s xs ≠ Z) : memM s xs = O :=
  (memM_eq_zero_or_one s xs).resolve_left h

private theorem Rep_answer_M {X A : Type} [Pack A] (u : X → Nat) (g : X → A) (x : M) :
    at1 (Rep.answer u g).out.pr x = G x := by
  unfold Rep.answer; rw [Calc_snd_M, Calc_input_M]

private theorem Calc_input_fst_M {X : Type} (u v : X → Nat) (x : M) :
    at1 (StockSponsor.Static.input (fun a => Aperture.Batch.encode (u a) (v a))).fst.pr x = Aperture.PRA.F x := by
  rw [Calc_fst_M, Calc_input_M]

local macro "unfold_entry" : tactic =>
  `(tactic| dsimp only [Task.box, Clause.box, Rep.finish, Rep.into, Calc.pure, id_eq,
    Static.LineRec.hypCase, Static.LineRec.reflCase, Static.LineRec.symCase, Static.LineRec.transCase,
    Static.LineRec.succCase, Static.LineRec.addCase, Static.LineRec.mulCase, Static.LineRec.injCase,
    Static.LineRec.addZCase, Static.LineRec.addSCase, Static.LineRec.mulZCase, Static.LineRec.mulSCase,
    Static.TreeRec.botCase, Static.TreeRec.clashCase, Static.TreeRec.clashECase, Static.TreeRec.impossibleCase,
    Static.TreeRec.notTCase, Static.TreeRec.notFCase, Static.TreeRec.andTCase, Static.TreeRec.andFCase,
    Static.TreeRec.allTCase, Static.TreeRec.freshCase, Static.TreeRec.betaTCase, Static.TreeRec.betaFCase,
    endsPR, slotsPR, treeRules, fromTree])

private theorem LineRec_run_eval {J A : Type} [Pack J] [Pack A] {f : RichGentzen.Line → J → A}
    (op : Static.LineRec.Rules f) (x : M) :
    let br := dispatch (readTag (left (.proj 0)))
      [(Static.LineRec.hypCase op).box, (Static.LineRec.reflCase op).box,
       (Static.LineRec.symCase op).box, (Static.LineRec.transCase op).box,
       (Static.LineRec.succCase op).box, (Static.LineRec.addCase op).box,
       (Static.LineRec.mulCase op).box, (Static.LineRec.injCase op).box,
       (Static.LineRec.addZCase op).box, (Static.LineRec.addSCase op).box,
       (Static.LineRec.mulZCase op).box, (Static.LineRec.mulSCase op).box]
    at1 (Static.LineRec.run op).out.pr x =
      closeVal br.entry br.turn br.bound
        (Rep.ofInput (id : RichGentzen.Line × J → RichGentzen.Line × J)).first.out.pr x := by
  intro br; unfold Static.LineRec.run combine; exact close_eval _ _ x

/-- Exact arbitrary-PRA-model equality for `LineRec.run endsPR`:
for EVERY `(d, F) : M × M` (including nonstandard words), `at1 (LineRec.run endsPR).out.pr (pairN d F) = lineEndsM d`. -/
theorem endsPR_M (d F : M) :
    at1 (Static.LineRec.run endsPR).out.pr (pairN d F) = lineEndsM d := by
  let Pre : PR 2 := inc .zero
  let Post : PR 3 := pEq (.proj 2) (one lineEndsPR (one Aperture.Code.first (.proj 1)))
  have hPre : ∀ x : M, at2 Pre Z x = O := fun _ => by unfold at2 Pre; rw [incE, Equations.zero]; rfl
  have hPost : ∀ x y : M, at3 Post Z x y = O ↔ y = lineEndsM (Aperture.PRA.F x) := fun x y => by
    unfold at3 Post
    have hp1 : push Z (push x (push y Fin.elim0)) 1 = x := rfl
    have hp2 : push Z (push x (push y Fin.elim0)) 2 = y := rfl
    rw [pEqE, oneE, oneE, fE, Equations.proj, Equations.proj, hp1, hp2, ite_one_iff]; rfl
  rw [LineRec_run_eval]
  let br := dispatch (readTag (left (.proj 0)))
    [(Static.LineRec.hypCase endsPR).box, (Static.LineRec.reflCase endsPR).box,
     (Static.LineRec.symCase endsPR).box, (Static.LineRec.transCase endsPR).box,
     (Static.LineRec.succCase endsPR).box, (Static.LineRec.addCase endsPR).box,
     (Static.LineRec.mulCase endsPR).box, (Static.LineRec.injCase endsPR).box,
     (Static.LineRec.addZCase endsPR).box, (Static.LineRec.addSCase endsPR).box,
     (Static.LineRec.mulZCase endsPR).box, (Static.LineRec.mulSCase endsPR).box]
  change closeVal br.entry br.turn br.bound _ (pairN d F) = lineEndsM d
  have hres := close_rec_local_M br.entry br.turn br.bound _ Pre Post Z (fun x _ => by
    change BranchAllM br x _ _ _
    dsimp only [br]
    let dx := Aperture.PRA.F x; let Fx := G x
    have hx : x = pairN dx Fx := (StockPairRaw.pair_eta x).symm
    have htag : at1 (readTag (left (.proj 0))) x = fieldM dx 0 := by rw [hx]; exact readTag_left_M dx Fx
    have hhh : ∀ a : M, at1 (Rep.ofInput (id : RichGentzen.Line × RichGentzen.Br →
        RichGentzen.Line × RichGentzen.Br)).first.out.pr a = Aperture.PRA.F a := fun a => by
      rw [Rep_first_M, Rep_ofInput_M]
    -- Helper: dispatch hit on tag `k`
    by_cases c0 : fieldM dx 0 = lit 0
    · refine dispatch_hit_all_M (i := 0) (htag.trans c0) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_pair_M, Rep_extract_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M]
      rw [lineEndsM_rec, ite_eq_left c0]
    have hnz : dx ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    by_cases c1 : fieldM dx 0 = lit 1
    · refine dispatch_hit_all_M (i := 1) (htag.trans c1) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M]
      rw [lineEndsM_rec, ite_eq_right c0, ite_eq_left c1]
    by_cases c2 : fieldM dx 0 = lit 2
    · refine dispatch_hit_all_M (i := 2) (htag.trans c2) rfl ?_
      refine clause_bind_all_M (Mid := fun y => y = lineEndsM (fieldM dx 1)) ?_ ?_
      · refine invoke_all_M ?_ (fun y hy => (hPost _ y).mp hy |>.trans (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]))
        refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · intro y hy; refine pure_all_M ?_
        unfold_entry; rw [hPost, Rep_pair_M, Rep_second_M, Rep_first_M, Rep_answer_M, sndPair, hy,
          lineEndsM_rec dx, ite_eq_right c0, ite_eq_right c1, ite_eq_left c2]
    by_cases c3 : fieldM dx 0 = lit 3
    · refine dispatch_hit_all_M (i := 3) (htag.trans c3) rfl ?_
      refine clause_bind_all_M (Mid := fun y1 => y1 = lineEndsM (fieldM dx 1)) ?_ ?_
      · refine invoke_all_M ?_ (fun y hy => (hPost _ y).mp hy |>.trans (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]))
        refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · intro y1 hy1
        refine clause_bind_all_M (Mid := fun y2 => y2 = lineEndsM (fieldM dx 2)) ?_ ?_
        · refine clause_before_all_M ?_
          rw [Calc_input_fst_M, fstPair]
          refine invoke_all_M ?_ (fun y hy => (hPost _ y).mp hy |>.trans (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]))
          refine ⟨?_, hPre _⟩
          rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
          exact fieldM_lt_any hnz 2
        · intro y2 hy2; refine pure_all_M ?_
          unfold_entry; rw [hPost, Rep_pair_M, Rep_first_M, Rep_second_M, Rep_via_M,
            Calc_input_fst_M, fstPair, Rep_answer_M, Rep_answer_M, sndPair, sndPair, hy1, hy2,
            lineEndsM_rec dx, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
    by_cases c4 : fieldM dx 0 = lit 4
    · refine dispatch_hit_all_M (i := 4) (htag.trans c4) rfl ?_
      refine clause_bind_all_M (Mid := fun y => y = lineEndsM (fieldM dx 1)) ?_ ?_
      · refine invoke_all_M ?_ (fun y hy => (hPost _ y).mp hy |>.trans (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]))
        refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · intro y hy; refine pure_all_M ?_
        unfold_entry; rw [hPost, Rep_pair_M, Rep_E_succ_M, Rep_E_succ_M, Rep_first_M, Rep_second_M,
          Rep_answer_M, sndPair, hy, lineEndsM_rec dx, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2,
          ite_eq_right c3, ite_eq_left c4]
    by_cases c5 : fieldM dx 0 = lit 5
    · refine dispatch_hit_all_M (i := 5) (htag.trans c5) rfl ?_
      refine clause_bind_all_M (Mid := fun y1 => y1 = lineEndsM (fieldM dx 1)) ?_ ?_
      · refine invoke_all_M ?_ (fun y hy => (hPost _ y).mp hy |>.trans (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]))
        refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · intro y1 hy1
        refine clause_bind_all_M (Mid := fun y2 => y2 = lineEndsM (fieldM dx 2)) ?_ ?_
        · refine clause_before_all_M ?_
          rw [Calc_input_fst_M, fstPair]
          refine invoke_all_M ?_ (fun y hy => (hPost _ y).mp hy |>.trans (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]))
          refine ⟨?_, hPre _⟩
          rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
          exact fieldM_lt_any hnz 2
        · intro y2 hy2; refine pure_all_M ?_
          unfold_entry; rw [hPost, Rep_pair_M, Rep_E_add_M, Rep_E_add_M, Rep_first_M, Rep_first_M,
            Rep_second_M, Rep_second_M, Rep_via_M, Calc_input_fst_M, fstPair,
            Rep_answer_M, Rep_answer_M, sndPair, sndPair, hy1, hy2,
            lineEndsM_rec dx, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2,
            ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]
    by_cases c6 : fieldM dx 0 = lit 6
    · refine dispatch_hit_all_M (i := 6) (htag.trans c6) rfl ?_
      refine clause_bind_all_M (Mid := fun y1 => y1 = lineEndsM (fieldM dx 1)) ?_ ?_
      · refine invoke_all_M ?_ (fun y hy => (hPost _ y).mp hy |>.trans (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]))
        refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · intro y1 hy1
        refine clause_bind_all_M (Mid := fun y2 => y2 = lineEndsM (fieldM dx 2)) ?_ ?_
        · refine clause_before_all_M ?_
          rw [Calc_input_fst_M, fstPair]
          refine invoke_all_M ?_ (fun y hy => (hPost _ y).mp hy |>.trans (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]))
          refine ⟨?_, hPre _⟩
          rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
          exact fieldM_lt_any hnz 2
        · intro y2 hy2; refine pure_all_M ?_
          unfold_entry; rw [hPost, Rep_pair_M, Rep_E_mul_M, Rep_E_mul_M, Rep_first_M, Rep_first_M,
            Rep_second_M, Rep_second_M, Rep_via_M, Calc_input_fst_M, fstPair,
            Rep_answer_M, Rep_answer_M, sndPair, sndPair, hy1, hy2,
            lineEndsM_rec dx, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2,
            ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_left c6]
    by_cases c7 : fieldM dx 0 = lit 7
    · refine dispatch_hit_all_M (i := 7) (htag.trans c7) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_pair_M, Rep_extract_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M]
      rw [lineEndsM_rec, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
        ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_left c7]
    by_cases c8 : fieldM dx 0 = lit 8
    · refine dispatch_hit_all_M (i := 8) (htag.trans c8) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_pair_M, Rep_E_add_M, Rep_E_zero_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M]
      rw [lineEndsM_rec, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
        ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_left c8]
    by_cases c9 : fieldM dx 0 = lit 9
    · refine dispatch_hit_all_M (i := 9) (htag.trans c9) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_pair_M, Rep_E_add_M, Rep_E_succ_M, Rep_E_succ_M, Rep_E_add_M,
        Rep_extract_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M]
      rw [lineEndsM_rec, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
        ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8, ite_eq_left c9]
    by_cases c10 : fieldM dx 0 = lit 10
    · refine dispatch_hit_all_M (i := 10) (htag.trans c10) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_pair_M, Rep_E_mul_M, Rep_E_zero_M,
        Rep_extract_M, Rep_first_M, Rep_ofInput_M]
      rw [lineEndsM_rec, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
        ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8,
        ite_eq_right c9, ite_eq_left c10]
    by_cases c11 : fieldM dx 0 = lit 11
    · refine dispatch_hit_all_M (i := 11) (htag.trans c11) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_pair_M, Rep_E_mul_M, Rep_E_succ_M, Rep_E_add_M, Rep_E_mul_M,
        Rep_extract_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M]
      rw [lineEndsM_rec, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
        ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8,
        ite_eq_right c9, ite_eq_right c10, ite_eq_left c11]
    have hge12 : (lit 12 : M) ≤ₚ fieldM dx 0 :=
      lit_ge12_of_ne c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    refine dispatch_oob_all_M (by rw [htag]; exact hge12) ?_
    rw [hPost, lineEndsM_rec, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
      ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7, ite_eq_right c8,
      ite_eq_right c9, ite_eq_right c10, ite_eq_right c11]) (pairN d F) (hPre _)
  have hout := (hPost _ _).mp hres.2
  rwa [fstPair] at hout

theorem Rep_Line_ends_M {X : Type} {u : X → Nat} {d : X → RichGentzen.Line}
    (h : Rep u d) (x : M) : at1 h.Line_ends.out.pr x = lineEndsM (at1 h.out.pr x) := by
  unfold Rep.Line_ends Static.LineRec.applyAt
  rw [Rep_ofCode_M, Rep_pair_M, Rep_nil_M]
  exact endsPR_M _ Z

/-- Exact arbitrary-PRA-model equality for `LineRec.run slotsPR`:
for EVERY `(d, F) : M × M`, `at1 (LineRec.run slotsPR).out.pr (pairN d F) = lineSlotsM d F`. -/
theorem slotsPR_M (d F : M) :
    at1 (Static.LineRec.run slotsPR).out.pr (pairN d F) = lineSlotsM d F := by
  let Pre : PR 2 := inc .zero
  let Post : PR 3 := pEq (.proj 2) (two lineSlotsPR (one Aperture.Code.first (.proj 1)) (one Aperture.Code.second (.proj 1)))
  have hPre : ∀ x : M, at2 Pre Z x = O := fun _ => by unfold at2 Pre; rw [incE, Equations.zero]; rfl
  have hPost : ∀ x y : M, at3 Post Z x y = O ↔ y = lineSlotsM (Aperture.PRA.F x) (G x) := fun x y => by
    unfold at3 Post
    have hp1 : push Z (push x (push y Fin.elim0)) 1 = x := rfl
    have hp2 : push Z (push x (push y Fin.elim0)) 2 = y := rfl
    rw [pEqE, twoE, oneE, oneE, fE, gE, Equations.proj, Equations.proj, hp1, hp2, ite_one_iff]; rfl
  rw [LineRec_run_eval]
  let br := dispatch (readTag (left (.proj 0)))
    [(Static.LineRec.hypCase slotsPR).box, (Static.LineRec.reflCase slotsPR).box,
     (Static.LineRec.symCase slotsPR).box, (Static.LineRec.transCase slotsPR).box,
     (Static.LineRec.succCase slotsPR).box, (Static.LineRec.addCase slotsPR).box,
     (Static.LineRec.mulCase slotsPR).box, (Static.LineRec.injCase slotsPR).box,
     (Static.LineRec.addZCase slotsPR).box, (Static.LineRec.addSCase slotsPR).box,
     (Static.LineRec.mulZCase slotsPR).box, (Static.LineRec.mulSCase slotsPR).box]
  change closeVal br.entry br.turn br.bound _ (pairN d F) = lineSlotsM d F
  have hres := close_rec_local_M br.entry br.turn br.bound _ Pre Post Z (fun x _ => by
    change BranchAllM br x _ _ _
    dsimp only [br]
    let dx := Aperture.PRA.F x; let Fx := G x
    have hx : x = pairN dx Fx := (StockPairRaw.pair_eta x).symm
    have htag : at1 (readTag (left (.proj 0))) x = fieldM dx 0 := by rw [hx]; exact readTag_left_M dx Fx
    have hhh : ∀ a : M, at1 (Rep.ofInput (id : RichGentzen.Line × RichGentzen.Br →
        RichGentzen.Line × RichGentzen.Br)).first.out.pr a = Aperture.PRA.F a := fun a => by
      rw [Rep_first_M, Rep_ofInput_M]
    by_cases c0 : fieldM dx 0 = lit 0
    · refine dispatch_hit_all_M (i := 0) (htag.trans c0) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_cons_M, Rep_Static_firstSlot_M, Rep_Signed_pos_M, Rep_E_eq_M, Rep_extract_M,
        Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, Rep_nil_M, lineSlotsM_rec, ite_eq_left c0]
    have hnz : dx ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    by_cases c1 : fieldM dx 0 = lit 1
    · refine dispatch_hit_all_M (i := 1) (htag.trans c1) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_nil_M, lineSlotsM_rec, c1]; peel_tag
    by_cases c2 : fieldM dx 0 = lit 2
    · refine dispatch_hit_all_M (i := 2) (htag.trans c2) rfl ?_
      refine invoke_all_M ?_ (fun y hy => ?_)
      · refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · rw [hPost] at hy ⊢
        rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
        rw [hy, lineSlotsM_rec dx Fx, ite_eq_right c0, ite_eq_left c2]
    by_cases c3 : fieldM dx 0 = lit 3
    · refine dispatch_hit_all_M (i := 3) (htag.trans c3) rfl ?_
      refine clause_bind_all_M (Mid := fun y1 => y1 = lineSlotsM (fieldM dx 1) Fx) ?_ ?_
      · refine invoke_all_M ?_ (fun y hy => by
          rw [hPost, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
          exact hy)
        refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · intro y1 hy1
        refine clause_bind_all_M (Mid := fun y2 => y2 = lineSlotsM (fieldM dx 2) Fx) ?_ ?_
        · refine clause_before_all_M ?_
          rw [Calc_input_fst_M, fstPair]
          refine invoke_all_M ?_ (fun y hy => by
            rw [hPost, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
            exact hy)
          refine ⟨?_, hPre _⟩
          rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
          exact fieldM_lt_any hnz 2
        · intro y2 hy2; refine pure_all_M ?_
          unfold_entry; rw [hPost, Rep_append_M, Rep_via_M, Calc_input_fst_M, fstPair,
            Rep_answer_M, Rep_answer_M, sndPair, sndPair, hy1, hy2,
            lineSlotsM_rec dx Fx, ite_eq_right c0, ite_eq_right c2, ite_eq_left c3]
    by_cases c4 : fieldM dx 0 = lit 4
    · refine dispatch_hit_all_M (i := 4) (htag.trans c4) rfl ?_
      refine invoke_all_M ?_ (fun y hy => ?_)
      · refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · rw [hPost] at hy ⊢
        rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
        rw [hy, lineSlotsM_rec dx Fx, ite_eq_right c0, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
    by_cases c5 : fieldM dx 0 = lit 5
    · refine dispatch_hit_all_M (i := 5) (htag.trans c5) rfl ?_
      refine clause_bind_all_M (Mid := fun y1 => y1 = lineSlotsM (fieldM dx 1) Fx) ?_ ?_
      · refine invoke_all_M ?_ (fun y hy => by
          rw [hPost, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
          exact hy)
        refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · intro y1 hy1
        refine clause_bind_all_M (Mid := fun y2 => y2 = lineSlotsM (fieldM dx 2) Fx) ?_ ?_
        · refine clause_before_all_M ?_
          rw [Calc_input_fst_M, fstPair]
          refine invoke_all_M ?_ (fun y hy => by
            rw [hPost, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
            exact hy)
          refine ⟨?_, hPre _⟩
          rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
          exact fieldM_lt_any hnz 2
        · intro y2 hy2; refine pure_all_M ?_
          unfold_entry; rw [hPost, Rep_append_M, Rep_via_M, Calc_input_fst_M, fstPair,
            Rep_answer_M, Rep_answer_M, sndPair, sndPair, hy1, hy2,
            lineSlotsM_rec dx Fx, ite_eq_right c0, ite_eq_right c2, ite_eq_right c3,
            ite_eq_right c4, ite_eq_left c5]
    by_cases c6 : fieldM dx 0 = lit 6
    · refine dispatch_hit_all_M (i := 6) (htag.trans c6) rfl ?_
      refine clause_bind_all_M (Mid := fun y1 => y1 = lineSlotsM (fieldM dx 1) Fx) ?_ ?_
      · refine invoke_all_M ?_ (fun y hy => by
          rw [hPost, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
          exact hy)
        refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 1
      · intro y1 hy1
        refine clause_bind_all_M (Mid := fun y2 => y2 = lineSlotsM (fieldM dx 2) Fx) ?_ ?_
        · refine clause_before_all_M ?_
          rw [Calc_input_fst_M, fstPair]
          refine invoke_all_M ?_ (fun y hy => by
            rw [hPost, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
            exact hy)
          refine ⟨?_, hPre _⟩
          rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
          exact fieldM_lt_any hnz 2
        · intro y2 hy2; refine pure_all_M ?_
          unfold_entry; rw [hPost, Rep_append_M, Rep_via_M, Calc_input_fst_M, fstPair,
            Rep_answer_M, Rep_answer_M, sndPair, sndPair, hy1, hy2,
            lineSlotsM_rec dx Fx, ite_eq_right c0, ite_eq_right c2, ite_eq_right c3,
            ite_eq_right c4, ite_eq_right c5, ite_eq_left c6]
    by_cases c7 : fieldM dx 0 = lit 7
    · refine dispatch_hit_all_M (i := 7) (htag.trans c7) rfl ?_
      refine invoke_all_M ?_ (fun y hy => ?_)
      · refine ⟨?_, hPre _⟩
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 3
      · rw [hPost] at hy ⊢
        rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair] at hy
        rw [hy, lineSlotsM_rec dx Fx, ite_eq_right c0, ite_eq_right c2, ite_eq_right c3,
          ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_left c7]
    by_cases c8 : fieldM dx 0 = lit 8
    · refine dispatch_hit_all_M (i := 8) (htag.trans c8) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_nil_M, lineSlotsM_rec, c8]; peel_tag
    by_cases c9 : fieldM dx 0 = lit 9
    · refine dispatch_hit_all_M (i := 9) (htag.trans c9) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_nil_M, lineSlotsM_rec, c9]; peel_tag
    by_cases c10 : fieldM dx 0 = lit 10
    · refine dispatch_hit_all_M (i := 10) (htag.trans c10) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_nil_M, lineSlotsM_rec, c10]; peel_tag
    by_cases c11 : fieldM dx 0 = lit 11
    · refine dispatch_hit_all_M (i := 11) (htag.trans c11) rfl ?_
      refine pure_all_M ?_
      unfold_entry; rw [hPost, Rep_nil_M, lineSlotsM_rec, c11]; peel_tag
    have hge12 : (lit 12 : M) ≤ₚ fieldM dx 0 :=
      lit_ge12_of_ne c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    refine dispatch_oob_all_M (by rw [htag]; exact hge12) ?_
    rw [hPost, lineSlotsM_rec, ite_eq_right c0, ite_eq_right c2, ite_eq_right c3,
      ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, ite_eq_right c7]) (pairN d F) (hPre _)
  have hout := (hPost _ _).mp hres.2
  rwa [fstPair, sndPair] at hout

theorem Rep_Static_slots_M {X : Type} {u : X → Nat} {d : X → RichGentzen.Line} {c : X → RichGentzen.Br}
    (h : Rep u d) (z : Rep u c) (x : M) :
    at1 (h.Static_slots z).out.pr x = lineSlotsM (at1 h.out.pr x) (at1 z.out.pr x) := by
  unfold Rep.Static_slots Static.LineRec.applyAt
  rw [Rep_ofCode_M, Rep_pair_M]
  exact slotsPR_M _ _

theorem Rep_Static_assembleLine_M {X : Type} {u : X → Nat} {d : X → RichGentzen.Line}
    {c : X → RichGentzen.Br} {a : X → StockSponsor.Arg}
    (h : Rep u d) (z : Rep u c) (q : Rep u a) (x : M) :
    at1 (Rep.Static_assembleLine h z q).out.pr x =
      planUseM (lineArgsM (lineSlotsM (at1 h.out.pr x) (at1 z.out.pr x)) (at1 q.out.pr x)) argUnitM := by
  unfold Rep.Static_assembleLine
  rw [Rep_Plan_use_M, Rep_Arg_unit_M, Rep_foldRight_M, Rep_Static_slots_M]
  congr 1
  -- Show `foldrM (binary step) xs qa = lineArgsM xs qa`
  let stepPR : PR 2 := binary (Rep.StockSponsor_passLine.Arg_two
    (Rep.ofInput (id : Nat × StockSponsor.Arg → Nat × StockSponsor.Arg)).first.Arg_slot
    (Rep.ofInput (id : Nat × StockSponsor.Arg → Nat × StockSponsor.Arg)).second).out.pr
  have hst : ∀ (j r : M), at2 stepPR j r = argTwoM passLineM (argSlotM j) r := fun j r => by
    rw [binary_M, Rep_Arg_two_M, Rep_StockSponsor_passLine_M, Rep_Arg_slot_M,
      Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]
  let qa := at1 q.out.pr x
  let xs := lineSlotsM (at1 h.out.pr x) (at1 z.out.pr x)
  let eqP : PR 2 := eqIf (two (foldrPR stepPR) (.proj 0) (.proj 1)) (two lineArgsPR (.proj 0) (.proj 1))
    .zero (inc .zero)
  have heqP : ∀ w : M, at2 eqP w qa = Z ↔ foldrM stepPR w qa = lineArgsM w qa := by
    intro w; unfold at2 eqP
    have hp0 : push w (push qa Fin.elim0) 0 = w := rfl
    have hp1 : push w (push qa Fin.elim0) 1 = qa := rfl
    by_cases he : foldrM stepPR w qa = lineArgsM w qa
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, Equations.proj, Equations.proj, hp0, hp1]; exact he),
        Equations.zero]
      exact ⟨fun _ => he, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, Equations.proj, Equations.proj, hp0, hp1]; exact he),
        incE, Equations.zero]
      exact ⟨fun e => False.elim (Equations.nz Z e), fun h0 => False.elim (he h0)⟩
  refine (heqP xs).mp (strong_induction eqP qa (fun w ih => ?_) xs)
  rw [heqP]
  by_cases hz : w = Z
  · rw [hz, foldrM_Z, lineArgsM_Z]
  · have htl := tail_lt_of_ne_zero' hz
    rw [← cons_eta w hz, foldrM_cons, lineArgsM_cons, hst, (heqP _).mp (ih _ htl)]

/-! ### Explicit-slot `ILine` annotation `annotateLinePR` + Colliding-Hypotheses Regression -/

/-- Annotate every tag-0 `Line.hyp x y` with its exact first occurrence slot in `F0`,
producing an explicit-slot `ILine` word whose slots are immune to subsequent specialization. -/
def annotateLineStepPR : PR 3 :=
  let d := PR.proj 0
  let tb := PR.proj 1
  let F0 := PR.proj 2
  let f1 := field d 1
  let f2 := field d 2
  let f3 := field d 3
  let p1 := priorPR d f1 tb
  let p2 := priorPR d f2 tb
  let p3 := priorPR d f3 tb
  matchTag d 0 (pNode3 0 f1 f2 (two firstSlotPR (pNode1 17 (pNode2 8 f1 f2)) F0))
    (matchTag d 1 (pNode1 1 f1)
    (matchTag d 2 (pNode1 2 p1)
    (matchTag d 3 (pNode2 3 p1 p2)
    (matchTag d 4 (pNode1 4 p1)
    (matchTag d 5 (pNode2 5 p1 p2)
    (matchTag d 6 (pNode2 6 p1 p2)
    (matchTag d 7 (pNode3 7 f1 f2 p3)
    (matchTag d 8 (pNode1 8 f1)
    (matchTag d 9 (pNode2 9 f1 f2)
    (matchTag d 10 (pNode1 10 f1)
    (matchTag d 11 (pNode2 11 f1 f2) d)))))))))))

def annotateLinePR : PR 2 := appendAt annotateLineStepPR
def annotateLineM (d F0 : M) : M := at2 annotateLinePR d F0

theorem annotateLineM_rec (d F0 : M) :
    let t := fieldM d 0
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    annotateLineM d F0 =
      if t = lit 0 then lnIHypM f1 f2 (firstSlotM (sPosM (eEqM f1 f2)) F0)
      else if t = lit 1 then node1M 1 f1
      else if t = lit 2 then node1M 2 (annotateLineM f1 F0)
      else if t = lit 3 then node2M 3 (annotateLineM f1 F0) (annotateLineM f2 F0)
      else if t = lit 4 then node1M 4 (annotateLineM f1 F0)
      else if t = lit 5 then node2M 5 (annotateLineM f1 F0) (annotateLineM f2 F0)
      else if t = lit 6 then node2M 6 (annotateLineM f1 F0) (annotateLineM f2 F0)
      else if t = lit 7 then node3M 7 f1 f2 (annotateLineM f3 F0)
      else if t = lit 8 then node1M 8 f1
      else if t = lit 9 then node2M 9 f1 f2
      else if t = lit 10 then node1M 10 f1
      else if t = lit 11 then node2M 11 f1 f2
      else d := by
  intro t f1 f2 f3
  rw [annotateLineM, annotateLinePR, appendAt_eq]
  let tb := at2 (tableAt annotateLineStepPR) d F0
  change at3 annotateLineStepPR d tb F0 = _
  unfold at3 annotateLineStepPR
  have hp0 : push d (push tb (push F0 Fin.elim0)) 0 = d := rfl
  have hp1 : push d (push tb (push F0 Fin.elim0)) 1 = tb := rfl
  have hp2 : push d (push tb (push F0 Fin.elim0)) 2 = F0 := rfl
  simp only [pMatchIte, pNode3E, pNode2E, pNode1E, twoE, priorE, fieldE, Equations.proj, hp0, hp1, hp2]
  by_cases c0 : t = lit 0
  · rw [ite_eq_left c0, ite_eq_left c0]; rfl
  rw [ite_eq_right c0, ite_eq_right c0]
  have hnz : d ≠ Z := fun ez => c0 (by dsimp only [t]; rw [ez, fieldM_Z, lit_zero])
  rw [priorM_tableAtM annotateLineStepPR F0 (fieldM_lt_any hnz 1),
    priorM_tableAtM annotateLineStepPR F0 (fieldM_lt_any hnz 2),
    priorM_tableAtM annotateLineStepPR F0 (fieldM_lt_any hnz 3)]
  rfl

theorem annotateLineM_sound {d F0 : M} (hok : lineCheckM d F0 = O) :
    iLineCheckM (annotateLineM d F0) F0 = O ∧
    iLineSlotsM (annotateLineM d F0) = lineSlotsM d F0 ∧
    lineEndsM (annotateLineM d F0) = lineEndsM d := by
  let q : PR 2 :=
    let ad := two annotateLinePR (.proj 0) (.proj 1)
    chooseZero (eqIf (two lineCheckPR (.proj 0) (.proj 1)) (inc .zero) (inc .zero) .zero) .zero
      (eqIf (pAnd (two iLineCheckPR ad (.proj 1))
        (pAnd (pEq (one iLineSlotsPR ad) (two lineSlotsPR (.proj 0) (.proj 1)))
              (pEq (one lineEndsPR ad) (one lineEndsPR (.proj 0)))))
        (inc .zero) .zero (inc .zero))
  have hq : ∀ x : M, at2 q x F0 = Z ↔
      (lineCheckM x F0 = O →
        iLineCheckM (annotateLineM x F0) F0 = O ∧
        iLineSlotsM (annotateLineM x F0) = lineSlotsM x F0 ∧
        lineEndsM (annotateLineM x F0) = lineEndsM x) := by
    intro x; unfold at2 q
    have hp0 : push x (push F0 Fin.elim0) 0 = x := rfl
    have hp1 : push x (push F0 Fin.elim0) 1 = F0 := rfl
    rw [chooseE]
    by_cases h1 : lineCheckM x F0 = O
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS]
      by_cases h2 : iLineCheckM (annotateLineM x F0) F0 = O ∧
          iLineSlotsM (annotateLineM x F0) = lineSlotsM x F0 ∧
          lineEndsM (annotateLineM x F0) = lineEndsM x
      · rw [eqIfSame _ _ _ _ _ (by
          simp only [pAndE, pEqE, twoE, oneE, Equations.proj, hp0, hp1, incE, Equations.zero]
          exact ite_one_iff.mpr ⟨h2.1, ite_one_iff.mpr ⟨ite_eq_left h2.2.1, ite_eq_left h2.2.2⟩⟩),
          Equations.zero]
        exact ⟨fun _ _ => h2, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by
          simp only [pAndE, pEqE, twoE, oneE, Equations.proj, hp0, hp1, incE, Equations.zero]
          intro he; change _ = O at he; simp only [ite_one_iff] at he; exact h2 he), incE, Equations.zero]
        exact ⟨fun e => False.elim (Equations.nz Z e), fun f => False.elim (h2 (f h1))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (h1 h), fun _ => rfl⟩
  have hall := strong_induction q F0 (fun x ih => by
    rw [hq]; intro hx
    have hc := lineCheckM_rec x F0; have hs := lineSlotsM_rec x F0
    have he := lineEndsM_rec x; have ha := annotateLineM_rec x F0
    dsimp only at hc hs he ha
    rw [hc] at hx
    by_cases c0 : fieldM x 0 = lit 0
    · rw [ite_eq_left c0] at hx hs he ha
      obtain ⟨hlt, hv⟩ := firstSlot_hit hx
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, lnIHypM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
        exact ite_one_iff.mpr ⟨ite_eq_left hlt, ite_eq_left hv⟩
      · rw [iLineSlotsM_rec, lnIHypM, fieldM_node3_0, fieldM_node3_3]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, lnIHypM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]; peel_tag; exact he.symm
    rw [ite_eq_right c0] at hx hs he ha
    have hnz : x ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    have ih1 := (hq _).mp (ih _ (fieldM_lt_any hnz 1))
    have ih2 := (hq _).mp (ih _ (fieldM_lt_any hnz 2))
    have ih3 := (hq _).mp (ih _ (fieldM_lt_any hnz 3))
    by_cases c1 : fieldM x 0 = lit 1
    · rw [ite_eq_left c1] at he ha; rw [c1] at hs; peel_tag at hs
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0]; peel_tag
      · rw [iLineSlotsM_rec, fieldM_node1_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact he.symm
    rw [ite_eq_right c1] at hx he ha
    by_cases c2 : fieldM x 0 = lit 2
    · rw [ite_eq_left c2] at hx hs he ha
      obtain ⟨a1, s1, e1⟩ := ih1 hx
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact a1
      · rw [iLineSlotsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [s1, hs]
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [e1, he]
    rw [ite_eq_right c2] at hx hs he ha
    by_cases c3 : fieldM x 0 = lit 3
    · rw [ite_eq_left c3] at hx hs he ha
      simp only [ite_one_iff] at hx; obtain ⟨h1, h2, hmid⟩ := hx
      obtain ⟨a1, s1, e1⟩ := ih1 h1; obtain ⟨a2, s2, e2⟩ := ih2 h2
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ite_one_iff.mpr ⟨a1, ite_one_iff.mpr ⟨a2, ite_eq_left (by rw [e1, e2, hmid])⟩⟩
      · rw [iLineSlotsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [s1, s2, hs]
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [e1, e2, he]
    rw [ite_eq_right c3] at hx hs he ha
    by_cases c4 : fieldM x 0 = lit 4
    · rw [ite_eq_left c4] at hx hs he ha
      obtain ⟨a1, s1, e1⟩ := ih1 hx
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact a1
      · rw [iLineSlotsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [s1, hs]
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; rw [e1, he]
    rw [ite_eq_right c4] at hx hs he ha
    by_cases c5 : fieldM x 0 = lit 5
    · rw [ite_eq_left c5] at hx hs he ha
      obtain ⟨h1, h2⟩ := ite_one_iff.mp hx
      obtain ⟨a1, s1, e1⟩ := ih1 h1; obtain ⟨a2, s2, e2⟩ := ih2 h2
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ite_one_iff.mpr ⟨a1, a2⟩
      · rw [iLineSlotsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [s1, s2, hs]
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [e1, e2, he]
    rw [ite_eq_right c5] at hx hs he ha
    by_cases c6 : fieldM x 0 = lit 6
    · rw [ite_eq_left c6] at hx hs he ha
      obtain ⟨h1, h2⟩ := ite_one_iff.mp hx
      obtain ⟨a1, s1, e1⟩ := ih1 h1; obtain ⟨a2, s2, e2⟩ := ih2 h2
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
        exact ite_one_iff.mpr ⟨a1, a2⟩
      · rw [iLineSlotsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [s1, s2, hs]
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; rw [e1, e2, he]
    rw [ite_eq_right c6] at hx hs he ha
    by_cases c7 : fieldM x 0 = lit 7
    · rw [ite_eq_left c7] at hx hs he ha
      simp only [ite_one_iff] at hx; obtain ⟨h3, he3⟩ := hx
      obtain ⟨a3, s3, e3⟩ := ih3 h3
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
        exact ite_one_iff.mpr ⟨a3, ite_eq_left (by rw [e3, he3])⟩
      · rw [iLineSlotsM_rec, fieldM_node3_0, fieldM_node3_3]; peel_tag; rw [s3, hs]
      · rw [lineEndsM_rec, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2]; peel_tag; exact he.symm
    rw [ite_eq_right c7] at hx hs he ha
    by_cases c8 : fieldM x 0 = lit 8
    · rw [ite_eq_left c8] at he ha
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0]; peel_tag
      · rw [iLineSlotsM_rec, fieldM_node1_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact he.symm
    rw [ite_eq_right c8] at hx he ha
    by_cases c9 : fieldM x 0 = lit 9
    · rw [ite_eq_left c9] at he ha
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0]; peel_tag
      · rw [iLineSlotsM_rec, fieldM_node2_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact he.symm
    rw [ite_eq_right c9] at hx he ha
    by_cases c10 : fieldM x 0 = lit 10
    · rw [ite_eq_left c10] at he ha
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node1_0]; peel_tag
      · rw [iLineSlotsM_rec, fieldM_node1_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node1_0, fieldM_node1_1]; peel_tag; exact he.symm
    rw [ite_eq_right c10] at hx he ha
    by_cases c11 : fieldM x 0 = lit 11
    · rw [ite_eq_left c11] at he ha
      rw [ha]; refine ⟨?_, ?_, ?_⟩
      · rw [iLineCheckM_rec, fieldM_node2_0]; peel_tag
      · rw [iLineSlotsM_rec, fieldM_node2_0]; peel_tag; exact hs.symm
      · rw [lineEndsM_rec, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact he.symm
    rw [ite_eq_right c11] at hx; exact False.elim (zeroNeOne hx)) d
  exact (hq d).mp hall hok

theorem annotateLineM_paint_sound (ρ : M) {d F0 : M} (hok : lineCheckM d F0 = O) :
    let d' := paintLineM ρ (annotateLineM d F0)
    iLineCheckM d' (paintBrM ρ F0) = O ∧
    iLineSlotsM d' = lineSlotsM d F0 ∧
    lineEndsM d' = pairN (paintEM ρ (Aperture.PRA.F (lineEndsM d))) (paintEM ρ (G (lineEndsM d))) := by
  intro d'
  obtain ⟨hc, hs, he⟩ := annotateLineM_sound hok
  obtain ⟨hc', he'⟩ := iLineCheckM_paintLineM ρ _ F0 hc
  refine ⟨hc', (iLineSlotsM_paintLineM ρ _).trans hs, ?_⟩
  rwa [he] at he'

/-- **Colliding-hypotheses regression theorem in every PRA model `M`:**
When specialization `ρ := [(0, 0) ↦ 0]` makes row 0 (`pos (p 0 0 = 0)`) collide with row 1
(`pos (0 = 0)`), fresh `firstSlotM` lookup flips `1 ↦ 0` (`O ≠ Z`), which would corrupt the
compiled `chargeLineM` plan. Resolving occurrence slots once at `F0` via `annotateLineM` and
retaining them under `paintLineM ρ` preserves slot `1`, validates against `paintBrM ρ F0`, and
keeps `chargeLineM` identically equal to the original plan! -/
theorem colliding_hypotheses_regression (M : Type) [Ops M] [Model M] :
    let row0 : M := sPosM (eEqM (ePM Z Z) eZeroM)
    let row1 : M := sPosM (eEqM eZeroM eZeroM)
    let F0 : M := consN row0 (consN row1 Z)
    let d : M := lnHypM eZeroM eZeroM
    let ρ : M := consN (bindM Z Z eZeroM) Z
    let d' : M := paintLineM ρ (annotateLineM d F0)
    lineCheckM d F0 = O ∧
    firstSlotM row1 F0 = O ∧
    firstSlotM row1 (paintBrM ρ F0) = Z ∧
    iLineCheckM d' (paintBrM ρ F0) = O ∧
    iLineSlotsM d' = consN O Z ∧
    iLineSlotsM d' = lineSlotsM d F0 ∧
    (∀ a : M, chargeLineM (iLineSlotsM d') a = chargeLineM (lineSlotsM d F0) a) := by
  intro row0 row1 F0 d ρ d'
  have hne : row0 ≠ row1 := fun heq => by
    have h1 := congrArg (fun w => fieldM (fieldM (fieldM w 1) 1) 0) heq
    simp only [row0, row1, sPosM, eEqM, ePM, eZeroM, fieldM_node1_1, fieldM_node2_1,
      fieldM_node2_0, fieldM_node0_0] at h1
    exact lit_ne (by decide) h1
  have hmem : memM row1 F0 = O := by
    rw [memM_cons, ite_eq_right hne, memM_cons, ite_eq_left rfl]
  have hchk : lineCheckM d F0 = O := (lineCheck_hyp hmem).1
  have hfs0 : firstSlotM row1 F0 = O := by
    rw [firstSlotM_cons, ite_eq_right hne, firstSlotM_cons, ite_eq_left rfl]; rfl
  have hpaintF : paintBrM ρ F0 = consN row1 (consN row1 Z) := by
    simp only [ρ, F0, row0, row1, paintBrM_cons, paintBrM_Z, paintSignedM_pos, paintEM_eq,
      paintEM_p, paintEM_zero, renLookupM_cons, ite_true]
  have hfs1 : firstSlotM row1 (paintBrM ρ F0) = Z := by
    rw [hpaintF, firstSlotM_cons, ite_eq_left rfl]
  obtain ⟨hc', hs', _⟩ := annotateLineM_paint_sound ρ hchk
  have hls : lineSlotsM d F0 = consN O Z := by
    dsimp only [d]
    rw [lineSlotsM_rec, lnHypM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag
    exact congrArg (fun j => consN j Z) hfs0
  refine ⟨hchk, hfs0, hfs1, hc', hs'.trans hls, hs', fun a => by rw [hs']⟩

/-! ### 4. Pilot 3: `TreeRec.run treeRules` (`fromTreePR`) in arbitrary PRA models -/

def fromTreePR : PR 1 := (Static.TreeRec.run treeRules).out.pr
def fromTreeM (t F : M) : M := at1 fromTreePR (pairN t F)

def fromTreeBranch : Branch :=
  dispatch (readTag (left (.proj 0)))
    [(Static.TreeRec.botCase treeRules).box, (Static.TreeRec.clashCase treeRules).box,
     (Static.TreeRec.clashECase treeRules).box, (Static.TreeRec.impossibleCase treeRules).box,
     (Static.TreeRec.notTCase treeRules).box, (Static.TreeRec.notFCase treeRules).box,
     (Static.TreeRec.andTCase treeRules).box, (Static.TreeRec.andFCase treeRules).box,
     (Static.TreeRec.allTCase treeRules).box, (Static.TreeRec.freshCase treeRules).box,
     (Static.TreeRec.betaTCase treeRules).box, (Static.TreeRec.betaFCase treeRules).box]

private theorem TreeRec_run_eval {J A : Type} [Pack J] [Pack A] {f : RichGentzen.Tree → J → A}
    (op : Static.TreeRec.Rules f) (x : M) :
    let br := dispatch (readTag (left (.proj 0)))
      [(Static.TreeRec.botCase op).box, (Static.TreeRec.clashCase op).box,
       (Static.TreeRec.clashECase op).box, (Static.TreeRec.impossibleCase op).box,
       (Static.TreeRec.notTCase op).box, (Static.TreeRec.notFCase op).box,
       (Static.TreeRec.andTCase op).box, (Static.TreeRec.andFCase op).box,
       (Static.TreeRec.allTCase op).box, (Static.TreeRec.freshCase op).box,
       (Static.TreeRec.betaTCase op).box, (Static.TreeRec.betaFCase op).box]
    at1 (Static.TreeRec.run op).out.pr x =
      closeVal br.entry br.turn br.bound
        (Rep.ofInput (id : RichGentzen.Tree × J → RichGentzen.Tree × J)).first.out.pr x := by
  intro br; unfold Static.TreeRec.run combine; exact close_eval _ _ x

/-- Universal termination of `TreeRec.run treeRules` on EVERY `(t, F) : M × M` via `close_rec_local_M`! -/
theorem fromTree_terminates (t F : M) :
    Terminates fromTreeBranch.entry fromTreeBranch.turn fromTreeBranch.bound
      (Rep.ofInput (id : RichGentzen.Tree × RichGentzen.Br → RichGentzen.Tree × RichGentzen.Br)).first.out.pr
      (pairN t F) := by
  let Pre : PR 2 := inc .zero
  let Post : PR 3 := inc .zero
  have hPre : ∀ x : M, at2 Pre Z x = O := fun _ => by unfold at2 Pre; rw [incE, Equations.zero]; rfl
  have hPost : ∀ x y : M, at3 Post Z x y = O := fun _ _ => by unfold at3 Post; rw [incE, Equations.zero]; rfl
  have hhh : ∀ a : M, at1 (Rep.ofInput (id : RichGentzen.Tree × RichGentzen.Br →
      RichGentzen.Tree × RichGentzen.Br)).first.out.pr a = Aperture.PRA.F a := fun a => by
    rw [Rep_first_M, Rep_ofInput_M]
  have hres := close_rec_local_M fromTreeBranch.entry fromTreeBranch.turn fromTreeBranch.bound _ Pre Post Z (fun x _ => by
    change BranchAllM fromTreeBranch x _ _ _
    unfold fromTreeBranch
    let tx := Aperture.PRA.F x; let Fx := G x
    have hx : x = pairN tx Fx := (StockPairRaw.pair_eta x).symm
    have htag : at1 (readTag (left (.proj 0))) x = fieldM tx 0 := by rw [hx]; exact readTag_left_M tx Fx
    by_cases c0 : fieldM tx 0 = lit 0
    · exact dispatch_hit_all_M (i := 0) (htag.trans c0) rfl (pure_all_M (hPost _ _))
    have hnz : tx ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
    by_cases c1 : fieldM tx 0 = lit 1
    · exact dispatch_hit_all_M (i := 1) (htag.trans c1) rfl (pure_all_M (hPost _ _))
    by_cases c2 : fieldM tx 0 = lit 2
    · exact dispatch_hit_all_M (i := 2) (htag.trans c2) rfl (pure_all_M (hPost _ _))
    by_cases c3 : fieldM tx 0 = lit 3
    · exact dispatch_hit_all_M (i := 3) (htag.trans c3) rfl (pure_all_M (hPost _ _))
    by_cases c4 : fieldM tx 0 = lit 4
    · refine dispatch_hit_all_M (i := 4) (htag.trans c4) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 2
    by_cases c5 : fieldM tx 0 = lit 5
    · refine dispatch_hit_all_M (i := 5) (htag.trans c5) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 2
    by_cases c6 : fieldM tx 0 = lit 6
    · refine dispatch_hit_all_M (i := 6) (htag.trans c6) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 3
    by_cases c7 : fieldM tx 0 = lit 7
    · refine dispatch_hit_all_M (i := 7) (htag.trans c7) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun y1 _ => ?_)
      · refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 3
      · refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
        refine clause_before_all_M ?_
        rw [Calc_input_fst_M, fstPair]
        refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
        rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
        exact fieldM_lt_any hnz 4
    by_cases c8 : fieldM tx 0 = lit 8
    · refine dispatch_hit_all_M (i := 8) (htag.trans c8) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 4
    by_cases c9 : fieldM tx 0 = lit 9
    · refine dispatch_hit_all_M (i := 9) (htag.trans c9) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 4
    by_cases c10 : fieldM tx 0 = lit 10
    · refine dispatch_hit_all_M (i := 10) (htag.trans c10) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 4
    by_cases c11 : fieldM tx 0 = lit 11
    · refine dispatch_hit_all_M (i := 11) (htag.trans c11) rfl ?_
      refine clause_bind_all_M (Mid := fun _ => True) ?_ (fun _ _ => pure_all_M (hPost _ _))
      refine invoke_all_M ⟨?_, hPre _⟩ (fun _ _ => trivial)
      rw [hhh, hhh, Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair]
      exact fieldM_lt_any hnz 4
    have hge12 : (lit 12 : M) ≤ₚ fieldM tx 0 :=
      lit_ge12_of_ne c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    exact dispatch_oob_all_M (by rw [htag]; exact hge12) (hPost _ _)) (pairN t F) (hPre _)
  exact hres.1

/-- Exact 12-case arbitrary-PRA-model unfolding of `fromTreeM t F` (`TreeRec.run treeRules`). -/
theorem fromTreeM_rec (t F : M) :
    let tag := fieldM t 0
    let f1 := fieldM t 1; let f2 := fieldM t 2; let f3 := fieldM t 3; let f4 := fieldM t 4
    fromTreeM t F =
      if tag = lit 0 then haltAtM (firstSlotM (sPosM eBotM) F)
      else if tag = lit 1 then
        linkM (firstSlotM (sPosM (eApM f1 f2)) F) (firstSlotM (sNegM (eApM f1 f2)) F)
      else if tag = lit 2 then
        chargeLineM (lineSlotsM f1 F)
          (argOneM useLineM (argSlotM (firstSlotM (sNegM (eEqM (Aperture.PRA.F (lineEndsM f1)) (G (lineEndsM f1)))) F)))
      else if tag = lit 3 then
        chargeLineM (lineSlotsM f2 F) (argOneM planStopM argUnitM)
      else if tag = lit 4 then
        extendM (firstSlotM (sPosM (eNegM f1)) F) denyOutM (fromTreeM f2 (consN (sNegM f1) F))
      else if tag = lit 5 then
        extendM (firstSlotM (sNegM (eNegM f1)) F) affirmOutM (fromTreeM f2 (consN (sPosM f1) F))
      else if tag = lit 6 then
        splitAtM (firstSlotM (sPosM (eConjM f1 f2)) F)
          (fromTreeM f3 (consN (sPosM f1) (consN (sPosM f2) F)))
      else if tag = lit 7 then
        offerM (firstSlotM (sNegM (eConjM f1 f2)) F)
          (fromTreeM f3 (consN (sNegM f1) F)) (fromTreeM f4 (consN (sNegM f2) F))
      else if tag = lit 8 then
        extendM (firstSlotM (sPosM (eAllM f1 f2)) F) selectBodyM
          (fromTreeM f4 (consN (sPosM (plugM f3 Z f2)) F))
      else if tag = lit 9 then
        familyM (firstSlotM (sNegM (eAllM f1 f2)) F)
          (fromTreeM f4 (consN (sNegM (plugM (ePM f1 f3) Z f2)) F))
      else if tag = lit 10 then
        aliasAtM (firstSlotM (sPosM (eApM (eAbsM f1 f2) f3)) F)
          (fromTreeM f4 (consN (sPosM (plugM f3 Z f2)) F))
      else if tag = lit 11 then
        aliasAtM (firstSlotM (sNegM (eApM (eAbsM f1 f2) f3)) F)
          (fromTreeM f4 (consN (sNegM (plugM f3 Z f2)) F))
      else Z := by
  intro tag f1 f2 f3 f4
  unfold fromTreeM fromTreePR
  rw [TreeRec_run_eval]
  change closeVal fromTreeBranch.entry fromTreeBranch.turn fromTreeBranch.bound _ (pairN t F) = _
  have htag : at1 (readTag (left (.proj 0))) (pairN t F) = tag := readTag_left_M t F
  have hhh : ∀ a : M, at1 (Rep.ofInput (id : RichGentzen.Tree × RichGentzen.Br →
      RichGentzen.Tree × RichGentzen.Br)).first.out.pr a = Aperture.PRA.F a := fun a => by
    rw [Rep_first_M, Rep_ofInput_M]
  have hcv : ∀ a b : M, closeVal fromTreeBranch.entry fromTreeBranch.turn fromTreeBranch.bound
      (Rep.ofInput (id : RichGentzen.Tree × RichGentzen.Br → RichGentzen.Tree × RichGentzen.Br)).first.out.pr
      (pairN a b) = fromTreeM a b := fun a b => (TreeRec_run_eval treeRules (pairN a b)).symm
  -- Helper to turn a `LocalAll` with exact `SubPost (a, ans) := ans = fromTreeM (F a) (G a)` into `closeVal = y`
  have hfinish : ∀ (y : M),
      BranchAllM fromTreeBranch (pairN t F)
        (fun a => Aperture.PRA.F a <ₚ t)
        (fun a ans => ans = fromTreeM (Aperture.PRA.F a) (G a))
        (fun out => out = y) →
      closeVal fromTreeBranch.entry fromTreeBranch.turn fromTreeBranch.bound
        (Rep.ofInput (id : RichGentzen.Tree × RichGentzen.Br → RichGentzen.Tree × RichGentzen.Br)).first.out.pr
        (pairN t F) = y := by
    intro y hloc
    obtain ⟨out, rfl, hM⟩ := hloc.toLocalM (fun a => fromTreeM (Aperture.PRA.F a) (G a)) (fun _ _ => rfl)
    refine (clause_unfold_M (Nat.le_refl _) (hM.weaken (fun a ans ⟨hlt, heq⟩ => ?_) (Nat.le_refl _))).2
    have ha : a = pairN (Aperture.PRA.F a) (G a) := (StockPairRaw.pair_eta a).symm
    refine ⟨by rw [hhh, hhh, fstPair]; exact hlt, ?_, ?_⟩
    · rw [ha]; exact fromTree_terminates _ _
    · rw [ha, hcv, heq]
  by_cases c0 : tag = lit 0
  · rw [ite_eq_left c0]; refine hfinish _ (dispatch_hit_all_M (i := 0) (htag.trans c0) rfl (pure_all_M ?_))
    unfold_entry; rw [Rep_StockSponsor_haltAt_M, Rep_Static_firstSlot_M, Rep_Signed_pos_M, Rep_E_bot_M,
      Rep_second_M, Rep_ofInput_M, sndPair]
  rw [ite_eq_right c0]
  have hnz : t ≠ Z := fun ez => c0 (by dsimp only [tag]; rw [ez, fieldM_Z, lit_zero])
  by_cases c1 : tag = lit 1
  · rw [ite_eq_left c1]; refine hfinish _ (dispatch_hit_all_M (i := 1) (htag.trans c1) rfl (pure_all_M ?_))
    unfold_entry; simp only [Rep_StockSponsor_link_M, Rep_Static_firstSlot_M,
      Rep_Signed_pos_M, Rep_Signed_neg_M, Rep_E_ap_M, Rep_extract_M, Rep_first_M, Rep_second_M,
      Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c1]
  by_cases c2 : tag = lit 2
  · rw [ite_eq_left c2]; refine hfinish _ (dispatch_hit_all_M (i := 2) (htag.trans c2) rfl (pure_all_M ?_))
    unfold_entry; simp only [Rep_Plan_reserve_M, Rep_Static_assembleLine_M,
      Rep_Arg_one_M, Rep_StockSponsor_useLine_M, Rep_Arg_slot_M, Rep_Static_firstSlot_M,
      Rep_Signed_neg_M, Rep_E_eq_M, Rep_first_M, Rep_second_M, Rep_Line_ends_M, Rep_extract_M,
      Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c2]
  by_cases c3 : tag = lit 3
  · rw [ite_eq_left c3]; refine hfinish _ (dispatch_hit_all_M (i := 3) (htag.trans c3) rfl (pure_all_M ?_))
    unfold_entry; simp only [Rep_Plan_reserve_M, Rep_Static_assembleLine_M,
      Rep_Arg_one_M, Rep_Plan_stop_M, Rep_Arg_unit_M, Rep_extract_M, Rep_first_M, Rep_second_M,
      Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c3]
  by_cases c4 : tag = lit 4
  · rw [ite_eq_left c4]; refine hfinish _ (dispatch_hit_all_M (i := 4) (htag.trans c4) rfl ?_)
    refine clause_bind_all_M (Mid := fun y => y = fromTreeM f2 (consN (sNegM f1) F)) ?_ ?_
    · refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 2)
        (fun y hy => hy.trans (by
          simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_neg_M, Rep_extract_M, Rep_first_M,
            Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
    · intro y hy; refine pure_all_M ?_
      unfold_entry; simp only [Rep_StockSponsor_extend_M, Rep_StockSponsor_denyOut_M, Rep_via_M,
        Calc_input_fst_M, Rep_answer_M, hy, Rep_Static_firstSlot_M, Rep_Signed_pos_M, Rep_E_neg_M,
        Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c4]
  by_cases c5 : tag = lit 5
  · rw [ite_eq_left c5]; refine hfinish _ (dispatch_hit_all_M (i := 5) (htag.trans c5) rfl ?_)
    refine clause_bind_all_M (Mid := fun y => y = fromTreeM f2 (consN (sPosM f1) F)) ?_ ?_
    · refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 2)
        (fun y hy => hy.trans (by
          simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_pos_M, Rep_extract_M, Rep_first_M,
            Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
    · intro y hy; refine pure_all_M ?_
      unfold_entry; simp only [Rep_StockSponsor_extend_M, Rep_StockSponsor_affirmOut_M, Rep_via_M,
        Calc_input_fst_M, Rep_answer_M, hy, Rep_Static_firstSlot_M, Rep_Signed_neg_M, Rep_E_neg_M,
        Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c5]
  by_cases c6 : tag = lit 6
  · rw [ite_eq_left c6]; refine hfinish _ (dispatch_hit_all_M (i := 6) (htag.trans c6) rfl ?_)
    refine clause_bind_all_M (Mid := fun y => y = fromTreeM f3 (consN (sPosM f1) (consN (sPosM f2) F))) ?_ ?_
    · refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 3)
        (fun y hy => hy.trans (by
          simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_pos_M, Rep_extract_M, Rep_first_M,
            Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
    · intro y hy; refine pure_all_M ?_
      unfold_entry; simp only [Rep_StockSponsor_splitAt_M, Rep_via_M, Calc_input_fst_M, Rep_answer_M,
        hy, Rep_Static_firstSlot_M, Rep_Signed_pos_M, Rep_E_conj_M, Rep_extract_M, Rep_first_M,
        Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c6]
  by_cases c7 : tag = lit 7
  · rw [ite_eq_left c7]; refine hfinish _ (dispatch_hit_all_M (i := 7) (htag.trans c7) rfl ?_)
    refine clause_bind_all_M (Mid := fun y1 => y1 = fromTreeM f3 (consN (sNegM f1) F)) ?_ ?_
    · refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 3)
        (fun y hy => hy.trans (by
          simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_neg_M, Rep_extract_M, Rep_first_M,
            Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
    · intro y1 hy1
      refine clause_bind_all_M (Mid := fun y2 => y2 = fromTreeM f4 (consN (sNegM f2) F)) ?_ ?_
      · refine clause_before_all_M ?_
        rw [Calc_input_fst_M, fstPair]
        refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 4)
          (fun y hy => hy.trans (by
            simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_neg_M, Rep_extract_M, Rep_first_M,
              Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
      · intro y2 hy2; refine pure_all_M ?_
        unfold_entry; simp only [Rep_StockSponsor_offer_M, Rep_via_M, Calc_before_M, Calc_input_fst_M,
          Rep_answer_M, hy1, hy2, Rep_Static_firstSlot_M, Rep_Signed_neg_M, Rep_E_conj_M,
          Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c7]
  by_cases c8 : tag = lit 8
  · rw [ite_eq_left c8]; refine hfinish _ (dispatch_hit_all_M (i := 8) (htag.trans c8) rfl ?_)
    refine clause_bind_all_M (Mid := fun y => y = fromTreeM f4 (consN (sPosM (plugM f3 Z f2)) F)) ?_ ?_
    · refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 4)
        (fun y hy => hy.trans (by
          simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_pos_M, Rep_E_plug_M, Rep_K_M, lit_zero,
            Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
    · intro y hy; refine pure_all_M ?_
      unfold_entry; simp only [Rep_StockSponsor_extend_M, Rep_StockSponsor_selectBody_M, Rep_via_M,
        Calc_input_fst_M, Rep_answer_M, hy, Rep_Static_firstSlot_M, Rep_Signed_pos_M, Rep_E_all_M,
        Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c8]
  by_cases c9 : tag = lit 9
  · rw [ite_eq_left c9]; refine hfinish _ (dispatch_hit_all_M (i := 9) (htag.trans c9) rfl ?_)
    refine clause_bind_all_M (Mid := fun y => y = fromTreeM f4 (consN (sNegM (plugM (ePM f1 f3) Z f2)) F)) ?_ ?_
    · refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 4)
        (fun y hy => hy.trans (by
          simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_neg_M, Rep_E_plug_M, Rep_E_p_M, Rep_K_M, lit_zero,
            Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
    · intro y hy; refine pure_all_M ?_
      unfold_entry; simp only [Rep_StockSponsor_family_M, Rep_via_M, Calc_input_fst_M, Rep_answer_M,
        hy, Rep_Static_firstSlot_M, Rep_Signed_neg_M, Rep_E_all_M, Rep_extract_M, Rep_first_M,
        Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c9]
  by_cases c10 : tag = lit 10
  · rw [ite_eq_left c10]; refine hfinish _ (dispatch_hit_all_M (i := 10) (htag.trans c10) rfl ?_)
    refine clause_bind_all_M (Mid := fun y => y = fromTreeM f4 (consN (sPosM (plugM f3 Z f2)) F)) ?_ ?_
    · refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 4)
        (fun y hy => hy.trans (by
          simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_pos_M, Rep_E_plug_M, Rep_K_M, lit_zero,
            Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
    · intro y hy; refine pure_all_M ?_
      unfold_entry; simp only [Rep_StockSponsor_aliasAt_M, Rep_via_M, Calc_input_fst_M, Rep_answer_M,
        hy, Rep_Static_firstSlot_M, Rep_Signed_pos_M, Rep_E_ap_M, Rep_E_abs_M, Rep_extract_M,
        Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c10]
  by_cases c11 : tag = lit 11
  · rw [ite_eq_left c11]; refine hfinish _ (dispatch_hit_all_M (i := 11) (htag.trans c11) rfl ?_)
    refine clause_bind_all_M (Mid := fun y => y = fromTreeM f4 (consN (sNegM (plugM f3 Z f2)) F)) ?_ ?_
    · refine invoke_all_M (by rw [Rep_pair_M, Rep_extract_M, Rep_first_M, Rep_ofInput_M, fstPair, fstPair]; exact fieldM_lt_any hnz 4)
        (fun y hy => hy.trans (by
          simp only [Rep_pair_M, Rep_cons_M, Rep_Signed_neg_M, Rep_E_plug_M, Rep_K_M, lit_zero,
            Rep_extract_M, Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl))
    · intro y hy; refine pure_all_M ?_
      unfold_entry; simp only [Rep_StockSponsor_aliasAt_M, Rep_via_M, Calc_input_fst_M, Rep_answer_M,
        hy, Rep_Static_firstSlot_M, Rep_Signed_neg_M, Rep_E_ap_M, Rep_E_abs_M, Rep_extract_M,
        Rep_first_M, Rep_second_M, Rep_ofInput_M, fstPair, sndPair]; rfl
  rw [ite_eq_right c11]
  have hge12 : (lit 12 : M) ≤ₚ tag :=
    lit_ge12_of_ne c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  exact hfinish Z (dispatch_oob_all_M (by rw [htag]; exact hge12) rfl)

theorem Rep_Static_fromTree_M {X : Type} {u : X → Nat} {p : X → RichGentzen.Tree} {c : X → RichGentzen.Br}
    (h : Rep u p) (z : Rep u c) (x : M) :
    at1 (h.Static_fromTree z).out.pr x = fromTreeM (at1 h.out.pr x) (at1 z.out.pr x) := by
  unfold Rep.Static_fromTree Static.TreeRec.applyAt fromTreeM fromTreePR
  rw [Rep_ofCode_M, Rep_pair_M]

theorem fromTreeM_ne_zero {t F : M} (hok : treeCheckM t F = O) : fromTreeM t F ≠ Z := by
  rw [treeCheckM_rec] at hok; rw [fromTreeM_rec]
  have hresNZ : ∀ p : M, planReserveM p ≠ Z := fun _ => Equations.nz _
  by_cases c0 : fieldM t 0 = lit 0
  · rw [ite_eq_left c0]; exact hresNZ _
  rw [ite_eq_right c0] at hok ⊢
  by_cases c1 : fieldM t 0 = lit 1
  · rw [ite_eq_left c1]; exact hresNZ _
  rw [ite_eq_right c1] at hok ⊢
  by_cases c2 : fieldM t 0 = lit 2
  · rw [ite_eq_left c2]; exact hresNZ _
  rw [ite_eq_right c2] at hok ⊢
  by_cases c3 : fieldM t 0 = lit 3
  · rw [ite_eq_left c3]; exact hresNZ _
  rw [ite_eq_right c3] at hok ⊢
  by_cases c4 : fieldM t 0 = lit 4
  · rw [ite_eq_left c4]; exact hresNZ _
  rw [ite_eq_right c4] at hok ⊢
  by_cases c5 : fieldM t 0 = lit 5
  · rw [ite_eq_left c5]; exact hresNZ _
  rw [ite_eq_right c5] at hok ⊢
  by_cases c6 : fieldM t 0 = lit 6
  · rw [ite_eq_left c6]; exact hresNZ _
  rw [ite_eq_right c6] at hok ⊢
  by_cases c7 : fieldM t 0 = lit 7
  · rw [ite_eq_left c7]; exact hresNZ _
  rw [ite_eq_right c7] at hok ⊢
  by_cases c8 : fieldM t 0 = lit 8
  · rw [ite_eq_left c8]; exact hresNZ _
  rw [ite_eq_right c8] at hok ⊢
  by_cases c9 : fieldM t 0 = lit 9
  · rw [ite_eq_left c9]; exact hresNZ _
  rw [ite_eq_right c9] at hok ⊢
  by_cases c10 : fieldM t 0 = lit 10
  · rw [ite_eq_left c10]; exact hresNZ _
  rw [ite_eq_right c10] at hok ⊢
  by_cases c11 : fieldM t 0 = lit 11
  · rw [ite_eq_left c11]; exact hresNZ _
  rw [ite_eq_right c11] at hok
  exact False.elim (zeroNeOne hok)

/-! ### 5. Single common `Provider.treePR → fromTree → Plan.reserve` wrapper -/

theorem treePR_hit_M {req rule : M} {i : Nat} {pr : PR 1}
    (htag : fieldM rule 0 = lit (23 + i))
    (hget : [Static.Provider.make0.out.pr, Static.Provider.make1.out.pr, Static.Provider.make2.out.pr,
             Static.Provider.make3.out.pr, Static.Provider.make4.out.pr, Static.Provider.make5.out.pr][i]? = some pr) :
    at1 Static.Provider.treePR (pairN req rule) = at1 pr (pairN req rule) := by
  unfold Static.Provider.treePR
  refine caseTag_hit ?_ hget
  unfold Static.Provider.flag
  rw [Calc_minus_M, Calc_atField_M, Rep_second_M, Rep_ofInput_M, Calc_K_M, sndPair, htag]
  have hsub : (lit (23 + i) : M) ⊖ₚ lit 23 = lit i := by
    rw [lit_add]; exact cancelLeft (lit 23) (lit i)
  exact hsub

/-- Exact arbitrary-PRA-model evaluation of `Provider.leafPR` (`treePR → fromTree → Plan.reserve`):
every provider `make0..make5` stops at proving `ProviderSound` (`treeCheckM ... target = O`)! -/
theorem leafPR_M (addr : M) :
    let pf := Aperture.PRA.F addr
    let ctx := Aperture.PRA.F (G addr)
    let scope := G (G addr)
    let target := at1 Static.Occurrence.target.out.pr addr
    at1 Static.Provider.leafPR addr =
      planReserveM (fromTreeM (at1 Static.Provider.treePR (pairN (reqM scope ctx target) pf)) target) := by
  intro pf ctx scope target
  have hpr : Static.Provider.leafPR =
      consCode (constant 7) (consCode
        (one fromTreePR
          (pair (one Static.Provider.treePR
            (pair (pair (one Static.Occurrence.inputWord.second.second.out.pr (.proj 0))
                        (pair (one Static.Occurrence.inputWord.second.first.out.pr (.proj 0))
                              (one Static.Occurrence.target.out.pr (.proj 0))))
                  (one Static.Occurrence.inputWord.first.out.pr (.proj 0))))
            (one Static.Occurrence.target.out.pr (.proj 0))))
        (constant 0)) := rfl
  rw [hpr]
  unfold at1
  have hp0 : push addr Fin.elim0 0 = addr := rfl
  simp only [consCodeE, constant_eval, oneE, pairE, Equations.proj, hp0, lit_zero]
  change planReserveM (fromTreeM (at1 Static.Provider.treePR
    (pairN (reqM (at1 Static.Occurrence.inputWord.second.second.out.pr addr)
                 (at1 Static.Occurrence.inputWord.second.first.out.pr addr) target)
           (at1 Static.Occurrence.inputWord.first.out.pr addr))) target) = _
  simp only [Static.Occurrence.inputWord, Rep.first, Rep.second, Rep.ofInput,
    StockSponsor.Static.input, at1, leftE, rightE, Equations.proj, hp0]
  rfl

/-! ### 6. Idempotence of `paintEM Z` & specialization of `plugM (ePM s n) Z a` -/

theorem paintEM_Z_idem {ρ : M} (hρ : closedRenM ρ = O) (e : M) :
    paintEM Z (paintEM ρ e) = paintEM ρ e := by
  let q : PR 2 := eqIf (two paintPR (two paintPR (.proj 0) (.proj 1)) .zero)
    (two paintPR (.proj 0) (.proj 1)) .zero (inc .zero)
  have hq : ∀ w : M, at2 q w ρ = Z ↔ paintEM Z (paintEM ρ w) = paintEM ρ w := by
    intro w; unfold at2 q
    have hp0 : push w (push ρ Fin.elim0) 0 = w := rfl
    have hp1 : push w (push ρ Fin.elim0) 1 = ρ := rfl
    by_cases h : paintEM Z (paintEM ρ w) = paintEM ρ w
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]; exact h),
        incE, Equations.zero]
      exact ⟨fun ez => False.elim (Equations.nz Z ez), fun he => False.elim (h he)⟩
  refine (hq e).mp (strong_induction q ρ (fun w ih => ?_) e)
  rw [hq, paintEM_rec ρ w]
  by_cases c0 : fieldM w 0 = lit 0
  · rw [ite_eq_left c0]; exact paintEM_wf_Z (closed_wf_renLookupM hρ _ _).1
  rw [ite_eq_right c0]
  have hnz : w ≠ Z := fun ez => c0 (by rw [ez, fieldM_Z, lit_zero])
  have ih1 := (hq _).mp (ih _ (fieldM_lt_any hnz 1))
  have ih2 := (hq _).mp (ih _ (fieldM_lt_any hnz 2))
  by_cases c3 : fieldM w 0 = lit 3
  · rw [ite_eq_left c3, paintEM_succ, ih1]
  rw [ite_eq_right c3]
  by_cases c4 : fieldM w 0 = lit 4
  · rw [ite_eq_left c4, paintEM_add, ih1, ih2]
  rw [ite_eq_right c4]
  by_cases c5 : fieldM w 0 = lit 5
  · rw [ite_eq_left c5, paintEM_mul, ih1, ih2]
  rw [ite_eq_right c5]
  by_cases c6 : fieldM w 0 = lit 6
  · rw [ite_eq_left c6, paintEM_abs, ih2]
  rw [ite_eq_right c6]
  by_cases c8 : fieldM w 0 = lit 8
  · rw [ite_eq_left c8, paintEM_eq, ih1, ih2]
  rw [ite_eq_right c8]
  by_cases c9 : fieldM w 0 = lit 9
  · rw [ite_eq_left c9, paintEM_ap, ih1, ih2]
  rw [ite_eq_right c9]
  by_cases c10 : fieldM w 0 = lit 10
  · rw [ite_eq_left c10, paintEM_neg, ih1]
  rw [ite_eq_right c10]
  by_cases c11 : fieldM w 0 = lit 11
  · rw [ite_eq_left c11, paintEM_conj, ih1, ih2]
  rw [ite_eq_right c11]
  by_cases c12 : fieldM w 0 = lit 12
  · rw [ite_eq_left c12, paintEM_all, ih2]
  rw [ite_eq_right c12]
  rw [paintEM_rec Z w, ite_eq_right c0, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
    ite_eq_right c6, ite_eq_right c8, ite_eq_right c9, ite_eq_right c10, ite_eq_right c11, ite_eq_right c12]

theorem paintBrM_Z_idem {ρ : M} (hρ : closedRenM ρ = O) (F : M) :
    paintBrM Z (paintBrM ρ F) = paintBrM ρ F := by
  let q : PR 2 := eqIf (two paintBrPR (two paintBrPR (.proj 0) (.proj 1)) .zero)
    (two paintBrPR (.proj 0) (.proj 1)) .zero (inc .zero)
  have hq : ∀ w : M, at2 q w ρ = Z ↔ paintBrM Z (paintBrM ρ w) = paintBrM ρ w := by
    intro w; unfold at2 q
    have hp0 : push w (push ρ Fin.elim0) 0 = w := rfl
    have hp1 : push w (push ρ Fin.elim0) 1 = ρ := rfl
    by_cases h : paintBrM Z (paintBrM ρ w) = paintBrM ρ w
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, twoE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]; exact h),
        Equations.zero]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, twoE, Equations.proj, Equations.proj, Equations.zero, hp0, hp1]; exact h),
        incE, Equations.zero]
      exact ⟨fun ez => False.elim (Equations.nz Z ez), fun he => False.elim (h he)⟩
  refine (hq F).mp (strong_induction q ρ (fun w ih => ?_) F)
  rw [hq]
  by_cases hz : w = Z
  · rw [hz, paintBrM_Z, paintBrM_Z]
  · have htl := tail_lt_of_ne_zero' hz
    rw [← cons_eta w hz, paintBrM_cons, paintBrM_cons, (hq _).mp (ih _ htl)]
    congr 1
    have hev : ∀ (r s : M), paintSignedM r s = consN (fieldM s 0) (consN (paintEM r (fieldM s 1)) Z) := by
      intro r s; unfold paintSignedM paintSignedPR at2
      have ha0 : push s (push r Fin.elim0) 0 = s := rfl
      have ha1 : push s (push r Fin.elim0) 1 = r := rfl
      rw [push_model, push_model, fieldE, twoE, fieldE, Equations.proj, Equations.proj, Equations.zero,
        ha0, ha1]; rfl
    rw [hev, hev, fieldM_cons_zero, fieldM_cons_succ, fieldM_cons_zero, paintEM_Z_idem hρ]

/-- Specializing `(s, n) ↦ t` on `plugM (ePM s n) d a` yields `plugM t d a` for ANY `a` with
`roofM a ≤ₚ n` and `paintEM Z (plugM (ePM s n) d a) = plugM (ePM s n) d a` (zero `wfEM a` needed!). -/
theorem paintEM_spec_plug {s n t d a : M} (hfr : roofM a ≤ₚ n)
    (hidem : paintEM Z (plugM (ePM s n) d a) = plugM (ePM s n) d a) :
    paintEM (consN (bindM s n t) Z) (plugM (ePM s n) d a) = plugM t d a := by
  let cfg := pairN (pairN s n) t
  let q : PR 2 :=
    let key := PR.proj 0
    let w := one Aperture.Code.first key
    let sn' := one Aperture.Code.first (.proj 1)
    let s' := one Aperture.Code.first sn'
    let n' := one Aperture.Code.second sn'
    let t' := one Aperture.Code.second (.proj 1)
    let p_sn := two plugPR key (pNode2 0 s' n')
    let p_t := two plugPR key t'
    let σ := pushPR (pNode3 22 s' n' t') .zero
    chooseZero (sub (one roofPR w) n')
      (chooseZero (eqIf (two paintPR p_sn .zero) p_sn (inc .zero) .zero) .zero
        (eqIf (two paintPR p_sn σ) p_t .zero (inc .zero)))
      .zero
  have hq : ∀ key : M, at2 q key cfg = Z ↔
      (roofM (Aperture.PRA.F key) ≤ₚ n →
        paintEM Z (plugM (ePM s n) (G key) (Aperture.PRA.F key)) = plugM (ePM s n) (G key) (Aperture.PRA.F key) →
        paintEM (consN (bindM s n t) Z) (plugM (ePM s n) (G key) (Aperture.PRA.F key)) =
          plugM t (G key) (Aperture.PRA.F key)) := by
    intro key; unfold at2 q
    have hp0 : push key (push cfg Fin.elim0) 0 = key := rfl
    have hp1 : push key (push cfg Fin.elim0) 1 = cfg := rfl
    have hpsn : eval (two plugPR (.proj 0)
        (pNode2 0 (one Aperture.Code.first (one Aperture.Code.first (.proj 1)))
                  (one Aperture.Code.second (one Aperture.Code.first (.proj 1)))))
        (push key (push cfg Fin.elim0)) = plugM (ePM s n) (G key) (Aperture.PRA.F key) := by
      simp only [twoE, pNode2E, oneE, fE, gE, Equations.proj, hp0, hp1, cfg, fstPair, sndPair]
      unfold plugM; rw [StockPairRaw.pair_eta]; rfl
    have hpt : eval (two plugPR (.proj 0) (one Aperture.Code.second (.proj 1)))
        (push key (push cfg Fin.elim0)) = plugM t (G key) (Aperture.PRA.F key) := by
      simp only [twoE, oneE, gE, Equations.proj, hp0, hp1, cfg, sndPair]
      unfold plugM; rw [StockPairRaw.pair_eta]
    have hσ : eval (pushPR (pNode3 22
        (one Aperture.Code.first (one Aperture.Code.first (.proj 1)))
        (one Aperture.Code.second (one Aperture.Code.first (.proj 1)))
        (one Aperture.Code.second (.proj 1))) .zero)
        (push key (push cfg Fin.elim0)) = consN (bindM s n t) Z := by
      simp only [push_model, pNode3E, oneE, fE, gE, Equations.proj, Equations.zero,
        hp1, cfg, fstPair, sndPair]; rfl
    dsimp only [cfg]
    rw [chooseE, subE, oneE, oneE, fE, oneE, gE, oneE, fE,
      Equations.proj, Equations.proj, Equations.zero, hp0, hp1, fstPair, sndPair]
    change cond (roofM (Aperture.PRA.F key) ⊖ₚ n) _ Z = Z ↔ _
    by_cases h1 : roofM (Aperture.PRA.F key) ≤ₚ n
    · rw [h1, condZ, chooseE]
      by_cases h2 : paintEM Z (plugM (ePM s n) (G key) (Aperture.PRA.F key)) =
          plugM (ePM s n) (G key) (Aperture.PRA.F key)
      · rw [eqIfSame _ _ _ _ _ (by rw [twoE, hpsn, Equations.zero]; exact h2), incE, Equations.zero, condS]
        by_cases h3 : paintEM (consN (bindM s n t) Z) (plugM (ePM s n) (G key) (Aperture.PRA.F key)) =
            plugM t (G key) (Aperture.PRA.F key)
        · rw [eqIfSame _ _ _ _ _ (by rw [twoE, hpsn, hσ, hpt]; exact h3), Equations.zero]
          exact ⟨fun _ _ _ => h3, fun _ => rfl⟩
        · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, hpsn, hσ, hpt]; exact h3), incE, Equations.zero]
          exact ⟨fun ez => False.elim (Equations.nz Z ez), fun f => False.elim (h3 (f h1 h2))⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, hpsn, Equations.zero]; exact h2), Equations.zero, condZ]
        exact ⟨fun _ _ hi => False.elim (h2 hi), fun _ => rfl⟩
    · rw [condNZ h1]; exact ⟨fun _ hr => False.elim (h1 hr), fun _ => rfl⟩
  have hall := strong_induction q cfg (fun key ih => by
    rw [hq]; intro hr hi
    let w := Aperture.PRA.F key; let dep := G key
    have hkey : key = pairN w dep := (StockPairRaw.pair_eta key).symm
    change roofM w ≤ₚ n at hr
    change paintEM Z (plugM (ePM s n) dep w) = plugM (ePM s n) dep w at hi
    change paintEM (consN (bindM s n t) Z) (plugM (ePM s n) dep w) = plugM t dep w
    rw [roofM_rec] at hr; rw [plugM_rec (ePM s n) dep w] at hi ⊢; rw [plugM_rec t dep w]
    by_cases c0 : fieldM w 0 = lit 0
    · rw [ite_eq_left c0] at hr
      simp only [c0] at hi ⊢; peel_tag at hi; peel_tag
      have hne : pairN s n ≠ pairN (fieldM w 1) (fieldM w 2) := fun heq => by
        have hn : n = fieldM w 2 := by have := congrArg G heq; rwa [sndPair, sndPair] at this
        rw [← hn] at hr; exact lt_not_le hr (leR n)
      rw [paintEM_rec Z w, c0] at hi; rw [paintEM_rec _ w, c0]; peel_tag at hi; peel_tag
      rw [renLookupM_cons, ite_eq_right hne, hi]
    rw [ite_eq_right c0] at hr
    by_cases c1 : fieldM w 0 = lit 1
    · simp only [c1, ite_true] at hi ⊢
      by_cases he : fieldM w 1 = dep
      · rw [ite_eq_left he, ite_eq_left he, paintEM_p, renLookupM_cons, ite_eq_left rfl]
      · rw [ite_eq_right he, ite_eq_right he, paintEM_rec, c1]; peel_tag
    simp only [ite_eq_right c1] at hi ⊢
    have hsub : ∀ (k : Nat), 2 ≤ k → fieldM w 0 = lit k →
        (roofM (fieldM w 1) ≤ₚ n → paintEM Z (plugM (ePM s n) dep (fieldM w 1)) = plugM (ePM s n) dep (fieldM w 1) →
          paintEM (consN (bindM s n t) Z) (plugM (ePM s n) dep (fieldM w 1)) = plugM t dep (fieldM w 1)) ∧
        (roofM (fieldM w 2) ≤ₚ n → paintEM Z (plugM (ePM s n) dep (fieldM w 2)) = plugM (ePM s n) dep (fieldM w 2) →
          paintEM (consN (bindM s n t) Z) (plugM (ePM s n) dep (fieldM w 2)) = plugM t dep (fieldM w 2)) ∧
        (roofM (fieldM w 2) ≤ₚ n → paintEM Z (plugM (ePM s n) (S dep) (fieldM w 2)) = plugM (ePM s n) (S dep) (fieldM w 2) →
          paintEM (consN (bindM s n t) Z) (plugM (ePM s n) (S dep) (fieldM w 2)) = plugM t (S dep) (fieldM w 2)) := by
      intro k hk htk
      have hle2 : (lit 2 : M) ≤ₚ fieldM w 0 := by
        rw [htk]; clear htk
        induction hk with
        | refl => exact leR _
        | step _ ihk => rw [lit_succ]; exact leTrans ihk (leStep _)
      have ⟨hs1, hs2⟩ := fieldM_slack_M (w := w) hle2
      have hlt1 : pairN (fieldM w 1) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs1 (leZ O); rwa [addZ] at h
      have hlt2 : pairN (fieldM w 2) dep <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := Z) hs2 (leZ O); rwa [addZ] at h
      have hlt2s : pairN (fieldM w 2) (S dep) <ₚ key := by
        rw [hkey]; have h := combinedKey_M (d := dep) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
      · have r := (hq _).mp (ih _ hlt1); rw [fstPair, sndPair] at r; exact r a b
      · have r := (hq _).mp (ih _ hlt2); rw [fstPair, sndPair] at r; exact r a b
      · have r := (hq _).mp (ih _ hlt2s); rw [fstPair, sndPair] at r; exact r a b
    have hinj1 : ∀ (tg : Nat) (x y : M), node1M tg x = node1M tg y → x = y := fun _ _ _ h => by
      have := congrArg (fun u => fieldM u 1) h; rwa [fieldM_node1_1, fieldM_node1_1] at this
    have hinj2 : ∀ (tg : Nat) (x1 x2 y1 y2 : M), node2M tg x1 x2 = node2M tg y1 y2 → x1 = y1 ∧ x2 = y2 :=
      fun _ _ _ _ _ h =>
        ⟨by have := congrArg (fun u => fieldM u 1) h; rwa [fieldM_node2_1, fieldM_node2_1] at this,
         by have := congrArg (fun u => fieldM u 2) h; rwa [fieldM_node2_2, fieldM_node2_2] at this⟩
    by_cases c3 : fieldM w 0 = lit 3
    · simp only [ite_eq_left c3] at hr hi ⊢; rw [paintEM_succ] at hi ⊢
      rw [(hsub 3 (by decide) c3).1 hr (hinj1 3 _ _ hi)]
    simp only [ite_eq_right c3] at hr hi ⊢
    by_cases c4 : fieldM w 0 = lit 4
    · simp only [ite_eq_left c4] at hr hi ⊢; rw [paintEM_add] at hi ⊢
      obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; obtain ⟨i1, i2⟩ := hinj2 4 _ _ _ _ hi
      rw [(hsub 4 (by decide) c4).1 r1 i1, (hsub 4 (by decide) c4).2.1 r2 i2]
    simp only [ite_eq_right c4] at hr hi ⊢
    by_cases c5 : fieldM w 0 = lit 5
    · simp only [ite_eq_left c5] at hr hi ⊢; rw [paintEM_mul] at hi ⊢
      obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; obtain ⟨i1, i2⟩ := hinj2 5 _ _ _ _ hi
      rw [(hsub 5 (by decide) c5).1 r1 i1, (hsub 5 (by decide) c5).2.1 r2 i2]
    simp only [ite_eq_right c5] at hr hi ⊢
    by_cases c6 : fieldM w 0 = lit 6
    · simp only [ite_eq_left c6] at hr hi ⊢; rw [paintEM_abs] at hi ⊢
      rw [(hsub 6 (by decide) c6).2.2 hr (hinj2 6 _ _ _ _ hi).2]
    simp only [ite_eq_right c6] at hr hi ⊢
    by_cases c8 : fieldM w 0 = lit 8
    · simp only [ite_eq_left c8] at hr hi ⊢; rw [paintEM_eq] at hi ⊢
      obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; obtain ⟨i1, i2⟩ := hinj2 8 _ _ _ _ hi
      rw [(hsub 8 (by decide) c8).1 r1 i1, (hsub 8 (by decide) c8).2.1 r2 i2]
    simp only [ite_eq_right c8] at hr hi ⊢
    by_cases c9 : fieldM w 0 = lit 9
    · simp only [ite_eq_left c9] at hr hi ⊢; rw [paintEM_ap] at hi ⊢
      obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; obtain ⟨i1, i2⟩ := hinj2 9 _ _ _ _ hi
      rw [(hsub 9 (by decide) c9).1 r1 i1, (hsub 9 (by decide) c9).2.1 r2 i2]
    simp only [ite_eq_right c9] at hr hi ⊢
    by_cases c10 : fieldM w 0 = lit 10
    · simp only [ite_eq_left c10] at hr hi ⊢; rw [paintEM_neg] at hi ⊢
      rw [(hsub 10 (by decide) c10).1 hr (hinj1 10 _ _ hi)]
    simp only [ite_eq_right c10] at hr hi ⊢
    by_cases c11 : fieldM w 0 = lit 11
    · simp only [ite_eq_left c11] at hr hi ⊢; rw [paintEM_conj] at hi ⊢
      obtain ⟨r1, r2⟩ := maxM_le_iff.mp hr; obtain ⟨i1, i2⟩ := hinj2 11 _ _ _ _ hi
      rw [(hsub 11 (by decide) c11).1 r1 i1, (hsub 11 (by decide) c11).2.1 r2 i2]
    simp only [ite_eq_right c11] at hr hi ⊢
    by_cases c12 : fieldM w 0 = lit 12
    · simp only [ite_eq_left c12] at hr hi ⊢; rw [paintEM_all] at hi ⊢
      rw [(hsub 12 (by decide) c12).2.2 hr (hinj2 12 _ _ _ _ hi).2]
    simp only [ite_eq_right c12] at hr hi ⊢
    rw [paintEM_rec, ite_eq_right c0, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
      ite_eq_right c6, ite_eq_right c8, ite_eq_right c9, ite_eq_right c10, ite_eq_right c11, ite_eq_right c12])
    (pairN a d)
  have r := (hq (pairN a d)).mp hall
  rw [fstPair, sndPair] at r
  exact r hfr hidem

/-! ### 7. Complete Tree-Backed `CodeBackend` Expansion Engine (`codeTreeM`, `codeTreeResM`) -/

/-- Delayed tree code `node3M 1 t F0 ρ` (`codePlan = fromTreeM t F0`, ignores `ρ`). -/
def codeTreeM (t F0 ρ : M) : M := node3M 1 t F0 ρ

/-- Reserve-wrapped delayed tree code `node3M 2 t F0 ρ` (`codePlan = planReserveM (fromTreeM t F0)`).
Matches `Provider.selectedPlan = Plan.reserve (fromTree t F0)` in one shared wrapper! -/
def codeTreeResM (t F0 ρ : M) : M := node3M 2 t F0 ρ

def treeCodePlanPR : PR 1 :=
  let c := PR.proj 0
  let p := one fromTreePR (pair (field c 1) (field c 2))
  matchTag c 1 p (matchTag c 2 (pNode1 7 p) .zero)

def treeCodeOkPR : PR 2 :=
  let c := PR.proj 0
  let F := PR.proj 1
  let t := field c 1
  let F0 := field c 2
  let ρ := field c 3
  let ok := pAnd (two treeCheckPR t F0) (pAnd (one closedRenPR ρ) (pEq (two paintBrPR F0 ρ) F))
  matchTag c 1 (pAnd (pEq c (pNode3 1 t F0 ρ)) ok)
    (matchTag c 2 (pAnd (pEq c (pNode3 2 t F0 ρ)) ok) .zero)

def treeCodeSpecPR : PR 2 :=
  let c := PR.proj 0
  let sn := one Aperture.Code.first (.proj 1)
  let s := one Aperture.Code.first sn
  let n := one Aperture.Code.second sn
  let t' := one Aperture.Code.second (.proj 1)
  let σ := pushPR (pNode3 22 s n t') .zero
  let ρ' := two compRenPR σ (field c 3)
  matchTag c 1 (pNode3 1 (field c 1) (field c 2) ρ')
    (matchTag c 2 (pNode3 2 (field c 1) (field c 2) ρ') c)

def treeCodeExpandPR : PR 2 :=
  let c := PR.proj 0
  let F := PR.proj 1
  let t := field c 1
  let F0 := field c 2
  let ρ := field c 3
  let f1 := field t 1
  let f2 := field t 2
  let f3 := field t 3
  let f4 := field t 4
  let pe := fun e => two paintPR e ρ
  let eLine := one lineEndsPR f1
  let insTree :=
    matchTag t 0 (pNode1 10 (two firstSlotPR (pNode1 17 (pNode0 7)) F0))
      (matchTag t 1
        (pNode3 11 (two firstSlotPR (pNode1 17 (pNode2 9 f1 f2)) F0)
          (two firstSlotPR (pNode1 18 (pNode2 9 f1 f2)) F0) (pe (pNode2 9 f1 f2)))
      (matchTag t 2
        (pNode2 12 (two firstSlotPR (pNode1 18 (pNode2 8 (one Aperture.Code.first eLine) (one Aperture.Code.second eLine))) F0)
          (two paintLinePR (two annotateLinePR f1 F0) ρ))
      (matchTag t 3
        (pNode2 13 (pe f1) (two paintLinePR (two annotateLinePR f2 F0) ρ))
      (matchTag t 4
        (pNode3 5 (two firstSlotPR (pNode1 17 (pNode1 10 f1)) F0) (pe f1)
          (pNode3 1 f2 (pushPR (pNode1 18 f1) F0) ρ))
      (matchTag t 5
        (pNode3 6 (two firstSlotPR (pNode1 18 (pNode1 10 f1)) F0) (pe f1)
          (pNode3 1 f2 (pushPR (pNode1 17 f1) F0) ρ))
      (matchTag t 6
        (pNode4 2 (two firstSlotPR (pNode1 17 (pNode2 11 f1 f2)) F0) (pe f1) (pe f2)
          (pNode3 1 f3 (pushPR (pNode1 17 f1) (pushPR (pNode1 17 f2) F0)) ρ))
      (matchTag t 7
        (pNode5 3 (two firstSlotPR (pNode1 18 (pNode2 11 f1 f2)) F0) (pe f1) (pe f2)
          (pNode3 1 f3 (pushPR (pNode1 18 f1) F0) ρ)
          (pNode3 1 f4 (pushPR (pNode1 18 f2) F0) ρ))
      (matchTag t 8
        (pNode5 7 (two firstSlotPR (pNode1 17 (pNode2 12 f1 f2)) F0) f1 (pe f2) (pe f3)
          (pNode3 1 f4 (pushPR (pNode1 17 (two plugPR (pair f2 .zero) f3)) F0) ρ))
      (matchTag t 9
        (let a' := pe f2
         let m := big (one roofPR a') (one brRoofPR F)
         let ρ' := pushPR (pNode3 22 f1 f3 (pNode2 0 f1 m)) ρ
         pNode5 4 (two firstSlotPR (pNode1 18 (pNode2 12 f1 f2)) F0) f1 a' m
           (pNode3 1 f4 (pushPR (pNode1 18 (two plugPR (pair f2 .zero) (pNode2 0 f1 f3))) F0) ρ'))
      (matchTag t 10
        (pNode5 8 (two firstSlotPR (pNode1 17 (pNode2 9 (pNode2 6 f1 f2) f3)) F0) f1 (pe f2) (pe f3)
          (pNode3 1 f4 (pushPR (pNode1 17 (two plugPR (pair f2 .zero) f3)) F0) ρ))
      (matchTag t 11
        (pNode5 9 (two firstSlotPR (pNode1 18 (pNode2 9 (pNode2 6 f1 f2) f3)) F0) f1 (pe f2) (pe f3)
          (pNode3 1 f4 (pushPR (pNode1 18 (two plugPR (pair f2 .zero) f3)) F0) ρ))
        .zero)))))))))))
  matchTag c 1 insTree (matchTag c 2 (pNode1 14 (pNode3 1 t F0 ρ)) .zero)

theorem treeCodePlan_tree (t F0 ρ : M) : at1 treeCodePlanPR (codeTreeM t F0 ρ) = fromTreeM t F0 := by
  unfold at1 treeCodePlanPR codeTreeM
  have hp0 : push (node3M 1 t F0 ρ) Fin.elim0 0 = node3M 1 t F0 ρ := rfl
  simp only [pMatchIte, oneE, pairE, fieldE, Equations.proj, hp0, fieldM_node3_0, fieldM_node3_1,
    fieldM_node3_2]; peel_tag; rfl

theorem treeCodePlan_res (t F0 ρ : M) :
    at1 treeCodePlanPR (codeTreeResM t F0 ρ) = planReserveM (fromTreeM t F0) := by
  unfold at1 treeCodePlanPR codeTreeResM
  have hp0 : push (node3M 2 t F0 ρ) Fin.elim0 0 = node3M 2 t F0 ρ := rfl
  simp only [pMatchIte, pNode1E, oneE, pairE, fieldE, Equations.proj, hp0, fieldM_node3_0,
    fieldM_node3_1, fieldM_node3_2]; peel_tag; rfl

theorem treeCodeOk_iff (c F : M) :
    at2 treeCodeOkPR c F = O ↔
      (∃ t F0 ρ : M, (c = codeTreeM t F0 ρ ∨ c = codeTreeResM t F0 ρ) ∧
        treeCheckM t F0 = O ∧ closedRenM ρ = O ∧ paintBrM ρ F0 = F) := by
  unfold at2 treeCodeOkPR
  have hp0 : push c (push F Fin.elim0) 0 = c := rfl
  have hp1 : push c (push F Fin.elim0) 1 = F := rfl
  simp only [pMatchIte, pAndE, pEqE, pNode3E, twoE, oneE, fieldE, Equations.proj, Equations.zero, hp0, hp1]
  constructor
  · intro h
    by_cases c1 : fieldM c 0 = lit 1
    · rw [ite_eq_left c1] at h; simp only [ite_one_iff] at h
      exact ⟨fieldM c 1, fieldM c 2, fieldM c 3, .inl h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    rw [ite_eq_right c1] at h
    by_cases c2 : fieldM c 0 = lit 2
    · rw [ite_eq_left c2] at h; simp only [ite_one_iff] at h
      exact ⟨fieldM c 1, fieldM c 2, fieldM c 3, .inr h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    rw [ite_eq_right c2] at h; exact False.elim (zeroNeOne h)
  · rintro ⟨t, F0, ρ, rfl | rfl, ht, hρ, hF⟩
    · simp only [codeTreeM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
      exact ite_one_iff.mpr ⟨ite_true O Z, ite_one_iff.mpr ⟨ht, ite_one_iff.mpr ⟨hρ, ite_eq_left hF⟩⟩⟩
    · simp only [codeTreeResM, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag
      exact ite_one_iff.mpr ⟨ite_true O Z, ite_one_iff.mpr ⟨ht, ite_one_iff.mpr ⟨hρ, ite_eq_left hF⟩⟩⟩

theorem treeCodeSpec_tree (t F0 ρ s n t' : M) :
    at2 treeCodeSpecPR (codeTreeM t F0 ρ) (pairN (pairN s n) t') =
      codeTreeM t F0 (compRenM (consN (bindM s n t') Z) ρ) := by
  unfold at2 treeCodeSpecPR codeTreeM
  have hp0 : push (node3M 1 t F0 ρ) (push (pairN (pairN s n) t') Fin.elim0) 0 = node3M 1 t F0 ρ := rfl
  have hp1 : push (node3M 1 t F0 ρ) (push (pairN (pairN s n) t') Fin.elim0) 1 = pairN (pairN s n) t' := rfl
  simp only [pMatchIte, pNode3E, twoE, push_model, oneE, fE, gE, fieldE, Equations.proj,
    Equations.zero, hp0, hp1, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3,
    fstPair, sndPair]; peel_tag; rfl

theorem treeCodeSpec_res (t F0 ρ s n t' : M) :
    at2 treeCodeSpecPR (codeTreeResM t F0 ρ) (pairN (pairN s n) t') =
      codeTreeResM t F0 (compRenM (consN (bindM s n t') Z) ρ) := by
  unfold at2 treeCodeSpecPR codeTreeResM
  have hp0 : push (node3M 2 t F0 ρ) (push (pairN (pairN s n) t') Fin.elim0) 0 = node3M 2 t F0 ρ := rfl
  have hp1 : push (node3M 2 t F0 ρ) (push (pairN (pairN s n) t') Fin.elim0) 1 = pairN (pairN s n) t' := rfl
  simp only [pMatchIte, pNode3E, twoE, push_model, oneE, fE, gE, fieldE, Equations.proj,
    Equations.zero, hp0, hp1, fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3,
    fstPair, sndPair]; peel_tag; rfl

/-- Law 1 (`plan_nz`) for every tree-backed delayed code. -/
theorem tree_plan_nz {c F : M} (hok : at2 treeCodeOkPR c F = O) : at1 treeCodePlanPR c ≠ Z := by
  obtain ⟨t, F0, ρ, rfl | rfl, ht, _, _⟩ := (treeCodeOk_iff c F).mp hok
  · rw [treeCodePlan_tree]; exact fromTreeM_ne_zero ht
  · rw [treeCodePlan_res]; exact Equations.nz _

/-- Law 2 (`spec_plan`) for every tree-backed delayed code (`codePlan` ignores `ρ`!). -/
theorem tree_spec_plan {c s n a F t : M}
    (hok : at2 treeCodeOkPR c (consN (sNegM (plugM (ePM s n) Z a)) F) = O) :
    at1 treeCodePlanPR (at2 treeCodeSpecPR c (pairN (pairN s n) t)) = at1 treeCodePlanPR c := by
  obtain ⟨tr, F0, ρ, rfl | rfl, _, _, _⟩ := (treeCodeOk_iff c _).mp hok
  · rw [treeCodeSpec_tree, treeCodePlan_tree, treeCodePlan_tree]
  · rw [treeCodeSpec_res, treeCodePlan_res, treeCodePlan_res]

/-- Law 3 (`spec_ok`) for every tree-backed delayed code. -/
theorem tree_spec_ok {c s n a F t : M}
    (hfr : at2 freshOkPR (pairN s n) (pairN a F) = O)
    (htm : at2 termOkPR s t = O)
    (hok : at2 treeCodeOkPR c (consN (sNegM (plugM (ePM s n) Z a)) F) = O) :
    at2 treeCodeOkPR (at2 treeCodeSpecPR c (pairN (pairN s n) t))
      (consN (sNegM (plugM t Z a)) F) = O := by
  obtain ⟨hafr, hFfr⟩ := (freshOkM_iff s n a F).mp hfr
  obtain ⟨hwt, hct⟩ := (termOkM_iff s t).mp htm
  obtain ⟨tr, F0, ρ, hc, htr, hρ, hpaint⟩ := (treeCodeOk_iff c _).mp hok
  let σ : M := consN (bindM s n t) Z
  have hσ : closedRenM σ = O := (closedRenM_cons s n t Z).mpr ⟨hwt, hct, closedRenM_Z⟩
  have hidemBr : paintBrM Z (consN (sNegM (plugM (ePM s n) Z a)) F) =
      consN (sNegM (plugM (ePM s n) Z a)) F := by
    rw [← hpaint]; exact paintBrM_Z_idem hρ F0
  rw [paintBrM_cons, paintSignedM_neg] at hidemBr
  have hidemA : paintEM Z (plugM (ePM s n) Z a) = plugM (ePM s n) Z a := by
    have h1 := congrArg (fun u => fieldM (Aperture.PRA.head u) 1) hidemBr
    simp only [headCons, sNegM, fieldM_node1_1] at h1; exact h1
  have hidemF : paintBrM Z F = F := by
    have h2 := congrArg Aperture.PRA.tail hidemBr
    simpa only [tailCons] using h2
  have hpaint' : paintBrM (compRenM σ ρ) F0 = consN (sNegM (plugM t Z a)) F := by
    rw [paintBrM_compRenM, hpaint, paintBrM_cons, paintSignedM_neg,
      paintEM_spec_plug hafr hidemA, paintBrM_extend_fresh hFfr, hidemF]
  rw [treeCodeOk_iff]
  rcases hc with rfl | rfl
  · exact ⟨tr, F0, compRenM σ ρ, .inl (treeCodeSpec_tree tr F0 ρ s n t), htr,
      closedRenM_compRenM hσ hρ, hpaint'⟩
  · exact ⟨tr, F0, compRenM σ ρ, .inr (treeCodeSpec_res tr F0 ρ s n t), htr,
      closedRenM_compRenM hσ hρ, hpaint'⟩

/-- Law 4 (`expand_sound`) for EVERY tree-backed delayed code (`codeTreeM` and `codeTreeResM`).
Covers all 12 `Tree` constructors + `Plan.reserve` ONCE for all six providers! -/
theorem tree_expand_sound {c F : M} (hok : at2 treeCodeOkPR c F = O) :
    let ins := at2 treeCodeExpandPR c F
    let tag := fieldM ins 0
    let p := at1 treeCodePlanPR c
    (tag = lit 2 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3; let c' := fieldM ins 4
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eConjM a b) ∧
      at2 treeCodeOkPR c' (consN (sPosM a) (consN (sPosM b) F)) = O ∧
      p = splitAtM i (at1 treeCodePlanPR c')) ∨
    (tag = lit 3 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3
      let cL := fieldM ins 4; let cR := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eConjM a b) ∧
      at2 treeCodeOkPR cL (consN (sNegM a) F) = O ∧ at2 treeCodeOkPR cR (consN (sNegM b) F) = O ∧
      p = offerM i (at1 treeCodePlanPR cL) (at1 treeCodePlanPR cR)) ∨
    (tag = lit 4 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let n := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eAllM s a) ∧
      at2 freshOkPR (pairN s n) (pairN a F) = O ∧
      at2 treeCodeOkPR c' (consN (sNegM (plugM (ePM s n) Z a)) F) = O ∧
      p = familyM i (at1 treeCodePlanPR c')) ∨
    (tag = lit 5 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eNegM a) ∧
      at2 treeCodeOkPR c' (consN (sNegM a) F) = O ∧
      p = extendM i denyOutM (at1 treeCodePlanPR c')) ∨
    (tag = lit 6 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eNegM a) ∧
      at2 treeCodeOkPR c' (consN (sPosM a) F) = O ∧
      p = extendM i affirmOutM (at1 treeCodePlanPR c')) ∨
    (tag = lit 7 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eAllM s a) ∧
      at2 termOkPR s t = O ∧
      at2 treeCodeOkPR c' (consN (sPosM (plugM t Z a)) F) = O ∧
      p = extendM i selectBodyM (at1 treeCodePlanPR c')) ∨
    (tag = lit 8 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eApM (eAbsM s a) t) ∧
      at2 treeCodeOkPR c' (consN (sPosM (plugM t Z a)) F) = O ∧
      p = aliasAtM i (at1 treeCodePlanPR c')) ∨
    (tag = lit 9 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eApM (eAbsM s a) t) ∧
      at2 treeCodeOkPR c' (consN (sNegM (plugM t Z a)) F) = O ∧
      p = aliasAtM i (at1 treeCodePlanPR c')) ∨
    (tag = lit 10 ∧
      let i := fieldM ins 1
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM eBotM ∧ p = haltAtM i) ∨
    (tag = lit 11 ∧
      let i := fieldM ins 1; let j := fieldM ins 2; let a := fieldM ins 3
      i <ₚ at1 lenPR F ∧ j <ₚ at1 lenPR F ∧
      valAtM i F = sPosM a ∧ valAtM j F = sNegM a ∧ p = linkM i j) ∨
    (tag = lit 12 ∧
      let i := fieldM ins 1; let d := fieldM ins 2
      i <ₚ at1 lenPR F ∧ iLineCheckM d F = O ∧
      valAtM i F = sNegM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d))) ∧
      p = chargeLineM (iLineSlotsM d) (argOneM useLineM (argSlotM i))) ∨
    (tag = lit 13 ∧
      let x := fieldM ins 1; let d := fieldM ins 2
      iLineCheckM d F = O ∧ lineEndsM d = pairN (eSuccM x) eZeroM ∧
      p = chargeLineM (iLineSlotsM d) (argOneM planStopM argUnitM)) ∨
    (tag = lit 14 ∧
      let c' := fieldM ins 1
      at2 treeCodeOkPR c' F = O ∧ p = planReserveM (at1 treeCodePlanPR c')) := by
  obtain ⟨t, F0, ρ, hc, ht, hρ, hpaint⟩ := (treeCodeOk_iff c F).mp hok
  rcases hc with rfl | rfl
  · -- `codeTreeM t F0 ρ`
    have hplan : at1 treeCodePlanPR (codeTreeM t F0 ρ) = fromTreeM t F0 := treeCodePlan_tree t F0 ρ
    have hexp : at2 treeCodeExpandPR (codeTreeM t F0 ρ) F =
        let f1 := fieldM t 1; let f2 := fieldM t 2; let f3 := fieldM t 3; let f4 := fieldM t 4
        let eLine := lineEndsM f1
        if fieldM t 0 = lit 0 then node1M 10 (firstSlotM (sPosM eBotM) F0)
        else if fieldM t 0 = lit 1 then
          node3M 11 (firstSlotM (sPosM (eApM f1 f2)) F0) (firstSlotM (sNegM (eApM f1 f2)) F0)
            (paintEM ρ (eApM f1 f2))
        else if fieldM t 0 = lit 2 then
          node2M 12 (firstSlotM (sNegM (eEqM (Aperture.PRA.F eLine) (G eLine))) F0)
            (paintLineM ρ (annotateLineM f1 F0))
        else if fieldM t 0 = lit 3 then
          node2M 13 (paintEM ρ f1) (paintLineM ρ (annotateLineM f2 F0))
        else if fieldM t 0 = lit 4 then
          node3M 5 (firstSlotM (sPosM (eNegM f1)) F0) (paintEM ρ f1)
            (codeTreeM f2 (consN (sNegM f1) F0) ρ)
        else if fieldM t 0 = lit 5 then
          node3M 6 (firstSlotM (sNegM (eNegM f1)) F0) (paintEM ρ f1)
            (codeTreeM f2 (consN (sPosM f1) F0) ρ)
        else if fieldM t 0 = lit 6 then
          node4M 2 (firstSlotM (sPosM (eConjM f1 f2)) F0) (paintEM ρ f1) (paintEM ρ f2)
            (codeTreeM f3 (consN (sPosM f1) (consN (sPosM f2) F0)) ρ)
        else if fieldM t 0 = lit 7 then
          node5M 3 (firstSlotM (sNegM (eConjM f1 f2)) F0) (paintEM ρ f1) (paintEM ρ f2)
            (codeTreeM f3 (consN (sNegM f1) F0) ρ) (codeTreeM f4 (consN (sNegM f2) F0) ρ)
        else if fieldM t 0 = lit 8 then
          node5M 7 (firstSlotM (sPosM (eAllM f1 f2)) F0) f1 (paintEM ρ f2) (paintEM ρ f3)
            (codeTreeM f4 (consN (sPosM (plugM f3 Z f2)) F0) ρ)
        else if fieldM t 0 = lit 9 then
          let a' := paintEM ρ f2
          let m := maxM (roofM a') (brRoofM F)
          let ρ' := consN (bindM f1 f3 (ePM f1 m)) ρ
          node5M 4 (firstSlotM (sNegM (eAllM f1 f2)) F0) f1 a' m
            (codeTreeM f4 (consN (sNegM (plugM (ePM f1 f3) Z f2)) F0) ρ')
        else if fieldM t 0 = lit 10 then
          node5M 8 (firstSlotM (sPosM (eApM (eAbsM f1 f2) f3)) F0) f1 (paintEM ρ f2) (paintEM ρ f3)
            (codeTreeM f4 (consN (sPosM (plugM f3 Z f2)) F0) ρ)
        else if fieldM t 0 = lit 11 then
          node5M 9 (firstSlotM (sNegM (eApM (eAbsM f1 f2) f3)) F0) f1 (paintEM ρ f2) (paintEM ρ f3)
            (codeTreeM f4 (consN (sNegM (plugM f3 Z f2)) F0) ρ)
        else Z := by
      unfold at2 treeCodeExpandPR codeTreeM
      have hp0 : push (node3M 1 t F0 ρ) (push F Fin.elim0) 0 = node3M 1 t F0 ρ := rfl
      have hp1 : push (node3M 1 t F0 ρ) (push F Fin.elim0) 1 = F := rfl
      simp only [pMatchIte, pNode5E, pNode4E, pNode3E, pNode2E, pNode1E, pNode0E, push_model,
        pairE, twoE, oneE, fE, gE, bigE, fieldE, Equations.proj, Equations.zero, hp0, hp1,
        fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag; rfl
    have hhit : ∀ {s : M}, memM s F0 = O →
        firstSlotM s F0 <ₚ at1 lenPR F ∧ valAtM (firstSlotM s F0) F = paintSignedM ρ s := by
      intro s hm
      obtain ⟨hlt, hv⟩ := firstSlot_hit hm
      rw [← hpaint, paintBrM_len, valAtM_paintBrM ρ hlt, hv]
      exact ⟨hlt, rfl⟩
    dsimp only; rw [hexp, hplan, fromTreeM_rec]
    rw [treeCheckM_rec] at ht
    by_cases c0 : fieldM t 0 = lit 0
    · simp only [ite_eq_left c0] at ht ⊢
      obtain ⟨hlt, hv⟩ := hhit ht
      rw [paintSignedM_pos, paintEM_bot] at hv
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨fieldM_node1_0 .., by rw [fieldM_node1_1]; exact hlt, by rw [fieldM_node1_1]; exact hv,
         by rw [fieldM_node1_1]⟩))))))))
    simp only [ite_eq_right c0] at ht ⊢
    by_cases c1 : fieldM t 0 = lit 1
    · simp only [ite_eq_left c1] at ht ⊢
      obtain ⟨hpos, hneg⟩ := ite_one_iff.mp ht
      obtain ⟨hlt1, hv1⟩ := hhit hpos; obtain ⟨hlt2, hv2⟩ := hhit hneg
      rw [paintSignedM_pos] at hv1; rw [paintSignedM_neg] at hv2
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨fieldM_node3_0 .., by rw [fieldM_node3_1]; exact hlt1, by rw [fieldM_node3_2]; exact hlt2,
         by rw [fieldM_node3_1, fieldM_node3_3]; exact hv1,
         by rw [fieldM_node3_2, fieldM_node3_3]; exact hv2,
         by rw [fieldM_node3_1, fieldM_node3_2]⟩)))))))))
    simp only [ite_eq_right c1] at ht ⊢
    by_cases c2 : fieldM t 0 = lit 2
    · simp only [ite_eq_left c2] at ht ⊢
      obtain ⟨hdl, hmem⟩ := ite_one_iff.mp ht
      obtain ⟨hlt, hv⟩ := hhit hmem
      obtain ⟨hc', hs', he'⟩ := annotateLineM_paint_sound ρ hdl
      rw [paintSignedM_neg, paintEM_eq] at hv
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨fieldM_node2_0 .., by rw [fieldM_node2_1]; exact hlt, by rw [fieldM_node2_2, ← hpaint]; exact hc', ?_, ?_⟩))))))))))
      · rw [fieldM_node2_1, fieldM_node2_2, he', fstPair, sndPair]; exact hv
      · rw [fieldM_node2_1, fieldM_node2_2, hs']
    simp only [ite_eq_right c2] at ht ⊢
    by_cases c3 : fieldM t 0 = lit 3
    · simp only [ite_eq_left c3] at ht ⊢
      obtain ⟨hdl, hend⟩ := ite_one_iff.mp ht; have hend' := ite_one_iff.mp hend
      obtain ⟨hc', hs', he'⟩ := annotateLineM_paint_sound ρ hdl
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨fieldM_node2_0 .., by rw [fieldM_node2_2, ← hpaint]; exact hc', ?_, ?_⟩)))))))))))
      · rw [fieldM_node2_1, fieldM_node2_2, he', hend', fstPair, sndPair, paintEM_succ, paintEM_zero]
      · rw [fieldM_node2_2, hs']
    simp only [ite_eq_right c3] at ht ⊢
    by_cases c4 : fieldM t 0 = lit 4
    · simp only [ite_eq_left c4] at ht ⊢
      have hnzM : memM (sPosM (eNegM (fieldM t 1))) F0 ≠ Z := fun ez => by
        rw [ite_eq_left ez] at ht; exact zeroNeOne ht
      rw [ite_eq_right hnzM] at ht
      obtain ⟨hlt, hv⟩ := hhit (memM_of_ne_zero hnzM)
      rw [paintSignedM_pos, paintEM_neg] at hv
      refine .inr (.inr (.inr (.inl ⟨fieldM_node3_0 .., by rw [fieldM_node3_1]; exact hlt,
        by rw [fieldM_node3_1, fieldM_node3_2]; exact hv, ?_, ?_⟩)))
      · rw [fieldM_node3_2, fieldM_node3_3, treeCodeOk_iff]
        exact ⟨_, _, ρ, .inl rfl, ht, hρ, by rw [paintBrM_cons, paintSignedM_neg, hpaint]⟩
      · rw [fieldM_node3_1, fieldM_node3_3, treeCodePlan_tree]
    simp only [ite_eq_right c4] at ht ⊢
    by_cases c5 : fieldM t 0 = lit 5
    · simp only [ite_eq_left c5] at ht ⊢
      have hnzM : memM (sNegM (eNegM (fieldM t 1))) F0 ≠ Z := fun ez => by
        rw [ite_eq_left ez] at ht; exact zeroNeOne ht
      rw [ite_eq_right hnzM] at ht
      obtain ⟨hlt, hv⟩ := hhit (memM_of_ne_zero hnzM)
      rw [paintSignedM_neg, paintEM_neg] at hv
      refine .inr (.inr (.inr (.inr (.inl ⟨fieldM_node3_0 .., by rw [fieldM_node3_1]; exact hlt,
        by rw [fieldM_node3_1, fieldM_node3_2]; exact hv, ?_, ?_⟩))))
      · rw [fieldM_node3_2, fieldM_node3_3, treeCodeOk_iff]
        exact ⟨_, _, ρ, .inl rfl, ht, hρ, by rw [paintBrM_cons, paintSignedM_pos, hpaint]⟩
      · rw [fieldM_node3_1, fieldM_node3_3, treeCodePlan_tree]
    simp only [ite_eq_right c5] at ht ⊢
    by_cases c6 : fieldM t 0 = lit 6
    · simp only [ite_eq_left c6] at ht ⊢
      have hnzM : memM (sPosM (eConjM (fieldM t 1) (fieldM t 2))) F0 ≠ Z := fun ez => by
        rw [ite_eq_left ez] at ht; exact zeroNeOne ht
      rw [ite_eq_right hnzM] at ht
      obtain ⟨hlt, hv⟩ := hhit (memM_of_ne_zero hnzM)
      rw [paintSignedM_pos, paintEM_conj] at hv
      refine .inl ⟨fieldM_node4_0 .., by rw [fieldM_node4_1]; exact hlt,
        by rw [fieldM_node4_1, fieldM_node4_2, fieldM_node4_3]; exact hv, ?_, ?_⟩
      · rw [fieldM_node4_2, fieldM_node4_3, fieldM_node4_4, treeCodeOk_iff]
        exact ⟨_, _, ρ, .inl rfl, ht, hρ, by rw [paintBrM_cons, paintBrM_cons, paintSignedM_pos, paintSignedM_pos, hpaint]⟩
      · rw [fieldM_node4_1, fieldM_node4_4, treeCodePlan_tree]
    simp only [ite_eq_right c6] at ht ⊢
    by_cases c7 : fieldM t 0 = lit 7
    · simp only [ite_eq_left c7] at ht ⊢
      have hnzM : memM (sNegM (eConjM (fieldM t 1) (fieldM t 2))) F0 ≠ Z := fun ez => by
        rw [ite_eq_left ez] at ht; exact zeroNeOne ht
      rw [ite_eq_right hnzM] at ht
      have hL : treeCheckM (fieldM t 3) (consN (sNegM (fieldM t 1)) F0) = O :=
        Classical.byContradiction fun hne => by rw [ite_eq_right hne] at ht; exact zeroNeOne ht
      rw [ite_eq_left hL] at ht
      obtain ⟨hlt, hv⟩ := hhit (memM_of_ne_zero hnzM)
      rw [paintSignedM_neg, paintEM_conj] at hv
      refine .inr (.inl ⟨fieldM_node5_0 .., by rw [fieldM_node5_1]; exact hlt,
        by rw [fieldM_node5_1, fieldM_node5_2, fieldM_node5_3]; exact hv, ?_, ?_, ?_⟩)
      · rw [fieldM_node5_2, fieldM_node5_4, treeCodeOk_iff]
        exact ⟨_, _, ρ, .inl rfl, hL, hρ, by rw [paintBrM_cons, paintSignedM_neg, hpaint]⟩
      · rw [fieldM_node5_3, fieldM_node5_5, treeCodeOk_iff]
        exact ⟨_, _, ρ, .inl rfl, ht, hρ, by rw [paintBrM_cons, paintSignedM_neg, hpaint]⟩
      · rw [fieldM_node5_1, fieldM_node5_4, fieldM_node5_5, treeCodePlan_tree, treeCodePlan_tree]
    simp only [ite_eq_right c7] at ht ⊢
    by_cases c8 : fieldM t 0 = lit 8
    · simp only [ite_eq_left c8] at ht ⊢
      have hcond : memM (sPosM (eAllM (fieldM t 1) (fieldM t 2))) F0 = O ∧
          at2 termOkPR (fieldM t 1) (fieldM t 3) = O :=
        Classical.byContradiction fun hne => by rw [ite_eq_right hne, ite_eq_left rfl] at ht; exact zeroNeOne ht
      rw [ite_eq_left hcond, ite_eq_right oneNeZero] at ht
      obtain ⟨hlt, hv⟩ := hhit hcond.1
      rw [paintSignedM_pos, paintEM_all] at hv
      obtain ⟨hwt, hct⟩ := (termOkM_iff _ _).mp hcond.2
      obtain ⟨hwt', hct'⟩ := closed_wf_paintEM hρ hwt hct
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨fieldM_node5_0 .., by rw [fieldM_node5_1]; exact hlt,
        by rw [fieldM_node5_1, fieldM_node5_2, fieldM_node5_3]; exact hv,
        by rw [fieldM_node5_2, fieldM_node5_4]; exact (termOkM_iff _ _).mpr ⟨hwt', hct'⟩, ?_, ?_⟩)))))
      · rw [fieldM_node5_3, fieldM_node5_4, fieldM_node5_5, treeCodeOk_iff]
        exact ⟨_, _, ρ, .inl rfl, ht, hρ,
          by rw [paintBrM_cons, paintSignedM_pos, paintEM_plug hρ, hpaint]⟩
      · rw [fieldM_node5_1, fieldM_node5_5, treeCodePlan_tree]
    simp only [ite_eq_right c8] at ht ⊢
    by_cases c9 : fieldM t 0 = lit 9
    · simp only [ite_eq_left c9] at ht ⊢
      have hcond : memM (sNegM (eAllM (fieldM t 1) (fieldM t 2))) F0 = O ∧
          at2 freshOkPR (pairN (fieldM t 1) (fieldM t 3)) (pairN (fieldM t 2) F0) = O :=
        Classical.byContradiction fun hne => by rw [ite_eq_right hne, ite_eq_left rfl] at ht; exact zeroNeOne ht
      rw [ite_eq_left hcond, ite_eq_right oneNeZero] at ht
      obtain ⟨hlt, hv⟩ := hhit hcond.1
      rw [paintSignedM_neg, paintEM_all] at hv
      obtain ⟨hafr0, hFfr0⟩ := (freshOkM_iff _ _ _ _).mp hcond.2
      let a' := paintEM ρ (fieldM t 2)
      let m := maxM (roofM a') (brRoofM F)
      let ρ' := consN (bindM (fieldM t 1) (fieldM t 3) (ePM (fieldM t 1) m)) ρ
      have hρ' : closedRenM ρ' = O := (closedRenM_cons _ _ _ _).mpr
        ⟨by rw [wfEM_rec, ePM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]; peel_tag; exact ite_eq_left rfl,
         closedEM_p _ _ Z, hρ⟩
      refine .inr (.inr (.inl ⟨fieldM_node5_0 .., by rw [fieldM_node5_1]; exact hlt,
        by rw [fieldM_node5_1, fieldM_node5_2, fieldM_node5_3]; exact hv,
        by rw [fieldM_node5_2, fieldM_node5_3, fieldM_node5_4]; exact (freshOkM_iff _ _ _ _).mpr ⟨le_maxM_left _ _, le_maxM_right _ _⟩,
        ?_, ?_⟩))
      · rw [fieldM_node5_2, fieldM_node5_3, fieldM_node5_4, fieldM_node5_5, treeCodeOk_iff]
        refine ⟨_, _, ρ', .inl rfl, ht, hρ', ?_⟩
        rw [paintBrM_cons, paintSignedM_neg, paintEM_plug hρ', paintEM_p, renLookupM_cons,
          ite_eq_left rfl, paintEM_extend_fresh hafr0, paintBrM_extend_fresh hFfr0, hpaint]
      · rw [fieldM_node5_1, fieldM_node5_5, treeCodePlan_tree]
    simp only [ite_eq_right c9] at ht ⊢
    by_cases c10 : fieldM t 0 = lit 10
    · simp only [ite_eq_left c10] at ht ⊢
      have hnzM : memM (sPosM (eApM (eAbsM (fieldM t 1) (fieldM t 2)) (fieldM t 3))) F0 ≠ Z := fun ez => by
        rw [ite_eq_left ez] at ht; exact zeroNeOne ht
      rw [ite_eq_right hnzM] at ht
      obtain ⟨hlt, hv⟩ := hhit (memM_of_ne_zero hnzM)
      rw [paintSignedM_pos, paintEM_ap, paintEM_abs] at hv
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨fieldM_node5_0 .., by rw [fieldM_node5_1]; exact hlt,
        by rw [fieldM_node5_1, fieldM_node5_2, fieldM_node5_3, fieldM_node5_4]; exact hv, ?_, ?_⟩))))))
      · rw [fieldM_node5_3, fieldM_node5_4, fieldM_node5_5, treeCodeOk_iff]
        exact ⟨_, _, ρ, .inl rfl, ht, hρ,
          by rw [paintBrM_cons, paintSignedM_pos, paintEM_plug hρ, hpaint]⟩
      · rw [fieldM_node5_1, fieldM_node5_5, treeCodePlan_tree]
    simp only [ite_eq_right c10] at ht ⊢
    by_cases c11 : fieldM t 0 = lit 11
    · simp only [ite_eq_left c11] at ht ⊢
      have hnzM : memM (sNegM (eApM (eAbsM (fieldM t 1) (fieldM t 2)) (fieldM t 3))) F0 ≠ Z := fun ez => by
        rw [ite_eq_left ez] at ht; exact zeroNeOne ht
      rw [ite_eq_right hnzM] at ht
      obtain ⟨hlt, hv⟩ := hhit (memM_of_ne_zero hnzM)
      rw [paintSignedM_neg, paintEM_ap, paintEM_abs] at hv
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨fieldM_node5_0 .., by rw [fieldM_node5_1]; exact hlt,
        by rw [fieldM_node5_1, fieldM_node5_2, fieldM_node5_3, fieldM_node5_4]; exact hv, ?_, ?_⟩)))))))
      · rw [fieldM_node5_3, fieldM_node5_4, fieldM_node5_5, treeCodeOk_iff]
        exact ⟨_, _, ρ, .inl rfl, ht, hρ,
          by rw [paintBrM_cons, paintSignedM_neg, paintEM_plug hρ, hpaint]⟩
      · rw [fieldM_node5_1, fieldM_node5_5, treeCodePlan_tree]
    simp only [ite_eq_right c11] at ht; exact False.elim (zeroNeOne ht)
  · -- `codeTreeResM t F0 ρ` → tag 14 pointing directly to `codeTreeM t F0 ρ`!
    have hplan : at1 treeCodePlanPR (codeTreeResM t F0 ρ) = planReserveM (fromTreeM t F0) :=
      treeCodePlan_res t F0 ρ
    have hexp : at2 treeCodeExpandPR (codeTreeResM t F0 ρ) F = node1M 14 (codeTreeM t F0 ρ) := by
      unfold at2 treeCodeExpandPR codeTreeResM codeTreeM
      have hp0 : push (node3M 2 t F0 ρ) (push F Fin.elim0) 0 = node3M 2 t F0 ρ := rfl
      have hp1 : push (node3M 2 t F0 ρ) (push F Fin.elim0) 1 = F := rfl
      simp only [pMatchIte, pNode1E, pNode3E, fieldE, Equations.proj, hp0,
        fieldM_node3_0, fieldM_node3_1, fieldM_node3_2, fieldM_node3_3]; peel_tag; rfl
    dsimp only; rw [hexp, hplan]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨fieldM_node1_0 .., by
        rw [fieldM_node1_1, treeCodeOk_iff]; exact ⟨t, F0, ρ, .inl rfl, ht, hρ, hpaint⟩,
       by rw [fieldM_node1_1, treeCodePlan_tree]⟩)))))))))))

#print axioms close_rec_local_M
#print axioms foldLeft_rev_eq_foldr
#print axioms Rep_Static_firstSlot_M
#print axioms endsPR_M
#print axioms slotsPR_M
#print axioms Rep_Static_assembleLine_M
#print axioms annotateLineM_paint_sound
#print axioms colliding_hypotheses_regression
#print axioms fromTree_terminates
#print axioms fromTreeM_rec
#print axioms treePR_hit_M
#print axioms leafPR_M
#print axioms tree_plan_nz
#print axioms tree_spec_plan
#print axioms tree_spec_ok
#print axioms tree_expand_sound

end StockSponsor.PRA

