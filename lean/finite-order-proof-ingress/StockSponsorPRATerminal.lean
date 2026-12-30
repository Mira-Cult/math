import StockSponsorPRABillLaws
import StockIndexedUnifiedPRRawBad
import SourceProofTransport.Indexed.StockIndexedUnifiedPRTableAt

/-!
**Search terms** · arbitrary PRA model | appendAt unrolling | rawBadPR |
arithmetic numeral evaluation | badRoof | badPositive | badNegative |
Line.ends | Line.check | lineValue | noClashE | noImpossible

Lifts `StockIndexedUnifiedPRRawBad` and the arithmetic exclusion core of
`StockArithmeticTerminal` (`value`, `bad`, `badRoof`, `badPositive`,
`badNegative`, `badCons`, `lineValue`, `noClashE`, `noImpossible`)
unconditionally into every PRA model `[Ops M] [Model M]`, using the exact
`StockIndexedUnifiedPRPaint.termWord`, `StockIndexedUnifiedFiniteWords.signWord`,
and `StockSponsorSyntaxData.lineCode` encodings.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pred chooseZero add sub eqIf ltIf pair first second hd tl plus)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta head_zero tail_zero mass mass_fit mass_strict)
open Aperture.PRA.StockWordFields (field_model match_model push_model const_model tail_model head_model)
open Aperture.PRA.StockRawAppend (value_model tail_remove app appPR app_exact app_zero app_cons)
open StockIndexedUnifiedPRScaffold (tailPR valuePR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRTable (priorPR tablePR appendPR)
open StockIndexedUnifiedPRTableAt (three pushAt tableAt appendAt)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRBadTest (times)
open StockIndexedUnifiedPRRawBad (badStep rawBadPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

/-! ### Universal parameterized course-of-values `tableAt` / `appendAt` unrolling -/

theorem threeE {k : Nat} (f : PR 3) (a b c : PR k) (args : Fin k → M) :
    eval (three f a b c) args = at3 f (eval a args) (eval b args) (eval c args) := by
  unfold three at3
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => Fin.cases ?_ (fun m => Fin.elim0 m) l) j) i
  · rfl
  · rfl
  · rfl

theorem tableAt_Z (f : PR 3) (cfg : M) : at2 (tableAt f) Z cfg = Z := by
  unfold at2 tableAt
  rw [Equations.recZ, Equations.zero]

theorem appendAt_eq (f : PR 3) (n cfg : M) :
    at2 (appendAt f) n cfg = at3 f n (at2 (tableAt f) n cfg) cfg := by
  unfold at2 at3 appendAt
  rw [threeE, twoE, Equations.proj, Equations.proj]
  rfl

theorem tableAt_S (f : PR 3) (n cfg : M) :
    at2 (tableAt f) (S n) cfg = consN (at2 (appendAt f) n cfg) (at2 (tableAt f) n cfg) := by
  unfold at2 tableAt
  rw [Equations.recS]
  unfold pushAt
  rw [push_model, threeE, Equations.proj, Equations.proj, Equations.proj]
  exact congrArg (fun v => consN v (at2 (tableAt f) n cfg)) (appendAt_eq f n cfg).symm

theorem tableAt_drop (f : PR 3) (cfg j d : M) :
    run tailPR d (at2 (tableAt f) (S (j ⊕ₚ d)) cfg) =
      consN (at2 (appendAt f) j cfg) (at2 (tableAt f) j cfg) := by
  refine Model.induction (fun k =>
    run tailPR k (at2 (tableAt f) (S (j ⊕ₚ k)) cfg) =
      consN (at2 (appendAt f) j cfg) (at2 (tableAt f) j cfg))
    (by unfold run; pra_matrix) ?_ ?_ d
  · rw [addZ, runZ, tableAt_S]
  · intro k ih
    rw [addS, tableAt_S, tail_remove]
    exact ih

theorem priorM_tableAtM (f : PR 3) (cfg : M) {j n : M} (hlt : j <ₚ n) :
    valAtM (n ⊖ₚ S j) (at2 (tableAt f) n cfg) = at2 (appendAt f) j cfg := by
  have hi : S j ⊕ₚ (n ⊖ₚ S j) = n := invSub (S j) n hlt
  have hs : S (j ⊕ₚ (n ⊖ₚ S j)) = n := by rw [← addSucc]; exact hi
  rw [valAtM]
  conv => lhs; arg 1; arg 3; rw [← hs]
  rw [tableAt_drop, headCons]

/-! ### Child strictness for packed constructor nodes -/

theorem lt_node1 (tag : Nat) (a : M) : a <ₚ node1M tag a := by
  have h := mass_strict 2 (node1M tag a) (node1M_ne_zero tag a)
  simp only [mass, node1M, headCons, tailCons, addZ] at h
  exact leTrans (leSucc (leParts' (lit tag) a)) h

theorem lt_node2_1 (tag : Nat) (a b : M) : a <ₚ node2M tag a b := by
  have h := mass_strict 3 (node2M tag a b) (node2M_ne_zero tag a b)
  simp only [mass, node2M, headCons, tailCons, addZ] at h
  exact leTrans (leSucc (leTrans (leParts a b) (leParts' (lit tag) (a ⊕ₚ b)))) h

theorem lt_node2_2 (tag : Nat) (a b : M) : b <ₚ node2M tag a b := by
  have h := mass_strict 3 (node2M tag a b) (node2M_ne_zero tag a b)
  simp only [mass, node2M, headCons, tailCons, addZ] at h
  exact leTrans (leSucc (leTrans (leParts' a b) (leParts' (lit tag) (a ⊕ₚ b)))) h

theorem lt_node3_3 (tag : Nat) (a b c : M) : c <ₚ node3M tag a b c := by
  have h := mass_strict 4 (node3M tag a b c) (node3M_ne_zero tag a b c)
  simp only [mass, node3M, headCons, tailCons, addZ] at h
  exact leTrans (leSucc (leTrans (leTrans (leParts' b c) (leParts' a (b ⊕ₚ c)))
    (leParts' (lit tag) (a ⊕ₚ (b ⊕ₚ c))))) h

/-! ### Exact `E`, `Signed`, and `Line` word constructors in `M` -/

def ePM (s n : M) : M := node2M 0 s n
def eSlotM (i : M) : M := node1M 1 i
def eZeroM : M := node0M 2
def eSuccM (a : M) : M := node1M 3 a
def eAddM (a b : M) : M := node2M 4 a b
def eMulM (a b : M) : M := node2M 5 a b
def eAbsM (s a : M) : M := node2M 6 s a
def eBotM : M := node0M 7
def eEqM (a b : M) : M := node2M 8 a b
def eApM (a b : M) : M := node2M 9 a b
def eNegM (a : M) : M := node1M 10 a
def eConjM (a b : M) : M := node2M 11 a b
def eAllM (s a : M) : M := node2M 12 s a

def sPosM (a : M) : M := node1M 17 a
def sNegM (a : M) : M := node1M 18 a

def lnHypM (a b : M) : M := node2M 0 a b
def lnReflM (a : M) : M := node1M 1 a
def lnSymM (d : M) : M := node1M 2 d
def lnTransM (d e : M) : M := node2M 3 d e
def lnSuccM (d : M) : M := node1M 4 d
def lnAddM (d e : M) : M := node2M 5 d e
def lnMulM (d e : M) : M := node2M 6 d e
def lnInjM (a b d : M) : M := node3M 7 a b d
def lnAddZM (a : M) : M := node1M 8 a
def lnAddSM (a b : M) : M := node2M 9 a b
def lnMulZM (a : M) : M := node1M 10 a
def lnMulSM (a b : M) : M := node2M 11 a b

/-! ### Exact multiplication laws for `StockIndexedUnifiedPRBadTest.times` -/

def timesM (a b : M) : M := at2 times a b

theorem timesM_Z_left (b : M) : timesM Z b = Z := by
  unfold timesM at2 times
  rw [Equations.recZ, Equations.zero]

theorem timesM_S_left (a b : M) : timesM (S a) b = b ⊕ₚ timesM a b := by
  unfold timesM at2 times
  rw [Equations.recS, twoE, Equations.proj, Equations.proj]
  change timesM a b ⊕ₚ b = b ⊕ₚ timesM a b
  exact addComm _ _

theorem timesM_Z_right (a : M) : timesM a Z = Z := by
  refine Model.induction (fun k => timesM k Z = Z) (by unfold timesM; pra_matrix) ?_ ?_ a
  · exact timesM_Z_left Z
  · intro k ih; rw [timesM_S_left, addZero, ih]

theorem timesM_S_right (a b : M) : timesM a (S b) = timesM a b ⊕ₚ a := by
  refine Model.induction (fun k => timesM k (S b) = timesM k b ⊕ₚ k)
    (by unfold timesM; pra_matrix) ?_ ?_ a
  · rw [timesM_Z_left, timesM_Z_left, addZ]
  · intro k ih
    rw [timesM_S_left, timesM_S_left, ih, addS, addSucc, addAssoc]

/-! ### Exact arbitrary-PRA-model equations for `rawBadPR` and numeral `valM` -/

def badInfoM (w : M) : M := at1 (appendPR badStep) w
def valM (w : M) : M := F (badInfoM w)
def rawBadM (w : M) : M := at1 rawBadPR w

theorem rawBadM_eq_snd (w : M) : rawBadM w = G (badInfoM w) := by
  unfold rawBadM rawBadPR badInfoM at1
  rw [oneE, gE]

private theorem matchTagIte' {k : Nat} (w yes no : PR k) (tag : Nat) (a : Fin k → M) :
    eval (matchTag w tag yes no) a =
      if fieldM (eval w a) 0 = lit tag then eval yes a else eval no a := by
  by_cases h : fieldM (eval w a) 0 = lit tag
  · rw [matchTagHit w yes no tag a h, ite_eq_left h]
  · rw [matchTagMiss w yes no tag a h, ite_eq_right h]

private theorem badInfo_unfold (w : M) :
    let tb := at1 (tablePR badStep) w
    let L := valAtM (w ⊖ₚ S (fieldM w 1)) tb
    let R := valAtM (w ⊖ₚ S (fieldM w 2)) tb
    let x := F L
    let y := F R
    let a := G L
    let b := G R
    let t := fieldM w 0
    badInfoM w =
      if t = lit 3 then pairN (S x) Z
      else if t = lit 4 then pairN (x ⊕ₚ y) Z
      else if t = lit 5 then pairN (timesM x y) Z
      else if t = lit 7 then pairN Z O
      else if t = lit 8 then pairN Z (if x = y then Z else O)
      else if t = lit 11 then pairN Z (Aperture.PRA.cond a b O)
      else Z := by
  intro tb L R x y a b t
  rw [badInfoM, appendPR_eq]
  change at2 badStep w tb = _
  unfold at2 badStep
  have hp0 : push w (push tb Fin.elim0) 0 = w := rfl
  have hp1 : push w (push tb Fin.elim0) 1 = tb := rfl
  simp only [matchTagIte', pairE, incE, oneE, twoE, chooseE, fieldE, priorE,
    Equations.proj, Equations.zero, hp0, hp1, fE, gE]
  have heq : eval (eqIf (one Aperture.Code.first (priorPR (.proj 0) (field (.proj 0) 1) (.proj 1)))
      (one Aperture.Code.first (priorPR (.proj 0) (field (.proj 0) 2) (.proj 1)))
      .zero (inc .zero)) (push w (push tb Fin.elim0)) =
      if x = y then Z else O := by
    by_cases hxy : x = y
    · rw [eqIfSame _ _ _ _ _ (by simp only [oneE, priorE, fieldE, Equations.proj, hp0, hp1, fE]; exact hxy),
        ite_eq_left hxy, Equations.zero]
    · rw [eqIfDiff _ _ _ _ _ (by simp only [oneE, priorE, fieldE, Equations.proj, hp0, hp1, fE]; exact hxy),
        ite_eq_right hxy, incE, Equations.zero]; rfl
  rw [heq]
  rfl

theorem badInfo_succ (a : M) : badInfoM (eSuccM a) = pairN (S (valM a)) Z := by
  rw [badInfo_unfold, eSuccM, fieldM_node1_0, ite_eq_left rfl, fieldM_node1_1,
    priorM_tableM badStep (lt_node1 3 a)]
  rfl

theorem badInfo_add (a b : M) : badInfoM (eAddM a b) = pairN (valM a ⊕ₚ valM b) Z := by
  rw [badInfo_unfold, eAddM, fieldM_node2_0,
    ite_eq_right (lit_ne (by decide)), ite_eq_left rfl,
    fieldM_node2_1, fieldM_node2_2,
    priorM_tableM badStep (lt_node2_1 4 a b),
    priorM_tableM badStep (lt_node2_2 4 a b)]
  rfl

theorem badInfo_mul (a b : M) : badInfoM (eMulM a b) = pairN (timesM (valM a) (valM b)) Z := by
  rw [badInfo_unfold, eMulM, fieldM_node2_0,
    ite_eq_right (lit_ne (by decide)), ite_eq_right (lit_ne (by decide)), ite_eq_left rfl,
    fieldM_node2_1, fieldM_node2_2,
    priorM_tableM badStep (lt_node2_1 5 a b),
    priorM_tableM badStep (lt_node2_2 5 a b)]
  rfl

theorem badInfo_bot : badInfoM (eBotM : M) = pairN Z O := by
  rw [badInfo_unfold, eBotM, fieldM_node0_0,
    ite_eq_right (lit_ne (by decide)), ite_eq_right (lit_ne (by decide)),
    ite_eq_right (lit_ne (by decide)), ite_eq_left rfl]

theorem badInfo_eq (a b : M) :
    badInfoM (eEqM a b) = pairN Z (if valM a = valM b then Z else O) := by
  rw [badInfo_unfold, eEqM, fieldM_node2_0,
    ite_eq_right (lit_ne (by decide)), ite_eq_right (lit_ne (by decide)),
    ite_eq_right (lit_ne (by decide)), ite_eq_right (lit_ne (by decide)), ite_eq_left rfl,
    fieldM_node2_1, fieldM_node2_2,
    priorM_tableM badStep (lt_node2_1 8 a b),
    priorM_tableM badStep (lt_node2_2 8 a b)]
  rfl

theorem badInfo_conj (a b : M) :
    badInfoM (eConjM a b) = pairN Z (Aperture.PRA.cond (rawBadM a) (rawBadM b) O) := by
  rw [badInfo_unfold, eConjM, fieldM_node2_0,
    ite_eq_right (lit_ne (by decide)), ite_eq_right (lit_ne (by decide)),
    ite_eq_right (lit_ne (by decide)), ite_eq_right (lit_ne (by decide)),
    ite_eq_right (lit_ne (by decide)), ite_eq_left rfl,
    fieldM_node2_1, fieldM_node2_2,
    priorM_tableM badStep (lt_node2_1 11 a b),
    priorM_tableM badStep (lt_node2_2 11 a b)]
  change pairN Z (Aperture.PRA.cond (G (badInfoM a)) (G (badInfoM b)) O) = _
  rw [← rawBadM_eq_snd, ← rawBadM_eq_snd]

theorem badInfo_other {w : M}
    (h3 : fieldM w 0 ≠ lit 3) (h4 : fieldM w 0 ≠ lit 4) (h5 : fieldM w 0 ≠ lit 5)
    (h7 : fieldM w 0 ≠ lit 7) (h8 : fieldM w 0 ≠ lit 8) (h11 : fieldM w 0 ≠ lit 11) :
    badInfoM w = Z := by
  rw [badInfo_unfold, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    ite_eq_right h7, ite_eq_right h8, ite_eq_right h11]

theorem valM_zero : valM (eZeroM : M) = Z := by
  rw [valM, badInfo_other (by rw [eZeroM, fieldM_node0_0]; exact lit_ne (by decide))
    (by rw [eZeroM, fieldM_node0_0]; exact lit_ne (by decide))
    (by rw [eZeroM, fieldM_node0_0]; exact lit_ne (by decide))
    (by rw [eZeroM, fieldM_node0_0]; exact lit_ne (by decide))
    (by rw [eZeroM, fieldM_node0_0]; exact lit_ne (by decide))
    (by rw [eZeroM, fieldM_node0_0]; exact lit_ne (by decide)), fstZ]

theorem valM_succ (a : M) : valM (eSuccM a) = S (valM a) := by
  rw [valM, badInfo_succ, fstPair]

theorem valM_add (a b : M) : valM (eAddM a b) = valM a ⊕ₚ valM b := by
  rw [valM, badInfo_add, fstPair]

theorem valM_mul (a b : M) : valM (eMulM a b) = timesM (valM a) (valM b) := by
  rw [valM, badInfo_mul, fstPair]

theorem rawBadM_bot : rawBadM (eBotM : M) = O := by
  rw [rawBadM_eq_snd, badInfo_bot, sndPair]

theorem rawBadM_eq (a b : M) : rawBadM (eEqM a b) = if valM a = valM b then Z else O := by
  rw [rawBadM_eq_snd, badInfo_eq, sndPair]

theorem rawBadM_conj (a b : M) :
    rawBadM (eConjM a b) = Aperture.PRA.cond (rawBadM a) (rawBadM b) O := by
  rw [rawBadM_eq_snd, badInfo_conj, sndPair]

theorem rawBadM_other {w : M}
    (h3 : fieldM w 0 ≠ lit 3) (h4 : fieldM w 0 ≠ lit 4) (h5 : fieldM w 0 ≠ lit 5)
    (h7 : fieldM w 0 ≠ lit 7) (h8 : fieldM w 0 ≠ lit 8) (h11 : fieldM w 0 ≠ lit 11) :
    rawBadM w = Z := by
  rw [rawBadM_eq_snd, badInfo_other h3 h4 h5 h7 h8 h11, sndZ]

theorem rawBadM_neg (a : M) : rawBadM (eNegM a) = Z :=
  rawBadM_other (by rw [eNegM, fieldM_node1_0]; exact lit_ne (by decide))
    (by rw [eNegM, fieldM_node1_0]; exact lit_ne (by decide))
    (by rw [eNegM, fieldM_node1_0]; exact lit_ne (by decide))
    (by rw [eNegM, fieldM_node1_0]; exact lit_ne (by decide))
    (by rw [eNegM, fieldM_node1_0]; exact lit_ne (by decide))
    (by rw [eNegM, fieldM_node1_0]; exact lit_ne (by decide))

theorem rawBadM_all (s a : M) : rawBadM (eAllM s a) = Z :=
  rawBadM_other (by rw [eAllM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eAllM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eAllM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eAllM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eAllM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eAllM, fieldM_node2_0]; exact lit_ne (by decide))

theorem rawBadM_ap (a b : M) : rawBadM (eApM a b) = Z :=
  rawBadM_other (by rw [eApM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eApM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eApM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eApM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eApM, fieldM_node2_0]; exact lit_ne (by decide))
    (by rw [eApM, fieldM_node2_0]; exact lit_ne (by decide))

/-! ### Membership, `badRow`, and `badRoof` in arbitrary PRA models -/

def memStepPR : PR 2 :=
  let y := PR.proj 0
  let st := PR.proj 1
  let x := one Aperture.Code.first st
  let hit := one Aperture.Code.second st
  pair x (eqIf y x (inc .zero) hit)

def memPR : PR 2 :=
  one Aperture.Code.second (two (foldrPR memStepPR) (.proj 1) (pair (.proj 0) .zero))

def memM (x xs : M) : M := at2 memPR x xs

private theorem memStep_eval (y x hit : M) :
    at2 memStepPR y (pairN x hit) = pairN x (if y = x then O else hit) := by
  unfold at2 memStepPR
  have hp0 : push y (push (pairN x hit) Fin.elim0) 0 = y := rfl
  have hp1 : push y (push (pairN x hit) Fin.elim0) 1 = pairN x hit := rfl
  rw [pairE, oneE, Equations.proj, hp1, fE, fstPair]
  congr 1
  by_cases h : y = x
  · rw [eqIfSame, ite_eq_left h, incE, Equations.zero]; rfl
    rw [Equations.proj, oneE, Equations.proj, hp0, hp1, fE, fstPair]; exact h
  · rw [eqIfDiff, ite_eq_right h, oneE, Equations.proj, hp1, gE, sndPair]
    rw [Equations.proj, oneE, Equations.proj, hp0, hp1, fE, fstPair]; exact h

private theorem foldr_mem_fst (x xs : M) : F (foldrM memStepPR xs (pairN x Z)) = x := by
  let f : PR 2 := one Aperture.Code.first (two (foldrPR memStepPR) (.proj 0) (pair (.proj 1) .zero))
  let g : PR 2 := .proj 1
  have fe : ∀ l : M, at2 f l x = F (foldrM memStepPR l (pairN x Z)) := by
    intro l; unfold at2 f
    rw [oneE, twoE, pairE, Equations.proj, Equations.proj, Equations.zero, fE]; rfl
  have ge : ∀ l : M, at2 g l x = x := fun l => by unfold at2 g; rw [Equations.proj]; rfl
  have res := list_induction_eq f g x
    (by rw [fe, ge, foldrM_Z, fstPair])
    (fun a w ih => by
      rw [fe, ge] at ih ⊢
      rw [foldrM_cons]
      have hpair : foldrM memStepPR w (pairN x Z) =
          pairN x (G (foldrM memStepPR w (pairN x Z))) := by
        conv => lhs; rw [← StockPairRaw.pair_eta (foldrM memStepPR w (pairN x Z))]
        rw [ih]
      rw [hpair, memStep_eval, fstPair])
    xs
  rwa [fe, ge] at res

theorem memM_eq (x xs : M) : memM x xs = G (foldrM memStepPR xs (pairN x Z)) := by
  unfold memM memPR at2
  rw [oneE, twoE, pairE, Equations.proj, Equations.proj, Equations.zero, gE]
  rfl

theorem memM_Z (x : M) : memM x Z = Z := by
  rw [memM_eq, foldrM_Z, sndPair]

theorem memM_cons (x y ys : M) :
    memM x (consN y ys) = if y = x then O else memM x ys := by
  rw [memM_eq, foldrM_cons]
  have hpair : foldrM memStepPR ys (pairN x Z) =
      pairN x (G (foldrM memStepPR ys (pairN x Z))) := by
    conv => lhs; rw [← StockPairRaw.pair_eta (foldrM memStepPR ys (pairN x Z))]
    rw [foldr_mem_fst x ys]
  conv => lhs; arg 1; arg 3; rw [hpair]
  rw [memStep_eval, sndPair, memM_eq]

def badRowPR : PR 1 :=
  matchTag (.proj 0) 18 (one rawBadPR (field (.proj 0) 1)) .zero

def badRowM (r : M) : M := at1 badRowPR r

theorem badRowM_pos (a : M) : badRowM (sPosM a) = Z := by
  unfold badRowM badRowPR at1
  rw [matchTagMiss _ _ _ 18 _ (by rw [Equations.proj]; change fieldM (sPosM a) 0 ≠ lit 18; rw [sPosM, fieldM_node1_0]; exact lit_ne (by decide))]
  exact Equations.zero _

theorem badRowM_neg (a : M) : badRowM (sNegM a) = rawBadM a := by
  unfold badRowM badRowPR at1
  rw [matchTagHit _ _ _ 18 _ (by rw [Equations.proj]; exact fieldM_node1_0 18 a)]
  rw [oneE, fieldE, Equations.proj]
  exact congrArg rawBadM (fieldM_node1_1 18 a)

def badRoofStepPR : PR 2 :=
  chooseZero (one badRowPR (.proj 0)) .zero (.proj 1)

def badRoofPR : PR 1 :=
  two (foldrPR badRoofStepPR) (.proj 0) (inc .zero)

def badRoofM (C : M) : M := at1 badRoofPR C

theorem badRoofM_Z : badRoofM (Z : M) = O := by
  unfold badRoofM badRoofPR at1
  rw [twoE, incE, Equations.proj, Equations.zero]
  exact foldrM_Z badRoofStepPR O

theorem badRoofM_cons (r C : M) :
    badRoofM (consN r C) = Aperture.PRA.cond (badRowM r) Z (badRoofM C) := by
  have heq : ∀ x : M, badRoofM x = foldrM badRoofStepPR x O := by
    intro x; unfold badRoofM badRoofPR at1
    rw [twoE, incE, Equations.proj, Equations.zero]; rfl
  rw [heq (consN r C), foldrM_cons, ← heq C]
  unfold at2 badRoofStepPR
  rw [chooseE, oneE, Equations.proj, Equations.zero, Equations.proj]
  rfl

theorem badConsM {C a : M} (hC : badRoofM C = O) (ha : rawBadM a ≠ Z) :
    badRoofM (consN (sNegM a) C) = O := by
  rw [badRoofM_cons, badRowM_neg, condNZ ha, hC]

theorem badRoof_mem_row {C r : M} (hC : badRoofM C = O) (hm : memM r C = O) :
    badRowM r ≠ Z := by
  let q : PR 2 :=
    chooseZero (eqIf (one badRoofPR (.proj 0)) (inc .zero) (inc .zero) .zero) .zero
      (chooseZero (eqIf (two memPR (.proj 1) (.proj 0)) (inc .zero) (inc .zero) .zero) .zero
        (chooseZero (one badRowPR (.proj 1)) (inc .zero) .zero))
  have hq : ∀ xs : M, at2 q xs r = Z ↔ (badRoofM xs = O → memM r xs = O → badRowM r ≠ Z) := by
    intro xs
    unfold at2 q
    have hp0 : push xs (push r Fin.elim0) 0 = xs := rfl
    have hp1 : push xs (push r Fin.elim0) 1 = r := rfl
    rw [chooseE]
    by_cases h1 : badRoofM xs = O
    · rw [eqIfSame _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero]; exact h1),
        incE, Equations.zero, condS, chooseE]
      by_cases h2 : memM r xs = O
      · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h2),
          incE, Equations.zero, condS, chooseE, oneE, Equations.proj, hp1]
        change Aperture.PRA.cond (badRowM r) _ _ = Z ↔ _
        by_cases h3 : badRowM r = Z
        · rw [h3, condZ, incE, Equations.zero]
          exact ⟨fun e => False.elim (Equations.nz Z e), fun f => False.elim (f h1 h2 rfl)⟩
        · rw [condNZ h3, Equations.zero]
          exact ⟨fun _ _ _ => h3, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact h2),
          Equations.zero, condZ]
        exact ⟨fun _ _ hm => False.elim (h2 hm), fun _ => rfl⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [oneE, Equations.proj, hp0, incE, Equations.zero]; exact h1),
        Equations.zero, condZ]
      exact ⟨fun _ hC => False.elim (h1 hC), fun _ => rfl⟩
  have all := strong_induction q r (fun xs ih => by
    rw [hq]
    intro hxs hmem
    by_cases hz : xs = Z
    · rw [hz, memM_Z] at hmem; exact False.elim (zeroNeOne hmem)
    · have hlt : tail xs <ₚ xs := by
        have hs : S (tail xs) ≤ₚ S (pairN (Aperture.PRA.head xs) (tail xs)) := leSucc (sndSmall _ _)
        change S (tail xs) ≤ₚ consN (Aperture.PRA.head xs) (tail xs) at hs
        rwa [cons_eta xs hz] at hs
      rw [← cons_eta xs hz, badRoofM_cons] at hxs
      have hhd : badRowM (Aperture.PRA.head xs) ≠ Z := by
        intro e; rw [e, condZ] at hxs; exact zeroNeOne hxs
      rw [condNZ hhd] at hxs
      rw [← cons_eta xs hz, memM_cons] at hmem
      by_cases heq : Aperture.PRA.head xs = r
      · rwa [← heq]
      · rw [ite_eq_right heq] at hmem
        exact (hq (tail xs)).mp (ih (tail xs) hlt) hxs hmem) C
  exact (hq C).mp all hC hm

theorem badPositiveM {C : M} (hC : badRoofM C = O) (a : M) :
    memM (sPosM a) C = Z := by
  by_cases hm : memM (sPosM a) C = O
  · exact False.elim (badRoof_mem_row hC hm (badRowM_pos a))
  · -- memM only returns Z or O
    have h01 : ∀ xs : M, memM (sPosM a) xs = Z ∨ memM (sPosM a) xs = O := by
      let f : PR 2 := two memPR (.proj 1) (.proj 0)
      let g : PR 2 := chooseZero f .zero (inc .zero)
      have fe : ∀ xs : M, at2 f xs (sPosM a) = memM (sPosM a) xs := by
        intro xs; unfold at2 f; rw [twoE, Equations.proj, Equations.proj]; rfl
      have ge : ∀ xs : M, at2 g xs (sPosM a) = Aperture.PRA.cond (memM (sPosM a) xs) Z O := by
        intro xs; unfold at2 g f
        rw [chooseE, twoE, incE, Equations.proj, Equations.proj, Equations.zero]; rfl
      have fg := list_induction_eq f g (sPosM a)
        (by rw [fe, ge, memM_Z, condZ])
        (fun y ys ih => by
          rw [fe, ge] at ih ⊢
          rw [memM_cons]
          by_cases e : y = sPosM a
          · rw [ite_eq_left e, condNZ oneNeZero]
          · rw [ite_eq_right e]; exact ih)
      intro xs
      have h := fg xs
      rw [fe, ge] at h
      by_cases hz : memM (sPosM a) xs = Z
      · exact .inl hz
      · rw [condNZ hz] at h; exact .inr h
    rcases h01 C with hz | ho
    · exact hz
    · exact False.elim (hm ho)

theorem badNegativeM {C a : M} (hC : badRoofM C = O) (hm : memM (sNegM a) C = O) :
    rawBadM a ≠ Z := by
  have h := badRoof_mem_row hC hm
  rwa [badRowM_neg] at h

theorem badRoof_contradiction :
    badRoofM (consN (sNegM (eEqM eZeroM (eSuccM eZeroM))) (Z : M)) = O := by
  apply badConsM badRoofM_Z
  rw [rawBadM_eq, valM_zero, valM_succ, valM_zero, ite_eq_right (Ne.symm (Equations.nz Z))]
  exact oneNeZero

/-! ### Exact `Line.ends`, `Line.check`, `lineValue`, `noClashE`, and `noImpossible` in `M` -/

private def constPR {k : Nat} (n : Nat) : PR k :=
  StockIndexedUnifiedPRPaintThin.constant n

private def node0PR {k : Nat} (tag : Nat) : PR k :=
  pushPR (constPR tag) .zero

private def node1PR {k : Nat} (tag : Nat) (x : PR k) : PR k :=
  pushPR (constPR tag) (pushPR x .zero)

private def node2PR {k : Nat} (tag : Nat) (x y : PR k) : PR k :=
  pushPR (constPR tag) (pushPR x (pushPR y .zero))

def lineEndsStep : PR 2 :=
  let d := PR.proj 0
  let t := PR.proj 1
  let f1 := field d 1
  let f2 := field d 2
  let e1 := priorPR d f1 t
  let e2 := priorPR d f2 t
  let l1 := one Aperture.Code.first e1
  let r1 := one Aperture.Code.second e1
  let l2 := one Aperture.Code.first e2
  let r2 := one Aperture.Code.second e2
  matchTag d 0 (pair f1 f2)
    (matchTag d 1 (pair f1 f1)
    (matchTag d 2 (pair r1 l1)
    (matchTag d 3 (pair l1 r2)
    (matchTag d 4 (pair (node1PR 3 l1) (node1PR 3 r1))
    (matchTag d 5 (pair (node2PR 4 l1 l2) (node2PR 4 r1 r2))
    (matchTag d 6 (pair (node2PR 5 l1 l2) (node2PR 5 r1 r2))
    (matchTag d 7 (pair f1 f2)
    (matchTag d 8 (pair (node2PR 4 f1 (node0PR 2)) f1)
    (matchTag d 9 (pair (node2PR 4 f1 (node1PR 3 f2)) (node1PR 3 (node2PR 4 f1 f2)))
    (matchTag d 10 (pair (node2PR 5 f1 (node0PR 2)) (node0PR 2))
    (matchTag d 11 (pair (node2PR 5 f1 (node1PR 3 f2)) (node2PR 4 (node2PR 5 f1 f2) f1))
      .zero)))))))))))

def lineEndsPR : PR 1 := appendPR lineEndsStep

def lineEndsM (d : M) : M := at1 lineEndsPR d

private def andOnePR {k : Nat} (a b : PR k) : PR k :=
  eqIf a (inc .zero) (eqIf b (inc .zero) (inc .zero) .zero) .zero

private theorem andOneE {k : Nat} (a b : PR k) (args : Fin k → M) :
    eval (andOnePR a b) args = if eval a args = O ∧ eval b args = O then O else Z := by
  unfold andOnePR
  by_cases ha : eval a args = O
  · rw [eqIfSame _ _ _ _ _ (by rw [incE, Equations.zero]; exact ha)]
    by_cases hb : eval b args = O
    · rw [eqIfSame _ _ _ _ _ (by rw [incE, Equations.zero]; exact hb), ite_eq_left ⟨ha, hb⟩,
        incE, Equations.zero]; rfl
    · rw [eqIfDiff _ _ _ _ _ (by rw [incE, Equations.zero]; exact hb),
        ite_eq_right (fun h => hb h.2), Equations.zero]
  · rw [eqIfDiff _ _ _ _ _ (by rw [incE, Equations.zero]; exact ha),
      ite_eq_right (fun h => ha h.1), Equations.zero]

private theorem eqOneE {k : Nat} (a b : PR k) (args : Fin k → M) :
    eval (eqIf a b (inc .zero) .zero) args = if eval a args = eval b args then O else Z := by
  by_cases h : eval a args = eval b args
  · rw [eqIfSame _ _ _ _ _ h, ite_eq_left h, incE, Equations.zero]; rfl
  · rw [eqIfDiff _ _ _ _ _ h, ite_eq_right h, Equations.zero]

def lineCheckStep : PR 3 :=
  let d := PR.proj 0
  let t := PR.proj 1
  let C := PR.proj 2
  let f1 := field d 1
  let f2 := field d 2
  let f3 := field d 3
  let ok1 := priorPR d f1 t
  let ok2 := priorPR d f2 t
  let ok3 := priorPR d f3 t
  let e1 := one lineEndsPR f1
  let e2 := one lineEndsPR f2
  let e3 := one lineEndsPR f3
  matchTag d 0 (two memPR (node1PR 17 (node2PR 8 f1 f2)) C)
    (matchTag d 1 (inc .zero)
    (matchTag d 2 ok1
    (matchTag d 3 (andOnePR ok1 (andOnePR ok2
      (eqIf (one Aperture.Code.second e1) (one Aperture.Code.first e2) (inc .zero) .zero)))
    (matchTag d 4 ok1
    (matchTag d 5 (andOnePR ok1 ok2)
    (matchTag d 6 (andOnePR ok1 ok2)
    (matchTag d 7 (andOnePR ok3
      (eqIf e3 (pair (node1PR 3 f1) (node1PR 3 f2)) (inc .zero) .zero))
    (matchTag d 8 (inc .zero)
    (matchTag d 9 (inc .zero)
    (matchTag d 10 (inc .zero)
    (matchTag d 11 (inc .zero) .zero)))))))))))

def lineCheckPR : PR 2 := appendAt lineCheckStep

def lineCheckM (d C : M) : M := at2 lineCheckPR d C

private theorem node0E' {k : Nat} (tag : Nat) (a : Fin k → M) :
    eval (node0PR (k := k) tag) a = node0M tag := by
  unfold node0PR constPR
  simp only [push_model, const_model, Equations.zero]; rfl

private theorem node1E' {k : Nat} (tag : Nat) (x : PR k) (a : Fin k → M) :
    eval (node1PR tag x) a = node1M tag (eval x a) := by
  unfold node1PR constPR
  simp only [push_model, const_model, Equations.zero]; rfl

private theorem node2E' {k : Nat} (tag : Nat) (x y : PR k) (a : Fin k → M) :
    eval (node2PR tag x y) a = node2M tag (eval x a) (eval y a) := by
  unfold node2PR constPR
  simp only [push_model, const_model, Equations.zero]; rfl

private theorem field_lt_of_nz {w : M} (hnz : w ≠ Z) (i : Nat) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    fieldM w i <ₚ w := by
  rcases hi with rfl | rfl | rfl
  · have h := mass_strict 2 w hnz
    change S (Aperture.PRA.head w ⊕ₚ (Aperture.PRA.head (tail w) ⊕ₚ Z)) ≤ₚ w at h
    rw [addZ] at h
    have hf : fieldM w 1 = Aperture.PRA.head (tail w) := by
      have hm := field_model (M := M) (k := 1) (.proj 0) 1 (push w Fin.elim0)
      rw [fieldE, Equations.proj] at hm
      exact hm
    rw [hf]; exact leTrans (leSucc (leParts' _ _)) h
  · have h := mass_strict 3 w hnz
    change S (Aperture.PRA.head w ⊕ₚ (Aperture.PRA.head (tail w) ⊕ₚ (Aperture.PRA.head (tail (tail w)) ⊕ₚ Z))) ≤ₚ w at h
    rw [addZ] at h
    have hf : fieldM w 2 = Aperture.PRA.head (tail (tail w)) := by
      have hm := field_model (M := M) (k := 1) (.proj 0) 2 (push w Fin.elim0)
      rw [fieldE, Equations.proj] at hm
      exact hm
    rw [hf]; exact leTrans (leSucc (leTrans (leParts' _ _) (leParts' _ _))) h
  · have h := mass_strict 4 w hnz
    change S (Aperture.PRA.head w ⊕ₚ (Aperture.PRA.head (tail w) ⊕ₚ
      (Aperture.PRA.head (tail (tail w)) ⊕ₚ (Aperture.PRA.head (tail (tail (tail w))) ⊕ₚ Z)))) ≤ₚ w at h
    rw [addZ] at h
    have hf : fieldM w 3 = Aperture.PRA.head (tail (tail (tail w))) := by
      have hm := field_model (M := M) (k := 1) (.proj 0) 3 (push w Fin.elim0)
      rw [fieldE, Equations.proj] at hm
      exact hm
    rw [hf]; exact leTrans (leSucc (leTrans (leTrans (leParts' _ _) (leParts' _ _)) (leParts' _ _))) h

private theorem ite_eq_one_iff {P : Prop} [Decidable P] :
    ((if P then (O : M) else Z) = O) ↔ P := by
  by_cases h : P
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun e => False.elim (zeroNeOne e), fun hp => False.elim (h hp)⟩

theorem lineEnds_unfold (d : M) :
    let tb := at1 (tablePR lineEndsStep) d
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let e1 := valAtM (d ⊖ₚ S f1) tb
    let e2 := valAtM (d ⊖ₚ S f2) tb
    let t := fieldM d 0
    lineEndsM d =
      if t = lit 0 then pairN f1 f2
      else if t = lit 1 then pairN f1 f1
      else if t = lit 2 then pairN (G e1) (F e1)
      else if t = lit 3 then pairN (F e1) (G e2)
      else if t = lit 4 then pairN (eSuccM (F e1)) (eSuccM (G e1))
      else if t = lit 5 then pairN (eAddM (F e1) (F e2)) (eAddM (G e1) (G e2))
      else if t = lit 6 then pairN (eMulM (F e1) (F e2)) (eMulM (G e1) (G e2))
      else if t = lit 7 then pairN f1 f2
      else if t = lit 8 then pairN (eAddM f1 eZeroM) f1
      else if t = lit 9 then pairN (eAddM f1 (eSuccM f2)) (eSuccM (eAddM f1 f2))
      else if t = lit 10 then pairN (eMulM f1 eZeroM) eZeroM
      else if t = lit 11 then pairN (eMulM f1 (eSuccM f2)) (eAddM (eMulM f1 f2) f1)
      else Z := by
  intro tb f1 f2 e1 e2 t
  rw [lineEndsM, lineEndsPR, appendPR_eq]
  change at2 lineEndsStep d tb = _
  unfold at2 lineEndsStep
  have hp0 : push d (push tb Fin.elim0) 0 = d := rfl
  have hp1 : push d (push tb Fin.elim0) 1 = tb := rfl
  simp only [matchTagIte', pairE, node0E', node1E', node2E', oneE, priorE, fieldE,
    Equations.proj, Equations.zero, hp0, hp1, fE, gE]
  rfl

theorem lineCheck_unfold (d C : M) :
    let tb := at2 (tableAt lineCheckStep) d C
    let f1 := fieldM d 1
    let f2 := fieldM d 2
    let f3 := fieldM d 3
    let ok1 := valAtM (d ⊖ₚ S f1) tb
    let ok2 := valAtM (d ⊖ₚ S f2) tb
    let ok3 := valAtM (d ⊖ₚ S f3) tb
    let e1 := lineEndsM f1
    let e2 := lineEndsM f2
    let e3 := lineEndsM f3
    let t := fieldM d 0
    lineCheckM d C =
      if t = lit 0 then memM (sPosM (eEqM f1 f2)) C
      else if t = lit 1 then O
      else if t = lit 2 then ok1
      else if t = lit 3 then
        if ok1 = O ∧ (if ok2 = O ∧ (if G e1 = F e2 then (O : M) else Z) = O then (O : M) else Z) = O
        then O else Z
      else if t = lit 4 then ok1
      else if t = lit 5 then if ok1 = O ∧ ok2 = O then O else Z
      else if t = lit 6 then if ok1 = O ∧ ok2 = O then O else Z
      else if t = lit 7 then
        if ok3 = O ∧ (if e3 = pairN (eSuccM f1) (eSuccM f2) then (O : M) else Z) = O
        then O else Z
      else if t = lit 8 then O
      else if t = lit 9 then O
      else if t = lit 10 then O
      else if t = lit 11 then O
      else Z := by
  intro tb f1 f2 f3 ok1 ok2 ok3 e1 e2 e3 t
  rw [lineCheckM, lineCheckPR, appendAt_eq]
  change at3 lineCheckStep d tb C = _
  unfold at3 lineCheckStep
  have hp0 : push d (push tb (push C Fin.elim0)) 0 = d := rfl
  have hp1 : push d (push tb (push C Fin.elim0)) 1 = tb := rfl
  have hp2 : push d (push tb (push C Fin.elim0)) 2 = C := rfl
  simp only [matchTagIte', andOneE, eqOneE, twoE, oneE, pairE, node1E', node2E', priorE, fieldE,
    incE, Equations.proj, Equations.zero, hp0, hp1, hp2, fE, gE]
  rfl

/-- Exact arbitrary-PRA-model counterpart of `StockArithmeticTerminal.lineValue`. -/
theorem lineValueM {C : M} (hC : badRoofM C = O) :
    ∀ d : M, lineCheckM d C = O → valM (F (lineEndsM d)) = valM (G (lineEndsM d)) := by
  let q : PR 2 :=
    chooseZero (eqIf (two lineCheckPR (.proj 0) (.proj 1)) (inc .zero) (inc .zero) .zero) .zero
      (eqIf (one Aperture.Code.first (one (appendPR badStep) (one Aperture.Code.first (one lineEndsPR (.proj 0)))))
        (one Aperture.Code.first (one (appendPR badStep) (one Aperture.Code.second (one lineEndsPR (.proj 0)))))
        .zero (inc .zero))
  have hq : ∀ d : M, at2 q d C = Z ↔ (lineCheckM d C = O → valM (F (lineEndsM d)) = valM (G (lineEndsM d))) := by
    intro d
    unfold at2 q
    have hp0 : push d (push C Fin.elim0) 0 = d := rfl
    have hp1 : push d (push C Fin.elim0) 1 = C := rfl
    rw [chooseE]
    by_cases hc : lineCheckM d C = O
    · rw [eqIfSame _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact hc),
        incE, Equations.zero, condS]
      by_cases hv : valM (F (lineEndsM d)) = valM (G (lineEndsM d))
      · rw [eqIfSame _ _ _ _ _ (by simp only [oneE, Equations.proj, hp0, fE, gE]; exact hv), Equations.zero]
        exact ⟨fun _ _ => hv, fun _ => rfl⟩
      · rw [eqIfDiff _ _ _ _ _ (by simp only [oneE, Equations.proj, hp0, fE, gE]; exact hv), incE, Equations.zero]
        exact ⟨fun e => False.elim (Equations.nz Z e), fun f => False.elim (hv (f hc))⟩
    · rw [eqIfDiff _ _ _ _ _ (by rw [twoE, Equations.proj, Equations.proj, hp0, hp1, incE, Equations.zero]; exact hc),
        Equations.zero, condZ]
      exact ⟨fun _ h => False.elim (hc h), fun _ => rfl⟩
  have hall := strong_induction q C (fun d ih => by
    rw [hq]
    intro hok
    have hok' := lineCheck_unfold d C
    rw [hok] at hok'
    have hE := lineEnds_unfold d
    dsimp only at hok' hE
    by_cases t0 : fieldM d 0 = lit 0
    · rw [ite_eq_left t0] at hok'
      rw [badPositiveM hC (eEqM (fieldM d 1) (fieldM d 2))] at hok'
      exact False.elim (oneNeZero hok')
    rw [ite_eq_right t0] at hok' hE
    have hdnz : d ≠ Z := fun ez => t0 (by rw [ez, fieldM_Z]; rfl)
    have hlt1 : fieldM d 1 <ₚ d := field_lt_of_nz hdnz 1 (.inl rfl)
    have hlt2 : fieldM d 2 <ₚ d := field_lt_of_nz hdnz 2 (.inr (.inl rfl))
    have hlt3 : fieldM d 3 <ₚ d := field_lt_of_nz hdnz 3 (.inr (.inr rfl))
    have hprC1 := priorM_tableAtM lineCheckStep C hlt1
    have hprC2 := priorM_tableAtM lineCheckStep C hlt2
    have hprC3 := priorM_tableAtM lineCheckStep C hlt3
    have hprE1 : valAtM (d ⊖ₚ S (fieldM d 1)) (at1 (tablePR lineEndsStep) d) = lineEndsM (fieldM d 1) :=
      priorM_tableM lineEndsStep hlt1
    have hprE2 : valAtM (d ⊖ₚ S (fieldM d 2)) (at1 (tablePR lineEndsStep) d) = lineEndsM (fieldM d 2) :=
      priorM_tableM lineEndsStep hlt2
    by_cases t1 : fieldM d 0 = lit 1
    · rw [ite_eq_left t1] at hE; rw [hE, fstPair, sndPair]
    rw [ite_eq_right t1] at hok' hE
    by_cases t2 : fieldM d 0 = lit 2
    · rw [ite_eq_left t2, hprC1] at hok'
      rw [ite_eq_left t2, hprE1] at hE
      rw [hE, fstPair, sndPair]
      exact ((hq _).mp (ih _ hlt1) hok'.symm).symm
    rw [ite_eq_right t2] at hok' hE
    by_cases t3 : fieldM d 0 = lit 3
    · rw [ite_eq_left t3, hprC1, hprC2] at hok'
      rw [ite_eq_left t3, hprE1, hprE2] at hE
      obtain ⟨hc1, hrest⟩ := ite_eq_one_iff.mp hok'.symm
      obtain ⟨hc2, heq12⟩ := ite_eq_one_iff.mp hrest
      have hmid := ite_eq_one_iff.mp heq12
      rw [hE, fstPair, sndPair]
      have v1 := (hq _).mp (ih _ hlt1) hc1
      have v2 := (hq _).mp (ih _ hlt2) hc2
      rw [hmid] at v1
      exact v1.trans v2
    rw [ite_eq_right t3] at hok' hE
    by_cases t4 : fieldM d 0 = lit 4
    · rw [ite_eq_left t4, hprC1] at hok'
      rw [ite_eq_left t4, hprE1] at hE
      rw [hE, fstPair, sndPair, valM_succ, valM_succ]
      exact congrArg S ((hq _).mp (ih _ hlt1) hok'.symm)
    rw [ite_eq_right t4] at hok' hE
    by_cases t5 : fieldM d 0 = lit 5
    · rw [ite_eq_left t5, hprC1, hprC2] at hok'
      rw [ite_eq_left t5, hprE1, hprE2] at hE
      obtain ⟨hc1, hc2⟩ := ite_eq_one_iff.mp hok'.symm
      rw [hE, fstPair, sndPair, valM_add, valM_add,
        (hq _).mp (ih _ hlt1) hc1, (hq _).mp (ih _ hlt2) hc2]
    rw [ite_eq_right t5] at hok' hE
    by_cases t6 : fieldM d 0 = lit 6
    · rw [ite_eq_left t6, hprC1, hprC2] at hok'
      rw [ite_eq_left t6, hprE1, hprE2] at hE
      obtain ⟨hc1, hc2⟩ := ite_eq_one_iff.mp hok'.symm
      rw [hE, fstPair, sndPair, valM_mul, valM_mul,
        (hq _).mp (ih _ hlt1) hc1, (hq _).mp (ih _ hlt2) hc2]
    rw [ite_eq_right t6] at hok' hE
    by_cases t7 : fieldM d 0 = lit 7
    · rw [ite_eq_left t7, hprC3] at hok'
      rw [ite_eq_left t7] at hE
      obtain ⟨hc3, heq3⟩ := ite_eq_one_iff.mp hok'.symm
      have he3 := ite_eq_one_iff.mp heq3
      have v3 := (hq _).mp (ih _ hlt3) hc3
      rw [he3, fstPair, sndPair, valM_succ, valM_succ] at v3
      rw [hE, fstPair, sndPair]
      exact Equations.inj _ _ v3
    rw [ite_eq_right t7] at hok' hE
    by_cases t8 : fieldM d 0 = lit 8
    · rw [ite_eq_left t8] at hE
      rw [hE, fstPair, sndPair, valM_add, valM_zero, addZ]
    rw [ite_eq_right t8] at hok' hE
    by_cases t9 : fieldM d 0 = lit 9
    · rw [ite_eq_left t9] at hE
      rw [hE, fstPair, sndPair, valM_add, valM_succ, valM_succ, valM_add, addS]
    rw [ite_eq_right t9] at hok' hE
    by_cases t10 : fieldM d 0 = lit 10
    · rw [ite_eq_left t10] at hE
      rw [hE, fstPair, sndPair, valM_mul, valM_zero, timesM_Z_right]
    rw [ite_eq_right t10] at hok' hE
    by_cases t11 : fieldM d 0 = lit 11
    · rw [ite_eq_left t11] at hE
      rw [hE, fstPair, sndPair, valM_mul, valM_succ, valM_add, valM_mul, timesM_S_right]
    rw [ite_eq_right t11] at hok'
    exact False.elim (oneNeZero hok'))
  intro d hok
  exact (hq d).mp (hall d) hok

/-- Arbitrary-PRA-model exclusion of `clashE` in a bad roof (rules out `line` vs `neutral`). -/
theorem noClashEM {C d : M} (hC : badRoofM C = O) (hd : lineCheckM d C = O) :
    memM (sNegM (eEqM (F (lineEndsM d)) (G (lineEndsM d)))) C ≠ O := by
  intro hm
  have hb := badNegativeM hC hm
  rw [rawBadM_eq, ite_eq_left (lineValueM hC d hd)] at hb
  exact hb rfl

/-- Arbitrary-PRA-model exclusion of `impossible` in a bad roof (rules out `retLine .refute`). -/
theorem noImpossibleM {C d x : M} (hC : badRoofM C = O) (hd : lineCheckM d C = O) :
    lineEndsM d ≠ pairN (eSuccM x) eZeroM := by
  intro heq
  have hv := lineValueM hC d hd
  rw [heq, fstPair, sndPair, valM_succ, valM_zero] at hv
  exact Equations.nz _ hv

#print axioms priorM_tableAtM
#print axioms valM_mul
#print axioms rawBadM_eq
#print axioms rawBadM_conj
#print axioms badPositiveM
#print axioms badNegativeM
#print axioms badConsM
#print axioms badRoof_contradiction
#print axioms lineValueM
#print axioms noClashEM
#print axioms noImpossibleM

end StockSponsor.PRA
