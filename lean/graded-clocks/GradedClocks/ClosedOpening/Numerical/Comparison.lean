import GradedClocks.ClosedOpening.Numerical.Interface
import GradedClocks.ClosedOpening.Projection
import ArithmeticCoding.PairingOrder

/-!
# The numerical closed-opening order at fixed external parameters

Search terms · Kleene–Brouwer | accepted prefixes | numerical padding |
canonical word encoding | strict linear order | all numerical comparisons

The public pack and unpack functions are two-sided inverses. Hence the pad
consists precisely of rejected plays. Accepted plays use the original digit
order, with extensions earlier than their prefixes. The raw grade-zero
projection is used only to justify host well-foundedness of the restriction.
-/

set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.KB Aperture.Batch Aperture.Code

variable {n d : Nat}

theorem canonical {i : Nat} {w : Word} : unpack i = w ↔ i = pack w :=
  ⟨fun h => (pack_unpack i).symm.trans (congrArg pack h), fun h => h ▸ unpack_pack w⟩

def kbBefore (n d i j : Nat) : Bool :=
  if accepts n d (unpack i) then accepts n d (unpack j) && before (unpack i) (unpack j)
  else accepts n d (unpack j) || i < j

private theorem rawLegal {w : Word} (h : accepts n d w) : valid (Graded.cap 0 d true) w := by
  have e (s : State Nat Nat) (u : Word) :
      Graded.Code.legal 0 d s u = (Arrow.play (clock 0 d) s u).isSome := by
    induction u generalizing s with
    | nil => rfl
    | cons i u ih =>
      obtain _ | ⟨x,_|⟨op,k⟩⟩ := s <;> first | rfl | exact ih _
  exact (Graded.Code.legalExact 0 d start (Graded.accessible (clockStops 0 d)) w).symm.trans
    ((e start w).trans (original h))

/-- On the admitted domain, projection leaves the entire word unchanged. -/
theorem projected {i j : Nat} (hi : accepts n d (unpack i)) (hj : accepts n d (unpack j)) :
    kbBefore n d i j = earlier (Graded.cap 0 d true) i j := by
  simp only [kbBefore, earlier, hi, hj, rawLegal hi, rawLegal hj]

/-- Each code names a word strictly past the terminal Observe following
the zero-fuel launch and Pick. The initial numerical pad is infinite. -/
def pastEnd (i : Nat) := pack [0,0,0,i]

theorem pastEnd_strict {i j : Nat} (h : i < j) : pastEnd i < pastEnd j :=
  Nat.succ_lt_succ (encode_lt_right (Nat.le_refl _)
    (Nat.succ_lt_succ (encode_lt_right (Nat.le_refl _)
      (Nat.succ_lt_succ (encode_lt_right (Nat.le_refl _)
        (Nat.succ_lt_succ (encode_lt_left h (Nat.le_refl _))))))))

theorem pastEnd_iff (i j : Nat) : pastEnd i < pastEnd j ↔ i < j := by
  refine ⟨fun h => ?_,pastEnd_strict⟩
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact lt
  · subst j; exact False.elim (Nat.lt_irrefl _ h)
  · exact False.elim (Nat.lt_asymm h (pastEnd_strict gt))

theorem pastEnd_invalid (d i : Nat) :
    valid (Graded.cap 0 d true) (unpack (pastEnd i)) = false := by
  rw [pastEnd,unpack_pack]
  exact (Graded.Code.legalExact 0 d start (Graded.accessible (clockStops 0 d)) _).symm.trans rfl

theorem pastEnd_rejected (n d i : Nat) : accepts n d (unpack (pastEnd i)) = false := by
  cases h : accepts n d (unpack (pastEnd i)) with
  | false => rfl
  | true => exact Bool.noConfusion ((rawLegal h).symm.trans (pastEnd_invalid d i))

/-- The inclusion on legal plays must be extended on the padding.
A rejected decorated word need not be rejected by the raw clock. -/
def intoRaw (n d i : Nat) : Nat :=
  if accepts n d (unpack i) then i else pastEnd i

theorem intoRaw_exact (n d i j : Nat) :
    kbBefore n d i j = earlier (Graded.cap 0 d true) (intoRaw n d i) (intoRaw n d j) := by
  cases hi : accepts n d (unpack i) <;> cases hj : accepts n d (unpack j)
  · simp [intoRaw,earlier,kbBefore,hi,hj,pastEnd_invalid,pastEnd_iff]
  · simp [intoRaw,earlier,kbBefore,hi,hj,rawLegal hj,pastEnd_invalid]
  · simp [intoRaw,earlier,kbBefore,hi,hj,rawLegal hi,pastEnd_invalid]
  · simpa only [intoRaw,hi,hj,ite_true] using projected hi hj

theorem kbWellFounded (n d : Nat) : WellFounded (fun i j => kbBefore n d i j = true) := by
  apply Subrelation.wf _ (InvImage.wf (intoRaw n d) (KB.wf (Graded.cap 0 d true)))
  intro i j h
  exact (intoRaw_exact n d i j).symm.trans h

/-- The order on all numerical codes, including the initial pad. -/
def K (n d : Nat) : Descent.Order where
  lt i j := kbBefore n d i j = true
  test := fun _ _ => inferInstanceAs (Decidable (_ = true))
  irrefl := by
    intro i
    simp [kbBefore, irr]
  trans := by
    intro i j k h e
    cases hi : accepts n d (unpack i) <;> cases hj : accepts n d (unpack j) <;>
      cases hk : accepts n d (unpack k) <;> simp [kbBefore,hi,hj,hk] at *
    · omega
    · exact chain h e
  total := by
    intro i j
    cases hi : accepts n d (unpack i) <;> cases hj : accepts n d (unpack j) <;>
      simp [kbBefore,hi,hj]
    · omega
    · rcases linear (unpack i) (unpack j) with eq|a|b
      · left
        simpa only [pack_unpack] using congrArg pack eq
      · exact .inr (.inl a)
      · exact .inr (.inr b)
  wf := kbWellFounded n d

theorem intoRaw_inj {i j : Nat} (h : intoRaw n d i = intoRaw n d j) : i = j := by
  have never {x y} (e : intoRaw n d x = intoRaw n d y) (lt : (K n d).lt x y) : False := by
    have bad := (intoRaw_exact n d x y).symm.trans lt
    rw [e] at bad
    exact (KB.order _).irrefl _ bad
  rcases (K n d).total i j with e|lt|gt
  · exact e
  · exact False.elim (never h lt)
  · exact False.elim (never h.symm gt)

theorem K_legal {u v : Word} (hu : accepts n d u) (hv : accepts n d v) :
    (K n d).lt (pack u) (pack v) ↔ before u v = true := by
  simp [K,kbBefore,unpack_pack,hu,hv]

theorem K_extension {w : Word} {a : Nat} (h : accepts n d (w ++ [a])) :
    (K n d).lt (pack (w ++ [a])) (pack w) :=
  (K_legal h (parts h)).mpr (earlierExtension w a)

theorem K_siblings {p u v : Word} {i j : Nat} (h : i < j)
    (ha : accepts n d (p ++ i :: u)) (hb : accepts n d (p ++ j :: v)) :
    (K n d).lt (pack (p ++ i :: u)) (pack (p ++ j :: v)) := by
  apply (K_legal ha hb).mpr
  clear ha hb
  induction p with
  | nil => simp [before,h]
  | cons a p ih => simp [before,ih]

theorem K_pad {i j : Nat} (hi : accepts n d (unpack i) = false) :
    (K n d).lt i j ↔ accepts n d (unpack j) ∨ i < j := by
  simp [K,kbBefore,hi]

theorem K_beforePad {i j : Nat} (hi : accepts n d (unpack i))
    (hj : accepts n d (unpack j) = false) : ¬ (K n d).lt i j := by
  simp [K,kbBefore,hi,hj]

/-- Each endpoint is tested for membership in the same accepted domain. The last branch
uses the published extension-first PR comparison on chronological words. -/
def comparePR (f : PR 1) : PR 2 :=
  let y : PR 2 := .proj 0
  let x : PR 2 := .proj 1
  let a := one f
  chooseZero (a y) (chooseZero (a x) (ltIf y x (inc .zero) .zero) (inc .zero))
    (chooseZero (a x) .zero compareWords)

theorem comparePR_exact {f : PR 1}
    (hf : ∀ w, unary f w = if accepts n d (unpack w) then 1 else 0) (y x : Nat) :
    test (comparePR f) y x = if (K n d).lt y x then 1 else 0 := by
  unfold test comparePR
  simp only [runChoose,runOne,hf,runLt,runInc]
  change (if (if accepts n d (unpack y) then 1 else 0 : Nat) = 0 then
    (if (if accepts n d (unpack x) then 1 else 0 : Nat) = 0 then
      (if y < x then 1 else 0) else 1) else
    (if (if accepts n d (unpack x) then 1 else 0 : Nat) = 0 then 0
      else test compareWords y x)) = if kbBefore n d y x then 1 else 0
  rw [compareExact]
  cases hy : accepts n d (unpack y) <;>
    cases hx : accepts n d (unpack x) <;> simp [kbBefore,hx,hy]

end Aperture.Graded.Port.Numerical
