import ParameterFreeReadersCoding.CutReader
import ParameterFreeReaders.FuelInduction

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code

theorem belowFirstPrincipal {t : Term} (h : LT t (D 0 .zero)) : t=.zero := by
  cases t with
  | zero => rfl
  | cons i a t =>
    cases h with
    | index h => omega
    | arg h => cases h
    | tail h => cases h

theorem allOmegaLetters {t : Term} (ht : Legal t) (h : LT t (D 0 (B 0 1))) :
    ∀ p∈letters t, p=(0,.zero) := by
  intro p hp
  have hb := letter_below_single ht h hp
  obtain ⟨i,a⟩ := p
  rcases hb with hb|⟨he,hb⟩
  · change i<0 at hb; omega
  · change i=0 at he
    subst i
    exact congrArg (fun a : Term => (0,a)) (belowFirstPrincipal hb)

theorem omegaLettersRepeat (t : Term) (h : ∀ p∈letters t, p=(0,.zero)) :
    ∃ n, t=repeatOne n := by
  induction t with
  | zero => exact ⟨0,rfl⟩
  | cons i a t _ ih =>
    have he := h (i,a) (by simp [letters])
    cases he
    obtain ⟨n,rfl⟩ := ih (fun p hp => h p (by simp [letters,hp]))
    exact ⟨n+1,rfl⟩

theorem omegaCutRepeat {t : Term} (ht : Legal t) (h : LT t (D 0 (B 0 1))) :
    ∃ n, t=repeatOne n := omegaLettersRepeat t (allOmegaLetters ht h)

theorem repeatOneLT (n q : Nat) : LT (repeatOne n) (repeatOne q) ↔ n<q := by
  induction n generalizing q with
  | zero =>
    cases q with
    | zero =>
      constructor
      · intro h; cases h
      · intro h; omega
    | succ q => exact ⟨fun _ => by omega,fun _ => .zero⟩
  | succ n ih =>
    cases q with
    | zero =>
      constructor
      · intro h; cases h
      · intro h; omega
    | succ q =>
      constructor
      · intro h
        cases h with
        | index h => omega
        | arg h => cases h
        | tail h => exact Nat.succ_lt_succ (ih q |>.mp h)
      · intro h
        exact .tail ((ih q).mpr (by omega))

theorem repeatCodeMono {n q : Nat} (h : n<q) : code (repeatOne n)<code (repeatOne q) := by
  induction h with
  | refl => exact repeatCodeLt n
  | step _ ih => exact Nat.lt_trans ih (repeatCodeLt _)

theorem repeatCodeOrder (n q : Nat) :
    code (repeatOne n)<code (repeatOne q) ↔ n<q := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy n q with h'|h'|h'
    · exact h'
    · subst q; omega
    · have := repeatCodeMono h'; omega
  · exact repeatCodeMono

theorem enumCodeOrder (m k n q : Nat) (hk : 0<k) :
    unary (enumPR m k) n<unary (enumPR m k) q ↔ n<q := by
  have hn := enumSelected m k n hk
  have hq := enumSelected m k q hk
  have mono (a b : Nat) (hab : a<b) (ha : unary (cutValidPR m k) a≠0) :
      count (cutValidPR m k) a<count (cutValidPR m k) b := by
    have hle := countMono (cutValidPR m k) (show a+1≤b by omega)
    rw [count,ite_eq_right ha] at hle
    omega
  constructor
  · intro h
    have hm := mono _ _ h hn.1
    rw [hn.2,hq.2] at hm
    exact hm
  · intro h
    rcases Nat.lt_trichotomy (unary (enumPR m k) n) (unary (enumPR m k) q) with h'|h'|h'
    · exact h'
    · have he := enumInj m k hk h'; omega
    · have hm := mono _ _ h' hq.1
      rw [hq.2,hn.2] at hm
      omega

/-- The first literal Buchholz cut enumerates exactly finite ordinals
in increasing order. This equality is for the actual PR comparator,
not just for an abstract presentation isomorphic to Nat. -/
theorem omegaCutCompare (a b : Nat) : CutLT 0 1 a b ↔ a<b := by
  obtain ⟨n,hn⟩ := omegaCutRepeat (enumLegal 0 1 a (by decide)).1
    (enumLegal 0 1 a (by decide)).2
  obtain ⟨q,hq⟩ := omegaCutRepeat (enumLegal 0 1 b (by decide)).1
    (enumLegal 0 1 b (by decide)).2
  have ha : unary (enumPR 0 1) a=code (repeatOne n) := by
    rw [← hn,code_uncode]
  have hb : unary (enumPR 0 1) b=code (repeatOne q) := by
    rw [← hq,code_uncode]
  unfold CutLT
  rw [presentationExact,hn,hq,repeatOneLT,← repeatCodeOrder,← ha,← hb,enumCodeOrder _ _ _ _ (by decide)]

#print axioms omegaCutCompare

end ParameterFreeReaders.Buchholz

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code ObjectID

/-- A fully materialized base-case cut TI program. This is the
failure-predicate instance used by the actual reader, not a claim
that arbitrary object-ID induction instances have been compiled. -/
def omegaCutProgram : CutTIProgram 0 1 where
  term := fuelTI 0 1 2
  level := fuelTILevel 0 1 2
  realizes := by
    intro g
    exact fuelTIReal (cutAddressedOp 0 1 g) (CutLT 0 1) g 0 1 2
      (cutRead 0 1 g) (cutSucc 0 1 g)
      (fun a b h => (cutCompare 0 1 g a b).trans h)
      (fun a b h => by
        rw [cutCompare]
        rcases cutCompareBit 0 1 a b with hz|ho
        · exact hz
        · exact False.elim (h ho))
      (fun a b h => (omegaCutCompare a b).mp h)

theorem omegaCutReaderLevel : LevelTyped 0 [] omegaCutProgram.reader .nat :=
  omegaCutProgram.readerLevel

theorem omegaCutReaderDraws (xs : List Nat) :
    omegaCutProgram.DrawPrefix xs ↔
      ∀ i, i+2<xs.length → (xs[i+1]?).getD 0 < (xs[i]?).getD 0 := by
  rw [omegaCutProgram.drawPrefixExact]
  unfold validCutPrefix
  simp only [omegaCutCompare]

#print axioms omegaCutProgram
#print axioms omegaCutReaderDraws

end ParameterFreeReaders.Buchholz
