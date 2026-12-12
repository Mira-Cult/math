import PATypes
import PAExecutable
/-! Independent bounded scans. No evaluation of Cert, arithmetic formulas,
or expanded primitive recursion graphs is needed to compare two inputs. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib.Section
open BeeperPA.Ordinal Powers

/-- Tally by raw recursive indices, with no reference to a Sheet or its proofs. -/
def usesAt (p : RawE0 → Nat) (i : Nat) : RawE0 → Nat
  | .zero => 0
  | .cons x t => (if p x = i then 1 else 0) + usesAt p i t

def locateFast : Nat → RawE0 → Nat
  | 0, t => Chart.tally .zero t
  | n+1, t => Coeff.pack (fun i => usesAt (locateFast n) i t) (width (locateFast n) t)

theorem subterms {n : Nat}
    (ih : ∀ e : E0, e < E0.tau (n+2) → locateFast n e.val = locate n e.val)
    (t : RawE0) (nf : t.isCNF = true) (h : Rank.L t (.cons (E0.tau (n+2)).val .zero)) :
    width (locateFast n) t = width (locate n) t ∧
    ∀ i, usesAt (locateFast n) i t = Chart.tally (mark n i).val t := by
  induction t with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | cons e t _ k =>
    have l : Rank.L e (E0.tau (n+2)).val := Rank.under h
    have v : Rank.L t (.cons (E0.tau (n+2)).val .zero) := by
      have q := RawE0.cnf_tail_exp_le e t nf _ l
      cases t with
      | zero => rfl
      | cons _ _ => exact Rank.left _ _ ((Bool.and_eq_true_iff.mp q).1)
    obtain ⟨w,u⟩ := k (E0.isCNF_tail nf).2 v
    let a : E0 := ⟨e,(E0.isCNF_tail nf).1⟩
    have eqn : locateFast n e = locate n e := ih a l
    refine ⟨by rw [width,width,w,eqn],fun i => ?_⟩
    have r : mark n (locate n e) = a := recovered n a l
    have iff : locateFast n e = i ↔ (mark n i).val = e := by
      rw [eqn]
      constructor
      · rintro rfl;exact congrArg Subtype.val r
      · intro s
        exact (exactRank n).2.2.1 _ _ (r.trans (Subtype.ext s.symm))
    simp only [usesAt,Chart.tally,u,iff]

theorem fastCorrect (n : Nat) (a : E0) (h : a < E0.tau (n+2)) :
    locateFast n a.val = locate n a.val := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,u⟩ := subterms ih _ a.property h
    rw [locateFast,locate,w,funext u]

def key (a : E0) := locateFast (level a) a.val

theorem sameKey (a : E0) : key a = checkpoint a :=
  fastCorrect _ _ (E0.lt_trans (covers a) (upTau _))

variable (a : E0)

def reclaim (x : Nat) : Bool :=
  !(fast (level a) x (key a)) || Coeff.cut x == 0

def sum : Nat → Nat
  | 0 => 0
  | i+1 => if reclaim a i then sum i + 1 else sum i

def recover (i : Nat) : Nat :=
  if reclaim a i then Rows.slot (sum a i) else i

def read (i j : Nat) : Bool := fast (level a) (recover a i) (recover a j)

theorem identified (i : Nat) : reclaim a i = true ↔ Rows.special (testBelow a) i := by
  have b : fast (level a) i (checkpoint a) = true ↔
      Aperture.Code.unary (testBelow a) i ≠ 0 := by
    rw [executed,(exactRank _).2.2.2.1,position,below]
  simp only [reclaim,sameKey,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,Rows.reserve_iff]
  rw [← Bool.not_eq_true,b]
  simp

theorem counted (i : Nat) : sum a i = Rows.tally (testBelow a) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sum,ih,Rows.step]
    by_cases g : reclaim a i = true
    · rw [ite_eq_left g,ite_eq_right ((identified a i).mp g)]
    have s := mt (identified a i).mpr g
    unfold Rows.special at s
    rw [ite_eq_right g,ite_eq_left (Decidable.byContradiction s)]

theorem restored (i : Nat) : recover a i = indexAt a i := by
  rw [recover,counted,indexAt,route]
  split
  next e => exact (Rows.moved _ ((identified _ _).mp e)).symm
  next e => exact (Rows.fixed _ (mt (identified _ _).mpr e)).symm

theorem scanned (i j : Nat) :
    read a i j = true ↔ Aperture.Bridge.test (code a) i j = 1 := by
  rw [read,restored,restored,executed,code,Pull.runs]
  exact decide_eq_true_iff

theorem literal (ρ : Env) : read a (ρ 0) (ρ 1) = true ↔ (edge a).holds ρ :=
  (scanned ..).trans (measure a ρ).symm

theorem ranks (i j : Nat) : read a i j = true ↔ rank a i < rank a j := by
  rw [read,restored,restored,executed,(exactRank _).2.2.2.1]
  rfl

/-- Primitive-recursive syntax generated directly from the input notation. -/
def bake (a : E0) : Aperture.Bridge.PR 2 :=
  let p := compiler (level a)
  let q := Aperture.Code.two p (.proj 0) (numeral (key a))
  Pull.compare (Rows.image q) p

theorem baked (a : E0) : bake a = code a := by
  unfold bake
  rw [sameKey,compiled]
  rfl

theorem built (a : E0) (ρ : Env) :
    Aperture.Bridge.test (bake a) (ρ 0) (ρ 1) = 1 ↔ (edge a).holds ρ := by
  rw [baked,measure]

#eval (key E0.omega, key (E0.omega+1), key (E0.omega + E0.omega))
#eval (read E0.omega 2 3, read (E0.omega+1) 2 3,
  read (E0.omega+1) 4 5, read (E0.omega + E0.omega) 4 5)

set_option maxHeartbeats 1000000 in
theorem switch :
    read E0.omega 2 3 = true ∧ read (E0.omega+1) 2 3 = false ∧
    read (E0.omega+1) 4 5 = true ∧ read (E0.omega + E0.omega) 4 5 = false := by
  decide +kernel


end PALogic.Spec.PA.Unary.Fib.Section

open PALogic.Spec.PA.Unary.Fib
#print axioms Pull.pull
#print axioms Pull.certificateFor
#print axioms Pull.runs
#print axioms Pull.equivalent
#print axioms Pull.inverse
#print axioms Rows.image
#print axioms Rows.lands
#print axioms Rows.injective
#print axioms Rows.hits
#print axioms Powers.locate
#print axioms Powers.recovered
#print axioms Powers.finiteLabel
#print axioms Section.checkpoint
#print axioms Section.position
#print axioms Section.prove
#print axioms Section.measure
#print axioms Section.accepts
#print axioms Section.exactCut
#print axioms Section.calibrated
#print axioms Spectrum.collapse
#print axioms Spectrum.unique
#print axioms Spectrum.exactSource
#print axioms Spectrum.classified
#print axioms Spectrum.interval
#print axioms Section.locateFast
#print axioms Section.fastCorrect
#print axioms Section.read
#print axioms Section.literal
#print axioms Section.ranks
#print axioms Section.bake
#print axioms Section.baked
#print axioms Section.built
#print axioms Section.switch
