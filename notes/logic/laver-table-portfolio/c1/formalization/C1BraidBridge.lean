import Lean
import C1Comparison
namespace C1BraidBridge
open C1Interpolation C1Canonical C1CancellationFragment C1Comparison

-- Zero-based braid letters: (0,true) denotes sigma_1, false its inverse.
abbrev Letter := Nat × Bool
abbrev BWord := List Letter
def flip (a : Letter) : Letter := (a.1,!a.2)
def inverseWord (w : BWord) : BWord := w.reverse.map flip
def shiftWord (w : BWord) : BWord := w.map (fun a => (a.1+1,a.2))
def pos (i : Nat) : Letter := (i,true)

theorem flip_flip (a : Letter) : flip (flip a)=a := by
  cases a with
  | mk i b => cases b <;> rfl

theorem inverse_append (a b : BWord) :
    inverseWord (a++b) = inverseWord b ++ inverseWord a := by
  simp [inverseWord,List.reverse_append]
theorem inverse_inverse (a : BWord) : inverseWord (inverseWord a)=a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    change inverseWord (inverseWord ([x]++xs)) = x::xs
    rw [inverse_append,inverse_append,ih]
    simp [inverseWord,flip_flip]

theorem shift_append (a b : BWord) : shiftWord (a++b)=shiftWord a++shiftWord b := by simp [shiftWord]
theorem shift_inverse (a : BWord) : shiftWord (inverseWord a)=inverseWord (shiftWord a) := by
  simp [shiftWord,inverseWord,List.map_reverse,List.map_map,Function.comp_def,flip]

-- Congruence of the group presentation with two-sided cancellation and
-- the Artin commutation/braid relations on positive generators. Closure
-- under inverse is included explicitly, as required of group congruences.
inductive BEqv : BWord → BWord → Prop where
  | refl (w : BWord) : BEqv w w
  | symm {a b : BWord} : BEqv a b → BEqv b a
  | trans {a b c : BWord} : BEqv a b → BEqv b c → BEqv a c
  | append {a b c d : BWord} : BEqv a b → BEqv c d → BEqv (a++c) (b++d)
  | inverse {a b : BWord} : BEqv a b → BEqv (inverseWord a) (inverseWord b)
  | cancel (a : Letter) : BEqv [a,flip a] []
  | far (i j : Nat) (h : i+1<j) : BEqv [pos i,pos j] [pos j,pos i]
  | braid (i : Nat) : BEqv [pos i,pos (i+1),pos i] [pos (i+1),pos i,pos (i+1)]

def braidSetoid : Setoid BWord := ⟨BEqv,⟨BEqv.refl,BEqv.symm,BEqv.trans⟩⟩
def Braid := Quotient braidSetoid
def wordB (a : BWord) : Braid := Quotient.mk _ a
def one : Braid := wordB []
def mul (a b : Braid) : Braid := Quotient.liftOn₂ a b
  (fun x y => wordB (x++y))
  (fun _ _ _ _ h g => Quotient.sound (BEqv.append h g))
def inv (a : Braid) : Braid := Quotient.liftOn a
  (fun x => wordB (inverseWord x))
  (fun _ _ h => Quotient.sound (BEqv.inverse h))
local infixl:70 " ** " => mul
local postfix:max "⁻¹" => inv

theorem mul_words (a b : BWord) : wordB a ** wordB b = wordB (a++b) := rfl
theorem inv_word (a : BWord) : (wordB a)⁻¹=wordB (inverseWord a) := rfl
theorem assoc (a b c : Braid) : a ** b ** c = a ** (b ** c) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      induction c using Quotient.inductionOn with
      | _ c =>
        change wordB ((a++b)++c)=wordB (a++(b++c))
        rw [List.append_assoc]
theorem one_mul (a : Braid) : one ** a = a := by
  induction a using Quotient.inductionOn with
  | _ a => rfl
theorem mul_one (a : Braid) : a ** one = a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change wordB (a++[])=wordB a
    rw [List.append_nil]
theorem inv_mul (a b : Braid) : (a ** b)⁻¹=b⁻¹ ** a⁻¹ := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      change wordB (inverseWord (a++b)) = wordB (inverseWord b ++ inverseWord a)
      rw [inverse_append]

theorem inv_inv (a : Braid) : a⁻¹⁻¹=a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change wordB (inverseWord (inverseWord a))=wordB a
    rw [inverse_inverse]

theorem cancel_word (a : BWord) : BEqv (a++inverseWord a) [] := by
  induction a with
  | nil => exact BEqv.refl _
  | cons x xs ih =>
    change BEqv (([x]++xs)++inverseWord ([x]++xs)) []
    rw [inverse_append, List.append_assoc, ← List.append_assoc xs]
    have h : BEqv ([x]++(xs++inverseWord xs)++[flip x]) [x,flip x] := by
      exact (BEqv.append (BEqv.append (BEqv.refl [x]) ih) (BEqv.refl [flip x]))
    exact BEqv.trans (by simpa only [List.append_assoc,inverseWord,List.reverse_singleton,List.map_singleton] using h) (BEqv.cancel x)
theorem mul_inv_cancel (a : Braid) : a ** a⁻¹=one := by
  induction a using Quotient.inductionOn with
  | _ a => exact Quotient.sound (cancel_word a)
theorem inv_mul_cancel (a : Braid) : a⁻¹ ** a=one := by
  have h := mul_inv_cancel a⁻¹
  rwa [inv_inv] at h
theorem mul_inv_assoc (a b : Braid) : a ** (a⁻¹ ** b)=b := by
  rw [← assoc,mul_inv_cancel,one_mul]
theorem inv_mul_assoc (a b : Braid) : a⁻¹ ** (a ** b)=b := by
  rw [← assoc,inv_mul_cancel,one_mul]

theorem shift_congr {a b : BWord} (h : BEqv a b) : BEqv (shiftWord a) (shiftWord b) := by
  induction h with
  | refl => exact BEqv.refl _
  | symm _ ih => exact BEqv.symm ih
  | trans _ _ ih1 ih2 => exact BEqv.trans ih1 ih2
  | append _ _ ih1 ih2 => simpa only [shift_append] using BEqv.append ih1 ih2
  | inverse _ ih => simpa only [shift_inverse] using BEqv.inverse ih
  | cancel a => exact BEqv.cancel (a.1+1,a.2)
  | far i j h => exact BEqv.far (i+1) (j+1) (by omega)
  | braid i => exact BEqv.braid (i+1)

def sh (a : Braid) : Braid := Quotient.liftOn a (fun w => wordB (shiftWord w))
  (fun _ _ h => Quotient.sound (shift_congr h))
theorem sh_word (w : BWord) : sh (wordB w)=wordB (shiftWord w) := rfl
theorem sh_mul (a b : Braid) : sh (a ** b)=sh a ** sh b := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      change wordB (shiftWord (a++b)) = wordB (shiftWord a ++ shiftWord b)
      rw [shift_append]
theorem sh_inv (a : Braid) : sh a⁻¹=(sh a)⁻¹ := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change wordB (shiftWord (inverseWord a)) = wordB (inverseWord (shiftWord a))
    rw [shift_inverse]

def sig (i : Nat) : Braid := wordB [pos i]
def sigma : Braid := sig 0
theorem sigma_braid : sigma ** sh sigma ** sigma = sh sigma ** sigma ** sh sigma :=
  Quotient.sound (BEqv.braid 0)
theorem sigma_far (i : Nat) (h : 0<i) :
    sigma ** sig (i+1)=sig (i+1) ** sigma :=
  Quotient.sound (BEqv.far 0 (i+1) (by omega))

theorem commute_inv {a b : Braid} (h : a ** b=b ** a) :
    a ** b⁻¹=b⁻¹ ** a := by
  calc
    _ = b⁻¹ ** (b ** (a ** b⁻¹)) := (inv_mul_assoc _ _).symm
    _ = b⁻¹ ** ((b ** a) ** b⁻¹) := by rw [assoc]
    _ = b⁻¹ ** ((a ** b) ** b⁻¹) := by rw [h]
    _ = b⁻¹ ** a := by rw [assoc,mul_inv_cancel,mul_one]

theorem sigma_comm_words (w : BWord) :
    sigma ** sh (sh (wordB w)) = sh (sh (wordB w)) ** sigma := by
  induction w with
  | nil =>
    change sigma ** one=one ** sigma
    rw [mul_one,one_mul]
  | cons x xs ih =>
    have hw : wordB (x::xs) = wordB [x] ** wordB xs := rfl
    rw [hw,sh_mul,sh_mul]
    have h : sigma ** sh (sh (wordB [x])) =
        sh (sh (wordB [x])) ** sigma := by
      rcases x with ⟨i,b⟩
      cases b with
      | false =>
        have he : sh (sh (wordB [(i,false)]))=(sig (i+2))⁻¹ := rfl
        rw [he]
        exact commute_inv (sigma_far (i+1) (by omega))
      | true => exact sigma_far (i+1) (by omega)
    rw [← assoc,h,assoc,ih,← assoc]

theorem sigma_comm (a : Braid) : sigma ** sh (sh a)=sh (sh a) ** sigma := by
  induction a using Quotient.inductionOn with
  | _ a => exact sigma_comm_words a

def shelf (a b : Braid) : Braid := a ** sh b ** sigma ** (sh a)⁻¹
theorem sigma_comm_assoc (a b : Braid) :
    sigma ** (sh (sh a) ** b)=sh (sh a) ** (sigma ** b) := by
  rw [← assoc,sigma_comm,assoc]
theorem sigma_braid_assoc (b : Braid) :
    sigma ** (sh sigma ** (sigma ** b))=sh sigma ** (sigma ** (sh sigma ** b)) := by
  rw [← assoc,← assoc,sigma_braid,assoc,assoc]

theorem shelf_ld (a b c : Braid) :
    shelf a (shelf b c)=shelf (shelf a b) (shelf a c) := by
  simp only [shelf,sh_mul,sh_inv,inv_mul,inv_inv,assoc]
  -- cancel common sh(a) inverse/forward, commute far generators,
  -- apply the adjacent braid relation, and cancel its inverse.
  simp only [inv_mul_assoc]
  rw [sigma_comm_assoc]
  rw [show (sh (sh a))⁻¹ = sh (sh a⁻¹) by simp only [sh_inv]]
  rw [← sigma_comm_assoc (a⁻¹), sh_inv,sh_inv]
  simp only [inv_mul_assoc]
  rw [sigma_braid_assoc]
  simp only [mul_inv_assoc]
  rw [show (sh (sh b))⁻¹ = sh (sh b⁻¹) by simp only [sh_inv]]
  rw [← sigma_comm_assoc (b⁻¹)]

#print axioms shelf_ld

-- Exact sigma_1-positive word hypothesis: a positive occurrence and no
-- negative occurrence of the lowest generator. All higher letters arbitrary.
def PositiveWord (w : BWord) : Prop := (0,true) ∈ w ∧ (0,false) ∉ w
def PositiveBraid (a : Braid) : Prop := ∃ w : BWord, PositiveWord w ∧ wordB w=a
def SigmaPosNontrivial : Prop := ∀ w : BWord, PositiveWord w → ¬ BEqv w []

theorem positive_append {a b : BWord} (ha : PositiveWord a) (hb : PositiveWord b) :
    PositiveWord (a++b) := by
  exact ⟨List.mem_append.mpr (Or.inl ha.1),fun h => (List.mem_append.mp h).elim ha.2 hb.2⟩

theorem positive_mul {a b : Braid} (ha : PositiveBraid a) (hb : PositiveBraid b) :
    PositiveBraid (a**b) := by
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  exact ⟨x++y,positive_append hx hy,by rw [← mul_words,ex,ey]⟩

theorem shift_excludes_zero (w : BWord) (b : Bool) : (0,b) ∉ shiftWord w := by
  intro h
  obtain ⟨a,_,he⟩ := List.mem_map.mp h
  have hz := congrArg Prod.fst he
  change a.1+1=0 at hz
  omega

theorem centered_positive_word (a b : BWord) :
    PositiveWord (shiftWord a ++ [pos 0] ++ shiftWord b) := by
  constructor
  · simp [pos]
  · simp [pos,shift_excludes_zero]

theorem centered_positive (a b : Braid) :
    PositiveBraid (sh a ** sigma ** sh b) := by
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      exact ⟨shiftWord x ++ [pos 0] ++ shiftWord y,centered_positive_word x y,rfl⟩

theorem shelf_factor (a b c : Braid) :
    a⁻¹ ** shelf b c = (a⁻¹ ** b) ** (sh c ** sigma ** (sh b)⁻¹) := by
  simp only [shelf,assoc]

theorem strict_positive {a b : Braid} (h : StrictLeft shelf a b) :
    PositiveBraid (a⁻¹**b) := by
  induction h with
  | one b =>
    unfold shelf
    simp only [assoc,inv_mul_assoc]
    rw [← sh_inv]
    simpa only [assoc] using centered_positive b (a⁻¹)
  | tail c h ih =>
    rw [shelf_factor]
    apply positive_mul ih
    rw [← sh_inv]
    exact centered_positive _ _

theorem positive_not_one (nontrivial : SigmaPosNontrivial) :
    ¬ PositiveBraid one := by
  rintro ⟨w,h,e⟩
  exact nontrivial w h (Quotient.exact e)

theorem shelf_acyclic (nontrivial : SigmaPosNontrivial) : Irreflex shelf := by
  intro a h
  have hp := strict_positive h
  rw [inv_mul_cancel] at hp
  exact positive_not_one nontrivial hp

theorem free_cancel_of_sigma_positive (nontrivial : SigmaPosNontrivial) : FreeCancellation :=
  free_cancel_of_model shelf shelf_ld one (shelf_acyclic nontrivial)

#print axioms strict_positive
#print axioms shelf_acyclic
#print axioms free_cancel_of_sigma_positive
end C1BraidBridge

