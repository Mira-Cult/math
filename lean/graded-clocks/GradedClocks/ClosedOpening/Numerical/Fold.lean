import GradedClocks.ClosedOpening.Numerical.Faithful

/-!
# Finite certificates for stored folds

Search terms · child-before-parent proof table | stored closure | frozen
entries | colour zero | blank stencil | admissible one-slot bodies

The four local clauses use the actual decorated values. A subproof can
only use an earlier row. A dead slot still consumes one captured value,
without certifying anything about that value. See the certificate rules
in the stored-fold proof of the closed-opening upper bound.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Fold
open Aperture.Bridge Aperture.KB Aperture.Batch Aperture.Graded.Raw

structure Row where
  age : Nat
  body : Form
  value : Cell

def Row.code (a : Row) :=
  encode a.age (encode (formEncode a.body) (Graded.Code.box (payload.box a.value)))

def bodyOK (d : Nat) (a : Form) : Prop :=
  a.plain = true ∧ a.fits 1 = true ∧ a.heightCode ≤ max d 2

def numberBody := Form.arr (.arr (.slot 0) (.slot 0)) (.arr (.slot 0) (.slot 0))

def number (p : Row) : Prop := match p.value with
  | .num _ true => p.body = numberBody
  | _ => False

def guard (p c : Row) : Prop := match p.value with
  | .guard _ m b v => c.body = p.body ∧ c.value = v ∧ m.get b 0 c.age = some p.age
  | _ => False

def paired (d : Nat) (p c : Row) : Prop := match p.value with
  | .pair w j b v => c.body = p.body ∧ c.value = v ∧
    (Graded.gap j).get (!b) 0 c.age = some p.age ∧ w.u = p.body.blankTree ∧ w.h ≤ d
  | _ => False

def captured (R : Row → Prop) (r : Nat) : List Entry → List Cell → Prop
  | [], [] => True
  | .dead :: es, _ :: vs => captured R r es vs
  | .val (.fold b) :: es, v :: vs => R ⟨r,b,v⟩ ∧ captured R r es vs
  | _, _ => False

def closure (n d : Nat) (R : Row → Prop) (p : Row) : Prop := match p.value with
  | .clos q vs => q.valid n d = true ∧ q.base = true ∧ q.depth = p.age + 1 ∧
    q.goal = p.body ∧ captured R p.age q.pool vs
  | _ => False

def rule (n d : Nat) (R : Row → Prop) (p : Row) : Prop :=
  bodyOK d p.body ∧ (number p ∨ closure n d R p ∨
    ∃ c, R c ∧ (guard p c ∨ paired d p c))

theorem Row.code_inj {p q : Row} (e : p.code = q.code) : p = q := by
  cases p; cases q
  simp only [Row.code, Aperture.PRA.Object.encodeInj] at e
  obtain ⟨rfl, h, k⟩ := e
  obtain rfl := formEncode_inj h
  obtain rfl := boxCode_inj k
  rfl

variable {n d r : Nat} {p : Row} {R S : Row → Prop}

theorem captured.mono {xs : List Entry} {vs : List Cell}
    (h : captured R r xs vs) (inc : ∀ c, R c → S c) : captured S r xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> exact h
  | cons e xs ih =>
    cases vs with
    | nil => cases e <;> simp [captured] at h
    | cons v vs =>
      cases e with
      | dead => exact ih h
      | port => contradiction
      | val a =>
        cases a <;> simp [captured] at h
        exact ⟨inc _ h.1, ih h.2⟩

theorem closure.mono (h : closure n d R p) (inc : ∀ c, R c → S c) :
    closure n d S p := by
  unfold closure at *
  cases eq : p.value <;> simp only [eq] at h ⊢ <;> try contradiction
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.mono inc⟩

theorem rule.mono (h : rule n d R p) (inc : ∀ c, R c → S c) : rule n d S p := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with a|b|⟨c,hc,branch⟩
  · exact .inl a
  · exact .inr (.inl (b.mono inc))
  · exact .inr (.inr ⟨c,inc c hc,branch⟩)

/-- Dead slots contribute to length even though their payload is unconstrained. -/
theorem captured.length {xs : List Entry} {vs : List Cell}
    (h : captured R r xs vs) : xs.length = vs.length := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp_all [captured]
  | cons e xs ih =>
    cases vs with
    | nil => cases e <;> simp [captured] at h
    | cons v vs =>
      cases e with
      | dead => exact congrArg Nat.succ (ih h)
      | port => contradiction
      | val a =>
        cases a <;> simp [captured] at h
        exact congrArg Nat.succ (ih h.2)

private theorem finite_pool {xs : List Entry} {vs : List Cell}
    (h : captured R r xs vs) :
    ∃ cs : List Row, (∀ c ∈ cs, R c) ∧ captured (· ∈ cs) r xs vs := by
  induction xs generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨[], by simp, trivial⟩
    | cons => contradiction
  | cons e xs ih =>
    cases vs with
    | nil => cases e <;> simp [captured] at h
    | cons v vs =>
      cases e with
      | dead => exact ih h
      | port => contradiction
      | val a =>
        cases a <;> simp [captured] at h
        obtain ⟨cs,sub,all⟩ := ih h.2
        refine ⟨_ :: cs, ?_, List.mem_cons_self, all.mono (fun _ => List.mem_cons_of_mem _)⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | m
        · exact h.1
        · exact sub _ m

/-- A rule has only finitely many premises. -/
theorem rule.finite (h : rule n d R p) :
    ∃ cs : List Row, (∀ c ∈ cs, R c) ∧ rule n d (· ∈ cs) p := by
  obtain ⟨legal, a|b|⟨c,hc,branch⟩⟩ := h
  · exact ⟨[],by simp,legal,.inl a⟩
  · unfold closure at b
    cases eq : p.value <;> simp only [eq] at b <;> try contradiction
    · obtain ⟨cs,sub,children⟩ := finite_pool b.2.2.2.2
      refine ⟨cs,sub,legal,.inr (.inl ?_)⟩
      unfold closure
      simp only [eq]
      exact ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,children⟩
  · exact ⟨[c],by simpa using hc,legal,.inr (.inr ⟨c,by simp,branch⟩)⟩

/-- The attached list supplies every live child premise. Additional
verified premises cannot change the meaning of a conclusion. -/
inductive Certificate (n d : Nat) : Row → Prop where
  | derive {p : Row} (cs : List Row) (ok : rule n d (· ∈ cs) p)
      (sub : ∀ c ∈ cs, Certificate n d c) : Certificate n d p

theorem Certificate.unfold_rule :
    Certificate n d p ↔ rule n d (Certificate n d) p := by
  constructor
  · rintro ⟨cs,ok,sub⟩
    exact ok.mono sub
  · intro h
    obtain ⟨cs,sub,ok⟩ := h.finite
    exact .derive cs ok sub

theorem Certificate.induction {P : Row → Prop} (step : ∀ a, rule n d P a → P a)
    (h : Certificate n d p) : P p := by
  induction h with
  | derive cs ok _ ih => exact step _ (ok.mono ih)

/-- Numerical rows are pushed as they are verified. The last row is
the head of the packed list. Following its tail is strictly decreasing. -/
def tableCode (t : List Row) := pack (t.reverse.map Row.code)

theorem tableCode_snoc (t : List Row) (p : Row) :
    tableCode (t ++ [p]) = encode p.code (tableCode t) + 1 := by
  simp only [tableCode,List.reverse_append, List.reverse_singleton,
    List.singleton_append,List.map_cons,pack]

theorem tableCode_smaller (t : List Row) (p : Row) :
    tableCode t < tableCode (t ++ [p]) := by
  rw [tableCode_snoc]
  simpa only [decoded] using small (encode p.code (tableCode t))

theorem tableCode_inj {t u : List Row} (h : tableCode t = tableCode u) : t = u := by
  have e := congrArg unpack h
  simp only [tableCode, unpack_pack, List.map_inj_right (fun _ _ => Row.code_inj),
    List.reverse_inj] at e
  exact e

/-- The rows are in chronological order. Premises must be in the
already checked prefix, even if the same value occurs again later. -/
inductive Valid (n d : Nat) : List Row → Prop where
  | nil : Valid n d []
  | snoc {t : List Row} {p : Row} (h : Valid n d t) (ok : rule n d (· ∈ t) p) :
      Valid n d (t ++ [p])

variable {t u : List Row}

theorem Valid.append (ht : Valid n d t) (hu : Valid n d u) : Valid n d (t ++ u) := by
  induction hu with
  | nil => simpa using ht
  | snoc h ok ih =>
    rw [← List.append_assoc]
    exact .snoc ih (ok.mono (fun _ m => List.mem_append.mpr (.inr m)))

theorem Valid.induction {P : Row → Prop} (step : ∀ a, rule n d P a → P a)
    (h : Valid n d t) : ∀ c ∈ t, P c := by
  induction h with
  | nil => simp
  | snoc h ok ih =>
    intro c hc
    rcases List.mem_append.mp hc with here|last
    · exact ih c here
    · obtain rfl := List.mem_singleton.mp last
      exact step _ (ok.mono ih)

theorem Valid.sound (h : Valid n d t) : ∀ c ∈ t, Certificate n d c :=
  h.induction (fun _ => Certificate.unfold_rule.mpr)

private theorem concatenate {cs : List Row}
    (ih : ∀ c ∈ cs, ∃ t, Valid n d (t ++ [c])) :
    ∃ t, Valid n d t ∧ ∀ c ∈ cs, c ∈ t := by
  induction cs with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons c cs tail =>
    obtain ⟨u,hu⟩ := ih c List.mem_cons_self
    obtain ⟨t,ht,sub⟩ := tail (fun _ m => ih _ (List.mem_cons_of_mem _ m))
    refine ⟨t ++ (u ++ [c]), ht.append hu, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · simp
    · exact List.mem_append.mpr (.inl (sub _ mem))

theorem finiteTable : Certificate n d p ↔ ∃ t, Valid n d (t ++ [p]) := by
  constructor
  · intro h
    induction h with
    | derive cs ok _ ih =>
      obtain ⟨t,ht,sub⟩ := concatenate ih
      exact ⟨t, .snoc ht (ok.mono sub)⟩
  · rintro ⟨t,ht⟩
    exact ht.sound p (by simp)

end Aperture.Graded.Port.Numerical.Fold
