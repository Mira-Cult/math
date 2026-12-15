import PAExtra
import Ordinal
/-! Elementary Cantor arithmetic to pay for the principal pair cut.
The two copies below repeat each monomial, not an ordinal with
its entire tail. In particular the two spare successor positions
survive at limit ordinals with nonzero finite tail. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Rank
open BeeperPA.Ordinal BeeperPA.Ordinal.RawE0

abbrev R := RawE0
abbrev L (a b : R) : Prop := ltb a b = true
local infix:50 " ≪ᵣ " => L

theorem left {x y : R} (u v : R) (h : x ≪ᵣ y) :
    cons x u ≪ᵣ cons y v := by
  have d : x ≠ y := by intro e;rw [e] at h;simp [L,ltb_irrefl] at h
  simpa [L,ltb,d] using h

theorem right {u v : R} (x : R) (h : u ≪ᵣ v) :
    cons x u ≪ᵣ cons x v := by simpa [L,ltb] using h

theorem apart {x u y v : R} (h : cons x u ≪ᵣ cons y v) :
    x ≪ᵣ y ∨ (x=y ∧ u ≪ᵣ v) := by
  by_cases e : x=y
  · subst y;exact .inr ⟨rfl,by simpa [L,ltb] using h⟩
  · exact .inl (by simpa [L,ltb,e] using h)

theorem under {x u y : R} (h : cons x u ≪ᵣ cons y zero) : x ≪ᵣ y := by
  rcases apart h with g|⟨_,g⟩
  · exact g
  · simp [L,ltb] at g

theorem addLeft (a x v : R) : a ≪ᵣ E0.rawAdd a (cons x v) := by
  induction a with
  | zero => rfl
  | cons b u _ ih =>
    rw [E0.rawAdd]
    split
    · exact left _ _ (by assumption)
    · exact right _ ih

theorem addRight (a : R) {u v : R} (h : u ≪ᵣ v) :
    E0.rawAdd a u ≪ᵣ E0.rawAdd a v := by
  induction a with
  | zero => simpa only [E0.rawAdd] using h
  | cons b t _ ih =>
    cases v with
    | zero => simp [L,ltb] at h
    | cons y v =>
      cases u with
      | zero =>
        simp only [E0.rawAdd]
        split
        · exact left _ _ (by assumption)
        · exact right _ (addLeft _ _ _)
      | cons x u =>
        simp only [E0.rawAdd]
        split
        next le =>
          have ly : b ≪ᵣ y := by
            rcases apart h with p|⟨rfl,_⟩
            · exact ltb_trans _ _ _ le p
            · exact le
          rw [ite_eq_left ly];exact h
        next =>
          split
          · exact left _ _ (by assumption)
          · exact right _ ih

def twice : R → R
  | .zero => .zero
  | .cons x t => .cons x (.cons x (twice t))

theorem doubleCNF (a : R) (p : isCNF a = true) : isCNF (twice a) = true := by
  induction a with
  | zero => rfl
  | cons x t _ ih =>
    have hx := E0.isCNF_tail p
    have hb := ih hx.2
    have h : isCNF (cons x (twice t)) = true := by
      cases t with
      | zero => exact hx.1
      | cons y u =>
        have n := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p).1).1
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨n,hx.1⟩,hb⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨by simp [ltb_irrefl],hx.1⟩,h⟩

theorem gap {x y : R} (h : x ≪ᵣ y) :
    E0.rawAdd (twice x) (cons zero zero) ≪ᵣ twice y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => cases h
    | cons b t =>
      cases b with
      | zero => exact right _ (show zero ≪ᵣ cons _ _ from rfl)
      | cons u v => exact left _ _ (show zero ≪ᵣ cons u v from rfl)
  | cons a u _ ih =>
    cases y with
    | zero => cases h
    | cons b v =>
      have r : E0.rawAdd (twice (cons a u)) (cons zero zero) =
        cons a (cons a (E0.rawAdd (twice u) (cons zero zero))) := by
        simp [twice,E0.rawAdd,ltb]
      rw [r,twice]
      rcases apart h with e|⟨rfl,e⟩
      · exact left _ _ e
      · exact right _ (right _ (ih e))

def double (a : E0) : E0 := ⟨twice a.val,doubleCNF _ a.property⟩
def merge (a b : E0) := a + double b
def mid (a b : E0) := a + (double b + 1)

theorem addStrict (a : E0) {b c : E0} (e : b < c) : a+b < a+c := addRight _ e
theorem ltOne (a : E0) : a < a+1 := addLeft _ _ _
theorem spare (a b : E0) : merge a b < mid a b := addStrict a (ltOne _)
theorem room (a : E0) {b c : E0} (e : b < c) : mid a b < merge a c :=
  addStrict a (gap e)
theorem below (a : E0) {b c : E0} (e : b < c) : merge a b < merge a c :=
  E0.lt_trans (spare _ _) (room a e)
theorem first (a b : E0) : a ≤ merge a b := by
  have p : merge a 0 = a := by
    apply Subtype.ext
    change E0.rawAdd a.val .zero = a.val
    cases a.val <;> rfl
  rcases E0.le_iff_lt_or_eq.mp (E0.zero_le b) with l|e
  · have t := below a l;rw [p] at t; exact E0.le_iff_lt_or_eq.mpr (.inl t)
  · rw [←e,p];exact E0.le_iff_lt_or_eq.mpr (.inr rfl)
theorem powStrict {a b : E0} (p : a < b) : E0.omegaPow a < E0.omegaPow b :=
  left _ _ p
theorem sweepRoom {a b c : E0} (l : a < c) (r : b < c) :
    merge (E0.omegaPow a) (E0.omegaPow b) < E0.omegaPow c := by
  change E0.rawAdd (cons a.val zero) (cons b.val (cons b.val zero)) ≪ᵣ cons c.val zero
  rw [E0.rawAdd]
  split
  · exact left _ _ r
  · exact left _ _ l

def rawTag : Nat → Nat → R
  | 0,b => (E0.ofNat b).val
  | a+1,b => cons E0.one.val (rawTag a b)

theorem finTail (n : Nat) : (E0.ofNat (n+1)).val = cons zero (E0.ofNat n).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change E0.rawAdd (E0.ofNat (n+1)).val (cons zero zero) = _
    rw [ih]
    simp only [E0.rawAdd,ltb,Bool.false_eq_true,ite_false]
    exact congrArg (cons zero) ih

theorem written (a b : Nat) : isCNF (rawTag a b) = true := by
  induction a with
  | zero => exact (E0.ofNat b).property
  | succ a ih =>
    rw [rawTag]
    have h : ∀ x y, rawTag a b = cons x y → ¬ E0.one.val ≪ᵣ x := by
      intro x y r
      cases a with
      | zero =>
        cases b with
        | zero => cases r
        | succ b =>
          rw [rawTag,finTail] at r
          cases r
          simp [L,ltb]
      | succ a =>
        rw [rawTag] at r
        cases r
        simp [L,ltb_irrefl]
    cases e : rawTag a b with
    | zero => rfl
    | cons x y =>
      rw [e] at ih
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨by simpa using h x y e,rfl⟩,ih⟩

def tag (a b : Nat) : E0 := ⟨rawTag a b,written a b⟩
theorem tagLT {a b x y : Nat} (h : a<x ∨ a=x ∧ b<y) : tag a b < tag x y := by
  change rawTag a b ≪ᵣ rawTag x y
  induction a generalizing x with
  | zero =>
    cases x with
    | zero =>
      rw [rawTag,rawTag]
      have hby : b<y := by omega
      induction y with
      | zero => omega
      | succ y ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hby) with e|e
        · rw [e];exact ltOne _
        · exact ltb_trans _ _ _ (ih (by omega) e) (ltOne _)
    | succ x =>
      cases b with
      | zero => rfl
      | succ b =>
        rw [rawTag,finTail,rawTag]
        exact left _ _ (show zero ≪ᵣ E0.one.val from rfl)
  | succ a ih =>
    cases x with
    | zero => omega
    | succ x =>
      rw [rawTag,rawTag]
      exact right _ (ih (by omega))
end PALogic.Spec.PA.Unary.Rank

/-! Rules with a single shared response index. Every active step has
strictly smaller child labels. Only Read changes the ground prefix. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary
open BeeperPA.Ordinal Rank

inductive Op where
  | read
  | alt (x y : G)
  | meet (x y : G)
  | choose (f : Nat → G) (n : Nat)
  | every (f : Nat → G)
  | cut (x : G)

def Op.enabled (c : Nat) (Γ : Seq) : Op → Prop
  | .read => True
  | .alt x y => G.pair false x y ∈ Γ
  | .meet x y => G.pair true x y ∈ Γ
  | .choose f _ => G.quant false f ∈ Γ
  | .every f => G.quant true f ∈ Γ
  | .cut x => ∃ j < c, Fits x j

def Op.extra (i : Nat) : Op → Seq
  | .read => []
  | .alt x y => [x,y]
  | .meet x y => if i=0 then [x] else [y]
  | .choose f n => [f n]
  | .every f => [f i]
  | .cut x => if i=0 then [x] else [x.rev]

def Op.after (w : List Nat) (i : Nat) : Op → List Nat
  | .read => w++[i]
  | _ => w

inductive Tagged (E : Edge) (c : Nat) : E0 → List Nat → Seq → Prop
  | win {a w Γ s x} : G.lit s x ∈ Γ → known E w s x → Tagged E c a w Γ
  | step {a w Γ} (r : Op) (ok : r.enabled c Γ) (h : Nat → E0)
      (decr : ∀ i, h i < a) (sub : ∀ i, Tagged E c (h i) (r.after w i) (r.extra i ++ Γ)) :
      Tagged E c a w Γ

variable {E : Edge} {c j : Nat} {a b v : E0} {w : List Nat} {Γ Δ : Seq} {r : Op} {x y : G}

theorem Tagged.relax (h : Tagged E c a w Γ) (e : a ≤ b) : Tagged E c b w Γ := by
  rcases E0.le_iff_lt_or_eq.mp e with e|rfl
  · cases h with
    | win z p => exact .win z p
    | step r k f lt t => exact .step r k f (fun i => E0.lt_trans (lt i) e) t
  · exact h

theorem Op.room (q : Γ ⊆ Δ) (h : r.enabled c Γ) : r.enabled c Δ := by
  cases r with
  | read | cut => exact h
  | alt | meet | choose | every => exact q h

theorem Tagged.weaken (h : Tagged E c a w Γ) (q : Γ ⊆ Δ) :
    Tagged E c a w Δ := by
  induction h generalizing Δ with
  | win z p => exact .win (q z) p
  | step r k f lt _ ih =>
    refine .step r (Op.room q k) f lt (fun i => ih i ?_)
    intro x e
    exact List.mem_append.mpr ((List.mem_append.mp e).imp_right fun z => q z)

theorem remains {s t} (h : known E w s t) (i : Nat) : known E (w++[i]) s t := by
  have old (j x : Nat) (e : w[j]? = some x) : (w++[i])[j]? = some x := by
    have l := (List.getElem?_eq_some_iff.mp e).choose
    rw [List.getElem?_append_left l,e]
  cases t with
  | fact => exact h
  | cell =>
    obtain ⟨x,z,t⟩ := h
    exact ⟨x,old _ _ z,t⟩
  | drop =>
    obtain ⟨x,y,z,q,f⟩ := h
    exact ⟨x,y,old _ _ z,old _ _ q,f⟩

theorem contradicts {s t} (h : known E w s t) (u : known E w (!s) t) : False := by
  cases t with
  | fact => cases s <;> simp [known] at * <;> simp_all
  | cell =>
    obtain ⟨x,z,f⟩ := h
    obtain ⟨y,q,g⟩ := u
    cases Option.some.inj (z.symm.trans q)
    cases s <;> simp_all
  | drop =>
    obtain ⟨x,y,z,q,f⟩ := h
    obtain ⟨t,v,p,r,g⟩ := u
    cases Option.some.inj (z.symm.trans p)
    cases Option.some.inj (q.symm.trans r)
    cases s <;> simp_all

/-- The left side of a cut must consume the very reply chosen on the right. -/
theorem Tagged.fix (h : Tagged E c a w Γ) (i : Nat) : Tagged E c a (w++[i]) Γ := by
  induction h with
  | win z p => exact .win z (remains p i)
  | step r k f lt t ih =>
    cases r with
    | read => exact (t i).relax (E0.le_iff_lt_or_eq.mpr (.inl (lt i)))
    | alt | meet | every | choose | cut => exact .step _ k f lt ih

theorem Tagged.push (p : Tagged E c a w (x::Γ)) (l : Seq) :
    Tagged E c a w (x::(l++Γ)) := by
  apply p.weaken
  intro t e
  exact List.mem_cons.mpr ((List.mem_cons.mp e).imp_right fun z => List.mem_append_right _ z)

theorem Tagged.enter (p : Tagged E c a w (x::Γ)) (r : Op) (i : Nat) :
    Tagged E c a (r.after w i) (x::(r.extra i++Γ)) := by
  have z := p.push (r.extra i)
  cases r with
  | read => exact z.fix i
  | alt | meet | every | choose | cut => exact z

theorem Tagged.cut (f : Fits x j) (e : j<c) (u : a<v) (t : b<v)
    (p : Tagged E c a w (x::Γ)) (q : Tagged E c b w (x.rev::Γ)) :
    Tagged E c v w Γ := by
  refine .step (.cut x) ⟨j,e,f⟩ (fun i => if i=0 then a else b) ?_ ?_
  · intro i; split <;> assumption
  intro i
  by_cases h : i=0
  · simpa [Op.after,Op.extra,h] using p
  · simpa [Op.after,Op.extra,h] using q

theorem initial {d m n : Nat} (h : Raw E d m n w Γ) :
    Tagged E (d+1) (tag m n) w Γ := by
  induction h with
  | close z p => exact .win z p
  | @read a b w Γ _ ih =>
    exact .step .read trivial (fun _ => tag a b) (fun _ => tagLT (by omega)) ih
  | @either a b w Γ x y e _ ih =>
    exact .step (.alt x y) e (fun _ => tag a b) (fun _ => tagLT (by omega)) (fun _ => ih)
  | @both a b w Γ x y e _ _ ih jh =>
    refine .step (.meet x y) e (fun _ => tag a b) (fun _ => tagLT (by omega)) ?_
    intro i
    by_cases h : i=0
    · simpa [Op.after,Op.extra,h] using ih
    · simpa [Op.after,Op.extra,h] using jh
  | @choose a b w Γ f e i _ ih =>
    exact .step (.choose f i) e (fun _ => tag a b) (fun _ => tagLT (by omega)) (fun _ => ih)
  | @every a w Γ f e z _ ih =>
    exact .step (.every f) e (fun i => tag a (z i)) (fun _ => tagLT (by omega)) ih
  | cut f _ _ ih jh =>
    exact Tagged.cut f (Nat.lt_succ_self _) (tagLT (by omega))
      (tagLT (by omega)) ih jh
  | copy e _ ih => exact ih.relax (E0.le_iff_lt_or_eq.mpr (.inl (tagLT e)))

end PALogic.Spec.PA.Unary

set_option autoImplicit false
namespace PALogic.Spec.PA.Unary
open BeeperPA.Ordinal Rank

inductive Retain (E : Edge) (w : List Nat) (Γ : Seq) : G → Prop
  | keep {x} : x ∈ Γ → Retain E w Γ x
  | drop {s y} : known E w (!s) y → Retain E w Γ (.lit s y)
  | fst {x y} : x ∈ Γ → Retain E w Γ (.pair true x y)
  | snd {x y} : y ∈ Γ → Retain E w Γ (.pair true x y)
  | instanceAt {f : Nat → G} (i : Nat) : f i ∈ Γ → Retain E w Γ (.quant true f)

variable {E : Edge} {w : List Nat} {Γ Δ : Seq} {x y : G} {r : Op}
  {c : Nat} {a : E0} {f : Nat → G}

theorem Retain.shift (p : Retain E w Γ x) (r : Op) (i : Nat) :
    Retain E (r.after w i) (r.extra i++Γ) x := by
  cases p with
  | keep e => exact .keep (List.mem_append_right _ e)
  | fst e => exact .fst (List.mem_append_right _ e)
  | snd e => exact .snd (List.mem_append_right _ e)
  | instanceAt n e => exact .instanceAt n (List.mem_append_right _ e)
  | drop e =>
    apply Retain.drop
    cases r with
    | read => exact remains e i
    | alt | meet | every | choose | cut => exact e

theorem replaced (h : ∀ g ∈ Δ, Retain E w Γ g) (e : r.enabled c Δ) :
    r.enabled c Γ ∨ ∃ i, r.extra i ⊆ Γ := by
  cases r with
  | read => exact .inl e
  | cut => exact .inl e
  | alt x y =>
    cases h (.pair false x y) e
    exact .inl (by assumption)
  | choose f n =>
    cases h (.quant false f) e
    exact .inl (by assumption)
  | meet x y =>
    cases h (.pair true x y) e with
    | keep z => exact .inl z
    | fst z => exact .inr ⟨0,by simp [Op.extra,z]⟩
    | snd z => exact .inr ⟨1,by simp [Op.extra,z]⟩
  | every f =>
    cases h (.quant true f) e with
    | keep z => exact .inl z
    | instanceAt n z => exact .inr ⟨n,by simp [Op.extra,z]⟩

theorem Tagged.replace (p : Tagged E c a w Δ) (h : ∀ x ∈ Δ, Retain E w Γ x) :
    Tagged E c a w Γ := by
  induction p generalizing Γ with
  | win e z =>
    cases h _ e with
    | keep t => exact .win t z
    | drop t => exact (contradicts z t).elim
  | @step a w Δ r e g dec _ ih =>
    rcases replaced h e with k|⟨i,u⟩
    · refine .step r k g dec ?_
      intro i
      apply ih i
      intro x z
      rcases List.mem_append.mp z with l|l
      · exact .keep (List.mem_append_left _ l)
      · exact (h x l).shift r i
    · by_cases hr : r = .read
      · subst r
        refine .step .read trivial g dec ?_
        intro j
        apply ih j
        intro x z
        exact (h x z).shift .read j
      have a' : r.after w i = w := by cases r <;> simp_all [Op.after]
      have b' : ∀ x ∈ r.extra i++Δ, Retain E (r.after w i) Γ x := by
        rw [a']
        intro x z
        rcases List.mem_append.mp z with l|l
        · exact .keep (u l)
        · exact h x l
      have z := (ih i b').relax (E0.le_iff_lt_or_eq.mpr (.inl (dec i)))
      rw [a'] at z
      exact z

theorem Tagged.swap (p : Tagged E c a w (x::Δ)) (f : Retain E w Γ x)
    (h : Δ ⊆ Γ) : Tagged E c a w Γ := by
  apply p.replace
  intro y e
  rcases List.mem_cons.mp e with rfl|e
  · exact f
  · exact .keep (h e)

theorem Tagged.deletion {s t} (p : Tagged E c a w (.lit s t::Γ))
    (q : known E w (!s) t) : Tagged E c a w Γ :=
  p.swap (.drop q) (List.Subset.refl _)

theorem Tagged.fst (p : Tagged E c a w (.pair true x y::Γ)) :
    Tagged E c a w (x::Γ) :=
  p.swap (.fst List.mem_cons_self) (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Tagged.snd (p : Tagged E c a w (.pair true x y::Γ)) :
    Tagged E c a w (y::Γ) :=
  p.swap (.snd List.mem_cons_self) (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Tagged.pick (p : Tagged E c a w (.quant true f::Γ)) (n : Nat) :
    Tagged E c a w (f n::Γ) :=
  p.swap (.instanceAt n List.mem_cons_self) (List.subset_cons_of_subset _ (List.Subset.refl _))

end PALogic.Spec.PA.Unary

/-! A cut on depth c is replaced by cuts strictly below c, with bound
α + double(β). The right proof is the structural recursion argument.
Read uses the same actual child in both premises. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary
open BeeperPA.Ordinal Rank
variable {E : Edge} {w : List Nat} {Γ Δ : Seq} {x y : G} {r : Op}
  {c : Nat} {a b : E0} {f : Nat → G}

inductive Positive : G → Prop
  | literal (s : Bool) (t : Atom) : Positive (.lit s t)
  | meet (x y : G) : Positive (.pair true x y)
  | every (f : Nat → G) : Positive (.quant true f)

inductive Principal : G → Op → Prop
  | pair (x y : G) : Principal (.pair true x y) (.alt x.rev y.rev)
  | quant (f : Nat → G) (n : Nat) :
      Principal (.quant true f) (.choose (fun i => (f i).rev) n)

theorem principalCase (side : Positive x)
    (h : ∀ z ∈ Δ, z ∈ Γ ∨ z = x.rev) (e : r.enabled c Δ) :
    r.enabled c Γ ∨ Principal x r := by
  cases r with
  | read | cut => exact .inl e
  | alt p q =>
    rcases h (.pair false p q) e with t|t
    · exact .inl t
    cases side with
    | literal | every => cases t
    | meet => cases t; exact .inr (.pair _ _)
  | meet p q =>
    rcases h (.pair true p q) e with t|t
    · exact .inl t
    cases side <;> cases t
  | choose f n =>
    rcases h (.quant false f) e with t|t
    · exact .inl t
    cases side with
    | literal | meet => cases t
    | every => cases t; exact .inr (.quant _ _)
  | every f =>
    rcases h (.quant true f) e with t|t
    · exact .inl t
    cases side <;> cases t

theorem cleanLeft {s t} (p : Tagged E c a w (x::Γ))
    (e : G.lit s t = x.rev) (k : known E w s t) : Tagged E c a w Γ := by
  have u : x = G.lit (!s) t := by simpa only [G.flip,G.rev] using congrArg G.rev e.symm
  rw [u] at p
  exact p.deletion (by simpa using k)

theorem leftSpare (a b : E0) : a < mid a b := by
  rcases E0.le_iff_lt_or_eq.mp (Rank.first a b) with h|h
  · exact E0.lt_trans h (spare _ _)
  · have r := spare a b; rw [←h] at r;exact r

theorem principalCut (fit : Fits x c) (p : Tagged E c a w (x::Γ))
    (op : Principal x r) {t : E0} (e : t<b)
    (q : Tagged E c (merge a t) (r.after w 0) (r.extra 0++Γ)) :
    Tagged E c (merge a b) w Γ := by
  cases op with
  | pair x y =>
    cases fit with
    | binary _ fx fy =>
      have j := Tagged.cut fx (Nat.lt_succ_self _) (leftSpare a t) (spare a t)
        (p.fst.push [y.rev]) q
      exact Tagged.cut fy (Nat.lt_succ_self _) (E0.lt_trans (leftSpare a t) (room a e))
        (room a e) p.snd j
  | quant f n =>
    cases fit with
    | bind _ g =>
      exact Tagged.cut (g n) (Nat.lt_succ_self _)
        (E0.lt_trans (leftSpare a t) (room a e)) (below a e) (p.pick n) q

theorem reduce (side : Positive x) (fit : Fits x c) (v : Tagged E c b w Δ)
    (h : ∀ z ∈ Δ, z ∈ Γ ∨ z = x.rev) (p : Tagged E c a w (x::Γ)) :
    Tagged E c (merge a b) w Γ := by
  induction v generalizing Γ with
  | @win b w Δ s t lit k =>
    rcases h _ lit with g|g
    · exact .win g k
    · exact (cleanLeft p g k).relax (Rank.first _ _)
  | @step b w Δ r e g dec _ ih =>
    have l (i : Nat) : Tagged E c (merge a (g i)) (r.after w i) (r.extra i++Γ) := by
      refine ih i ?_ (p.enter r i)
      intro z t
      rcases List.mem_append.mp t with u|u
      · exact .inl (List.mem_append_left _ u)
      · exact (h z u).imp_left (List.mem_append_right _)
    rcases principalCase side h e with z|z
    · exact .step r z (fun i => merge a (g i)) (fun i => below a (dec i)) l
    · exact principalCut fit p z (dec 0) (l 0)

theorem oriented (side : Positive x) (fit : Fits x c)
    (p : Tagged E c a w (x::Γ)) (v : Tagged E c b w (x.rev::Γ)) :
    Tagged E c (merge a b) w Γ := by
  apply reduce side fit v _ p
  intro z t
  exact (List.mem_cons.mp t).symm

theorem polar (x : G) : Positive x ∨ Positive x.rev := by
  cases x with
  | lit => exact .inl (.literal _ _)
  | pair b x y =>
    cases b
    · exact .inr (.meet _ _)
    · exact .inl (.meet _ _)
  | quant b f =>
    cases b
    · exact .inr (.every _)
    · exact .inl (.every _)

theorem cleanAt {t : E0} (fit : Fits x c) (ha : a<t) (hb : b<t)
    (p : Tagged E c (E0.omegaPow a) w (x::Γ))
    (q : Tagged E c (E0.omegaPow b) w (x.rev::Γ)) :
    Tagged E c (E0.omegaPow t) w Γ := by
  rcases polar x with e|e
  · exact (oriented e fit p q).relax (E0.le_iff_lt_or_eq.mpr (.inl (sweepRoom ha hb)))
  · exact (oriented e fit.flip q (by rw [G.flip];exact p)).relax
      (E0.le_iff_lt_or_eq.mpr (.inl (sweepRoom hb ha)))

theorem sweep (p : Tagged E (c+1) a w Γ) : Tagged E c (E0.omegaPow a) w Γ := by
  induction p with
  | win z h => exact .win z h
  | @step t w Γ r e g dec _ ih =>
    by_cases h : ∃ x, r = .cut x
    · obtain ⟨z,rfl⟩ := h
      obtain ⟨u,hu,f⟩ := e
      exact cleanAt (f.more (Nat.le_of_lt_succ hu)) (dec 0) (dec 1) (ih 0) (ih 1)
    have u : r.enabled c Γ := by
      cases r with
      | cut x => exact (h ⟨x,rfl⟩).elim
      | read | meet | alt | choose | every => exact e
    exact .step r u (fun i => E0.omegaPow (g i)) (fun i => powStrict (dec i)) ih

def tower : Nat → E0 → E0
  | 0,t => t
  | n+1,t => tower n (E0.omegaPow t)

theorem clean (p : Tagged E c a w Γ) : Tagged E 0 (tower c a) w Γ := by
  induction c generalizing a with
  | zero => exact p
  | succ c ih => exact ih (sweep p)

theorem produce {e : PA.Form} {ρ : Env} (h : Derives (TI e)) (d : Directed E e ρ) :
    ∃ n, ∀ w, Tagged E 0 (tower (n+1) (tag n 0)) w [goal] := by
  obtain ⟨n,p⟩ := readOut h d
  exact ⟨n,fun w => clean (initial (p w))⟩

end PALogic.Spec.PA.Unary
