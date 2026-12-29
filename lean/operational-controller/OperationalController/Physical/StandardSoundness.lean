import OperationalController.Physical.RelayCore
import GuardedSequent.CutProof.InternalProof
import GuardedSequent.Certificate.Printer
import FiniteOrderAnalysis.Internal.ApertureChecked
import SourceProofTransport.Source.StockGroundTarget
import GuardedSequent.CutProof.InternalCut
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Standard
open Z3Source RichGentzen
open Aperture.Model (D)
open Aperture

abbrev Value := (s : SortTy) → D s
abbrev Params := Nat → Nat → Value
abbrev Stack := Nat → Value

def box (s : SortTy) (x : D s) : Value :=
  fun t => if h : s = t then h ▸ x else Model.empty t

theorem unbox (s : SortTy) (x : D s) : box s x s = x := by simp [box]

def applyTo (u v : Value) := ∃ s : SortTy, (u (.set s)) (v s)

theorem applied (s : SortTy) (f : D s → Prop) (a : Value) :
    applyTo (box (.set s) f) a ↔ f (a s) := by
  constructor
  · rintro ⟨t,h⟩
    by_cases e : s = t
    · subst t
      rwa [unbox] at h
    · simp [box,e,Model.empty] at h
  · intro h
    exact ⟨s,by rw [unbox]; exact h⟩

def push (x : Value) (σ : Stack) : Stack
  | 0 => x
  | i+1 => σ i

def lit (x : Nat) := box .nat x
def objVal (v : Value) : Value × Prop := (v,False)
def propVal (a : Prop) : Value × Prop := (Model.empty,a)

def eval (r : Params) (σ : Stack) : E → Value × Prop
  | .slot i => objVal (σ i)
  | .p s i => objVal (r s i)
  | .zero => objVal (lit 0)
  | .succ x => objVal (lit (Nat.succ ((eval r σ x).1 .nat)))
  | .add x y => objVal (lit ((eval r σ x).1 .nat + (eval r σ y).1 .nat))
  | .mul x y => objVal (lit ((eval r σ x).1 .nat * (eval r σ y).1 .nat))
  | .abs i a =>
    let s := SortTy.ofLevel i
    objVal (box (.set s) (fun x => (eval r (push (box s x) σ) a).2))
  | .bot => propVal False
  | .eq x y => propVal ((eval r σ x).1 .nat = (eval r σ y).1 .nat)
  | .ap f x => propVal (applyTo (eval r σ f).1 (eval r σ x).1)
  | .neg a => propVal (¬(eval r σ a).2)
  | .conj a b => propVal ((eval r σ a).2 ∧ (eval r σ b).2)
  | .all i a =>
    let s := SortTy.ofLevel i
    propVal (∀ x : D s, (eval r (push (box s x) σ) a).2)

def env (ρ : Model.Env) : Params :=
  fun i j => box (SortTy.ofLevel i) (ρ (SortTy.ofLevel i) j)

theorem parameter (ρ : Model.Env) (s : SortTy) (n : Nat) :
    env ρ s.level n = box s (ρ s n) := by rw [env,fromLevel]

abbrev truth (r : Params) (σ : Stack) (a : E) := (eval r σ a).2
abbrev val (r : Params) (σ : Stack) (a : E) := (eval r σ a).1
abbrev nat (r : Params) (σ : Stack) (a : E) := val r σ a .nat
def blank : Stack := fun _ => Model.empty

theorem arr (r : Params) (σ : Stack) (a b : E) :
    truth r σ (.arr a b) ↔ (truth r σ a → truth r σ b) := by
  change (¬ (truth r σ a ∧ ¬truth r σ b)) ↔ _
  simp

theorem bi (r : Params) (σ : Stack) (a b : E) :
    truth r σ (.iff a b) ↔ (truth r σ a ↔ truth r σ b) := by
  change (truth r σ (.arr a b) ∧ truth r σ (.arr b a)) ↔ _
  rw [arr,arr]
  exact ⟨fun v => ⟨v.1,v.2⟩,fun v => ⟨v.mp,v.mpr⟩⟩

theorem every (r : Params) (σ : Stack) (s : SortTy) (a : E) :
    truth r σ (.all s.level a) ↔ ∀ x : D s, truth r (push (box s x) σ) a := by
  simp only [truth,eval,propVal]
  rw [fromLevel]

theorem someVal (r : Params) (σ : Stack) (s : SortTy) (a : E) :
    truth r σ (.ex s.level a) ↔ ∃ x : D s, truth r (push (box s x) σ) a := by
  change (¬ truth r σ (.all s.level (.neg a))) ↔ _
  rw [every]
  change (¬ ∀ x : D s, ¬ truth r (push (box s x) σ) a) ↔ _
  simp

#print axioms applied
#print axioms every
end StockSponsor.Live.Gentzen.Standard

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Standard
open RichGentzen
open StockGroundTarget (ClosedAt)

variable {a t : E} {k i n d : Nat} {σ τ : Stack} {r q : Params}

theorem free (a : E) (σ : Stack) (e : ∀ s j, j < a.roof → r s j = q s j) :
    eval r σ a = eval q σ a := by
  induction a generalizing σ with
  | p s j => exact congrArg objVal (e s j (Nat.lt_succ_self _))
  | zero | slot | bot => rfl
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih =>
    simp only [eval,fun σ => ih σ e]
  | add _ _ ih jh | mul _ _ ih jh | conj _ _ ih jh | ap _ _ ih jh | eq _ _ ih jh =>
    simp only [E.roof] at e
    simp only [eval,ih _ (fun s j l => e s j (Nat.lt_of_lt_of_le l (Nat.le_max_left _ _))),
      jh _ (fun s j l => e s j (Nat.lt_of_lt_of_le l (Nat.le_max_right _ _)))]

theorem slots (r : Params) (c : ClosedAt d a) (e : ∀ j, j < d → σ j = τ j) :
    eval r σ a = eval r τ a := by
  induction a generalizing d σ τ with
  | slot j => exact congrArg objVal (e j c)
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [eval,ih c e]
  | abs _ _ ih | all _ _ ih =>
    have h (x : Value) : ∀ j, j < d+1 → push x σ j = push x τ j := by
      intro j l
      cases j with
      | zero => rfl
      | succ j => exact e _ (Nat.lt_of_succ_lt_succ l)
    simp only [eval,fun x => ih (d := d+1) c (h x)]
  | add _ _ ih jh | mul _ _ ih jh | conj _ _ ih jh | ap _ _ ih jh | eq _ _ ih jh =>
    simp only [ClosedAt] at c
    simp only [eval,ih c.1 e,jh c.2 e]

def overwrite (d : Nat) (x : Value) (σ : Stack) : Stack := fun j => if j = d then x else σ j

theorem under (x y : Value) (σ : Stack) (d : Nat) :
    overwrite (d+1) x (push y σ) = push y (overwrite d x σ) := by
  funext j
  cases j <;> simp [overwrite,push]

theorem place (r : Params) (h : OK k [] t (.obj i)) (d : Nat) (σ : Stack) (a : E) :
    eval r σ (E.plug t d a) = eval r (overwrite d (val r blank t) σ) a := by
  have b (σ : Stack) : eval r σ t = objVal (val r blank t) := by
    rw [slots (τ := blank) r (StockGroundTarget.closedOfOK h) (by simp)]
    cases h <;> rfl
  induction a generalizing d σ with
  | slot j =>
    simp only [E.plug]
    split <;> rename_i e
    · simp only [b,eval,overwrite,e,ite_true]
    · simp only [eval,overwrite,e,ite_false]
  | _ => simp_all only [E.plug,eval,under]

theorem plug (r : Params) (h : OK k [] t (.obj i)) (a : E) :
    eval r blank (E.plug t 0 a) = eval r (push (val r blank t) blank) a := by
  rw [place r h]
  have e (x : Value) : overwrite 0 x blank = push x blank := by
    funext j
    cases j <;> rfl
  rw [e]

def skipAt (d : Nat) (σ : Stack) : Stack := fun j => if j < d then σ j else σ (j+1)

theorem skipAt_more (x : Value) (σ : Stack) (d : Nat) :
    skipAt (d+1) (push x σ) = push x (skipAt d σ) := by
  funext j
  cases j <;> simp [skipAt,push]

theorem lift_aux (r : Params) (d : Nat) (σ : Stack) (a : E) :
    eval r σ (a.up d) = eval r (skipAt d σ) a := by
  induction a generalizing d σ with
  | slot j =>
    simp only [E.up]
    split <;> rename_i e <;> simp [e,eval,skipAt]
  | _ => simp_all only [E.up,eval,skipAt_more]

theorem lift (r : Params) (σ : Stack) (x : Value) (a : E) :
    eval r (push x σ) (a.up 0) = eval r σ a := by
  rw [lift_aux]
  have e : skipAt 0 (push x σ) = σ := by funext j; rfl
  rw [e]

#print axioms free
#print axioms plug
#print axioms lift
end StockSponsor.Live.Gentzen.Standard

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Standard
open RichGentzen Signed Z3Source
open Aperture.Model (D)

variable {a b t : E} {k i n : Nat} {C : Br} {r q : Params} {m : Signed}

def Legal (r : Params) :=
  ∀ i j, ∃ v : D (SortTy.ofLevel i), r i j = box (SortTy.ofLevel i) v

theorem coded (l : Legal r) (h : OK k [] t (.obj i)) :
    ∃ v : D (SortTy.ofLevel i), val r blank t = box (SortTy.ofLevel i) v := by
  cases h with
  | slot e => contradiction
  | p => exact l _ _
  | zero => exact ⟨Nat.zero,rfl⟩
  | succ => exact ⟨Nat.succ _,rfl⟩
  | add => exact ⟨Nat.add _ _,rfl⟩
  | mul => exact ⟨Nat.mul _ _,rfl⟩
  | abs => exact ⟨fun _ => _,rfl⟩

theorem useAll (l : Legal r) (h : OK k [] t (.obj i))
    (v : truth r blank (.all i a)) : truth r blank (E.plug t 0 a) := by
  obtain ⟨x,e⟩ := coded l h
  unfold truth
  rw [plug r h,e]
  exact v x

theorem useAbs (l : Legal r) (h : OK k [] t (.obj i)) (a : E) :
    truth r blank (.ap (.abs i a) t) ↔ truth r blank (E.plug t 0 a) := by
  obtain ⟨x,e⟩ := coded l h
  change applyTo (box (.set (SortTy.ofLevel i))
    (fun x => truth r (push (box _ x) blank) a)) (val r blank t) ↔ _
  rw [applied,e,unbox]
  unfold truth
  rw [plug r h,e]

def atSign (r : Params) : Signed → Prop
  | pos a => truth r blank a
  | neg a => ¬ truth r blank a

def Holds (r : Params) (C : Br) := ∀ m ∈ C, atSign r m

theorem Holds.cons (h : Holds r C) (v : atSign r m) : Holds r (m::C) := by
  intro t e
  rcases List.mem_cons.mp e with rfl|b
  · exact v
  exact h _ b

theorem Holds.transport (h : Holds r C) (b : bound C ≤ n)
    (w : ∀ s j, j < n → r s j = q s j) : Holds q C := by
  induction C with
  | nil => simp [Holds]
  | cons m C ih =>
    have d : bound C ≤ n := by cases m <;> simp only [bound] at b <;> omega
    apply (ih (fun _ u => h _ (List.mem_cons_of_mem _ u)) d).cons
    have t := h _ List.mem_cons_self
    cases m with
    | pos a | neg a =>
      simp only [bound] at b
      have v := free a blank (r:=r) (q:=q) (fun s j e => w s j (by omega))
      simpa only [atSign,truth,v] using t

theorem fresh (l : Legal r) (h : Holds r C) (u : neg (.all i a) ∈ C)
    (b : bound C ≤ n) (d : i < k) :
    ∃ q, Legal q ∧ Holds q (neg (E.plug (.p i n) 0 a)::C) := by
  have negated : ¬ ∀ x : D (SortTy.ofLevel i),
      truth r (push (box _ x) blank) a := h _ u
  obtain ⟨x,hx⟩ := Classical.not_forall.mp negated
  let q : Params := fun s j => if s = i ∧ j = n then box (SortTy.ofLevel i) x else r s j
  have e : ∀ s j, j < n → r s j = q s j := by
    intro s j v
    simp [q,Nat.ne_of_lt v]
  refine ⟨q,?_,(h.transport b e).cons ?_⟩
  · intro s j
    by_cases eq : s = i ∧ j = n
    · obtain ⟨rfl,rfl⟩ := eq
      exact ⟨x,by simp [q]⟩
    · simpa only [q,eq,ite_false] using l s j
  · have z : val q blank (.p i n) = box (SortTy.ofLevel i) x := by
      change q i n = _
      simp [q]
    change ¬ (eval q blank _).2
    rw [plug q (OK.p d),z,←free a _ (r:=r) (q:=q)
      (fun s j l => e s j (Nat.lt_of_lt_of_le l (Internal.room u b)))]
    exact hx

#print axioms useAbs
#print axioms fresh
end StockSponsor.Live.Gentzen.Standard

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Standard
open RichGentzen Signed
open RichGentzen.Internal (Sorted opened Proof)
variable {k i : Nat} {C : Br} {r : Params} {a t x y : E}

theorem succ (r : Params) (x : E) :
    nat r blank (.succ x) = Nat.succ (nat r blank x) := rfl
theorem plus (r : Params) (x y : E) :
    nat r blank (.add x y) = nat r blank x + nat r blank y := rfl
theorem times (r : Params) (x y : E) :
    nat r blank (.mul x y) = nat r blank x * nat r blank y := rfl
theorem zero (r : Params) : nat r blank .zero = 0 := rfl

theorem equation (h : Holds r C) (d : NumEq k C x y) : nat r blank x = nat r blank y := by
  induction d with
  | hyp e => exact h _ e
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | inj _ ih => rw [succ,succ] at ih; exact Nat.succ.inj ih
  | succ _ ih => rw [succ,succ,ih]
  | add _ _ ih jh => rw [plus,plus,ih,jh]
  | mul _ _ ih jh => rw [times,times,ih,jh]
  | addZ | addS | mulZ | mulS => simp only [plus,times,succ,zero,Nat.add_zero,
      Nat.add_succ,Nat.mul_zero,Nat.mul_succ]

theorem beta (l : Legal r) (w : OK k [] (.ap (.abs i a) t) .fm) :
    OK k [] (E.plug t 0 a) .fm ∧
    (truth r blank (.ap (.abs i a) t) ↔ truth r blank (E.plug t 0 a)) := by
  cases w with
  | ap u v =>
    cases u with
    | abs _ e => exact ⟨RichGentzen.Internal.opened e v,useAbs l v a⟩

theorem sound (d : Proof k C) (w : Sorted k C) (l : Legal r) (h : Holds r C) : False := by
  induction d generalizing r with
  | bot m => exact h _ m
  | clash u v => exact h _ v (h _ u)
  | clashE u v => exact h _ v (equation h u)
  | impossible e =>
    have q := equation h e
    rw [succ,zero] at q
    contradiction
  | @notT _ a m _ ih =>
    have u : OK k [] (.neg a) .fm := w _ m
    cases u with
    | neg e => exact ih (w.moreNeg e) l (h.cons (h (pos (.neg a)) m))
  | @notF _ a m _ ih =>
    have u : OK k [] (.neg a) .fm := w _ m
    cases u with
    | neg e => exact ih (w.morePos e) l (h.cons (Classical.byContradiction (h _ m)))
  | @andT _ a b m _ ih =>
    have u : OK k [] (.conj a b) .fm := w _ m
    cases u with
    | conj e f =>
      have v : truth r blank a ∧ truth r blank b := h _ m
      exact ih ((w.morePos f).morePos e) l ((h.cons (m:=pos b) v.2).cons v.1)
  | @andF _ a b m _ _ ih jh =>
    have u : OK k [] (.conj a b) .fm := w _ m
    cases u with
    | conj e f =>
      apply h _ m
      exact ⟨Classical.byContradiction fun z => ih (w.moreNeg e) l (h.cons z),
        Classical.byContradiction fun z => jh (w.moreNeg f) l (h.cons z)⟩
  | @allT _ i a t m v _ ih =>
    have u : OK k [] (.all i a) .fm := w _ m
    cases u with
    | all _ e => exact ih (w.morePos (RichGentzen.Internal.opened e v)) l (h.cons (useAll l v (h _ m)))
  | @fresh _ i a n m b _ ih =>
    have u : OK k [] (.all i a) .fm := w _ m
    cases u with
    | all z e =>
      obtain ⟨_,v,g⟩ := fresh l h m b z
      exact ih (w.moreNeg (RichGentzen.Internal.opened e (.p z))) v g
  | @betaT _ i a t m _ ih =>
    have u := beta l (show OK k [] (.ap (.abs i a) t) .fm from w _ m)
    exact ih (w.morePos u.1) l (h.cons (u.2.mp (h _ m)))
  | @betaF _ i a t m _ ih =>
    have u := beta l (show OK k [] (.ap (.abs i a) t) .fm from w _ m)
    exact ih (w.moreNeg u.1) l (h.cons (fun z => h _ m (u.2.mpr z)))
  | thin e _ ih => exact ih (fun _ v => w _ (e v)) l (fun _ v => h _ (e v))
  | cut e _ _ ih jh =>
    exact ih (w.moreNeg e) l (h.cons (fun z => jh (w.morePos e) l (h.cons z)))

theorem audited {t : Tree} (d : t.audit k C = true) (l : Legal r) : ¬ Holds r C := by
  obtain ⟨w,u⟩ := (Bool.and_eq_true _ _).mp d
  exact sound (Internal.includeCF (Tree.sound u)) (well_iff.mp w) l

#print axioms sound
#print axioms audited
end StockSponsor.Live.Gentzen.Standard

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Standard
open RichGentzen Z3Source
open Aperture.Model (D)
variable {r : Params} {σ : Stack} {w x y : E}

theorem up (r : Params) (σ : Stack) (v : Value) (a : E) :
    val r (push v σ) (a.up 0) = val r σ a :=
  congrArg Prod.fst (lift ..)

theorem up2 (r : Params) (σ : Stack) (u v : Value) (a : E) :
    val r (push v (push u σ)) a.up2 = val r σ a := by
  rw [E.up2,up,up]

theorem member (r : Params) (σ : Stack) (a b : E) :
    truth r σ (.ap a b) ↔ applyTo (val r σ a) (val r σ b) := Iff.rfl

theorem and (r : Params) (σ : Stack) (a b : E) :
    truth r σ (.conj a b) ↔ truth r σ a ∧ truth r σ b := Iff.rfl

theorem slot0 (r : Params) (σ : Stack) (v : Value) :
    val r (push v σ) (.slot 0) = v := rfl

theorem slot1 (r : Params) (σ : Stack) (u v : Value) :
    val r (push v (push u σ)) (.slot 1) = u := rfl

theorem every_num (r : Params) (σ : Stack) (a : E) :
    truth r σ (.all 0 a) ↔ ∀ n : Nat, truth r (push (lit n) σ) a :=
  every r σ .nat a

theorem every_set (r : Params) (σ : Stack) (a : E) :
    truth r σ (.all 1 a) ↔ ∀ P : Nat → Prop, truth r (push (box .real P) σ) a :=
  every r σ .real a

theorem inductive_set {P : Nat → Prop} (h : val r σ w = box .real P)
    (a : truth r σ (.induct w)) : ∀ n : Nat, P n := by
  rw [E.induct,and,member,h,applied,every_num] at a
  intro n
  induction n with
  | zero => exact a.1
  | succ n ih =>
    have q := a.2 n
    rw [arr,member,up,h,applied,slot0,lit,unbox,member,up,h,applied] at q
    exact q ih

theorem number (r : Params) (σ : Stack) (a : E) : truth r σ (.number a) := by
  rw [E.number,every_set]
  intro P
  rw [arr,and,member,slot0,applied]
  intro h
  exact inductive_set (slot0 _ _ _) h.2 _

theorem equality (s : SortTy) {X Y : D s} (a : val r σ x = box s X)
    (b : val r σ y = box s Y) : truth r σ (.equality s x y) ↔ X = Y := by
  induction s generalizing σ x y with
  | nat =>
    rw [E.equality,and,and,iff_true_intro (number _ _ _),true_and,
      iff_true_intro (number _ _ _),true_and]
    change val r σ x .nat = val r σ y .nat ↔ _
    rw [a,b,unbox,unbox]
  | set s ih =>
    rw [E.equality,every]
    constructor
    · intro e
      funext i
      have u := e i
      rw [every] at u
      have v := u i
      rw [arr,ih (slot1 ..) (slot0 ..),bi,member,member,up2,up2,a,b,applied,applied,
        slot1,slot0,unbox] at v
      exact propext (v rfl)
    · rintro rfl i
      rw [every]
      intro j
      rw [arr,ih (slot1 ..) (slot0 ..),bi,member,member,up2,up2,a,b,applied,applied,
        slot1,slot0,unbox,unbox]
      intro e
      rw [e]

theorem guard (s : SortTy) {X : D s} (a : val r σ x = box s X) :
    truth r σ (.guard s x) := by
  cases s with
  | nat => exact number r σ x
  | set s => exact (equality _ a a).mpr rfl

#print axioms number
#print axioms equality
#print axioms guard
end StockSponsor.Live.Gentzen.Standard

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Standard
open RichGentzen Signed Z3Source Aperture

def Agrees (r : Params) (σ : Stack) (ν : RichGentzen.Names) (ρ : Model.Env) :=
  ∀ s j, val r σ (ν s j) = box s (ρ s j)

variable {r : Params} {σ : Stack} {ν : RichGentzen.Names} {ρ : Model.Env} {s : SortTy}

theorem Agrees.enter (h : Agrees r σ ν ρ) (s : SortTy) (v : Model.D s) :
    Agrees r (push (box s v) σ) (RichGentzen.enter ν s) (Model.bind ρ s v) := by
  intro t i
  by_cases e : t = s
  · subst t
    cases i with
    | zero => simp only [RichGentzen.enter,ite_true,Model.front,Formula.push,slot0]
    | succ j =>
      simp only [RichGentzen.enter,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,
        Model.front,Formula.push,up]
      exact h _ _
  · simp only [RichGentzen.enter,e,ite_false,up,Model.bind,Model.other _ (Ne.symm e)]
    exact h _ _

theorem Agrees.num (h : Agrees r σ ν ρ) (x : NumTm) :
    val r σ (RichGentzen.num ν x) = lit (Formula.num (ρ .nat) x) := by
  induction x with
  | var => exact h _ _
  | zero => rfl
  | succ _ ih =>
    simp only [RichGentzen.num,Formula.num,val,eval,objVal] at ih ⊢
    rw [ih]
    rfl
  | add _ _ ih jh | mul _ _ ih jh =>
    simp only [RichGentzen.num,Formula.num,val,eval,objVal] at ih jh ⊢
    rw [ih,jh]
    rfl

theorem Agrees.term (h : Agrees r σ ν ρ) (x : Tm) (w : x.ty = s) :
    val r σ (obj ν x) = box s (Model.term ρ s x) := by
  subst s
  cases x with
  | num a => exact h.num a
  | setVar e j =>
    simp only [obj,Tm.ty,Model.term,↓reduceDIte]
    exact h (.set e) j

theorem Agrees.truth {a : Fm} {c : Ctx} (h : Agrees r σ ν ρ) (w : a.wf c = true) :
    Standard.truth r σ (form ν a) ↔ Model.holds ρ a := by
  induction a generalizing σ ρ ν c <;>
    simp only [Fm.wf,Tm.has,Bool.and_eq_true,decide_eq_true_eq] at w
  case bot => rfl
  case eq s x y => exact equality s (h.term x w.1.2.2) (h.term y w.2.2)
  case mem s x y =>
    rw [form,member,h.term y w.2.2,h.term x w.1.2.2,applied,unbox]
    rfl
  case neg ih => exact not_congr (ih h w)
  case imp ih jh =>
    rw [form,arr]
    exact imp_congr (ih h w.1) (jh h w.2)
  case and ih jh => exact and_congr (ih h w.1) (jh h w.2)
  case or ih jh =>
    change (¬ (¬ Standard.truth r σ (form ν _) ∧ ¬ Standard.truth r σ (form ν _))) ↔ _
    rw [ih h w.1,jh h w.2,Model.holds]
    simp [Classical.or_iff_not_imp_left]
  case all s a ih =>
    rw [form,every,Model.holds]
    apply forall_congr'
    intro u
    rw [arr,iff_true_intro (guard s (slot0 r σ (box s u))),true_implies]
    exact ih (h.enter s u) w.2
  case ex s a ih =>
    rw [form,someVal,Model.holds]
    apply exists_congr
    intro u
    rw [and,iff_true_intro (guard s (slot0 r σ (box s u))),true_and]
    exact ih (h.enter s u) w.2

theorem form_iff (ρ : Model.Env) {a : Fm} {c : Ctx} (w : a.wf c = true) :
    truth (env ρ) blank (form names a) ↔ Model.holds ρ a :=
  Agrees.truth (fun s n => parameter ρ s n) w

theorem lawful (ρ : Model.Env) : Legal (env ρ) := fun _ _ => ⟨_,rfl⟩

#print axioms form_iff
end StockSponsor.Live.Gentzen.Standard

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen Signed Z3Source Aperture
open Aperture.Bridge (PR test)
open WOEditor (entry context)
variable {k n x y : Nat} {p : PR 2}

namespace Standard

theorem valid {c : Ctx} {q : Z3Source.Seq} {t : RichGentzen.Tree}
    (w : q.wf c = true) (h : t.audit k (translate c q) = true) :
    Model.Valid q := by
  simp only [Z3Source.Seq.wf,Bool.and_eq_true,List.all_eq_true] at w
  intro ρ a b
  apply audited h (lawful ρ)
  intro m u
  rcases List.mem_append.mp u with u|u
  · rcases List.mem_append.mp u with u|u
    · obtain ⟨i,_,v⟩ := List.mem_flatMap.mp u
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp v
      exact guard _ (show val (env ρ) blank (names (SortTy.ofLevel i) j) = _
        from parameter ρ _ j)
    · obtain ⟨x,e,rfl⟩ := List.mem_map.mp u
      exact (form_iff ρ (w.1 x e)).mpr (a _ e)
  · obtain ⟨x,e,rfl⟩ := List.mem_map.mp u
    exact fun u => b _ e ((form_iff ρ (w.2 _ e)).mp u)

end Standard

end StockSponsor.Live.Gentzen
