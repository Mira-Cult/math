import GradedClocks.Internal.ApertureTierObserved
import ParameterFreeReadersCoding.VeblenWitness.Semantics
namespace ParameterFreeReaders.VeblenWitness.DirectPure
open Aperture.Pure
open Aperture.Tier (contract)
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

local infixl:65 " ⊙ " => T.app
local notation "λ" t => T.lam t
local notation "v[" i "]" => T.var i

/-- Relations closed under a head step. No evaluation or proof search
enters the Church fold interpretation. -/
structure Rel (α : Type) where
  holds : α→T→Prop
  expand : ∀ {a m n}, Head m n → holds a n → holds a m
instance {α : Type} : CoeFun (Rel α) (fun _=>α→T→Prop) := ⟨Rel.holds⟩
def Fn {α β : Type} (R : Rel α) (S : Rel β) : Rel (α→β) where
  holds f t := ∀ a x, R a x → S (f a) (t ⊙ x)
  expand e h a x hx := S.expand (.left e) (h a x hx)

theorem lamFn {α β : Type} {R : Rel α} {S : Rel β} {f : α→β}
    {b : T} {ρ : Env}
    (h : ∀ a x, R a x → S (f a) (sub (Aperture.Pure.extend x ρ) b)) :
    Fn R S f (sub ρ (λ b)) :=
  fun a x hx=>S.expand (contract ρ b x) (h a x hx)

def fold (t z s l : T) : T := t ⊙ z ⊙ s ⊙ l

theorem foldBeta {α : Type} {R : Rel α} {a : α}
    {b z s l : T} {ρ : Env}
    (h : R a (sub (Aperture.Pure.extend l (Aperture.Pure.extend s (Aperture.Pure.extend z ρ))) b)) :
    R a (fold (sub ρ (λ λ λ b)) z s l) := by
  unfold fold
  apply R.expand (.left (.left (contract ρ (λ λ b) z)))
  apply R.expand (.left (contract (Aperture.Pure.extend z ρ) (λ b) s))
  exact R.expand (contract (Aperture.Pure.extend s (Aperture.Pure.extend z ρ)) b l) h

def repeatF {α : Type} (f : α→α) (n : Nat) (z : α) : α :=
  Nat.rec z (fun _ x=>f x) n
@[simp] theorem repeatF_zero {α : Type} (f : α→α) (z : α) : repeatF f 0 z=z := rfl
@[simp] theorem repeatF_succ {α : Type} (f : α→α) (z : α) (n : Nat) :
    repeatF f (n+1) z=f (repeatF f n z) := rfl

def Num : Rel Nat where
  holds n t := ∀ (α : Type) (R : Rel α) (z : α) (f : α→α) (vz vf : T),
    R z vz → Fn R R f vf → R (repeatF f n z) (t ⊙ vf ⊙ vz)
  expand e h α R z f vz vf hz hf := R.expand (.left (.left e)) (h α R z f vz vf hz hf)

theorem numBeta {α : Type} {R : Rel α} {a : α} {b f x : T} {ρ : Env}
    (h : R a (sub (Aperture.Pure.extend x (Aperture.Pure.extend f ρ)) b)) :
    R a (sub ρ (λ λ b) ⊙ f ⊙ x) :=
  R.expand (.left (contract ρ (λ b) f)) (R.expand (contract (Aperture.Pure.extend f ρ) b x) h)

def zeroN : T := λ λ v[0]
def succN : T := λ λ λ (v[1] ⊙ (v[2] ⊙ v[1] ⊙ v[0]))
theorem zeroNum (ρ : Env) : Num 0 (sub ρ zeroN) := by
  intro α R z f vz vf hz hf
  exact numBeta hz

theorem succNum (ρ : Env) : Fn Num Num Nat.succ (sub ρ succN) := by
  apply lamFn
  intro n t ht α R z f vz vf hz hf
  exact numBeta (hf _ _ (ht α R z f vz vf hz hf))

/-- Literal raw Church numerals returned by the actual query operator. -/
theorem rawNum (n : Nat) : Num n (church n) := by
  intro α R z f vz vf hz hf
  apply R.expand (.left .beta)
  unfold plug
  rw [sub,subPower]
  change R (repeatF f n z) (T.app (.lam (power (shift vf) (.var 0) n)) vz)
  apply R.expand .beta
  unfold plug
  rw [subPower]
  change R (repeatF f n z) (power (plug (shift vf) vz) vz n)
  rw [dropShift]
  induction n with
  | zero=>exact hz
  | succ n ih=>exact hf _ _ ih

def Ord : Rel OShape where
  holds t m := ∀ (α : Type) (R : Rel α) (z : α) (s : α→α) (l : (Nat→α)→α)
    (vz vs vl : T), R z vz → Fn R R s vs → Fn (Fn Num R) R l vl →
    R (t.fold z s l) (fold m vz vs vl)
  expand e h α R z s l vz vs vl hz hs hl := by
    unfold fold at *
    exact R.expand (.left (.left (.left e))) (h α R z s l vz vs vl hz hs hl)

abbrev TreeFn := Fn Ord Ord
abbrev Family := Fn Num TreeFn

def zeroO : T := λ λ λ v[2]
def succO : T := λ λ λ λ (v[1] ⊙ fold v[3] v[2] v[1] v[0])
def limO : T := λ λ λ λ (v[0] ⊙ (λ fold (v[4] ⊙ v[0]) v[3] v[2] v[1]))

theorem zeroOrd (ρ : Env) : Ord .zero (sub ρ zeroO) := by
  intro α R z s l vz vs vl hz hs hl
  exact foldBeta hz

theorem succOrd (ρ : Env) : TreeFn OShape.succ (sub ρ succO) := by
  apply lamFn
  intro t vt ht α R z s l vz vs vl hz hs hl
  exact foldBeta (hs _ _ (ht α R z s l vz vs vl hz hs hl))

theorem limOrd (ρ : Env) : Fn (Fn Num Ord) Ord OShape.lim (sub ρ limO) := by
  apply lamFn
  intro f vf hf α R z s l vz vs vl hz hs hl
  apply foldBeta
  apply hl
  apply lamFn
  intro n vn hn
  exact hf n vn hn α R z s l vz vs vl hz hs hl

def addO : T := λ λ (fold v[0] v[1] succO limO)
theorem addOrd (ρ : Env) : Fn Ord TreeFn addShape (sub ρ addO) := by
  apply lamFn
  intro a va ha
  apply lamFn
  intro b vb hb
  exact hb OShape Ord a .succ .lim va _ _ ha (succOrd _) (limOrd _)

#print axioms rawNum
#print axioms limOrd
#print axioms addOrd
end ParameterFreeReaders.VeblenWitness.DirectPure

namespace ParameterFreeReaders.VeblenWitness.DirectPure
open Aperture.Pure
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
local infixl:65 " ⊙ " => T.app
local notation "λ" t => T.lam t
local notation "v[" i "]" => T.var i

def recUpdate {α : Type} (f : Nat→α→α) (k : Nat→α→α) : Nat→α→α :=
  fun i a=>k (i+1) (f i a)

theorem recRepeat {α : Type} (f : Nat→α→α) (n i : Nat) (z : α) :
    repeatF (recUpdate f) n (fun _ x=>x) i z = iter f i n z := by
  induction n generalizing i z with
  | zero=>rfl
  | succ n ih=>exact ih (i+1) (f i z)

def recStep : T := λ λ λ (v[2] ⊙ (succN ⊙ v[1]) ⊙ (v[3] ⊙ v[1] ⊙ v[0]))
def iterN : T := λ λ λ (v[2] ⊙ recStep ⊙ (λ λ v[0]) ⊙ zeroN ⊙ v[1])
def StepRel {α : Type} (R : Rel α) := Fn Num (Fn R R)

theorem iterNum {α : Type} (R : Rel α) (ρ : Env) :
    Fn Num (Fn R (Fn (StepRel R) R)) (fun n z f=>iter f 0 n z) (sub ρ iterN) := by
  apply lamFn
  intro n vn hn
  apply lamFn
  intro z vz hz
  apply lamFn
  intro f vf hf
  let ρ' := Aperture.Pure.extend vf (Aperture.Pure.extend vz (Aperture.Pure.extend vn ρ))
  let Q := StepRel R
  have hbase : Q (fun _ x=>x) (sub ρ' (λ λ v[0])) := by
    apply lamFn
    intro i vi hi
    apply lamFn
    intro x vx hx
    exact hx
  have hstep : Fn Q Q (recUpdate f) (sub ρ' recStep) := by
    apply lamFn
    intro k vk hk
    apply lamFn
    intro i vi hi
    apply lamFn
    intro x vx hx
    exact hk _ _ (succNum _ i vi hi) _ _ (hf i vi hi x vx hx)
  have h := hn _ Q _ _ _ _ hbase hstep
  have h' := h 0 _ (zeroNum ρ') z vz hz
  rw [recRepeat] at h'
  exact h'

def Pair : Rel (Nat×Nat) where
  holds a t := ∀ (α : Type) (R : Rel α) (f : Nat→Nat→α) (k : T),
    Fn Num (Fn Num R) f k → R (f a.1 a.2) (t ⊙ k)
  expand e h α R f k hk := R.expand (.left e) (h α R f k hk)

def pairN : T := λ λ λ (v[0] ⊙ v[2] ⊙ v[1])
def firstN : T := λ (v[0] ⊙ (λ λ v[1]))
def secondN : T := λ (v[0] ⊙ (λ λ v[0]))

theorem pairNum (ρ : Env) : Fn Num (Fn Num Pair) Prod.mk (sub ρ pairN) := by
  apply lamFn
  intro a va ha
  apply lamFn
  intro b vb hb α R f k hk
  exact R.expand (Aperture.Tier.contract _ _ _) (hk a va ha b vb hb)

theorem firstNum (ρ : Env) : Fn Pair Num Prod.fst (sub ρ firstN) := by
  apply lamFn
  intro p vp hp
  apply hp Nat Num (fun a _=>a)
  apply lamFn
  intro a va ha
  apply lamFn
  intro b vb hb
  exact ha

theorem secondNum (ρ : Env) : Fn Pair Num Prod.snd (sub ρ secondN) := by
  apply lamFn
  intro p vp hp
  apply hp Nat Num (fun _ b=>b)
  apply lamFn
  intro a va ha
  apply lamFn
  intro b vb hb
  exact hb

def predStep : T := λ (pairN ⊙ (secondN ⊙ v[0]) ⊙ (succN ⊙ (secondN ⊙ v[0])))
def predN : T := λ (firstN ⊙ (v[0] ⊙ predStep ⊙ (pairN ⊙ zeroN ⊙ zeroN)))

theorem predPair (n : Nat) : repeatF (fun p : Nat×Nat=>(p.2,p.2+1)) n (0,0) = (n-1,n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [ih]

theorem predNum (ρ : Env) : Fn Num Num Nat.pred (sub ρ predN) := by
  apply lamFn
  intro n vn hn
  let e := Aperture.Pure.extend vn ρ
  have step : Fn Pair Pair (fun p=>(p.2,p.2+1)) (sub e predStep) := by
    apply lamFn
    intro p vp hp
    have h := secondNum (Aperture.Pure.extend vp e) p vp hp
    exact pairNum _ _ _ h _ _ (succNum _ _ _ h)
  have z := pairNum e 0 _ (zeroNum e) 0 _ (zeroNum e)
  have h := hn _ Pair _ _ _ _ z step
  rw [predPair] at h
  exact firstNum e _ _ h

def ifZeroN : T := λ λ λ (v[2] ⊙ (λ v[1]) ⊙ v[1])
theorem ifZeroNum {α : Type} (R : Rel α) (ρ : Env) :
    Fn Num (Fn R (Fn R R)) (fun n z s=>if n=0 then z else s) (sub ρ ifZeroN) := by
  apply lamFn
  intro n vn hn
  apply lamFn
  intro z vz hz
  apply lamFn
  intro s vs hs
  let e := Aperture.Pure.extend vs (Aperture.Pure.extend vz (Aperture.Pure.extend vn ρ))
  have hf : Fn R R (fun _=>s) (sub e (λ v[1])) := by
    apply lamFn
    intro a x hx
    exact hs
  have h := hn _ R z _ vz _ hz hf
  cases n with
  | zero=>exact h
  | succ n=>exact h

def decodeStep : T := λ
  (ifZeroN ⊙ (firstN ⊙ v[0])
    ⊙ (pairN ⊙ (succN ⊙ (secondN ⊙ v[0])) ⊙ zeroN)
    ⊙ (pairN ⊙ (predN ⊙ (firstN ⊙ v[0])) ⊙ (succN ⊙ (secondN ⊙ v[0]))))
def decodeN : T := λ (firstN ⊙ (v[0] ⊙ decodeStep ⊙ (pairN ⊙ zeroN ⊙ zeroN)))

def nextPair (p : Nat×Nat) : Nat×Nat :=
  if p.1=0 then (p.2+1,0) else (p.1-1,p.2+1)

theorem decodeRepeat (n : Nat) : repeatF nextPair n (0,0)=Aperture.Batch.decode n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [repeatF_succ,ih,Aperture.Batch.decode]
    rcases h : Aperture.Batch.decode n with ⟨a,b⟩
    cases a <;> rfl

theorem decodeNum (ρ : Env) : Fn Num Num (fun n=>(Aperture.Batch.decode n).1) (sub ρ decodeN) := by
  apply lamFn
  intro n vn hn
  let e := Aperture.Pure.extend vn ρ
  have step : Fn Pair Pair nextPair (sub e decodeStep) := by
    apply lamFn
    intro p vp hp
    let η := Aperture.Pure.extend vp e
    have ha := firstNum η p vp hp
    have hb := secondNum η p vp hp
    have hc := succNum η _ _ hb
    have hd := predNum η _ _ ha
    exact ifZeroNum Pair η _ _ ha _ _ (pairNum η _ _ hc _ _ (zeroNum η))
      _ _ (pairNum η _ _ hd _ _ hc)
  have z := pairNum e 0 _ (zeroNum e) 0 _ (zeroNum e)
  have h := hn _ Pair _ _ _ _ z step
  rw [decodeRepeat] at h
  exact firstNum e _ _ h

#print axioms iterNum
#print axioms decodeNum
end ParameterFreeReaders.VeblenWitness.DirectPure

namespace ParameterFreeReaders.VeblenWitness.DirectPure
open Aperture.Pure
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
local infixl:65 " ⊙ " => T.app
local notation "λ" t => T.lam t
local notation "v[" i "]" => T.var i

def timesO : T := λ (limO ⊙ (λ (iterN ⊙ v[0] ⊙ zeroO ⊙ (λ λ (addO ⊙ v[0] ⊙ v[3])))))
def expO : T := λ (fold v[0] (succO ⊙ zeroO) timesO limO)

theorem timesOrd (ρ : Env) : TreeFn timesShape (sub ρ timesO) := by
  apply lamFn
  intro a va ha
  apply limOrd
  apply lamFn
  intro n vn hn
  have hstep : StepRel Ord (fun _ x=>addShape x a)
      (sub (Aperture.Pure.extend vn (Aperture.Pure.extend va ρ)) (λ λ (addO ⊙ v[0] ⊙ v[3]))) := by
    apply lamFn
    intro i vi hi
    apply lamFn
    intro x vx hx
    exact addOrd _ x vx hx a va ha
  exact iterNum Ord _ n vn hn .zero _ (zeroOrd _) _ _ hstep

theorem expOrd (ρ : Env) : TreeFn expShape (sub ρ expO) := by
  apply lamFn
  intro a va ha
  exact ha OShape Ord (.succ .zero) timesShape .lim _ _ _
    (succOrd _ .zero _ (zeroOrd _)) (timesOrd _) (limOrd _)

def commonO : T := λ λ (limO ⊙ (λ
    (iterN ⊙ v[0] ⊙ (succO ⊙ v[1])
      ⊙ (λ λ (succO ⊙ (v[4] ⊙ (decodeN ⊙ v[1]) ⊙ v[0]))))))
def enumO : T := λ λ (fold v[0] (commonO ⊙ v[1] ⊙ zeroO) (commonO ⊙ v[1]) limO)
def veblenStepO : T := λ (enumO ⊙ (λ v[1]))
def veblenO : T := λ (fold v[0] expO veblenStepO enumO)

theorem commonOrd (ρ : Env) : Fn Family TreeFn commonShape (sub ρ commonO) := by
  apply lamFn
  intro h vh hh
  apply lamFn
  intro a va ha
  apply limOrd
  apply lamFn
  intro n vn hn
  have hstep : StepRel Ord (commonStep h)
      (sub (Aperture.Pure.extend vn (Aperture.Pure.extend va (Aperture.Pure.extend vh ρ)))
        (λ λ (succO ⊙ (v[4] ⊙ (decodeN ⊙ v[1]) ⊙ v[0])))) := by
    apply lamFn
    intro i vi hi
    apply lamFn
    intro x vx hx
    rw [commonStep,recurringExact]
    exact succOrd _ _ _ (hh _ _ (decodeNum _ i vi hi) x vx hx)
  exact iterNum Ord _ n vn hn _ _ (succOrd _ a va ha) _ _ hstep

theorem enumOrd (ρ : Env) : Fn Family TreeFn enumShape (sub ρ enumO) := by
  apply lamFn
  intro h vh hh
  apply lamFn
  intro a va ha
  have he := commonOrd (Aperture.Pure.extend va (Aperture.Pure.extend vh ρ)) h vh hh
  exact ha OShape Ord (commonShape h .zero) (commonShape h) .lim _ _ _
    (he .zero _ (zeroOrd _)) he (limOrd _)

theorem veblenStepOrd (ρ : Env) : Fn TreeFn TreeFn veblenSuccShape (sub ρ veblenStepO) := by
  apply lamFn
  intro h vh hh
  apply enumOrd
  apply lamFn
  intro i vi hi
  exact hh

theorem veblenOrd (ρ : Env) : Fn Ord TreeFn veblenShape (sub ρ veblenO) := by
  apply lamFn
  intro a va ha
  exact ha (OShape→OShape) TreeFn expShape veblenSuccShape enumShape _ _ _
    (expOrd _) (veblenStepOrd _) (enumOrd _)

def gammaO : T := limO ⊙ (λ (iterN ⊙ v[0] ⊙ (succO ⊙ zeroO) ⊙
    (λ λ (veblenO ⊙ v[0] ⊙ zeroO))))
def gammaSuccO : T := succO ⊙ gammaO

theorem gammaOrd (ρ : Env) : Ord gammaShape (sub ρ gammaO) := by
  apply limOrd
  apply lamFn
  intro n vn hn
  have hstep : StepRel Ord gammaStep (sub (Aperture.Pure.extend vn ρ)
        (λ λ (veblenO ⊙ v[0] ⊙ zeroO))) := by
    apply lamFn
    intro i vi hi
    apply lamFn
    intro a va ha
    exact veblenOrd _ a va ha .zero _ (zeroOrd _)
  exact iterNum Ord _ n vn hn _ _ (succOrd _ .zero _ (zeroOrd _)) _ _ hstep

theorem gammaSuccOrd (ρ : Env) : Ord (.succ gammaShape) (sub ρ gammaSuccO) :=
  succOrd _ _ _ (gammaOrd _)

#print axioms gammaOrd
#print axioms gammaSuccOrd
end ParameterFreeReaders.VeblenWitness.DirectPure
