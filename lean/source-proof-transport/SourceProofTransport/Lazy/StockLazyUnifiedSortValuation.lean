import SourceProofTransport.Lazy.StockLazyUnifiedWitnessCollarFund

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit.ScopedSem
open RichGentzen
open RichGentzen.Internal (Ren paint paint_congr Typed repaint closed close_agree paint_sub opened)

/-- Type level grows only in the finite sort index. The candidate
universe U is fixed; quantifying over a larger type does not introduce
a recursive candidate universe or evaluate typed proofs. -/
def D (U : Type) : Nat → Type
  | 0 => E
  | s+1 => E × (D U s → U)

def tag {U : Type} : (s : Nat) → D U s → E
  | 0,v => v
  | _+1,v => v.1

structure Algebra (U : Type) where
  bot : U
  eq : E → E → U
  not : U → U
  and : U → U → U
  all : (s : Nat) → (D U s → U) → U
  atom : E → E → U

abbrev Objects (U : Type) := (s : Nat) → Nat → D U s
abbrev Packed (U : Type) := (i : Nat) × D U i
abbrev Stack (U : Type) := Nat → Packed U
abbrev Out (U : Type) := Packed U × U

def free {U : Type} (M : Algebra U) : Objects U
  | 0,n => .p 0 n
  | s+1,n => (.p (s+1) n,fun d => M.atom (.p (s+1) n) (tag s d))

def proj {U : Type} (M : Algebra U) (s : Nat) (v : Packed U) : D U s :=
  if e : v.1 = s then e ▸ v.2 else free M s 0

theorem proj_pack {U : Type} (M : Algebra U) {s : Nat} (d : D U s) :
    proj M s ⟨s,d⟩ = d := by simp [proj]

def objTag {U : Type} (v : Packed U) : E := tag v.1 v.2
def visible {U : Type} (ρ : Objects U) : Ren := fun s n => tag s (ρ s n)
def tags {U : Type} (σ : Stack U) (n : Nat) : E := objTag (σ n)

def push {U : Type} (d : Packed U) (σ : Stack U) : Stack U
  | 0 => d
  | n+1 => σ n

def padding {U : Type} : Stack U := fun _ => ⟨0,.zero⟩
def obj {U : Type} (M : Algebra U) (p : Packed U) : Out U := (p,M.bot)
def form {U : Type} (X : U) : Out U := (⟨0,.zero⟩,X)
def call {U : Type} (M : Algebra U) (w v : Packed U) : U := (proj M (v.1+1) w).2 v.2

def eval {U : Type} (M : Algebra U) (ρ : Objects U) (σ : Stack U) : E → Out U
  | .slot i => obj M (σ i)
  | .p s i => obj M ⟨s,ρ s i⟩
  | .zero => obj M ⟨0,.zero⟩
  | .succ t => obj M ⟨0,.succ (proj M 0 (eval M ρ σ t).1)⟩
  | .add t u => obj M ⟨0,.add (proj M 0 (eval M ρ σ t).1) (proj M 0 (eval M ρ σ u).1)⟩
  | .mul t u => obj M ⟨0,.mul (proj M 0 (eval M ρ σ t).1) (proj M 0 (eval M ρ σ u).1)⟩
  | .abs s b => obj M ⟨s+1,(.abs s (E.close (tags σ) 1 (paint (visible ρ) b)),
      fun x => (eval M ρ (push ⟨s,x⟩ σ) b).2)⟩
  | .bot => form M.bot
  | .eq t u => form (M.eq (proj M 0 (eval M ρ σ t).1) (proj M 0 (eval M ρ σ u).1))
  | .ap t u => form (call M (eval M ρ σ t).1 (eval M ρ σ u).1)
  | .neg b => form (M.not (eval M ρ σ b).2)
  | .conj a b => form (M.and (eval M ρ σ a).2 (eval M ρ σ b).2)
  | .all s b => form (M.all s (fun d => (eval M ρ (push ⟨s,d⟩ σ) b).2))

def stamp {U : Type} (ρ : Objects U) (σ : Stack U) (t : E) :=
  E.close (tags σ) 0 (paint (visible ρ) t)

variable {U : Type} {M : Algebra U} {k s : Nat} {Γ : List Nat}
  {ρ : Objects U} {σ τ ζ : Stack U} {a t : E} {K : Kind}

def shape (M : Algebra U) (ρ : Objects U) (σ : Stack U) (t : E) : Kind → Prop
  | .fm => True
  | .obj s => ∃ v : D U s, (eval M ρ σ t).1 = ⟨s,v⟩ ∧ stamp ρ σ t = tag s v

theorem object_shape (r : Typed k (visible ρ)) (h : OK k Γ t K)
    (g : ∀ i s, Γ[i]? = some s → (σ i).1 = s) : shape M ρ σ t K := by
  induction h with
  | @slot Γ j s hit _ =>
    cases p : σ j with
    | mk x d =>
      have e := g j s hit
      rw [p] at e
      change x = s at e
      subst x
      refine ⟨d,by simp only [eval,obj,p],?_⟩
      have same : tags σ j = tag s d := congrArg objTag p
      simpa only [stamp,paint,E.close,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero] using same
  | @p Γ j s hs =>
    refine ⟨_,rfl,?_⟩
    exact closed (r s j hs) _ 0 (by simp)
  | zero => exact ⟨_,rfl,rfl⟩
  | abs => exact ⟨_,rfl,rfl⟩
  | succ _ ih =>
    obtain ⟨v,hv,ok⟩ := ih g
    refine ⟨E.succ v,?_ ,?_⟩
    · simp only [eval,hv,proj_pack,obj]
    · simpa only [stamp,paint,E.close,tag] using congrArg E.succ ok
  | add _ _ ih jh =>
    obtain ⟨v,hv,ok⟩ := ih g
    obtain ⟨w,hw,yes⟩ := jh g
    refine ⟨E.add v w,?_ ,?_⟩
    · simp only [eval,hv,hw,proj_pack,obj]
    · change E.add (stamp ρ σ _) (stamp ρ σ _) = E.add (tag 0 v) (tag 0 w)
      rw [ok,yes]
  | mul _ _ ih jh =>
    obtain ⟨v,hv,ok⟩ := ih g
    obtain ⟨w,hw,yes⟩ := jh g
    refine ⟨E.mul v w,?_ ,?_⟩
    · simp only [eval,hv,hw,proj_pack,obj]
    · change E.mul (stamp ρ σ _) (stamp ρ σ _) = E.mul (tag 0 v) (tag 0 w)
      rw [ok,yes]
  | _ => exact True.intro

theorem local_slots (r : Typed k (visible ρ)) (h : OK k Γ a K)
    (w : ∀ j, j < Γ.length → σ j = τ j) : eval M ρ σ a = eval M ρ τ a := by
  induction h generalizing σ τ with
  | slot g _ => simp only [eval,w _ (List.getElem?_eq_some_iff.mp g).choose]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [eval,ih w]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [eval,ih w,jh w]
  | @abs Γ s a _ d ih =>
    have e (u : Packed U) : ∀ j, j < (s::Γ).length → push u σ j = push u τ j := by
      rintro (_|j) l
      · rfl
      · exact w j (Nat.lt_of_succ_lt_succ l)
    have b := close_agree (σ:=tags σ) (τ:=tags τ) (repaint d r) 1
      (fun i d => congrArg objTag (w i (Nat.lt_of_succ_lt_succ d)))
    simp only [eval,ih (e _),b]
  | @all Γ s a _ _ ih =>
    have e (u : Packed U) : ∀ j, j < (s::Γ).length → push u σ j = push u τ j := by
      rintro (_|j) l
      · rfl
      · exact w j (Nat.lt_of_succ_lt_succ l)
    simp only [eval,ih (e _)]

theorem exact_value (r : Typed k (visible ρ)) (h : OK k [] t (.obj s)) :
    ∃ v : D U s, (eval M ρ σ t).1 = ⟨s,v⟩ ∧ paint (visible ρ) t = tag s v := by
  have data := object_shape (M:=M) (ρ:=ρ) (σ:=σ) r h (by intro i j e; simp at e)
  simpa only [shape,stamp,closed (repaint h r) _ 0 (by simp)] using data

theorem as_data (h : OK k [] t (.obj s)) : eval M ρ σ t = obj M (eval M ρ σ t).1 := by
  cases h <;> rfl

/-- Typed opening is an equality in the chosen *candidate algebra*
and the actual old object frame.  Unlike formula-size induction, its
abstraction step transports the captured environment as a function
over **all** legitimate lower-level semantic objects. -/
theorem replace (r : Typed k (visible ρ)) (h : OK k Γ a K) (ht : OK k [] t (.obj s))
    (d : Nat) (e : ζ d = (eval M ρ σ t).1) (w : ∀ j, j ≠ d → ζ j = τ j) :
    eval M ρ τ (E.plug t d a) = eval M ρ ζ a := by
  induction h generalizing τ ζ d with
  | @slot Γ j u _ _ =>
    by_cases b : j = d
    · subst j
      simp only [E.plug,↓reduceIte,eval,e,local_slots r ht (σ:=τ) (τ:=σ) (by simp)]
      exact as_data ht
    · simp only [E.plug,b,↓reduceIte,eval,w j b]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp only [E.plug,eval,ih d e w]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp only [E.plug,eval,ih d e w,jh d e w]
  | abs _ b ih =>
    have g (u : Packed U) : ∀ j, j ≠ d+1 → push u ζ j = push u τ j := by
      rintro (_|j) l
      · rfl
      · exact w j (by omega)
    have q : tags ζ d = paint (visible ρ) t := by
      obtain ⟨v,z,p⟩ := exact_value (M:=M) (σ:=σ) r ht
      exact (congrArg objTag (e.trans z)).trans p.symm
    have l := paint_sub (σ:=tags τ) r b ht d 1 q
      (fun j u => congrArg objTag (w j u))
    simp only [E.plug,eval,l,ih (d+1) e (g _)]
  | all _ _ ih =>
    have g (u : Packed U) : ∀ j, j ≠ d+1 → push u ζ j = push u τ j := by
      rintro (_|j) l
      · rfl
      · exact w j (by omega)
    simp only [E.plug,eval,ih (d+1) e (g _)]

theorem instanceAt (r : Typed k (visible ρ)) (ha : OK k [s] a .fm)
    (ht : OK k [] t (.obj s)) :
    eval M ρ σ (E.plug t 0 a) = eval M ρ (push (eval M ρ σ t).1 σ) a := by
  apply Eq.trans (replace r ha ht (τ:=σ)
    (ζ:=fun j => if j = 0 then (eval M ρ σ t).1 else σ j) 0 rfl (fun i h => ite_eq_right h))
  apply local_slots r ha
  rintro (_|j) h
  · rfl
  · simp at h

theorem beta (r : Typed k (visible ρ)) (h : OK k [] (.ap (.abs s a) t) .fm) :
    OK k [] (E.plug t 0 a) .fm ∧
    (eval M ρ σ (.ap (.abs s a) t)).2 = (eval M ρ σ (E.plug t 0 a)).2 := by
  cases h with
  | ap w u =>
    cases w with
    | abs _ b =>
      refine ⟨opened b u,?_⟩
      obtain ⟨v,q,_⟩ := exact_value (M:=M) (σ:=σ) r u
      rw [instanceAt r b u,eval,q,call,eval]
      simp only [obj,form,proj,↓reduceDIte]

#print axioms instanceAt
#print axioms beta
end StockLazyUnifiedFront.ScopeCredit.ScopedSem

