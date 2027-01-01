import GradedClocks.Internal.ApertureSimulation
import GradedClocks.Internal.ApertureTierFactor

namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
local infixl:65 " ⊙ " => T.app
local notation "λ" t => T.lam t
local notation "v[" i "]" => T.var i

/-- Erased CBV source retains the operational distinction between
value binding, delayed universal binding, and type opening. -/
inductive S where
  | var (i : Nat)
  | lam (b : S)
  | app (f a : S)
  | gen (b : S)
  | spec (b : S)
  | draw

def shift2 (t : T) := shift (shift t)
def numericG (n f : T) := λ λ
  (shift2 n ⊙ (λ λ (shift2 (shift2 f) ⊙ v[0] ⊙ v[1])) ⊙ v[0] ⊙ v[1])
def numericF (n : T) := λ λ (v[0] ⊙ numericG (shift2 n) v[1])
def numericV (n : T) := λ (v[0] ⊙ numericF (shift n))

/-- Full continuation form, not a continuation represented under its
hole. Universal bodies remain suspended under their own continuation.
A direct variable-opening optimization is a single subsequent head contraction. -/
def code : S→Env→T→T
  | .var i,ρ,k=>k ⊙ ρ i
  | .lam b,ρ,k=>k ⊙ (λ λ (code b (extend v[1] (shift2∘ρ)) v[0]))
  | .app f a,ρ,k=>code f ρ (λ (code a (shift∘ρ) (λ (v[1] ⊙ v[0] ⊙ shift2 k))))
  | .gen b,ρ,k=>k ⊙ (λ (code b (shift∘ρ) v[0]))
  | .spec (.var i),ρ,k=>ρ i ⊙ k
  | .spec b,ρ,k=>code b ρ (λ (v[0] ⊙ shift k))
  | .draw,_,k=>.q (λ (shift k ⊙ numericV v[0]))

theorem subShift2 (σ : Env) (x : T) : sub (up (up σ)) (shift2 x)=shift2 (sub σ x) := by
  simp only [shift2,subShift]

theorem subNumericG (σ : Env) (n f : T) :
    sub σ (numericG n f)=numericG (sub σ n) (sub σ f) := by
  simp only [numericG,sub,subShift2]; rfl

theorem subNumericF (σ : Env) (n : T) :
    sub σ (numericF n)=numericF (sub σ n) := by
  simp only [numericF,sub,subShift2,subNumericG]; rfl

theorem subNumericV (σ : Env) (n : T) :
    sub σ (numericV n)=numericV (sub σ n) := by
  simp only [numericV,sub,subShift,subNumericF]; rfl

theorem subCode (t : S) (σ ρ : Env) (k : T) :
    sub σ (code t ρ k)=code t (sub σ∘ρ) (sub σ k) := by
  induction t generalizing σ ρ k with
  | var=>rfl
  | lam b ih=>
    have he : sub (up (up σ)) ∘ extend v[1] (shift2∘ρ) =
        extend v[1] (shift2∘sub σ∘ρ) := by
      funext i
      cases i with
      | zero=>rfl
      | succ i=>exact subShift2 _ _
    simp only [code,sub,ih,he]
    rfl
  | app f a ih ik=>
    simp only [code,ih,sub,ik,subShift,subShift2]
    congr 3
    funext i
    exact subShift _ _
  | gen b ih=>
    simp only [code,sub,ih,subShift]
    congr 3
    funext i
    exact subShift _ _
  | spec b ih=>
    cases b <;> first
      | rfl
      | change sub σ (code _ ρ (λ (v[0] ⊙ shift k))) = code _ _ _
        rw [ih]
        simp only [sub,subShift]
        rfl
  | draw=>simp only [code,sub,subShift,subNumericV]; rfl

/-- Finite execution along a numerical stream; beta/left steps are
administrative and an actual fork consumes exactly one reply. -/
inductive Trace (g : Nat→Nat) : T→Nat→T→Nat→Prop where
  | refl (t q) : Trace g t q t q
  | beta {m n q} : Head m n → Trace g m q n q
  | ask (k q) : Trace g (.q k) q (k ⊙ church (g q)) (q+1)
  | trans {m n t q r s} : Trace g m q n r → Trace g n r t s → Trace g m q t s

theorem Trace.prepend {g : Nat→Nat} {m n t : T} {q r : Nat}
    (e : Head m n) (h : Trace g n q t r) : Trace g m q t r :=
  .trans (.beta e) h

theorem Trace.observe {g : Nat→Nat} {m n : T} {q r : Nat}
    (h : Trace g m q n r) {t : Tree Nat} (obs : Sees m t) :
    ∃ s, Sees n s := by
  induction h generalizing t with
  | refl=>exact ⟨_,obs⟩
  | beta e=>exact ⟨_,(Tier.Factor.headIff e).mp obs⟩
  | ask k q=>cases obs with
              | ask h=>exact ⟨_,h (g q)⟩
              | beta e _=>cases e
  | trans _ _ ih ik=>obtain ⟨s,hs⟩:=ih obs; exact ik hs

#print axioms subCode
#print axioms Trace.observe
end Aperture.Pure.LazyCPS

namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
def endIndex (t : Tree Nat) (g : Nat→Nat) (q : Nat) : Nat :=
  match t with
  | .leaf=>q
  | .node f=>endIndex (f (g q)) g (q+1)

theorem Trace.endEq {g : Nat→Nat} {m n : T} {q r : Nat}
    (h : Trace g m q n r) {t : Tree Nat} (obs : Sees m t) :
    ∃ u, Sees n u ∧ endIndex t g q=endIndex u g r := by
  induction h generalizing t with
  | refl=>exact ⟨_,obs,rfl⟩
  | beta e=>exact ⟨_,(Tier.Factor.headIff e).mp obs,rfl⟩
  | ask k q=>cases obs with
              | ask h=>exact ⟨_,h (g q),rfl⟩
              | beta e _=>cases e
  | trans _ _ ih ik=>
    obtain ⟨u,hu,he⟩:=ih obs
    obtain ⟨v,hv,hf⟩:=ik hu
    exact ⟨v,hv,he.trans hf⟩

theorem Trace.finalEnd {g : Nat→Nat} {m : T} {q r : Nat}
    (h : Trace g m q .z r) {t : Tree Nat} (obs : Sees m t) :
    endIndex t g q=r := by
  obtain ⟨u,hu,e⟩:=h.endEq obs
  cases hu with
  | stop=>exact e
  | beta he _=>cases he

#print axioms Trace.finalEnd
end Aperture.Pure.LazyCPS
