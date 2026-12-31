import FiniteOrderCollapsing.Lazy.CostCandidates
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1024
namespace FiniteTrace.StructuralMajorant
open LazyMajorant (GoodCost)
open Aperture.Tier

def Evaluates (P : Candidate) (m : Aperture.Pure.S) (env : List Value) : Prop :=
  ∃ fuel c v, evaluate fuel (emit m) env=some (c,v) ∧ GoodCost c ∧ P v

/-- Only syntactically used numerical slots need to be stored. The
exact cost evaluator captures a finite prefix, not an infinite
valuation. -/
def Fits (α : Dict Candidate) (Γ : List Ty) (m : Aperture.Pure.S) (env : List Value) : Prop :=
  ∀ i a, i<width (emit m) → Γ[i]?=some a →
    ∃ v,env[i]?=some v ∧ sem semantics a α v

theorem Fits.weak {α Γ m env} (h : Fits α Γ m env) (j : Nat) (Y : Obj Candidate j) :
    Fits (push α j Y) (Γ.map (rename (bump j))) m env := by
  intro i a hi hA
  rw [List.getElem?_map] at hA
  cases e : Γ[i]? with
  | none=>simp [e] at hA
  | some u=>
    rw [e] at hA
    have he : rename (bump j) u = a := Option.some.inj hA
    subst a
    rw [viaSem semantics (Via.bumped α j Y)]
    exact h i u hi e

theorem evalUnique {m : Aperture.Pure.S} {env : List Value} {f g : Nat} {c d : Cost} {x y : Value}
    (h : evaluate f (emit m) env=some (c,x)) (j : evaluate g (emit m) env=some (d,y)) : x=y := by
  have h₁:=(fuelMono (Nat.le_max_left f g)).1 _ _ _ h
  have h₂:=(fuelMono (Nat.le_max_right f g)).1 _ _ _ j
  rw [h₁] at h₂
  exact congrArg Prod.snd (Option.some.inj h₂)

theorem Fits.capture {α Γ b env} {a : Ty} {x : Value}
    (h : Fits α Γ (.lam b) env) (hx : sem semantics a α x) :
    Fits α (a::Γ) b (x::env.take (width (emit b)-1)) := by
  intro i t hi ht
  cases i with
  | zero =>
    have he:a=t:=Option.some.inj ht
    subst t
    exact ⟨x,rfl,hx⟩
  | succ i =>
    have hi' : i<width (emit (.lam b)):=by simp only [emit,width];omega
    have ht' : Γ[i]?=some t := ht
    obtain ⟨v,hv,hp⟩:=h i t hi' ht'
    refine ⟨v,?_,hp⟩
    change (env.take (width (emit b)-1))[i]?=some v
    rw [List.getElem?_take]
    simp only [hi',emit,width] at *
    simp [hv,show i<width (emit b)-1 by omega]

/-- Actual all-typed cost closure, using the existing kind semantics
and hereditary specialization theorem. The kernel proof computes
with the same evaluate/applyValue/member as the admitted notation. -/
theorem fundamental {g Γ m a} (d : Aperture.Tier.Native.CBV g Γ m a)
    {α env} (h : Fits α Γ m env) : Evaluates (sem semantics a α) m env := by
  induction d generalizing α env with
  | var e =>
    obtain ⟨v,hv,hp⟩:=h _ _ (by simp [emit,width]) e
    exact ⟨1,.one,v,by simp [evaluate,emit,hv],.one,hp⟩
  | lam d ih =>
    refine ⟨1,.one,.clos _ _,rfl,.one,?_⟩
    intro x hx
    obtain ⟨f,c,y,hy,hg,hp⟩:=ih (h.capture hx)
    refine ⟨f+1,.sum [c,.one],y,?_,goodPair _ _ hg .one,hp⟩
    change ((evaluate f (emit _) (x::env.take (width (emit _)-1))).bind
      (fun p=>some (Cost.sum [p.1,.one],p.2)))=some (Cost.sum [c,.one],y)
    rw [hy]
    rfl
  | @app Γ f x a b df dx ihf ihx =>
    have hf : Fits α Γ f env := by intro i a hi hA; exact h i a (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)) hA
    have hx : Fits α Γ x env := by intro i a hi hA; exact h i a (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)) hA
    obtain ⟨ff,cf,fv,ef,gf,pf⟩:=ihf hf
    obtain ⟨fx,cx,xv,ex,gx,px⟩:=ihx hx
    obtain ⟨fa,ca,y,ea,ga,py⟩:=pf xv px
    let k:=max ff (max fx fa)
    have ef':= (fuelMono (show ff≤k from Nat.le_max_left _ _)).1 _ _ _ ef
    have ex':= (fuelMono (show fx≤k from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))).1 _ _ _ ex
    have ea':= (fuelMono (show fa≤k from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))).2.1 _ _ _ ea
    refine ⟨k+1,.sum [ca,.one,cx,.one,cf,.one],y,?_,?_,py⟩
    · change ((evaluate k (emit f) env).bind fun rf=>(evaluate k (emit x) env).bind fun rx=>
        (applyValue k rf.2 rx.2).bind fun ra=>some (Cost.sum [ra.1,.one,rx.1,.one,rf.1,.one],ra.2))=some (Cost.sum [ca,.one,cx,.one,cf,.one],y)
      rw [ef']; simp only [Option.bind_some]; rw [ex']; simp only [Option.bind_some]; rw [ea']; rfl
    · exact .sum (goodSumCons ga (goodSumCons .one (goodSumCons gx (goodSumCons .one (goodSumCons gf (goodSumCons .one (by simp)))))))
  | draw=>exact ⟨1,.one,.join .allNumerals,rfl,.one,drawValue α⟩
  | @gen Γ j m a v d ih =>
    let Y : Obj Candidate j:= match j with | 0=>topCandidate | _+1=>fun _=>topCandidate
    obtain ⟨f,c,x,hx,hg,hp⟩:=ih (h.weak _ Y)
    refine ⟨f,c,x,hx,hg,?_⟩
    intro Z
    obtain ⟨f',c',x',hy,hg',hp'⟩:=ih (h.weak _ Z)
    have he:=evalUnique hx hy
    rw [he]; exact hp'
  | spec x jg d ih =>
    rw [semInst exactAlg]
    obtain ⟨f,c,y,hy,hg,hp⟩:=ih h
    exact ⟨f,c,y,hy,hg,hp _⟩

theorem typedCost {g m a} (d : Aperture.Tier.Native.CBV g [] m a) :
    ∃ f c v,evaluate f (emit m) []=some (c,v) ∧ GoodCost c :=
  let ⟨f,c,v,h,g,_⟩:=fundamental d (α:= fun j _=>by
    cases j with
    | zero=>exact topCandidate
    | succ j=>exact fun _=>topCandidate) (env:=[]) (by intro i a hi h; simp at h)
  ⟨f,c,v,h,g⟩

#print axioms fundamental
#print axioms typedCost
end FiniteTrace.StructuralMajorant
