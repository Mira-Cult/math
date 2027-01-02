import OrdinalAnalysisAdaptersAggregate436.EquationalAggregate
import OrdinalAnalysisAdaptersAggregate436.EquationalDecide
import OrdinalAnalysisAdaptersAggregate436.AddressComparePR
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrderSemantic OrdinalAnalysis

/-! Same parity convention as the actual all-input aggregate: even
indices are base points, odd indices are genuine sum tags.
Comparisons in the finite trace alphabet use the usual numeric order. -/
mutual
def legacy : Position→Address
  | .unit=>.unit
  | .base _ n=>.indexed (2*n) .unit
  | .left a=>.left (legacy a)
  | .right a=>.right (legacy a)
  | .pair a b=>.product (legacy b) (legacy a)
  | .word xs=>legacyWord xs
  | .index n a=>.indexed (2*n+1) (legacy a)
termination_by p=>sizeOf p
decreasing_by all_goals simp_wf <;> omega

def legacyWord : List Position→Address
  | []=>.expNil
  | x::xs=>.expCons (legacy x) (legacyWord xs)
termination_by xs=>sizeOf xs
decreasing_by all_goals simp_wf <;> omega
end

theorem legacyWordExact (xs:List Position):legacyWord xs=Address.exponent (xs.map legacy):=by
  induction xs with
  | nil=>rw [legacyWord];rfl
  | cons x xs ih=>simp [legacyWord,Address.exponent,ih]

abbrev numRel (_:Nat)(a b:Nat):Prop:=a<b

def Faithful (P:Nat→Nat→Prop)(e:Ty):Prop:=
  ∀ x y,Valid P numRel e x→Valid P numRel e y→
    (legacy x=legacy y↔x=y)∧
      (Address.before (legacy x) (legacy y)=true↔Before numRel x y)

theorem faithfulListEq {P:Nat→Nat→Prop}{e:Ty}(h:Faithful P e)
    (xs ys:List Position)(hx:∀x∈xs,Valid P numRel e x)(hy:∀y∈ys,Valid P numRel e y):
    legacyWord xs=legacyWord ys↔xs=ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp [legacyWord]
  | cons a xs ih=>
    cases ys with
    | nil=>simp [legacyWord]
    | cons b ys=>
      simp only [legacyWord,Address.expCons.injEq,List.cons.injEq,
        (h a b (hx _ (by simp)) (hy _ (by simp))).1]
      rw [ih ys (fun x hm=>hx _ (by simp [hm])) (fun y hm=>hy _ (by simp [hm]))]

theorem faithfulListLT {P:Nat→Nat→Prop}{e:Ty}(h:Faithful P e)
    (xs ys:List Position)(hx:∀x∈xs,Valid P numRel e x)(hy:∀y∈ys,Valid P numRel e y):
    Address.before (legacyWord xs) (legacyWord ys)=true↔List.Lex (Before numRel) xs ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp [legacyWord,Address.before]
  | cons a xs ih=>
    cases ys with
    | nil=>simp [legacyWord,Address.before]
    | cons b ys=>
      have q:=h a b (hx _ (by simp)) (hy _ (by simp))
      simp only [legacyWord,Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        q.1,q.2,List.cons_lex_cons_iff]
      rw [ih ys (fun x hm=>hx _ (by simp [hm])) (fun y hm=>hy _ (by simp [hm]))]

theorem faithfulGenerated {P:Nat→Nat→Prop}{e:Ty}(h:Generated e):Faithful P e:=by
  induction h with
  | zero=>intro x y hx _;exact False.elim (noZero hx)
  | one=>
    intro x y hx hy
    rw [validOne.mp hx,validOne.mp hy]
    exact ⟨by simp,⟨by simp [legacy,Address.before],by intro h;cases h⟩⟩
  | param i=>
    intro x y hx hy
    obtain ⟨a,rfl,ha⟩:=validParam.mp hx
    obtain ⟨b,rfl,hb⟩:=validParam.mp hy
    constructor
    · simp [legacy]
      omega
    · simp only [legacy,Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Bool.false_eq_true,and_false,or_false]
      constructor
      · intro h;apply Before.base;change a<b;omega
      · intro h;cases h with | base h=>change a<b at h;omega
  | plus hA hB ha hb=>
    intro x y hx hy
    rcases validPlus.mp hx with ⟨u,rfl,hu⟩|⟨u,rfl,hu⟩ <;>
      rcases validPlus.mp hy with ⟨v,rfl,hv⟩|⟨v,rfl,hv⟩
    · have q:=ha u v hu hv
      exact ⟨by simp [legacy,q.1],by rw [legacy,legacy,Address.before,q.2];exact ⟨Before.left,by intro t;cases t with | left t=>exact t⟩⟩
    · exact ⟨by simp [legacy],⟨fun _=>.across,fun _=>by simp [legacy,Address.before]⟩⟩
    · exact ⟨by simp [legacy],⟨by simp [legacy,Address.before],by intro h;cases h⟩⟩
    · have q:=hb u v hu hv
      exact ⟨by simp [legacy,q.1],by rw [legacy,legacy,Address.before,q.2];exact ⟨Before.right,by intro t;cases t with | right t=>exact t⟩⟩
  | product hA hB ha hb=>
    intro x y hx hy
    obtain ⟨u,v,rfl,hu,hv⟩:=validProduct.mp hx
    obtain ⟨s,t,rfl,hs,ht⟩:=validProduct.mp hy
    have qA:=ha u s hu hs
    have qB:=hb v t hv ht
    constructor
    · simp [legacy,qA.1,qB.1,and_comm]
    · simp only [legacy,Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,qA.2,qB.2,qB.1]
      constructor
      · rintro (h|⟨rfl,h⟩)
        · exact .pairR h
        · exact .pairL h
      · intro h;cases h with
        | pairR h=>exact .inl h
        | pairL h=>exact .inr ⟨rfl,h⟩
  | power hA ha=>
    intro x y hx hy
    obtain ⟨xs,rfl,hxs,_⟩:=validPower.mp hx
    obtain ⟨ys,rfl,hys,_⟩:=validPower.mp hy
    constructor
    · simp [legacy,faithfulListEq ha xs ys hxs hys]
    · rw [legacy,legacy,faithfulListLT ha xs ys hxs hys]
      exact ⟨Before.word,by intro h;cases h with | word h=>exact h⟩
  | indexed hf ih=>
    intro x y hx hy
    obtain ⟨n,u,rfl,hu⟩:=validIndexed.mp hx
    obtain ⟨m,v,rfl,hv⟩:=validIndexed.mp hy
    by_cases eq:n=m
    · subst m
      have q:=ih n u v hu hv
      constructor
      · simp [legacy,q.1]
      · simp only [legacy,Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq, Nat.lt_irrefl,
          false_or,true_and,q.2]
        constructor
        · exact Before.indexP
        · intro h;cases h with
          | indexN h=>exact False.elim (Nat.lt_irrefl _ h)
          | indexP h=>exact h
    · constructor
      · constructor
        · intro h
          simp only [legacy,Address.indexed.injEq] at h
          exact False.elim (eq (by omega))
        · intro h;cases h;exact rfl
      · simp only [legacy,Address.before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        constructor
        · rintro (h|⟨h,_⟩)
          · exact .indexN (by omega)
          · exact False.elim (eq (by omega))
        · intro h;cases h with
          | indexN h=>exact .inl (by omega)
          | indexP h=>exact False.elim (eq rfl)
  | eq e _ ih=>
    intro x y hx hy
    exact ih _ _ ((validEq e).mpr hx) ((validEq e).mpr hy)

theorem legacyPRExact {P:Nat→Nat→Prop}{e:Ty}(h:Generated e)
    {a b:Position}(ha:Valid P numRel e a)(hb:Valid P numRel e b):
    Aperture.Bridge.test addressComparePR (legacy a).code (legacy b).code=1↔Before numRel a b:=by
  rw [addressComparePRExact]
  have eq:((legacy a).before (legacy b)=true)↔Before numRel a b:=(faithfulGenerated h a b ha hb).2
  by_cases he:(legacy a).before (legacy b)=true <;> simp [he,←eq]

#print axioms faithfulGenerated
#print axioms legacyPRExact
end NativeLongAsk.EquationalOrders
