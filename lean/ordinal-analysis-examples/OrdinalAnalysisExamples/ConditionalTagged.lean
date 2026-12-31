import OrdinalAnalysisExamples.ConditionalTail

/-! Numerical tagged sums used in Article 1 Corollary 7.3.  The
object-theoretic derivations of the corresponding cuts remain separate. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.ConditionalTail
open Aperture Bridge Code Aperture.ComputabilityBridge

def taggedValid (D : Nat → Bool) (x : Nat) : Bool :=
  (x%2==0) || D (x/2)

def taggedTest (left right : Nat → Nat → Bool) (x y : Nat) : Bool :=
  bif x%2==0 then (bif y%2==0 then left (x/2) (y/2) else true)
  else (bif y%2==0 then false else right (x/2) (y/2))

theorem tagEvenPR : Primrec (fun x : Nat => x%2==0) :=
  Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)

theorem tagHalfPR : Primrec (fun x : Nat => x/2) :=
  Primrec.nat_div.comp Primrec.id (Primrec.const 2)

theorem taggedValidPR {D : Nat → Bool} (dp : Primrec D) : Primrec (taggedValid D) :=
  Primrec.or.comp tagEvenPR (dp.comp tagHalfPR)

theorem taggedTestPR {l r : Nat → Nat → Bool}
    (lp : Primrec₂ l) (rp : Primrec₂ r) : Primrec₂ (taggedTest l r) := by
  unfold Primrec₂ taggedTest
  let x := tagEvenPR.comp (Primrec.fst (β:=Nat))
  let y := tagEvenPR.comp (Primrec.snd (α:=Nat))
  let u := tagHalfPR.comp (Primrec.fst (β:=Nat))
  let v := tagHalfPR.comp (Primrec.snd (α:=Nat))
  exact Primrec.cond x (Primrec.cond y (lp.comp u v) (Primrec.const true))
    (Primrec.cond y (Primrec.const false) (rp.comp u v))

theorem literalTagged {D : Nat → Bool} {r chk : Nat → Nat → Bool}
    (dp : Primrec D) (rp : Primrec₂ r) (cp : Primrec₂ chk) :
    ∃ d : PR 1, ∃ p : PR 2,
      (∀ x, unary d x=1 ↔ taggedValid D x=true) ∧
      ∀ x y, test p x y=1 ↔ taggedTest chk r x y=true := by
  have h : Primrec (fun x => bif taggedValid D x then 1 else 0) :=
    Primrec.cond (taggedValidPR dp) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨d,hd⟩ := literalPR ((Nat.Primrec'.prim_iff₁).mpr h)
  have k : Primrec₂ (fun x y => bif taggedTest chk r x y then 1 else 0) :=
    Primrec.cond (taggedTestPR cp rp) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨p,hp⟩ := literalPR₂ k
  refine ⟨d,p,?_,?_⟩
  · intro x
    have a := hd (cons x Fin.elim0)
    change unary d x = _ at a
    rw [a]
    simp [cons]
  · intro x y
    rw [hp]
    simp

theorem exactStandardComparison (chk : Nat → Bool) (r : Nat → Nat → Bool)
    (con : ∀ p, chk p=false) (x y : Nat) :
    taggedTest (conditionalTest chk) r x y = taggedTest (fun a b => decide (a<b)) r x y := by
  have same (a b : Nat) : conditionalTest chk a b = decide (a<b) := by
    apply Bool.eq_iff_iff.mpr
    rw [testExact,consistentComparison chk con]
    simp
  unfold taggedTest
  rw [same]

theorem rightCutIncludesTail (chk : Nat → Bool) (r : Nat → Nat → Bool) (a x y : Nat) :
    taggedTest (conditionalTest chk) r (2*x) (2*a+1)=true ∧
    (taggedTest (conditionalTest chk) r (2*x) (2*y)=true ↔ conditionalLess chk x y) := by
  have gx : 2*x%2=0 := by omega
  have gy : 2*y%2=0 := by omega
  have ga : (2*a+1)%2=1 := by omega
  have hx : 2*x/2=x := by omega
  have hy : 2*y/2=y := by omega
  simp [taggedTest,gx,gy,ga,hx,hy,testExact]

theorem finiteCut (chk : Nat → Bool) (r : Nat → Nat → Bool) (m x : Nat)
    (ok : seen chk m=false) :
    taggedTest (conditionalTest chk) r x (2*m)=true ↔ x<2*m ∧ x%2=0 := by
  have gm : 2*m%2=0 := by omega
  have hm : 2*m/2=m := by omega
  by_cases h : x%2=0
  · simp [taggedTest,gm,hm,h,testExact,exactFiniteCut chk m ok]
    omega
  · simp [taggedTest,gm,h]

#print axioms literalTagged
#print axioms exactStandardComparison
#print axioms rightCutIncludesTail
#print axioms finiteCut
end OrdinalProperties.ConditionalTail
