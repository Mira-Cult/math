import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Family
set_option autoImplicit false
set_option maxHeartbeats 400000
universe u v
namespace OrdinalAnalysis.ClassicalPolynomial
open Ordinal Order Set
open scoped Ordinal

/-- The literal polynomial prefix A1, A2, A3. Distinct support-free
separators and unary/pair rows are retained in the label type. -/
inductive RawLabel (X : Type u)
  | z
  | unaryU (x : X)
  | unaryV (x : X)
  | mω
  | pair (a b : X)
  | mε
  | vpair (a b : X)
  deriving Repr
def RawLabel.tag {X : Type u} : RawLabel X→Nat
  | .z=>0 | .unaryU _=>1 | .unaryV _=>2 | .mω=>3 | .pair _ _=>4 | .mε=>5 | .vpair _ _=>6
def RawLabel.stage {X : Type u} : RawLabel X→Nat
  | .z | .unaryU _ | .unaryV _=>1
  | .mω | .pair _ _=>2
  | .mε | .vpair _ _=>3
def RawLabel.support {X : Type u} : RawLabel X→List X
  | .z | .mω | .mε=>[]
  | .unaryU x | .unaryV x=>[x]
  | .pair a b | .vpair a b=>[a,b]
def RawLabel.before {X : Type u} (r : X→X→Prop) (l m : RawLabel X) : Prop :=
  l.tag<m.tag ∨ match l,m with
  | .unaryU x,.unaryU y | .unaryV x,.unaryV y=>r x y
  | .pair a b,.pair c d | .vpair a b,.vpair c d=>r a c ∨ a=c ∧ r b d
  | _,_=>False
abbrev Label (n : Nat) (X : Type u) := {l : RawLabel X // l.stage≤n}
structure Collapse (n : Nat) (o : Ordinal.{u}) where
  theta : Label n (Set.Iio o)→Set.Iio o
  support_lt : ∀ l x,x∈l.val.support→x.val<(theta l).val
  comparison : ∀ l m,RawLabel.before (fun x y : Set.Iio o=>x.val<y.val) l.val m.val →
    (∀ x∈l.val.support,x.val<(theta m).val)→(theta l).val<(theta m).val

namespace Collapse
variable {n : Nat} {o : Ordinal.{u}} (C : Collapse n o)
def z (hn : 1≤n) : Set.Iio o := C.theta ⟨.z,hn⟩
def U (hn : 1≤n) (x : Set.Iio o) : Set.Iio o := C.theta ⟨.unaryU x,hn⟩
def V (hn : 1≤n) (x : Set.Iio o) : Set.Iio o := C.theta ⟨.unaryV x,hn⟩
def P (hn : 2≤n) (a b : Set.Iio o) : Set.Iio o := C.theta ⟨.pair a b,hn⟩
def Q (hn : 3≤n) (a b : Set.Iio o) : Set.Iio o := C.theta ⟨.vpair a b,hn⟩

theorem U_gt (hn : 1≤n) (x : Set.Iio o) : x.val<(C.U hn x).val :=
  C.support_lt ⟨.unaryU x,hn⟩ x (by simp [RawLabel.support])
theorem V_gt (hn : 1≤n) (x : Set.Iio o) : x.val<(C.V hn x).val :=
  C.support_lt ⟨.unaryV x,hn⟩ x (by simp [RawLabel.support])
theorem V_mono (hn : 1≤n) {x y : Set.Iio o} (h : x.val<y.val) :
    (C.V hn x).val<(C.V hn y).val :=
  C.comparison ⟨.unaryV x,hn⟩ ⟨.unaryV y,hn⟩ (.inr h)
    (by intro z hz;simp [RawLabel.support] at hz;subst z;exact h.trans (C.V_gt hn y))
theorem U_below_V (hn : 1≤n) (a b : Set.Iio o) (h : a.val<(C.V hn b).val) :
    (C.U hn a).val<(C.V hn b).val :=
  C.comparison ⟨.unaryU a,hn⟩ ⟨.unaryV b,hn⟩ (.inl (show 1<2 from by decide))
    (by intro x hx;simp [RawLabel.support] at hx;subst x;exact h)
theorem V_limit (hn : 1≤n) (y : Set.Iio o) : IsSuccLimit (C.V hn y).val := by
  apply Ordinal.isSuccLimit_iff.mpr
  refine ⟨(zero_le.trans_lt (C.V_gt hn y)).ne',isSuccPrelimit_of_succ_lt ?_⟩
  intro x hx
  let a : Set.Iio o := ⟨x,hx.trans (C.V hn y).property⟩
  exact (succ_le_iff.mpr (C.U_gt hn a)).trans_lt (C.U_below_V hn a y hx)

include C in
theorem limit (hn : 1≤n) : IsSuccLimit o := by
  apply Ordinal.isSuccLimit_iff.mpr
  refine ⟨(zero_le.trans_lt (C.z hn).property).ne',isSuccPrelimit_of_succ_lt ?_⟩
  intro x hx
  exact (succ_le_iff.mpr (C.U_gt hn ⟨x,hx⟩)).trans_lt (C.U hn ⟨x,hx⟩).property

/-- Strict maps from an ordinal interval never lower an input. -/
theorem pointBound {o : Ordinal.{u}} (f : Set.Iio o→Ordinal.{u})
    (h : ∀ a b : Set.Iio o,a.val<b.val→f a<f b) :
    ∀ x : Set.Iio o,x.val≤f x := by
  have aux : ∀ (x : Ordinal.{u}) (hx : x<o),x≤f ⟨x,hx⟩ := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      by_contra! bad
      let y:=f ⟨x,hx⟩
      have hy : y<x:=bad
      have hya:y<o:=hy.trans hx
      exact (h ⟨y,hya⟩ ⟨x,hx⟩ hy).not_ge (ih y hy hya)
  exact fun x=>aux x.val x.property

theorem V_div (hn : 1≤n) (a : Set.Iio o) :
    ω*((C.V hn a).val/ω)=(C.V hn a).val :=
  div_mul_cancel omega0_ne_zero (isSuccPrelimit_iff_omega0_dvd.mp (C.V_limit hn a).isSuccPrelimit)
theorem V_omega_mul_le (hn : 1≤n) (a : Set.Iio o) :
    ω*a.val≤(C.V hn a).val := by
  have h : a.val≤(C.V hn a).val/ω := by
    apply pointBound (fun x=>(C.V hn x).val/ω) _ a
    intro x y hxy
    have e:=C.V_mono hn hxy
    rw [←C.V_div hn x,←C.V_div hn y] at e
    by_contra! hle
    exact e.not_ge (mul_le_mul' le_rfl hle)
  exact (mul_le_mul' le_rfl h).trans_eq (C.V_div hn a)

include C in
theorem omegaPowerLower (hn : 1≤n) : ω^ω≤o := by
  apply (opow_le_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mpr
  intro b hb
  obtain ⟨k,rfl⟩:=Ordinal.lt_omega0.mp hb
  have h : ∀ k : Nat,(ω:Ordinal.{u})^(k:Ordinal.{u})<o := by
    intro k
    induction k with
    | zero=>
      rw [Nat.cast_zero,opow_zero]
      have h₁ : (1:Ordinal.{u})≤(C.U hn (C.z hn)).val := by
        have hz : (0:Ordinal.{u})<(C.U hn (C.z hn)).val:=zero_le.trans_lt (C.U_gt hn (C.z hn))
        simpa using (succ_le_iff.mpr hz)
      exact h₁.trans_lt (C.U hn (C.z hn)).property
    | succ k ih=>
      have e:=C.V_omega_mul_le hn ⟨ω^(k:Ordinal.{u}),ih⟩
      have eq : ω*(ω^(k:Ordinal.{u}))=ω^((k+1:Nat):Ordinal.{u}) := by
        rw [←opow_one_add]
        congr 1
        exact_mod_cast (Nat.add_comm 1 k)
      rw [←eq]
      exact e.trans_lt (C.V hn ⟨_,ih⟩).property
  exact (h k).le

theorem P_left_gt (hn : 2≤n) (a b : Set.Iio o) : a.val<(C.P hn a b).val :=
  C.support_lt ⟨.pair a b,hn⟩ a (by simp [RawLabel.support])
theorem P_right_gt (hn : 2≤n) (a b : Set.Iio o) : b.val<(C.P hn a b).val :=
  C.support_lt ⟨.pair a b,hn⟩ b (by simp [RawLabel.support])
theorem P_row_mono (hn : 2≤n) (a : Set.Iio o) {b d : Set.Iio o} (h : b.val<d.val) :
    (C.P hn a b).val<(C.P hn a d).val :=
  C.comparison ⟨.pair a b,hn⟩ ⟨.pair a d,hn⟩ (.inr (.inr ⟨rfl,h⟩))
    (by intro x hx;simp [RawLabel.support] at hx;rcases hx with hx|hx <;> subst x
        · exact C.P_left_gt hn a d
        · exact h.trans (C.P_right_gt hn a d))
theorem P_prev_row (hn : 2≤n) {a b c d : Set.Iio o} (h : a.val<c.val)
    (hx : b.val<(C.P hn c d).val) : (C.P hn a b).val<(C.P hn c d).val :=
  C.comparison ⟨.pair a b,hn⟩ ⟨.pair c d,hn⟩ (.inr (.inl h))
    (by intro x hx';simp [RawLabel.support] at hx';rcases hx' with hx'|hx' <;> subst x
        · exact h.trans (C.P_left_gt hn c d)
        · exact hx)
theorem increasingAbove {o k : Ordinal.{u}} (f : Set.Iio o→Ordinal.{u})
    (hm : ∀ a b : Set.Iio o,a.val<b.val→f a<f b) (hk : ∀ a,k≤f a) :
    ∀ a,k+a.val≤f a := by
  intro a
  have he (x : Set.Iio o) : k+(f x-k)=f x:=Ordinal.add_sub_cancel_of_le (hk x)
  have hb : a.val≤f a-k := by
    apply pointBound (fun x=>f x-k) _ a
    intro x y hxy
    have ht:=hm x y hxy
    rw [←he x,←he y] at ht
    exact (add_lt_add_iff_left _).mp ht
  exact (add_le_add le_rfl hb).trans_eq (he a)

theorem opowBelowSucc {a q : Ordinal.{u}} (hq : 1≤q)
    (h : ∀ b<a,ω^(b+1)≤q) : ω^a≤q := by
  by_cases ha:a=0
  · simpa [ha] using hq
  rcases mem_range_succ_or_isSuccPrelimit a with ⟨b,rfl⟩|hb
  · simpa only [succ_eq_add_one] using h b (lt_succ b)
  · have hl : IsSuccLimit a := Ordinal.isSuccLimit_iff.mpr ⟨ha,hb⟩
    apply (opow_le_of_isSuccLimit omega0_ne_zero hl).mpr
    intro b hb
    exact ((opow_le_opow_iff_right one_lt_omega0).mpr (le_of_lt (lt_add_one b))).trans (h b hb)

theorem P_omega_lower (hn : 2≤n) (a b : Set.Iio o) :
    ω^a.val≤(C.P hn a b).val := by
  have aux : ∀ (a : Ordinal.{u}) (ha : a<o),∀ b : Set.Iio o,ω^a≤(C.P hn ⟨a,ha⟩ b).val := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih=>
      intro ha b
      let q := (C.P hn ⟨a,ha⟩ b).val
      have hq : (1:Ordinal.{u})≤q:=by
        have hz:(0:Ordinal.{u})<q:=zero_le.trans_lt (C.P_left_gt hn ⟨a,ha⟩ b)
        simpa using (succ_le_iff.mpr hz)
      apply opowBelowSucc hq
      intro d hd
      let D : Set.Iio o := ⟨d,hd.trans ha⟩
      have ht (x : Set.Iio o) : ω^d+x.val≤(C.P hn D x).val :=
        increasingAbove (fun x=>(C.P hn D x).val) (fun _ _ h=>C.P_row_mono hn D h) (ih d hd (hd.trans ha)) x
      have hn' : ∀ k : Nat,(ω^d)*(k:Ordinal.{u})<q := by
        intro k
        induction k with
        | zero=>simp;exact zero_lt_one.trans_le hq
        | succ k hk=>
          let x : Set.Iio o := ⟨ω^d*(k:Ordinal.{u}),hk.trans (C.P hn ⟨a,ha⟩ b).property⟩
          have h₀:=ht x
          have h₁:=C.P_prev_row hn (a:=D) (b:=x) (c:=⟨a,ha⟩) (d:=b) hd hk
          have he : ω^d*((k+1:Nat):Ordinal.{u})=ω^d+x.val := by
            change ω^d*((k+1:Nat):Ordinal.{u})=ω^d+ω^d*(k:Ordinal.{u})
            calc
              ω^d*((k+1:Nat):Ordinal.{u})=ω^d*((1+k:Nat):Ordinal.{u}):=by rw [Nat.add_comm]
              _=ω^d+ω^d*(k:Ordinal.{u}):=by rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
          rw [he]
          exact h₀.trans_lt h₁
      rw [opow_add_one,←Ordinal.iSup_mul_natCast]
      exact Ordinal.iSup_le (fun k=>(hn' k).le)
  exact aux a.val a.property b

include C in
theorem epsilonLower (hn : 2≤n) : ε₀≤o := by
  apply epsilon_zero_le_of_omega0_opow_le
  apply (opow_le_of_isSuccLimit omega0_ne_zero (C.limit (by omega))).mpr
  intro a ha
  let A : Set.Iio o:=⟨a,ha⟩
  exact (C.P_omega_lower hn A (C.z (by omega))).trans (C.P hn A (C.z (by omega))).property.le

theorem Q_left_gt (hn : 3≤n) (a b : Set.Iio o) : a.val<(C.Q hn a b).val :=
  C.support_lt ⟨.vpair a b,hn⟩ a (by simp [RawLabel.support])
theorem Q_right_gt (hn : 3≤n) (a b : Set.Iio o) : b.val<(C.Q hn a b).val :=
  C.support_lt ⟨.vpair a b,hn⟩ b (by simp [RawLabel.support])
theorem Q_row_mono (hn : 3≤n) (a : Set.Iio o) {b d : Set.Iio o} (h : b.val<d.val) :
    (C.Q hn a b).val<(C.Q hn a d).val :=
  C.comparison ⟨.vpair a b,hn⟩ ⟨.vpair a d,hn⟩ (.inr (.inr ⟨rfl,h⟩))
    (by intro x hx;simp [RawLabel.support] at hx;rcases hx with hx|hx <;> subst x
        · exact C.Q_left_gt hn a d
        · exact h.trans (C.Q_right_gt hn a d))
theorem Q_prev_row (hn : 3≤n) {a b c d : Set.Iio o} (h : a.val<c.val)
    (hx : b.val<(C.Q hn c d).val) : (C.Q hn a b).val<(C.Q hn c d).val :=
  C.comparison ⟨.vpair a b,hn⟩ ⟨.vpair c d,hn⟩ (.inr (.inl h))
    (by intro x hx';simp [RawLabel.support] at hx';rcases hx' with hx'|hx' <;> subst x
        · exact h.trans (C.Q_left_gt hn c d)
        · exact hx)
theorem U_below_Q (hn : 3≤n) (x a b : Set.Iio o) (h : x.val<(C.Q hn a b).val) :
    (C.U (by omega) x).val<(C.Q hn a b).val :=
  C.comparison ⟨.unaryU x,by change 1≤n;omega⟩ ⟨.vpair a b,hn⟩ (.inl (show 1<6 from by decide))
    (by intro y hy;simp [RawLabel.support] at hy;subst y;exact h)
theorem Q_limit (hn : 3≤n) (a b : Set.Iio o) : IsSuccLimit (C.Q hn a b).val := by
  apply Ordinal.isSuccLimit_iff.mpr
  refine ⟨(zero_le.trans_lt (C.Q_left_gt hn a b)).ne',isSuccPrelimit_of_succ_lt ?_⟩
  intro x hx
  let y : Set.Iio o := ⟨x,hx.trans (C.Q hn a b).property⟩
  exact (succ_le_iff.mpr (C.U_gt (by omega) y)).trans_lt (C.U_below_Q hn y a b hx)
theorem P_below_Q (hn : 3≤n) (x y a b : Set.Iio o)
    (hx : x.val<(C.Q hn a b).val) (hy : y.val<(C.Q hn a b).val) :
    (C.P (by omega) x y).val<(C.Q hn a b).val :=
  C.comparison ⟨.pair x y,by change 2≤n;omega⟩ ⟨.vpair a b,hn⟩ (.inl (show 4<6 from by decide))
    (by intro z hz;simp [RawLabel.support] at hz;rcases hz with hz|hz <;> subst z <;> assumption)

theorem normalRangeLower {o : Ordinal.{u}} {F : Ordinal.{u}→Ordinal.{u}}
    (hF : StrictMono F) (f : Set.Iio o→Ordinal.{u})
    (hf : ∀ x y : Set.Iio o,x.val<y.val→f x<f y)
    (hr : ∀ x,f x∈Set.range F) : ∀ x : Set.Iio o,F x.val≤f x := by
  let p (x : Set.Iio o) := Classical.choose (hr x)
  have hp (x : Set.Iio o) : F (p x)=f x:=Classical.choose_spec (hr x)
  have hmono : ∀ x y : Set.Iio o,x.val<y.val→p x<p y := by
    intro x y hxy
    exact hF.lt_iff_lt.mp (by rw [hp,hp];exact hf x y hxy)
  intro x
  exact (hF.monotone (pointBound p hmono x)).trans_eq (hp x)

theorem Q_baseFixed (hn : 3≤n) (a b : Set.Iio o) :
    ω^(C.Q hn a b).val=(C.Q hn a b).val := by
  let q:=(C.Q hn a b).val
  apply le_antisymm _ (right_le_opow _ one_lt_omega0)
  apply (opow_le_of_isSuccLimit omega0_ne_zero (C.Q_limit hn a b)).mpr
  intro x hx
  let A : Set.Iio o:=⟨x,hx.trans (C.Q hn a b).property⟩
  -- use 0, known to be below q
  have h0 : (0:Ordinal.{u})<q:=zero_le.trans_lt (C.Q_left_gt hn a b)
  let Z : Set.Iio o:=⟨0,h0.trans (C.Q hn a b).property⟩
  exact (C.P_omega_lower (by omega) A Z).trans (C.P_below_Q hn A Z a b hx h0).le

theorem Q_veblen_lower (hn : 3≤n) (a b : Set.Iio o) :
    veblen a.val b.val≤(C.Q hn a b).val := by
  have aux : ∀ (a : Ordinal.{u}) (ha : a<o),∀ b : Set.Iio o,veblen a b.val≤(C.Q hn ⟨a,ha⟩ b).val := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih=>
      intro ha
      let A : Set.Iio o:=⟨a,ha⟩
      apply normalRangeLower (veblen_right_strictMono a) (fun x=>(C.Q hn A x).val)
        (fun _ _ h=>C.Q_row_mono hn A h)
      intro b
      let q:=(C.Q hn A b).val
      by_cases az:a=0
      · refine ⟨q,?_⟩
        rw [az,veblen_zero_apply]
        exact C.Q_baseFixed hn A b
      · apply (mem_range_veblen az).mpr
        intro d hd
        apply le_antisymm _ ((isNormal_veblen d).strictMono.le_apply)
        rw [(isNormal_veblen d).apply_of_isSuccLimit (C.Q_limit hn A b)]
        apply Ordinal.iSup_le
        intro x
        let X : Set.Iio o:=⟨x.val,show x.val<o from (show x.val<q from x.property).trans (C.Q hn A b).property⟩
        exact (ih d hd (hd.trans ha) X).trans (C.Q_prev_row hn (a:=⟨d,hd.trans ha⟩) (b:=X) (c:=A) (d:=b) hd x.property).le
  exact aux a.val a.property b

include C in
theorem gammaLower (hn : 3≤n) : Γ₀≤o := by
  apply gamma_zero_le_of_veblen_le
  rw [(isNormal_veblen_zero).apply_of_isSuccLimit (C.limit (by omega))]
  apply Ordinal.iSup_le
  intro a
  let A : Set.Iio o:=⟨a.val,a.property⟩
  let Z : Set.Iio o:=⟨0,show (0:Ordinal.{u})<o from zero_le.trans_lt (show a.val<o from a.property)⟩
  exact (C.Q_veblen_lower hn A Z).trans (C.Q hn A Z).property.le

end Collapse
#print axioms Collapse.omegaPowerLower
#print axioms Collapse.epsilonLower
#print axioms Collapse.gammaLower
end OrdinalAnalysis.ClassicalPolynomial
