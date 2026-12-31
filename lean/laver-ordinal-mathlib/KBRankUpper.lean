import InfinitaryTyped.Bound
import ArrowFloorUpperTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace Aperture.KB.OrdinalUpper
open Ordinal Aperture.Tree Aperture.KB Aperture.Batch
open NativeQuery.TreeOrdinalInterpretation
open scoped Ordinal
noncomputable section

def topMark (t:Tree Nat):Ordinal.{0}:=ω^(ω*rank t)
def weight (t:Tree Nat):Ordinal.{0}:=ω^(ω*rank t+1)
theorem topWeight (t:Tree Nat):topMark t<weight t:=
  (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _)

theorem childWeight (f:Nat→Tree Nat)(i:Nat):weight (f i)<topMark (.node f):=by
  apply (opow_lt_opow_iff_right one_lt_omega0).mpr
  have h:rank (f i)+1≤rank (.node f):=Ordinal.le_iSup (fun n=>rank (f n)+1) i
  have e:ω*rank (f i)+1<ω*(rank (f i)+1):=by
    rw [mul_add,mul_one]
    exact add_lt_add_right one_lt_omega0 _
  exact e.trans_le (mul_le_mul_right h _)

def offset (f:Nat→Tree Nat):Nat→Ordinal.{0}
 | 0=>0
 | n+1=>offset f n+weight (f n)

theorem offsetBelow (f:Nat→Tree Nat)(n:Nat):offset f n<topMark (.node f):=by
  induction n with
  | zero=>exact opow_pos _ omega0_pos
  | succ n ih=>exact isPrincipal_add_omega0_opow _ ih (childWeight f n)

theorem offsetMono (f:Nat→Tree Nat):Monotone (offset f):=by
  apply monotone_nat_of_le_succ
  intro n
  exact le_self_add

def position : Tree Nat→Word→Ordinal.{0}
 | t,[]=>topMark t
 | .leaf,_::_=>0
 | .node f,i::w=>offset f i+position (f i) w

theorem positionBound (t:Tree Nat)(w:Word)(h:valid t w):position t w<weight t:=by
  induction t generalizing w with
  | leaf=>cases w with | nil=>exact topWeight _ | cons i w=>contradiction
  | node f ih=>
    cases w with
    | nil=>exact topWeight _
    | cons i w=>
      exact (isPrincipal_add_omega0_opow _ (offsetBelow f i)
        ((ih i w h).trans (childWeight f i))).trans (topWeight _)

theorem positionChild (f:Nat→Tree Nat)(i:Nat)(w:Word)(h:valid (f i) w):
    position (.node f) (i::w)<topMark (.node f):=
  isPrincipal_add_omega0_opow _ (offsetBelow f i)
    ((positionBound _ _ h).trans (childWeight f i))

theorem positionStrict (t:Tree Nat)(u v:Word)(hu:valid t u)(hv:valid t v)(h:before u v):
    position t u<position t v:=by
  induction t generalizing u v with
  | leaf=>cases u <;> contradiction
  | node f ih=>
    cases u with
    | nil=>contradiction
    | cons i u=>
      cases v with
      | nil=>exact positionChild f i u hu
      | cons j v=>
        simp [before] at h
        rcases h with hij|⟨rfl,h⟩
        · change offset f i+position (f i) u<offset f j+position (f j) v
          calc
            offset f i+position (f i) u<offset f i+weight (f i):=
              add_lt_add_right (positionBound (f i) u hu) _
            _=offset f (i+1):=rfl
            _≤offset f j:=offsetMono f hij
            _≤offset f j+position (f j) v:=le_self_add
        · exact add_lt_add_right (ih i u v hu hv h) _

def paddedLabel (t:Tree Nat)(n:Nat):Ordinal.{0}:=
  if valid t (unpack n) then ω+position t (unpack n) else n

theorem paddedStrict (t:Tree Nat){i j:Nat}(h:(order t).lt i j):
    paddedLabel t i<paddedLabel t j:=by
  change earlier t i j=true at h
  unfold paddedLabel
  cases e:valid t (unpack i) <;> cases f:valid t (unpack j) <;> simp [earlier,e,f] at h ⊢
  · exact_mod_cast h
  · exact (natCast_lt_omega0 i).trans_le le_self_add
  · exact positionStrict t _ _ e f h

theorem epsilonAdd : IsPrincipal (·+·) (ε₀:Ordinal.{0}):=by rw [←omega0_opow_epsilon 0];exact isPrincipal_add_omega0_opow _
theorem epsilonMul : IsPrincipal (·*·) (ε₀:Ordinal.{0}):=by
  have eq:ω^ω^(ε₀:Ordinal.{0})=ε₀:=by rw [omega0_opow_epsilon,omega0_opow_epsilon]
  exact eq ▸ isPrincipal_mul_omega0_opow_opow ε₀

theorem weightBelow (t:Tree Nat)(h:rank t<ε₀):weight t<ε₀:=by
  unfold weight
  have p:ω*rank t+1<ε₀:=epsilonAdd (epsilonMul (omega0_lt_epsilon 0) h) (one_lt_omega0.trans (omega0_lt_epsilon 0))
  rw [←omega0_opow_epsilon 0]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr p

theorem paddedBelow (t:Tree Nat)(h:rank t<ε₀)(n:Nat):paddedLabel t n<ε₀:=by
  unfold paddedLabel
  split
  · rename_i e
    exact epsilonAdd (omega0_lt_epsilon 0) ((positionBound t _ e).trans (weightBelow t h))
  · exact (natCast_lt_omega0 n).trans (omega0_lt_epsilon 0)

theorem paddedUniform (t:Tree Nat)(n:Nat):paddedLabel t n<ω+weight t:=by
  unfold paddedLabel
  split
  · rename_i h;exact add_lt_add_right (positionBound t _ h) ω
  · exact (natCast_lt_omega0 n).trans_le le_self_add

theorem typeinLabel (E:Aperture.Descent.Order)(f:Nat→Ordinal.{0})
    (h:∀ {x y},E.lt x y→f x<f y)(x:Nat):
    Ordinal.typein E.lt x≤f x:=by
  induction x using E.wf.induction with
  | h x ih=>
    by_contra! e
    obtain ⟨y,hy⟩:=Ordinal.typein_surj E.lt (e.trans (Ordinal.typein_lt_type _ _))
    have hyx:E.lt y x:=(Ordinal.typein_lt_typein (r:=E.lt)).mp (hy ▸ e)
    have q:Ordinal.typein E.lt y<Ordinal.typein E.lt y:=(ih y hyx).trans_lt (hy ▸ h hyx)
    exact (lt_irrefl _ q)

theorem typeBound (E:Aperture.Descent.Order)(f:Nat→Ordinal.{0})(h:∀ {x y},E.lt x y→f x<f y)
    (a:Ordinal.{0})(b:∀ x,f x<a):Ordinal.type E.lt≤a:=by
  by_contra! q
  obtain ⟨x,hx⟩:=Ordinal.typein_surj E.lt q
  exact (lt_irrefl _ ((typeinLabel E f h x).trans_lt (hx ▸ b x)))

theorem rankStrict (t:Tree Nat)(h:rank t<ε₀):Ordinal.type (order t).lt<ε₀:=
  (typeBound _ _ (paddedStrict t) _ (paddedUniform t)).trans_lt
    (epsilonAdd (omega0_lt_epsilon 0) (weightBelow t h))

theorem rankUpper (t:Tree Nat)(h:rank t<ε₀):Ordinal.type (order t).lt≤ε₀:=
  (rankStrict t h).le

#print axioms rankUpper
end
end Aperture.KB.OrdinalUpper
