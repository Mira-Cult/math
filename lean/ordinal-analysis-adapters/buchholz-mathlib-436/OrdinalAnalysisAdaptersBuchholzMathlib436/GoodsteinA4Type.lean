import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinA4Map
import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinEpsilon
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.style.haveILetI false
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal Order Set ClassicalPolynomial
open scoped Ordinal
noncomputable section

abbrev NatA4 := A4Label (fun a b : Nat=>a<b)
def block : Ordinal.{0}:=ω*ω
theorem blockPos : 0<block := mul_pos omega0_pos omega0_pos

def polyPayload : RawLabel Nat→Ordinal.{0}
  | .z | .mω | .mε=>0
  | .unaryU n | .unaryV n=>(n:Ordinal.{0})
  | .pair a b | .vpair a b=>ω*(a:Ordinal.{0})+(b:Ordinal.{0})

theorem polyPairBelow (a b : Nat) : ω*(a:Ordinal.{0})+(b:Ordinal.{0})<block := by
  unfold block
  calc
    ω*(a:Ordinal.{0})+(b:Ordinal.{0})<ω*((a:Ordinal.{0})+1):=by
      rw [mul_add,mul_one]
      exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)
    _≤ω*ω:=mul_le_mul' le_rfl (by rw [←Nat.cast_succ];exact (natCast_lt_omega0 _).le)

theorem payloadBelow (l : RawLabel Nat) : polyPayload l<block := by
  cases l with
  | z | mω | mε=>exact blockPos
  | unaryU n | unaryV n=>exact (natCast_lt_omega0 _).trans_le (le_mul_of_one_le_right' one_lt_omega0.le)
  | pair a b | vpair a b=>exact polyPairBelow _ _

def polyOrd (l : RawLabel Nat) : Ordinal.{0}:=block*l.tag+polyPayload l
theorem polyOrdTagBound (l : RawLabel Nat) : polyOrd l<block*((l.tag:Ordinal.{0})+1) := by
  rw [polyOrd,mul_add,mul_one]
  exact (add_lt_add_iff_left _).mpr (payloadBelow l)

theorem pairLexMono {a b c d : Nat} (h : a<c ∨ a=c ∧ b<d) :
    ω*(a:Ordinal.{0})+(b:Ordinal.{0})<ω*(c:Ordinal.{0})+(d:Ordinal.{0}) := by
  rcases h with h|⟨rfl,h⟩
  · have he : ω*(a:Ordinal.{0})+(b:Ordinal.{0})<ω*((a:Ordinal.{0})+1):=by
      rw [mul_add,mul_one];exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)
    exact he.trans_le ((mul_le_mul' le_rfl (by rw [←Nat.cast_succ];exact Nat.cast_le.mpr (by omega))).trans le_self_add)
  · exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr h)

theorem polyOrdBefore {a b : RawLabel Nat} (h : a.before (·<·) b) : polyOrd a<polyOrd b := by
  rcases h with h|h
  · exact (polyOrdTagBound a).trans_le ((mul_le_mul' le_rfl (by rw [←Nat.cast_succ];exact Nat.cast_le.mpr (by omega))).trans le_self_add)
  · cases a <;> cases b <;> simp [polyOrd,RawLabel.tag,polyPayload] at h ⊢
    · exact h
    · exact h
    · exact pairLexMono h
    · exact pairLexMono h

theorem rawTotal (a b : RawLabel Nat) : a=b ∨ a.before (·<·) b ∨ b.before (·<·) a := by
  cases a <;> cases b <;> simp [RawLabel.before,RawLabel.tag]
  all_goals omega

def a4Value : NatA4→Ordinal.{0}
  | .poly l=>polyOrd l
  | .sep=>block*7
  | .good t=>block*8+value t.val
theorem polyBeforeSepOrd (l : RawLabel Nat) : polyOrd l<block*7 :=
  (polyOrdTagBound l).trans_le (mul_le_mul' le_rfl (by rw [←Nat.cast_succ];exact Nat.cast_le.mpr (show l.tag+1≤7 by have h:=polyTagLe6 l;omega)))
theorem sepBeforeGoodOrd (t : NatGood) : block*7<block*8+value t.val :=
  (mul_lt_mul_of_pos_left (show (7:Ordinal.{0})<8 by exact Nat.cast_lt.mpr (show (7:Nat)<8 by decide)) blockPos).trans_le le_self_add
theorem a4ValueBefore {a b : NatA4} (h : a.before b) : a4Value a<a4Value b := by
  cases a <;> cases b <;> simp [A4Label.before] at h
  · exact polyOrdBefore h
  · exact polyBeforeSepOrd _
  · exact (polyBeforeSepOrd _).trans (sepBeforeGoodOrd _)
  · exact sepBeforeGoodOrd _
  · rename_i g h'
    exact (add_lt_add_iff_left _).mpr (noteBefore g.property h'.property h)
theorem a4Total (a b : NatA4) : a=b ∨ a.before b ∨ b.before a := by
  cases a <;> cases b
  all_goals first
  | exact .inl rfl
  | exact .inr (.inl trivial)
  | exact .inr (.inr trivial)
  | rename_i p q
    rcases rawTotal p q with h|h|h
    · exact .inl (congrArg A4Label.poly h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  | rcases Before.total (r:=fun x y : Nat=>x<y) (fun x y=>by omega) _ _ with h|h|h
    · exact .inl (congrArg A4Label.good (Subtype.ext h))
    · exact .inr (.inl h)
    · exact .inr (.inr h)

instance a4WO : IsWellOrder NatA4 A4Label.before where
  wf:=Subrelation.wf (fun h=>a4ValueBefore h) (InvImage.wf a4Value Ordinal.lt_wf)
  trichotomous a b h k:=by
    rcases a4Total a b with e|e|e
    · exact e
    · exact (h e).elim
    · exact (k e).elim

theorem blockEpsilon : block<(ε₀:Ordinal.{0}) :=
  fixedMulPrincipal (omega0_opow_epsilon 0) (fixedOmega_lt (omega0_opow_epsilon 0)) (fixedOmega_lt (omega0_opow_epsilon 0))
theorem a4ValueBelow (t : NatA4) : a4Value t<(ε₀:Ordinal.{0}) := by
  have hb (n : Nat):block*(n:Ordinal.{0})<ε₀ :=
    fixedMulPrincipal (omega0_opow_epsilon 0) blockEpsilon ((natCast_lt_omega0 _).trans (fixedOmega_lt (omega0_opow_epsilon 0)))
  cases t with
  | poly l=>exact (polyBeforeSepOrd l).trans (hb 7)
  | sep=>exact hb 7
  | good t=>exact fixedAddPrincipal (omega0_opow_epsilon 0) (hb 8) (valueLtEpsilon t.property)

def a4Type : Ordinal.{0}:=Ordinal.type (A4Label.before : NatA4→NatA4→Prop)
theorem a4TypeExact : a4Type=(ε₀:Ordinal.{0}) := by
  apply le_antisymm
  · let e:=Ordinal.enum (A4Label.before : NatA4→NatA4→Prop)
    apply intervalLe (fun x=>⟨a4Value (e x),a4ValueBelow (e x)⟩)
    intro x y h
    exact a4ValueBefore (e.map_rel_iff.mpr h)
  · let f : RelEmbedding (fun a b : NatGood=>Before (·<·) a.val b.val) (A4Label.before : NatA4→NatA4→Prop) :=
      ⟨⟨A4Label.good,by intro a b h;cases h;rfl⟩,fun {a b}=>Iff.rfl⟩
    rw [←goodTypeExact]
    exact f.ordinal_type_le

#print axioms a4TypeExact
end
end OrdinalAnalysis.HereditaryGoodstein
