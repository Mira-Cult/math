import NativeValueRoot
import HenkinPRABridge
import FiniteOrderAnalysis.Internal.ApertureDiagramExact

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names
open Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
open Aperture.MarkerAddress
open Aperture.PRA (at2)

noncomputable section

/-- Source-chain range in the genuine Henkin quotient. Both name
quantifiers are witnessed by one arithmetic formula. -/
def chainRange (B : Base) (G : Nat) (v : Q B) :=
  ∃ i : NumTm, ∃ x : NumTm, B.table.truth (record G i x) ∧ Numerics.lit B x = v

theorem chainRangePredicate (B : Base) (G : Nat) : Predicate B (chainRange B G) := by
  unfold Predicate chainRange
  refine Form.some (s := .nat) (F := fun i (y : NumTm × Unit) => ∃ x : NumTm,
    B.table.truth (record G i x) ∧ Numerics.lit B x = Numerics.lit B y.1) B.low ?_
  refine Form.some (s := .nat) (F := fun x (y : NumTm × (NumTm × Unit)) =>
    B.table.truth (record G y.1 x) ∧ Numerics.lit B x = Numerics.lit B y.2.1) B.low ?_
  apply Form.conj
  · exact Form.mem (s:=.nat) B.table B.enough
      (Atom.pair ((Atom.fresh .nat (ext .nat base)).old) (Atom.fresh .nat _))
      (((root.next .nat).next .nat).next .nat (.set .nat) G)
  · exact same (Term.here B _) ((Term.here B base).old.old)

theorem praLtBridge {B : Base} (a b : Q B) :
    Aperture.PRA.LTh a b ↔ a < b := by
  unfold Aperture.PRA.LTh Aperture.PRA.LEq
  rw [praSucc,praZero]
  change (S a)-b=0 ↔ S a ≤ b
  exact sub_is_zero

theorem praSmallPredicate (B : Base) :
    Predicate B (fun x => Aperture.PRA.LEq x (Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z))) := by
  apply qfBridge
  unfold Aperture.PRA.LEq Aperture.PRA.subM
  pra_matrix

@[irreducible] def valueOrder (qu tf cf : PR 1) : PR 2 :=
  beforeCodePR (nativeInterface (macroPR qu sourceRelPR) tf cf) numeral0Code

/-- If a Henkin graph purported to descend in this exact root order,
then every recorded range element would have a smaller successor
(except possibly the one transition to the invalid-code block). -/
theorem chainRangeStep (B : Base) (G : Nat) (qu tf cf : PR 1)
    (h : Chain B.table (valueOrder qu tf cf) G) (x : Q B)
    (hx : chainRange B G x) :
    ∃ y, chainRange B G y ∧
      ((Aperture.PRA.LEq y (Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z)) ↔
         Aperture.PRA.LEq x (Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z))) ∧ y < x ∨
       ¬ Aperture.PRA.LEq y (Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z)) ∧
          Aperture.PRA.LEq x (Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z))) := by
  obtain ⟨i,t,ht,rfl⟩ := hx
  obtain ⟨u,hu⟩ := h.1.1 i.succ
  have hrel := h.2 i t u ht hu
  have he := (correct (B:=B) (p:=valueOrder qu tf cf)
    (xs:=terms u (terms t Fin.elim0)) (y:=NumTm.zero.succ)).mp hrel
  have he' : Aperture.PRA.at2 (valueOrder qu tf cf) (Numerics.lit B u) (Numerics.lit B t) =
      Aperture.PRA.O := by
    rw [liftArgs,liftArgs,lit_next,lit_zero] at he
    have he0 : (Numerics.lit B ∘ (Fin.elim0 : Terms 0)) = Fin.elim0 := by
      funext i; exact Fin.elim0 i
    rw [he0] at he
    rw [Aperture.PRA.O,praSucc,praZero]
    exact he
  refine ⟨Numerics.lit B u,⟨i.succ,u,hu,rfl⟩,?_⟩
  rw [valueOrder] at he'
  rcases valueBefore qu tf cf _ _ he' with ⟨p,q⟩|h
  · exact .inl ⟨p,(praLtBridge _ _).mp q⟩
  · exact .inr h

/-- All internally represented descending streams are impossible, by
witnessed course-of-values induction on the range. This is not a
well-foundedness argument over external standard names. -/
theorem valueHenkinTerminates (M : Henkin 2) (qu tf cf : PR 1) :
    Terminates M (valueOrder qu tf cf) := by
  by_cases hterm : Terminates M (valueOrder qu tf cf)
  · exact hterm
  exfalso
  obtain ⟨G,hg⟩ := chain.mp hterm
  let B : Base := ⟨2,by decide,M⟩
  let Small : Q B → Prop := fun x => Aperture.PRA.LEq x (Aperture.PRA.S (Aperture.PRA.S Aperture.PRA.Z))
  let R := chainRange B G
  have hp : Predicate B R := chainRangePredicate B G
  have hs : Predicate B Small := praSmallPredicate B
  have noneInvalid : ∀ x : Q B, ¬ (R x ∧ ¬ Small x) := by
    apply strongQ (P := fun x : Q B => ¬ (R x ∧ ¬ Small x)) (Form.neg (Form.conj hp (Form.neg hs)))
    intro x ih hx
    obtain ⟨y,hy,e⟩ := chainRangeStep B G qu tf cf hg x hx.1
    rcases e with ⟨p,q⟩|⟨_,bad⟩
    · exact ih y q ⟨hy,fun hy' => hx.2 (p.mp hy')⟩
    · exact hx.2 bad
  have noneRange : ∀ x : Q B, ¬ R x := by
    apply strongQ (P := fun x : Q B => ¬ R x) (Form.neg hp)
    intro x ih hx
    obtain ⟨y,hy,e⟩ := chainRangeStep B G qu tf cf hg x hx
    rcases e with ⟨_,q⟩|⟨hny,_⟩
    · exact ih y q hy
    · exact noneInvalid y ⟨hy,hny⟩
  obtain ⟨t,ht⟩ := hg.1.1 .zero
  exact noneRange (Numerics.lit B t) ⟨.zero,t,ht,rfl⟩

/-- A literal accepted Stock proof of the actual marker-order WO
statement for the fixed grade-zero Church value, with arbitrary
canonical syntax flags and quiet predicate. In particular it
instantiates the historical numerical marker checker; no prior
operational rank-cut theorem is used. -/
theorem valueRootStock (qu tf cf : PR 1) :
    ∃ p : Pf, infer (Ctx.empty 2) p = some ⟨[],[WO (formula (valueOrder qu tf cf))]⟩ :=
  (iffStock (valueOrder qu tf cf) (by decide : 2 ≤ 2)).mpr (fun M => valueHenkinTerminates M qu tf cf)

#print axioms henkinModel
#print axioms valueRootStock
end
end NativeLongAsk.FinitePlan.Numeric
