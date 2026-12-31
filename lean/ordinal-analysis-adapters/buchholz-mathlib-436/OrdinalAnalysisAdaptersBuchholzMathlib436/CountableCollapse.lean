import Mathlib.SetTheory.Cardinal.Regular
import OrdinalAnalysisAdaptersBuchholzMathlib436.OrdinaryLeastCollapse
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace OrdinalAnalysis.CountableCollapse
open Ordinal Set Order
open scoped Ordinal Cardinal
universe u

noncomputable abbrev OmegaOne := Set.Iio (ω₁:Ordinal.{0})
structure Frame (Arg : Type u) where
  lt : Arg→Arg→Prop
  wf : WellFounded lt
  support : Arg→List OmegaOne
  countable : ∀ β : OmegaOne, Countable {a : Arg // ∀ x∈support a,x.val<β.val}

namespace Frame
variable {Arg : Type u} (F : Frame Arg)
noncomputable section

theorem omegaLimit : IsSuccLimit (ω₁:Ordinal.{0}) := Cardinal.isSuccLimit_omega 1

def above (x : OmegaOne) : OmegaOne :=
  ⟨x.val+1,omegaLimit.add_one_lt x.property⟩
def startList : List OmegaOne→OmegaOne
  | []=>⟨0,omegaLimit.pos⟩
  | x::xs=>max (above x) (startList xs)

theorem startListAbove (xs : List OmegaOne) (x : OmegaOne) (h : x∈xs) :
    x.val<(startList xs).val := by
  induction xs with
  | nil=>simp at h
  | cons y ys ih=>
    change x.val<(max (above y) (startList ys)).val
    rcases List.mem_cons.mp h with rfl|h
    · exact (lt_add_one _).trans_le (le_max_left _ _)
    · exact (ih h).trans_le (le_max_right _ _)

abbrev Eligible (a : Arg) (β : OmegaOne) :=
  {b : Arg // F.lt b a ∧ ∀ x∈F.support b,x.val<β.val}
theorem eligibleCountable (a : Arg) (β : OmegaOne) : Countable (F.Eligible a β) := by
  letI := F.countable β
  exact Function.Injective.countable (f:=fun b : F.Eligible a β=> (⟨b.val,b.property.2⟩ : {a : Arg // ∀ x∈F.support a,x.val<β.val}))
    (fun _ _ h=>Subtype.ext (congrArg (fun x : {a : Arg // ∀ y∈F.support a,y.val<β.val}=>x.val) h))

def step (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) (β : OmegaOne) : OmegaOne := by
  letI := F.eligibleCountable a β
  let γ : Ordinal.{0} := ⨆ b : F.Eligible a β, (rec b.val b.property.1).val+1
  have hg : γ<ω₁ := Ordinal.iSup_lt_omega_one (fun b=>omegaLimit.add_one_lt (rec b.val b.property.1).property)
  exact max β ⟨γ,hg⟩
theorem stepLe (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) (β : OmegaOne) :
    β.val<(F.step a rec β).val ∨ β.val=(F.step a rec β).val :=
  lt_or_eq_of_le (le_max_left _ _)

theorem stepAbove (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) (β : OmegaOne)
    (b : Arg) (hb : F.lt b a) (hs : ∀ x∈F.support b,x.val<β.val) :
    (rec b hb).val<(F.step a rec β).val := by
  letI := F.eligibleCountable a β
  let γ : Ordinal.{0} := ⨆ b : F.Eligible a β,(rec b.val b.property.1).val+1
  have hγ : (rec b hb).val<γ := Ordinal.lt_iSup_add_one (fun b : F.Eligible a β=>(rec b.val b.property.1).val) ⟨b,hb,hs⟩
  exact hγ.trans_le (le_max_right _ _)

def seq (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) : Nat→OmegaOne
  | 0=>startList (F.support a)
  | n+1=>F.step a rec (seq a rec n)

theorem seqMono (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) :
    Monotone (fun n=>(F.seq a rec n).val) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_of_lt_or_eq (F.stepLe a rec (F.seq a rec n))

def close (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) : OmegaOne :=
  ⟨⨆ n,(F.seq a rec n).val,Ordinal.iSup_lt_omega_one (fun n=>(F.seq a rec n).property)⟩

theorem closeSupport (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) (x : OmegaOne)
    (hx : x∈F.support a) : x.val<(F.close a rec).val :=
  (startListAbove (F.support a) x hx).trans_le (Ordinal.le_iSup (fun n=>(F.seq a rec n).val) 0)

theorem allAtStage (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) (xs : List OmegaOne)
    (h : ∀ x∈xs,x.val<(F.close a rec).val) :
    ∃ n,∀ x∈xs,x.val<(F.seq a rec n).val := by
  induction xs with
  | nil=>exact ⟨0,by simp⟩
  | cons y ys ih=>
    have hy := h y (by simp)
    change y.val<⨆ n,(F.seq a rec n).val at hy
    obtain ⟨n,hn⟩:=Ordinal.lt_iSup_iff.mp hy
    obtain ⟨k,hk⟩:=ih (fun x hx=>h x (by simp [hx]))
    refine ⟨max n k,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hn.trans_le (F.seqMono a rec (le_max_left _ _))
    · exact (hk x hx).trans_le (F.seqMono a rec (le_max_right _ _))

theorem closeCompare (a : Arg) (rec : ∀ b,F.lt b a→OmegaOne) (b : Arg) (hb : F.lt b a)
    (hs : ∀ x∈F.support b,x.val<(F.close a rec).val) :
    (rec b hb).val<(F.close a rec).val := by
  obtain ⟨n,hn⟩:=F.allAtStage a rec (F.support b) hs
  have hstep := F.stepAbove a rec (F.seq a rec n) b hb hn
  exact hstep.trans_le (Ordinal.le_iSup (fun n=>(F.seq a rec n).val) (n+1))

def theta : Arg→OmegaOne := F.wf.fix F.close
theorem thetaEq (a : Arg) : F.theta a=F.close a (fun b _=>F.theta b) :=
  WellFounded.fix_eq _ _ _
theorem thetaSupport (a : Arg) (x : OmegaOne) (h : x∈F.support a) : x.val<(F.theta a).val := by
  rw [thetaEq]
  exact F.closeSupport _ _ _ h
theorem thetaCompare (a b : Arg) (h : F.lt a b) (hs : ∀ x∈F.support a,x.val<(F.theta b).val) :
    (F.theta a).val<(F.theta b).val := by
  rw [F.thetaEq b] at hs ⊢
  exact F.closeCompare b _ a h hs

def collapse : OrdinaryLeastCollapse.Input Arg (ω₁:Ordinal.{0}) :=
  ⟨F.lt,F.wf,F.support,F.theta,F.thetaSupport,F.thetaCompare⟩
#print axioms thetaCompare
#print axioms collapse
end
end Frame
end OrdinalAnalysis.CountableCollapse
