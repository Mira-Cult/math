import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinPRAModel
import FiniteOrderAnalysis.Internal.ApertureDiagramScalar
import FiniteOrderAnalysis.Internal.ApertureDiagramStandard
import FiniteOrderAnalysis.Internal.ApertureSound
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinStandardNumerals
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
noncomputable section
variable {B : Base} {n : Nat}

theorem someDiagram (k : Nat) : Nonempty (Henkin k) := by
  have bad : ¬∃ p : Pf,infer (Ctx.empty k) p=some ⟨[],[Fm.bot]⟩ := by
    rintro ⟨p,h⟩
    exact Aperture.Model.sound h (fun s _=>Aperture.Model.empty s) (by simp [Aperture.Model.side])
      (by simp [Aperture.Model.side,Aperture.Model.holds])
  obtain ⟨M,_⟩:=countermodel (x:=Fm.bot) (k:=k) (by rfl) bad
  exact ⟨M⟩

theorem litNumeral (n : Nat) :
    Numerics.lit B (Aperture.Names.numeral n)=Numerics.numeral B n := by
  induction n with
  | zero => rfl
  | succ n ih=>rw [Aperture.Names.numeral,lit_next,ih,num_s]

theorem evalNumeral (p : PR n) (xs : Fin n→Nat) :
    Numerics.eval B p (fun i=>Numerics.numeral B (xs i))=Numerics.numeral B (p.eval xs) := by
  have h:=correct.mp (Aperture.Names.agrees B.table B.enough p xs)
  have e : Numerics.lit B ∘ Aperture.Names.quoteVec xs = fun i=>Numerics.numeral B (xs i) := by
    funext i;exact litNumeral _
  rw [e,litNumeral] at h
  exact h

theorem mapCons {n : Nat} (a : Nat) (xs : Fin n→Nat) :
    (fun i=>Numerics.numeral B (cons a xs i))=Aperture.PRA.push (Numerics.numeral B a)
      (fun i=>Numerics.numeral B (xs i)) := by
  funext i
  exact Fin.cases rfl (fun _=>rfl) i

theorem mapEmpty : (fun i : Fin 0=>Numerics.numeral B (Fin.elim0 i))=(Fin.elim0 : Fin 0→Q B) := by
  funext i
  exact Fin.elim0 i

theorem at1Numeral (p : PR 1) (a : Nat) :
    Aperture.PRA.at1 p (Numerics.numeral B a)=Numerics.numeral B (Aperture.Code.unary p a) := by
  change Numerics.eval B p (Aperture.PRA.push (Numerics.numeral B a) Fin.elim0)=_
  have h:=evalNumeral (B:=B) p (cons a Fin.elim0)
  rw [mapCons,mapEmpty] at h
  exact h

theorem at2Numeral (p : PR 2) (a b : Nat) :
    Aperture.PRA.at2 p (Numerics.numeral B a) (Numerics.numeral B b)=Numerics.numeral B (test p a b) := by
  change Numerics.eval B p (Aperture.PRA.push (Numerics.numeral B a) (Aperture.PRA.push (Numerics.numeral B b) Fin.elim0))=_
  have h:=evalNumeral (B:=B) p (cons a (cons b Fin.elim0))
  rw [mapCons,mapCons,mapEmpty] at h
  exact h

theorem at3Numeral (p : PR 3) (a b c : Nat) :
    Aperture.PRA.at3 p (Numerics.numeral B a) (Numerics.numeral B b) (Numerics.numeral B c)=
      Numerics.numeral B (p.eval (cons a (cons b (cons c Fin.elim0)))) := by
  change Numerics.eval B p (Aperture.PRA.push (Numerics.numeral B a) (Aperture.PRA.push
    (Numerics.numeral B b) (Aperture.PRA.push (Numerics.numeral B c) Fin.elim0)))=_
  have h:=evalNumeral (B:=B) p (cons a (cons b (cons c Fin.elim0)))
  rw [mapCons,mapCons,mapCons,mapEmpty] at h
  exact h

theorem numeralOne : Numerics.numeral B 1=Aperture.PRA.O := by
  unfold Aperture.PRA.O
  rw [succExact,zeroExact]
  rfl

theorem at1One (p : PR 1) (a : Nat) :
    Aperture.PRA.at1 p (Numerics.numeral B a)=Aperture.PRA.O↔Aperture.Code.unary p a=1 := by
  rw [at1Numeral,←numeralOne,Numerics.num_eq]
theorem at2One (p : PR 2) (a b : Nat) :
    Aperture.PRA.at2 p (Numerics.numeral B a) (Numerics.numeral B b)=Aperture.PRA.O↔test p a b=1 := by
  rw [at2Numeral,←numeralOne,Numerics.num_eq]
theorem at3One (p : PR 3) (a b c : Nat) :
    Aperture.PRA.at3 p (Numerics.numeral B a) (Numerics.numeral B b) (Numerics.numeral B c)=Aperture.PRA.O↔
      p.eval (cons a (cons b (cons c Fin.elim0)))=1 := by
  rw [at3Numeral,←numeralOne,Numerics.num_eq]

/-- No nonstandard code lies below a standard numerical bound. -/
theorem boundedStandard {x : Q B} {n : Nat} (h : x<Numerics.numeral B n) :
    ∃ m : Nat,m<n∧x=Numerics.numeral B m := by
  induction n with
  | zero=>exact (no_lt_zero _ h).elim
  | succ n ih=>
    rcases small_s h with h|h
    · obtain ⟨m,hm,e⟩:=ih h
      exact ⟨m,Nat.lt_trans hm (Nat.lt_succ_self _),e⟩
    · exact ⟨n,Nat.lt_succ_self _,h⟩

theorem numeralLt {a b : Nat} : Numerics.numeral B a<Numerics.numeral B b↔a<b := by
  constructor
  · intro h
    obtain ⟨m,hm,eq⟩:=boundedStandard h
    exact (Numerics.num_eq.mp eq).symm ▸ hm
  · intro h
    induction b with
    | zero=>omega
    | succ b ih=>
      have ha:a≤b:=by omega
      rcases Nat.eq_or_lt_of_le ha with e|l
      · subst a
        rw [num_s]
        exact Numerics.le_refl _
      · rw [num_s]
        exact Numerics.le_trans (ih l) (Numerics.le_s _)

#print axioms someDiagram
#print axioms evalNumeral
#print axioms boundedStandard
end
end FiniteOrderAnalysis.HenkinStandardNumerals

