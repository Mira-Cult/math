import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DialogueRank
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualTypedOrbitProgram
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open Ordinal
open scoped Ordinal
noncomputable section

theorem tagPositionExact {I : Index} [IsWellOrder (TagCarrier I) (@tagLT I)]
    (C : CoherentTags I) (E : Encoding I) (S : ImmediateSuccessors C)
    (q : Nat→Nat→Nat) (Q : HasTagCover C q)
    {i : Nat} {d : Decorated} (h : DecoratedCoherent C q i d) :
    decoratedRank d = Ordinal.typein tagLT (⟨i,h.valid⟩ : TagCarrier I) := by
  induction h with
  | leaf i hi hz =>
    change 0=Ordinal.typein tagLT (⟨i,hi⟩ : TagCarrier I)
    symm
    by_contra! pos
    have eq:=C.zeroExact i hi hz
    subst i
    have lt : (0:Ordinal)<Ordinal.typein tagLT (⟨I.bottom,hi⟩:TagCarrier I) :=
      pos.lt_of_le' zero_le
    obtain ⟨j,hj⟩:=Ordinal.typein_surj tagLT (lt.trans (Ordinal.typein_lt_type tagLT (⟨I.bottom,hi⟩:TagCarrier I)))
    rw [←hj,Ordinal.typein_lt_typein] at lt
    rcases C.min j.val j.property with e|b
    · have z : I.before j.val I.bottom=true := lt
      rw [e] at z
      exact tagIrrefl E hi z
    · exact tagAsymm E hi j.property b lt
  | succ i μ d hi h hc ih =>
    let a : TagCarrier I:=⟨i,hi⟩
    let b : TagCarrier I:=⟨μ,hc.valid⟩
    change decoratedRank d+1=Ordinal.typein tagLT a
    rw [ih]
    have bt : Ordinal.typein tagLT b<Ordinal.typein tagLT a :=
      (Ordinal.typein_lt_typein tagLT).mpr (C.succValid i μ hi h).2
    apply le_antisymm (Order.add_one_le_of_lt bt)
    by_contra! lt
    obtain ⟨j,hj⟩:=Ordinal.typein_surj tagLT (lt.trans (Ordinal.typein_lt_type tagLT a))
    rw [←hj,Ordinal.typein_lt_typein] at lt
    rcases S.cover i μ hi h j.val j.property lt with e|l
    · have je : j=b:=Subtype.ext e
      rw [je] at hj
      exact (lt_add_one _).ne hj
    · have jb : Ordinal.typein tagLT j<Ordinal.typein tagLT b:=(Ordinal.typein_lt_typein tagLT).mpr l
      rw [hj] at jb
      exact (not_lt_of_ge ((lt_add_one _).le)) jb
  | limit i f ds hi h hc ih =>
    let a : TagCarrier I:=⟨i,hi⟩
    let b (n : Nat) : TagCarrier I:=⟨f n,(hc n).valid⟩
    change (⨆ n, decoratedRank (ds n)+1)=Ordinal.typein tagLT a
    simp only [ih]
    apply le_antisymm
    · exact Ordinal.iSup_le fun n=>Order.add_one_le_of_lt ((Ordinal.typein_lt_typein tagLT).mpr (C.limitValid i f hi h n).2)
    · by_contra! lt
      obtain ⟨j,hj⟩:=Ordinal.typein_surj tagLT (lt.trans (Ordinal.typein_lt_type tagLT a))
      rw [←hj,Ordinal.typein_lt_typein] at lt
      have jb : Ordinal.typein tagLT j<Ordinal.typein tagLT (b (q i j.val)):=
        (Ordinal.typein_lt_typein tagLT).mpr (Q i f hi h j.val j.property lt)
      have xx := Ordinal.le_iSup (fun n=>Ordinal.typein tagLT (b n)+1) (q i j.val)
      rw [hj] at jb
      exact not_lt_of_ge (((lt_add_one _).le).trans xx) jb

#print axioms tagPositionExact
end
end NativeLongAsk.IterativeCollapseTerms
