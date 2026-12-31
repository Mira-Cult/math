import PRAL2BridgeMathlib436.LiteralTermSubstitutionSound

/-! Bounded primitive-recursive assignment agreement on actual free
variables of a raw term. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def lookupAgreePoint : PR 2 :=
  chooseZero (two termOccursLiteral (.proj 0) envX) (constant 1)
    (isEqPR (two lookupLiteral envV (.proj 0)) (two lookupLiteral envA (.proj 0)))

def agreeTermPR : PR 3 :=
  two (every lookupAgreePoint) (inc (.proj 0))
    (Aperture.Code.pair (.proj 0) (Aperture.Code.pair (.proj 1) (.proj 2)))

def agreeTerm (n a b : M) : Prop := ∀ i, i≤ₚn → occursM i n≠Z → lookupM a i=lookupM b i

theorem lookupAgreePointIff (i n a b : M) :
    at2 lookupAgreePoint i (pairN n (pairN a b))=O ↔ (occursM i n≠Z→lookupM a i=lookupM b i) := by
  unfold at2 lookupAgreePoint
  let C:=Aperture.PRA.push i (Aperture.PRA.push (pairN n (pairN a b)) Fin.elim0)
  change eval (chooseZero (two termOccursLiteral (.proj 0) envX) (constant 1)
    (isEqPR (two lookupLiteral envV (.proj 0)) (two lookupLiteral envA (.proj 0)))) C=O ↔ _
  have ex : eval envX C=n:=by rw [envX,oneE,Equations.proj];change F (pairN n (pairN a b))=n;rw [fstPair]
  have ev : eval envV C=a:=by rw [envV,oneE,oneE,Equations.proj];change F (G (pairN n (pairN a b)))=a;rw [sndPair,fstPair]
  have ea : eval envA C=b:=by rw [envA,oneE,oneE,Equations.proj];change G (G (pairN n (pairN a b)))=b;rw [sndPair,sndPair]
  simp only [chooseE,twoE,Equations.proj,ex,ev,ea,constE,condModel,isEqPRModel]
  change (if occursM i n=Z then O else if lookupM a i=lookupM b i then O else Z)=O ↔ _
  by_cases ho:occursM i n=Z <;> by_cases he:lookupM a i=lookupM b i <;> simp [ho,he,O];exact fun h=>Equations.nz Z h.symm

theorem agreeTermIff (n a b : M) :
    at3 agreeTermPR n a b=O ↔ agreeTerm n a b := by
  unfold at3 agreeTermPR
  rw [twoE,incE,pairE,pairE,Equations.proj,Equations.proj,Equations.proj]
  change at2 (every lookupAgreePoint) (S n) (pairN n (pairN a b))=O ↔ _
  rw [everyIff]
  constructor
  · intro h i hi hc
    exact (lookupAgreePointIff i n a b).mp (h i (leSucc hi)) hc
  · intro h i hi
    exact (lookupAgreePointIff i n a b).mpr (h i (lePred hi))

def termAgreementCheck : PR 2 :=
  chooseZero (one termHeightLiteral (.proj 0)) (constant 1)
    (chooseZero (three agreeTermPR (.proj 0) (one first (.proj 1)) (one second (.proj 1))) (constant 1)
      (isEqPR (two evalTermLiteral (one first (.proj 1)) (.proj 0)) (two evalTermLiteral (one second (.proj 1)) (.proj 0))))

theorem termAgreementCheckIff (n a b : M) :
    at2 termAgreementCheck n (pairN a b)=O ↔ (termHeightM n≠Z → agreeTerm n a b → termEvalM a n=termEvalM b n) := by
  unfold at2 termAgreementCheck
  let C:=Aperture.PRA.push n (Aperture.PRA.push (pairN a b) Fin.elim0)
  have ex:eval (one first (.proj 1)) C=a:=by rw [oneE,Equations.proj];change F (pairN a b)=a;rw [fstPair]
  have ey:eval (one second (.proj 1)) C=b:=by rw [oneE,Equations.proj];change G (pairN a b)=b;rw [sndPair]
  change eval (chooseZero (one termHeightLiteral (.proj 0)) (constant 1)
    (chooseZero (three agreeTermPR (.proj 0) (one first (.proj 1)) (one second (.proj 1))) (constant 1)
      (isEqPR (two evalTermLiteral (one first (.proj 1)) (.proj 0)) (two evalTermLiteral (one second (.proj 1)) (.proj 0))))) C=O ↔ _
  simp only [chooseE,threeEActual,twoE,ex,ey,oneE,Equations.proj,constE,isEqPRModel,condModel]
  change (if termHeightM n=Z then O else if at3 agreeTermPR n a b=Z then O else if termEvalM a n=termEvalM b n then O else Z)=O ↔ _
  have range:at3 agreeTermPR n a b=Z∨at3 agreeTermPR n a b=O:=by
    unfold at3 agreeTermPR
    rw [twoE,incE,pairE,pairE,Equations.proj,Equations.proj,Equations.proj]
    unfold at2 Aperture.PRA.Packed.Rows.every
    rw [chooseE,constE,Equations.zero,condModel]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [←agreeTermIff]
  rcases range with r|r <;> by_cases h:termHeightM n=Z <;> by_cases e:termEvalM a n=termEvalM b n <;>
    simp [r,h,e,O,Equations.nz] <;> exact fun h=>Equations.nz Z h.symm

theorem termAgreementSound (n a b : M) (valid:termHeightM n≠Z) (agree:agreeTerm n a b) :
    termEvalM a n=termEvalM b n := by
  apply (termAgreementCheckIff n a b).mp ?_ valid agree
  apply strongBool termAgreementCheck (pairN a b)
  intro m ih
  apply (termAgreementCheckIff m a b).mpr
  intro hv ha
  have sub (z : M) (lt:z<ₚm) (vz:termHeightM z≠Z) (ag:agreeTerm z a b) :=
    (termAgreementCheckIff z a b).mp (ih z lt) vz ag
  rcases termCase m hv with ⟨y,rfl⟩|⟨rfl⟩|⟨y,rfl,vy⟩|⟨tag,y,z,ht,rfl,vy,vz⟩
  · rw [termEvalVar,termEvalVar]
    apply ha y (sndSmall _ _)
    rw [occursVar,ite_eq_left rfl]
    exact Equations.nz _
  · rw [termEvalZero,termEvalZero]
  · have lt:=codeOneSmall 2 (by decide) y
    have ag:agreeTerm y a b:=fun i hi hn=>ha i (leTrans hi (leTrans (leStep _) lt)) (by rwa [occursSucc])
    rw [termEvalSucc,termEvalSucc,sub y lt vy ag]
  · have ly:=codeTwoLeftSmall tag (by omega) y z
    have lz:=codeTwoRightSmall tag (by omega) y z
    have agy:agreeTerm y a b:=by
      intro i hi hn
      apply ha i (leTrans hi (leTrans (leStep _) ly))
      rw [occursBin tag ht,ite_eq_right hn]
      exact Equations.nz _
    have agz:agreeTerm z a b:=by
      intro i hi hn
      apply ha i (leTrans hi (leTrans (leStep _) lz))
      rw [occursBin tag ht]
      by_cases h:occursM i y=Z
      · rw [ite_eq_left h];exact hn
      · rw [ite_eq_right h];exact Equations.nz _
    have sy:=sub y ly vy agy
    have sz:=sub z lz vz agz
    rcases ht with rfl|rfl
    · rw [termEvalAdd,termEvalAdd,sy,sz]
    · rw [termEvalMul,termEvalMul,sy,sz]

#print axioms termAgreementSound
end L2Logic.CodedOmega.Literal.ModelArithmetic
