import FiniteOrderAnalysis.ArithmeticGraph.GraphSyntax
import FiniteOrderAnalysis.Internal.ApertureDiagramPlane

/-! Literal original arithmetic-language termination formula, equivalent
in every source Henkin model to the existing represented PR sentence. -/
namespace Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section

def representedSentence (p : PR 2) : Fm :=
  .all .nat (.ex .nat (represent p (terms (.var 0) (terms (.var 1) Fin.elim0)) (.succ .zero)))

def arithmeticSentenceSyntax (p : PR 2) : CF 0 :=
  .all (.ex (graph p (fun i=>.var i) (.succ .zero)))

def arithmeticSentence (p : PR 2) : Fm := (arithmeticSentenceSyntax p).raw Fin.elim0

def ArithmeticOnly : Fm→Prop
  | .bot=>True
  | .eq .nat (.num _) (.num _)=>True
  | .eq .. | .mem ..=>False
  | .neg p=>ArithmeticOnly p
  | .and p q | .or p q | .imp p q=>ArithmeticOnly p ∧ ArithmeticOnly q
  | .all .nat p | .ex .nat p=>ArithmeticOnly p
  | .all .. | .ex ..=>False

theorem CF.rawArithmetic {n : Nat} (f : CF n) (xs : Terms n) :
    ArithmeticOnly (f.raw xs) := by
  induction f with
  | bot=>trivial
  | eq=>trivial
  | neg _ h=>exact h _
  | conj _ _ h k | imp _ _ h k=>exact ⟨h _,k _⟩
  | ex _ h | all _ h=>exact h _

theorem arithmeticOnly (p : PR 2) : ArithmeticOnly (arithmeticSentence p) :=
  CF.rawArithmetic _ _

theorem arithmeticWf {k : Nat} (h : 2≤k) (p : PR 2) :
    (arithmeticSentence p).wf (Ctx.empty k)=true := by
  apply CF.wf
  · simp [Ctx.allows,Ctx.empty,SortTy.level];omega
  · intro i; exact Fin.elim0 i

theorem representedWf {k : Nat} (hk : 2≤k) (p : PR 2) :
    (representedSentence p).wf (Ctx.empty k)=true := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  have h : Plane (representedSentence p) := Plane.every (Plane.some (Plane.represented _ _ _))
  refine (h 0 0 (List.replicate j 0)).trans ?_
  apply allN
  change FormOK 2 0 _
  apply representOK
  · intro i
    cases i using Fin.cases with
    | zero=>exact varOK (by decide)
    | succ i=>cases i using Fin.cases with
      | zero=>exact varOK (by decide)
      | succ i=>exact Fin.elim0 i
  · rfl

theorem representedSays {k : Nat} (M : Henkin k) (hk : 2≤k) (p : PR 2) :
    M.truth (representedSentence p) ↔ ∀ b : NumTm, ∃ n : NumTm,
      Graph M p (terms n (terms b Fin.elim0)) (.succ .zero) := by
  unfold representedSentence
  have d : SortTy.nat.level < k := by simp [SortTy.level];omega
  apply Says.everyN (F := fun b => ∃ n : NumTm, Graph M p (terms n (terms b Fin.elim0)) (.succ .zero))
  · intro b _
    change M.truth (.ex .nat (fill 1 (b.lift 0) (represent p (terms (.var 0) (terms (.var 1) Fin.elim0)) (.succ .zero)))) ↔ _
    rw [fillRep,termsMap,termsMap]
    have e : Aperture.Names.slot 1 (b.lift 0) (.var 1) = b.lift 0 := by simp [Aperture.Names.slot,NumTm.subst]
    rw [Aperture.Names.first,e]
    have emp (w : NumTm) (i : Nat) : (fun j : Fin 0 => Aperture.Names.slot i w (Fin.elim0 j)) = Fin.elim0 := by funext j; exact Fin.elim0 j
    rw [emp]
    change M.truth (.ex .nat (represent p (terms (.var 0) (terms (b.lift 0) Fin.elim0)) (.succ .zero))) ↔ _
    apply Says.someN (F := fun n => Graph M p (terms n (terms b Fin.elim0)) (.succ .zero))
    · intro n _
      change M.truth (fill 0 n (represent p (terms (.var 0) (terms (b.lift 0) Fin.elim0)) (.succ .zero))) ↔ _
      rw [fillRep,termsMap,termsMap]
      unfold Graph
      rw [emp]
      have e : Aperture.Names.slot 0 n (b.lift 0) = b := Assign.num_strip _ _
      rw [e]
      rfl
    · exact Shape.ready ⟨d,graphShape hk _ _ _⟩
  · exact Shape.ready ⟨d,d,graphShape hk _ _ _⟩

theorem representedTruth (B : Base) (p : PR 2) :
    B.table.truth (representedSentence p) ↔ ∀ b : Q B, ∃ n : Q B,
      eval B p (addArg n (addArg b Fin.elim0))=S 0 := by
  rw [representedSays B.table B.enough p]
  constructor
  · intro h b
    obtain ⟨n,hn⟩:=h (Numerics.raw b)
    refine ⟨lit B n,?_⟩
    have e := correct.mp hn
    rw [liftArgs,liftArgs,lit_raw,lit_next,lit_zero] at e
    have emp : (lit B ∘ (Fin.elim0 : Terms 0))=Fin.elim0 := by funext i;exact Fin.elim0 i
    rwa [emp] at e
  · intro h b
    obtain ⟨n,hn⟩:=h (lit B b)
    refine ⟨Numerics.raw n,correct.mpr ?_⟩
    rw [liftArgs,liftArgs,lit_raw,lit_next,lit_zero]
    have emp : (lit B ∘ (Fin.elim0 : Terms 0))=Fin.elim0 := by funext i;exact Fin.elim0 i
    rwa [emp]

theorem arithmeticTruth (B : Base) (p : PR 2) :
    B.table.truth (arithmeticSentence p) ↔ ∀ b : Q B, ∃ n : Q B,
      eval B p (addArg n (addArg b Fin.elim0))=S 0 := by
  unfold arithmeticSentence
  rw [CF.truthExact]
  simp only [arithmeticSentenceSyntax,CF.holds]
  have emp : (lit B ∘ (Fin.elim0 : Terms 0))=Fin.elim0 := by funext i;exact Fin.elim0 i
  rw [emp]
  apply forall_congr'
  intro b
  apply exists_congr
  intro n
  exact graphExact (B:=B) p (fun i=>CT.var i) (CT.succ CT.zero) (addArg n (addArg b Fin.elim0))

theorem sameTruth {k : Nat} (hk : 2≤k) (p : PR 2) (M : Henkin k) :
    M.truth (arithmeticSentence p) ↔ M.truth (representedSentence p) :=
  (arithmeticTruth ⟨k,hk,M⟩ p).trans ((representedTruth ⟨k,hk,M⟩ p).symm)

theorem equivalentProvability {k : Nat} (h : 2≤k) (p : PR 2) :
    (∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[arithmeticSentence p]⟩) ↔
    (∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[representedSentence p]⟩) := by
  rw [iffHenkin (arithmeticWf h p),iffHenkin (representedWf h p)]
  exact forall_congr' (sameTruth h p)

#print axioms arithmeticOnly
#print axioms sameTruth
#print axioms equivalentProvability
end
end Aperture.Names.Mixed.Numerics.ArithmeticSyntax
