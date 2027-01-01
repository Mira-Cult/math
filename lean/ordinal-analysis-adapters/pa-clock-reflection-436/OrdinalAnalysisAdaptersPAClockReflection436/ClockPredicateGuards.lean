import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofFinal
import OrdinalAnalysisAdaptersPAModel436.PAModelFreePreserved
import OrdinalAnalysisAdaptersPAModel436.PAModelFreeRemoved
import OrdinalAnalysisAdaptersPAModel436.PAModelSafeInvariant

/-! Literal predicate-only guards for recursive local ordinal jumps.
The entire invariant is checked by primitive recursive numerical tests;
no semantic predicate quantification is used in the finite proof loop. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M]
attribute [local irreducible] formHeightPR termHeightPR freePR varPR safePR formSubPR

/-- The fresh-index safety test for replacing by variable zero implies
that every numerical substitution index passes that same safety test. -/
theorem safeZeroAny (h x:M) : ∀ p:M, p<ₚh → at1 formHeightPR p≠Z →
    at2 safePR p (pairN h (pairN Z Z))≠Z →
    at2 safePR p (pairN x (pairN Z Z))=O := by
  refine strongQF (fun p : M=>p<ₚh→at1 formHeightPR p≠Z→
    at2 safePR p (pairN h (pairN Z Z))≠Z→at2 safePR p (pairN x (pairN Z Z))=O)
    (by unfold LTh LEq;pra_matrix) ?_
  intro p ih hp hv hs
  let k:=F p
  let a:=G p
  let b:=F a
  let c:=G a
  have e : pairN k a=p:=decodePair _
  have d : pairN b c=a:=decodePair _
  by_cases h0:k=Z
  · rw [←e,h0,←d];exact safeAtom 0 _ _ _ (.inl rfl)
  by_cases h1:k=lit 1
  · rw [←e,h1,←d,safeAtom 1 _ _ _ (.inr rfl)];rfl
  by_cases h3:k=lit 3
  · have hb:b<ₚp:=by rw [←e,←d];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚp:=by rw [←e,←d];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    rw [←e,h3,←d,formImp] at hv
    obtain ⟨vb,vc⟩:=(bPos _ _).mp hv
    rw [←e,h3,←d,safeImp] at hs ⊢
    have sb : at2 safePR b (pairN h (pairN Z Z))≠Z:=fun h=>hs (by rw [h,condZ])
    have sc : at2 safePR c (pairN h (pairN Z Z))≠Z:=fun hz=>hs (by rw [condNZ sb,hz])
    rw [ih b hb (leTrans (leTrans hb (leStep _)) hp) vb sb,ih c hc (leTrans (leTrans hc (leStep _)) hp) vc sc,condNZ (show (O:M)≠Z from Equations.nz Z)]
  by_cases h4:k=lit 4
  · have ha:a<ₚp:=by rw [←e];exact rightStrict _ _ h0
    rw [←e,h4,formNeg] at hv
    rw [←e,h4,safeNeg] at hs ⊢
    exact ih a ha (leTrans (leTrans ha (leStep _)) hp) ((uPos _).mp hv) hs
  by_cases h5:k=lit 5
  · have hb:b<ₚp:=by rw [←e,←d];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ h0)
    have hc:c<ₚp:=by rw [←e,←d];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ h0)
    have ne:h≠b:=(ltNe (leTrans (leTrans hb (leStep _)) hp)).symm
    rw [←e,h5,←d,formAll] at hv
    rw [←e,h5,←d,safeAll,ite_eq_right ne,varVar] at hs
    have bn : (Z:M)≠b:=by intro eq;rw [ite_eq_left eq.symm,condS,condZ] at hs;exact hs rfl
    rw [ite_eq_right (Ne.symm bn),condZ,condS] at hs
    rw [←e,h5,←d,safeAll]
    by_cases xx:x=b
    · rw [ite_eq_left xx];rfl
    · rw [ite_eq_right xx,varVar,ite_eq_right (Ne.symm bn),condZ,condS]
      exact ih c hc (leTrans (leTrans hc (leStep _)) hp) ((uPos _).mp hv) hs
  exact False.elim (hv (e ▸ formOther k a h0 h1 h3 h4 h5))

theorem onlyZeroSafe (a x:M)(ha:OnlyZero a):at2 safePR (G a) (pairN x (pairN Z Z))=O :=
  safeZeroAny (S (G a)) x _ (leR _) ((vFormIff _).mp ha.1).2
    (fun h=>Equations.nz Z (ha.2.2.symm.trans h))

theorem onlyZeroIntro (a:M)(hv:VForm a)(hf:∀ x,x≠Z→at2 freePR (G a) x=Z)
    (hs:∀ x,at2 safePR (G a) (pairN x (pairN Z Z))=O):OnlyZero a := by
  refine ⟨hv,everyIff.mpr (fun i _=>(avoidNonzeroExact ..).mpr (hf i)),hs _⟩

theorem termRawAbsent (v:Fin 1→M)(t:PALogic.Spec.PA.Term)(y:M)
    (h:∀ i∈t.vars,y≠varName v i):at2 varPR (rawTerm v t) y=Z := by
  induction t with
  | var x=>rw [termRawVar,varVar,ite_eq_right (h x (by simp [PALogic.Spec.PA.Term.vars]))]
  | zero=>rw [termRawZero,varZero]
  | succ t ih=>rw [termRawSucc,varSucc];exact ih (fun i hi=>h i (by simpa [PALogic.Spec.PA.Term.vars] using hi))
  | add t u ih jh=>rw [termRawAdd,varBinary 3 _ _ _ (.inl rfl),ih (fun i hi=>h i (List.mem_append_left _ hi)),jh (fun i hi=>h i (List.mem_append_right _ hi)),condZ]
  | mul t u ih jh=>rw [termRawMul,varBinary 4 _ _ _ (.inr rfl),ih (fun i hi=>h i (List.mem_append_left _ hi)),jh (fun i hi=>h i (List.mem_append_right _ hi)),condZ]

theorem schemaFreeAbsent (v:Fin 1→M)(ha:OnlyZero (v 0))(p:Form)(y:M)
    (h:∀ i∈p.freeNumVars,y≠varName v i): at2 freePR (rawForm v p) y=Z := by
  induction p with
  | eq t u=>rw [formRawEq,freeAtom 0 _ _ _ (.inl rfl),termRawAbsent _ _ _ (fun i hi=>h i (List.mem_append_left _ hi)),termRawAbsent _ _ _ (fun i hi=>h i (List.mem_append_right _ hi)),condZ]
  | lt t u=>rw [formRawLt,freeAtom 1 _ _ _ (.inr rfl),termRawAbsent _ _ _ (fun i hi=>h i (List.mem_append_left _ hi)),termRawAbsent _ _ _ (fun i hi=>h i (List.mem_append_right _ hi)),condZ]
  | mem t X=>
    rw [formRawMem]
    have ht:=termRawAbsent v t y h
    by_cases hy:y=Z
    · subst y;exact formFreeRemoved _ _ ht _ ((vFormIff _).mp ha.1).2
    · exact formFreePreserved _ _ _ ht _ ((vFormIff _).mp ha.1).2 (onlyZeroFree _ ha _ hy)
  | imp p q ih jh=>rw [formRawImp,freeImp,ih (fun i hi=>h i (List.mem_append_left _ hi)),jh (fun i hi=>h i (List.mem_append_right _ hi)),condZ]
  | neg p ih=>rw [formRawNeg,freeNeg,ih h]
  | all0 i p ih=>
    rw [formRawAll,freeAll]
    by_cases eq:y=varName v i
    · rw [ite_eq_left eq]
    · rw [ite_eq_right eq]
      apply ih
      intro j hj
      by_cases e:j=i
      · subst j;exact eq
      · exact h j (by simp [L2Logic.L2.Form.freeNumVars,hj,e])
  | all1 X p ih=>exact ih h

theorem schemaZeroSafe (v:Fin 1→M)(ha:OnlyZero (v 0))(p:Form)(x:M):
    at2 safePR (rawForm v p) (pairN x (pairN Z Z))=O := by
  induction p with
  | eq=>rw [formRawEq,safeAtom 0 _ _ _ (.inl rfl)];rfl
  | lt=>rw [formRawLt,safeAtom 1 _ _ _ (.inr rfl)];rfl
  | mem t X=>rw [formRawMem,safeSubInvariant _ _ _ _ _ ((vFormIff _).mp ha.1).2];exact onlyZeroSafe _ _ ha
  | imp p q ih jh=>rw [formRawImp,safeImp,ih,jh,condNZ (show (O:M)≠Z from Equations.nz Z)]
  | neg p ih=>rw [formRawNeg,safeNeg,ih]
  | all0 i p ih=>
    rw [formRawAll,safeAll]
    by_cases eq:x=varName v i
    · rw [ite_eq_left eq];rfl
    · have ne:(Z:M)≠varName v i:=ltNe (leTrans (leSucc (leZ _)) (lowLtShift v i))
      rw [ite_eq_right eq,varVar,ite_eq_right (Ne.symm ne),condZ,condS,ih]
  | all1 X p ih=>exact ih

#print axioms safeZeroAny
#print axioms schemaFreeAbsent
#print axioms schemaZeroSafe
open L2Logic.PredicateMacro in
theorem argScope {n:Nat}(a:Arg n)(ts:Fin n→PALogic.Spec.PA.Term)(x:Nat)(h:x∈(a.term ts).vars):∃ i,x∈(ts i).vars := by
  induction a with
  | var i=>exact ⟨i,h⟩
  | zero=>simp [Arg.term,PALogic.Spec.PA.Term.vars] at h
  | succ a ih=>exact ih h

open L2Logic.PredicateMacro L2Logic.L2 in
theorem macroFreeScopeAt {m:Nat}(p:Macro m)(ts:Fin m→PALogic.Spec.PA.Term)(k:Nat)(x:Nat)
    (h:x∈(compileAt p ts k).freeNumVars):∃ i,x∈(ts i).vars := by
  induction p generalizing k with
  | check p args=>
    rw [compileAt,L2Logic.ACA0.Context.graph] at h
    rw [L2Logic.Pi11Controls.ofPA_freeNumVars] at h
    rcases PALogic.PRRepresentation.compile_scope p _ (.num 1) _ h with ho|⟨i,hi⟩
    · simp [PALogic.Spec.PA.Term.num,PALogic.Spec.PA.Term.vars] at ho
    · exact argScope (args i) ts x hi
  | mem arg=>exact argScope arg ts x h
  | imp p q ih jh=>
    rcases List.mem_append.mp h with h|h
    · exact ih ts k h
    · exact jh ts k h
  | neg p ih=>exact ih ts k h
  | all p ih=>
    have hs:=List.mem_filter.mp h
    obtain ⟨i,hi⟩:=ih (Fin.cases (.var k) ts) (k+1) hs.1
    revert hi
    refine Fin.cases ?_ (fun i hi=>⟨i,hi⟩) i
    intro hi
    have eq:x=k:=by simpa [PALogic.Spec.PA.Term.vars] using hi
    simp [eq] at hs

open L2Logic.PredicateMacro in
theorem scopeTwo (p:Macro 2)(x:Nat)(h:x∈(compileAt p twoArgs 2).freeNumVars): x=0∨x=1 := by
  obtain ⟨i,hi⟩:=macroFreeScopeAt p twoArgs 2 x h
  revert hi
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>j.elim0) i) i
  all_goals intro hi
  · exact .inl (by simpa [twoArgs,PALogic.Spec.PA.Term.vars] using hi)
  · change x∈(PALogic.Spec.PA.Term.var 1).vars at hi
    exact .inr (by simpa [PALogic.Spec.PA.Term.vars] using hi)

def shiftedTwice {k:Nat} (p:Form)(n a:PR k) := mkSubst (mkSubst (one (formula p) a)
  (one (PALogic.Schematic.Numeric.shifted 1) a) (one numeralCanonical n)) (one (PALogic.Schematic.Numeric.shifted 0) a) (mkVar .zero)

theorem shiftedTwiceGuard (p:Form)(h:∀ i∈p.freeNumVars,i=0∨i=1)(n a:M)(ha:OnlyZero a):
    OnlyZero (at2 (shiftedTwice p (.proj 0) (.proj 1)) n a) := by
  let v:=push a Fin.elim0
  let f:=rawForm v p
  let z:=varName v 1
  let x:=varName v 0
  let t:=at1 numeralRaw n
  let f1:=at2 formSubPR f (pairN z t)
  let f2:=at2 formSubPR f1 (pairN x (pairN Z Z))
  have hv : at1 formHeightPR f≠Z := ((vFormIff _).mp (formulaValid v ha.1 p)).2
  have ht : at1 termHeightPR t≠Z:=by rw [numeralHeight];exact Equations.nz _
  have h1:at1 formHeightPR f1≠Z:=formSubHeight _ _ ht _ hv
  have h2:at1 formHeightPR f2≠Z:=formSubHeight _ _ (by rw [termVar];exact Equations.nz _) _ h1
  have he:at2 (shiftedTwice p (.proj 0) (.proj 1)) n a=canonFN f2 := by
    unfold shiftedTwice at2
    simp only [mkSubst,canonFE,subst,twoE,pairE,rawModel,oneE,Equations.proj,sndPair,mkVar,var,taggedModel,Equations.zero,numeralCanonical,canonTE]
    have en : G (at1 (canonT (one numeralRaw (.proj 0))) n)=t := by
      unfold t at1
      rw [canonTE,sndPair,oneE,Equations.proj];rfl
    change canonFN (at2 formSubPR (at2 formSubPR f (pairN z (G (at1 (canonT (one numeralRaw (.proj 0))) n)))) (pairN x (pairN Z Z)))=_
    rw [en]
  rw [he]
  apply onlyZeroIntro _ ((canonFValid _).mpr h2)
  · intro y hy
    rw [sndPair]
    have yt : at2 varPR (pairN Z Z) y=Z:=by rw [varVar,ite_eq_right hy]
    by_cases yx:y=x
    · subst y;exact formFreeRemoved _ _ yt _ h1
    · apply formFreePreserved _ _ _ yt _ h1
      by_cases yz:y=z
      · subst y;exact formFreeRemoved _ _ (numeralNoVar _ _) _ hv
      · exact formFreePreserved _ _ _ (numeralNoVar _ _) _ hv
          (schemaFreeAbsent v ha p _ (fun i hi=>by rcases h i hi with rfl|rfl <;> assumption))
  · intro y
    rw [sndPair]
    unfold f2 f1
    rw [safeSubInvariant _ _ _ _ _ h1,safeSubInvariant _ _ _ _ _ hv]
    exact schemaZeroSafe v ha p y

theorem jumpOnlyZero (n a:M)(ha:OnlyZero a):OnlyZero (at2 jumpPR n a) :=
  shiftedTwiceGuard _ (fun _i hi=>scopeTwo _ _ hi) n a ha

theorem dummyOnlyZero (a:M):OnlyZero (at1 (dummy:PR 1) a) := by
  apply onlyZeroIntro _ (dummyValid (push a Fin.elim0))
  · intro x _
    unfold dummy
    rw [rawEq,freeAtom 0 _ _ _ (.inl rfl)]
    simp only [rawZero,varZero,condZ]
  · intro x
    unfold dummy
    rw [rawEq,safeAtom 0 _ _ _ (.inl rfl)]
    rfl

theorem missingOnlyZero (n:M): OnlyZero (at1 missingPR n) := by
  have h:=shiftedTwiceGuard (L2Logic.PredicateMacro.compileAt Aperture.PRA.LiteralDiagonal.Model.Final.missing twoArgs 2)
    (fun _i hi=>scopeTwo _ _ hi) n (at1 (dummy:PR 1) n) (dummyOnlyZero n)
  -- The dummy formula is a closed constant; insertion uses the same
  -- original canonical syntax constructors in both programs.
  have e:at1 missingPR n=at2 (shiftedTwice (L2Logic.PredicateMacro.compileAt Aperture.PRA.LiteralDiagonal.Model.Final.missing twoArgs 2) (.proj 0) (.proj 1)) n (at1 (dummy:PR 1) n) := by
    unfold missingPR missingGoal missingRaw shiftedTwice at1 at2
    simp only [mkSubst,canonFE,subst,twoE,pairE,rawModel,oneE,Equations.proj,sndPair,mkVar,var,taggedModel,Equations.zero,canonTE,constE]
    rfl
  rwa [e]

#print axioms jumpOnlyZero
#print axioms missingOnlyZero
open L2Logic.PredicateMacro in
theorem instImpTag (v:Fin 1→M)(x:Nat)(p q:Form)(n:M):
    let f:=rawForm v (.all0 x (.imp p q))
    F (at2 formSubPR (G (G f)) (pairN (F (G f)) (at1 numeralRaw n)))=lit 3 := by
  dsimp only
  rw [formRawAll,sndPair,sndPair,fstPair,formRawImp,subImp,fstPair]

open L2Logic.PredicateMacro BeeperPA.Ordinal.Coding.Model.Canonical in
theorem stepImpTag (j a:M):F (G (at2 stepFormPR j a))=lit 3 := by
  change F (G (eval (instTopForm (stepAll (.proj 1)) (.proj 0)) (push j (push a Fin.elim0))))=_
  rw [instTopRaw]
  simp only [stepAll,oneE,Equations.proj]
  let x:=PALogic.PRRepresentation.bound (Fin.elim0:Fin 0→PALogic.Spec.PA.Term) .zero
  let ts:Fin 1→PALogic.Spec.PA.Term:=Fin.cases (.var x) Fin.elim0
  let p:=compile (insert jump ti (fun _=>.succ (v 0))) ts
  let q:=compile (subst ti (fun _=>.succ (v 0))) ts
  exact instImpTag (push a Fin.elim0) x p q j

open L2Logic.PredicateMacro Aperture.PRA.LiteralDiagonal.Model.Final in
theorem finalImpTag (n:M):F (G (at1 finalFormPR n))=lit 3 := by
  change F (G (eval (instTopForm finalAll (.proj 0)) (push n Fin.elim0)))=_
  rw [instTopRaw]
  simp only [finalAll,oneE,Equations.proj]
  let x:=PALogic.PRRepresentation.bound (Fin.elim0:Fin 0→PALogic.Spec.PA.Term) .zero
  let ts:Fin 1→PALogic.Spec.PA.Term:=Fin.cases (.var x) Fin.elim0
  let p:=compile tiInput ts
  let q:=compile halt ts
  exact instImpTag (push (at1 (dummy:PR 1) n) Fin.elim0) x p q n

#print axioms stepImpTag
#print axioms finalImpTag
end OrdinalAnalysis.PAReflection.Source
