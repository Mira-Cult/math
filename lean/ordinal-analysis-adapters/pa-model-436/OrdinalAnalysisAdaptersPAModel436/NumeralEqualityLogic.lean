import OrdinalAnalysisAdaptersPAModel436.PATermInstantiation
import OrdinalAnalysisAdaptersPAModel436.PAPropositionalProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem canonicalFormulaEq {a b:M}(ha:VForm a)(hb:VForm b)(h:G a=G b):a=b:=by
  rw [←decodePair a,←decodePair b,((vFormIff _).mp ha).1,((vFormIff _).mp hb).1,h]
theorem canonicalTermEq {a b:M}(ha:VTerm a)(hb:VTerm b)(h:G a=G b):a=b:=by
  rw [←decodePair a,←decodePair b,((vTermIff _).mp ha).1,((vTermIff _).mp hb).1,h]

/-- Atomic substitution has no capture condition, even when all actual
term codes and the chosen variable are nonstandard model values. -/
theorem eqSubstAtomValid (x t u a b:PR k)(v:Fin k→M)
    (ht:VTerm (eval t v))(hu:VTerm (eval u v))(ha:VTerm (eval a v))(hb:VTerm (eval b v)):
    VProof (eval (eqSubstProof x t u (mkEq a b)) v)
      (eval (mkImp (mkEq t u) (mkImp (mkSubst (mkEq a b) x t) (mkSubst (mkEq a b) x u))) v) := by
  apply eqSubstProofValid _ _ _ _ v ht hu (validEq _ _ v ha hb)
  all_goals
    rw [rawEq]
    change at2 safePR (pairN (lit 0) _) _≠Z
    rw [safeAtom _ _ _ _ (Or.inl rfl)]
    exact Equations.nz _

theorem eqSubstFreshVar (x a t:PR k)(v:Fin k→M)
    (ha:VTerm (eval a v))(ht:VTerm (eval t v))
    (fresh:G (eval a v)<ₚ eval x v):
    eval (mkSubst (mkEq a (mkVar x)) x t) v=eval (mkEq a t) v := by
  apply canonicalFormulaEq (validSubst _ _ _ v (validEq _ _ v ha (validVar _ v)) ht) (validEq _ _ v ha ht)
  rw [rawSubst,rawEq,rawEq,rawVar]
  change at2 formSubPR (pairN (lit 0) (pairN _ (pairN Z _))) _=_
  rw [subAtom _ _ _ _ (Or.inl rfl),termFresh _ _ _ fresh ((vTermIff _).mp ha).2,subVar,ite_eq_left rfl]

def eqTransCode (t u w a b:PR k):PR k :=
  let x:=inc (raw t)
  let p:=mkEq t (mkVar x)
  mpProof (mkEq t u) (mkEq t w)
    (mpProof (mkEq u w) (mkImp (mkEq t u) (mkEq t w)) (eqSubstProof x u w p) b) a
theorem eqTransCodeValid (t u w a b:PR k)(v:Fin k→M)
    (ht:VTerm (eval t v))(hu:VTerm (eval u v))(hw:VTerm (eval w v))
    (ha:VProof (eval a v) (eval (mkEq t u) v))(hb:VProof (eval b v) (eval (mkEq u w) v)) :
    VProof (eval (eqTransCode t u w a b) v) (eval (mkEq t w) v) := by
  let x:=inc (raw t)
  have hfr:G (eval t v)<ₚ eval x v:=by unfold x;rw [incE,rawModel];exact leR _
  have hs:=eqSubstAtomValid x u w t (mkVar x) v hu hw ht (validVar _ v)
  have hsu:=eqSubstFreshVar x t u v ht hu hfr
  have hsw:=eqSubstFreshVar x t w v ht hw hfr
  have hs':VProof (eval (eqSubstProof x u w (mkEq t (mkVar x))) v)
      (eval (mkImp (mkEq u w) (mkImp (mkEq t u) (mkEq t w))) v) := by
    simp only [mkImp,canonFE,imp,binModel,rawModel,sndPair,hsu,hsw] at hs ⊢
    exact hs
  exact mpProofValid _ _ _ _ v
    (mpProofValid _ _ _ _ v hs' hb (validImp _ _ v (validEq _ _ v ht hu) (validEq _ _ v ht hw)))
    ha (validEq _ _ v ht hw)

/-- Succ congruence, assembled from the actual equality substitution
axiom and reflexivity, preserving original arithmetic term syntax. -/
def succCongrCode (t u c:PR k):PR k :=
  let x:=inc (raw (mkSucc t))
  let p:=mkEq (mkSucc t) (mkSucc (mkVar x))
  mpProof (mkEq (mkSucc t) (mkSucc t)) (mkEq (mkSucc t) (mkSucc u))
    (mpProof (mkEq t u) (mkImp (mkEq (mkSucc t) (mkSucc t)) (mkEq (mkSucc t) (mkSucc u))) (eqSubstProof x t u p) c)
    (eqReflProof (mkSucc t))

theorem eqSubstFreshSucc (x a t:PR k)(v:Fin k→M)
    (ha:VTerm (eval a v))(ht:VTerm (eval t v))
    (fresh:G (eval a v)<ₚ eval x v):
    eval (mkSubst (mkEq a (mkSucc (mkVar x))) x t) v=eval (mkEq a (mkSucc t)) v := by
  apply canonicalFormulaEq (validSubst _ _ _ v (validEq _ _ v ha (validSucc _ v (validVar _ v))) ht) (validEq _ _ v ha (validSucc _ v ht))
  rw [rawSubst,rawEq,rawEq,rawSucc,rawSucc,rawVar]
  change at2 formSubPR (pairN (lit 0) (pairN _ (pairN (lit 2) (pairN Z _)))) _=_
  rw [subAtom _ _ _ _ (Or.inl rfl),termFresh _ _ _ fresh ((vTermIff _).mp ha).2,subSucc,subVar,ite_eq_left rfl]

theorem succCongrCodeValid (t u c:PR k)(v:Fin k→M)
    (ht:VTerm (eval t v))(hu:VTerm (eval u v))(hc:VProof (eval c v) (eval (mkEq t u) v)) :
    VProof (eval (succCongrCode t u c) v) (eval (mkEq (mkSucc t) (mkSucc u)) v) := by
  let a:=mkSucc t
  let x:=inc (raw a)
  have ha:=validSucc t v ht
  have hb:=validSucc u v hu
  have hfr:G (eval a v)<ₚ eval x v:=by unfold x;rw [incE,rawModel];exact leR _
  have hs:=eqSubstAtomValid x t u a (mkSucc (mkVar x)) v ht hu ha (validSucc _ v (validVar _ v))
  have hst:=eqSubstFreshSucc x a t v ha ht hfr
  have hsu:=eqSubstFreshSucc x a u v ha hu hfr
  have hs':VProof (eval (eqSubstProof x t u (mkEq a (mkSucc (mkVar x)))) v)
      (eval (mkImp (mkEq t u) (mkImp (mkEq a a) (mkEq a (mkSucc u)))) v) := by
    simp only [mkImp,canonFE,imp,binModel,rawModel,sndPair,hst,hsu] at hs ⊢
    exact hs
  exact mpProofValid _ _ _ _ v (mpProofValid _ _ _ _ v hs' hc
    (validImp _ _ v (validEq _ _ v ha ha) (validEq _ _ v ha hb)))
    (eqReflProofValid _ v ha) (validEq _ _ v ha hb)

/-- Left-argument addition congruence, preserving the exact right term. -/
def addLeftCongrCode (t u z c:PR k):PR k :=
  let a:=mkAdd t z
  let x:=inc (add (raw a) (raw z))
  let p:=mkEq a (mkAdd (mkVar x) z)
  mpProof (mkEq a a) (mkEq a (mkAdd u z))
    (mpProof (mkEq t u) (mkImp (mkEq a a) (mkEq a (mkAdd u z))) (eqSubstProof x t u p) c)
    (eqReflProof a)

theorem eqSubstFreshAddLeft (x a t z:PR k)(v:Fin k→M)
    (ha:VTerm (eval a v))(ht:VTerm (eval t v))(hz:VTerm (eval z v))
    (fresh:G (eval a v)<ₚ eval x v)(freshz:G (eval z v)<ₚ eval x v):
    eval (mkSubst (mkEq a (mkAdd (mkVar x) z)) x t) v=eval (mkEq a (mkAdd t z)) v := by
  apply canonicalFormulaEq (validSubst _ _ _ v (validEq _ _ v ha (validAdd _ _ v (validVar _ v) hz)) ht) (validEq _ _ v ha (validAdd _ _ v ht hz))
  rw [rawSubst,rawEq,rawEq,rawAdd,rawAdd,rawVar]
  change at2 formSubPR (pairN (lit 0) (pairN _ (pairN (lit 3) (pairN (pairN Z _) _)))) _=_
  rw [subAtom _ _ _ _ (Or.inl rfl),termFresh _ _ _ fresh ((vTermIff _).mp ha).2,subBinary _ _ _ _ (Or.inl rfl),subVar,ite_eq_left rfl,termFresh _ _ _ freshz ((vTermIff _).mp hz).2]

theorem addLeftCongrCodeValid (t u z c:PR k)(v:Fin k→M)
    (ht:VTerm (eval t v))(hu:VTerm (eval u v))(hz:VTerm (eval z v))
    (hc:VProof (eval c v) (eval (mkEq t u) v)) :
    VProof (eval (addLeftCongrCode t u z c) v) (eval (mkEq (mkAdd t z) (mkAdd u z)) v) := by
  let a:=mkAdd t z
  let x:=inc (add (raw a) (raw z))
  have ha:=validAdd t z v ht hz
  have hb:=validAdd u z v hu hz
  have hfr:G (eval a v)<ₚ eval x v:=by unfold x;rw [incE,addE,rawModel,rawModel];exact leSucc (leParts _ _)
  have hfrz:G (eval z v)<ₚ eval x v:=by unfold x;rw [incE,addE,rawModel,rawModel];exact leSucc (leParts' _ _)
  have hs:=eqSubstAtomValid x t u a (mkAdd (mkVar x) z) v ht hu ha (validAdd _ _ v (validVar _ v) hz)
  have hst:=eqSubstFreshAddLeft x a t z v ha ht hz hfr hfrz
  have hsu:=eqSubstFreshAddLeft x a u z v ha hu hz hfr hfrz
  have hs':VProof (eval (eqSubstProof x t u (mkEq a (mkAdd (mkVar x) z))) v)
      (eval (mkImp (mkEq t u) (mkImp (mkEq a a) (mkEq a (mkAdd u z)))) v) := by
    simp only [mkImp,canonFE,imp,binModel,rawModel,sndPair,hst,hsu] at hs ⊢
    exact hs
  exact mpProofValid _ _ _ _ v (mpProofValid _ _ _ _ v hs' hc
    (validImp _ _ v (validEq _ _ v ha ha) (validEq _ _ v ha hb)))
    (eqReflProofValid _ v ha) (validEq _ _ v ha hb)

theorem eqSubstFreshVarLeft (x a t:PR k)(v:Fin k→M)
    (ha:VTerm (eval a v))(ht:VTerm (eval t v))
    (fresh:G (eval a v)<ₚ eval x v):
    eval (mkSubst (mkEq (mkVar x) a) x t) v=eval (mkEq t a) v := by
  apply canonicalFormulaEq (validSubst _ _ _ v (validEq _ _ v (validVar _ v) ha) ht) (validEq _ _ v ht ha)
  rw [rawSubst,rawEq,rawEq,rawVar]
  change at2 formSubPR (pairN (lit 0) (pairN (pairN Z _) _)) _=_
  rw [subAtom _ _ _ _ (Or.inl rfl),subVar,ite_eq_left rfl,termFresh _ _ _ fresh ((vTermIff _).mp ha).2]

def eqSymmImpCode (t u:PR k):PR k :=
  let x:=inc (raw t)
  let p:=mkEq (mkVar x) t
  let g:=mkEq t u
  let a:=mkEq t t
  let b:=mkEq u t
  ctxMP g a b (eqSubstProof x t u p)
    (mpProof a (mkImp g a) (k1Proof a g) (eqReflProof t))

theorem eqSymmImpValid (t u:PR k)(v:Fin k→M)(ht:VTerm (eval t v))(hu:VTerm (eval u v)):
    VProof (eval (eqSymmImpCode t u) v) (eval (mkImp (mkEq t u) (mkEq u t)) v) := by
  let x:=inc (raw t)
  let p:=mkEq (mkVar x) t
  let g:=mkEq t u
  let a:=mkEq t t
  let b:=mkEq u t
  have hfr:G (eval t v)<ₚ eval x v:=by unfold x;rw [incE,rawModel];exact leR _
  have hs:=eqSubstAtomValid x t u (mkVar x) t v ht hu (validVar _ v) ht
  have hst:=eqSubstFreshVarLeft x t t v ht ht hfr
  have hsu:=eqSubstFreshVarLeft x t u v ht hu hfr
  have hg:=validEq _ _ v ht hu
  have ha:=validEq _ _ v ht ht
  have hb:=validEq _ _ v hu ht
  have hh:VProof (eval (eqSubstProof x t u p) v) (eval (mkImp g (mkImp a b)) v):=by
    unfold p g a b
    simp only [mkImp,canonFE,imp,binModel,rawModel,sndPair,hst,hsu] at hs ⊢
    exact hs
  exact ctxMPValid _ _ _ _ _ v hg ha hb hh
    (mpProofValid _ _ _ _ v (k1ProofValid _ _ v ha hg) (eqReflProofValid _ v ht) (validImp _ _ v hg ha))

def neqSymmCode (t u c:PR k):PR k :=
  mpProof (mkNeg (mkEq t u)) (mkNeg (mkEq u t))
    (negCongrProof (mkEq u t) (mkEq t u) (eqSymmImpCode u t)) c

theorem neqSymmCodeValid (t u c:PR k)(v:Fin k→M)
    (ht:VTerm (eval t v))(hu:VTerm (eval u v))(hc:VProof (eval c v) (eval (mkNeg (mkEq t u)) v)):
    VProof (eval (neqSymmCode t u c) v) (eval (mkNeg (mkEq u t)) v) :=
  mpProofValid _ _ _ _ v (negCongrValid _ _ _ v (validEq _ _ v hu ht) (validEq _ _ v ht hu) (eqSymmImpValid u t v hu ht))
    hc (validNeg _ v (validEq _ _ v hu ht))

def neqSuccCode (t u c:PR k):PR k :=
  mpProof (mkNeg (mkEq t u)) (mkNeg (mkEq (mkSucc t) (mkSucc u)))
    (negCongrProof (mkEq (mkSucc t) (mkSucc u)) (mkEq t u) (pa2Proof t u)) c
theorem neqSuccCodeValid (t u c:PR k)(v:Fin k→M)
    (ht:VTerm (eval t v))(hu:VTerm (eval u v))(hc:VProof (eval c v) (eval (mkNeg (mkEq t u)) v)):
    VProof (eval (neqSuccCode t u c) v) (eval (mkNeg (mkEq (mkSucc t) (mkSucc u))) v) :=
  mpProofValid _ _ _ _ v (negCongrValid _ _ _ v (validEq _ _ v (validSucc _ v ht) (validSucc _ v hu))
    (validEq _ _ v ht hu) (pa2ProofValid t u v ht hu)) hc (validNeg _ v (validEq _ _ v (validSucc _ v ht) (validSucc _ v hu)))
#print axioms eqSymmImpValid
#print axioms neqSymmCodeValid
#print axioms neqSuccCodeValid
#print axioms addLeftCongrCodeValid
#print axioms eqTransCodeValid
#print axioms succCongrCodeValid
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
