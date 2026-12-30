import FiniteOrderCollapsing.PRA.LazyPRAGeometryShapeK
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
attribute [local instance] Classical.propDecidable
noncomputable section
variable {M : Type} [Ops M] [Model M]

def goodShadowM (s : M) := geoShadowM s=O ∧ shapeShadowM s=O
def goodStepM (s out : M) :=
  out=Z ∨ goodShadowM (P out) ∧ LazyPRCompare.belowM (markerTagsM (P out)) (markerTagsM s)=O

theorem goodStepS (s t : M) (hg : goodShadowM t) (hd : LazyPRCompare.belowM (markerTagsM t) (markerTagsM s)=O) :
   goodStepM s (S t) := Or.inr (by rw [predS];exact ⟨hg,hd⟩)

theorem litLtM (i j : Nat) (h : i<j) : (lit i : M)<ₚ lit j := (litLeIff' (i+1) j).mpr h

theorem evalPrefixExt (e p : M) : ∃ suf, evalMarkPrefixM e p=appendM p suf := by
  unfold evalMarkPrefixM
  split
  · exact ⟨consN (nodeM 0 [lit 5,zeroReceiptM]) Z,rfl⟩
  · exact ⟨Z,(appendRightNilM p).symm⟩

theorem evalPrefixBelowL {e p q : M} (h : geoBelowM p q) : geoBelowM (evalMarkPrefixM e p) q := by
  obtain ⟨suf,hs⟩ := evalPrefixExt e p
  rw [hs];exact geoExtendLeft h suf
theorem evalPrefixBelowR {e p q : M} (h : geoBelowM p q) : geoBelowM p (evalMarkPrefixM e q) := by
  obtain ⟨suf,hs⟩ := evalPrefixExt e q
  rw [hs];exact geoExtendRight h suf

theorem callPrefixExt (f x p r : M) (h : shapeW f) : ∃ suf, callMarkPrefixM f x p r=appendM p suf := by
  have hh := (shapeOpenM f x r h).2
  unfold callMarkPrefixM
  rcases hh with h0|h1|h2
  · simp only [h0,selectM,eq_self,ite_true];exact ⟨_,rfl⟩
  · simp only [h1,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self,prefixSlotM,appendAssocM]
    exact ⟨_,rfl⟩
  · simp only [h2,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self,prefixSlotM,appendAssocM]
    exact ⟨_,rfl⟩
theorem callPrefixBelowL {f x p r q : M} (hf : shapeW f) (h : geoBelowM p q) : geoBelowM (callMarkPrefixM f x p r) q := by
  obtain ⟨suf,hs⟩ := callPrefixExt f x p r hf
  rw [hs];exact geoExtendLeft h suf

theorem goodEval (e env p post l : M) (hk : geoKM l=O) (hp : geoBelowM (boundaryM l) p)
    (he : shapeEnv env) (hs : shapeKM l=O) : goodShadowM (evalStateM e env p post l) :=
  ⟨geoShadowBuild (.eval _ _ _ _ _ hk hp),(shapeShadowEval _ _ _ _ _).mpr ⟨he,hs⟩⟩
theorem goodCall (f x p r post l : M) (hk : geoKM l=O) (hp : geoBelowM (boundaryM l) p)
    (hf : shapeW f) (hx : shapeW x) (hs : shapeKM l=O) : goodShadowM (callStateM f x p r post l) :=
  ⟨geoShadowBuild (.call _ _ _ _ _ _ hk hp),(shapeShadowCall _ _ _ _ _ _).mpr ⟨hf,hx,hs⟩⟩
theorem goodRet (a l : M) (hk : geoKM l=O) (ha : shapeAnswer a) (hs : shapeKM l=O) :
    goodShadowM (retStateM a l) := ⟨geoShadowBuild (.ret _ _ hk),(shapeShadowRet _ _).mpr ⟨ha,hs⟩⟩

theorem evalRetDescent (e env p post l a : M) (hk : geoKM l=O) (hp : geoBelowM (boundaryM l) p)
    (ha : shapeAnswer a) (hs : shapeKM l=O) :
    goodStepM (evalStateM e env p post l) (S (retStateM a l)) := by
  apply goodStepS _ _ (goodRet _ _ hk ha hs)
  rw [markRetM,markEvalM]
  exact evalPrefixBelowR hp

theorem geoEvalStep (n e env p post l : M) (hk : geoKM l=O) (hp : geoBelowM (boundaryM l) p)
    (he : shapeEnv env) (hs : shapeKM l=O) :
    goodStepM (evalStateM e env p post l) (shadowStepM n (evalStateM e env p post l)) := by
  rw [evalStepM]
  unfold evalOutM
  by_cases h0 : fieldM 0 e=lit 0
  · simp only [h0,selectM,eq_self,ite_true]
    split
    · exact Or.inl rfl
    · apply evalRetDescent _ _ _ _ _ _ hk hp _ hs
      exact shapeFinish _ _ (shapeAnsBuild _ _ (shapeEnvGet _ _ he))
  · simp only [h0,selectM,ite_false]
    by_cases h1 : fieldM 0 e=lit 1
    · simp only [h1,eq_self,ite_true]
      apply evalRetDescent _ _ _ _ _ _ hk hp _ hs
      exact shapeFinish _ _ (shapeAnsBuild _ _ (shapeClos _ _ (shapeEnvTake _ _ he)))
    · simp only [h1,ite_false]
      by_cases h2 : fieldM 0 e=lit 2
      · simp only [h2,eq_self,ite_true]
        let newK := nodeM 1 [fieldM 2 e,env,p,post,l]
        have hkg : geoKM newK=O := geoKBuild (.arg _ _ _ _ _ hp hk)
        have hks : shapeKM newK=O := (shapeKArg _ _ _ _ _).mpr ⟨he,hs⟩
        have hnew : geoBelowM (boundaryM newK) (prefixSlotM p (lit 4) zeroReceiptM) := by
          rw [show boundaryM newK=prefixSlotM p (lit 3) zeroReceiptM from boundaryArg _ _ _ _ _]
          exact geoBelowSlots _ _ _ _ _ (litLtM 3 4 (by decide))
        refine goodStepS _ _ (goodEval _ _ _ _ _ hkg hnew he hks) ?_
        rw [markEvalM,markEvalM]
        unfold evalMarkPrefixM at *
        simp only [h2,eq_self,ite_true]
        exact evalPrefixBelowL (e:=fieldM 1 e) (geoBelowSlots p _ _ _ _ (litLtM 4 5 (by decide)))
      · simp only [h2,ite_false]
        by_cases h3 : fieldM 0 e=lit 3
        · simp only [h3,eq_self,ite_true]
          apply evalRetDescent _ _ _ _ _ _ hk hp _ hs
          exact shapeFinish _ _ (shapeAnsBuild _ _ (shapeJoin _ _ _ _ (shapeNumNode _)))
        · simp only [h3,ite_false]
          exact Or.inl rfl

theorem geoCallStep (n f x p r post l : M) (hk : geoKM l=O) (hp : geoBelowM (boundaryM l) p)
    (hf : shapeW f) (hx : shapeW x) (hs : shapeKM l=O) :
    goodStepM (callStateM f x p r post l) (shadowStepM n (callStateM f x p r post l)) := by
  rw [callStepM]
  let o := openM f x r
  let w := fieldM 1 o
  let r' := fieldM 3 o
  let p' := appendM p (fieldM 4 o)
  let post' := appendM (mapM wrapReturnPR (fieldM 5 o)) post
  let a := fieldM 1 w
  let b := fieldM 2 w
  have hh := shapeOpenM f x r hf
  have hp' : geoBelowM (boundaryM l) p' := geoExtendRight hp _
  change goodStepM _ (selectM (fieldM 0 w) 0 [
    S (retStateM (finishM post' (answerM (nodeM 2 [a,x]) O)) l),
    S (evalStateM a (nodeM 5 [x,b]) (prefixSlotM p' Z r') (consN (nodeM 1 []) post') l),
    S (retStateM (answerM x O) (nodeM 3 [a,Z,b,p',r',post',l]))])
  rcases hh.2 with h0|h1|h2
  · change fieldM 0 w=lit 0 at h0
    simp only [h0,selectM,eq_self,ite_true]
    apply goodStepS _ _ (goodRet _ _ hk (shapeFinish _ _ (shapeAnsBuild _ _ (shapeIter _ _ hx))) hs)
    rw [markRetM,markCallM]
    change geoBelowM (boundaryM l) (selectM (fieldM 0 w) 0 [p',prefixSlotM p' (lit 1) r',prefixSlotM p' (S (a⊕ₚ a)) r'])
    simp only [h0,selectM,eq_self,ite_true];exact hp'
  · change fieldM 0 w=lit 1 at h1
    simp only [h1,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
    apply goodStepS _ _ (goodEval _ _ _ _ _ hk (geoExtendRight hp' _) (shapeCons _ _ hx (shapeWClosInv w hh.1 h1)) hs)
    rw [markEvalM,markCallM]
    change geoBelowM (evalMarkPrefixM a (prefixSlotM p' Z r')) (selectM (fieldM 0 w) 0 [p',prefixSlotM p' (lit 1) r',prefixSlotM p' (S (a⊕ₚ a)) r'])
    simp only [h1,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
    exact evalPrefixBelowL (geoBelowSlots _ _ _ _ _ (litLtM 0 1 (by decide)))
  · change fieldM 0 w=lit 2 at h2
    simp only [h2,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
    let newK := nodeM 3 [a,Z,b,p',r',post',l]
    have hkg : geoKM newK=O := geoKBuild (.more _ _ _ _ _ _ _ (leZ _) hp' hk)
    have hks : shapeKM newK=O := (shapeKMore _ _ _ _ _ _ _).mpr ⟨shapeWIterInv w hh.1 h2,hs⟩
    apply goodStepS _ _ (goodRet _ _ hkg (shapeAnsBuild _ _ hx) hks)
    rw [markRetM,markCallM]
    change geoBelowM (boundaryM newK) (selectM (fieldM 0 w) 0 [p',prefixSlotM p' (lit 1) r',prefixSlotM p' (S (a⊕ₚ a)) r'])
    simp only [h2,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
    rw [show boundaryM newK=prefixSlotM p' ((a⊖ₚ Z)⊕ₚ(a⊖ₚ Z)) r' from boundaryMore _ _ _ _ _ _ _,subZ]
    exact geoBelowSlots _ _ _ _ _ (leR _)

theorem moreSlotArithmetic (n j : M) (h : j<ₚ n) :
    let rem := n⊖ₚ j
    let next := n⊖ₚ S j
    (next⊕ₚ next)<ₚ ((rem⊕ₚ rem)⊖ₚ O) ∧ ((rem⊕ₚ rem)⊖ₚ O)<ₚ (rem⊕ₚ rem) := by
  dsimp only
  rw [ltDiff h,addSucc,addS]
  change _<ₚ (S (S ((n⊖ₚ S j)⊕ₚ(n⊖ₚ S j)))⊖ₚ S Z) ∧ _<ₚ _
  simp only [O,subSS,subZ]
  exact ⟨leR _,leR _⟩

theorem geoRetStep (n a l : M) (hk : geoKM l=O)
    (ha : shapeAnswer a) (hs : shapeKM l=O) :
    goodStepM (retStateM a l) (shadowStepM n (retStateM a l)) := by
  rw [retStepM]
  cases geoKInv l hk with
  | done =>
    unfold retOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,Option.getD_some,selectM,eq_self,ite_true]
    exact Or.inl rfl
  | arg e env p post k hp hkg =>
    obtain ⟨he,hks⟩ := (shapeKArg _ _ _ _ _).mp hs
    unfold retOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,Nat.one_ne_zero,ite_false,ite_true,eq_self]
    let newK := nodeM 2 [a,p,post,k]
    have hnewg : geoKM newK=O := geoKBuild (.fn _ _ _ _ hp hkg)
    have hnews : shapeKM newK=O := (shapeKFn _ _ _ _).mpr ⟨ha,hks⟩
    have hnew : geoBelowM (boundaryM newK) (prefixSlotM p (lit 2) zeroReceiptM) := by
      rw [show boundaryM newK=prefixSlotM p (lit 1) zeroReceiptM from boundaryFn _ _ _ _]
      exact geoBelowSlots _ _ _ _ _ (litLtM 1 2 (by decide))
    apply goodStepS _ _ (goodEval _ _ _ _ _ hnewg hnew he hnews)
    rw [markEvalM,markRetM,boundaryArg]
    exact evalPrefixBelowL (geoBelowSlots _ _ _ _ _ (litLtM 2 3 (by decide)))
  | fn f p post k hp hkg =>
    obtain ⟨hf,hks⟩ := (shapeKFn _ _ _ _).mp hs
    unfold retOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,show 2≠0 by decide,show 2≠1 by decide,ite_false,ite_true,eq_self]
    apply goodStepS _ _ (goodCall _ _ _ _ _ _ hkg (geoExtendRight hp _) hf ha hks)
    rw [markCallM,markRetM,boundaryFn]
    exact callPrefixBelowL hf (geoBelowSlots _ _ _ _ _ (litLtM 0 1 (by decide)))
  | more total j f p r post k hj hp hkg =>
    obtain ⟨hf,hks⟩ := (shapeKMore _ _ _ _ _ _ _).mp hs
    unfold retOutM
    simp only [fieldNodeListM,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,selectM,litEqIff,show 3≠0 by decide,show 3≠1 by decide,show 3≠2 by decide,ite_false,ite_true,eq_self]
    split
    · rename_i ht
      let newK := nodeM 3 [total,S j,f,p,r,post,k]
      have hnewg : geoKM newK=O := geoKBuild (.more _ _ _ _ _ _ _ ht hp hkg)
      have hnews : shapeKM newK=O := (shapeKMore _ _ _ _ _ _ _).mpr ⟨hf,hks⟩
      let i := ((total⊖ₚ j)⊕ₚ(total⊖ₚ j))⊖ₚ O
      have hnew : geoBelowM (boundaryM newK) (prefixSlotM p i r) := by
        rw [show boundaryM newK=prefixSlotM p ((total⊖ₚ S j)⊕ₚ(total⊖ₚ S j)) r from boundaryMore _ _ _ _ _ _ _]
        exact geoBelowSlots _ _ _ _ _ (moreSlotArithmetic total j ht).1
      apply goodStepS _ _ (goodCall _ _ _ _ _ _ hnewg hnew hf ha hnews)
      rw [markCallM,markRetM,boundaryMore]
      exact callPrefixBelowL hf (geoBelowSlots _ _ _ _ _ (moreSlotArithmetic total j ht).2)
    · apply goodStepS _ _ (goodRet _ _ hkg (shapeFinish _ _ ha) hks)
      rw [markRetM,markRetM,boundaryMore]
      exact geoExtendRight hp _

theorem geoShapeStep (n s : M) (h : goodShadowM s) : goodStepM s (shadowStepM n s) := by
  cases geoShadowInv s h.1 with
  | eval e env p post k hk hp =>
    obtain ⟨he,hs⟩ := (shapeShadowEval _ _ _ _ _).mp h.2
    exact geoEvalStep n e env p post k hk hp he hs
  | call f x p r post k hk hp =>
    obtain ⟨hf,hx,hs⟩ := (shapeShadowCall _ _ _ _ _ _).mp h.2
    exact geoCallStep n f x p r post k hk hp hf hx hs
  | ret a k hk =>
    obtain ⟨ha,hs⟩ := (shapeShadowRet _ _).mp h.2
    exact geoRetStep n a k hk ha hs

#print axioms geoShapeStep
#print axioms geoRetStep
#print axioms geoEvalStep
#print axioms geoCallStep
end
end FiniteTrace.LazyNumeric

