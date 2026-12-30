import StockD4InferHeapReady

/-! Standard finite tag catalogue only. All payload arithmetic, earlier
table reads, and scoped child paths remain arbitrary model values. -/
set_option warningAsError true
set_option autoImplicit false
namespace Aperture.PRA.StockD4SourceHeight
open Bridge Code StockSponsor.PRA
open StockD4RootCutGeometry (height_nonzero)
open StockIndexedSourcePRBounds (heightPR heightStep srcTag srcField matchGroup testTag)
open StockIndexedSourcePRRoute (childPtr nextCtx stateChildPR)
open StockModelCutRoutes (inTags_model)
open StockModelSourceGrammar (Parsed nth_payload_lower cannot_zero)
open StockModelCompilerMenu (tag_parsed proofSlot field_owned)
open StockModelCutSource (cutWord)
open StockWordFields (nth field_model const_model)
open StockD4LeafInfer (tagWord)
open StockLegacyInitGate (equalEval)
open StockIndexedUnifiedPRRawRoles (big)
open StockIndexedUnifiedPRTable (priorPR tablePR)
open StockPairRaw (cons_eta)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def left (j : Nat) : Option Nat :=
  if j ∈ [2,3,6,7,8,13,14,17,18] then some 2 else
  if j ∈ [4,5,9,10,11,12,15,16] then some 1 else
  if j ∈ [19,20,21,22] then some 4 else none

def right (j : Nat) : Option Nat :=
  if j = 8 then some 3 else if j ∈ [11,15,16] then some 2 else none

def chosen (j : Nat) (bit : Bool) :=
  if bit then right j else left j

noncomputable def maxM (a b : M) : M := if a ≤ₚ b then b else a

noncomputable def heightExpr (j : Nat) (row : Nat → M) : M :=
  if j ∈ [2,3,6,7,13,14,17,18] then S (row 2) else
  if j ∈ [4,5,9,10,12] then S (row 1) else
  if j ∈ [19,20,21,22] then S (row 4) else
  if j = 8 then S (maxM (row 2) (row 3)) else
  if j ∈ [11,15,16] then S (maxM (row 1) (row 2)) else O

theorem tag_head (p : M) (live : p ≠ Z) : tagWord p = head p := by
  have h := (cons_eta p live).symm
  conv => lhs; unfold tagWord; arg 1; arg 1; rw [h]
  unfold consN
  rw [predS,fstPair]

omit [Model M] in
theorem nth_tail (p : M) (n : Nat) : nth (tail p) n = nth p (n+1) := by
  have q (n : Nat) : StockWordFields.tailN n (tail p) = tail (StockWordFields.tailN n p) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [StockWordFields.tailN,ih]
  change head (StockWordFields.tailN n (tail p)) = head (tail (StockWordFields.tailN n p))
  rw [q]

theorem field_raw {k : Nat} (u : PR k) (i : Nat) (v : Fin k → M) (live : eval u v ≠ Z) :
    eval (srcField u i) v = nth (eval u v) (i+1) := by
  have g : G (P (eval u v)) = tail (eval u v) := by
    conv => lhs; arg 1; arg 1; rw [← cons_eta (eval u v) live]
    unfold consN
    rw [predS,sndPair]
  unfold srcField
  rw [field_model,oneE,oneE,gE,predE,g,nth_tail]

theorem pointer (p : M) (j : Nat) (t : head p = lit j) (live : p ≠ Z) (b : Bool) :
    at2 childPtr p (if b then O else Z) =
      match chosen j b with | none => Z | some k => nth p k := by
  let v := push p (push (if b then O else Z) Fin.elim0)
  have v0 : v 0 = p := rfl
  have v1 : v 1 = (if b then O else Z) := rfl
  have tg : eval (srcTag (.proj 0)) v = lit j := by
    rw [StockD4LeafInfer.tag_eval,Equations.proj,v0,tag_head p live,t]
  have fld (i : Nat) : eval (srcField (.proj 0) i) v = nth p (i+1) := by
    rw [field_raw _ _ _ (by rw [Equations.proj,v0]; exact live),Equations.proj,v0]
  change eval childPtr v = _
  cases b
  · unfold childPtr chosen left
    rw [eqIfSame _ _ _ _ _ (by rw [Equations.proj,v1,Equations.zero]; rfl)]
    simp only [StockModelCutRoutes.group _ _ _ _ _ tg,fld,Equations.zero,Bool.false_eq_true,ite_false]
    by_cases h : j ∈ [2,3,6,7,8,13,14,17,18]
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
      by_cases k : j ∈ [4,5,9,10,11,12,15,16]
      · rw [ite_eq_left k,ite_eq_left k]
      · rw [ite_eq_right k,ite_eq_right k]
        by_cases m : j ∈ [19,20,21,22] <;> simp [m]
  · unfold childPtr chosen right
    rw [eqIfDiff _ _ _ _ _ (by rw [Equations.proj,v1,Equations.zero]; exact oneNeZero),
       eqIfSame _ _ _ _ _ (by rw [Equations.proj,v1,incE,Equations.zero]; rfl)]
    simp only [testTag,equalEval,tg,const_model,StockStackGo.lit_eq,
      StockModelCutRoutes.group _ _ _ _ _ tg,fld,Equations.zero,ite_true]
    by_cases h : j = 8
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
      by_cases k : j ∈ [11,15,16] <;> simp [k]

theorem state_model (p c a : M) :
    at2 stateChildPR (pairN c p) a = cond (at2 childPtr p a) Z
      (S (pairN (at2 nextCtx p c) (at2 childPtr p a))) := by
  let v := push (pairN c p) (push a Fin.elim0)
  have v0 : v 0 = pairN c p := rfl
  have v1 : v 1 = a := rfl
  change eval stateChildPR v = _
  unfold stateChildPR
  simp only [chooseE,twoE,oneE,Equations.proj,v0,v1,fE,gE,fstPair,sndPair,
    Equations.zero,incE,pairE]

def oldChild (p : M) (n : Nat) : M :=
  head (run StockIndexedUnifiedPRScaffold.tailPR (p ⊖ₚ S (nth p n)) (at1 (tablePR heightStep) p))

theorem height_word (p : M) (j : Nat) (t : head p = lit j) (live : p ≠ Z) :
    at1 heightPR p = heightExpr j (oldChild p) := by
  rw [heightPR,appendPR_eq]
  let v := push p (push (at1 (tablePR heightStep) p) Fin.elim0)
  have v0 : v 0 = p := rfl
  have v1 : v 1 = at1 (tablePR heightStep) p := rfl
  have tg : eval (srcTag (.proj 0)) v = lit j := by
    rw [StockD4LeafInfer.tag_eval,Equations.proj,v0,tag_head p live,t]
  have fld (i : Nat) : eval (srcField (.proj 0) i) v = nth p (i+1) := by
    rw [field_raw _ _ _ (by rw [Equations.proj,v0]; exact live),Equations.proj,v0]
  have prior (i : Nat) : eval (priorPR (.proj 0) (srcField (.proj 0) i) (.proj 1)) v =
      oldChild p (i+1) := by
    rw [StockActualTable.prior_model,Equations.proj,Equations.proj,v0,v1,fld]
    rfl
  change eval heightStep v = _
  unfold heightStep heightExpr
  simp only [StockModelCutRoutes.group _ _ _ _ _ tg,testTag,equalEval,tg,const_model,StockStackGo.lit_eq,
    incE,prior,Equations.zero]
  have max_case (a b : PR 2) :
      eval (big a b) v = maxM (eval a v) (eval b v) := by
    unfold big maxM
    rw [chooseE,subE]
    by_cases h : eval a v ≤ₚ eval b v
    · rw [show eval a v ⊖ₚ eval b v = Z from h,condZ,ite_eq_left h]
    · rw [condNZ h,ite_eq_right h]
  simp only [max_case,prior]
  rfl

theorem oldChild_height (p : M) (i : Nat) (h : S (nth p i) ≤ₚ p) :
    oldChild p i = at1 heightPR (nth p i) :=
  StockActualTable.exact_earlier _ _ _ h

theorem max_left (a b : M) : a ≤ₚ maxM a b := by
  unfold maxM
  by_cases h : a ≤ₚ b
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact leR _

theorem max_right (a b : M) : b ≤ₚ maxM a b := by
  unfold maxM
  rcases leOrLt a b with h|h
  · rw [ite_eq_left h]; exact leR _
  · by_cases q : a ≤ₚ b
    · rw [ite_eq_left q]; exact leR _
    · rw [ite_eq_right q]; exact leTrans (leStep _) h

theorem height_selected (j k : Nat) (bit : Bool) (bound : j < 29)
    (h : chosen j bit = some k) (f : Nat → M) : f k <ₚ heightExpr j f := by
  have cs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases bit <;>
    simp (config := {decide:=true}) [chosen,left,right] at h <;>
    subst k <;> simp (config := {decide:=true}) only [heightExpr,LTh] <;>
    first | exact leR _ | exact leSucc (max_left _ _) | exact leSucc (max_right _ _)

#print axioms pointer
#print axioms height_word
#print axioms height_selected
def holds (xs : List StockSponsorSourceWordCheck.Slot) : Option Nat → Prop
  | none => True
  | some k => k > 0 ∧ proofSlot xs k

instance (xs : List StockSponsorSourceWordCheck.Slot) (o : Option Nat) : Decidable (holds xs o) := by
  cases o <;> unfold holds proofSlot <;> infer_instance

def charter (r : StockSponsorSourceWordCheck.Rule) : Prop :=
  r.1 < 29 ∧ holds r.2 (left r.1) ∧ holds r.2 (right r.1)

instance (r : StockSponsorSourceWordCheck.Rule) : Decidable (charter r) := by
  unfold charter
  infer_instance

theorem catalogue : (StockSponsorSourceWordCheck.clauses .proof).all
    (fun r => decide (charter r)) = true := by decide

theorem height_and_grammar : StockD4InferHeapReady.ChildHeight (M:=M) := by
  intro p c a parse bit v alive
  obtain ⟨j,ls,xs,mem,hxs,shape,hslots⟩ := StockModelSourceGrammar.original_proof_case p parse
  have legal := of_decide_eq_true ((List.all_eq_true).mp catalogue (j,ls) mem)
  have ht : head p = lit j := by rw [shape,headCons]
  have nz : p ≠ Z := fun q => cannot_zero (q ▸ parse)
  have run : v = cond (at2 childPtr p a) Z (S (pairN (at2 nextCtx p c) (at2 childPtr p a))) :=
    state_model p c a
  have value (b : Bool) (e : a = (if b then O else Z)) :
      ∃ k : Nat, chosen j b = some k ∧ 0 < k ∧ proofSlot ls k ∧ G (P v) = nth p k := by
    have eq := pointer p j ht nz b
    rw [← e] at eq
    cases q : chosen j b with
    | none =>
      rw [q] at eq
      rw [run,eq,condZ] at alive
      exact False.elim (alive rfl)
    | some k =>
      have own : holds ls (chosen j b) := by cases b; exact legal.2.1; exact legal.2.2
      rw [q] at own eq
      change at2 childPtr p a = StockWordFields.nth p k at eq
      have liveN : nth p k ≠ Z := by
        intro f
        rw [run,eq,f,condZ] at alive
        exact alive rfl
      rw [run,eq,condNZ liveN,predS,sndPair]
      exact ⟨k,rfl,own.1,own.2,rfl⟩
  have choose : ∃ b : Bool, a = (if b then O else Z) := by
    rcases bit with b|b
    · exact ⟨false,b⟩
    · exact ⟨true,b⟩
  obtain ⟨b,e⟩ := choose
  obtain ⟨k,hk,posK,owner,eChild⟩ := value b e
  have fromTail : nth (StockModelSourceGrammar.vec xs) (k-1) = nth p k := by
    have tailEq : tail p = StockModelSourceGrammar.vec xs := by rw [shape,tailCons]
    rw [← tailEq,nth_tail,show k-1+1=k from by omega]
  have kidParse := StockModelCompilerMenu.slot_owned (StockModelSourceGrammar.vec xs) 0 ls hslots (k-1) owner
  rw [Nat.zero_add,fromTail] at kidParse
  have proper : nth p k <ₚ p := by
    have low := nth_payload_lower (lit j) (StockModelSourceGrammar.vec xs) (k-1)
    rw [← shape,fromTail] at low
    exact low
  rw [eChild]
  refine ⟨kidParse,proper,?_⟩
  rw [height_word p j ht nz,← oldChild_height p k proper]
  exact height_selected j k b legal.1 hk _
 
theorem readiness_original (p c : M) (parse : Parsed .proof p) :
    StockD4InferReroot.readiness (StockD4LeafInfer.roh p c) :=
  StockD4InferHeapReady.ready height_and_grammar p c parse

theorem cut_down (A L R c b a x : M) (parse : Parsed .proof (cutWord A L R))
    (parent : at1 StockD4SourceLegal.valid (pairN (cutWord A L R) (pairN c b)) = O)
    (arm : a = Z ∨ a = O)
    (ask : at2 StockModelCompilerAtlas.askAt (pairN (cutWord A L R) (pairN c b)) a = S x) :
    at1 StockD4SourceLegal.valid x = O := by
  have fields := StockModelCutSource.cut_fields A L R parse
  exact StockD4CutReroot.down A L R c b a x parse
    (readiness_original _ _ parse) (readiness_original _ _ fields.2.1)
    (readiness_original _ _ fields.2.2.1) parent arm ask

#print axioms height_and_grammar
#print axioms readiness_original
#print axioms cut_down

end Aperture.PRA.StockD4SourceHeight
