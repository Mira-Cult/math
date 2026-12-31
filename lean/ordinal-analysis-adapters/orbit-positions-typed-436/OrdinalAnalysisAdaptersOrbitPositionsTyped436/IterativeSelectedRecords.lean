import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeRecordReductions
import NativeSelectedSemantics
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics (silentTrans silentAppL silentBeta silentTypeBeta)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {a b : Ty} {l : List Ty}

theorem silentApps {x y : Term} (h : Silent x y) (xs : List Term) : Silent (apps x xs) (apps y xs) := by
  induction xs generalizing x y with
  | nil => exact h
  | cons a xs ih => exact ih (silentAppL h a)

theorem telescopeSilent (as : List Ty) (xs : List Term) (b : Term) (h : as.length=xs.length) (v : ∀ t ∈ xs,Value t) :
    Silent (apps (lams as b) xs) (b.sub (env xs.reverse)) := by
  induction as generalizing xs b with
  | nil =>
    cases xs with
    | nil => simpa [apps,lams,env,termSubId] using (Silent.refl b)
    | cons x xs => simp at h
  | cons a as ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have e : as.length=xs.length := by simpa using h
      refine silentTrans (silentApps (silentBeta a (lams as b) (v x (by simp))) xs) ?_
      unfold Term.plug
      change Silent (apps ((lams as b).sub (pop x)) xs) _
      rw [lamsSub]
      refine silentTrans (ih xs _ e (fun t ht => v t (List.mem_cons_of_mem _ ht))) ?_
      rw [termSubComp,List.reverse_cons]
      have eq : (fun i => (liftEnv as.length (pop x) i).sub (env xs.reverse)) = env (xs.reverse++[x]) := by
        funext i; rw [e,←List.length_reverse (as:=xs)]; exact envExtend _ _ _
      rw [eq]
      exact .refl _

theorem recordElimSilent (xs : Values g Δ Γ l) (h : ∀ a ∈ l, Graded g Δ a .star)
    (k : Tm g Δ Γ (arrows l b)) (hb : Graded g Δ b .star) (vk : Value k.term) :
    Silent (((((mkRecord xs h).spec b hb).cast (recordPlug l b)).app k).term) (apps k.term xs.terms) := by
  let H := arrows (l.map (fun a => a.ren (·+1))) (.var 0)
  have hH : Graded g (.star::Δ) H .star := arrowsG
    (by intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha; exact (h c hc).weak .star)
    (varZeroG g Δ)
  have e : (mkRecord xs h).term = .gen .star (.lam H (apps (.var 0) ((xs.weakType.weak H).terms))) := by
    change Term.gen .star (Term.lam H (Values.apply (xs.weakType.weak H) (Tm.var 0 rfl hH)).term) = _
    rw [Values.applyTerm]
    rfl
  simp only [Tm.app,Tm.spec,castTerm]
  rw [e]
  refine silentTrans (silentAppL (silentTypeBeta .star _ b) k.term) ?_
  unfold Term.tyPlug
  simp only [Term.tySub,appsTySub,Values.weakTerms,Values.weakTypeTerms,List.map_map,Function.comp_def]
  refine silentTrans (silentBeta _ _ vk) ?_
  unfold Term.plug
  rw [appsSub,List.map_map]
  change Silent (apps k.term (xs.terms.map _)) _
  have eq : (fun t : Term => ((t.tyRen (·+1)).ren (·+1)).tySub (fun | 0=>b | i+1=>.var i) |>.sub (fun | 0=>k.term | i+1=>.var i)) = id := by
    funext t
    rw [termTySubTermRen,termTySubRen,termTySubId,termSubRen,termSubId]; rfl
  simp only [Function.comp_def]
  have hm : xs.terms.map (fun t : Term => ((t.tyRen (·+1)).ren (·+1)).tySub (fun | 0=>b | i+1=>.var i) |>.sub (fun | 0=>k.term | i+1=>.var i)) = xs.terms := by
    rw [eq,List.map_id]
  exact (congrArg (fun ys : List Term => Silent (apps k.term ys) (apps k.term xs.terms)) hm).mpr (.refl _)

/-- Every projection on a record of actual value fields runs under the
selected CBV relation, not just unrestricted beta conversion. -/
theorem projectSilent (xs : Values g Δ Γ l) (j : Field l a) (h : ∀ b ∈ l, Graded g Δ b .star)
    (v : ∀ t ∈ xs.terms,Value t) : Silent (project (mkRecord xs h) j h).term (j.get xs).term := by
  have k : Value (fieldHandler (Γ:=Γ) j h).term := by
    rw [fieldHandlerTerm]
    cases j <;> exact .lam _ _
  refine silentTrans (recordElimSilent xs h (fieldHandler j h) (h a j.member) k) ?_
  rw [fieldHandlerTerm]
  refine silentTrans (telescopeSilent _ _ _ (xs.lengthTerms.symm) v) ?_
  rw [Term.sub,fieldEnv]
  exact .refl _

#print axioms projectSilent
end NativeLongAsk.IterativeCollapseTerms
