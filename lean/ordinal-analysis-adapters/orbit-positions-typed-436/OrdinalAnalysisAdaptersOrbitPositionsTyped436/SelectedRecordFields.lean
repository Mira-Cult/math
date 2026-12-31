import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeSelectedRecords
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CourseTableSemantics
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {l : List Ty} {A : Ty}

/-- A record may contain suspended pure terms; projection still computes each
of them by actual selected CBV before entering the field handler. -/
inductive EvalFields : List Term→List Term→Prop
  | nil : EvalFields [] []
  | cons {x y xs ys} : Silent x y → Value y → EvalFields xs ys → EvalFields (x::xs) (y::ys)

theorem EvalFields.length : ∀ {xs ys}, EvalFields xs ys → xs.length=ys.length := by
  intro xs ys h
  induction h <;> simp_all

theorem telescopePending (as : List Ty) (xs ys : List Term) (b : Term)
    (h : as.length=xs.length) (v : EvalFields xs ys) :
    Silent (apps (lams as b) xs) (b.sub (env ys.reverse)) := by
  induction v generalizing as b with
  | nil =>
    cases as with
    | nil=>simpa [apps,lams,env,termSubId] using (Silent.refl b)
    | cons a as=>simp at h
  | @cons x y xs ys he hy ht ih =>
    cases as with
    | nil=>simp at h
    | cons a as=>
      have e:as.length=xs.length:=by simpa using h
      refine silentTrans (silentApps (silentAppR he (.lam _ _)) xs) ?_
      refine silentTrans (silentApps (silentBeta a (lams as b) hy) xs) ?_
      unfold Term.plug
      change Silent (apps ((lams as b).sub (pop y)) xs) _
      rw [lamsSub]
      refine silentTrans (ih as _ e) ?_
      rw [termSubComp,List.reverse_cons]
      have eq:(fun i=>(liftEnv as.length (pop y) i).sub (env ys.reverse)) = env (ys.reverse++[y]) := by
        funext i
        rw [e,ht.length,←List.length_reverse (as:=ys)]
        exact envExtend _ _ _
      rw [eq]
      exact .refl _

def rawRecord (l : List Ty) (xs : List Term) : Term :=
  .gen .star (.lam (arrows (l.map (fun a=>a.ren (·+1))) (.var 0))
    (apps (.var 0) (xs.map (fun x=>(x.tyRen (·+1)).ren (·+1)))))

theorem rawRecordTerm (xs : Values g Δ Γ l) (h : ∀ a∈l,Graded g Δ a .star) :
    (mkRecord xs h).term=rawRecord l xs.terms := by
  let H:=arrows (l.map (fun a=>a.ren (·+1))) (.var 0)
  have hH : Graded g (.star::Δ) H .star := arrowsG
    (by intro a ha; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha; exact (h c hc).weak .star)
    (varZeroG g Δ)
  change Term.gen .star (Term.lam H (Values.apply (xs.weakType.weak H) (Tm.var 0 rfl hH)).term) = _
  rw [Values.applyTerm,Values.weakTerms,Values.weakTypeTerms,List.map_map]
  rfl

theorem rawRecordElim (l : List Ty) (xs : List Term) (A : Ty) (k : Term) (vk : Value k) :
    Silent (.app (.spec (rawRecord l xs) A) k) (apps k xs) := by
  unfold rawRecord
  refine silentTrans (silentAppL (silentTypeBeta .star _ A) k) ?_
  unfold Term.tyPlug
  simp only [Term.tySub,appsTySub,List.map_map,Function.comp_def]
  refine silentTrans (silentBeta _ _ vk) ?_
  unfold Term.plug
  rw [appsSub,List.map_map]
  change Silent (apps k (xs.map _)) _
  have eq : (fun t : Term => ((t.tyRen (·+1)).ren (·+1)).tySub (fun | 0=>A | i+1=>.var i) |>.sub (fun | 0=>k | i+1=>.var i)) = id := by
    funext t
    rw [termTySubTermRen,termTySubRen,termTySubId,termSubRen,termSubId]; rfl
  simp only [Function.comp_def]
  have hm : xs.map (fun t : Term => ((t.tyRen (·+1)).ren (·+1)).tySub (fun | 0=>A | i+1=>.var i) |>.sub (fun | 0=>k | i+1=>.var i)) = xs := by
    rw [eq,List.map_id]
  exact (congrArg (fun ys : List Term => Silent (apps k ys) (apps k xs)) hm).mpr (.refl _)

def rawProject (l : List Ty) (A : Ty) (j : Nat) (t : Term) : Term :=
  .app (.spec t A) (lams l (.var j))

theorem rawProjectTerm (t : Tm g Δ Γ (record l)) (j : Field l A)
    (h : ∀ a∈l,Graded g Δ a .star) :
    (project t j h).term=rawProject l A j.revIndex t.term := by
  unfold project rawProject
  simp only [Tm.app,Tm.spec,castTerm,fieldHandlerTerm]

theorem rawProjectEval (l : List Ty) (A : Ty) (j : Nat) (xs ys : List Term)
    (h : l.length=xs.length) (hl : l≠[]) (v : EvalFields xs ys) :
    Silent (rawProject l A j (rawRecord l xs)) (env ys.reverse j) := by
  unfold rawProject
  have hv : Value (lams l (.var j)) := by
    cases l with | nil=>contradiction | cons a as=>exact .lam _ _
  exact silentTrans (rawRecordElim l xs A _ hv) (telescopePending l xs ys (.var j) h v)

#print axioms telescopePending
#print axioms rawRecordTerm
#print axioms rawRecordElim
#print axioms rawProjectEval
end NativeLongAsk.IterativeCollapseTerms
