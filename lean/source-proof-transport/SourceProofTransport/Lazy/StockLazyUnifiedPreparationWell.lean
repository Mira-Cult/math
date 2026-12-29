import SourceProofTransport.Lazy.StockLazyUnifiedPreparation

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyLogicalPlan (Walk PaidHop makeRows)
open StockCanonicalArc (Hop Op Wanted)

theorem memFocus {B : Br} {h : Hop} {m : Signed} (well : FocusOK B h) (someM : h.op.principal = some m) :
    m ∈ B := by
  unfold FocusOK at well
  cases i : h.principal with
  | none => simp [i,someM] at well
  | some n =>
    have atSlot : B[n]? = some m := by simpa only [i,someM] using well
    exact List.mem_of_getElem? atSlot

theorem appTyped {k : Nat} {B D : Br} (b : well k B = true)
    (d : ∀ m ∈ D, match m with | .pos a | .neg a => OK k [] a .fm) :
    well k (D++B) = true := by
  apply well_iff.mpr
  intro m inRoof
  rcases List.mem_append.mp inRoof with left|right
  · exact d m left
  · exact well_iff.mp b m right

theorem growsWell {k : Nat} {B : Br} {h : Hop} (b : well k B = true)
    (p : FocusOK B h) (f : h.op.localOK k B = true) :
    well k (StockLazyLogicalPlan.Op.added h.op ++ B) = true := by
  apply appTyped b
  intro m hit
  rcases h with ⟨op,i⟩
  cases op with
  | cutL a =>
      simp only [StockLazyLogicalPlan.Op.added,List.mem_singleton] at hit
      subst m
      exact OK.ofCheck (of_decide_eq_true f)
  | cutR a =>
      simp only [StockLazyLogicalPlan.Op.added,List.mem_singleton] at hit
      subst m
      exact OK.ofCheck (of_decide_eq_true f)
  | notT a =>
      have focus := well_iff.mp b _ (memFocus p (m:=pos (.neg a)) rfl)
      cases focus with
      | neg aw =>
        simp only [StockLazyLogicalPlan.Op.added,List.mem_singleton] at hit
        subst m
        exact aw
  | notF a =>
      have focus := well_iff.mp b _ (memFocus p (m:=neg (.neg a)) rfl)
      cases focus with
      | neg aw =>
        simp only [StockLazyLogicalPlan.Op.added,List.mem_singleton] at hit
        subst m
        exact aw
  | andT a c =>
      have focus := well_iff.mp b _ (memFocus p (m:=pos (.conj a c)) rfl)
      cases focus with
      | conj aw cw =>
        simp only [StockLazyLogicalPlan.Op.added,List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with rfl|rfl
        · exact aw
        · exact cw
  | andF1 a c =>
      have focus := well_iff.mp b _ (memFocus p (m:=neg (.conj a c)) rfl)
      cases focus with
      | conj aw _ =>
        simp only [StockLazyLogicalPlan.Op.added,List.mem_singleton] at hit
        subst m
        exact aw
  | andF2 a c =>
      have focus := well_iff.mp b _ (memFocus p (m:=neg (.conj a c)) rfl)
      cases focus with
      | conj _ cw =>
        simp only [StockLazyLogicalPlan.Op.added,List.mem_singleton] at hit
        subst m
        exact cw
  | allT s a w =>
      have focus := well_iff.mp b _ (memFocus p (m:=pos (.all s a)) rfl)
      cases focus with
      | all hw aw =>
        simp only [StockLazyLogicalPlan.Op.added,List.mem_singleton] at hit
        subst m
        exact opened aw (OK.ofCheck (of_decide_eq_true f))
  | fresh s a n =>
      have focus := well_iff.mp b _ (memFocus p (m:=neg (.all s a)) rfl)
      cases focus with
      | all hw aw =>
        simp only [StockLazyLogicalPlan.Op.added,List.mem_singleton] at hit
        subst m
        exact opened aw (OK.p hw)

theorem walkWell {k : Nat} {B D : Br} {ops : List Hop} (p : WalkOK k B ops D)
    (well : well k B = true) : RichGentzen.well k D = true := by
  induction p with
  | done => exact well
  | step focus op _ ih => exact ih (growsWell well focus op)


theorem nominalWitness {c : Ctx} {w : Tm} {s : SortTy} {k : Nat}
    (bs : List StockTheoryLeafEnvelope.Binder) (hk : 1 < k) (grade : c.length = k)
    (good : w.has c s = true) : (obj (StockTheoryLeafEnvelope.nominal bs) w).kind k [] = some (.obj s.level) := by
  have natObj : OK k [] (obj names w) (.obj s.level) := ((free_fits grade).obj hk good).wf
  have ren : Typed k (StockLazyShellLocal.parameterPaint bs) := by
    intro v i inRange
    obtain ⟨j,e⟩ := StockLazyShellLocal.nominalP bs (SortTy.ofLevel v) i
    simpa [StockLazyShellLocal.parameterPaint,e,SortTy.level_ofLevel] using (OK.p (Γ:=[]) (j:=j) inRange)
  have sameNames : StockLazyShellLocal.paintAt bs names = StockTheoryLeafEnvelope.nominal bs := by
    funext v i
    simp only [StockLazyShellLocal.paintAt,names,paint,StockLazyShellLocal.parameterPaint,fromLevel]
  have same := (StockLazyShellLocal.paintObj bs names w).trans (congrArg (fun ν => obj ν w) sameNames)
  exact (same ▸ repaint natObj ren).check

theorem pullWell {R : Root} {k : Nat} {F D J : Frame} (h : StockLazyShellLocal.Handle R k F)
    {ops : List Hop} (w : WalkOK k (bracket F) ops (bracket D)) (mp : ThinMap D J) :
    well k (bracket J) = true :=
  StockLazyShellLocal.wellPull mp (walkWell w h.sorted)

#print axioms walkWell
#print axioms nominalWitness
end StockLazyUnifiedPreparation
