import SourceProofTransport.Lazy.StockLazyUnifiedPreparationShape
import SourceProofTransport.Lazy.StockLazyUnifiedPreparationRoster

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyLogicalPlan (Walk SealedHead GuardAperture Children)
open StockCanonicalArc (Hop Wanted)
open StockLazyUnifiedFront StockLazyUnifiedCommand

theorem unaryHead {R : Root} {k : Nat} {F D : Frame} {site : Site} {n : Nat} {hs : List Hop}
    (w : Walk k site n F hs D) (t : Code R k D)
    (ok : IsUnary hs) (admissibleEnd : ∃ i : Instr (Code R k) k D, generatedHead t = some (.rule i)) :
    ∃ q, ∃ i : Instr (Code R k) k F, unary w t = some q ∧ generatedHead q = some (.rule i) := by
  cases w with
  | done => obtain ⟨hd,e⟩ := admissibleEnd; exact ⟨t,hd,rfl,e⟩
  | more p u =>
    cases ok with
    | cons supported tail =>
      obtain ⟨s,one⟩ := sleeveTotal p supported
      obtain ⟨q,built⟩ := unaryTotal u t tail
      exact ⟨.sleeve s q,s.instruction q,by simp [unary,one,built,Option.bind_eq_bind],rfl⟩

theorem joinForkHead {R : Root} {k : Nat} {F : Frame} {site : Site} {n : Nat} {a b : E} {i : Option Nat}
    (l : StockLazyLogicalPlan.PaidHop k site n F ⟨.andF1 a b,i⟩)
    (r : StockLazyLogicalPlan.PaidHop k site n F ⟨.andF2 a b,i⟩)
    (L : Code R k (StockLazyLogicalPlan.makeRows site F n [neg a] ++ F))
    (K : Code R k (StockLazyLogicalPlan.makeRows site F n [neg b] ++ F)) :
    ∃ z, ∃ i : Instr (Code R k) k F, joinFork l r L K = some z ∧ generatedHead z = some (.rule i) := by
  simp [joinFork,generatedHead]

theorem mergeHead {R : Root} {k : Nat} {site : Site} {n : Nat} {F D P : Frame} {ls rs : List Hop}
    (l : Walk k site n F ls D) (r : Walk k site n F rs P)
    (L : Code R k D) (K : Code R k P) (ok : IsJoined ls rs) :
    ∃ q, ∃ i : Instr (Code R k) k F, merge l r L K = some q ∧ generatedHead q = some (.rule i) := by
  cases ok with
  | fork admL admR =>
    cases l with
    | more p u =>
      cases r with
      | more q v =>
        obtain ⟨x,left⟩ := unaryTotal u L admL
        obtain ⟨y,right⟩ := unaryTotal v K admR
        obtain ⟨z,hd,join,opened⟩ := joinForkHead p q x y
        exact ⟨z,hd,by simp [merge,left,right,join,Option.bind_eq_bind],opened⟩
  | shared adm rest =>
    cases l with
    | more p u =>
      cases r with
      | more q v =>
        obtain ⟨s,one⟩ := sleeveTotal p adm
        obtain ⟨t,joined⟩ := mergeTotal u v L K rest
        exact ⟨.sleeve s t,s.instruction t,by simp [merge,one,joined,Option.bind_eq_bind],rfl⟩

theorem sealedUnaryHead {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    (p : SealedHead R k F h) (x : Wanted) (arcs : p.arcs = [x])
    (close : p.guard = none) (mono : IsUnary x.reads) :
    ∃ t, ∃ i : Instr (Code R k) k F, fromPlan p = some t ∧ generatedHead t = some (.rule i) := by
  rcases p with ⟨xs,asked,issued,roster⟩
  change xs = [x] at arcs
  change asked = none at close
  subst xs
  subst asked
  cases roster with
  | cons a rest =>
    cases rest
    exact unaryHead a.trace (.view a.view) mono ⟨thinView a.view,rfl⟩

theorem sealedBinaryHead {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    (p : SealedHead R k F h) (x y : Wanted) (arcs : p.arcs = [x,y])
    (pair : IsJoined x.reads y.reads) :
    ∃ t, ∃ i : Instr (Code R k) k F, fromPlan p = some t ∧ generatedHead t = some (.rule i) := by
  rcases p with ⟨xs,asked,issued,roster⟩
  change xs = [x,y] at arcs
  subst xs
  cases roster with
  | cons a rest =>
    cases rest with
    | cons b tail =>
      cases tail
      exact mergeHead a.trace b.trace (.view a.view) (.view b.view) pair

theorem sealedGuardHead {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}
    (p : SealedHead R k F h) (x : Wanted) (arcs : p.arcs = [x])
    (packet : StockLogicalInput23.GuardRequest) (own : p.guard = some packet)
    (g : GuardAperture R k F h p) (guard : p.guardAperture = some g)
    (pair : IsJoined g.steps x.reads) :
    ∃ t, ∃ i : Instr (Code R k) k F, fromPlan p = some t ∧ generatedHead t = some (.rule i) := by
  rcases p with ⟨xs,asked,issued,roster⟩
  change xs = [x] at arcs
  change asked = some packet at own
  subst xs
  subst asked
  cases roster with
  | cons a rest =>
    cases rest
    obtain ⟨t,hd,actual,ready⟩ := mergeHead g.actual a.trace (.guard ⟨_,h,_,g,rfl⟩) (.view a.view) pair
    refine ⟨t,hd,?_,ready⟩
    unfold fromPlan
    simp only [List.length_cons,List.length_nil,guard,Option.bind_eq_bind,Option.bind_some,Children.choose]
    exact actual

theorem compiledUnary {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (x : Wanted)
    (rec : StockLazyLogicalPlan.recipeChoices u.source.cursor u.source.path = some ([x],none))
    (geo : Nonempty (Geometry u x)) (language : IsUnary x.reads) :
    ∃ i : Instr (Code R k) k F, selectPlan u = some (.rule i) := by
  obtain ⟨p,actual,arcs,noguard⟩ := prepareTotal u rec
    (by intro w hw; have e := List.mem_singleton.mp hw; rw [e]; exact geo)
  obtain ⟨t,head,built,reveal⟩ := sealedUnaryHead p x arcs noguard language
  exact ⟨head,by simp [selectPlan,actual,built,reveal,Option.bind_eq_bind]⟩


theorem compiledBinary {R : Root} {k : Nat} {F : Frame} (u : Handle R k F) (x y : Wanted)
    (rec : StockLazyLogicalPlan.recipeChoices u.source.cursor u.source.path = some ([x,y],none))
    (gx : Nonempty (Geometry u x)) (gy : Nonempty (Geometry u y)) (shape : IsJoined x.reads y.reads) :
    ∃ i : Instr (Code R k) k F, selectPlan u = some (.rule i) := by
  obtain ⟨p,actual,arcs,_⟩ := prepareTotal u rec (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact gx
    · exact gy)
  obtain ⟨t,head,built,reveal⟩ := sealedBinaryHead p x y arcs shape
  exact ⟨head,by simp [selectPlan,actual,built,reveal,Option.bind_eq_bind]⟩


theorem compiledGuard {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (p : SealedHead R k F u) (x : Wanted) (actual : StockLazyLogicalPlan.prepare u = some p)
    (arcs : p.arcs = [x]) (packet : StockLogicalInput23.GuardRequest) (own : p.guard = some packet)
    (g : GuardAperture R k F u p) (aperture : p.guardAperture = some g)
    (shape : IsJoined g.steps x.reads) :
    ∃ i : Instr (Code R k) k F, selectPlan u = some (.rule i) := by
  obtain ⟨t,head,built,reveal⟩ := sealedGuardHead p x arcs packet own g aperture shape
  exact ⟨head,by simp [selectPlan,actual,built,reveal,Option.bind_eq_bind]⟩

#print axioms sealedGuardHead
#print axioms compiledUnary
end StockLazyUnifiedPreparation
