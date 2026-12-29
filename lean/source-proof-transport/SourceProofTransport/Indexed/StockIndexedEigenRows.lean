import SourceProofTransport.Source.StockCanonicalArc
import GuardedSequentEditor.Occurrence.Envelope
import SourceProofTransport.Source.StockGroundSource

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedEigenRows
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockLogicalInput23 (GuardKey GuardRoute guardKeys keyIndex oldGuards openedGuards)
open StockCanonicalArc (RowsAt guardIndex)
open StockNominalShells (guardsAt push)

def guardSign (ν : Names) (q : GuardKey) : Signed :=
  pos (.guard q.sort (ν q.sort q.index))

theorem guardsAreOrderedKeys (ν : Names) (c : Ctx) :
    (guardKeys c).map (guardSign ν) = guardsAt ν c := by
  simp [guardKeys,guardsAt,List.map_flatMap,List.map_map,Function.comp_def,guardSign]

theorem memGuardKeys (q : GuardKey) (c : Ctx) :
    q ∈ guardKeys c ↔ c.allows q.sort = true ∧ q.index < c.depth q.sort := by
  constructor
  · intro h
    unfold guardKeys at h
    obtain ⟨level,near,h⟩ := List.mem_flatMap.mp h
    obtain ⟨i,sz,eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨by simpa [Ctx.allows,SortTy.level_ofLevel] using List.mem_range.mp near,
      List.mem_range.mp sz⟩
  · rintro ⟨allow,sz⟩
    unfold guardKeys
    have sort : SortTy.ofLevel q.sort.level = q.sort :=
      SortTy.level_injective (SortTy.level_ofLevel q.sort.level)
    apply List.mem_flatMap.mpr
    refine ⟨q.sort.level,List.mem_range.mpr (of_decide_eq_true allow),?_⟩
    rw [sort]
    apply List.mem_map.mpr
    exact ⟨q.index,List.mem_range.mpr sz,by cases q; rfl⟩

theorem keyIndexAt {q : GuardKey} {g : List GuardKey} (h : q ∈ g) :
    ∃ i, keyIndex q g = some i ∧ g[i]? = some q := by
  induction g with
  | nil => simp at h
  | cons p rest ih =>
    by_cases eq : q = p
    · subst p
      exact ⟨0,by simp [keyIndex],rfl⟩
    · have mem : q ∈ rest := (List.mem_cons.mp h).resolve_left eq
      obtain ⟨i,found,hit⟩ := ih mem
      exact ⟨i+1,by simp [keyIndex,eq,found],hit⟩

theorem guardPhysical {ν : Names} {c : Ctx} {q : GuardKey} (inScope : q ∈ guardKeys c)
    (fresh oldTail : Br) :
    ∃ i, guardIndex c fresh.length (.old q) = some i ∧
      (fresh ++ guardsAt ν c ++ oldTail)[i]? = some (guardSign ν q) := by
  obtain ⟨i,key,hit⟩ := keyIndexAt inScope
  have atGuard : (guardsAt ν c)[i]? = some (guardSign ν q) := by
    rw [← guardsAreOrderedKeys]
    simp [hit]
  refine ⟨fresh.length+i,by simp [guardIndex,key],?_⟩
  rw [List.append_assoc,List.getElem?_append_right (l₁:=fresh) (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atGuard).choose]
  exact atGuard

theorem exactRouteRows (ν : Names) (c : Ctx) (roof : Br) (n : Nat) (rs : List GuardRoute)
    (one : ∀ r ∈ rs, ∃ i, guardIndex c n r.origin = some i ∧
      roof[i]? = some (guardSign ν r.childKey)) :
    ∃ is, rs.mapM (fun r => guardIndex c n r.origin) = some is ∧
      RowsAt roof is (rs.map (fun r => guardSign ν r.childKey)) := by
  induction rs with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons r rs ih =>
    obtain ⟨i,k,h⟩ := one r (by simp)
    obtain ⟨is,all,proof⟩ := ih (fun p hp => one p (by simp [hp]))
    exact ⟨i::is,by simp [List.mapM_cons,k,all],.cons h proof⟩

theorem plainGuards {ν : Names} (c : Ctx) (fresh tail : Br) :
    ∃ is, (oldGuards c).mapM (fun r => guardIndex c fresh.length r.origin) = some is ∧
      RowsAt (fresh ++ guardsAt ν c ++ tail) is (guardsAt ν c) := by
  have eq : (oldGuards c).map (fun r => guardSign ν r.childKey) = guardsAt ν c := by
    simpa [oldGuards,List.map_map,Function.comp_def] using guardsAreOrderedKeys ν c
  obtain ⟨is,got,pure⟩ := exactRouteRows ν c (fresh ++ guardsAt ν c ++ tail) fresh.length
    (oldGuards c) (by
      intro r mem
      obtain ⟨q,owned,rfl⟩ := List.mem_map.mp mem
      exact guardPhysical (ν:=ν) owned fresh tail)
  exact ⟨is,got,eq ▸ pure⟩

theorem openedGuardKeys (c : Ctx) (s : SortTy) (atNew : Nat) :
    (openedGuards c s atNew).map GuardRoute.childKey = guardKeys (c.push s) := by
  simp only [openedGuards,List.map_map,Function.comp_def]
  apply Eq.trans _ (List.map_id (guardKeys (c.push s)))
  apply List.map_congr_left
  intro r _
  split <;> try rfl
  split <;> rfl

theorem eigenGuards {ν : Names} (c : Ctx) (s : SortTy) (w : E) (fresh tail : Br) (i : Nat)
    (atNew : fresh[i]? = some (pos (.guard s w))) :
    ∃ is, (openedGuards c s i).mapM (fun r => guardIndex c fresh.length r.origin) = some is ∧
      RowsAt (fresh ++ guardsAt ν c ++ tail) is (guardsAt (push ν s w) (c.push s)) := by
  have eq : (openedGuards c s i).map (fun r => guardSign (push ν s w) r.childKey) =
      guardsAt (push ν s w) (c.push s) := by
    rw [← guardsAreOrderedKeys,← openedGuardKeys c s i, List.map_map]
    rfl
  rw [← eq]
  apply exactRouteRows
  intro r mem
  obtain ⟨q,inChild,rfl⟩ := List.mem_map.mp mem
  obtain ⟨qAllows,qDepth⟩ := (memGuardKeys q (c.push s)).mp inChild
  rw [Ctx.allows_push] at qAllows
  rw [OpenWf.depth qAllows] at qDepth
  rcases q with ⟨t,j⟩
  by_cases same : t = s
  · subst t
    cases j with
    | zero =>
      have inPrefix := (List.getElem?_eq_some_iff.mp atNew).choose
      refine ⟨i,by simp [guardIndex,inPrefix],?_⟩
      simpa [List.getElem?_append_left inPrefix,guardSign,StockNominalShells.pushHere] using atNew
    | succ j =>
      have old : (⟨s,j⟩ : GuardKey) ∈ guardKeys c :=
        (memGuardKeys _ _).mpr ⟨qAllows,by simpa [under] using qDepth⟩
      simpa [guardSign,StockNominalShells.pushOlder] using (guardPhysical (ν:=ν) old fresh tail)
  · have old : (⟨t,j⟩ : GuardKey) ∈ guardKeys c :=
      (memGuardKeys _ _).mpr ⟨qAllows,by simpa [under,same] using qDepth⟩
    simpa [same,guardSign,StockNominalShells.pushOther] using (guardPhysical (ν:=ν) old fresh tail)

theorem pushIsInsert (ν : Names) (s : SortTy) (w : E) :
    push ν s w = StockGroundSource.insertName ν s 0 w := by
  funext t i
  simp [StockNominalShells.push,StockGroundSource.insertName]

theorem olderFormula (ν : Names) (s : SortTy) (w : E) (a : Fm) :
    form (push ν s w) (a.lift s 0) = form ν a := by
  rw [pushIsInsert]
  exact StockGroundSource.formLift ν s 0 w a

theorem bodyFormula (ν : Names) (ground : ∀ s i, StockGroundTarget.ClosedAt 0 (ν s i))
    (s : SortTy) (w : E) (closed : StockGroundTarget.ClosedAt 0 w) (a : Fm) :
    E.plug w 0 (form (enter ν s) a) = form (push ν s w) a := by
  rw [pushIsInsert]
  exact StockGroundSource.formOpen ν ground s w closed a

private theorem foldNamesClosed (bs : List StockTheoryLeafEnvelope.Binder) (ν : Names)
    (ready : ∀ s i, StockGroundTarget.ClosedAt 0 (ν s i)) :
    ∀ s i, StockGroundTarget.ClosedAt 0
      ((bs.foldl (fun ν b => push ν b.sort (.p b.sort.level b.nominal)) ν) s i) := by
  induction bs generalizing ν with
  | nil => exact ready
  | cons b bs ih =>
    apply ih
    intro s i
    by_cases e : s = b.sort
    · subst s
      cases i with
      | zero =>
        change StockGroundTarget.ClosedAt 0 (push ν b.sort (.p b.sort.level b.nominal) b.sort 0)
        rw [StockNominalShells.pushHere]
        exact True.intro
      | succ i => simpa only [StockNominalShells.pushOlder] using ready b.sort i
    · simpa only [StockNominalShells.pushOther _ _ _ _ _ e] using ready s i

theorem nominalClosed (bs : List StockTheoryLeafEnvelope.Binder) (s : SortTy) (i : Nat) :
    StockGroundTarget.ClosedAt 0 (StockTheoryLeafEnvelope.nominal bs s i) :=
  foldNamesClosed bs RichGentzen.names (fun _ _ => trivial) s i

theorem nominalSnoc (bs : List StockTheoryLeafEnvelope.Binder)
    (b : StockTheoryLeafEnvelope.Binder) :
    StockTheoryLeafEnvelope.nominal (bs ++ [b]) =
      push (StockTheoryLeafEnvelope.nominal bs) b.sort (.p b.sort.level b.nominal) := by
  simp [StockTheoryLeafEnvelope.nominal,List.foldl_append]

#print axioms memGuardKeys
#print axioms plainGuards
#print axioms eigenGuards
#print axioms olderFormula
#print axioms bodyFormula
#print axioms nominalSnoc
end StockIndexedEigenRows
