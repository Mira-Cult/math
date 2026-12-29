import SourceProofTransport.Source.StockAuthoredNumberReady
import SourceProofTransport.Source.StockSourceRoofWell
set_option autoImplicit false
namespace StockSourceGuardTotal
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal
open StockLogicalInput23

abbrev K := StockTheoryNatCovKits.knownNumbers

theorem keyHit {q : GuardKey} {xs : List GuardKey} (m : q ∈ xs) :
    ∃ i, keyIndex q xs = some i ∧ xs[i]? = some q := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    by_cases same : q = a
    · subst q
      exact ⟨0,by simp [keyIndex],rfl⟩
    · have rest : q ∈ as := by
        rcases List.mem_cons.mp m with e|r
        · exact False.elim (same e)
        · exact r
      obtain ⟨i,h,j⟩ := ih rest
      exact ⟨i+1,by simp [keyIndex,same,h],j⟩

theorem keyFound (c : Ctx) (s : SortTy) (i : Nat) (ok : c.allows s = true)
    (hi : i < c.depth s) : (⟨s,i⟩ : GuardKey) ∈ guardKeys c := by
  have le : s.level < c.length := of_decide_eq_true ok
  have e : SortTy.ofLevel s.level = s := SortTy.level_injective (SortTy.level_ofLevel s.level)
  exact List.mem_flatMap.mpr ⟨s.level,List.mem_range.mpr le,by
    rw [e]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

theorem guardsMap (ν : Names) (c : Ctx) :
    StockNominalShells.guardsAt ν c =
      (guardKeys c).map (fun q => pos (.guard q.sort (ν q.sort q.index))) := by
  simp [StockNominalShells.guardsAt,guardKeys,List.map_flatMap,List.map_map,Function.comp_def]

def own (F : Frame) (c : Ctx) (mode : WitnessRule) (path sub : Site) (q : Seq)
    (s : SortTy) (b : Fm) (w : Tm) (X : Br) : GuardRequest :=
  let t := obj F.names w
  let g := E.guard s t
  numRequest F c path mode s b w t g sub (neg g::X) (StockNominalShells.bracket F.names c q)

theorem variableReady (F : Frame) (c : Ctx) (mode : WitnessRule) (path sub : Site) (q : Seq)
    (s : SortTy) (b : Fm) (w : Tm) (X : Br) (key : GuardKey)
    (var : variableKey w = some key) (sort : key.sort = s)
    (objEq : obj F.names w = F.names key.sort key.index) (ok : c.allows key.sort = true)
    (hi : key.index < c.depth key.sort) (typedGoal : well c.length (own F c mode path sub q s b w X).goal = true) :
    ∃ i T, keyIndex key (guardKeys c) = some i ∧
      provideGuard K (own F c mode path sub q s b w X) =
        some (.variable key (X.length+1+i),T) ∧
      T.check c.length (own F c mode path sub q s b w X).goal = true := by
  let r := own F c mode path sub q s b w X
  let g := r.negative
  let hd := neg g :: X
  have rshape : r.goal = hd ++ StockNominalShells.bracket F.names c q := rfl
  obtain ⟨i,idx,read⟩ := keyHit (keyFound c key.sort key.index ok hi)
  have gre : g = .guard key.sort (F.names key.sort key.index) := by simp [r,g,own,numRequest,objEq,sort]
  have guardRead : (StockNominalShells.guardsAt F.names c)[i]? = some (pos g) := by
    rw [guardsMap,List.getElem?_map,read,gre]
    rfl
  have iBound : i < (StockNominalShells.guardsAt F.names c).length :=
    (List.getElem?_eq_some_iff.mp guardRead).choose
  have actualRead : r.goal[hd.length+i]? = some (pos g) := by
    rw [rshape,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    unfold StockNominalShells.bracket
    rw [List.append_assoc,List.getElem?_append_left iBound]
    exact guardRead
  have hit : pos g ∈ r.goal := List.mem_iff_getElem?.mpr ⟨_,actualRead⟩
  have neg : neg g ∈ r.goal := by rw [rshape]; simp [hd]
  have typedG : OK c.length [] g .fm := (well_iff.mp typedGoal) _ neg
  let p := StockCanonicalSpec.identity g r.goal
  have ck : p.check c.length r.goal = true := StockCanonicalSpec.identity_check typedG hit neg
  have ck' : (StockLogicalBase.embed p).check c.length r.goal = true :=
    (StockLogicalBase.embed_check p _ _).trans ck
  refine ⟨i,StockLogicalBase.embed p,idx,?_,ck'⟩
  change provideGuard K r = some (.variable key (hd.length+i),StockLogicalBase.embed p)
  have vis : variableKey r.witness = some key := var
  have fit : key.sort = r.sort ∧ r.goal[r.prefixLen+i]? = some (pos g) := ⟨sort,actualRead⟩
  have idx' : keyIndex key (guardKeys r.context) = some i := idx
  simp only [provideGuard,vis,idx']
  change (if key.sort = r.sort ∧ r.goal[r.prefixLen+i]? = some (pos g) then
      if (StockLogicalBase.embed p).check c.length r.goal = true then _ else _ else _) = _
  rw [ite_eq_left fit,ite_eq_left ck']
  rfl

theorem provided (F : Frame) (c : Ctx) (mode : WitnessRule) (path sub : Site) (q : Seq)
    (s : SortTy) (b : Fm) (w : Tm) (X : Br)
    (names : StockAuthoredNumberReady.sealNames F)
    (k : 1 < c.length) (allow : c.allows s = true) (written : w.has c s = true)
    (typedGoal : well c.length (own F c mode path sub q s b w X).goal = true) :
    ∃ basis T, provideGuard K (own F c mode path sub q s b w X) = some (basis,T) ∧
      T.check c.length (own F c mode path sub q s b w X).goal = true := by
  have wf := (Bool.and_eq_true_iff.mp written).1
  have subSort := of_decide_eq_true (Bool.and_eq_true_iff.mp written).2
  cases w with
  | setVar t i =>
    have eq : .set t = s := subSort
    subst s
    have hi := of_decide_eq_true (Bool.and_eq_true_iff.mp wf).2
    obtain ⟨j,T,_,ok,checked⟩ := variableReady F c mode path sub q (.set t) b (.setVar t i) X
      ⟨.set t,i⟩ rfl rfl rfl allow hi typedGoal
    exact ⟨_,T,ok,checked⟩
  | num t =>
    have eq : .nat = s := subSort
    subst s
    cases t with
    | var i =>
      have hi : i < c.depth .nat := of_decide_eq_true (Bool.and_eq_true_iff.mp wf).2
      obtain ⟨j,T,_,ok,checked⟩ := variableReady F c mode path sub q .nat b (.num (.var i)) X
        ⟨.nat,i⟩ rfl rfl rfl allow hi typedGoal
      exact ⟨_,T,ok,checked⟩
    | zero | succ _ | add _ _ | mul _ _ =>
      obtain ⟨p,audit,ok⟩ :=
        StockAuthoredNumberReady.supplied F c b _ mode path sub X q names k wf rfl typedGoal
      exact ⟨.finiteNatKit,StockLogicalBase.embed p,ok,
        (StockLogicalBase.embed_check p _ _).trans (Bool.and_eq_true_iff.mp audit).2⟩

#print axioms variableReady
#print axioms provided
end StockSourceGuardTotal
