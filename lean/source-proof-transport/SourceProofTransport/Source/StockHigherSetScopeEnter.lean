import SourceProofTransport.Source.StockHigherSetFrameBasis

/-! Extend actual higher covariance frames through a common scoped Fresh
under Nat or arbitrarily high set binders. Neither endpoint moves here. -/
namespace StockHigherSetScopeEnter
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockHigherSetFrameBasis StockSetMatrixCov StockHigherSetNumberFrame
open StockScopedDescMove

def bumped (s : SortTy) (p : SetView) : SetView :=
  if p.sort = s then {p with index := p.index+1} else p

theorem advanceNames (ν : Names) (s t : SortTy) (i : Nat) (w : E) :
    StockNominalShells.push ν s w t (under s t i) = ν t i := by
  by_cases equal : s = t
  · subst s
    simpa only [under,↓reduceIte] using StockNominalShells.pushOlder ν t w i
  · have distinct := Ne.symm equal
    simpa only [under,equal,ite_false] using (StockNominalShells.pushOther ν s t w i distinct)

theorem enterL (H : Frame) (s : SortTy) (w : E) (C : Br) (j : Nat) :
    (H.enter s w C j).namesL = StockNominalShells.push H.namesL s w := by cases s <;> rfl

theorem enterR (H : Frame) (s : SortTy) (w : E) (C : Br) (j : Nat) :
    (H.enter s w C j).namesR = StockNominalShells.push H.namesR s w := by cases s <;> rfl

theorem mappedView {k C H q} (V : View k C H q) (s : SortTy) (w : E) (j : Nat) :
    View k C (H.enter s w C j) (bumped s q) := by
  have L := (advanceNames H.namesL s q.sort q.index w).symm
  have R := (advanceNames H.namesR s q.sort q.index w).symm
  by_cases same : q.sort = s
  · have hit : s = q.sort := same.symm
    rw [bumped,ite_eq_left same]
    exact ⟨V.nonNat,V.sized,V.l.trans (by simpa only [under,hit,ite_true,enterL,enterR] using L),
      V.r.trans (by simpa only [under,hit,ite_true,enterL,enterR] using R),V.code⟩
  · have hit : s ≠ q.sort := Ne.symm same
    rw [bumped,ite_eq_right same]
    exact ⟨V.nonNat,V.sized,V.l.trans (by simpa only [under,hit,ite_false,enterL,enterR] using L),
      V.r.trans (by simpa only [under,hit,ite_false,enterL,enterR] using R),V.code⟩

theorem liveNat {k c C H w j} (g : Good k c C H)
    (fit : j < C.length) (eq : C[j]? = some (pos (.number w))) (typed : OK k [] w (.obj 0)) :
    NatRows k (c.push .nat) C (H.enter .nat w C j) := by
  have pos : 0 < c.length := by rw [g.width]; have a := g.minimum; omega
  have allow : c.allows .nat = true := decide_eq_true pos
  have depth : (c.push .nat).depth .nat = c.depth .nat+1 := by
    rw [Z3Source.OpenWf.depth allow]; rfl
  have clamp : C.length-(C.length-j) = j := by omega
  refine ⟨⟨?_⟩,?_⟩
  · intro i h
    rw [depth] at h
    cases i with
    | zero =>
      exact ⟨⟨w,C.length-j⟩,rfl,rfl,rfl,by rwa [clamp],typed⟩
    | succ i =>
      obtain ⟨p,pAt,l,r,n,ty⟩ := g.numbers.basis.width i (by omega)
      exact ⟨p,pAt,l,r,n,ty⟩
  · intro i p h P
    rw [depth] at h
    cases i with
    | zero =>
      have same : p = ⟨w,C.length-j⟩ := (Option.some.inj P).symm
      subst p
      exact ⟨by change 0 < C.length-j; omega,Nat.sub_le _ _⟩
    | succ i => exact g.numbers.distances i p (by omega) P

theorem liveSet {k c C H w j} (g : Good k c C H) (t : SortTy) :
    NatRows k (c.push (.set t)) C (H.enter (.set t) w C j) := by
  have pos : 0 < c.length := by rw [g.width]; have a := g.minimum; omega
  have allow : c.allows .nat = true := decide_eq_true pos
  have depth : (c.push (.set t)).depth .nat = c.depth .nat := by
    rw [Z3Source.OpenWf.depth allow]; rfl
  refine ⟨⟨?_⟩,?_⟩
  · intro i h
    obtain ⟨p,P,l,r,n,ty⟩ := g.numbers.basis.width i (by rwa [depth] at h)
    exact ⟨p,P,l,r,n,ty⟩
  · intro i p h P
    exact g.numbers.distances i p (by rwa [depth] at h) P

theorem Good.enter {k c C H} (G : Good k c C H) (s : SortTy) (w : E) (port : Nat)
    (sorted : OK k [] w (.obj s.level)) (room : port < C.length)
    (guard : C[port]? = some (pos (.guard s w))) :
    Good k (c.push s) C (H.enter s w C port) := by
  have okNat : NatRows k (c.push s) C (H.enter s w C port) := by
    cases s with
    | nat => exact liveNat G room guard sorted
    | set t => exact liveSet G t
  refine ⟨G.minimum,(Ctx.push_length _ _).trans G.width,by rw [enterL]; exact StockNatCovFrame.pushFit G.l sorted,
    by rw [enterR]; exact StockNatCovFrame.pushFit G.r sorted,
    by rw [enterL]; exact StockNatCovFrame.pushClosed G.closedL (closedOfOK sorted),
    by rw [enterR]; exact StockNatCovFrame.pushClosed G.closedR (closedOfOK sorted),okNat,?_,?_⟩
  · intro p m
    cases s with
    | nat =>
      change p ∈ H.views.map (bumped .nat) at m
      obtain ⟨q,Q,rfl⟩ := List.mem_map.mp m
      exact mappedView (G.rows q Q) .nat w port
    | set t =>
      let first : SetView := ⟨.set t,0,w,w,C.length,.read w w port⟩
      change p ∈ first::H.views.map (bumped (.set t)) at m
      rcases List.mem_cons.mp m with pp | rest
      · subst p
        refine ⟨by simp [first],Nat.le_refl _,by rw [enterL]; exact (StockNominalShells.pushHere _ _ _).symm,
          by rw [enterR]; exact (StockNominalShells.pushHere _ _ _).symm,?_⟩
        simp only [first,Nat.sub_self,StockSealedRelationTermSelf.Desc.raise,Nat.zero_add]
        change C[port]? = some (pos (E.equality (.set t) w w)) at guard
        exact .read sorted sorted (by simpa only [Nat.zero_add] using guard)
      · obtain ⟨q,Q,rfl⟩ := List.mem_map.mp rest
        exact mappedView (G.rows q Q) (.set t) w port
  · intro t i fit spot
    rw [Ctx.allows_push] at fit
    rw [Z3Source.OpenWf.depth fit] at spot
    cases s with
    | nat =>
      have h : i < c.depth (.set t) := spot
      obtain ⟨p,at',tEq,iEq⟩ := G.found t i fit h
      have ne : p.sort ≠ .nat := (G.rows _ at').nonNat
      refine ⟨bumped .nat p,List.mem_map.mpr ⟨p,at',rfl⟩,?_,?_⟩ <;> simpa [bumped,ne]
    | set s =>
      let first : SetView := ⟨.set s,0,w,w,C.length,.read w w port⟩
      by_cases same : s = t
      · subst t
        cases i with
        | zero => exact ⟨first,List.Mem.head _,rfl,rfl⟩
        | succ i =>
          have h : i < c.depth (.set s) := by simpa [under] using spot
          obtain ⟨p,at',tEq,iEq⟩ := G.found s i fit h
          refine ⟨bumped (.set s) p,List.Mem.tail _ (List.mem_map.mpr ⟨p,at',rfl⟩),?_,?_⟩ <;>
            simp [bumped,tEq,iEq]
      · have h : i < c.depth (.set t) := by simpa [under,Ne.symm same] using spot
        obtain ⟨p,at',tEq,iEq⟩ := G.found t i fit h
        refine ⟨bumped (.set s) p,List.Mem.tail _ (List.mem_map.mpr ⟨p,at',rfl⟩),?_,?_⟩ <;>
          simp [bumped,tEq,iEq,Ne.symm same]

end StockHigherSetScopeEnter
