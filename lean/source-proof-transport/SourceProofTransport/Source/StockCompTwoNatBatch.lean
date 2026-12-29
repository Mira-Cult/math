import SourceProofTransport.Source.StockRankZeroBatch

/-! The two actual rank-zero exteriors use one historical bucket batch
even when the source order is higher. Empty higher buckets do not
manufacture work or identify the two authorized source requests. -/
namespace StockCompTwoNatBatch
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermRelationBuckets
open StockBucketTinyProof StockRankZeroBatch

theorem putOld {α : Type} (l : List α) (i : Nat) {a : α} (h : l[i]? = some a) :
    put i a l = some l := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    cases i with
    | zero =>
      have e := Option.some.inj h
      rw [← e]
      rfl
    | succ i =>
      have next : l[i]? = some a := h
      change (put i a l).map (b :: ·) = _
      rw [ih _ next]
      rfl

theorem idle {k rank : Nat} {a : Agenda} (H : a.pending[rank]? = some []) :
    prepareRank k rank a = some a := by
  have q := putOld _ _ H
  cases a
  simp [prepareRank,H,q]

theorem descendingEmpty {k m : Nat} (n : Nat) (h : n ≤ m) {a : Agenda} {jobs : List Job}
    (rows : a.pending = jobs::List.replicate m []) :
    descending k (n+1) a = prepareRank k 0 a := by
  induction n with
  | zero => simp [descending]
  | succ n ih =>
    have here : a.pending[n+1]? = some [] := by
      rw [rows]
      exact List.getElem?_replicate_of_lt (by omega)
    change (prepareRank k (n+1) a).bind (descending k (n+1)) = _
    rw [idle here,Option.bind_some,ih (by omega)]

theorem risingEmpty {k i : Nat} (n : Nat) (D : List Done) :
    rising k (List.replicate n []) i D = some D := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,rising] using ih (i := i+1)

def J0 (p : Request) : Job := ⟨0,p⟩
def J1 (q : Request) : Job := ⟨1,q⟩
def Al (m : Nat) (p q : Request) : Agenda :=
  ⟨2,[J0 p,J1 q]::List.replicate m [],List.replicate (m+1) []⟩
def DoneA (m : Nat) (p q : Request) : Agenda :=
  ⟨2,List.replicate (m+1) [],[natCell (J0 p),natCell (J1 q)]::List.replicate m []⟩

theorem exactDispatch {k : Nat} {p q : Request} {t u : Tree}
    (P : NatPremises k p t) (Q : NatPremises k q u) :
    dispatch k k [p,q] = some ([⟨J1 q,u⟩,⟨J0 p,t⟩],[J0 p,J1 q]) := by
  have hk := P.positiveOrder
  cases k with
  | zero => omega
  | succ m =>
    have headAt : ∀ r ∈ [p,q], r.sort = .nat := by
      intro r h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl
      · exact P.rankZero
      · exact Q.rankZero
    let I : Agenda := ⟨0,List.replicate (m+1) [],List.replicate (m+1) []⟩
    have op : allocAll I [p,q] = some (Al m p q,[J0 p,J1 q]) := by
      exact allocateManyNat headAt (tail := List.replicate m []) (old := []) rfl
    have prep : descending (m+1) (m+1) (Al m p q) = some (DoneA m p q) := by
      rw [descendingEmpty m (Nat.le_refl m) rfl]
      obtain ⟨x,y,g,px,py,pz⟩ := P.header
      obtain ⟨x',y',g',qx,qy,qz⟩ := Q.header
      simp [Al,DoneA,J0,J1,natCell,prepareRank,put,prepareOne,push,P.rankZero,Q.rankZero,
        SortTy.level,px,py,pz,qx,qy,qz,List.replicate_succ]
    have allNone : (DoneA m p q).pending.all List.isEmpty = true := by simp [DoneA]
    have s0 := solveZeroCell (D := []) (i := 0) P (by rfl)
    have s1 := solveZeroCell (D := [⟨J0 p,t⟩]) (i := 1) Q (by rfl)
    have rise : rising (m+1) (DoneA m p q).sealed 0 [] =
        some [⟨J1 q,u⟩,⟨J0 p,t⟩] := by
      have s : [natCell (J0 p),natCell (J1 q)].foldlM (solveOne (m+1) 0) [] =
          some [⟨J1 q,u⟩,⟨J0 p,t⟩] := by
        simp only [List.foldlM_cons,List.foldlM_nil]
        change (solveOne (m+1) 0 [] ⟨⟨0,p⟩,.nat,[]⟩).bind _ = _
        rw [s0]
        change (solveOne (m+1) 0 [⟨J0 p,t⟩] ⟨⟨1,q⟩,.nat,[]⟩).bind some = _
        rw [s1]
        rfl
      change ([natCell (J0 p),natCell (J1 q)].foldlM (solveOne (m+1) 0) []).bind
        (rising (m+1) (List.replicate m []) 1) = _
      rw [s,Option.bind_some,risingEmpty]
    unfold dispatch
    simp only [Nat.lt_irrefl,ite_false]
    change (allocAll I [p,q]).bind _ = _
    rw [op]
    change (descending (m+1) (m+1) (Al m p q)).bind _ = _
    rw [prep]
    change (if !(DoneA m p q).pending.all List.isEmpty then none else
      (rising (m+1) (DoneA m p q).sealed 0 []).bind _) = _
    rw [allNone]
    simp only [Bool.not_true]
    rw [rise]
    rfl

def ext (k : Nat) (p : Request) : Exterior := ⟨p.roof,k,.hole p⟩

theorem complete {k : Nat} {p q : Request} {t u : Tree} (P : NatPremises k p t) (Q : NatPremises k q u) :
    solveBatch k [ext k p,ext k q] = some [t,u] := by
  have kp : p.sort.level < k := by rw [P.rankZero]; exact P.positiveOrder
  have kq : q.sort.level < k := by rw [Q.rankZero]; exact Q.positiveOrder
  have eqP : collect k p.roof (.hole p) = some [p] := by simp [collect,kp]
  have eqQ : collect k q.roof (.hole q) = some [q] := by simp [collect,kq]
  have A := requestSelf p
  have B := requestSelf q
  let xs := [ext k p,ext k q]
  let plan : Exterior → Option (List Request) := fun r =>
    if r.rankBound ≤ k then collect r.rankBound r.roof r.sketch else none
  have planEq : xs.mapM plan = some [[p],[q]] := by
    simp only [xs,List.mapM_cons,List.mapM_nil]
    have hp : plan (ext k p) = some [p] := by simp [plan,ext,eqP]
    have hq : plan (ext k q) = some [q] := by simp [plan,ext,eqQ]
    simp [hp,hq]
  unfold solveBatch
  change (xs.mapM plan).bind _ = _
  rw [planEq]
  change (dispatch k k [p,q]).bind _ = _
  rw [exactDispatch P Q]
  change fillExteriors k [⟨J1 q,u⟩,⟨J0 p,t⟩] [J0 p,J1 q] [(ext k p,1),(ext k q,1)] = _
  simp [ext,fillExteriors,fillPinned,kp,kq,J0,J1,lookup,A,B,P.checked,Q.checked]

end StockCompTwoNatBatch
