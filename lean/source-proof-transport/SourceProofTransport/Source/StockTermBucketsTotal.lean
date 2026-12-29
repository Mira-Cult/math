import SourceProofTransport.Source.StockBucketAscending

/-! Totality of the existing closed descriptor scheduler, including original
ordered exteriors and occurrence-specific child id verification. All rank
books are constructed from source data, not passed in as a successful run. -/
namespace StockTermBucketsTotal
open StockTermRelationBuckets StockBucketAgendaOps StockBucketPhase StockBucketDescending
open StockBucketOrderedFill StockTypedBucketClosure StockRisingExactStore StockBucketAscending
open StockSealedRelationTermSelf (Request)
open Z3Source RichGentzen

theorem originalDispatch {k : Nat} {rs : List Request} (rk : ∀ r ∈ rs, r.sort.level < k)
    (ready : ∀ r ∈ rs, Ready k r) (typed : ∀ r ∈ rs, TypedRequest k r) :
    ∃ D, dispatch k k rs = some (D,jobsFrom 0 rs) ∧ Picks k D 0 rs := by
  obtain ⟨B,alloc',start,permutation⟩ := init ready rk
  obtain ⟨F,downs,finish,inc⟩ := sweep start (Nat.le_refl _)
  obtain ⟨D,ups,count,byID⟩ := original finish
  have empty := allEmpty (pendingEmpty finish)
  refine ⟨D,?_,?_⟩
  · unfold dispatch
    simp only [Nat.lt_irrefl,ite_false]
    rw [alloc']
    change (descending k k B).bind _ = _
    rw [downs]
    change (if !(F.pending.all List.isEmpty) then none else _) = _
    rw [empty]
    change (rising k F.sealed 0 []).bind _ = _
    rw [ups]
    change (if D.length = F.next then some (D,jobsFrom 0 rs) else none) = _
    rw [ite_eq_left count]
  · have owner' : ∀ j ∈ jobsFrom 0 rs, j ∈ allOwners F [] :=
      fun _ m => inc (permutation.mem_iff.mpr m)
    have convert (rows : List Request) (i : Nat) (H : Headers k (allOwners F []) i rows) : Picks k D i rows := by
      induction rows generalizing i with
      | nil => exact True.intro
      | cons r rs ih => exact ⟨H.1,byID _ H.2.1,ih (i+1) H.2.2⟩
    exact convert rs 0 (headers typed owner')

inductive Inputs (k : Nat) : List Exterior → List (List Request) → Prop where
  | nil : Inputs k [] []
  | next {x : Exterior} {xs : List Exterior} {rs : List Request} {rl : List (List Request)} :
    x.rankBound ≤ k → well k x.roof = true → Shape k x.rankBound x.roof x.sketch rs →
    (∀ q ∈ rs, StockHigherScopedOperand.Code k q) → Inputs k xs rl → Inputs k (x::xs) (rs::rl)

inductive Outputs (k : Nat) : List Exterior → List Tree → Prop where
  | nil : Outputs k [] []
  | next {x : Exterior} {p : Tree} {xs : List Exterior} {ps : List Tree} :
    p.audit k x.roof = true → Outputs k xs ps → Outputs k (x::xs) (p::ps)

theorem inputLists {k : Nat} {xs : List Exterior} {rl : List (List Request)}
    (hk : 1 < k) (h : Inputs k xs rl) :
    xs.mapM (fun e => if e.rankBound ≤ k then collect e.rankBound e.roof e.sketch else none) = some rl ∧
    ∀ r ∈ rl.flatten, r.sort.level < k ∧ Ready k r ∧ TypedRequest k r := by
  induction h with
  | nil => exact ⟨rfl,by simp⟩
  | @next x xs rs rl cap wf shape code tail ih =>
    obtain ⟨got,each⟩ := dry hk cap shape wf code
    have hmap : ((if x.rankBound ≤ k then collect x.rankBound x.roof x.sketch else none) : Option (List Request)) =
        some rs := by rw [ite_eq_left cap,got]
    refine ⟨?_,?_⟩
    · simp [List.mapM_cons,hmap,ih.1,bind,Option.bind]
    · intro r m
      rcases List.mem_append.mp m with yes | no
      · have low := Nat.lt_of_lt_of_le (StockBucketRosterProof.lowerOfRoster (shapeRoster shape) r yes) cap
        exact ⟨low,(each r yes).2,(each r yes).1⟩
      · exact ih.2 r no

theorem jobsLen (i : Nat) (rs : List Request) : (jobsFrom i rs).length = rs.length := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih => simp [jobsFrom,ih]

theorem outputLists {k : Nat} {xs : List Exterior} {rl : List (List Request)}
    (h : Inputs k xs rl) (D : List Done) (i : Nat) (vis : Picks k D i rl.flatten) :
    ∃ ts, fillExteriors k D (jobsFrom i rl.flatten) (xs.zip (rl.map List.length)) = some ts ∧
      Outputs k xs ts := by
  induction h generalizing i with
  | nil => exact ⟨[],rfl,.nil⟩
  | @next x xs rs rl cap wf shape code tail ih =>
    have div := (picksAppend k D rs rl.flatten i).mp vis
    obtain ⟨p,step,checked⟩ := fillExact D shape i [] div.1
    obtain ⟨ts,done,out⟩ := ih (past i rs) div.2
    have pass : p.audit k x.roof = true := Bool.and_eq_true_iff.mpr ⟨wf,checked⟩
    have L := jobsLen i rs
    refine ⟨p::ts,?_,.next pass out⟩
    change fillExteriors k D (jobsFrom i (rs++rl.flatten)) ((x,rs.length)::(xs.zip (rl.map List.length))) = _
    rw [jobsAppend]
    have take : (jobsFrom i rs ++ jobsFrom (past i rs) rl.flatten).take rs.length = jobsFrom i rs :=
      List.take_left' L
    have drop : (jobsFrom i rs ++ jobsFrom (past i rs) rl.flatten).drop rs.length = jobsFrom (past i rs) rl.flatten :=
      List.drop_left' L
    simp only [List.append_nil] at step
    simp [fillExteriors,take,drop,L,step,pass,done]

theorem batch {k : Nat} {xs : List Exterior} {rl : List (List Request)}
    (hk : 1 < k) (h : Inputs k xs rl) :
    ∃ ts, solveBatch k xs = some ts ∧ Outputs k xs ts := by
  obtain ⟨headers',each⟩ := inputLists hk h
  obtain ⟨D,run,picked⟩ := originalDispatch (fun r m => (each r m).1)
    (fun r m => (each r m).2.1) (fun r m => (each r m).2.2)
  obtain ⟨ts,F,out⟩ := outputLists h D 0 picked
  refine ⟨ts,?_,out⟩
  unfold solveBatch
  rw [headers']
  change (dispatch k k rl.flatten).bind _ = _
  rw [run]
  exact F

theorem oneRoot {k rank : Nat} {C : Br} {sk : StockSealedRelationTermSelf.Sketch} {rs : List Request}
    (hk : 1 < k) (b : rank ≤ k) (shape : Shape k rank C sk rs) (roof : well k C = true)
    (h : ∀ q ∈ rs, StockHigherScopedOperand.Code k q) (full : rank = k) :
    ∃ t, solveRootSketch k rank C sk = some t ∧ t.audit k C = true := by
  subst rank
  obtain ⟨collectEq,each⟩ := dry hk b shape roof h
  obtain ⟨D,run,picked⟩ := originalDispatch
    (fun r m => StockBucketRosterProof.lowerOfRoster (shapeRoster shape) r m)
    (fun r m => (each r m).2) (fun r m => (each r m).1)
  obtain ⟨t,e,checked⟩ := fillExact D shape 0 [] picked
  have pass : t.audit k C = true := Bool.and_eq_true_iff.mpr ⟨roof,checked⟩
  refine ⟨t,?_,pass⟩
  unfold solveRootSketch
  rw [collectEq]
  change (dispatch k k rs).bind _ = _
  rw [run]
  simp only [bind,Option.bind,List.append_nil] at e ⊢
  rw [e]
  change (if t.audit k C then some t else none) = _
  rw [pass]
  rfl

end StockTermBucketsTotal
