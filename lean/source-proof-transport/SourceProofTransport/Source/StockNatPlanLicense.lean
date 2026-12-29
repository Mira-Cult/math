import SourceProofTransport.Source.StockNatPlanShape

/-! Reflect just typed shells, not any solved NatPair material. Recognizes
the exact call order and child addresses of the original Plan compiler. -/
namespace StockNatPlanLicense
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov
open StockNatPlanFold StockNatPlanUnary StockNatPlanShape

def headB (k : Nat) (C : Br) : Wrap → Bool
  | .notT a => decide (pos (.neg a) ∈ C)
  | .notF a => decide (neg (.neg a) ∈ C)
  | .andT a b => decide (pos (.conj a b) ∈ C)
  | .allT s a x => decide (pos (.all s a) ∈ C) && decide (x.kind k [] = some (.obj s))
  | .fresh s a n => decide (neg (.all s a) ∈ C) && decide (bound C ≤ n)

theorem headSound {k : Nat} {C : Br} {w : Wrap} (h : headB k C w = true) : checkHead k C w := by
  cases w with
  | notT a => exact (of_decide_eq_true h : pos (.neg a) ∈ C)
  | notF a => exact (of_decide_eq_true h : neg (.neg a) ∈ C)
  | andT a b => exact (of_decide_eq_true h : pos (.conj a b) ∈ C)
  | allT s a x =>
    obtain ⟨e,tx⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true e,OK.ofCheck (of_decide_eq_true tx)⟩
  | fresh s a n =>
    obtain ⟨e,tx⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨of_decide_eq_true e,of_decide_eq_true tx⟩

def firstZero (h : Hole) : Bool := h.path.head? == some 0

def unary (k : Nat) (C : Br) (w : Wrap) (hs : List Hole) (f : List Hole → Bool) : Bool :=
  headB k C w && ((hs.mapM (Hole.down 0)).any f)

def binary (C : Br) (a b : E) (hs : List Hole) (f g : List Hole → Bool) : Bool :=
  decide (neg (.conj a b) ∈ C) &&
    ((hs.takeWhile firstZero).mapM (Hole.down 0)).any f &&
      ((hs.dropWhile firstZero).mapM (Hole.down 1)).any g

def test (k : Nat) (C : Br) (p : Tree) (hs : List Hole) : Bool :=
  match hs with
  | [] => p.check k C
  | j::js =>
    match p with
    | .bot => js.isEmpty && decide (j.path = [] ∧ j.need.roof = C) &&
        StockNatPairLicensed.accepts k j.need
    | .notT a q => unary k C (.notT a) hs (test k (scope (.notT a) C) q)
    | .notF a q => unary k C (.notF a) hs (test k (scope (.notF a) C) q)
    | .andT a b q => unary k C (.andT a b) hs (test k (scope (.andT a b) C) q)
    | .allT s a x q => unary k C (.allT s a x) hs (test k (scope (.allT s a x) C) q)
    | .fresh s a n q => unary k C (.fresh s a n) hs (test k (scope (.fresh s a n) C) q)
    | .andF a b l r => binary C a b hs (test k (neg a::C) l) (test k (neg b::C) r)
    | _ => false
termination_by structural p

theorem unarySound {k : Nat} {C : Br} {w : Wrap} {p : Tree} {hs : List Hole}
    {f : List Hole → Bool} (take' : ∀ qs, f qs = true → Shape k (scope w C) p qs)
    (h : unary k C w hs f = true) : Shape k C (encode w p) hs := by
  obtain ⟨at',ho⟩ := Bool.and_eq_true_iff.mp h
  cases e : hs.mapM (Hole.down 0) with
  | none =>
    change (hs.mapM (Hole.down 0)).any f = true at ho
    simp [e] at ho
  | some qs =>
    change (hs.mapM (Hole.down 0)).any f = true at ho
    rw [e] at ho
    rw [← peelAll e]
    exact .wrap (headSound at') (take' qs ho)

theorem binarySound {k : Nat} {C : Br} {a b : E} {p q : Tree} {hs : List Hole}
    {f g : List Hole → Bool}
    (left : ∀ qs, f qs = true → Shape k (neg a::C) p qs)
    (right : ∀ qs, g qs = true → Shape k (neg b::C) q qs)
    (h : binary C a b hs f g = true) : Shape k C (.andF a b p q) hs := by
  obtain ⟨both,hr⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨at',hl⟩ := Bool.and_eq_true_iff.mp both
  change ((hs.takeWhile firstZero).mapM (Hole.down 0)).any f = true at hl
  change ((hs.dropWhile firstZero).mapM (Hole.down 1)).any g = true at hr
  cases l : (hs.takeWhile firstZero).mapM (Hole.down 0) with
  | none => simp [l] at hl
  | some ls =>
    cases r : (hs.dropWhile firstZero).mapM (Hole.down 1) with
    | none => simp [r] at hr
    | some rs =>
      rw [l] at hl
      rw [r] at hr
      have eq : ls.map (up 0) ++ rs.map (up 1) = hs :=
        by rw [peelAll l,peelAll r,List.takeWhile_append_dropWhile]
      exact eq ▸ .andF (of_decide_eq_true at') (left ls hl) (right rs hr)

theorem sound {k : Nat} {C : Br} {p : Tree} {hs : List Hole}
    (h : test k C p hs = true) : Shape k C p hs := by
  induction p generalizing C hs with
  | bot =>
    cases hs with
    | nil => exact .ready h
    | cons j js =>
      cases js with
      | nil =>
        have both : decide (j.path = [] ∧ j.need.roof = C) && StockNatPairLicensed.accepts k j.need = true := h
        obtain ⟨loc,base⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨hp,hr⟩ := of_decide_eq_true loc
        exact .hole hp hr base
      | cons q qs => simp [test] at h
  | notT a p ih =>
    cases hs with
    | nil => exact .ready h
    | cons j js =>
      exact unarySound (w := .notT a) (fun qs e => ih e) h
  | notF a p ih =>
    cases hs with
    | nil => exact .ready h
    | cons j js =>
      exact unarySound (w := .notF a) (fun qs e => ih e) h
  | andT a b p ih =>
    cases hs with
    | nil => exact .ready h
    | cons j js =>
      exact unarySound (w := .andT a b) (fun qs e => ih e) h
  | allT s a x p ih =>
    cases hs with
    | nil => exact .ready h
    | cons j js =>
      exact unarySound (w := .allT s a x) (fun qs e => ih e) h
  | fresh s a n p ih =>
    cases hs with
    | nil => exact .ready h
    | cons j js =>
      exact unarySound (w := .fresh s a n) (fun qs e => ih e) h
  | andF a b l r il ir =>
    cases hs with
    | nil => exact .ready h
    | cons j js =>
      exact binarySound (fun qs e => il e) (fun qs e => ir e) h
  | clash | clashE | impossible | betaT | betaF =>
    cases hs with
    | nil => exact .ready h
    | cons j js => simp [test] at h

theorem licensed {k : Nat} {C : Br} {p : Plan} (hk : 1 < k)
    (wf : well k C = true) (h : test k C p.draft p.holes = true) :
    ∃ t, solve k C p = some t ∧ t.audit k C = true :=
  full hk wf (sound h)

end StockNatPlanLicense
