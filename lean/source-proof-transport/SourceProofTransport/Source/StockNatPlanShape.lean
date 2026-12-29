import SourceProofTransport.Source.StockNatPlanUnary
import SourceProofTransport.Source.StockNatPairLicensed

/-! Structural proof of whole original matrix Plan installation. No material
constructor runs during shape licensing. Ready subtrees are checked untouched. -/
namespace StockNatPlanShape
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov
open StockNatPlanFold StockNatPlanUnary

def Hole.down (i : Nat) (h : Hole) : Option Hole :=
  match h.path with
  | j::path => if i=j then some {h with path := path} else none
  | [] => none

def up (i : Nat) (h : Hole) : Hole := {h with path := i::h.path}

theorem peeled {i : Nat} {h j : Hole} (e : Hole.down i h = some j) : up i j = h := by
  rcases h with ⟨path,r⟩
  cases path with
  | nil => simp [Hole.down] at e
  | cons n tail =>
    by_cases same : i=n
    · subst n
      have eq : ({path := tail, need := r} : Hole) = j := by simpa [Hole.down] using e
      subst j
      rfl
    · simp [Hole.down,same] at e

theorem peelAll {i : Nat} {hs qs : List Hole}
    (e : hs.mapM (Hole.down i) = some qs) : qs.map (up i) = hs := by
  induction hs generalizing qs with
  | nil =>
    have eq : [] = qs := by simpa using e
    subst qs
    rfl
  | cons h hs ih =>
    simp only [List.mapM_cons] at e
    cases head : Hole.down i h with
    | none => simp [head] at e
    | some j =>
      cases tail : hs.mapM (Hole.down i) with
      | none => simp [head,tail] at e
      | some es =>
        have eq : j::es = qs := by simpa [head,tail] using e
        subst qs
        simp only [List.map_cons,peeled head,ih tail]

structure LicensedAt (k : Nat) (q : NatPair) (idx : Nat) : Prop where
  sorted : well k q.roof = true
  selected : q.roof[idx]? = some (neg (.equality .nat q.l.value q.r.value))
  orientation : q.line.ends = (q.l.value,q.r.value)
  line : q.line.check k q.roof = true
  left : StockPreparedNatPair.Base k q.l q.roof
  right : StockPreparedNatPair.Base k q.r q.roof

theorem LicensedAt.solves {k : Nat} {q : NatPair} {idx : Nat} (hk : 1 < k)
    (H : LicensedAt k q idx) : ∃ t, q.solve k = some t ∧ t.audit k q.roof = true :=
  StockPreparedNatPair.solveSome k q hk H.sorted (StockLinkedNumberTotal.memAt H.selected)
    H.line H.orientation H.left H.right

inductive Shape (k : Nat) : Br → Tree → List Hole → Prop where
  | ready {C p} : p.check k C = true → Shape k C p []
  | hole {C h} : h.path = [] → h.need.roof = C →
    StockNatPairLicensed.accepts k h.need = true → Shape k C .bot [h]
  | inherited {C h idx} : h.path = [] → h.need.roof = C → LicensedAt k h.need idx → Shape k C .bot [h]
  | wrap {C w p hs} : checkHead k C w → Shape k (scope w C) p hs →
    Shape k C (encode w p) (hs.map (up 0))
  | andF {C a b p q ls rs} : neg (.conj a b) ∈ C →
    Shape k (neg a::C) p ls → Shape k (neg b::C) q rs →
    Shape k C (.andF a b p q) (ls.map (up 0)++rs.map (up 1))

def made (k : Nat) (hs : List Hole) : Option (List Install) :=
  hs.mapM (fun h => (h.need.solve k).map (fun t => (h,t)))

theorem madeMap {k i : Nat} {hs : List Hole} {is : List Install} (e : made k hs = some is) :
    made k (hs.map (up i)) = some (is.map (addPath i)) := by
  induction hs generalizing is with
  | nil =>
    have eq : [] = is := by simpa [made] using e
    subst is
    rfl
  | cons h hs ih =>
    unfold made at e
    simp only [List.mapM_cons] at e
    cases head : h.need.solve k with
    | none => simp [head] at e
    | some t =>
      cases tail : made k hs with
      | none =>
        change (Option.map (fun t => (h,t)) (h.need.solve k)).bind
          (fun q => (made k hs).bind (fun l => some (q::l))) = _ at e
        simp [head,tail] at e
      | some js =>
        change (Option.map (fun t => (h,t)) (h.need.solve k)).bind
          (fun q => (made k hs).bind (fun l => some (q::l))) = _ at e
        have eq : (h,t)::js = is := by simpa [head,tail] using e
        subst is
        simp only [List.map_cons]
        unfold made
        simp only [List.mapM_cons]
        change (Option.map (fun t => (up i h,t)) (h.need.solve k)).bind
          (fun q => (made k (hs.map (up i))).bind (fun l => some (q::l))) = _
        rw [head,ih tail]
        rfl

theorem madeAppend {k : Nat} {ls rs : List Hole} {I J : List Install}
    (l : made k ls = some I) (r : made k rs = some J) :
    made k (ls++rs) = some (I++J) := by
  unfold made at *
  simp [List.mapM_append,l,r]

theorem holeInstall {k : Nat} {C : Br} {h : Hole} {t : Tree}
    (path : h.path = []) (roof : h.need.roof = C)
    (pick : h.need.solve k = some t) (audit : t.audit k h.need.roof = true) :
    made k [h] = some [(h,t)] ∧ edits k C .bot [(h,t)] = some t ∧ t.check k C = true := by
  have atRoot : t.audit k C = true := roof ▸ audit
  have e : edge k C .bot (h,t) = some t := by
    unfold edge
    simp [path,plugAt,roof,atRoot]
  exact ⟨by simp [made,pick],by simp [edits,e],(Bool.and_eq_true_iff.mp atRoot).2⟩

theorem real {k : Nat} (hk : 1 < k) {C : Br} {p : Tree} {hs : List Hole}
    (S : Shape k C p hs) :
    ∃ I t, made k hs = some I ∧ edits k C p I = some t ∧ t.check k C = true := by
  induction S with
  | ready checked => exact ⟨[],_,rfl,rfl,checked⟩
  | @hole C h path roof valid =>
    obtain ⟨t,pick,audit⟩ := StockNatPairLicensed.sound hk valid
    exact ⟨[(h,t)],t,holeInstall path roof pick audit⟩
  | @inherited C h idx path roof valid =>
    obtain ⟨t,pick,audit⟩ := valid.solves hk
    exact ⟨[(h,t)],t,holeInstall path roof pick audit⟩
  | @wrap C w p hs head tail ih =>
    obtain ⟨I,t,Q,F,K⟩ := ih
    refine ⟨I.map (addPath 0),encode w t,madeMap Q,?_,checked head K⟩
    rw [prefixFold,F]
    rfl
  | @andF C a b p q ls rs head left right il ir =>
    obtain ⟨I,u,l,L,lu⟩ := il
    obtain ⟨J,v,r,R,rv⟩ := ir
    exact ⟨I.map (addPath 0)++J.map (addPath 1),.andF a b u v,
      madeAppend (madeMap l) (madeMap r),twoEdits L R,StockTesterGoodGuards.andFChecked head lu rv⟩

theorem madeZip {k : Nat} {hs : List Hole} {I : List Install} (p : made k hs = some I) :
    (hs.mapM (fun (h : Hole) => h.need.solve k)).map (List.zip hs) = some I := by
  induction hs generalizing I with
  | nil => exact p
  | cons h hs ih =>
    unfold made at p
    simp only [List.mapM_cons] at p
    change (Option.map (fun t => (h,t)) (h.need.solve k)).bind
      (fun q => (made k hs).bind (fun l => some (q::l))) = _ at p
    cases head : h.need.solve k with
    | none => simp [head] at p
    | some t =>
      cases tail : made k hs with
      | none => simp [head,tail] at p
      | some J =>
        have eq : (h,t)::J = I := by simpa [head,tail] using p
        subst I
        have stem := ih tail
        cases e : hs.mapM (fun (h : Hole) => h.need.solve k) with
        | none => simp [e] at stem
        | some ts =>
          have ord : hs.zip ts = J := by simpa [e] using stem
          simp [head,e,ord]

theorem full {k : Nat} (hk : 1 < k) {C : Br} {p : Plan}
    (wf : well k C = true) (S : Shape k C p.draft p.holes) :
    ∃ t, solve k C p = some t ∧ t.audit k C = true := by
  obtain ⟨I,t,alloc,install,check⟩ := real hk S
  have good : t.audit k C = true := Bool.and_eq_true_iff.mpr ⟨wf,check⟩
  have eq := madeZip alloc
  cases e : p.holes.mapM (fun (h : Hole) => h.need.solve k) with
  | none => simp [e] at eq
  | some ts =>
    have same : p.holes.zip ts = I := by simpa [e] using eq
    refine ⟨t,?_,good⟩
    change (p.holes.mapM (fun (h : Hole) => h.need.solve k)).bind
      (fun ts' => (edits k C p.draft (p.holes.zip ts')).bind
        (fun u => if u.audit k C then some u else none)) = _
    rw [e,Option.bind_some,same,install]
    simp [good]

end StockNatPlanShape
