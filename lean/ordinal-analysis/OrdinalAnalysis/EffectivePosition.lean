import OrdinalAnalysis.ReadingAdversary
import OrdinalAnalysis.FinitePosition

set_option autoImplicit false
namespace OrdinalAnalysis.EffectivePosition
open ReadingAdversary

/-- Exact omega+1 copy: each finite position is represented by a
unique actual natural number, with comparison in the finite part
given by the ordinary order on these positions. -/
structure Copy (lt : Nat→Nat→Prop) extends FinitePosition.OmegaCopy lt where
  point : Nat→Nat
  point_ne_top : ∀ k, point k≠top
  point_position : ∀ k, position (point k)=k
  position_point : ∀ x, x≠top → point (position x)=x
  order_of_pos : ∀ x y, x≠top → y≠top → position x<position y → lt x y

structure Committed {lt : Nat→Nat→Prop} (D : Copy lt)
    (S : (batchProblem lt).Strategy) (j : Nat) where
  p : Prefix lt
  positive : 0<p.length
  below : ∀ i, i<p.length → p.value i≠D.top
  t : (batchProblem lt).Transcript
  reach : (batchProblem lt).Reachable S p.value t
  within : Within p t
  rounds : t.length=j

def lastPos {lt : Nat→Nat→Prop} {D : Copy lt} {S : (batchProblem lt).Strategy}
    {j : Nat} (P : Committed D S j) : Nat :=
  D.position (P.p.value (P.p.length-1))

def Cofinal {lt : Nat→Nat→Prop} (D : Copy lt) (S : (batchProblem lt).Strategy)
    (j : Nat) : Prop :=
  ∀ k, ∃ P : Committed D S j, k<lastPos P

theorem cofinal_zero {lt : Nat→Nat→Prop} (D : Copy lt) (S : (batchProblem lt).Strategy) :
    Cofinal D S 0 := by
  intro k
  let p : Prefix lt := ⟨1,fun _ => D.point (k+1),by omega⟩
  refine ⟨⟨p,by change 0<1; omega,fun _ _ => D.point_ne_top _,[],.initial,by simp [Within],rfl⟩,?_⟩
  simp [lastPos,p,D.point_position]

theorem has_pair {lt : Nat→Nat→Prop} (D : Copy lt) : ∃ a b, lt b a :=
  ⟨D.point 1,D.point 0,D.order_of_pos _ _ (D.point_ne_top _) (D.point_ne_top _) (by simp [D.point_position])⟩

theorem nextRequest {lt : Nat→Nat→Prop} (D : Copy lt) (S : (batchProblem lt).Strategy)
    (H : (batchProblem lt).Correct S) {j : Nat} (P : Committed D S j)
    (pos : 0<lastPos P) : ∃ q, S P.t=.request q := by
  apply ReadingAdversary.must_request P.p S H (has_pair D) _ (fun _ _ => rfl) P.reach P.within
  intro _
  refine ⟨D.point 0,D.order_of_pos _ _ (D.point_ne_top _) (P.below _ (by have h := P.positive; omega)) ?_⟩
  simpa [lastPos,D.point_position] using pos

/-- Finite rank at the root supplies a depth bound across all oracles;
this purely combinatorial lemma needs only that depth bound. -/
theorem not_cofinal_bound {lt : Nat→Nat→Prop}
    (D : Copy lt) (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S)
    (r : Nat) (depth : ∀ f t, (batchProblem lt).Reachable S f t → t.length≤r) :
    ¬Cofinal D S r := by
  intro cof
  obtain ⟨P,pos⟩ := cof 0
  obtain ⟨q,hq⟩ := nextRequest D S H P pos
  have next := ReadingProblem.Reachable.query P.reach hq
  have bound := depth _ _ next
  change (P.t++[(q,(batchProblem lt).respond P.p.value q)]).length≤r at bound
  simp [P.rounds] at bound
  omega

theorem last_cofinal {L : Nat→Prop} (r : Nat) (h0 : L 0) (hr : ¬ L r) :
    ∃ j, j<r ∧ L j ∧ ¬L (j+1) := by
  classical
  induction r with
  | zero => contradiction
  | succ r ih =>
    by_cases h : L r
    · exact ⟨r,by omega,h,hr⟩
    · obtain ⟨j,hj,a,b⟩ := ih h
      exact ⟨j,by omega,a,b⟩

theorem transition {lt : Nat→Nat→Prop}
    (D : Copy lt) (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S)
    (r : Nat) (depth : ∀ f t, (batchProblem lt).Reachable S f t → t.length≤r) :
    ∃ j c, j<r ∧ Cofinal D S j ∧ ∀ P : Committed D S (j+1), lastPos P≤c := by
  classical
  obtain ⟨j,hj,cof,no⟩ := last_cofinal r (cofinal_zero D S) (not_cofinal_bound D S H r depth)
  have bounded : ∃ c, ∀ P : Committed D S (j+1), lastPos P≤c := by
    apply Classical.byContradiction
    intro bad
    apply no
    intro c
    apply Classical.byContradiction
    intro h
    exact bad ⟨c,fun P => Nat.le_of_not_gt (fun hc => h ⟨P,hc⟩)⟩
  obtain ⟨c,hc⟩ := bounded
  exact ⟨j,c,hj,cof,hc⟩

/-- Finite segment append, using only the actual finite interval,
rather than assuming an impossible infinite row below the old last. -/
def appendSegment {lt : Nat→Nat→Prop}
    (p : Prefix lt) (row : Nat→Nat) (m : Nat)
    (inc : ∀ i j, i<j → j<m → lt (row i) (row j))
    (below : ∀ _h : 0<p.length, ∀ i, i<m → lt (row i) (p.value (p.length-1))) :
    Prefix lt where
  length := p.length+m
  value := fun i => if i<p.length then p.value i else row (m-1-(i-p.length))
  descending := by
    intro i hi
    by_cases hj : i+1<p.length
    · have hk : i<p.length := by omega
      simpa [hj,hk] using p.descending i hj
    · by_cases hk : i<p.length
      · have e : i=p.length-1 := by omega
        simp only [ite_eq_left hk,ite_eq_right hj]
        rw [e]
        exact below (by omega) _ (by omega)
      · simp only [ite_eq_right hk,ite_eq_right hj]
        apply inc <;> omega

theorem appendSegment_initial {lt : Nat→Nat→Prop}
    (p : Prefix lt) (row : Nat→Nat) (m : Nat)
    (inc : ∀ i j, i<j → j<m → lt (row i) (row j))
    (below : ∀ _h : 0<p.length, ∀ i, i<m → lt (row i) (p.value (p.length-1))) :
    p.InitialSegment (appendSegment p row m inc below) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro i hi
  simp [appendSegment,hi]

theorem appendSegment_last {lt : Nat→Nat→Prop}
    (p : Prefix lt) (row : Nat→Nat) (m : Nat) (pos : 0<m)
    (inc : ∀ i j, i<j → j<m → lt (row i) (row j))
    (below : ∀ _h : 0<p.length, ∀ i, i<m → lt (row i) (p.value (p.length-1))) :
    (appendSegment p row m inc below).value ((appendSegment p row m inc below).length-1)=row 0 := by
  unfold appendSegment
  simp only
  have n : ¬p.length+m-1<p.length := by omega
  simp only [ite_eq_right n]
  congr 1
  omega

def needed {lt : Nat→Nat→Prop} (p : Prefix lt) (q : Batch) : Nat :=
  max 1 (horizon q-p.length)

/-- Every prefix selected above x produces an actual finite-position
bound by simply computing its next batch's horizon. The boundedness
of P(j+1) is contradicted by explicitly appending the finite interval
above c, if this bound were violated. -/
theorem bound_of_next {lt : Nat→Nat→Prop} (D : Copy lt)
    (S : (batchProblem lt).Strategy) (j c : Nat)
    (bound : ∀ P : Committed D S (j+1), lastPos P≤c)
    (P : Committed D S j) (x : Nat)
    (_hx : x≠D.top) (above : D.position x<lastPos P)
    (q : Batch) (hq : S P.t=.request q) :
    D.position x<c+needed P.p q := by
  apply Classical.byContradiction
  intro bad
  let m := needed P.p q
  have hm : 0<m := by dsimp [m,needed]; omega
  have enough : c+m≤D.position x := Nat.le_of_not_gt bad
  let row := fun i => D.point (c+1+i)
  have inc : ∀ i j, i<j → j<m → lt (row i) (row j) := by
    intro i j h _
    apply D.order_of_pos _ _ (D.point_ne_top _) (D.point_ne_top _)
    simp [D.point_position]
    omega
  have below : ∀ _h : 0<P.p.length, ∀ i, i<m → lt (row i) (P.p.value (P.p.length-1)) := by
    intro hp i hi
    apply D.order_of_pos _ _ (D.point_ne_top _) (P.below _ (by omega))
    simp [D.point_position]
    change D.position x<D.position (P.p.value (P.p.length-1)) at above
    omega
  let pp := appendSegment P.p row m inc below
  have initial := appendSegment_initial P.p row m inc below
  have covered : ∀ i∈q.val, i<pp.length := by
    intro i hi
    have h := horizon_mem q i hi
    change i<P.p.length+m
    dsimp [m,needed]
    omega
  obtain ⟨_,reach,within⟩ := extend_round initial S
    (f := P.p.value) (fun _ _ => rfl) P.reach P.within hq covered
  let t : (batchProblem lt).Transcript := List.append (show List (Batch×List Nat) from P.t) [(q,q.val.map pp.value)]
  have rr : t.length=j+1 := by simp [t,P.rounds]
  have all : ∀ i, i<pp.length → pp.value i≠D.top := by
    intro i hi
    by_cases hp : i<P.p.length
    · simpa [pp,appendSegment,hp] using P.below i hp
    · simp [pp,appendSegment,hp,row,D.point_ne_top]
  let Q : Committed D S (j+1) :=
    ⟨pp,by change 0<P.p.length+m;omega,all,t,reach,within,rr⟩
  have h := bound Q
  change D.position (pp.value (pp.length-1))≤c at h
  rw [appendSegment_last P.p row m hm inc below] at h
  change D.position (D.point (c+1+0))≤c at h
  rw [D.point_position] at h
  omega

abbrev RawTrace := List (List Nat×List Nat)

def erase {lt : Nat→Nat→Prop} (t : (batchProblem lt).Transcript) : RawTrace :=
  t.map (fun qr => ((show Batch from qr.1).val, (show List Nat from qr.2)))

def rawAction {lt : Nat→Nat→Prop} (S : (batchProblem lt).Strategy) (t : (batchProblem lt).Transcript) :
    Option (List Nat) :=
  match S t with
  | .answer _ => none
  | .request q => some q.val

def lookup (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

def addRound (xs : List Nat) (t : RawTrace) (q : List Nat) : Option RawTrace :=
  if q = [] then none
  else if q.all (fun i => decide (i<xs.length)) then
    some (t++[(q,q.map (lookup xs))]) else none

def advanceTrace (xs : List Nat) (o : Option RawTrace) (q : Option (List Nat)) : Option RawTrace :=
  o.bind fun t => q.bind (addRound xs t)

/-- A fixed number of requested rounds is simulated using only cells
contained in the finite prefix. No unobserved oracle value is used. -/
def simulate (F : RawTrace→Option (List Nat)) (xs : List Nat) : Nat→Option RawTrace
  | 0 => some []
  | j+1 =>
    let prior := simulate F xs j
    advanceTrace xs prior (F (prior.getD []))

theorem erase_append {lt : Nat→Nat→Prop} (t : (batchProblem lt).Transcript)
    (q : Batch) (a : List Nat) :
    erase (lt:=lt) (List.append (show List (Batch×List Nat) from t) [(q,a)])=
      erase t++[(q.val,a)] := by
  exact List.map_append

theorem addRound_some {xs : List Nat} {t : RawTrace} {q : List Nat} {u : RawTrace}
    (h : addRound xs t q=some u) :
    q≠[] ∧ (∀ i∈q, i<xs.length) ∧ u=t++[(q,q.map (lookup xs))] := by
  unfold addRound at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · rename_i all
      exact ⟨hn,fun i hi => by simpa using (List.all_eq_true.mp all i hi), (Option.some.inj h).symm⟩
    · cases h

theorem simulate_sound {lt : Nat→Nat→Prop} (S : (batchProblem lt).Strategy)
    (F : RawTrace→Option (List Nat)) (spec : ∀ t, F (erase t)=rawAction S t)
    (p : Prefix lt) (xs : List Nat)
    (hlen : xs.length=p.length) :
    ∀ j u, simulate F xs j=some u →
      ∃ t : (batchProblem lt).Transcript,
        (batchProblem lt).Reachable S (lookup xs) t ∧ Within p t ∧
          t.length=j ∧ erase t=u := by
  intro j
  induction j with
  | zero =>
    intro u h
    cases h
    exact ⟨[],.initial,by simp [Within],rfl,rfl⟩
  | succ j ih =>
    intro u h
    cases hp : simulate F xs j with
    | none => simp [simulate,hp,advanceTrace] at h
    | some v =>
      obtain ⟨t,ht,within,l,er⟩ := ih v hp
      cases htq : F v with
      | none => simp [simulate,hp,advanceTrace,htq] at h
      | some q =>
        have hn := spec t
        rw [er,htq] at hn
        cases act : S t with
        | answer i => simp [rawAction,act] at hn
        | request a =>
          have eq : q=a.val := by simpa [rawAction,act] using hn
          have h' : addRound xs v q=some u := by
            simpa [simulate,hp,advanceTrace,htq] using h
          obtain ⟨nonempty,covered,ue⟩ := addRound_some h'
          subst q
          let t' : (batchProblem lt).Transcript := t++[(a,(batchProblem lt).respond (lookup xs) a)]
          refine ⟨t',.query ht act,?_,?_,?_⟩
          · intro qr hqr i hi
            rcases List.mem_append.mp hqr with old | new
            · exact within qr old i hi
            · simp at new
              subst qr
              exact hlen ▸ covered i hi
          · simp [t',l]
          · change erase (List.append (show List (Batch×List Nat) from t) [(a,a.val.map (lookup xs))])=u
            exact (erase_append (lt:=lt) t a (a.val.map (lookup xs))).trans (by rw [er,←ue])

theorem simulate_complete {lt : Nat→Nat→Prop} (S : (batchProblem lt).Strategy)
    (F : RawTrace→Option (List Nat)) (spec : ∀ t, F (erase t)=rawAction S t)
    (p : Prefix lt) (xs : List Nat) (hlen : xs.length=p.length)
    (t : (batchProblem lt).Transcript)
    (hr : (batchProblem lt).Reachable S (lookup xs) t)
    (within : Within p t) :
    simulate F xs t.length=some (erase t) := by
  induction hr with
  | initial => rfl
  | @query t q ht hq ih =>
    have cov : ∀ i∈q.val, i<xs.length := by
      intro i hi
      rw [hlen]
      exact within (q,(batchProblem lt).respond (lookup xs) q) (by simp) i hi
    have old : Within p t := by
      intro qr hm i hi
      exact within qr (List.mem_append_left _ hm) i hi
    have h := ih old
    have act := spec t
    rw [rawAction,hq] at act
    have eqall : q.val.all (fun i => decide (i<xs.length))=true :=
      List.all_eq_true.mpr (fun i hi => by simpa using cov i hi)
    rw [List.length_append]
    simp only [List.length_cons,List.length_nil,Nat.zero_add]
    change simulate F xs (t.length+1)=some (erase (List.append (show List (Batch×List Nat) from t) [(q,q.val.map (lookup xs))]))
    calc
      _ = some (erase t++[(q.val,q.val.map (lookup xs))]) := by
        simp [simulate,h,advanceTrace,act,addRound,q.property,eqall]
      _ = _ := congrArg some (erase_append (lt:=lt) t q (q.val.map (lookup xs))).symm

def prefixList {lt : Nat→Nat→Prop} (p : Prefix lt) : List Nat :=
  (List.range p.length).map p.value

theorem prefixList_length {lt : Nat→Nat→Prop} (p : Prefix lt) :
    (prefixList p).length=p.length := by simp [prefixList]

theorem prefixList_lookup {lt : Nat→Nat→Prop} (p : Prefix lt) :
    p.Extends (lookup (prefixList p)) := by
  intro i hi
  simp [lookup,prefixList,hi]

def checkPrefix (lt : Nat→Nat→Prop) [DecidableRel lt] (top : Nat) (xs : List Nat) : Bool :=
  !xs.isEmpty &&
    ((xs.all fun x => decide (x≠top)) &&
      (List.range (xs.length-1)).all (fun i => decide (lt (lookup xs (i+1)) (lookup xs i))))

def qualifies (lt : Nat→Nat→Prop) [DecidableRel lt] (top : Nat)
    (F : RawTrace→Option (List Nat)) (j x : Nat) (xs : List Nat) : Bool :=
  checkPrefix lt top xs && (decide (lt x (lookup xs (xs.length-1))) &&
    (simulate F xs j).isSome)

theorem checkPrefix_sound {lt : Nat→Nat→Prop} [DecidableRel lt]
    (top : Nat) (xs : List Nat) (h : checkPrefix lt top xs=true) :
    0<xs.length ∧ (∀ i, i<xs.length → lookup xs i≠top) ∧
      ∀ i, i+1<xs.length → lt (lookup xs (i+1)) (lookup xs i) := by
  simp only [checkPrefix,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨hne,all,pass⟩ := h
  have positive : 0<xs.length := by
    cases xs <;> simp_all
  refine ⟨positive,?_ ,?_⟩
  · intro i hi
    have mem := List.getElem_mem hi
    simpa [lookup,List.getElem?_eq_getElem hi] using all _ mem
  · intro i hi
    exact pass i (List.mem_range.mpr (by omega))

theorem checkPrefix_complete {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : Copy lt) (S : (batchProblem lt).Strategy) {j : Nat}
    (P : Committed D S j) :
    checkPrefix lt D.top (prefixList P.p)=true := by
  simp only [checkPrefix,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨?_,?_,?_⟩
  · have h : 0<(prefixList P.p).length := by rw [prefixList_length]; exact P.positive
    cases hp : prefixList P.p <;> simp_all
  · intro x hx
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hx
    have h := List.mem_range.mp hi
    rw [←eq]
    exact P.below i h
  · intro i hi
    have h : i+1<P.p.length := by
      have hh := List.mem_range.mp hi
      rw [prefixList_length] at hh
      omega
    have e := prefixList_lookup P.p
    rw [e _ h,e _ (by omega)]
    exact P.p.descending i h

theorem qualifies_complete {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : Copy lt) (S : (batchProblem lt).Strategy)
    (F : RawTrace→Option (List Nat)) (spec : ∀ t, F (erase t)=rawAction S t)
    {j : Nat} (P : Committed D S j) (x : Nat) (hx : x≠D.top)
    (above : D.position x<lastPos P) :
    qualifies lt D.top F j x (prefixList P.p)=true := by
  have v := prefixList_lookup P.p
  have hlen := prefixList_length P.p
  have e : lookup (prefixList P.p) ((prefixList P.p).length-1)=P.p.value (P.p.length-1) := by
    rw [hlen]
    exact v _ (by have h := P.positive; omega)
  have comp := D.order_of_pos _ _ hx (P.below _ (by have h := P.positive; omega)) above
  have reach := reachable_transfer P.p S (f:=P.p.value) (f':=lookup (prefixList P.p))
    (fun _ _ => rfl) v P.reach P.within
  have h := simulate_complete S F spec P.p (prefixList P.p) hlen P.t reach P.within
  rw [P.rounds] at h
  simp [qualifies,checkPrefix_complete D S P,e,comp,h]

theorem qualifies_sound {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : Copy lt) (S : (batchProblem lt).Strategy)
    (F : RawTrace→Option (List Nat)) (spec : ∀ t, F (erase t)=rawAction S t)
    (j x : Nat) (xs : List Nat) (hx : x≠D.top)
    (h : qualifies lt D.top F j x xs=true) :
    ∃ P : Committed D S j,
      P.p.length=xs.length ∧ D.position x<lastPos P ∧ simulate F xs j=some (erase P.t) := by
  simp only [qualifies,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨check,above,sim⟩ := h
  obtain ⟨pos,below,pass⟩ := checkPrefix_sound D.top xs check
  let p : Prefix lt := ⟨xs.length,lookup xs,pass⟩
  cases hs : simulate F xs j with
  | none => simp [hs] at sim
  | some u =>
    obtain ⟨t,hr,within,len,e⟩ := simulate_sound S F spec p xs rfl j u hs
    let P : Committed D S j := ⟨p,pos,below,t,hr,within,len⟩
    refine ⟨P,rfl,?_ ,?_⟩
    · change D.position x<D.position (lookup xs (xs.length-1))
      exact D.pos_descends _ _ (below _ (by omega)) hx above
    · simp [P,e]

#print axioms qualifies_sound
#print axioms qualifies_complete
#print axioms simulate_sound
#print axioms simulate_complete
#print axioms transition
#print axioms bound_of_next
end OrdinalAnalysis.EffectivePosition
