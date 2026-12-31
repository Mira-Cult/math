import OrdinalAnalysis.Strategies

set_option autoImplicit false
namespace OrdinalAnalysis.BatchedUpper
universe v
abbrev Batch := {q : List Nat // q ≠ []}

abbrev problem (lt : Nat → Nat → Prop) : ReadingProblem where
  Oracle := Nat → Nat
  Request := Batch
  Reply := List Nat
  Answer := Nat
  respond := fun f q => q.val.map f
  correct := fun f i => ¬ lt (f (i+1)) (f i)

/-- Independent block coordinates. All descending pairs either go to a
strictly lower block or decrease a finite coordinate in the same block.
The terminal finite tail is coded by none and has coordinates below n. -/
structure BlockCopy (A : Type) (blt : A → A → Prop) (lt : Nat → Nat → Prop) where
  top : A
  n : Nat
  block : Nat → Option A
  coord : Nat → Nat
  belowTop : ∀ x b, block x = some b → blt b top
  tailBound : ∀ x, block x = none → coord x < n
  descBlock : ∀ x y b, lt y x → block x = some b →
    ∃ a, block y = some a ∧ (blt a b ∨ a=b ∧ coord y < coord x)
  descTail : ∀ x y, lt y x → block x = none → block y = none → coord y < coord x

def gather (lt : Nat → Nat → Prop) (t : (problem lt).Transcript) : List Nat :=
  t.flatMap Prod.snd

def firstFail (lt : Nat → Nat → Prop) [DecidableRel lt] (l : List Nat) : Option Nat :=
  (List.range (l.length-1)).find? (fun i =>
    decide (¬ lt (l[i+1]?.getD 0) (l[i]?.getD 0)))

def batch (start count : Nat) : Batch :=
  ⟨List.range' start (count+1),by simp [List.range'_succ]⟩

def strategy {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop} [DecidableRel lt]
    (D : BlockCopy A blt lt) : (problem lt).Strategy := fun t =>
  let l := gather lt t
  if l.isEmpty then .request (batch 0 D.n)
  else match firstFail lt l with
    | some j => .answer j
    | none => .request (batch l.length (D.coord (l.getLast?.getD 0)))

theorem gather_append {lt : Nat → Nat → Prop} (t : (problem lt).Transcript)
    (q : Batch) (a : List Nat) :
    gather lt (t ++ [(q,a)]) = gather lt t ++ a := by
  simp [gather,List.flatMap_append]

theorem gather_query {lt : Nat → Nat → Prop} (t : (problem lt).Transcript)
    (f : Nat → Nat) (m k : Nat)
    (h : gather lt t = (List.range m).map f) :
    gather lt (t ++ [(batch m k,(batch m k).val.map f)]) =
      (List.range (m+(k+1))).map f := by
  rw [gather_append,h]
  simp only [batch,← List.map_append]
  congr 1
  simpa [List.range_eq_range'] using (List.range'_append (s:=0) (m:=m) (n:=k+1) (step:=1))

theorem request_shape {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt) (t : (problem lt).Transcript) {q : Batch}
    (h : strategy D t = .request q) :
    (gather lt t=[] ∧ q=batch 0 D.n) ∨
      (gather lt t≠[] ∧ firstFail lt (gather lt t)=none ∧
        q=batch (gather lt t).length (D.coord ((gather lt t).getLast?.getD 0))) := by
  by_cases he : gather lt t=[]
  · left
    refine ⟨he,?_⟩
    simpa [strategy,he] using h.symm
  · right
    cases hf : firstFail lt (gather lt t) with
    | none =>
      exact ⟨he,rfl,by simpa [strategy,he,hf] using h.symm⟩
    | some j => simp [strategy,he,hf] at h

theorem gather_reachable {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt) (f : Nat → Nat) (t : (problem lt).Transcript)
    (h : (problem lt).Reachable (strategy D) f t) :
    gather lt t = (List.range (gather lt t).length).map f := by
  induction h with
  | initial => simp [gather]
  | @query t q hr request ih =>
    rcases request_shape D t request with ⟨e,rfl⟩ | ⟨e,rfl',hq⟩
    · have pred : gather lt t = (List.range 0).map f := by simpa using e
      have next := gather_query t f 0 D.n pred
      have len := congrArg List.length next
      simp at len
      change gather lt (t ++ [(batch 0 D.n,(batch 0 D.n).val.map f)]) = _
      rw [len]
      simpa only [Nat.zero_add] using next
    · subst q
      have next := gather_query t f (gather lt t).length
        (D.coord ((gather lt t).getLast?.getD 0)) ih
      have len := congrArg List.length next
      simp at len
      change gather lt (t ++ [(batch (gather lt t).length _,(batch (gather lt t).length _).val.map f)]) = _
      rw [len]
      exact next

theorem firstFail_none {lt : Nat → Nat → Prop} [DecidableRel lt] (f : Nat → Nat) (m : Nat)
    (h : firstFail lt ((List.range m).map f) = none) :
    ∀ i, i+1<m → lt (f (i+1)) (f i) := by
  intro i hi
  rw [firstFail,List.find?_eq_none] at h
  have hm := h i (by simp; omega)
  have h₀ : i < m := by omega
  simpa [List.getElem?_map,List.getElem?_range,hi,h₀] using hm

theorem firstFail_some {lt : Nat → Nat → Prop} [DecidableRel lt] (f : Nat → Nat) (m i : Nat)
    (h : firstFail lt ((List.range m).map f) = some i) :
    ¬ lt (f (i+1)) (f i) ∧ ∀ j, j<i → lt (f (j+1)) (f j) := by
  rw [firstFail,List.find?_eq_some_iff_getElem] at h
  obtain ⟨sound,j,hj,eq,prior⟩ := h
  simp only [List.length_map,List.length_range] at hj
  have e : j=i := by simpa using eq
  subst j
  have hi₁ : i+1<m := by omega
  have hi₀ : i<m := by omega
  refine ⟨by simpa [List.getElem?_map,List.getElem?_range,hi₁,hi₀] using sound,?_⟩
  intro k hk
  have hk₁ : k+1<m := by omega
  have hk₀ : k<m := by omega
  have hp := prior k hk
  simpa [List.getElem?_map,List.getElem?_range,hk₁,hk₀] using hp

theorem last_value {l : List Nat} {f : Nat → Nat}
    (h : l=(List.range l.length).map f) (hn : l≠[]) :
    l.getLast?.getD 0 = f (l.length-1) := by
  have pos : 0<l.length := List.length_pos_iff.mpr hn
  have e : l.getLast? = l[l.length-1]? := by
    simp [List.getLast?_eq_getElem?]
  rw [e]
  have eq := congrArg (fun xs : List Nat => xs[l.length-1]?) h
  rw [eq]
  simp [show l.length-1<l.length from by omega]

/-- A descending run cannot last (n+1) positions in the finite tail. -/
theorem first_block {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    (D : BlockCopy A blt lt) (f : Nat → Nat)
    (pass : ∀ i, i<D.n → lt (f (i+1)) (f i)) :
    ∃ b, D.block (f D.n)=some b := by
  by_cases h : D.block (f D.n)=none
  · have invariant : ∀ k, k ≤ D.n →
        D.block (f (D.n-k))=none ∧ D.coord (f D.n)+k ≤ D.coord (f (D.n-k)) := by
      intro k
      induction k with
      | zero => intro _; simpa using h
      | succ k ih =>
        intro hk
        have prev := ih (by omega)
        have edge := pass (D.n-(k+1)) (by omega)
        have e : D.n-(k+1)+1=D.n-k := by omega
        rw [e] at edge
        have tail : D.block (f (D.n-(k+1)))=none := by
          cases h' : D.block (f (D.n-(k+1))) with
          | none => rfl
          | some b =>
            obtain ⟨a,ha,_⟩ := D.descBlock _ _ b edge h'
            rw [prev.1] at ha
            cases ha
        have de := D.descTail _ _ edge tail prev.1
        exact ⟨tail,by omega⟩
    have endp := invariant D.n (by omega)
    have bound := D.tailBound _ endp.1
    omega
  · cases e : D.block (f D.n) with
    | none => contradiction
    | some b => exact ⟨b,rfl⟩

/-- A full block probe must end in a strictly lower block, provided every
edge read was genuinely descending. -/
theorem next_block {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    (D : BlockCopy A blt lt) (tr : ∀ a b c, blt a b → blt b c → blt a c)
    (f : Nat → Nat) (i : Nat) (b : A) (hb : D.block (f i)=some b)
    (pass : ∀ j, j<D.coord (f i)+1 → lt (f (i+j+1)) (f (i+j))) :
    ∃ a, D.block (f (i+(D.coord (f i)+1)))=some a ∧ blt a b := by
  have invariant : ∀ j, j≤D.coord (f i)+1 →
      ∃ a, D.block (f (i+j))=some a ∧
        (blt a b ∨ a=b ∧ D.coord (f (i+j))+j ≤ D.coord (f i)) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨b,by simpa using hb,Or.inr ⟨rfl,by simp⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨a,ha,side⟩ := ih (by omega)
      obtain ⟨c,hc,edge⟩ := D.descBlock _ _ a (pass j (by omega)) ha
      refine ⟨c,by simpa [Nat.add_assoc] using hc,?_⟩
      rcases side with ab | ⟨rfl,bound⟩
      · rcases edge with ca | ⟨rfl,_⟩
        · exact Or.inl (tr _ _ _ ca ab)
        · exact Or.inl ab
      · rcases edge with cb | ⟨rfl,small⟩
        · exact Or.inl cb
        · refine Or.inr ⟨rfl,?_⟩
          have e : i+(j+1)=i+j+1 := by omega
          rw [e]
          omega
  obtain ⟨a,ha,side⟩ := invariant (D.coord (f i)+1) (by omega)
  refine ⟨a,ha,?_⟩
  rcases side with h | ⟨_,impossible⟩
  · exact h
  · omega
/-- Every reached nonempty transcript is a contiguous prefix. A
nonterminal first round must end in a block below top; a further
nonterminal round must move to a strictly smaller block. -/
theorem step_block {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c)
    (f : Nat → Nat) (t : (problem lt).Transcript) (q : Batch)
    (reach : (problem lt).Reachable (strategy D) f t)
    (req : strategy D t=.request q)
    (nofail : firstFail lt (gather lt (t++[(q,q.val.map f)]))=none) :
    ∃ a, D.block ((gather lt (t++[(q,q.val.map f)])).getLast?.getD 0)=some a ∧
       blt a D.top ∧
       ∀ b, gather lt t ≠ [] →
           D.block ((gather lt t).getLast?.getD 0)=some b → blt a b := by
  let u := t++[(q,q.val.map f)]
  have hreach : (problem lt).Reachable (strategy D) f u := .query reach req
  have gu := gather_reachable D f u hreach
  have gt := gather_reachable D f t reach
  have nonempty : gather lt u ≠ [] := by
    rw [show gather lt u = gather lt t ++ q.val.map f from gather_append _ _ _]
    simp [q.property]
  have last := last_value gu nonempty
  have pass := firstFail_none f (gather lt u).length (by rwa [← gu])
  rcases request_shape D t req with ⟨zero,qe⟩ | ⟨nonzero,_,qe⟩
  · have len : (gather lt u).length=D.n+1 := by
      dsimp [u]
      rw [gather_append,zero,qe]
      simp [batch]
    obtain ⟨a,ha⟩ := first_block D f (by intro i hi; apply pass; omega)
    refine ⟨a,?_,D.belowTop _ _ ha,?_⟩
    · rw [last]
      simpa only [len,Nat.add_sub_cancel] using ha
    · intro b h
      contradiction
  · have len : (gather lt u).length=(gather lt t).length+
        (D.coord ((gather lt t).getLast?.getD 0)+1) := by
      dsimp [u]
      rw [gather_append,qe]
      simp [batch]
    have oldLast := last_value gt nonzero
    have oldpos : 0<(gather lt t).length := List.length_pos_iff.mpr nonzero
    -- The predecessor invariant is passed below; the actual lower-block
    -- implication is useful even without assuming a particular block.
    cases hb : D.block ((gather lt t).getLast?.getD 0) with
    | some b =>
      have hb' : D.block (f ((gather lt t).length-1))=some b := by rwa [oldLast] at hb
      obtain ⟨a,ha,ab⟩ := next_block D tr f ((gather lt t).length-1) b hb'
        (by intro j hj; apply pass; rw [oldLast] at len; omega)
      have addr : (gather lt u).length-1 =
          (gather lt t).length-1 + (D.coord (f ((gather lt t).length-1))+1) := by
        rw [oldLast] at len
        omega
      refine ⟨a,by rw [last,addr]; exact ha,D.belowTop _ _ ha,?_⟩
      intro c _ hc
      have e : b=c := Option.some.inj hc
      simpa [← e] using ab
    | none =>
      -- A descending prefix of at least n+1 elements cannot finish in the tail.
      have initialLength : ∀ v, (problem lt).Reachable (strategy D) f v →
          v=[] ∨ D.n+1 ≤ (gather lt v).length := by
        intro v hv
        induction hv with
        | initial => exact Or.inl rfl
        | @query v q hr hq ih =>
          right
          rw [gather_append]
          simp only [List.length_append,List.length_map]
          rcases ih with e | h
          · subst v
            have eqq : q=batch 0 D.n := (ReadingProblem.Action.request.inj hq).symm
            rw [eqq]
            simp [batch,gather]
          · omega
      have minLen : D.n+1 ≤ (gather lt t).length := by
        rcases initialLength t reach with e | h
        · subst t; exact False.elim (nonzero rfl)
        · exact h
      have oldpass := firstFail_none f (gather lt t).length
        (by rw [← gt]; exact (request_shape D t req).resolve_left (by simp [nonzero]) |>.2.1)
      obtain ⟨a,ha⟩ := first_block D f (by intro i hi; apply oldpass; omega)
      have persist : ∀ j, j≤(gather lt t).length-1-D.n →
          ∃ a, D.block (f (D.n+j))=some a := by
        intro j
        induction j with
        | zero => intro _; exact ⟨a,by simpa using ha⟩
        | succ j ih =>
          intro hj
          obtain ⟨c,hc⟩ := ih (by omega)
          obtain ⟨d,hd,_⟩ := D.descBlock _ _ c (oldpass (D.n+j) (by omega)) hc
          exact ⟨d,by simpa [Nat.add_assoc] using hd⟩
      obtain ⟨z,hz⟩ := persist ((gather lt t).length-1-D.n) (by omega)
      have addrs : D.n+((gather lt t).length-1-D.n)=(gather lt t).length-1 := by omega
      rw [addrs,← oldLast,hb] at hz
      cases hz

/-- Every reached request from a nonempty transcript has a block
coordinate. Its proof uses the previous actual nonterminal round. -/
theorem live_block {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c)
    (f : Nat → Nat) (t : (problem lt).Transcript)
    (h : (problem lt).Reachable (strategy D) f t)
    (nonempty : gather lt t≠[]) (nofail : firstFail lt (gather lt t)=none) :
    ∃ b, D.block ((gather lt t).getLast?.getD 0)=some b ∧ blt b D.top := by
  cases h with
  | initial => exact False.elim (nonempty rfl)
  | @query t q ht hq =>
    obtain ⟨a,ha,atop,_⟩ := step_block D tr f t q ht hq nofail
    exact ⟨a,ha,atop⟩

theorem request_at_live {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt) (t : (problem lt).Transcript)
    (h : firstFail lt (gather lt t)=none) : ∃ q, strategy D t=.request q := by
  by_cases e : gather lt t=[]
  · exact ⟨batch 0 D.n,by simp [strategy,e]⟩
  · exact ⟨batch (gather lt t).length (D.coord ((gather lt t).getLast?.getD 0)),by simp [strategy,e,h]⟩

theorem answer_at_fail {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt) (t : (problem lt).Transcript) {i : Nat}
    (h : firstFail lt (gather lt t)=some i) : strategy D t=.answer i := by
  have ne : gather lt t≠[] := by
    intro e; simp [firstFail,e] at h
  simp [strategy,ne,h]

/-- Total correctness; finite block descent bounds the number of probes,
while the prefix invariant establishes first-failure output. -/
theorem correct {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt) (wf : WellFounded blt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c) :
    (problem lt).Correct (strategy D) := by
  intro f
  constructor
  · have stop : ∀ b, ∀ t : (problem lt).Transcript,
        (problem lt).Reachable (strategy D) f t →
        gather lt t≠[] → firstFail lt (gather lt t)=none →
        D.block ((gather lt t).getLast?.getD 0)=some b →
        ∃ u i, (problem lt).Reachable (strategy D) f u ∧ strategy D u=.answer i := by
      intro b
      induction b using wf.induction with
      | h b ih =>
        intro t ht nonempty nofail hb
        obtain ⟨q,hq⟩ := request_at_live D t nofail
        let u := t++[(q,q.val.map f)]
        have hu : (problem lt).Reachable (strategy D) f u := .query ht hq
        have un : gather lt u≠[] := by dsimp [u]; rw [gather_append]; simp [q.property]
        cases hf : firstFail lt (gather lt u) with
        | some i => exact ⟨u,i,hu,answer_at_fail D u hf⟩
        | none =>
          obtain ⟨a,ha,_,below⟩ := step_block D tr f t q ht hq hf
          exact ih a (below b nonempty hb) u hu un hf ha
    let q := batch 0 D.n
    let t : (problem lt).Transcript := [(q,q.val.map f)]
    have hq : strategy D []=.request q := by rfl
    have ht : (problem lt).Reachable (strategy D) f t := .query .initial hq
    have nonempty : gather lt t≠[] := by simp [t,gather,q,batch]
    cases hf : firstFail lt (gather lt t) with
    | some i => exact ⟨t,i,ht,answer_at_fail D t hf⟩
    | none =>
      obtain ⟨b,hb,_⟩ := live_block D tr f t ht nonempty hf
      exact stop b t ht nonempty hf hb
  · intro t i ht ha
    have neq : gather lt t≠[] := by
      intro e
      simp [strategy,e] at ha
    have hf : firstFail lt (gather lt t)=some i := by
      cases h : firstFail lt (gather lt t) with
      | none => simp [strategy,neq,h] at ha
      | some j => simpa [strategy,neq,h] using ha
    have g := gather_reachable D f t ht
    rw [g] at hf
    exact (firstFail_some f _ i hf).1

theorem first_output {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt) (f : Nat → Nat)
    (t : (problem lt).Transcript) (i : Nat)
    (ht : (problem lt).Reachable (strategy D) f t)
    (ha : strategy D t=.answer i) :
    ¬ lt (f (i+1)) (f i) ∧ ∀ j, j<i → lt (f (j+1)) (f j) := by
  have neq : gather lt t≠[] := by intro e; simp [strategy,e] at ha
  have hf : firstFail lt (gather lt t)=some i := by
    cases h : firstFail lt (gather lt t) with
    | none => simp [strategy,neq,h] at ha
    | some j => simpa [strategy,neq,h] using ha
  rw [gather_reachable D f t ht] at hf
  exact firstFail_some f _ i hf

theorem terminal_upper {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt) {Rank : Type v}
    {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {rank : (problem lt).Transcript → Rank}
    (R : Capability.Calibration.RankRecursion ((problem lt).step (strategy D)) le succ rank)
    (zero : Rank) (t : (problem lt).Transcript) {i : Nat}
    (h : strategy D t=.answer i) : le (rank t) zero := by
  apply (R.exact _ _).mpr
  rintro u ⟨f,q,ht,hq,he⟩
  rw [h] at hq
  cases hq

/-- Actual batched strategy rank upper bound at any reached transcript,
then at launch. The independent upper-cut equations characterize
(L(b)=1+\operatorname{position}(b)). -/
theorem rank_upper {A : Type} {blt : A → A → Prop} {lt : Nat → Nat → Prop}
    [DecidableRel lt] (D : BlockCopy A blt lt) (wf : WellFounded blt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c) {Rank : Type v}
    (le : Rank → Rank → Prop) (succ : Rank → Rank) (zero : Rank)
    (rank : (problem lt).Transcript → Rank)
    (R : Capability.Calibration.RankRecursion ((problem lt).step (strategy D)) le succ rank)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (L : A → Rank)
    (eq : ∀ b upper, le (L b) upper ↔
      le (succ zero) upper ∧ ∀ a, blt a b → le (succ (L a)) upper) :
    le (rank []) (L D.top) := by
  have remain : ∀ b, ∀ t : (problem lt).Transcript,
      ∀ f, (problem lt).Reachable (strategy D) f t →
      gather lt t≠[] → D.block ((gather lt t).getLast?.getD 0)=some b →
      le (rank t) (L b) := by
    intro b
    induction b using wf.induction with
    | h b ih =>
      intro t f ht ne hb
      apply (R.exact t (L b)).mpr
      rintro u ⟨o,q,hr,hq,rfl⟩
      let u := t++[(q,q.val.map o)]
      have un : gather lt u≠[] := by dsimp [u]; rw [gather_append]; simp [q.property]
      have hu : (problem lt).Reachable (strategy D) o u := .query hr hq
      have cut := (eq b (L b)).mp (refl _)
      cases hf : firstFail lt (gather lt u) with
      | some i =>
        exact trans _ _ _ (mono _ _ (terminal_upper D R zero u (answer_at_fail D u hf))) cut.1
      | none =>
        obtain ⟨a,ha,_,lower⟩ := step_block D tr o t q hr hq hf
        have ab := lower b ne hb
        exact trans _ _ _ (mono _ _ (ih a ab u o hu un ha)) (cut.2 a ab)
  apply (R.exact [] (L D.top)).mpr
  rintro u ⟨o,q,hr,hq,rfl⟩
  let u : (problem lt).Transcript := []++[(q,q.val.map o)]
  have hu : (problem lt).Reachable (strategy D) o u := .query hr hq
  have un : gather lt u≠[] := by simp [u,gather,q.property]
  have cut := (eq D.top (L D.top)).mp (refl _)
  cases hf : firstFail lt (gather lt u) with
  | some i => exact trans _ _ _ (mono _ _ (terminal_upper D R zero u (answer_at_fail D u hf))) cut.1
  | none =>
    obtain ⟨a,ha,atop,_⟩ := step_block D tr o [] q hr hq hf
    exact trans _ _ _ (mono _ _ (remain a u o hu un ha)) (cut.2 a atop)

#print axioms first_output
#print axioms rank_upper
#print axioms step_block
#print axioms correct
end OrdinalAnalysis.BatchedUpper
