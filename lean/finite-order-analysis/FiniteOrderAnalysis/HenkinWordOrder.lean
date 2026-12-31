import FiniteOrderAnalysis.HenkinOrderProduct
import FiniteOrderAnalysis.Internal.ApertureDiagramLex
import FiniteOrderAnalysis.Internal.ApertureDiagramCodeLink

set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

/-- State is (unprocessed word, count). On empty word it freezes. -/
def lengthStep : PR 1 :=
  let z : PR 1 := .proj 0
  let w := Aperture.Code.one Aperture.Code.first z
  let c := Aperture.Code.one Aperture.Code.second z
  Aperture.Code.chooseZero w z
    (Aperture.Code.pair (Aperture.Code.tl w) (Aperture.Code.inc c))

def lengthCode : PR 1 :=
  let w : PR 1 := .proj 0
  Aperture.Code.one Aperture.Code.second
    (Aperture.Code.two (Aperture.Code.iterate lengthStep) w (Aperture.Code.pair w .zero))

def length (w : Q B) := one lengthCode w

theorem lengthValue (w : Q B) :
    length w=Numerics.second (loop lengthStep w (encode w 0)) := by
  unfold length lengthCode Numerics.second loop one
  simp only [evOne,evTwo,evPair,evProj,slot0,evZero]
  rfl

theorem lengthStepAt (w c : Q B) :
    one lengthStep (encode w c) =
      if w=0 then encode w c else encode (tail w) (S c) := by
  unfold lengthStep one
  simp only [choose,evOne,evProj,slot0,viewF,viewS,evPair,evTl,evInc,
    first_pair,second_pair]

theorem lengthZero (B : Base) : length (0 : Q B)=0 := by
  rw [lengthValue,loop_zero,second_pair]

theorem lengthInvariant :
    ∀ w c t : Q B, w≤t →
      loop lengthStep t (encode w c)=encode 0 (length w+c) := by
  let P (w : Q B) := ∀ c t : Q B, w≤t →
      loop lengthStep t (encode w c)=encode 0 (length w+c)
  have vis : Predicate B P := by
    apply allQ
    apply allQ
    have w := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B base))
    have c := Term.old (s:=.nat) (Term.here B (ext .nat base))
    have t := Term.here B (ext .nat (ext .nat base))
    have h := ((root.next .nat).next .nat).next .nat
    exact Form.arr (seenLe w t)
      (same (Term.loop lengthStep t (w.encode c))
        ((Term.fixed h 0).encode ((Term.one lengthCode w).add c)))
  apply wordInd vis
  · intro c t _
    rw [lengthZero,zero_add]
    exact frozen (by simp [lengthStepAt]) t
  · intro i w ih c t lt
    have hl : w<push i w := tail_lt _ _
    have l : w≤push i w := lt_le hl
    have step : one lengthStep (encode (push i w) c)=encode w (S c) := by
      simp [lengthStepAt]
    have eqLen : length (push i w)=S (length w) := by
      rw [lengthValue]
      unfold Numerics.push
      rw [loopStep]
      change Numerics.second (loop lengthStep (encode i w) (one lengthStep (encode (push i w) 0)))=_
      rw [lengthStepAt,ite_eq_right (push_ne _ _),tail_push,ih (S 0) _ (second_le _ _),
        second_pair,add_s,add_zero]
    obtain ⟨k,kt⟩ := (split t).resolve_left (fun h=>no_lt_zero w (by
      rw [h] at lt
      exact show w<0 from le_trans hl lt))
    rw [kt,loopStep,step,ih (S c) k (le_trans (second_le _ _) (s_cancel (kt ▸ lt)))]
    rw [eqLen,add_s,s_add]

theorem lengthPush (i w : Q B) : length (Numerics.push i w)=S (length w) := by
  rw [lengthValue]
  unfold Numerics.push
  rw [loopStep]
  change Numerics.second (loop lengthStep (encode i w) (one lengthStep (encode (Numerics.push i w) 0)))=_
  rw [lengthStepAt,ite_eq_right (push_ne _ _),tail_push,lengthInvariant w (S 0) _ (second_le _ _),
    second_pair,add_s,add_zero]

theorem lengthZeroIff (w : Q B) : length w=0 ↔ w=0 := by
  constructor
  · intro h
    rcases word w with eq|⟨i,v,rfl⟩
    · exact eq
    · rw [lengthPush] at h
      exact (S_ne_zero _ h).elim
  · rintro rfl
    exact lengthZero B

def headCode : PR 1 := Aperture.Code.hd (.proj 0)
def tailCode : PR 1 := Aperture.Code.tl (.proj 0)

theorem headCodeAt (x : Q B) : one headCode x=head x := by
  unfold headCode one
  rw [evHd,evProj,slot0]
theorem tailCodeAt (x : Q B) : one tailCode x=tail x := by
  unfold tailCode one
  rw [evTl,evProj,slot0]

/-- Internal stabilization by a least attained numeric projection;
all intermediate steps occur in one model graph and the induction
ranges over every internal time, not only standard time. -/
theorem stabilize (G : Nat) (hG : SingleV B G) (p : PR 1)
    (hstep : ∀ i x y, VGraph B G i x → VGraph B G (S i) y → one p y ≤ one p x) :
    ∃ (i a : Q B), ∀ j x, VGraph B G (i+j) x → one p x=a := by
  obtain ⟨x,hx⟩ := hG.1 0
  obtain ⟨a,⟨i,t,ht,_,he⟩,least⟩ := leastQ
    (unaryPredicate (projectedVisible G (trueVisible B) p))
    (show ∃ a, projected B G (fun _=>True) p a from ⟨one p x,0,x,hx,trivial,rfl⟩)
  refine ⟨i,a,?_⟩
  let P (j : Q B) := ∀ x, VGraph B G (i+j) x → one p x=a
  have vis : Predicate B P := by
    apply allQ
    have h := (root.next .nat).next .nat
    have j := Term.old (s:=.nat) (Term.here B base)
    have x := Term.here B (ext .nat base)
    exact Form.arr (graphSeen (h .real G) ((Term.fixed h i).add j) x)
      (same (Term.one p x) (Term.fixed h a))
  apply inductionQ vis
  · intro x h
    rw [add_zero] at h
    rw [hG.2 _ _ _ h ht,he]
  · intro j ih y hy
    obtain ⟨x,hx⟩ := hG.1 (i+j)
    rw [add_s] at hy
    have h := hstep (i+j) x y hx hy
    rw [ih _ hx] at h
    rcases Numerics.trichotomy (one p y) a with lt|eq|gt
    · exact (least _ lt ⟨S (i+j),y,hy,trivial,rfl⟩).elim
    · exact eq
    · exact (Numerics.not_lt h gt).elim

/-- Actual shifted graph with a PR value transformation. -/
theorem suffixGraph (G : Nat) (hG : SingleV B G) (i : Q B) (p : PR 1) :
    ∃ H, SingleV B H ∧ ∀ j y, VGraph B H j y ↔
      ∃ x, VGraph B G (i+j) x ∧ one p x=y := by
  let R (j y : Q B) := ∃ x, VGraph B G (i+j) x ∧ one p x=y
  have vis : BinaryVisible B R := by
    intro Y a j y h u v
    apply someQ
    have h' := h.next .nat
    exact Form.conj (graphSeen (h' .real G) ((Term.fixed h' i).add (Term.old (s:=.nat) u))
      (Term.here B a)) (same (Term.one p (Term.here B a)) (Term.old (s:=.nat) v))
  obtain ⟨H,e⟩ := buildGraph (B:=B) (R:=R) vis
  refine ⟨H,⟨?_,?_⟩,e⟩
  · intro j
    obtain ⟨x,hx⟩ := hG.1 (i+j)
    exact ⟨one p x,(e _ _).mpr ⟨x,hx,rfl⟩⟩
  · intro j x y hx hy
    obtain ⟨a,ha,ea⟩ := (e _ _).mp hx
    obtain ⟨b,hb,eb⟩ := (e _ _).mp hy
    exact ea.symm.trans ((congrArg (one p) (hG.2 _ _ _ ha hb)).trans eb)

/-- Equal-length lexicographic descending graph. -/
def FixedChain (B : Base) (G : Nat) (n : Q B) :=
  SingleV B G ∧ (∀ i x, VGraph B G i x → length x=n) ∧
    ∀ i x y, VGraph B G i x → VGraph B G (S i) y → lex y x

theorem fixedSeen {Y : Type} {a : Y→Assign.Map} (h : Rich a)
    {G : Y→Nat} {n : Y→Q B} (g : Atom a .real G) (v : Term a n) :
    Form B.table a (fun y=>FixedChain B (G y) (n y)) := by
  refine Form.conj (singleSeen g) (Form.conj ?_ ?_)
  · apply allQ
    apply allQ
    have i := Term.old (s:=.nat) (Term.here B a)
    have x := Term.here B (ext .nat a)
    exact Form.arr (graphSeen g.old.old i x)
      (same (Term.one lengthCode x) (Term.old (s:=.nat) (Term.old (s:=.nat) v)))
  · apply allQ
    apply allQ
    apply allQ
    have i := Term.old (s:=.nat) (Term.old (s:=.nat) (Term.here B a))
    have x := Term.old (s:=.nat) (Term.here B (ext .nat a))
    have y := Term.here B (ext .nat (ext .nat a))
    exact Form.arr (graphSeen g.old.old.old i x)
      (Form.arr (graphSeen g.old.old.old (Term.next i) y)
        (seenLex (((h.next _).next _).next _) y x))

theorem lexHead {x y : Q B} (hx : x≠0) (hy : y≠0) (h : lex y x) :
    head y < head x ∨ head y=head x ∧ lex (tail y) (tail x) := by
  rcases word x with z|⟨i,v,rfl⟩
  · exact (hx z).elim
  rcases word y with z|⟨j,w,rfl⟩
  · exact (hy z).elim
  rw [lex_push] at h
  by_cases e : j=i
  · exact Or.inr ⟨by simp [e],by simpa [e] using h⟩
  · exact Or.inl (by simpa [e] using h)

theorem fixedNoChain (B : Base) : ∀ n, ∀ G, FixedChain B G n → False := by
  apply inductionQ
  · refine Form.every (s:=.real) (a:=ext .nat base)
      (F:=fun G y=>FixedChain B G (lit B y.1) → False) B.enough ?_
    exact (fixedSeen ((root.next _).next _) (.fresh _ _) (Term.old (s:=.real) (Term.here B base))).neg
  · intro G h
    obtain ⟨x,hx⟩ := h.1.1 0
    obtain ⟨y,hy⟩ := h.1.1 (S 0)
    have eq := (lengthZeroIff y).mp (h.2.1 _ _ hy)
    exact lex_zero _ (eq ▸ h.2.2 _ _ _ hx hy)
  · intro n ih G h
    have nz : ∀ i x, VGraph B G i x → x≠0 := by
      intro i x hx eq
      have l := h.2.1 _ _ hx
      rw [eq,lengthZero] at l
      exact (S_ne_zero _ l.symm)
    obtain ⟨i,a,stable⟩ := stabilize G h.1 headCode (by
      intro i x y hx hy
      rw [headCodeAt,headCodeAt]
      rcases lexHead (nz i x hx) (nz (S i) y hy) (h.2.2 _ _ _ hx hy) with lt|eq
      · exact lt_le lt
      · rw [eq.1]; exact le_refl _)
    obtain ⟨H,single,e⟩ := suffixGraph G h.1 i tailCode
    apply ih H
    refine ⟨single,?_,?_⟩
    · intro j y hy
      obtain ⟨x,hx,eq⟩ := (e _ _).mp hy
      rw [tailCodeAt] at eq
      rcases word x with z|⟨b,v,rfl⟩
      · exact (nz (i+j) x hx z).elim
      · have l := h.2.1 _ _ hx
        rw [lengthPush,S_inj] at l
        simpa [←eq] using l
    · intro j y z hy hz
      obtain ⟨x,hx,eqx⟩ := (e _ _).mp hy
      obtain ⟨w,hw,eqw⟩ := (e _ _).mp hz
      rw [tailCodeAt] at eqx eqw
      have h1 := stable j x hx
      have h2 := stable (S j) w hw
      rw [headCodeAt] at h1 h2
      rw [add_s] at hw
      rcases lexHead (nz _ _ hx) (nz _ _ hw) (h.2.2 _ _ _ hx hw) with lt|eq
      · rw [h1,h2] at lt
        exact (irreflexive a lt).elim
      · exact eqx ▸ eqw ▸ eq.2

/-- First compare length (ordinary numerical order), then the existing
literal word comparator on equal-length words. -/
def wordOrderCode : PR 2 :=
  let y : PR 2 := Aperture.Code.one lengthCode (.proj 0)
  let x : PR 2 := Aperture.Code.one lengthCode (.proj 1)
  Aperture.Code.eqIf y x Aperture.Code.compareWords
    (Aperture.Code.ltIf y x (Aperture.Code.inc .zero) .zero)

theorem wordOrderAt (y x : Q B) :
    two wordOrderCode y x=S 0 ↔
      length y<length x ∨ length y=length x ∧ lex y x := by
  unfold wordOrderCode two
  simp only [eqIf,ltIf,evInc,evOne,evProj,slot0,slot1,evZero]
  change (if length y=length x then two Aperture.Code.compareWords y x
    else if length y<length x then S 0 else 0) = S 0 ↔ _
  by_cases eq : length y=length x
  · simp [eq,irreflexive,lex]
  · by_cases lt : length y<length x <;> simp [eq,lt,Ne.symm (S_ne_zero (0 : Q B))]

theorem wordOrderTerminates (B : Base) : Terminates B.table wordOrderCode := by
  apply Classical.byContradiction
  intro no
  obtain ⟨G,h⟩ := chain.mp no
  have single := (singleV_iff (B:=B) G).mpr h.1
  have steps : ∀ i x y, VGraph B G i x → VGraph B G (S i) y →
      length y<length x ∨ length y=length x ∧ lex y x := by
    intro i x y hx hy
    apply (wordOrderAt y x).mp
    have a := (graphRaw G i x).mp hx
    have b : B.table.truth (record G (raw i).succ (raw y)) := (graphLit G (raw i).succ (raw y)).mp
      (by simpa only [lit_next,lit_raw] using hy)
    simpa only [lit_raw] using (relation_iff B _ _ _).mp (h.2 _ _ _ a b)
  obtain ⟨i,n,stable⟩ := stabilize G single lengthCode (by
    intro i x y hx hy
    change length y≤length x
    rcases steps i x y hx hy with lt|eq
    · exact lt_le lt
    · rw [eq.1]; exact le_refl _)
  obtain ⟨H,hH,e⟩ := suffixGraph G single i (.proj 0)
  apply fixedNoChain B n H
  refine ⟨hH,?_,?_⟩
  · intro j y hy
    obtain ⟨x,hx,eq⟩ := (e _ _).mp hy
    simp only [evProj1] at eq
    subst y
    exact stable _ _ hx
  · intro j x y hx hy
    obtain ⟨u,hu,ex⟩ := (e _ _).mp hx
    obtain ⟨v,hv,ey⟩ := (e _ _).mp hy
    simp only [evProj1] at ex ey
    subst x
    subst y
    have h1 := stable j u hu
    have h2 := stable (S j) v hv
    rw [add_s] at hv
    rcases steps (i+j) u v hu hv with lt|eq
    · change length u=n at h1
      change length v=n at h2
      rw [h1,h2] at lt
      exact (irreflexive _ lt).elim
    · exact eq.2

theorem wordOrderStock {k : Nat} (hk : 2≤k) :
    ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula wordOrderCode)]⟩ :=
  (iffStock _ hk).mpr fun M=>wordOrderTerminates ⟨k,hk,M⟩

theorem stepHost (w c : Nat) :
    Aperture.Code.unary lengthStep (Aperture.Batch.encode w c) =
      if w=0 then Aperture.Batch.encode w c else
        Aperture.Batch.encode (Aperture.Batch.decode (w-1)).2 (c+1) := by
  unfold Aperture.Code.unary lengthStep
  simp only [Aperture.Code.runChoose,Aperture.Code.runOne,Aperture.Code.runFirst,
    Aperture.Code.runSecond,Aperture.Code.runPair,Aperture.Code.runTl,Aperture.Code.runInc]
  simp [PR.eval,cons,Aperture.Batch.decoded]

theorem packPositive (i : Nat) (w : List Nat) : Aperture.KB.pack (i::w)≠0 := by
  simp [Aperture.KB.pack]

theorem packLengthBound (w : List Nat) : w.length≤Aperture.KB.pack w := by
  induction w with
  | nil => simp [Aperture.KB.pack]
  | cons i w ih =>
    have h := Aperture.KB.small (Aperture.Batch.encode i (Aperture.KB.pack w))
    rw [Aperture.Batch.decoded] at h
    simp [Aperture.KB.pack]
    omega

theorem lengthLoopHost (w : List Nat) (c t : Nat) (h : w.length≤t) :
    Aperture.Code.loop (Aperture.Code.unary lengthStep) t (Aperture.Batch.encode (Aperture.KB.pack w) c)
      = Aperture.Batch.encode 0 (c+w.length) := by
  induction w generalizing c t with
  | nil =>
    have e : Aperture.Code.unary lengthStep (Aperture.Batch.encode 0 c)=Aperture.Batch.encode 0 c := by simp [stepHost]
    rw [Aperture.KB.pack,Aperture.Code.frozen e]
    simp
  | cons i w ih =>
    cases t with
    | zero => simp at h
    | succ t =>
      rw [Aperture.Code.loopStep,stepHost,ite_eq_right (packPositive _ _)]
      rw [Aperture.KB.pack,Nat.add_sub_cancel,Aperture.Batch.decoded,ih _ _ (by simpa using h)]
      congr 1
      simp
      omega

theorem lengthHostExact (w : List Nat) : Aperture.Code.unary lengthCode (Aperture.KB.pack w)=w.length := by
  unfold Aperture.Code.unary lengthCode
  simp only [Aperture.Code.runOne,Aperture.Code.runSecond,Aperture.Code.runTwo,Aperture.Code.runPair]
  change (Aperture.Batch.decode (test (Aperture.Code.iterate lengthStep)
    (Aperture.KB.pack w) (Aperture.Batch.encode (Aperture.KB.pack w) 0))).2=_
  rw [Aperture.Code.runIterate,lengthLoopHost _ _ _ (packLengthBound _),Aperture.Batch.decoded]
  simp

theorem wordOrderHostExact (y x : Nat) :
    test wordOrderCode y x =
      if (Aperture.KB.unpack y).length < (Aperture.KB.unpack x).length ∨
          (Aperture.KB.unpack y).length = (Aperture.KB.unpack x).length ∧
          Aperture.KB.before (Aperture.KB.unpack y) (Aperture.KB.unpack x)=true
      then 1 else 0 := by
  unfold test wordOrderCode
  simp only [Aperture.Code.runEq,Aperture.Code.runLt,Aperture.Code.runOne,Aperture.Code.runInc]
  change (if Aperture.Code.unary lengthCode y=Aperture.Code.unary lengthCode x then test Aperture.Code.compareWords y x
    else if Aperture.Code.unary lengthCode y<Aperture.Code.unary lengthCode x then 1 else 0)=_
  have ey : Aperture.Code.unary lengthCode y=(Aperture.KB.unpack y).length := by
    simpa only [Aperture.KB.pack_unpack] using lengthHostExact (Aperture.KB.unpack y)
  have ex : Aperture.Code.unary lengthCode x=(Aperture.KB.unpack x).length := by
    simpa only [Aperture.KB.pack_unpack] using lengthHostExact (Aperture.KB.unpack x)
  rw [ey,ex,Aperture.Code.compareExact]
  by_cases eq : (Aperture.KB.unpack y).length=(Aperture.KB.unpack x).length <;> simp [eq]

/-- Ordinary natural order is also literally certified in each finite
source theory; the least attained internal natural number is enough. -/
def natOrderCode : PR 2 :=
  Aperture.Code.ltIf (.proj 0) (.proj 1) (Aperture.Code.inc .zero) .zero

theorem natOrderAt (y x : Q B) :
    two natOrderCode y x = S 0 ↔ y<x := by
  unfold two natOrderCode
  simp only [ltIf,evProj,slot0,slot1,evInc,evZero]
  by_cases h : y<x <;> simp [h,Ne.symm (S_ne_zero (0 : Q B))]

theorem natOrderStock {k : Nat} (hk : 2≤k) :
    ∃ f : Pf, infer (Ctx.empty k) f=some ⟨[],[WO (formula natOrderCode)]⟩ := by
  apply (iffStock _ hk).mpr
  intro M
  let B : Base := ⟨k,hk,M⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨G,hG⟩ := chain.mp bad
  obtain ⟨a,i,x,hx,eq,min⟩ := minimum B G (.proj 0) hG.1
  obtain ⟨y,hy⟩ := hG.1.1 i.succ
  have step := (natOrderAt (B:=B) _ _).mp ((relation_iff B _ _ _).mp (hG.2 _ _ _ hx hy))
  simp only [evProj1] at eq
  apply min i.succ y hy
  simpa only [evProj1,←eq] using step

theorem natOrderExact (y x : Nat) : test natOrderCode y x= (if y<x then 1 else 0) := by
  unfold test natOrderCode
  simp only [Aperture.Code.runLt,Aperture.Code.runInc]
  rfl

#print axioms natOrderStock
#print axioms wordOrderHostExact
#print axioms wordOrderStock
#print axioms fixedNoChain
#print axioms lengthInvariant
end
end FiniteOrderAnalysis.HenkinWordOrder
