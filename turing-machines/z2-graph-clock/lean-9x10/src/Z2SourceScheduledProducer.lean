import Z2SourceScheduledWords
import Z2DonorSelectedWord
import Z2PackedFinal
import Z2CommittedFirst

namespace Z2SourceScheduledProducer
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorReach93Exact
open Z2CanonicalCut Z2PhysicalSelection Z2CommittedAddress Z2CommittedRoster
open Z2CommittedFirst Z2DonorLaterShape Z2DonorSelectedWord Z2DonorOriginAdapter
open Z2DonorCreditOrdinal Z2DonorSchedule93Exact Z2ExactPackedGrowth
open NearXRCommitted NearTrailingXR Z2LexicalBM4Shadow
open YesMetaZFC.BMS (ExpansionContext ValidArray)
open Z2DonorLastFence (retainedWord)
open Z2HeadingCount93Exact (window)
open Z2DonorPivotWord (payload)
theorem actualCoreScheduled {t : Int→Nat} {a : Nat→Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) {A : ValidArray}
    (C : ExpansionContext A) (same : C.lastIndex=i)
    (rep : Encodes A.raw (body t a)) :
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    let u := a (i-b+1)
    let pre := retainedWord t c d
    let z := Z2Prelude93DonorAdmission.donorTape t a i d
    ∃ (E' : Int) (v : Tape) (steps : Nat) (ws : List (List Nat)),
      (∀ x∈ws, Z2DonorSchedule93Exact.PlainBody x) ∧
      E'=c+(steps:Int)+1 ∧ Schedule c (p+1) d z E' v ∧ Lane v c E' ∧
      Z2DonorCommittedWord.ExactWord z (committed v c steps) (p+1) u c d E' (C.blockLength-1) ws ∧
      (∃ k, body t a i=pre++3::List.replicate k 2) ∧
      b=C.blockLength ∧ i-b=C.parentColumn ∧
      payload (window z (p+1) (u-(p+1)).toNat)=suppressFirst C.maximalRow (body t a C.parentColumn) := by
  dsimp only
  obtain ⟨last,be,pe,_,mask⟩ := exactSourceParameters g C same rep
  have e := Z2Prelude93DonorAdmission.exactEntry g
  have entry := Z2Prelude93DonorAdapter.adapt g.layout g.index g.above g.below e
  obtain ⟨E',v,steps,ws,plain,eof,run,lane,exactWord⟩ := Z2SourceScheduledWords.exactScheduledWord entry
  have b0 := Z2InitialHeading93Exact.actualInitialCount g e
  have pi := e.pivotIndex
  have balance : i-(i-((offsets t (a i) d).length))-1=C.blockLength-1 := by
    have bound := Nat.le_trans (offsetPrefix t (a i) d (a (i+1)) (Int.le_of_lt g.below))
      (g.layout.slots i g.index)
    rw [←be]
    omega
  rw [b0,balance] at exactWord
  exact ⟨E',v,steps,ws,plain,eof,run,lane,exactWord,last,be,pe,mask⟩


def ScheduledWordProduction : Prop :=
  ∀ {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (_g : NonWarmCut t a w i d)
    {v : YesMetaZFC.BMS.ValidArray} (ctx : YesMetaZFC.BMS.ExpansionContext v)
    (_len : ctx.lastIndex=i) (_rep : Encodes v.raw (body t a)),
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    ∃ (E' : Int) (next : Tape) (n : Nat) (aa : Nat → Int) (pre : List Nat),
      E'=c+(n:Int)+1 ∧
      Schedule c (p+1) d (Z2Prelude93DonorAdmission.donorTape t a i d) E' next ∧ Lane next c E' ∧
      aa (expand v.raw 1).length=E' ∧ Canonical (committed next c n) aa (expand v.raw 1).length ∧
      WordPlan ctx (body t a) (body (committed next c n) aa) pre


private theorem clipPlain (m : Nat) {w : List Nat} (ok : PlainBody w) :
    PlainBody (Z2DonorMaskWord.clip m w) := by
  induction w generalizing m with
  | nil => exact ok
  | cons a w ih =>
    have r : PlainBody w := fun x hx => ok x (List.mem_cons_of_mem a hx)
    by_cases e : a=3 ∧ 0 < m
    · simpa [Z2DonorMaskWord.clip,e] using ih (m-1) r
    · simp only [Z2DonorMaskWord.clip,e,if_false]
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ok _ (by simp)
      · exact ih m r x hx

private theorem oldPlain {t : Int→Nat} {a : Nat→Int} {w : Nat}
    (g : Canonical t a w) (j : Nat) (jw : j < w) : PlainBody (body t a j) := by
  intro x hx
  obtain ⟨z,l,u,eq⟩ := bodyMember.mp hx
  rw [←eq]
  exact g.body j jw z l u

private theorem oldStart {t : Int→Nat} {a : Nat→Int} {w : Nat}
    (g : Canonical t a w) (j : Nat) (pos : 0 < j) (jw : j < w) :
    ∃ tail, body t a j=2::tail := by
  obtain ⟨lt,x⟩ := g.firstX j pos jw
  let n := (a (j+1)-(a j+1)).toNat
  have ne : 0 < n := by dsimp [n]; omega
  obtain ⟨k,ek⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  change ∃ tail, (List.range n).map (fun r : Nat=>t (a j+1+r))=2::tail
  rw [ek]
  refine ⟨((List.range (k+1)).map (fun r : Nat => t (a j+1+r))).tail,?_⟩
  have h0 : 0 < ((List.range (k+1)).map (fun r : Nat => t (a j+1+r))).length := by simp
  cases e : ((List.range (k+1)).map (fun r : Nat => t (a j+1+r))) with
  | nil => simp [e] at h0
  | cons v vs =>
    have h : (((List.range (k+1)).map (fun r : Nat => t (a j+1+r))))[0]?=some 2 := by
      rw [List.getElem?_eq_getElem h0,List.getElem_map,List.getElem_range]
      simpa using x
    simp [e] at h
    simp [h]

theorem producer : ScheduledWordProduction := by
  intro t a w i d g A ctx same rep
  dsimp only
  let b := (offsets t (a i) d).length
  let p := i-b
  let pre := Z2DonorLastFence.retainedWord t (a i) d
  let q := Z2Prelude93DonorAdmission.donorTape t a i d
  let m := ctx.maximalRow
  let P := Z2DonorMaskWord.clip m (body t a p)
  obtain ⟨U,v,steps,ws,plain,edge,run,lane,ex,oldLast,be,pe,mask⟩ := actualCoreScheduled g ctx same rep
  let z := committed v (a i) steps
  have pLt : p < i := by dsimp [p]; rw [pe,←same]; exact ctx.parentColumn_lt_lastIndex
  have bpos : 0 < b := by dsimp [p] at pLt; omega
  have bi : b≤ i := Nat.le_trans (offsetPrefix t (a i) d (a (i+1)) (Int.le_of_lt g.below)) (g.layout.slots i g.index)
  have pb : p+b=i := by dsimp [p]; omega
  have E := Z2Prelude93DonorAdmission.exactEntry g
  have ⟨oldCount,idx⟩ := fromAdmission g.layout g.index E ex plain
  have wslen : ws.length=b-1 := by change ws.length=i-(p+1) at oldCount; omega
  have full : (expand A.raw 1).length=i+b := by
    have eq := ctx.length_expand 1
    change (A.expand 1).raw.length=ctx.parentColumn+2*ctx.blockLength at eq
    rw [LegacySeed.Raw.expandEq]
    change (A.expand 1).raw.length=i+b
    change p=ctx.parentColumn at pe
    change b=ctx.blockLength at be
    rw [←pe,←be] at eq
    omega
  have mask' : Z2DonorPivotWord.payload (Z2HeadingCount93Exact.window q (a p+1)
      (a (p+1)-(a p+1)).toNat)=P := by
    rw [mask]
    change p=ctx.parentColumn at pe
    simp [P,m,pe,clipEq]
  have ⟨preRead,preEnd,preOK,preCount⟩ := retainedRead g
  have pp : PlainBody P := clipPlain _ (oldPlain g.layout p (by have := g.index; omega))
  let S := d+(P.length:Int)
  let R := cloneRows (ctx.blockLength-1+1) 0 ws
  let aa := join a i S R
  have bc : ctx.blockLength-1+1=b := by change b=ctx.blockLength at be; omega
  have ⟨eof,head,first,rest⟩ := paidNewColumns ex preRead preEnd preOK pp mask' plain
  change aa (i+1+ws.length)=U at eof
  change z (aa i)=6 at head
  change interval z (aa i) (aa (i+1))=pre++P at first
  have allW : aa (expand A.raw 1).length=U := by rw [full,show i+b=i+1+ws.length by omega]; exact eof
  have keep : ∀ x, x < a i → z x=t x := Z2DonorRetained.retained g.layout g.index E ex plain
  have ac (k : Nat) (ki : k ≤ i) : aa k=a k := by simp [aa,join,ki]
  have retain (k : Nat) (ki : k < i) : body z aa k=body t a k := by
    unfold body
    rw [ac k (by omega),ac (k+1) (by omega)]
    apply List.map_congr_left
    intro l hl
    have lm := List.mem_range.mp hl
    exact keep _ (by
      have t : a (k+1) ≤ a i := by
        by_cases e : k+1=i
        · simp [e]
        · exact Int.le_of_lt (g.layout.order _ _ (by omega) (by have := g.index; omega))
      omega)
  have newer (l : Nat) (pos : 0 < l) (lb : l < b) :
      ∃ tail, PlainBody tail ∧ body t a (p+l)=2::tail ∧
        body z aa (i+l)=2::emit b (paint (l-1) tail) := by
    let j := l-1
    have jl : j < ws.length := by dsimp [j]; omega
    have jEq : j+1=l := by dsimp [j]; omega
    refine ⟨ws[j],plain _ (List.getElem_mem jl),?_,?_⟩
    · change original t a (p+l)=_
      have x := idx j jl
      change original t a (p+1+j)=_ at x
      rwa [show p+1+j=p+l by omega] at x
    · have x := (rest j jl).2
      change interval z (aa (i+1+j)) (aa (i+1+(j+1)))=2::emit (ctx.blockLength-1+1) (paint j ws[j]) at x
      rwa [bc,show i+1+j=i+l by omega,show i+1+(j+1)=i+l+1 by omega] at x
  refine ⟨U,v,steps,aa,pre,edge,run,lane,allW,?_,?_⟩
  · rw [full]
    have posLen : 2 ≤ i+b := by have := g.nonWarm; omega
    have startR : a i < S := by have := g.above; dsimp [S]; omega
    have Wlen : R.length=ws.length := cloneLen _ _ _
    have orderA : ∀ s t, s < t→t ≤ i+b→aa s < aa t := by
      intro s t st tw
      apply join_order (fun u v uv vi => g.layout.order u v uv (by have := g.index; omega)) startR s t st
      omega
    have preStarts : ∃ tail, pre=2::tail := by
      have cc : pre.count 2=b := preCount
      obtain ⟨oldTail,oldEq⟩ := oldStart g.layout i (by have := g.nonWarm; omega) g.index
      obtain ⟨k,oldP⟩ := oldLast
      change body t a i=pre++3::List.replicate k 2 at oldP
      cases e : pre with
      | nil => simp [e] at cc; omega
      | cons x xs =>
        rw [e,oldEq] at oldP
        exact ⟨xs,(List.cons.inj oldP).1.symm ▸ rfl⟩
    have firstEq : body z aa i=pre++P := first
    have oldSlot (k : Nat) (kw : k < w) : (body t a k).count 2≤ k := by
      rw [←Z2DonorCanonicalRows.slotCount]
      exact g.layout.slots k kw
    refine Z2DonorCanonicalRows.checkedRows (W:=body z aa) posLen
      (by rw [ac 0 (by omega),g.layout.root])
      (by rw [ac 1 (by have := g.nonWarm; omega),g.layout.first])
      orderA ?_ ?_ ?_ (by intros; rfl) ?_ ?_ ?_
    · intro k kw
      by_cases lt : k < i
      · rw [ac k (by omega)]
        change z (a k)=6
        rw [keep _ (g.layout.order k i lt (by have := g.index; omega))]
        exact g.layout.heading k (by have := g.index; omega)
      by_cases eq : k=i
      · subst k; exact head
      · let j := k-(i+1)
        have jlt : j < ws.length := by dsimp [j]; omega
        have v := (rest j jlt).1
        change z (aa (i+1+j))=6 at v
        rwa [show i+1+j=k by dsimp [j]; omega] at v
    · intro x hx
      rw [show aa (i+b)=U from (by rwa [full] at allW)] at hx
      exact ex.blank x hx
    · intro x hx
      have v := g.layout.order 0 i (by have := g.nonWarm; omega) (by have := g.index; omega)
      rw [g.layout.root] at v
      change z x=0
      rw [keep x (by omega)]
      exact g.layout.farLeft x hx
    · intro k kp kw
      by_cases h : k < i
      · rw [retain k h]
        exact oldStart g.layout k kp (by have := g.index; omega)
      by_cases e : k=i
      · subst k
        obtain ⟨tail,te⟩ := preStarts
        rw [firstEq,te]
        exact ⟨tail++P,rfl⟩
      · obtain ⟨tail,_,_,xe⟩ := newer (k-i) (by omega) (by omega)
        rw [show i+(k-i)=k by omega] at xe
        exact ⟨_,xe⟩
    · intro k kw
      by_cases h : k < i
      · rw [retain k h]
        exact oldPlain g.layout k (by have := g.index; omega)
      by_cases e : k=i
      · subst k
        rw [firstEq]
        intro x mem
        rcases List.mem_append.mp mem with l|r
        · exact preOK _ l
        · exact pp _ r
      · obtain ⟨tail,glyph,_,xe⟩ := newer (k-i) (by omega) (by omega)
        rw [show i+(k-i)=k by omega] at xe
        rw [xe]
        intro x mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact Or.inl rfl
        · exact Z2CommittedRoster.emittedPlain b _ glyph _ m
    · intro k kw
      by_cases h : k < i
      · rw [retain k h]
        exact oldSlot k (by have := g.index; omega)
      by_cases e : k=i
      · subst k
        rw [firstEq,List.count_append,preCount]
        have cs : P.count 2=(body t a p).count 2 := clipSlots _ _
        rw [cs]
        have os := oldSlot p (by have := g.index; omega)
        change pre.count 2=b at preCount
        change b + (body t a p).count 2 ≤ i
        omega
      · obtain ⟨tail,glyph,oldE,newE⟩ := newer (k-i) (by omega) (by omega)
        rw [show i+(k-i)=k by omega] at newE
        rw [newE]
        have n := laterCount (k-i-1) b glyph
        have os := oldSlot (p+(k-i)) (by have := g.index; omega)
        rw [oldE] at os
        omega
  · apply Z2WordPlanAssembly.plan ctx
    · rw [same]; exact oldLast
    · simpa [same] using retain
    · rw [same,←pe]
      exact first
    · intro k hk
      rw [←Z2DonorCanonicalRows.slotCount]
      exact g.layout.slots k (by have aLen := ctx.array_length; have wi := g.index; omega)
    · intro l pl lb
      rw [same,←pe,←be]
      exact newer l pl (by change b=ctx.blockLength at be; rwa [be])


end Z2SourceScheduledProducer
#print axioms Z2SourceScheduledProducer.producer
