import SourceProofTransport.Source.StockLocalNumberCheck

/-! Private unrun compositional correctness of the actual finite tester
constructors. Above is an ordered prefix aperture, not weakening by a
same-print equality or an unconstrained callback. -/
namespace StockTesterGoodCore
open Z3Source RichGentzen RichGentzen.Signed
open StockGroundTarget StockLocalNumberCheck
open StockPALeavesSymbolicThree (impF impT invMatrix stepBody leftT rightF)
open StockPALeavesSymbolicSix (Tester Finish Program base shift scale moveBase stepBase rightT stepRaw)

def Above (C D : Br) : Prop := ∃ added, D = added ++ C

theorem same (C : Br) : Above C C := ⟨[],rfl⟩
theorem more (C P : Br) : Above C (P++C) := ⟨P,rfl⟩
theorem chain {C D F : Br} (h : Above C D) (g : Above D F) : Above C F := by
  obtain ⟨P,rfl⟩ := h
  obtain ⟨Q,rfl⟩ := g
  exact ⟨Q++P,by simp [List.append_assoc]⟩

theorem rightAbove (a b : E) (C : Br) : Above C (rightT a b C) :=
  more C [pos b,neg (.neg b),neg (.conj a (.neg b))]

theorem retain {C D : Br} (h : Above C D) (m : Signed) (hm : m ∈ C) : m ∈ D := by
  obtain ⟨P,rfl⟩ := h
  exact List.mem_append_right P hm

def Continues (k : Nat) (C : Br) (a : E) (f : Finish) : Prop :=
  ∀ D, Above C D → pos a ∈ D → (f D).check k D = true

theorem continuesLater {k C D a f} (h : Above C D)
    (e : Continues k C a f) : Continues k D a f := by
  exact fun F hf hm => e F (chain h hf) hm

/-- Scope geometry and checker contracts for the actual constructor
fields. The anchor is Γ and every later roof is a prefix extension. -/
structure TesterGood (k : Nat) (Γ : Br) (q : Tester) : Prop where
  headOK : OK k [] q.head (.obj 1)
  argOK : ∀ {slots : List Nat} {x : E}, OK k slots x (.obj 0) → OK k slots (q.arg x) (.obj 0)
  argPlug : ∀ w d x, E.plug w d (q.arg x) = q.arg (E.plug w d x)
  plain : q.drawn = false → ∀ x, q.arg x = x
  startOK : ∀ {C f}, Above Γ C → Continues k C (q.view .zero) f →
      (q.start C f).check k C = true
  stepOK : ∀ {C f a}, Above Γ C → OK k [] a (.obj 0) → pos (q.view a) ∈ C →
      Continues k C (q.view (.succ a)) f → (q.step a C f).check k C = true
  moveOK : ∀ {C f a b d}, Above Γ C → OK k [] a (.obj 0) → OK k [] b (.obj 0) →
      pos (q.view a) ∈ C → d.check k C = true → d.ends = (a,b) →
      Continues k C (q.view b) f → (q.move a b d C f).check k C = true

theorem TesterGood.later {k Γ Δ q} (h : TesterGood k Γ q) (a : Above Γ Δ) :
    TesterGood k Δ q where
  headOK := h.headOK
  argOK := h.argOK
  argPlug := h.argPlug
  plain := h.plain
  startOK := fun hC e => h.startOK (chain a hC) e
  stepOK := fun hC hV hp e => h.stepOK (chain a hC) hV hp e
  moveOK := fun hC ha hb hp hd he e => h.moveOK (chain a hC) ha hb hp hd he e

theorem TesterGood.witnessOK {k Γ q} (h : TesterGood k Γ q) (hk : 1 < k) :
    OK k [] q.witness (.obj 1) := by
  cases e : q.drawn with
  | false => simpa [Tester.witness,e] using h.headOK
  | true =>
    have s : OK k [] (.abs 0 (q.view (.slot 0))) (.obj 1) :=
      .abs hk (.ap (h.headOK.extend [0]) (h.argOK (.slot (by rfl) (by omega))))
    simpa [Tester.witness,e] using s

theorem TesterGood.viewPlug {k Γ q} (h : TesterGood k Γ q) (v : E) :
    E.plug v 0 (q.view (.slot 0)) = q.view v := by
  have head : ClosedAt 0 q.head := closedOfOK h.headOK
  simp [Tester.view,E.plug,closedPlug head v,h.argPlug]

theorem stepBaseOK {k : Nat} {Q a : E} {C : Br} {f : Finish}
    (hQ : ClosedAt 0 Q) (ha : OK k [] a (.obj 0))
    (hs : pos (stepBody Q) ∈ C) (hm : pos (.ap Q a) ∈ C)
    (tail : Continues k C (.ap Q (.succ a)) f) :
    (stepBase Q a C f).check k C = true := by
  let A := E.ap Q a
  let B := E.ap Q (.succ a)
  let D := pos (E.arr A B)::C
  let raw := stepRaw Q
  have opened : E.plug a 0 raw = E.arr A B := by
    simp [raw,stepRaw,A,B,E.arr,E.plug,closedUp hQ,closedPlug hQ a]
  have x : (Tree.clash Q a).check k (leftT A B D) = true := by
    simp [Tree.check,leftT,D,A,hm]
  have next : (f (rightT A B D)).check k (rightT A B D) = true :=
    tail _ (chain (more C [pos (E.arr A B)]) (rightAbove A B D)) (show pos B ∈ rightT A B D from List.Mem.head _)
  unfold stepBase
  apply allTChecked hs ha
  change (impT A B (.clash Q a) (f (rightT A B D))).check k
    (pos (E.plug a 0 raw) :: C) = true
  rw [opened]
  exact impTChecked (show pos (.arr A B) ∈ D from List.Mem.head _) x next

theorem moveBaseOK {k : Nat} {Q a b : E} {C : Br} {f : Finish} {d : Line}
    (hQ : ClosedAt 0 Q) (ha : OK k [] a (.obj 0)) (hb : OK k [] b (.obj 0))
    (inv : pos (E.invariant Q) ∈ C) (hm : pos (.ap Q a) ∈ C)
    (hd : d.check k C = true) (ends : d.ends = (a,b))
    (tail : Continues k C (.ap Q b) f) :
    (moveBase Q a b d C f).check k C = true := by
  let A := E.ap Q a
  let B := E.ap Q b
  let l := E.arr A B
  let r := E.arr B A
  let e := E.eq a b
  let I := E.conj l r
  let raw := invMatrix Q
  let raw' := E.plug a 1 raw
  let D := pos (E.arr e I)::pos (.all 0 raw')::C
  let F := pos l::pos r::rightT e I D
  have uq : Q.up2 = Q := by simp [E.up2,closedUp hQ]
  have qa : E.plug a 1 Q = Q := closedPlug (closedMono hQ (by omega)) a
  have qb : E.plug b 0 Q = Q := closedPlug hQ b
  have ab : E.plug b 0 a = a := closedPlug (closedOfOK ha) b
  have inst : E.plug b 0 raw' = E.arr e I := by
    simp [raw',raw,invMatrix,e,I,l,r,A,B,E.arr,E.iff,E.plug,uq,qa,qb,ab]
  have deq : d.check k (leftT e I D) = true :=
    lineMono d (by intro m hm; simp [leftT,D,hm]) hd
  have clE : (Tree.clashE d).check k (leftT e I D) = true := by
    simp only [Tree.check,deq,ends,Bool.true_and]
    exact decide_eq_true (show neg e ∈ leftT e I D from List.Mem.head _)
  have clA : (Tree.clash Q a).check k (leftT A B F) = true := by
    simp [Tree.check,leftT,rightT,F,D,A,hm]
  have keepD : Above C D := more C [pos (E.arr e I),pos (.all 0 raw')]
  have keepF : Above C (rightT A B F) := chain
    (chain keepD (chain (rightAbove e I D) (more (rightT e I D) [pos l,pos r])))
    (rightAbove A B F)
  have next : (f (rightT A B F)).check k (rightT A B F) = true :=
    tail _ keepF (by simp [rightT,B])
  have forward : (impT A B (.clash Q a) (f (rightT A B F))).check k F = true :=
    impTChecked (show pos l ∈ F from List.Mem.head _) clA next
  have pair : (Tree.andT l r (impT A B (.clash Q a) (f (rightT A B F)))).check k
      (rightT e I D) = true :=
    andTChecked (by simp [I,rightT]) forward
  unfold moveBase
  apply allTChecked inv ha
  apply allTChecked (a := raw') (C := pos (.all 0 raw') :: C)
    (List.Mem.head _) hb
  change (impT e I (.clashE d) (.andT l r (impT A B (.clash Q a) (f (rightT A B F))))).check
    k (pos (E.plug b 0 raw') :: pos (.all 0 raw') :: C) = true
  rw [inst]
  exact impTChecked (show pos (.arr e I) ∈ D from List.Mem.head _) clE pair

theorem baseGood {k Γ Q} (hQ : OK k [] Q (.obj 1))
    (hi : pos (E.invariant Q) ∈ Γ) (hs : pos (stepBody Q) ∈ Γ)
    (hz : pos (.ap Q .zero) ∈ Γ) : TesterGood k Γ (base Q) where
  headOK := hQ
  argOK := fun h => h
  argPlug := by intros; rfl
  plain := by intros; rfl
  startOK := fun h tail => tail _ (same _) (retain h _ hz)
  stepOK := fun h ha m tail => stepBaseOK (closedOfOK hQ) ha (retain h _ hs) m tail
  moveOK := fun h ha hb m hd ends tail =>
    moveBaseOK (closedOfOK hQ) ha hb (retain h _ hi) m hd ends tail

def SupplierGood (k : Nat) (Γ : Br) (q : Tester) (a : E)
    (source : Br → Finish → Tree) : Prop :=
  ∀ {C f}, Above Γ C → Continues k C (q.view a) f →
    (source C f).check k C = true

/-- In Scale's step, the coefficient program needs correctness at the
new sub-Shift anchored by the ACTUAL present carry. -/
def RecipeGood (k : Nat) (Γ : Br) (a : E) (p : Program) : Prop :=
  ∀ {Δ q}, Above Γ Δ → TesterGood k Δ q → SupplierGood k Δ q a (p q)

theorem shiftGood {k Γ q a oldA} (h : TesterGood k Γ q)
    (ha : OK k [] a (.obj 0)) (old : SupplierGood k Γ q a oldA)
    (hk : 0 < k) : TesterGood k Γ (shift q a oldA) where
  headOK := h.headOK
  argOK := fun hx => h.argOK (.add (ha.extend _) hx)
  argPlug := by
    intro w d v
    change E.plug w d (q.arg (.add a v)) = q.arg (.add a (E.plug w d v))
    rw [h.argPlug,E.plug,closedPlug (closedMono (closedOfOK ha) (Nat.zero_le d)) w]
  plain := by intro hc; cases hc
  startOK := by
    intro C f hc tail
    apply old hc
    intro D hD hm
    exact h.moveOK (chain hc hD) ha (.add ha (.zero hk)) hm
      (by simp [Line.check,ha.check]) rfl (continuesLater hD tail)
  stepOK := by
    intro C f v hc hv hm tail
    apply h.stepOK hc (.add ha hv) hm
    intro D hD hs
    exact h.moveOK (chain hc hD) (.succ (.add ha hv)) (.add ha (.succ hv)) hs
      (by simp [Line.check,ha.check,hv.check]) rfl (continuesLater hD tail)
  moveOK := by
    intro C f u v d hc hu hv hm hd e tail
    exact h.moveOK (d := .add (.refl a) d) hc (.add ha hu) (.add ha hv) hm
      (by simp [Line.check,ha.check,hd]) (by simp [Line.ends,e]) tail

theorem scaleGood {k Γ q a makeA} (h : TesterGood k Γ q)
    (ha : OK k [] a (.obj 0)) (make : RecipeGood k Γ a makeA)
    (hk : 0 < k) : TesterGood k Γ (scale q a makeA) where
  headOK := h.headOK
  argOK := fun hx => h.argOK (.mul (ha.extend _) hx)
  argPlug := by
    intro w d v
    change E.plug w d (q.arg (.mul a v)) = q.arg (.mul a (E.plug w d v))
    rw [h.argPlug,E.plug,closedPlug (closedMono (closedOfOK ha) (Nat.zero_le d)) w]
  plain := by intro hc; cases hc
  startOK := by
    intro C f hc tail
    apply h.startOK hc
    intro D hD hm
    exact h.moveOK (chain hc hD) (.zero hk) (.mul ha (.zero hk)) hm
      (by simp [Line.check,ha.check]) rfl (continuesLater hD tail)
  stepOK := by
    intro C f v hc hv hm tail
    let carry := E.mul a v
    have oldCarry : SupplierGood k C q carry (fun D next => next D) := by
      intro D next hD goal
      exact goal D (same D) (retain hD _ hm)
    let sub := shift q carry (fun D next => next D)
    have goodSub : TesterGood k C sub := shiftGood (h.later hc) (.mul ha hv) oldCarry hk
    apply make hc goodSub (same C)
    intro D hD prev
    exact h.moveOK (chain hc hD) (.add (.mul ha hv) ha) (.mul ha (.succ hv)) prev
      (by simp [Line.check,ha.check,hv.check]) rfl (continuesLater hD tail)
  moveOK := by
    intro C f u v d hc hu hv hm hd e tail
    exact h.moveOK (d := .mul (.refl a) d) hc (.mul ha hu) (.mul ha hv) hm
      (by simp [Line.check,ha.check,hd]) (by simp [Line.ends,e]) tail

end StockTesterGoodCore
