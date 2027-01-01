import OrdinalAnalysis.NormalOperators
import OrdinalAnalysis.OperatorLists

/-! A normal finite-support functor with no nullary traces, whose only
hidden parameter is the comparison of trace arities. -/
set_option autoImplicit false
namespace OrdinalAnalysis.ArityDilator
universe u
open Capability.Operator

structure NatOrder where
  lt : Nat → Nat → Prop
  irrefl : ∀ n, ¬ lt n n
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, a=b ∨ lt a b ∨ lt b a

def NatOrder.order (R : NatOrder) : RelationalOrder.{u} where
  Carrier := ULift Nat
  lt a b := R.lt a.down b.down
  irrefl _ := R.irrefl _
  trans _ _ _ := R.trans _ _ _
  total a b := (R.total a.down b.down).imp ULift.ext id

def sizeLt (R : NatOrder) : Option Nat → Option Nat → Prop
  | none, some _ => True
  | some a, some b => R.lt a b
  | _, none => False

def sizeOrder (R : NatOrder) : RelationalOrder.{u} where
  Carrier := ULift (Option Nat)
  lt a b := sizeLt R a.down b.down
  irrefl := by rintro ⟨a⟩; cases a <;> simp [sizeLt,R.irrefl]
  trans := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h k
    cases a <;> cases b <;> cases c <;> simp_all [sizeLt]
    exact R.trans _ _ _ h k
  total := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;> simp [sizeLt]
    exact R.total _ _

def tailLength (s : ULift.{u} (Option Nat)) : Nat :=
  match s.down with | none => 0 | some n => n+1

theorem tailLength_inj {s t : ULift.{u} (Option Nat)} (h : tailLength s = tailLength t) : s=t := by
  obtain ⟨s⟩ := s
  obtain ⟨t⟩ := t
  cases s <;> cases t <;> simp_all [tailLength]

theorem sizeOrder_wf (R : NatOrder) (hR : WellFounded R.lt) : WellFounded (sizeOrder.{u} R).lt := by
  have z : Acc (sizeOrder.{u} R).lt ⟨none⟩ := .intro _ (by rintro ⟨a⟩ h; cases a <;> contradiction)
  have s (n : Nat) : Acc (sizeOrder.{u} R).lt ⟨some n⟩ := by
    induction (hR.apply n) with
    | intro n _ ih =>
      constructor
      rintro ⟨a⟩ h
      cases a with
      | none => exact z
      | some a => exact ih a h
  constructor
  rintro ⟨a⟩
  cases a with
  | none => exact z
  | some a => exact s a

/-- The maximum is stored separately; the tail is strictly increasing,
strictly below the maximum, and has the declared length. -/
def fiber (A : RelationalOrder.{u}) (a : A.Carrier) (s : ULift.{u} (Option Nat)) : RelationalOrder.{u} :=
  { Carrier := {xs : List A.Carrier // xs.length=tailLength s ∧ xs.Pairwise A.lt ∧ ∀ y∈xs, A.lt y a}
    lt xs ys := List.Lex A.lt xs.val ys.val
    irrefl xs := List.lex_irrefl A.irrefl xs.val
    trans _ _ _ := List.lex_trans (fun h k => A.trans _ _ _ h k)
    total xs ys := by
      rcases A.lex_total xs.val ys.val with h|h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h) }

def maxFiber (R : NatOrder) (A : RelationalOrder.{u}) (a : A.Carrier) : RelationalOrder.{u} :=
  RelationalOrder.indexedSum (sizeOrder R) (fiber A a)

def obj (R : NatOrder) (A : RelationalOrder.{u}) : RelationalOrder.{u} :=
  RelationalOrder.indexedSum A (maxFiber R A)

def fiberMap {A B : RelationalOrder.{u}} (e : RelationalEmbedding A B) (a : A.Carrier)
    (s : ULift.{u} (Option Nat)) : RelationalEmbedding (fiber A a s) (fiber B (e.embed a) s) where
  embed x := ⟨x.val.map e.embed,by
    obtain ⟨hlen,hpair,hlow⟩ := x.property
    refine ⟨by rw [List.length_map]; exact hlen, List.pairwise_map.mpr (hpair.imp (fun h=> (e.exact _ _).mpr h)), ?_⟩
    intro b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact (e.exact _ _).mpr (hlow y hy)⟩
  injective _ _ h := Subtype.ext (RelationalOrder.listMap_inj e (congrArg Subtype.val h))
  exact := fun x y => RelationalOrder.listMap_lex e x.val y.val

def map (R : NatOrder) {A B : RelationalOrder.{u}} (e : RelationalEmbedding A B) :
    RelationalEmbedding (obj R A) (obj R B) :=
  RelationalOrder.reindexMap e (fun a => RelationalOrder.indexedMap (fiberMap e a))

def functor (R : NatOrder) : OrderFunctor.{u} where
  obj := obj R
  map := map R
  identity := by
    rintro A ⟨a,s,⟨xs,hxs⟩⟩
    simp [map,RelationalOrder.reindexMap,RelationalOrder.indexedMap,fiberMap,RelationalEmbedding.id]
    rfl
  composition := by
    rintro A B C e f ⟨a,s,⟨xs,hxs⟩⟩
    simp [map,RelationalOrder.reindexMap,RelationalOrder.indexedMap,fiberMap,RelationalEmbedding.comp]
    rfl

def support (R : NatOrder) : FiniteSupport (functor.{u} R) where
  support _ x := x.1 :: x.2.2.val
  natural := by
    rintro A B e ⟨a,s,⟨xs,hxs⟩⟩ b
    change b ∈ ((a::xs).map e.embed) ↔ _
    exact List.mem_map
  range := by
    rintro A B e ⟨b,s,⟨ys,hys⟩⟩
    constructor
    · rintro ⟨⟨a,t,⟨xs,hxs⟩⟩,he⟩ y hy
      rw [←he] at hy
      change y ∈ (a::xs).map e.embed at hy
      obtain ⟨x,_,h⟩ := List.mem_map.mp hy
      exact ⟨x,h⟩
    · intro h
      obtain ⟨a,ha⟩ := h b (List.mem_cons_self)
      subst b
      obtain ⟨xs,hxs⟩ := (RelationalOrder.listMap_range e ys).mpr (fun y hy => h y (List.mem_cons_of_mem _ hy))
      subst ys
      obtain ⟨hlen,hpair,hlow⟩ := hys
      have q : xs.length=tailLength s ∧ xs.Pairwise A.lt ∧ ∀ y∈xs, A.lt y a := by
        refine ⟨by simpa using hlen, (List.pairwise_map.mp hpair).imp (fun h => (e.exact _ _).mp h), ?_⟩
        intro y hy
        exact (e.exact _ _).mp (hlow _ (List.mem_map.mpr ⟨y,hy,rfl⟩))
      exact ⟨⟨a,s,⟨xs,q⟩⟩, rfl⟩

def marker (R : NatOrder) : FunctorEmbedding OrderFunctor.idFunctor (functor.{u} R) where
  component A :=
    { embed := fun a => ⟨a,⟨none⟩,⟨[],by refine ⟨rfl,List.Pairwise.nil,?_⟩; intro y hy; cases hy⟩⟩
      injective := fun _ _ h => congrArg PSigma.fst h
      exact := by
        intro a b
        constructor
        · intro h
          cases h with
          | left _ _ h => exact h
          | right i h => exact False.elim ((maxFiber R A _).irrefl _ h)
        · exact fun h => PSigma.Lex.left _ _ h }
  natural := fun _ _ => rfl

theorem normal (R : NatOrder) : NormalSupportCut (functor.{u} R) (support R) (marker R) where
  exactCut A t x := by
    rcases t with ⟨a,s,⟨ys,hlen,hpair,hlow⟩⟩
    constructor
    · intro h y hy
      have hax : A.lt a x := by
        cases h with
        | left _ _ h => exact h
        | right i h =>
          cases h with
          | left _ _ h => cases s with | up s => cases s <;> contradiction
          | right j h =>
            have hz : ys=[] := List.length_eq_zero_iff.mp hlen
            subst ys
            exact False.elim ((fiber A x ⟨none⟩).irrefl _ h)
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hax
      · exact A.trans _ _ _ (hlow y hy) hax
    · intro h
      exact PSigma.Lex.left _ _ (h a List.mem_cons_self)

theorem initial (R : NatOrder) : InitialEmbeddingPreservation (functor.{u} R) := (normal R).initialPreservation

theorem support_nonempty (R : NatOrder) (A : RelationalOrder.{u}) (x : (obj R A).Carrier) : (support R).support A x ≠ [] := by
  simp [support]

theorem preserved (R : NatOrder) (hR : WellFounded R.lt) (A : RelationalOrder.{u}) (hA : WellFounded A.lt) :
    WellFounded (obj R A).lt := by
  apply RelationalOrder.indexedSum_wf hA
  intro a
  apply RelationalOrder.indexedSum_wf (sizeOrder_wf R hR)
  intro s
  apply Subrelation.wf (r := InvImage A.lengthLex.lt Subtype.val) ?_ (InvImage.wf Subtype.val (RelationalOrder.lengthLex_wf hA))
  intro x y h
  exact Or.inr ⟨x.property.1.trans y.property.1.symm,h⟩

def spec (R : NatOrder) (hR : WellFounded R.lt) : DilatorSpec (functor.{u} R) :=
  ⟨support R,⟨preserved R hR⟩⟩

/-- The actual ω+1 presentation, with `none` its greatest point. -/
def topLt : Option Nat → Option Nat → Prop
  | some a, some b => a < b
  | some _, none => True
  | none, _ => False

def omegaTop : RelationalOrder.{u} where
  Carrier := ULift (Option Nat)
  lt a b := topLt a.down b.down
  irrefl := by rintro ⟨a⟩; cases a <;> simp [topLt]
  trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h k; cases a <;> cases b <;> cases c <;> simp_all [topLt]; exact Nat.lt_trans h k
  total := by
    rintro ⟨a⟩ ⟨b⟩
    cases a <;> cases b <;> simp [topLt]
    rcases Nat.lt_trichotomy _ _ with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem omegaTop_wf : WellFounded omegaTop.{u}.lt := by
  have h (n : Nat) : Acc omegaTop.{u}.lt ⟨some n⟩ := by
    induction (Nat.lt_wfRel.wf.apply n) with
    | intro n _ ih =>
      constructor
      rintro ⟨a⟩ ha
      cases a with
      | none => contradiction
      | some a => exact ih a ha
  constructor
  rintro ⟨a⟩
  cases a with
  | some a => exact h a
  | none =>
    constructor
    rintro ⟨a⟩ ha
    cases a with
    | none => contradiction
    | some a => exact h a

def hiddenTail (n : Nat) : List (omegaTop.{u}).Carrier :=
  (List.range (n+1)).map (fun i => ⟨some i⟩)

def hiddenPoint (R : NatOrder) (n : Nat) : (obj R omegaTop.{u}).Carrier :=
  ⟨⟨none⟩,⟨some n⟩,⟨hiddenTail n,by
    refine ⟨by exact (List.length_map (fun i => (⟨some i⟩ : omegaTop.Carrier))).trans List.length_range,List.pairwise_map.mpr ?_,?_⟩
    · exact List.pairwise_lt_range
    · intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      trivial⟩⟩

/-- The hidden arity order is literally the order of these sets, not just
an ordinal-type inequality. -/
def hiddenEmbedding (R : NatOrder) : RelationalEmbedding R.order.{u} (obj R omegaTop.{u}) where
  embed n := hiddenPoint R n.down
  injective := by
    intro a b h
    have ht := congrArg (fun x : (obj R omegaTop.{u}).Carrier => x.2.1) h
    exact ULift.ext (Option.some.inj (congrArg ULift.down ht))
  exact := by
    rintro ⟨a⟩ ⟨b⟩
    constructor
    · intro h
      cases h with
      | left _ _ h => contradiction
      | right i h =>
        cases h with
        | left _ _ h => exact h
        | right j h =>
          exact False.elim ((fiber omegaTop ⟨none⟩ _).irrefl _ h)
    · intro h
      exact PSigma.Lex.right _ (PSigma.Lex.left _ _ h)

theorem preservesIff (R : NatOrder) : Nonempty (DilatorSpec (functor.{u} R)) ↔ WellFounded R.lt := by
  constructor
  · rintro ⟨d⟩
    have h := d.preserves.wf omegaTop omegaTop_wf
    let f := fun n : Nat => (hiddenEmbedding R).embed (ULift.up n)
    exact Subrelation.wf (fun hlt => ((hiddenEmbedding R).exact _ _).mpr hlt) (InvImage.wf f h)
  · intro h
    exact ⟨spec R h⟩

theorem pairwiseNodup {A : RelationalOrder.{u}} {xs : List A.Carrier} (h : xs.Pairwise A.lt) : xs.Nodup := by
  apply h.imp
  intro a b hab e
  subst b
  exact A.irrefl _ hab

/-- A term is uniquely determined by its support set, even for ill-founded R. -/
theorem support_injective (R : NatOrder) (A : RelationalOrder.{u}) (x y : (obj R A).Carrier)
    (h : ∀ b, b ∈ (support R).support A x ↔ b ∈ (support R).support A y) : x=y := by
  rcases x with ⟨a,s,⟨xs,hxs,hpx,hax⟩⟩
  rcases y with ⟨b,t,⟨ys,hys,hpy,hby⟩⟩
  change ∀ z, z∈a::xs ↔ z∈b::ys at h
  have hab : a=b := by
    rcases A.total a b with h'|h'|h'
    · exact h'
    · have bm := List.mem_cons.mp ((h b).mpr List.mem_cons_self)
      rcases bm with e|m
      · exact e.symm
      · exact False.elim (A.irrefl _ (A.trans _ _ _ h' (hax b m)))
    · have am := List.mem_cons.mp ((h a).mp List.mem_cons_self)
      rcases am with e|m
      · exact e
      · exact False.elim (A.irrefl _ (A.trans _ _ _ h' (hby a m)))
  subst b
  have ext : ∀ z, z∈xs ↔ z∈ys := by
    intro z
    constructor
    · intro hz
      rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem _ hz)) with e|m
      · subst z; exact False.elim (A.irrefl _ (hax _ hz))
      · exact m
    · intro hz
      rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem _ hz)) with e|m
      · subst z; exact False.elim (A.irrefl _ (hby _ hz))
      · exact m
  have eq : xs=ys := by
    apply List.Perm.eq_of_pairwise (fun a b _ _ h k => False.elim (A.irrefl _ (A.trans _ _ _ h k))) hpx hpy
    exact (List.perm_ext_iff_of_nodup (pairwiseNodup hpx) (pairwiseNodup hpy)).mpr ext
  subst ys
  have st : s=t := tailLength_inj (hxs.symm.trans hys)
  subst t
  rfl

theorem support_nodup (R : NatOrder) (A : RelationalOrder.{u}) (x : (obj R A).Carrier) :
    ((support R).support A x).Nodup := by
  rcases x with ⟨a,s,⟨xs,_,hp,hlow⟩⟩
  change (a::xs).Nodup
  apply List.nodup_cons.mpr
  exact ⟨fun m => A.irrefl _ (hlow _ m), pairwiseNodup hp⟩

def finiteOrder (n : Nat) : RelationalOrder.{u} where
  Carrier := ULift (Fin n)
  lt a b := a.down.val < b.down.val
  irrefl a := Nat.lt_irrefl _
  trans _ _ _ := Nat.lt_trans
  total a b := by
    rcases Nat.lt_trichotomy a.down.val b.down.val with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (ULift.ext (Fin.ext h))
    · exact Or.inr (Or.inr h)

def sizeKey (n : Nat) : ULift.{u} (Option Nat) :=
  ⟨match n with | 0=>none | k+1=>some k⟩

theorem sizeKey_length (n : Nat) : tailLength (sizeKey.{u} n)=n := by cases n <;> rfl

def fullPoint (R : NatOrder) (n : Nat) : (obj R (finiteOrder.{u} (n+1))).Carrier :=
  ⟨⟨⟨n,Nat.lt_succ_self n⟩⟩,sizeKey n,⟨(List.finRange n).map (fun i => ⟨i.castSucc⟩),by
    refine ⟨?_,List.pairwise_map.mpr (List.pairwise_lt_finRange n),?_⟩
    · rw [sizeKey_length]; exact (List.length_map _).trans List.length_finRange
    · intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      exact i.isLt⟩⟩

theorem fullPoint_support (R : NatOrder) (n : Nat) (b : (finiteOrder.{u} (n+1)).Carrier) :
    b ∈ (support R).support (finiteOrder (n+1)) (fullPoint R n) := by
  change b ∈ ⟨⟨n,Nat.lt_succ_self n⟩⟩ :: (List.finRange n).map (fun i => ⟨i.castSucc⟩)
  rcases Nat.lt_or_ge b.down.val n with h|h
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨b.down.val,h⟩,List.mem_finRange _,ULift.ext (Fin.ext rfl)⟩)
  · have e : b.down.val=n := Nat.le_antisymm (Nat.le_of_lt_succ b.down.isLt) h
    exact List.mem_cons.mpr (Or.inl (ULift.ext (Fin.ext e)))

/-- Exactly one full-support trace for each positive finite arity. -/
theorem fullTrace (R : NatOrder) (n : Nat) : ∃ x : (obj R (finiteOrder.{u} (n+1))).Carrier,
    (∀ b, b ∈ (support R).support (finiteOrder (n+1)) x) ∧
    (∀ y : (obj R (finiteOrder (n+1))).Carrier,
      (∀ b, b ∈ (support R).support (finiteOrder (n+1)) y) → y=x) := by
  refine ⟨fullPoint R n,fullPoint_support R n,?_⟩
  intro y hy
  exact support_injective R _ y _ (fun b => ⟨fun _=>fullPoint_support R n b,fun _=>hy b⟩)

theorem emptyTrace (R : NatOrder) : (obj R (finiteOrder.{u} 0)).Carrier → False :=
  fun x => Nat.not_lt_zero _ x.1.down.isLt

def changeOrder (R S : NatOrder) (A : RelationalOrder.{u}) : (obj R A).Carrier → (obj S A).Carrier := id

theorem support_length_bound (R : NatOrder) (m : Nat) (x : (obj R (finiteOrder.{u} m)).Carrier) :
    tailLength x.2.1+1 ≤ m := by
  let ys : List (finiteOrder.{u} m).Carrier := (List.finRange m).map ULift.up
  have sub : (support R).support (finiteOrder m) x ⊆ ys := by
    intro b _
    exact List.mem_map.mpr ⟨b.down,List.mem_finRange _,ULift.ext rfl⟩
  have h := (support_nodup R _ x).length_le_of_subset sub
  change x.2.2.val.length+1 ≤ ys.length at h
  rw [x.2.2.property.1] at h
  have hy : ys.length=m := (List.length_map _).trans List.length_finRange
  rw [hy] at h; exact h

theorem size_agreement (R S : NatOrder) (N : Nat)
    (h : ∀ i j, i<N → j<N → (R.lt i j ↔ S.lt i j))
    (s t : ULift.{u} (Option Nat)) (hs : tailLength s≤N) (ht : tailLength t≤N) :
    (sizeOrder R).lt s t ↔ (sizeOrder S).lt s t := by
  obtain ⟨s⟩:=s
  obtain ⟨t⟩:=t
  cases s <;> cases t <;> try rfl
  rename_i i j
  exact h i j (Nat.lt_of_succ_le hs) (Nat.lt_of_succ_le ht)

/-- Every diagram on a finite input of size at most N is insensitive
to comparisons of R above N. The underlying terms and supports are the
same literal data, so the sole remaining law is the order comparison. -/
theorem finiteComparison (R S : NatOrder) (N m : Nat) (hm : m≤N)
    (h : ∀ i j, i<N → j<N → (R.lt i j ↔ S.lt i j))
    (x y : (obj R (finiteOrder.{u} m)).Carrier) :
    (obj R (finiteOrder m)).lt x y ↔ (obj S (finiteOrder m)).lt (changeOrder R S _ x) (changeOrder R S _ y) := by
  have hx : tailLength x.2.1≤N := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (support_length_bound R m x) hm)
  have hy : tailLength y.2.1≤N := Nat.le_trans (Nat.le_succ _) (Nat.le_trans (support_length_bound R m y) hm)
  rcases x with ⟨a,s,x⟩
  rcases y with ⟨b,t,y⟩
  constructor
  · intro e
    cases e with
    | left _ _ e => exact .left _ _ e
    | right _ e =>
      cases e with
      | left _ _ e => exact .right _ (.left _ _ ((size_agreement R S N h s t hx hy).mp e))
      | right _ e => exact .right _ (.right _ e)
  · intro e
    cases e with
    | left _ _ e => exact .left _ _ e
    | right _ e =>
      cases e with
      | left _ _ e => exact .right _ (.left _ _ ((size_agreement R S N h s t hx hy).mpr e))
      | right _ e => exact .right _ (.right _ e)

/-- The same carrier, trace support and relabeling data for every choice
of the hidden comparison order. -/
theorem changeOrder_support (R S : NatOrder) (A : RelationalOrder.{u}) (x : (obj R A).Carrier) :
    (support S).support A (changeOrder R S A x)=(support R).support A x := rfl

theorem changeOrder_map (R S : NatOrder) {A B : RelationalOrder.{u}} (e : RelationalEmbedding A B)
    (x : (obj R A).Carrier) :
    changeOrder R S B ((functor R).map e |>.embed x) = ((functor S).map e).embed (changeOrder R S A x) := rfl

def NatOrder.natural : NatOrder where
  lt := (· < ·)
  irrefl := Nat.lt_irrefl
  trans _ _ _ := Nat.lt_trans
  total a b := by
    rcases Nat.lt_trichotomy a b with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

def paddedLt (N : Nat) (R : NatOrder) (a b : Nat) : Prop :=
  if a<N then if b<N then a<b else True
  else if b<N then False else R.lt (a-N) (b-N)

def padded (N : Nat) (R : NatOrder) : NatOrder where
  lt := paddedLt N R
  irrefl a := by by_cases h : a<N <;> simp [paddedLt,h,R.irrefl]
  trans a b c h k := by
    by_cases ha : a<N <;> by_cases hb : b<N <;> by_cases hc : c<N <;>
      simp only [paddedLt,ha,hb,hc,ite_true,ite_false] at h k ⊢ <;> try contradiction <;> try trivial
    · exact Nat.lt_trans h k
    · exact R.trans _ _ _ h k
  total a b := by
    by_cases ha : a<N <;> by_cases hb : b<N <;> simp [paddedLt,ha,hb]
    · exact NatOrder.natural.total a b
    · rcases R.total (a-N) (b-N) with eq|h|h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

theorem padded_prefix (N : Nat) (R : NatOrder) (a b : Nat) (ha : a<N) (hb : b<N) :
    (padded N R).lt a b ↔ a<b := by simp [padded,paddedLt,ha,hb]

theorem padded_tail (N : Nat) (R : NatOrder) (a b : Nat) :
    (padded N R).lt (N+a) (N+b) ↔ R.lt a b := by
  have ha : ¬ N+a<N := by omega
  have hb : ¬ N+b<N := by omega
  simp [padded,paddedLt,ha,hb]

def tailEmbedding (N : Nat) (R : NatOrder) : RelationalEmbedding R.order.{u} (padded N R).order.{u} where
  embed x := ⟨N+x.down⟩
  injective := by intro x y h; exact ULift.ext (Nat.add_left_cancel (congrArg ULift.down h))
  exact := fun _ _ => padded_tail N R _ _

/-- For every finite cutoff, all ordinary finite trace diagrams through
that cutoff agree with the numerical-arity baseline, while an arbitrary
hidden tail still embeds in the value at ω+1. -/
theorem padded_finiteComparison (N : Nat) (R : NatOrder) (m : Nat) (hm : m≤N)
    (x y : (obj (padded N R) (finiteOrder.{u} m)).Carrier) :
    (obj (padded N R) (finiteOrder m)).lt x y ↔
    (obj NatOrder.natural (finiteOrder m)).lt (changeOrder _ _ _ x) (changeOrder _ _ _ y) :=
  finiteComparison _ _ N m hm (padded_prefix N R) x y

def paddedHidden (N : Nat) (R : NatOrder) : RelationalEmbedding R.order.{u} (obj (padded N R) omegaTop.{u}) :=
  (tailEmbedding N R).comp (hiddenEmbedding (padded N R))

theorem padded_wf (N : Nat) (R : NatOrder) (hR : WellFounded R.lt) : WellFounded (padded N R).lt := by
  have pre (a : Nat) (ha : a<N) : Acc (padded N R).lt a := by
    induction (Nat.lt_wfRel.wf.apply a) with
    | intro a _ ih =>
      constructor
      intro b h
      by_cases hb : b<N
      · exact ih b ((padded_prefix N R b a hb ha).mp h) hb
      · simp [padded,paddedLt,hb,ha] at h
  have tail (a : Nat) : Acc (padded N R).lt (N+a) := by
    induction (hR.apply a) with
    | intro a _ ih =>
      constructor
      intro b h
      by_cases hb : b<N
      · exact pre b hb
      · have e : b=N+(b-N) := by omega
        have hh : (padded N R).lt (N+(b-N)) (N+a) := by simpa only [←e] using h
        have hacc := ih (b-N) ((padded_tail N R _ _).mp hh)
        rw [←e] at hacc
        exact hacc
  constructor
  intro a
  by_cases ha : a<N
  · exact pre a ha
  · have e : a=N+(a-N) := by omega
    rw [e]
    exact tail _

theorem paddedPreservesIff (N : Nat) (R : NatOrder) :
    Nonempty (DilatorSpec (functor.{u} (padded N R))) ↔ WellFounded R.lt := by
  constructor
  · rintro ⟨d⟩
    have hw := d.preserves.wf omegaTop omegaTop_wf
    exact Subrelation.wf (fun h => ((paddedHidden N R).exact _ _).mpr h)
      (InvImage.wf (fun n : Nat => (paddedHidden N R).embed (ULift.up n)) hw)
  · intro hR; exact ⟨spec (padded N R) (padded_wf N R hR)⟩

end OrdinalAnalysis.ArityDilator

#print axioms OrdinalAnalysis.ArityDilator.functor
#print axioms OrdinalAnalysis.ArityDilator.support
#print axioms OrdinalAnalysis.ArityDilator.normal
#print axioms OrdinalAnalysis.ArityDilator.initial
#print axioms OrdinalAnalysis.ArityDilator.preservesIff
#print axioms OrdinalAnalysis.ArityDilator.support_injective
#print axioms OrdinalAnalysis.ArityDilator.fullTrace
#print axioms OrdinalAnalysis.ArityDilator.emptyTrace
#print axioms OrdinalAnalysis.ArityDilator.padded_finiteComparison
#print axioms OrdinalAnalysis.ArityDilator.paddedHidden
#print axioms OrdinalAnalysis.ArityDilator.paddedPreservesIff
