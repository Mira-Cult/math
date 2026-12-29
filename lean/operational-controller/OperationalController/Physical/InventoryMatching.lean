import OperationalController.Physical.InventoryFocus
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Inventory
variable {X : Type} {l r : List X} {x y z : X} {f g : X → X → Bool}

structure Tally (X : Type) where
  pairs : List (X × X)
  lost : List X
  born : List X

variable {d : Tally X}

structure Balance (l r : List X) (d : Tally X) : Prop where
  left : l.Perm (d.pairs.map Prod.fst ++ d.lost)
  right : r.Perm (d.pairs.map Prod.snd ++ d.born)

def Sound (f : X → X → Bool) (d : Tally X) :=
  ∀ x y, (x,y) ∈ d.pairs → f x y = true

def Closed (f : X → X → Bool) (d : Tally X) :=
  ∀ x ∈ d.lost, ∀ y ∈ d.born, ¬ f x y = true

theorem Balance.partner (a : Balance l r d) (e : (x,y) ∈ d.pairs) :
    x ∈ l ∧ y ∈ r :=
  ⟨a.left.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem (f:=Prod.fst) e)),
   a.right.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem (f:=Prod.snd) e))⟩

theorem Balance.lost (a : Balance l r d) : d.lost ⊆ l :=
  fun _ e => a.left.mem_iff.mpr (List.mem_append_right _ e)
theorem Balance.born (a : Balance l r d) : d.born ⊆ r :=
  fun _ e => a.right.mem_iff.mpr (List.mem_append_right _ e)

theorem Balance.left_cases (a : Balance l r d) (h : x ∈ l) :
    (∃ y, (x,y) ∈ d.pairs) ∨ x ∈ d.lost := by
  rcases List.mem_append.mp (a.left.mem_iff.mp h) with e | e
  · obtain ⟨⟨x,y⟩,b,rfl⟩ := List.mem_map.mp e
    exact .inl ⟨y,b⟩
  exact .inr e

theorem Balance.right_cases (a : Balance l r d) (h : y ∈ r) :
    (∃ x, (x,y) ∈ d.pairs) ∨ y ∈ d.born := by
  rcases List.mem_append.mp (a.right.mem_iff.mp h) with e | e
  · obtain ⟨⟨x,y⟩,b,rfl⟩ := List.mem_map.mp e
    exact .inl ⟨x,b⟩
  exact .inr e

variable [DecidableEq X]

def sweep (f : X → X → Bool) : List X → List X → Tally X
  | [], r => ⟨[],[],r⟩
  | x::l, r =>
    match r.find? (f x) with
    | none =>
      let t := sweep f l r
      { t with lost := x::t.lost }
    | some y =>
      let t := sweep f l (r.erase y)
      { t with pairs := (x,y)::t.pairs }

theorem exactSweep (f : X → X → Bool) (l r : List X) :
    Balance l r (sweep f l r) ∧ Sound f (sweep f l r) ∧ Closed f (sweep f l r) := by
  induction l generalizing r with
  | nil => exact ⟨⟨.refl _,.refl _⟩,by simp [Sound,sweep],by simp [Closed,sweep]⟩
  | cons x l ih =>
    rw [sweep]
    cases e : r.find? (f x) with
    | none =>
      obtain ⟨a,b,c⟩ := ih r
      refine ⟨⟨(a.left.cons x).trans List.perm_middle.symm,a.right⟩,b,?_⟩
      intro z h y j
      rcases List.mem_cons.mp h with rfl | m
      · exact List.find?_eq_none.mp e y (a.born j)
      exact c _ m _ j
    | some y =>
      obtain ⟨a,b,c⟩ := ih (r.erase y)
      have z := List.perm_cons_erase (List.mem_of_find?_eq_some e)
      refine ⟨⟨a.left.cons x,z.trans (a.right.cons y)⟩,?_,c⟩
      intro u v h
      rcases List.mem_cons.mp h with e₀ | m
      · cases e₀
        exact List.find?_some e
      exact b u v m

#print axioms Balance.partner
#print axioms Balance.left_cases
#print axioms Balance.right_cases
#print axioms sweep
#print axioms exactSweep
end StockSponsor.Live.Gentzen.Inventory
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Inventory
variable {X : Type} {l r : List X} {x y z : X} {f g : X → X → Bool}
variable {d : Tally X}

theorem injMap {A : Type} {a b : A} {p : A → X} {s : List A}
    (h : (s.map p).Nodup) (e : a ∈ s) (v : b ∈ s) (c : p a = p b) : a = b := by
  induction s with
  | nil => contradiction
  | cons z s ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp e with rfl | e₀ <;> rcases List.mem_cons.mp v with rfl | v₀
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨_,v₀,c.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨_,e₀,c⟩)).elim
    exact ih h.2 e₀ v₀

theorem Balance.injective (a : Balance l r d) (b : r.Nodup)
    (e : (x,z) ∈ d.pairs) (v : (y,z) ∈ d.pairs) : x = y :=
  congrArg Prod.fst (injMap (List.nodup_append.mp (a.right.nodup_iff.mp b)).1 e v rfl)

theorem Balance.functional (a : Balance l r d) (b : l.Nodup)
    (e : (z,x) ∈ d.pairs) (v : (z,y) ∈ d.pairs) : x = y :=
  congrArg Prod.snd (injMap (List.nodup_append.mp (a.left.nodup_iff.mp b)).1 e v rfl)

theorem Balance.exclusive (a : Balance l r d) (b : l.Nodup)
    (e : (x,y) ∈ d.pairs) (v : x ∈ d.lost) : False :=
  (List.nodup_append.mp (a.left.nodup_iff.mp b)).2.2 _
    (List.mem_map_of_mem (f:=Prod.fst) e) x v rfl

theorem Sound.relax (a : Sound f d) (b : ∀ x y, f x y → g x y) : Sound g d :=
  fun x y e => b x y (a x y e)

variable [DecidableEq X]

theorem forcePair (hx : x ∈ l) (hy : y ∈ r) (e : f x y)
    (b : ∀ y', f x y' → y' = y) (a : ∀ x', f x' y → x' = x) :
    (x,y) ∈ (sweep f l r).pairs := by
  obtain ⟨h,w,c⟩ := exactSweep f l r
  rcases h.left_cases hx with ⟨y',u⟩|u
  · rw [←b _ (w _ _ u)]
    exact u
  rcases h.right_cases hy with ⟨x',v⟩|v
  · rw [←a _ (w _ _ v)]
    exact v
  exact (c _ u _ v e).elim

def Tally.pass (d : Tally X) (f : X → X → Bool) :=
  let t := sweep f d.lost d.born
  { t with pairs := d.pairs ++ t.pairs }

theorem Balance.pass (a : Balance l r d) (f : X → X → Bool) : Balance l r (d.pass f) := by
  have b := (exactSweep f d.lost d.born).1
  constructor
  · simp only [Tally.pass,List.map_append,List.append_assoc]
    exact a.left.trans (b.left.append_left _)
  · simp only [Tally.pass,List.map_append,List.append_assoc]
    exact a.right.trans (b.right.append_left _)

theorem Sound.pass (a : Sound f d) (b : ∀ x y, f x y → g x y) : Sound g (d.pass g) := by
  intro x y e
  rcases List.mem_append.mp e with e | e
  · exact a.relax b x y e
  exact (exactSweep g d.lost d.born).2.1 _ _ e

theorem Tally.keeps (e : (x,y) ∈ d.pairs) (f : X → X → Bool) :
    (x,y) ∈ (d.pass f).pairs := List.mem_append_left _ e

theorem Tally.closed (d : Tally X) (f : X → X → Bool) : Closed f (d.pass f) :=
  (exactSweep f d.lost d.born).2.2

#print axioms Balance.injective
#print axioms Balance.functional
#print axioms Balance.exclusive
#print axioms forcePair
#print axioms Tally.pass
#print axioms Balance.pass
#print axioms Sound.pass
#print axioms Tally.closed
end StockSponsor.Live.Gentzen.Inventory
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Inventory
variable {X : Type} {l r : List X} {x y z : X} {f g : X → X → Bool}
variable {K : Type} [DecidableEq K] {d : Tally X} {key : X → K} {k : K}

def total (key : X → K) (k : K) (l : List X) := (l.map key).count k

theorem positive : 0 < total key k l ↔ ∃ x ∈ l, key x = k := by
  rw [total,List.count_pos_iff,List.mem_map]

theorem Balance.conservation (a : Balance l r d)
    (h : ∀ x y, (x,y) ∈ d.pairs → key x = key y) (k : K) :
    total key k l + total key k d.born = total key k r + total key k d.lost := by
  have u := (a.left.map key).count_eq k
  have v := (a.right.map key).count_eq k
  have b : d.pairs.map (key ∘ Prod.fst) = d.pairs.map (key ∘ Prod.snd) :=
    List.map_congr_left (fun _ e => h _ _ e)
  rw [List.map_append,List.count_append,List.map_map,b] at u
  rw [List.map_append,List.count_append,List.map_map] at v
  unfold total
  omega

theorem Balance.optimal (a : Balance l r d)
    (h : ∀ x y, (x,y) ∈ d.pairs → key x = key y)
    (b : ∀ x ∈ d.lost, ∀ y ∈ d.born, key x ≠ key y) (k : K) :
    total key k d.lost = total key k l - total key k r ∧
    total key k d.born = total key k r - total key k l := by
  have v := a.conservation h k
  have e : ¬ (0 < total key k d.lost ∧ 0 < total key k d.born) := by
    rintro ⟨u,w⟩
    obtain ⟨x,f,g⟩ := positive.mp u
    obtain ⟨y,m,n⟩ := positive.mp w
    exact b x f y m (g.trans n.symm)
  omega

theorem Balance.least {s : Tally X} (a : Balance l r d) (other : Balance l r s)
    (h : ∀ x y, (x,y) ∈ d.pairs → key x = key y)
    (b : ∀ x ∈ d.lost, ∀ y ∈ d.born, key x ≠ key y)
    (c : ∀ x y, (x,y) ∈ s.pairs → key x = key y) (k : K) :
    total key k d.lost ≤ total key k s.lost ∧
    total key k d.born ≤ total key k s.born := by
  have g := a.optimal h b k
  have v := other.conservation c k
  omega

#print axioms Balance.conservation
#print axioms Balance.optimal
#print axioms Balance.least
end StockSponsor.Live.Gentzen.Inventory
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Inventory
open RichGentzen
open RichGentzen.Internal (CutTree)
open Frontier.FixedSite (atSub branch seen)
open Printed (cuts)
variable {t z u v : CutTree} {α : E} {l : List Nat} {i j : Nat}

structure Token where
  path : List Nat
  key : E
  left : CutTree
  right : CutTree
  deriving DecidableEq

variable {x y : Token} {p q : List Token}

def Token.tree (x : Token) := CutTree.cut x.key x.left x.right
def Token.push (i : Nat) (x : Token) := { x with path := i::x.path }

def down (i : Nat) (l : List Token) := l.map (Token.push i)
def both (l r : List Token) := down 0 l ++ down 1 r

def book : CutTree → List Token
  | .notT _ t | .notF _ t | .andT _ _ t | .allT _ _ _ t | .fresh _ _ _ t
  | .betaT _ _ _ t | .betaF _ _ _ t | .thin _ t => down 0 (book t)
  | .andF _ _ t z => both (book t) (book z)
  | .cut a t z => ⟨[],a,t,z⟩ :: both (book t) (book z)
  | _ => []

theorem size (t : CutTree) : (book t).length = cuts t := by
  induction t <;> simp only [book,both,down,cuts,List.length_map,List.length_cons,
    List.length_nil,List.length_append, *]

theorem push_inj (a : x.push i = y.push j) : i = j ∧ x = y := by
  cases x
  cases y
  simp only [Token.push,Token.mk.injEq,List.cons.injEq] at a ⊢
  exact ⟨a.1.1,a.1.2,a.2⟩

theorem distinct (i : Nat) (a : p.Nodup) : (down i p).Nodup :=
  List.Pairwise.map (Token.push i) (fun _ _ h e => h (push_inj e).2) a

theorem sides (a : p.Nodup) (b : q.Nodup) : (both p q).Nodup := by
  refine List.nodup_append.mpr ⟨distinct _ a,distinct _ b,?_⟩
  intro x e y f g
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp f
  exact Nat.zero_ne_one (push_inj g).1

theorem headless : (⟨[],α,t,z⟩ : Token) ∉ down i p := by
  intro e
  obtain ⟨_,_,a⟩ := List.mem_map.mp e
  cases a

theorem unique (t : CutTree) : (book t).Nodup := by
  induction t <;> simp only [book]
  all_goals first
    | exact distinct _ (by assumption)
    | exact sides (by assumption) (by assumption)
    | exact List.Pairwise.nil
    | exact List.nodup_cons.mpr ⟨fun h => (List.mem_append.mp h).elim headless headless,
        sides (by assumption) (by assumption)⟩

#print axioms book
#print axioms size
#print axioms unique
end StockSponsor.Live.Gentzen.Inventory
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Inventory
open RichGentzen
open RichGentzen.Internal (CutTree)
open Frontier.FixedSite (atSub branch)
open Frontier.FixedSite renaming seen → observes
open Printed (cuts)
variable {t z u v : CutTree} {α : E} {l : List Nat} {i j : Nat}
variable {x y : Token} {p q : List Token}

theorem down_iff : x.push i ∈ down j p ↔ i = j ∧ x ∈ p := by
  constructor
  · intro h
    obtain ⟨y,v,w⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := push_inj w
    exact ⟨rfl,v⟩
  rintro ⟨rfl,a⟩
  exact List.mem_map_of_mem a

theorem root_iff : (⟨[],α,u,v⟩ : Token) ∈ book t ↔ t = .cut α u v := by
  cases t <;> simp [book,both,headless,eq_comm (a:=α),eq_comm (a:=u),eq_comm (a:=v)]

theorem child_ne : x.push i ≠ ⟨[],α,t,z⟩ := fun e => List.cons_ne_nil _ _ (congrArg Token.path e)

theorem sub_iff : x.push i ∈ book t ↔ ∃ z, branch t i = some z ∧ x ∈ book z := by
  cases t <;> rcases i with _|_|i <;>
    simp [book,both,down_iff,branch,Outer.split,child_ne]

theorem lookup_iff : x ∈ book t ↔ atSub t x.path = some x.tree := by
  rcases x with ⟨l,a,u,v⟩
  induction l generalizing t with
  | nil => simpa only [atSub,Token.tree,Option.some.injEq] using
      (root_iff (t:=t) (α:=a) (u:=u) (v:=v))
  | cons i l ih =>
    change (Token.mk l a u v).push i ∈ _ ↔ atSub t (i::l) = _
    rw [sub_iff,atSub,Option.bind_eq_some_iff]
    simp only [ih]
    rfl

theorem holds (h : x ∈ book t) : observes x.path x.key t := by
  rw [observes,lookup_iff.mp h]
  exact decide_eq_true rfl

theorem vacant (a : cuts t = 0) : book t = [] :=
  List.eq_nil_of_length_eq_zero ((size t).trans a)

#print axioms lookup_iff
#print axioms holds
#print axioms vacant
end StockSponsor.Live.Gentzen.Inventory
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Inventory
open RichGentzen
open RichGentzen.Internal (CutTree)
open Frontier.FixedSite (atSub branch)
open Frontier.FixedSite renaming seen → observes
open Printed (cuts)
variable {t z u v : CutTree} {α : E} {l : List Nat} {i j : Nat}
variable {x y : Token} {p q : List Token}

def stationary (x y : Token) := decide (x = y)
def slide (x y : Token) := decide (x.push 1 = y)
def intact (x y : Token) := decide (x.tree = y.tree)
def same (x y : Token) := decide (x.key = y.key)

def pins (t z : CutTree) := sweep stationary (book t) (book z)
def copies (t z : CutTree) := ((pins t z).pass slide).pass intact
def bill (t z : CutTree) := (copies t z).pass same

theorem exactPins (t z : CutTree) :
    Balance (book t) (book z) (pins t z) ∧ Sound stationary (pins t z) :=
  ⟨(exactSweep ..).1,(exactSweep ..).2.1⟩

theorem exactCopies (t z : CutTree) :
    Balance (book t) (book z) (copies t z) ∧
    Sound intact (copies t z) ∧ Closed intact (copies t z) := by
  obtain ⟨a,b⟩ := exactPins t z
  refine ⟨(a.pass _).pass _,?_,Tally.closed _ intact⟩
  intro x y e
  rcases List.mem_append.mp e with e | e
  · rcases List.mem_append.mp e with e | e
    · exact decide_eq_true (congrArg Token.tree (of_decide_eq_true (b _ _ e)))
    · have v := (exactSweep slide (pins t z).lost (pins t z).born).2.1 _ _ e
      have eq : x.push 1 = y := of_decide_eq_true v
      exact decide_eq_true ((show x.tree = (x.push 1).tree from rfl).trans (congrArg Token.tree eq))
  exact (exactSweep intact ((pins t z).pass slide).lost
    ((pins t z).pass slide).born).2.1 _ _ e

theorem balance (t z : CutTree) : Balance (book t) (book z) (bill t z) :=
  (exactCopies t z).1.pass _

theorem sound (a : (x,y) ∈ (bill t z).pairs) : x.key = y.key := by
  have s : Sound same (bill t z) := by
    apply (exactCopies t z).2.1.pass
    intro u v h
    exact decide_eq_true (CutTree.cut.inj (of_decide_eq_true h)).1
  exact of_decide_eq_true (s x y a)

theorem full (a : x ∈ (bill t z).lost) (b : y ∈ (bill t z).born) : x.key ≠ y.key :=
  fun e => (Tally.closed _ same) _ a _ b (decide_eq_true e)

theorem stay (a : x ∈ book t) (b : x ∈ book z) : (x,x) ∈ (bill t z).pairs := by
  have v : (x,x) ∈ (pins t z).pairs :=
    forcePair a b (decide_eq_true rfl) (fun _ h => (of_decide_eq_true h).symm)
      (fun _ h => of_decide_eq_true h)
  exact Tally.keeps (Tally.keeps (Tally.keeps v _) _) _

end StockSponsor.Live.Gentzen.Inventory
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Inventory
open RichGentzen
open RichGentzen.Internal (CutTree)
open Frontier.FixedSite (atSub branch)
open Frontier.FixedSite renaming seen → observes
open Printed (cuts)
variable {t z u v : CutTree} {α : E} {l : List Nat} {i j : Nat}
variable {x y : Token} {p q : List Token}

def count (α : E) (t : CutTree) := total Token.key α (book t)

theorem exactIntact (t z u : CutTree) :
    total Token.tree u (copies t z).lost =
      total Token.tree u (book t) - total Token.tree u (book z) ∧
    total Token.tree u (copies t z).born =
      total Token.tree u (book z) - total Token.tree u (book t) := by
  obtain ⟨b,h,v⟩ := exactCopies t z
  exact b.optimal (fun x y e => of_decide_eq_true (h x y e))
    (fun x a y c d => v x a y c (decide_eq_true d)) _

theorem exactLoss (t z : CutTree) (α : E) :
    total Token.key α (bill t z).lost = count α t - count α z ∧
    total Token.key α (bill t z).born = count α z - count α t :=
  (balance t z).optimal (fun _ _ e => sound e) (fun _ a _ b => full a b) α

theorem unavoidable {d : Tally Token} (a : Balance (book t) (book z) d)
    (h : Sound same d) (α : E) :
    total Token.key α (bill t z).lost ≤ total Token.key α d.lost ∧
    total Token.key α (bill t z).born ≤ total Token.key α d.born :=
  (balance t z).least a (fun _ _ e => sound e) (fun _ b _ c => full b c)
    (fun x y e => of_decide_eq_true (h x y e)) α

theorem drop (a : x ∈ (bill t z).lost) : count x.key z < count x.key t := by
  have e := (positive (key:=Token.key)).mpr ⟨x,a,rfl⟩
  rw [(exactLoss ..).1] at e
  omega

theorem inventory (t z : CutTree) :
    cuts t = (bill t z).pairs.length + (bill t z).lost.length ∧
    cuts z = (bill t z).pairs.length + (bill t z).born.length := by
  have b := balance t z
  simpa only [size,List.length_append,List.length_map] using
    And.intro b.left.length_eq b.right.length_eq

#print axioms exactLoss
#print axioms drop
end StockSponsor.Live.Gentzen.Inventory
