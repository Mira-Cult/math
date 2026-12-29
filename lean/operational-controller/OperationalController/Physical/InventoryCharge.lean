import OperationalController.Physical.InventoryMatching
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Inventory
open RichGentzen
open RichGentzen.Internal (CutTree)
open Frontier.FixedSite (atSub branch)
open Frontier.FixedSite renaming seen → observes
open Printed (cuts)
variable {t z u v : CutTree} {α : E} {l : List Nat} {i j : Nat}
variable {x y : Token} {p q : List Token}
variable {L M : Zipper}

theorem descendCount (i : Nat) (p : List Token) (α : E) :
    total Token.key α (down i p) = total Token.key α p := by
  rw [total,down,List.map_map]
  rfl

theorem sideCount (p q : List Token) (α : E) :
    total Token.key α (both p q) = total Token.key α p + total Token.key α q := by
  rw [both,←descendCount 0 p,←descendCount 1 q]
  simp only [total,List.map_append,List.count_append]

theorem headCount (x : Token) (p : List Token) (α : E) :
    total Token.key α (x::p) = total Token.key α p + (if x.key == α then 1 else 0) := by
  rw [total,List.map_cons,List.count_cons]
  rfl

theorem outerCount (e : Outer) (t z : CutTree) (α : E) :
    count α (e.put t) + count α z = count α (e.put z) + count α t := by
  cases e <;> simp only [count,Outer.put,book,headCount,sideCount,descendCount] <;> omega

theorem inside (L : Zipper) (t z : CutTree) (α : E) :
    count α (Zipper.put L t) + count α z = count α (Zipper.put L z) + count α t := by
  induction L with
  | nil => exact Nat.add_comm _ _
  | cons e L ih =>
    have h := outerCount e (Zipper.put L t) (Zipper.put L z) α
    change count α (e.put (Zipper.put L t)) + count α z = count α (e.put (Zipper.put L z)) + count α t
    omega

theorem context (L : Zipper) (t z : CutTree) (α : E) :
    total Token.key α (bill (Zipper.put L t) (Zipper.put L z)).lost =
      total Token.key α (bill t z).lost ∧
    total Token.key α (bill (Zipper.put L t) (Zipper.put L z)).born =
      total Token.key α (bill t z).born := by
  have h := inside L t z α
  have g := exactLoss (Zipper.put L t) (Zipper.put L z) α
  have a := exactLoss t z α
  omega

theorem outside (h : Frontier.FixedSite.Open L) (a : x ∈ book (Zipper.put L t))
    (b : ¬ Zipper.path L <+: x.path) (z : CutTree) :
    (x,x) ∈ (bill (Zipper.put L t) (Zipper.put L z)).pairs :=
  stay a (lookup_iff.mpr (Frontier.FixedSite.frozen h (lookup_iff.mp a) True.intro b z))

theorem localized (h : Frontier.FixedSite.Open L)
    (b : x ∈ (bill (Zipper.put L t) (Zipper.put L z)).lost) :
    Zipper.path L <+: x.path ∧ count x.key z < count x.key t := by
  have e := drop b
  have v := inside L t z x.key
  refine ⟨?_,by omega⟩
  apply Classical.byContradiction
  intro d
  have a := balance (Zipper.put L t) (Zipper.put L z)
  exact a.exclusive (unique _) (outside h (a.lost b) d z) b

#print axioms outerCount
#print axioms inside
#print axioms context
#print axioms outside
#print axioms localized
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
open Bare (Move Plan Strategy)
open Bare.Discharge (before changes_iff)
open Bare.Discharge renaming after → nextView
open Frontier.FixedSite (AtCommand atCommand Ordinary ordinaryBoard ordinaryRound)
variable {k n m : Nat} {a : Input k} {Y V : Move k}
  {s r : List (Move k)} {d : Token}
variable {L M : Zipper} {w : Address}

def lift (l : List Nat) (x : Token) := { x with path := l ++ x.path }
def rim (l : List Nat) (t : CutTree) := (book t).filter (fun x => decide (¬ l <+: x.path))

theorem lift_inj (h : lift l x = lift l y) : x = y := by
  cases x
  cases y
  simp only [lift,Token.mk.injEq] at h ⊢
  exact ⟨List.append_cancel_left h.1,h.2⟩

theorem rim_iff : x ∈ rim l t ↔ x ∈ book t ∧ ¬ l <+: x.path := by
  rw [rim,List.mem_filter,decide_eq_true_eq]

theorem lift_iff : lift (Zipper.path L) x ∈ book (Zipper.put L t) ↔ x ∈ book t := by
  rw [lookup_iff,lookup_iff]
  exact congrArg (fun a => a = some x.tree) (Frontier.FixedSite.below L t x.path)
    |> Iff.of_eq

theorem rim_eq (e : Frontier.FixedSite.Open L) (t z : CutTree) :
    (rim (Zipper.path L) (Zipper.put L t)).Perm (rim (Zipper.path L) (Zipper.put L z)) := by
  apply (List.perm_ext_iff_of_nodup
    ((unique _).sublist (List.filter_sublist)) ((unique _).sublist (List.filter_sublist))).mpr
  intro x
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨lookup_iff.mpr (Frontier.FixedSite.frozen e (lookup_iff.mp a) True.intro b z),b⟩
  rintro ⟨a,b⟩
  exact ⟨lookup_iff.mpr (Frontier.FixedSite.frozen e (lookup_iff.mp a) True.intro b t),b⟩

theorem partition (L : Zipper) (t : CutTree) :
    (book (Zipper.put L t)).Perm
      (rim (Zipper.path L) (Zipper.put L t) ++ (book t).map (lift (Zipper.path L))) := by
  have b := unique (Zipper.put L t)
  apply (List.perm_ext_iff_of_nodup b _).mpr
  · intro x
    rw [List.mem_append,rim_iff]
    constructor
    · intro a
      by_cases e : Zipper.path L <+: x.path
      · obtain ⟨r,f⟩ := e
        let y := {x with path := r}
        have q : lift (Zipper.path L) y = x := by simp [lift,y,f]
        exact .inr (List.mem_map.mpr ⟨y,lift_iff.mp (q.symm ▸ a),q⟩)
      exact .inl ⟨a,e⟩
    rintro (⟨a,_⟩|a)
    · exact a
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp a
    exact lift_iff.mpr m
  · refine List.nodup_append.mpr ⟨b.sublist List.filter_sublist,
      List.Pairwise.map _ (fun _ _ h g => h (lift_inj g)) (unique _),?_⟩
    intro x a y m g
    obtain ⟨y,q,rfl⟩ := List.mem_map.mp m
    subst x
    exact (rim_iff.mp a).2 (List.prefix_append _ _)

#print axioms lift_iff
#print axioms rim_eq
#print axioms partition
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
open Bare (Move Plan Strategy)
open Bare.Discharge (before changes_iff)
open Bare.Discharge renaming after → nextView
open Frontier.FixedSite (AtCommand atCommand Ordinary ordinaryBoard ordinaryRound)
variable {k n m : Nat} {a : Input k} {Y V : Move k}
  {s r : List (Move k)} {d : Token}
variable {L M : Zipper} {w : Address}

def mount (l : List Nat) (t : CutTree) (a : Tally Token) : Tally Token where
  pairs := (rim l t).map (fun x => (x,x)) ++
    a.pairs.map (fun q => (lift l q.1,lift l q.2))
  lost := a.lost.map (lift l)
  born := a.born.map (lift l)

theorem mounted (e : Frontier.FixedSite.Open L) (t z : CutTree) :
    Balance (book (Zipper.put L t)) (book (Zipper.put L z))
      (mount (Zipper.path L) (Zipper.put L t) (bill t z)) := by
  have h : ∀ (l : List Token), l.map (fun x => x) = l := List.map_id
  have b := balance t z
  constructor
  · apply (partition L t).trans
    have f := (b.left.map (lift (Zipper.path L))).append_left (rim (Zipper.path L) (Zipper.put L t))
    simpa only [mount,List.map_append,List.map_map,Function.comp_def,List.append_assoc,
      h] using f
  · apply (partition L z).trans
    have f := (rim_eq e z t).append (b.right.map (lift (Zipper.path L)))
    simpa only [mount,List.map_append,List.map_map,Function.comp_def,List.append_assoc,
      h] using f

def place (Y : Move k) := ((Display.physical Y.board.sheet Y.op.1).getD []).map Bool.toNat
def atPlace (Y : Move k) (t : CutTree) := (atSub t (place Y)).getD t
def account (Y : Move k) := mount (place Y) (before Y)
  (bill (atPlace Y (before Y)) (atPlace Y (nextView Y)))

theorem position (g : AtCommand Y.board Y.op Y.next w L t z) :
    place Y = Zipper.path L := by
  rw [place,g.actual,g.path]
  rfl

theorem actual (g : AtCommand Y.board Y.op Y.next w L t z) :
    account Y = mount (Zipper.path L) (Zipper.put L t) (bill t z) := by
  rw [account,atPlace,atPlace,position g,before,nextView,g.before,g.after,
    Frontier.FixedSite.here,Frontier.FixedSite.here]
  rfl

theorem precise (Y : Move k) : Balance (book (before Y)) (book (nextView Y)) (account Y) := by
  obtain ⟨_,_,_,_,g⟩ := atCommand Y.board Y.next
  rw [actual g,before,nextView,g.before,g.after]
  exact mounted g.legal _ _

theorem fixed (a : x ∈ book (before Y)) (b : ¬ place Y <+: x.path) :
    (x,x) ∈ (account Y).pairs :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x,rim_iff.mpr ⟨a,b⟩,rfl⟩)

theorem lifted (a : AtCommand Y.board Y.op Y.next w L t z) (b : (x,y) ∈ (bill t z).pairs) :
    (lift (Zipper.path L) x,lift (Zipper.path L) y) ∈ (account Y).pairs := by
  rw [actual a]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(x,y),b,rfl⟩)

#print axioms mounted
#print axioms account
#print axioms actual
#print axioms precise
#print axioms fixed
#print axioms lifted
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
open Bare (Move Plan Strategy)
open Bare.Discharge (before changes_iff)
open Bare.Discharge renaming after → nextView
open Frontier.FixedSite (AtCommand atCommand Ordinary ordinaryBoard ordinaryRound)
variable {k n m : Nat} {a : Input k} {Y V : Move k}
  {s r : List (Move k)} {d : Token}
variable {L M : Zipper} {w : Address}

theorem transfer (b : (x,y) ∈ (account Y).pairs) : x.key = y.key := by
  unfold account mount at b
  rcases List.mem_append.mp b with e | e
  · obtain ⟨_,_,u⟩ := List.mem_map.mp e
    cases u
    rfl
  obtain ⟨⟨_,_⟩,a,h⟩ := List.mem_map.mp e
  cases h
  have c := sound a
  exact c

theorem separate (b : x ∈ (account Y).lost) (e : y ∈ (account Y).born) : x.key ≠ y.key := by
  obtain ⟨_,f,rfl⟩ := List.mem_map.mp b
  obtain ⟨_,g,rfl⟩ := List.mem_map.mp e
  have c := full f g
  exact c

theorem exactAccount (Y : Move k) (α : E) :
    total Token.key α (account Y).lost = count α (before Y) - count α (nextView Y) ∧
    total Token.key α (account Y).born = count α (nextView Y) - count α (before Y) :=
  (precise Y).optimal (fun _ _ e => transfer e) (fun _ a _ b => separate a b) α

theorem forced {e : Tally Token} (b : Balance (book (before Y)) (book (nextView Y)) e)
    (c : Sound same e) (α : E) :
    total Token.key α (account Y).lost ≤ total Token.key α e.lost ∧
    total Token.key α (account Y).born ≤ total Token.key α e.born :=
  (precise Y).least b (fun _ _ h => transfer h) (fun _ f _ g => separate f g)
    (fun x y a => of_decide_eq_true (c x y a)) α

structure Charge (Y : Move k) (x : Token) : Prop where
  occurs : x ∈ (account Y).lost
  alters : Printed.Alters Y.job Y.op
  changes : before Y ≠ nextView Y
  lower : count x.key (nextView Y) < count x.key (before Y)
  whole : count x.key Y.dst < count x.key Y.src
  localizes : ∃ w M v y u, AtCommand Y.board Y.op Y.next w M v y ∧
    Zipper.atPath Y.src (Zipper.path (Y.port++M)) = some (Y.port++M,v) ∧
    Zipper.atPath Y.dst (Zipper.path (Y.port++M)) = some (Y.port++M,y) ∧
    x = lift (Zipper.path M) u ∧ u ∈ (bill v y).lost ∧
    atSub v u.path = some x.tree ∧ atSub y u.path ≠ some x.tree ∧
    count x.key y < count x.key v ∧
    total Token.key x.key (account Y).lost = count x.key v - count x.key y

theorem charge (h : x ∈ (account Y).lost) : Charge Y x := by
  have c := (positive (key:=Token.key)).mpr ⟨x,h,rfl⟩
  rw [(exactAccount ..).1] at c
  have e : count x.key (nextView Y) < count x.key (before Y) := by omega
  have b : before Y ≠ nextView Y := by intro g; rw [g] at e; exact Nat.lt_irrefl _ e
  obtain ⟨w,M,v,y,a⟩ := atCommand Y.board Y.next
  refine ⟨h,(changes_iff _).2.2.mp ((changes_iff _).1.mpr b),b,e,?_,w,M,v,y,?_⟩
  · have g := inside Y.port (before Y) (nextView Y) x.key
    change count x.key (Zipper.put Y.port (nextView Y)) <
      count x.key (Zipper.put Y.port (before Y))
    omega
  · rw [actual a] at h
    obtain ⟨u,f,rfl⟩ := List.mem_map.mp h
    have q := balance v y
    have j : atSub y u.path ≠ some u.tree :=
      fun p => q.exclusive (unique _) (stay (q.lost f) (lookup_iff.mpr p)) f
    have dec := drop f
    refine ⟨u,a,?_,?_,rfl,f,lookup_iff.mp (q.lost f),j,dec,?_⟩
    · rw [Move.src,a.before,←Zipper.append,Zipper.get]
    · rw [Move.dst,a.after,←Zipper.append,Zipper.get]
    · rw [(exactAccount ..).1,before,nextView,a.before,a.after]
      have d := inside M v y (lift (Zipper.path M) u).key
      omega

#print axioms transfer
#print axioms exactAccount
#print axioms forced
#print axioms charge
end StockSponsor.Live.Gentzen.Inventory
