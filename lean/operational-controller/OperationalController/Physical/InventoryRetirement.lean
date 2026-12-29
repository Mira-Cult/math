import OperationalController.Physical.InventoryCharge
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

def next? (Y : Move k) (x : Token) :=
  ((account Y).pairs.find? (fun p => decide (p.1 = x))).map Prod.snd

theorem hasNext : next? Y x = some y ↔ (x,y) ∈ (account Y).pairs := by
  rw [next?,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨a,b⟩,e,rfl⟩
    have t := List.find?_some e
    have h : a = x := of_decide_eq_true t
    subst x
    exact List.mem_of_find?_eq_some e
  intro a
  cases e : (account Y).pairs.find? (fun p => decide (p.1 = x)) with
  | none => exact (List.find?_eq_none.mp e _ a (decide_eq_true rfl)).elim
  | some p =>
    rcases p with ⟨u,b⟩
    have t := List.find?_some e
    have h : u = x := of_decide_eq_true t
    subst u
    exact ⟨_,rfl,(precise Y).functional (unique _) (List.mem_of_find?_eq_some e) a⟩

theorem noNext (a : x ∈ book (before Y)) :
    next? Y x = none ↔ Charge Y x := by
  constructor
  · intro h
    rcases (precise Y).left_cases a with ⟨y,b⟩|b
    · rw [hasNext.mpr b] at h
      contradiction
    exact charge b
  intro e
  cases h : next? Y x with
  | none => rfl
  | some y => exact ((precise Y).exclusive (unique _) (hasNext.mp h) e.occurs).elim

inductive Thread : Token → List (Move k) → Token → Prop where
  | nil (x : Token) : Thread x [] x
  | cons {x y z : Token} {Y : Move k} {s : List (Move k)} :
      (x,y) ∈ (account Y).pairs → Thread y s z → Thread x (Y::s) z

theorem Thread.pivot (e : Thread x s y) : x.key = y.key := by
  induction e with
  | nil => rfl
  | cons a _ ih => exact (transfer a).trans ih

theorem Thread.reverse (e : Thread x s d) (b : Thread y s d) : x = y := by
  induction e generalizing y with
  | nil => cases b; rfl
  | @cons x v _ Y s a _ ih =>
    cases b with
    | @cons _ u _ _ _ p q =>
      cases ih q
      exact (precise Y).injective (unique _) a p

theorem Thread.forward (e : Thread d s x) (b : Thread d s y) : x = y := by
  induction e generalizing y with
  | nil => cases b; rfl
  | @cons _ _ _ Y _ a _ ih =>
    cases b with
    | cons p q =>
      cases (precise Y).functional (unique _) a p
      exact ih q

theorem Thread.split (e : Thread x (s ++ r) y) :
    ∃ z, Thread x s z ∧ Thread z r y := by
  induction s generalizing x with
  | nil => exact ⟨_,.nil _,e⟩
  | cons Y s ih =>
    cases e with
    | cons a q =>
      obtain ⟨z,f,g⟩ := ih q
      exact ⟨z,.cons a f,g⟩

theorem Thread.off (e : Thread x (Y::s) y) (h : ¬ place Y <+: x.path) :
    Thread x s y := by
  cases e with
  | cons a v =>
    cases (precise Y).functional (unique _) (fixed ((precise Y).partner a).1 h) a
    exact v

#print axioms next?
#print axioms hasNext
#print axioms noNext
#print axioms Thread.pivot
#print axioms Thread.reverse
#print axioms Thread.forward
#print axioms Thread.split
#print axioms Thread.off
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

def later (r : Nat × Token) := (r.1+1,r.2)

def due : List (Move k) → Token → Nat × Token
  | [],x => (0,x)
  | Y::s,x => match next? Y x with
    | none => (0,x)
    | some y => later (due s y)

structure Settled (x : Token) (s : List (Move k)) (n : Nat) (y : Token) : Prop where
  trace : Thread x (s.take n) y
  charged : ∃ Y, s[n]? = some Y ∧ Charge Y y

theorem issued (e : Ordinary a t s z) (h : cuts z = 0) (b : x ∈ book t) :
    Settled x s (due s x).1 (due s x).2 := by
  induction e generalizing x with
  | nil =>
    rw [vacant h] at b
    contradiction
  | @step Y s t _ _ ih =>
    rw [due]
    cases g : next? Y x with
    | none => exact ⟨.nil _,Y,rfl,(noNext b).mp g⟩
    | some y =>
      have v := hasNext.mp g
      have u := ih h ((precise Y).partner v).2
      exact ⟨.cons v u.trace,u.charged⟩

theorem Settled.bound (e : Settled x s n y) : n < s.length := by
  obtain ⟨_,v,_⟩ := e.charged
  exact (List.getElem?_eq_some_iff.mp v).elim (fun h _ => h)

theorem Settled.actual (e : Settled x s n y) (g : s[n]? = some Y) : Charge Y y := by
  obtain ⟨V,v,a⟩ := e.charged
  cases Option.some.inj (v.symm.trans g)
  exact a

theorem Settled.exact (e : Settled x s n y) : due s x = (n,y) := by
  induction s generalizing n x with
  | nil => exact (Nat.not_lt_zero _ e.bound).elim
  | cons Y s ih =>
    obtain ⟨b,V,g,u⟩ := e
    cases n with
    | zero =>
      cases b
      cases Option.some.inj g
      rw [due,(noNext ((precise _).lost u.occurs)).mpr u]
    | succ n =>
      rw [List.take_succ_cons] at b
      cases b with
      | cons h v =>
        simp only [due,hasNext.mpr h,ih ⟨v,V,g,u⟩]
        rfl

theorem distinctSlots (e : Ordinary a t s z) (h : cuts z = 0)
    (b : x ∈ book t) (c : y ∈ book t) (f : due s x = due s y) : x = y := by
  have p := (issued e h b).trace
  rw [f] at p
  exact p.reverse (issued e h c).trace

theorem startsLater (e : Ordinary a t (Y::s) z) (h : cuts z = 0)
    (g : (x,y) ∈ (account Y).pairs) :
    due (Y::s) x = later (due s y) ∧
    0 < (due (Y::s) x).1 ∧ Settled y s (due s y).1 (due s y).2 := by
  cases e with
  | step _ a =>
    rw [due,hasNext.mpr g]
    exact ⟨rfl,Nat.succ_pos _,issued a h ((precise Y).partner g).2⟩

#print axioms due
#print axioms issued
#print axioms Settled.bound
#print axioms Settled.actual
#print axioms Settled.exact
#print axioms distinctSlots
#print axioms startsLater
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

abbrev Slot := Nat × Token
def now (x : Token) : Slot := (0,x)

def slots (f : Move k → List Token) : List (Move k) → List Slot
  | [] => []
  | Y::s => (f Y).map now ++ (slots f s).map later

def losses (s : List (Move k)) := slots (fun Y => (account Y).lost) s
def entries (t : CutTree) (s : List (Move k)) :=
  (book t).map now ++ (slots (fun Y => (account Y).born) s).map later

def pay (s : List (Move k)) (p : Slot) : Slot :=
  let f := due (s.drop p.1) p.2
  (f.1 + p.1,f.2)

theorem now_map (l : List Token) :
    (l.map now).map (pay s) = l.map (due s) := by
  rw [List.map_map]
  rfl

theorem later_map (L : List Slot) :
    (L.map later).map (pay (Y::s)) = (L.map (pay s)).map later := by
  simp only [List.map_map]
  rfl

theorem enter {f : Move k → List Token} :
    (n,x) ∈ slots f s ↔ ∃ Y, s[n]? = some Y ∧ x ∈ f Y := by
  induction s generalizing n with
  | nil => simp [slots]
  | cons Y s ih =>
    cases n <;> simp [slots,now,later,ih]

theorem timestamp : (n,x) ∈ losses s ↔ ∃ Y, s[n]? = some Y ∧ Charge Y x := by
  rw [losses,enter]
  exact ⟨fun ⟨Y,a,b⟩ => ⟨Y,a,charge b⟩,fun ⟨Y,a,b⟩ => ⟨Y,a,b.occurs⟩⟩

theorem dated {f : Move k → List Token} (b : ∀ Y, (f Y).Nodup) (s : List (Move k)) :
    (slots f s).Nodup := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons Y s ih =>
    rw [slots]
    refine List.nodup_append.mpr ⟨List.Pairwise.map _ ?_ (b _),List.Pairwise.map _ ?_ ih,?_⟩
    · intro x y e h
      exact e (congrArg Prod.snd h)
    · rintro ⟨i,x⟩ ⟨j,y⟩ b h
      apply b
      have r := Prod.mk.inj h
      exact Prod.ext (Nat.succ.inj r.1) r.2
    · intro x e y g h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
      exact Nat.zero_ne_add_one _ (congrArg Prod.fst h)

theorem uniqueLoss (s : List (Move k)) : (losses s).Nodup :=
  dated (fun Y => (List.nodup_append.mp ((precise Y).left.nodup_iff.mp (unique _))).2.1) s

#print axioms pay
#print axioms enter
#print axioms timestamp
#print axioms uniqueLoss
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

theorem carry (Y : Move k) (s : List (Move k)) :
    ((book (before Y)).map (due (Y::s)) ++ ((account Y).born.map (due s)).map later).Perm
      ((account Y).lost.map now ++ ((book (nextView Y)).map (due s)).map later) := by
  have e := precise Y
  have a := (e.left.trans List.perm_append_comm).map (due (Y::s))
  have b := (e.right.map (due s)).map later
  have g : (account Y).lost.map (due (Y::s)) = (account Y).lost.map now := by
    apply List.map_congr_left
    intro x h
    rw [due,(noNext (e.lost h)).mpr (charge h)]
    rfl
  have f : ((account Y).pairs.map Prod.fst).map (due (Y::s)) =
      (((account Y).pairs.map Prod.snd).map (due s)).map later := by
    simp only [List.map_map]
    apply List.map_congr_left
    rintro ⟨x,y⟩ h
    simp only [Function.comp_apply,due,hasNext.mpr h]
  rw [List.map_append,g,f] at a
  rw [List.map_append,List.map_append] at b
  apply (a.append_right _).trans
  rw [List.append_assoc]
  exact (b.symm.append_left _)

theorem wholeLedger (e : Ordinary a t s z) (h : cuts z = 0) :
    ((entries t s).map (pay s)).Perm (losses s) := by
  induction e with
  | nil => simp [entries,vacant h,slots,losses]
  | @step Y s t _ _ ih =>
    have i := ih h
    rw [entries,List.map_append,now_map] at i
    rw [entries,slots,List.map_append,now_map,later_map,List.map_append,now_map,
      List.map_append,←List.append_assoc]
    apply ((carry Y s).append_right _).trans
    rw [List.append_assoc,←List.map_append]
    exact (i.map later).append_left _

theorem noReuse {p q : Slot} (e : Ordinary a t s z) (h : cuts z = 0)
    (u : p ∈ entries t s) (v : q ∈ entries t s) (b : pay s p = pay s q) : p = q :=
  injMap ((wholeLedger e h).nodup_iff.mpr (uniqueLoss s)) u v b

theorem onto (e : Ordinary a t s z) (h : cuts z = 0) (v : s[n]? = some Y)
    (b : Charge Y x) : ∃ p ∈ entries t s, pay s p = (n,x) :=
  List.mem_map.mp ((wholeLedger e h).mem_iff.mpr (timestamp.mpr ⟨_,v,b⟩))

theorem every (e : Ordinary a t s z) (h : cuts z = 0) {p : Slot} (u : p ∈ entries t s) :
    ∃ Y, s[(pay s p).1]? = some Y ∧ Charge Y (pay s p).2 := by
  apply timestamp.mp
  exact (wholeLedger e h).mem_iff.mp (List.mem_map_of_mem u)

#print axioms carry
#print axioms wholeLedger
#print axioms noReuse
#print axioms onto
#print axioms every
end StockSponsor.Live.Gentzen.Inventory
