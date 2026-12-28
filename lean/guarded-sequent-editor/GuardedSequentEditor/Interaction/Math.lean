import GuardedSequentEditor.Interaction.IndexedFull
set_option autoImplicit false
set_option warningAsError true
namespace StockReadyMath

universe u
variable {α : Type u} {f : α → Option α}

inductive Path (f : α → Option α) : α → α → Nat → Type u where
  | nil (x : α) : Path f x x 0
  | cons {x y z : α} {n : Nat} :
      f x = some y → Path f y z n → Path f x z (n+1)

inductive Zig (f : α → Option α) : α → α → Nat → Type u where
  | nil (x : α) : Zig f x x 0
  | forth {x y z : α} {n : Nat} :
      f x = some y → Zig f y z n → Zig f x z (n+1)
  | back {x y z : α} {n : Nat} :
      f y = some x → Zig f y z n → Zig f x z (n+1)

def Path.last {a b c : α} {n : Nat}
    (p : Path f a b n) (h : f b = some c) : Path f a c (n+1) :=
  match p with
  | .nil _ => .cons h (.nil c)
  | .cons g q => .cons g (q.last h)
termination_by structural p

structure Valley (f : α → Option α) (a b : α) (n : Nat) where
  meet : α
  l : Nat
  r : Nat
  budget : l+r ≤ n
  left : Path f a meet l
  right : Path f b meet r

def extendBack {x y z c : α} {n l r : Nat} (hy : f y = some x)
    (L : Path f y c l) (R : Path f z c r) (le : l+r ≤ n) : Valley f x z (n+1) :=
  match L with
  | .nil _ =>
      have budget : 0+(r+1) ≤ n+1 := by
        rw [Nat.zero_add] at le ⊢
        exact Nat.succ_le_succ le
      ⟨x,0,r+1,budget,.nil x,R.last hy⟩
  | .cons (y := w) (n := m) hw p =>
      have heq : w = x := Option.some.inj (hw.symm.trans hy)
      have budget : m+r ≤ n+1 :=
        Nat.le_trans (Nat.add_le_add_right (Nat.le_succ m) r)
          (Nat.le_trans le (Nat.le_succ n))
      ⟨c,m,r,budget,heq ▸ p,R⟩

def Zig.valley {a b : α} {n : Nat} (p : Zig f a b n) : Valley f a b n :=
  match p with
  | .nil x => ⟨x,0,0,Nat.le_refl 0,.nil x,.nil x⟩
  | .forth hx q =>
      let v := q.valley
      have budget : v.l+1+v.r ≤ _ := by
        rw [Nat.add_right_comm v.l 1 v.r]
        exact Nat.succ_le_succ v.budget
      ⟨v.meet,v.l+1,v.r,budget,.cons hx v.left,v.right⟩
  | .back hy q =>
      let v := q.valley
      extendBack hy v.left v.right v.budget
termination_by structural p

theorem Path.rigid {a b : α} {n : Nat} (h : f a = none) (p : Path f a b n) :
    a = b ∧ n = 0 := by
  cases p with
  | nil _ => exact ⟨rfl,rfl⟩
  | cons hx _ => rw [h] at hx; cases hx

def Zig.toRigid {a b : α} {n : Nat} (h : f b = none) (p : Zig f a b n) :
    {w : Sigma fun l => Path f a b l // w.1 ≤ n} := by
  obtain ⟨c,l,r,le,L,R⟩ := p.valley
  have hb := (R.rigid h).1
  have hr := (R.rigid h).2
  subst c
  subst r
  exact ⟨⟨l,L⟩,by simpa using le⟩

open RichGentzen
def rootBeta : E → Option E
  | .ap (.abs _ a) t => some (E.plug t 0 a)
  | _ => none

def betaSeed {s : Nat} {a t : E} :
    Zig rootBeta (.ap (.abs s a) t) (E.plug t 0 a) 1 :=
  .forth rfl (.nil _)

#print axioms Zig.valley
#print axioms Zig.toRigid
#print axioms betaSeed


theorem betaKind {k s : Nat} {a t : E}
    (h : (.ap (.abs s a) t : E).kind k [] = some .fm) :
    (E.plug t 0 a).kind k [] = some .fm := by
  have wf := OK.ofCheck h
  cases wf with
  | ap hf ht =>
      cases hf with
      | abs _ hb => exact (Internal.opened hb ht).check


open StockIndexedCutTree RichGentzen.Signed
def liftRead {F : Frame} {r : Role} {s : Signed} (h : Read F r s) (b : Row) :
    Read (b::F) r s :=
  ⟨h.slot+1, by simpa using h.hit⟩


end StockReadyMath

namespace StockReadyAll
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockIndexedCutTree.Full (ILine)
open StockReadyMath (Path Zig rootBeta)
def lineLift {k : Nat} {C : Frame} {x y : E} (d : ILine k C x y) (b : Row) :
    ILine k (b::C) x y :=
  match d with
  | .hyp p q h => .hyp p q (StockReadyMath.liftRead h b)
  | .refl p h => .refl p h
  | .sym e => .sym (lineLift e b)
  | .trans e q => .trans (lineLift e b) (lineLift q b)
  | .succ e => .succ (lineLift e b)
  | .add e q => .add (lineLift e b) (lineLift q b)
  | .mul e q => .mul (lineLift e b) (lineLift q b)
  | .inj p q e => .inj p q (lineLift e b)
  | .addZ p h => .addZ p h
  | .addS p q h j => .addS p q h j
  | .mulZ p h => .mulZ p h
  | .mulS p q h j => .mulS p q h j
termination_by structural d

def appendZig {a b c : E} {l r : Nat}
    (p : Zig rootBeta a b l) (q : Zig rootBeta b c r) : Zig rootBeta a c (r+l) :=
  match p with
  | .nil _ => q
  | .forth e t => .forth e (appendZig t q)
  | .back e t => .back e (appendZig t q)
termination_by structural p

def reverseZig {a b : E} {n : Nat} (p : Zig rootBeta a b n) : Zig rootBeta b a n :=
  match p with
  | .nil x => .nil x
  | .forth e t => (Nat.add_comm 1 _) ▸ appendZig (reverseZig t) (.back e (.nil _))
  | .back e t => (Nat.add_comm 1 _) ▸ appendZig (reverseZig t) (.forth e (.nil _))
termination_by structural p

def pathZig {x y : E} {n : Nat} (p : Path rootBeta x y n) : Zig rootBeta x y n :=
  match p with
  | .nil z => .nil z
  | .cons e q => .forth e (pathZig q)
termination_by structural p

theorem rigidEq {a b : E} {n : Nat}
    (p : Zig rootBeta a b n) (A : rootBeta a = none) (B : rootBeta b = none) : a = b :=
  let v := p.valley
  (v.left.rigid A).1.trans ((v.right.rigid B).1.symm)


def newRole (C : Frame) (r : Role) (side : Nat) : Role :=
  ⟨r.source, List.replicate ((C.foldl (fun n row => max n row.role.localPath.length) 0)+1) side⟩

structure BetaHead (a b : E) where
  s : Nat
  body : E
  arg : E
  fromEq : a = .ap (.abs s body) arg
  toEq : b = E.plug arg 0 body

def betaHead {a b : E} (h : rootBeta a = some b) : BetaHead a b := by
  cases a <;> try contradiction
  case ap f t =>
    cases f <;> try contradiction
    case abs s body =>
      exact ⟨s,body,t,rfl,(Option.some.inj h).symm⟩


end StockReadyAll
