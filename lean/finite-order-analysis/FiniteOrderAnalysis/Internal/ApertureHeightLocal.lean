import FiniteOrderAnalysis.Internal.ApertureHeightBoardScope

/-! The local proof obligations. None mentions Safe, Good, named
environments or induction hypotheses. A model implementation must
validate them for arbitrary result and stack codes. A universally
closed continuation test, for example, can take run x k to mean
that the encoded state belongs to the test. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store vmax} {d h s t z : Nat} {i j u f l x : N} {r : Bool} {c : Hue vmax} {m : Link}

structure Data (vmax : Nat) where
  guard : Nat → Link → Bool → N → N
  tag : Hue vmax → Nat → N → N
  arr : Nat → Nat → Bool → N → N
  paired : Nat → Nat → Bool → N → N
  num : N → Bool → N
  iter : N → N → N
  clos : N → N → N
  cons : N → N → N
  moved : N → N
  nil : N
  dot : N
  gate : N → N

def wrap (a : Data vmax) (d : Nat) (x : N) := a.guard d (.shift 0) false x

def Closed (o : Ops vmax) (f : N) := ∀ c i u, ¬o.atom c f i u

structure Faces (M : Henkin (vmax+3)) (o : Ops vmax) (a : Data vmax) : Prop where
  retag : ∀ c h m r f j u, o.atom c (a.guard h m r f) j u →
    ∃ i, o.atom c f i u ∧ Move M r c m i j ∧ (∀ n : Fin (vmax+1), c = n.succ → Move M r n.castSucc m .zero .zero)
  offCall : ∀ m r f x k, Done o (.call (a.guard 0 m r f)) x k
  offOpen : ∀ m r f k, Done o .opening (a.guard 0 m r f) k
  toCall : ∀ h m r f x k,
    Done o (.call f) (a.guard h m (!r) x) (o.push (.transport h m r) k) →
    Done o (.call (a.guard (h+1) m r f)) x k
  toOpen : ∀ h m r f k,
    Done o .opening f (o.push (.transport h (.lift none m) r) k) →
    Done o .opening (a.guard (h+1) m r f) k
  transport : ∀ h m r f k, o.run (a.guard h m r f) k → Done o (.transport h m r) f k
  tag : ∀ b c z v i u, o.atom c (a.tag b z v) i u → c = b ∧
    Equal M i (skip z .zero) ∧ Equal M u v
  tagCall : ∀ b z v x k, Done o (.call (a.tag b z v)) x k
  tagOpen : ∀ b z v k, Done o .opening (a.tag b z v) k

def Hit (o : Ops vmax) (a : Data vmax) (d z : Nat) (r : Bool) (c : Hue vmax) (x k : N) :=
  (c.val != 0 && z == 0) = false →
    if r then o.run (wrap a d (a.tag c z (a.guard d (hitLink c z) true x))) k
    else ∀ u, o.atom c (wrap a d x) (skip z .zero) u →
      o.run (a.guard d (hitLink c z) false u) k

structure Wires (o : Ops vmax) (a : Data vmax) (d : Nat) : Prop where
  wire : ∀ h z r x k,
    o.run (a.guard d (gap z) (!r) x) k →
    (∀ c, Hit o a d z r c x k) →
    (∀ n, h = n+1 → o.run (wrap a d (a.arr n z r x)) k ∧
      o.run (wrap a d (a.paired n z r x)) k) → Done o (.wire h z r) x k
  arr : ∀ n z r f, Closed o (a.arr n z r f)
  arrCall : ∀ n z r f x k,
    Done o (.wire n z (!r)) x (o.push (.call (wrap a d f)) (o.push (.wire n z r) k)) →
    Done o (.call (a.arr n z r f)) x k
  arrOpen : ∀ n z r f k, Done o .opening (a.arr n z r f) k
  paired : ∀ n z r f, Closed o (a.paired n z r f)
  pairedCall : ∀ n z r f x k, Done o (.call (a.paired n z r f)) x k
  pairedOpen : ∀ n z r f k,
    Done o .opening (wrap a d f) (o.push (.wire n (z+1) r) k) →
    Done o .opening (a.paired n z r f) k

structure Builders (M : Henkin (vmax+3)) (o : Ops vmax) (a : Data vmax) (d : Nat) : Prop where
  nil : ∀ y, ¬o.inPool a.nil y
  cons : ∀ x l y, o.inPool (a.cons x l) y → Equal M x y ∨ o.inPool l y
  moved : ∀ l y, o.inPool (a.moved l) y →
    ∃ x, o.inPool l x ∧ Equal M (a.guard d (.shift 1) false x) y
  zero : ∀ l x k, (∀ y, o.inPool l y → o.run y k) → Done o (.build .zero l) x k
  succ : ∀ n l x k,
    (∀ y, o.inPool l y → o.run y k) →
    o.run (wrap a d (a.clos n l)) k →
    Done o (.build n l) x (o.push (.second n l) k) →
    Done o (.build n l) x (o.push .unseal (o.push (.wire d 0 false) k)) →
    Done o (.build n l) x (o.push .unseal (o.push (.transport d (gap 1) true) k)) →
    Done o (.build n.succ l) x k
  clos : ∀ n l, Closed o (a.clos n l)
  closCall : ∀ n l x k,
    Done o (.build n (a.cons x l)) x k → Done o (.call (a.clos n l)) x k
  closOpen : ∀ n l k,
    Done o (.build n (a.moved l)) (a.clos n l) k → Done o .opening (a.clos n l) k
  second : ∀ n l x k,
    Done o (.build n l) x (o.push (.call (wrap a d x)) k) → Done o (.second n l) x k
  unsealStep : ∀ x k, Done o .opening (wrap a d x) k → Done o .unseal x k

structure Iterators (o : Ops vmax) (a : Data vmax) (d : Nat) : Prop where
  zero : ∀ f x k, o.run x k → Done o (.loop .zero f) x k
  succ : ∀ n f x k, Done o (.call (wrap a d f)) x (o.push (.loop n f) k) →
    Done o (.loop n.succ f) x k
  num : ∀ n b, Closed o (a.num n b)
  numCall : ∀ n b f k, o.run (wrap a d (a.iter n f)) k → Done o (.call (a.num n b)) f k
  numOpen : ∀ n b k, (b = true → o.run (wrap a d (a.num n false)) k) →
    Done o .opening (a.num n b) k
  iter : ∀ n f, Closed o (a.iter n f)
  iterCall : ∀ n f x k, Done o (.loop n f) x k → Done o (.call (a.iter n f)) x k
  iterOpen : ∀ n f k, Done o .opening (a.iter n f) k

structure Outside (M : Henkin (vmax+3)) (o : Ops vmax) (a : Data vmax) (d : Nat) : Prop where
  dot : ∀ c i u, o.atom c a.dot i u → c = (0 : Hue vmax) ∧ Equal M i .zero ∧ o.endM u
  dotCall : ∀ x k, o.run (wrap a d (a.tag 0 0 (a.gate x))) k → Done o (.call a.dot) x k
  dotOpen : ∀ k, Done o .opening a.dot k
  gate : ∀ f, o.gate (a.gate f) f
  observe : ∀ x k, (∀ u, o.atom 0 (wrap a d x) .zero u →
    o.endM u ∨ ∃ f, o.gate u f ∧ Done o (.ask f) x k) → Done o .observe x k
  ask : ∀ f x k, (∀ n, Done o (.call (wrap a d f)) (wrap a d (a.num n true))
    (o.push .observe k)) → Done o (.ask f) x k
  launch : ∀ k,
    (∀ n, Done o (.build n (a.cons (wrap a d a.dot) a.nil)) a.dot (o.push .observe k)) →
    Done o .launch a.dot k

structure Local (M : Henkin (vmax+3)) (o : Ops vmax) (a : Data vmax) (d : Nat) : Prop where
  visible : Visible M o
  faces : Faces M o a
  wires : Wires o a d
  builders : Builders M o a d
  iterators : Iterators o a d
  outside : Outside M o a d

end Aperture.Names.Mixed.Height
