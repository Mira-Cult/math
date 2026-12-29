import SourceProofTransport.Lazy.StockLazyUnifiedQuantifierPole

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta)
open StockReadyAll (appendZig reverseZig)

abbrev W (a b : E) := (n : Nat) × Zig rootBeta a b n

def W.id (a : E) : W a a := ⟨0,.nil a⟩
def W.cat {a b c : E} (p : W a b) (q : W b c) : W a c :=
  ⟨_,appendZig p.2 q.2⟩
def W.rev {a b : E} (p : W a b) : W b a := ⟨_,reverseZig p.2⟩
def W.forward {a b c : E} (e : rootBeta a = some b) (p : W b c) : W a c :=
  ⟨_,.forth e p.2⟩
def W.backward {a b c : E} (e : rootBeta b = some a) (p : W b c) : W a c :=
  ⟨_,.back e p.2⟩
def W.pack {a b : E} {n : Nat} (z : Zig rootBeta a b n) : W a b := ⟨n,z⟩

theorem W.cat_assoc {a b c d : E} (p : W a b) (q : W b c) (r : W c d) :
    (p.cat q).cat r = p.cat (q.cat r) := by
  rcases p with ⟨n,p⟩
  induction p with
  | nil => rfl
  | forth e p ih => exact congrArg (W.forward e) (ih q)
  | back e p ih => exact congrArg (W.backward e) (ih q)

theorem W.cat_id {a b : E} (p : W a b) : p.cat (id b) = p := by
  rcases p with ⟨n,p⟩
  induction p with
  | nil => rfl
  | forth e p ih => exact congrArg (W.forward e) ih
  | back e p ih => exact congrArg (W.backward e) ih

theorem W.id_cat {a b : E} (p : W a b) : (id a).cat p = p := rfl

theorem W.rev_forward {a b c : E} (e : rootBeta a = some b) (p : W b c) :
    (W.forward e p).rev = p.rev.cat (W.backward e (W.id a)) := by
  cases p
  unfold W.rev W.forward W.cat W.backward W.id
  simp only [reverseZig]
  apply Sigma.ext
  · simp only [Nat.zero_add,Nat.add_comm]
  · exact eqRec_heq _ _

theorem W.rev_backward {a b c : E} (e : rootBeta b = some a) (p : W b c) :
    (W.backward e p).rev = p.rev.cat (W.forward e (W.id a)) := by
  cases p
  unfold W.rev W.forward W.cat W.backward W.id
  simp only [reverseZig]
  apply Sigma.ext
  · simp only [Nat.zero_add,Nat.add_comm]
  · exact eqRec_heq _ _

theorem W.rev_cat {a b c : E} (p : W a b) (q : W b c) :
    (p.cat q).rev = q.rev.cat p.rev := by
  rcases p with ⟨_,p⟩
  induction p with
  | nil => exact q.rev.cat_id.symm
  | forth e p ih =>
    change (W.forward e ((W.pack p).cat q)).rev =
      q.rev.cat ((W.forward e (W.pack p)).rev)
    have tail : ((W.pack p).cat q).rev = q.rev.cat (W.pack p).rev := ih q
    rw [W.rev_forward,W.rev_forward,tail,W.cat_assoc]
  | back e p ih =>
    change (W.backward e ((W.pack p).cat q)).rev =
      q.rev.cat ((W.backward e (W.pack p)).rev)
    have tail : ((W.pack p).cat q).rev = q.rev.cat (W.pack p).rev := ih q
    rw [W.rev_backward,W.rev_backward,tail,W.cat_assoc]

theorem cast_positive_exact {R : Root} {k : Nat} {C : Frame} {a b d : E} {m n : Nat}
    (hk : 1 < k) (p : Cell (Code R k) k C (pos a))
    (q : Cell (Code R k) k C (neg d)) (x : Zig rootBeta a b m) (y : Zig rootBeta b d n) :
    next hk (.play (.castP x p) q y) = next hk (.play p q (appendZig x y)) := by
  let u := signedView p
  let v := signedView q
  let finish := fun (w : W u.base v.base) => heads (sourceScopes R k) u.head v.head w.2
  let left : W u.base a := W.pack u.path
  let right : W d v.base := (W.pack v.path).rev
  have route := congrArg (fun z => z.cat right) (W.cat_assoc left (W.pack x) (W.pack y))
  change Result.act (finish (((left.cat (W.pack x)).cat (W.pack y)).cat right)) =
    Result.act (finish ((left.cat ((W.pack x).cat (W.pack y))).cat right))
  rw [route]

theorem cast_negative_exact {R : Root} {k : Nat} {C : Frame} {a b d : E} {m n : Nat}
    (hk : 1 < k) (p : Cell (Code R k) k C (pos a))
    (q : Cell (Code R k) k C (neg d)) (x : Zig rootBeta d b m) (y : Zig rootBeta a b n) :
    next hk (.play p (.castN x q) y) = next hk (.play p q (appendZig y (reverseZig x))) := by
  let u := signedView p
  let v := signedView q
  let finish := fun (w : W u.base v.base) => heads (sourceScopes R k) u.head v.head w.2
  let left : W u.base a := W.pack u.path
  let right : W d v.base := (W.pack v.path).rev
  have route : (left.cat (W.pack y)).cat ((W.pack v.path).cat (W.pack x)).rev =
      (left.cat ((W.pack y).cat (W.pack x).rev)).cat right := by
    rw [W.rev_cat,←W.cat_assoc,←W.cat_assoc]
  change Result.act (finish ((left.cat (W.pack y)).cat ((W.pack v.path).cat (W.pack x)).rev)) =
    Result.act (finish ((left.cat ((W.pack y).cat (W.pack x).rev)).cat right))
  rw [route]

#print axioms cast_positive_exact
#print axioms cast_negative_exact
end StockLazyUnifiedFront.ScopeCredit

