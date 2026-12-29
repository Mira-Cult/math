import SourceProofTransport.Source.StockIndMatrixEnvelope

/-! A type-indexed, ordered one-hole route for the *actual* Ind
plugAt. Only the signed leaf audit is needed for exact assembly.
The shape is independent of the bytes of the supplied literal. -/
namespace StockIndPlugRoute
open Z3Source RichGentzen RichGentzen.Signed StockIndMatrixEnvelope

inductive Route : Br → Br → Tree → Site → (Tree → Tree) → Prop where
  | here (C : Br) : Route C C .bot [] id
  | notT {C H p path fill} (a : E) (h : Route (neg a::C) H p path fill) :
    Route C H (.notT a p) (0::path) (fun q => .notT a (fill q))
  | notF {C H p path fill} (a : E) (h : Route (pos a::C) H p path fill) :
    Route C H (.notF a p) (0::path) (fun q => .notF a (fill q))
  | andT {C H p path fill} (a b : E) (h : Route (pos a::pos b::C) H p path fill) :
    Route C H (.andT a b p) (0::path) (fun q => .andT a b (fill q))
  | andFL {C H p path fill} (a b : E) (R : Tree) (h : Route (neg a::C) H p path fill) :
    Route C H (.andF a b p R) (0::path) (fun q => .andF a b (fill q) R)
  | andFR {C H p path fill} (a b : E) (L : Tree) (h : Route (neg b::C) H p path fill) :
    Route C H (.andF a b L p) (1::path) (fun q => .andF a b L (fill q))
  | allT {C H p path fill} (s : Nat) (a x : E) (h : Route (pos (E.plug x 0 a)::C) H p path fill) :
    Route C H (.allT s a x p) (0::path) (fun q => .allT s a x (fill q))
  | fresh {C H p path fill} (s : Nat) (a : E) (n : Nat)
      (h : Route (neg (E.plug (.p s n) 0 a)::C) H p path fill) :
    Route C H (.fresh s a n p) (0::path) (fun q => .fresh s a n (fill q))
  | betaT {C H p path fill} (s : Nat) (a x : E) (h : Route (pos (E.plug x 0 a)::C) H p path fill) :
    Route C H (.betaT s a x p) (0::path) (fun q => .betaT s a x (fill q))
  | betaF {C H p path fill} (s : Nat) (a x : E) (h : Route (neg (E.plug x 0 a)::C) H p path fill) :
    Route C H (.betaF s a x p) (0::path) (fun q => .betaF s a x (fill q))

theorem plugGeneral {k : Nat} {w : Cov} {u : Tree} {C H : Br} {p : Tree}
    {path : Site} {fill : Tree → Tree} (h : Route C H p path fill)
    (scope : H = w.roof) (checked : u.audit k H = true) : plugAt k w u C p path = some (fill u) := by
  induction h with
  | here C => simp [plugAt,scope,show u.audit k w.roof = true from scope ▸ checked]
  | notT a _ ih | notF a _ ih => simp [plugAt,ih scope checked]
  | andT a b _ ih => simp [plugAt,ih scope checked]
  | andFL a b R _ ih | andFR a b R _ ih => simp [plugAt,ih scope checked]
  | allT s a x _ ih | betaT s a x _ ih | betaF s a x _ ih => simp [plugAt,ih scope checked]
  | fresh s a n _ ih => simp [plugAt,ih scope checked]

theorem plugExact {k : Nat} {w : Cov} {u : Tree} {C : Br} {p : Tree}
    {path : Site} {fill : Tree → Tree} (h : Route C w.roof p path fill)
    (checked : u.audit k w.roof = true) : plugAt k w u C p path = some (fill u) :=
  plugGeneral h rfl checked

/-- A pair of different children remains separate even when operands
and signed printed roofs are equal; editing left doesn’t change right. -/
theorem independentArms {C H J : Br} {p q : Tree} {i j : Site} {f g : Tree → Tree}
    {a b : E}
    (left : Route (neg a::C) H p i f) (right : Route (neg b::C) J q j g) :
    Route C H (.andF a b p q) (0::i) (fun u => .andF a b (f u) q) ∧
    (∀ u, Route C J (.andF a b (f u) q) (1::j) (fun v => .andF a b (f u) (g v))) :=
  ⟨.andFL a b q left,fun u => .andFR a b (f u) right⟩

/-- Composition of the two actual installs before the final audit. This
does not assert a completed material proof. Scope and material are
independent gates. -/
theorem pairInstall {k : Nat} {C : Br} {p fwd rev : Tree} {a b : SiteHole}
    {f : Tree → Tree} {g : Tree → Tree → Tree}
    (left : Route C a.work.roof p a.path f)
    (right : ∀ u, Route C b.work.roof (f u) b.path (g u))
    (lf : fwd.audit k a.work.roof = true) (lr : rev.audit k b.work.roof = true) :
    (do
      let u ← plugAt k a.work fwd C p a.path
      plugAt k b.work rev C u b.path) = some (g fwd rev) := by
  rw [show (do
    let u ← plugAt k a.work fwd C p a.path
    plugAt k b.work rev C u b.path) =
      (plugAt k a.work fwd C p a.path).bind (fun u => plugAt k b.work rev C u b.path) from rfl]
  rw [plugExact left lf]
  exact plugExact (right fwd) lr

end StockIndPlugRoute
