import SourceProofTransport.Source.StockNatMemberTotal
import SourceProofTransport.Source.StockLocalNumberCheck

/-! Filling entire Nat-covariance batches through explicit signed
constructor paths, without reordering or inspecting returned proof bytes. -/
namespace StockNatPlanFold
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov

abbrev Install := Hole × Tree

def addPath (i : Nat) (q : Install) : Install :=
  ({q.1 with path := i::q.1.path},q.2)

def edge (k : Nat) (C : Br) (p : Tree) (h : Install) : Option Tree :=
  plugAt k h.1 h.2 C p h.1.path

def edits (k : Nat) (C : Br) (p : Tree) (hs : List Install) : Option Tree :=
  hs.foldlM (edge k C) p

theorem liftFold {α β γ δ : Type} {a : α}
    (step : α → γ → Option α) (outer : β → δ → Option β)
    (lift : α → β) (move : γ → δ)
    (comm : ∀ x c, outer (lift x) (move c) = (step x c).map lift)
    (cs : List γ) :
    (cs.map move).foldlM outer (lift a) = (cs.foldlM step a).map lift := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.foldlM_cons,comm]
    cases e : step a c with
    | none => rfl
    | some b =>
      have back := ih (a := b)
      exact back

theorem plugNeed {k : Nat} {C : Br} {out p : Tree} {h j : Hole}
    (one : h.need = j.need) (route : Site) :
    plugAt k h out C p route = plugAt k j out C p route := by
  induction route generalizing C p with
  | nil => cases p <;> simp [plugAt,one]
  | cons i rest ih =>
    cases i with
    | zero => cases p <;> simp [plugAt,ih]
    | succ j =>
      cases j with
      | zero => cases p <;> simp [plugAt,ih]
      | succ j => cases p <;> simp [plugAt]

theorem edgeAndLeft (k : Nat) (C : Br) (x y : E) (p q : Tree) (h : Install) :
    edge k C (.andF x y p q) (addPath 0 h) =
      (edge k (neg x::C) p h).map (fun t => .andF x y t q) := by
  rcases h with ⟨a,v⟩
  let b : Hole := {a with path := 0::a.path}
  change (plugAt k b v (neg x::C) p a.path).map _ = (plugAt k a v (neg x::C) p a.path).map _
  rw [plugNeed (h := b) (j := a) rfl]

theorem edgeAndRight (k : Nat) (C : Br) (x y : E) (p q : Tree) (h : Install) :
    edge k C (.andF x y p q) (addPath 1 h) =
      (edge k (neg y::C) q h).map (fun t => .andF x y p t) := by
  rcases h with ⟨a,v⟩
  let b : Hole := {a with path := 1::a.path}
  change (plugAt k b v (neg y::C) q a.path).map _ = (plugAt k a v (neg y::C) q a.path).map _
  rw [plugNeed (h := b) (j := a) rfl]

theorem edgeAndTruth (k : Nat) (C : Br) (x y : E) (p : Tree) (h : Install) :
    edge k C (.andT x y p) (addPath 0 h) =
      (edge k (pos x::pos y::C) p h).map (fun t => .andT x y t) := by
  rcases h with ⟨a,v⟩
  let b : Hole := {a with path := 0::a.path}
  change (plugAt k b v (pos x::pos y::C) p a.path).map _ =
    (plugAt k a v (pos x::pos y::C) p a.path).map _
  rw [plugNeed (h := b) (j := a) rfl]

theorem andLeft (k : Nat) (C : Br) (x y : E) (p q : Tree) (hs : List Install) :
    edits k C (.andF x y p q) (hs.map (addPath 0)) =
      (edits k (neg x::C) p hs).map (fun t => .andF x y t q) :=
  liftFold (edge k (neg x::C)) (edge k C) (fun t => .andF x y t q) (addPath 0)
    (fun a h => edgeAndLeft k C x y a q h) hs

theorem andRight (k : Nat) (C : Br) (x y : E) (p q : Tree) (hs : List Install) :
    edits k C (.andF x y p q) (hs.map (addPath 1)) =
      (edits k (neg y::C) q hs).map (fun t => .andF x y p t) :=
  liftFold (edge k (neg y::C)) (edge k C) (fun t => .andF x y p t) (addPath 1)
    (fun a h => edgeAndRight k C x y p a h) hs

theorem andTruth (k : Nat) (C : Br) (x y : E) (p : Tree) (hs : List Install) :
    edits k C (.andT x y p) (hs.map (addPath 0)) =
      (edits k (pos x::pos y::C) p hs).map (fun t => .andT x y t) :=
  liftFold (edge k (pos x::pos y::C)) (edge k C) (fun t => .andT x y t) (addPath 0)
    (fun a h => edgeAndTruth k C x y a h) hs

theorem editsAppend (k : Nat) (C : Br) (p : Tree) (ls rs : List Install) :
    edits k C p (ls++rs) = (edits k C p ls).bind (fun q => edits k C q rs) := by
  unfold edits
  exact List.foldlM_append

theorem twoEdits {k : Nat} {C : Br} {x y : E} {p q l r : Tree} {I J : List Install}
    (left : edits k (neg x::C) p I = some l) (right : edits k (neg y::C) q J = some r) :
    edits k C (.andF x y p q) (I.map (addPath 0)++J.map (addPath 1)) = some (.andF x y l r) := by
  rw [editsAppend,andLeft,left]
  change edits k C (.andF x y l q) (J.map (addPath 1)) = _
  rw [andRight,right]
  rfl

theorem typedConjunction {k : Nat} {C : Br} {a b c d : E} {p q pl qr : Tree} {I J : List Install}
    (wf : well k C = true)
    (positive : pos (.conj a b) ∈ C) (negative : neg (.conj c d) ∈ C)
    (left : edits k (neg c::pos a::pos b::C) p I = some pl)
    (right : edits k (neg d::pos a::pos b::C) q J = some qr)
    (lc : pl.check k (neg c::pos a::pos b::C) = true)
    (rc : qr.check k (neg d::pos a::pos b::C) = true) :
    let tree := Tree.andT a b (.andF c d pl qr)
    edits k C (.andT a b (.andF c d p q))
      ((I.map (addPath 0)++J.map (addPath 1)).map (addPath 0)) = some tree ∧
      tree.audit k C = true := by
  have old : neg (.conj c d) ∈ pos a::pos b::C := List.Mem.tail _ (List.Mem.tail _ negative)
  have ck := StockLocalNumberCheck.andTChecked positive (StockTesterGoodGuards.andFChecked old lc rc)
  exact ⟨by rw [andTruth,twoEdits left right]; rfl,Bool.and_eq_true_iff.mpr ⟨wf,ck⟩⟩

end StockNatPlanFold
