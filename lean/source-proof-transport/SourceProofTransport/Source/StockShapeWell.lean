import SourceProofTransport.Source.StockScopedDescMove

/-! Every emitted lower bracket inherits ground well-sortedness from
the actual logical shell; this is independent of any filled proof. -/
namespace StockShapeWell
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockBucketOrderedFill

theorem plugGround {k s : Nat} {a w : E} {T : Kind}
    (u : OK k [s] a T) (v : OK k [] w (.obj s)) : OK k [] (E.plug w 0 a) T := by
  let σ : Nat → E := fun _ => .zero
  have inert : ∀ j x d, E.plug x d (σ j) = σ j := by intros; rfl
  have ins : E.plug w 0 a = E.close (E.cons w σ) 0 a := by
    have cl := E.beta_close σ inert 0 w a
    rw [u.close_self σ 1 (Nat.le_refl _)] at cl
    exact cl
  rw [ins]
  exact u.close_aux [] [s] rfl _ (by
    intro j q h
    cases j with
    | zero =>
      have eq : s = q := Option.some.inj h
      subst q
      exact v
    | succ j => simp at h)

theorem consPos {k : Nat} {C : Br} {a : E} (R : typed k C) (h : OK k [] a .fm) :
    typed k (pos a::C) := by
  intro m mem
  rcases List.mem_cons.mp mem with e | old
  · subst m; exact h
  · exact R m old

theorem consNeg {k : Nat} {C : Br} {a : E} (R : typed k C) (h : OK k [] a .fm) :
    typed k (neg a::C) := by
  intro m mem
  rcases List.mem_cons.mp mem with e | old
  · subst m; exact h
  · exact R m old

theorem children {k rank : Nat} {C : Br} {p : Sketch} {rs : List Request}
    (S : Shape k rank C p rs) (W : typed k C) :
    ∀ r ∈ rs, typed k r.roof := by
  induction S with
  | ready t h => simp
  | hole p h =>
    intro r mem
    have eq : r = p := List.mem_singleton.mp mem
    subst r
    exact W
  | notT a he S ih =>
    have t : OK k [] (.neg a) .fm := W _ he
    cases t with
    | neg t => exact ih (consNeg W t)
  | notF a he S ih =>
    have t : OK k [] (.neg a) .fm := W _ he
    cases t with
    | neg t => exact ih (consPos W t)
  | andT a b he S ih =>
    have t : OK k [] (.conj a b) .fm := W _ he
    cases t with
    | conj ta tb => exact ih (consPos (consPos W tb) ta)
  | andF a b he L R il ir =>
    have t : OK k [] (.conj a b) .fm := W _ he
    cases t with
    | conj ta tb =>
      intro r mem
      exact (List.mem_append.mp mem).elim (il (consNeg W ta) r) (ir (consNeg W tb) r)
  | allT s a w he tw S ih =>
    have t : OK k [] (.all s a) .fm := W _ he
    cases t with
    | all ok ta => exact ih (consPos W (plugGround ta tw))
  | fresh s a n he nOK S ih =>
    have t : OK k [] (.all s a) .fm := W _ he
    cases t with
    | all ok ta => exact ih (consNeg W (plugGround ta (.p ok)))

theorem each {k rank : Nat} {C : Br} {p : Sketch} {rs : List Request}
    (S : Shape k rank C p rs) (W : well k C = true) :
    ∀ r ∈ rs, well k r.roof = true :=
  fun r mem => well_iff.mpr (children S (well_iff.mp W) r mem)

end StockShapeWell
