import SourceProofTransport.Source.StockHigherScopedOperand
import SourceProofTransport.Source.StockSetMovePass

/-! Exact directional membership observer under either a ground
compound Nat descriptor or a higher symbolic argument descriptor. -/
namespace StockHigherSetMove
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelationTermSelf StockScopedDescMove StockSetMovePass
open StockDiagonalOpeningPoint StockDiagonalOpenIff StockDiagonalMoveTwo
open StockHigherScopedOperand

theorem lowerShape {k : Nat} {t : SortTy} {x y a b : E} {q : Desc} {C : Br}
    (aQ : Bound k t C q a b) :
    Code k (aperture (.equality t a b) t x a y b (q.raise 2) .relation (afterOpen t x y a b C)) := by
  let j := aperture (.equality t a b) t x a y b (q.raise 2) .relation (afterOpen t x y a b C)
  let D := afterOpen t x y a b C
  have first : Bound k t D (q.raise 2) a b :=
    preface aQ [pos (.arr (.equality t a b) (E.iff (.ap x a) (.ap y b))),
      pos (.all t.level (E.plug a 1 (relBody t x y)))]
  have second : Bound k t j.roof j.d a b :=
    preface first [neg (.equality t a b),
      neg (.conj (.equality t a b) (.neg (E.iff (.ap x a) (.ap y b))))]
  exact ⟨a,b,.equality t a b,second,rfl,rfl⟩

theorem moveExact {k rank : Nat} {t : SortTy} {C : Br} {off : Nat}
    {d : Desc} {x y : E}
    (lower : t.level < rank) (H : Scoped k (.set t) C off d x y) :
    ∀ {R : Br} {j : Nat} {a b : E} {q : Desc} {rev : Bool},
      Between C R off j → Bound k t R q a b →
      pos (if rev then .ap y b else .ap x a) ∈ R →
      ∃ O : Pass k rank t d j x y a b q rev R, ∀ r ∈ O.jobs, r.sort = t ∧ Code k r := by
  induction H with
  | @read x y i hx hy at' =>
    intro R j a b q rev G arg input
    let P : Pass k rank t (.read x y i) j x y a b q rev R :=
      read lower (closedOfOK hx) (closedOfOK hy) (types arg).1 (types arg).2 (G.keep at') input
    refine ⟨P,?_⟩
    intro r mem
    have eq : r = aperture (.equality t a b) t x a y b (q.raise 2) .relation (afterOpen t x y a b R) :=
      List.mem_singleton.mp mem
    subst r
    exact ⟨rfl,lowerShape arg⟩
  | @sym d x y H ih =>
    intro R j a b q rev G arg input
    have back : pos (if !rev then .ap y a else .ap x b) ∈ R := by cases rev <;> exact input
    obtain ⟨p,hp⟩ := ih (q := .sym q) (rev := !rev) G (StockHigherScopedOperand.rev arg) back
    exact ⟨flip p,hp⟩
  | trans p q ih ih' =>
    intro R j a b e r G arg input
    cases r
    · obtain ⟨first,H1⟩ := ih (q := e) (rev := false) G arg input
      obtain ⟨next,H2⟩ := ih' (q := (there e).raise (first.roof.length-R.length)) (rev := false)
        (G.extend first.extendsRoof) (later (chain (rev arg) arg) first.extendsRoof) first.returned
      exact ⟨composeForward first next,fun r h => (List.mem_append.mp h).elim (H1 r) (H2 r)⟩
    · obtain ⟨first,H1⟩ := ih' (q := there e) (rev := true) G (chain (rev arg) arg) input
      obtain ⟨next,H2⟩ := ih (q := e.raise (first.roof.length-R.length)) (rev := true)
        (G.extend first.extendsRoof) (later arg first.extendsRoof) first.returned
      exact ⟨composeReverse first next,fun r h => (List.mem_append.mp h).elim (H1 r) (H2 r)⟩

end StockHigherSetMove
