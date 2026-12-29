import SourceProofTransport.Source.StockSetRefutePass
import SourceProofTransport.Source.StockPreparedNatPair

/-! All finite grades: actual guarded read/sym/trans descriptor movement.
The induction axis is descriptor syntax; lower demands are still
preparation-only. No semantic recursion or solved Tree enters a Pass. -/
namespace StockScopedDescMove
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelationTermSelf StockBucketOrderedFill StockSetMovePass
open StockSetRefutePass StockDiagonalMoveTwo

inductive Scoped (k : Nat) (s : SortTy) (C : Br) (off : Nat) : Desc → E → E → Prop where
  | read {x y i} : OK k [] x (.obj s.level) → OK k [] y (.obj s.level) →
    C[off+i]? = some (pos (.equality s x y)) → Scoped k s C off (.read x y i) x y
  | sym {d x y} : Scoped k s C off d x y → Scoped k s C off (.sym d) y x
  | trans {d e x y z} : Scoped k s C off d x y → Scoped k s C off e y z →
    Scoped k s C off (.trans d e) x z

theorem ends {k : Nat} {s : SortTy} {C : Br} {off : Nat} {d : Desc} {x y : E}
    (h : Scoped k s C off d x y) : d.ends = some (x,y) := by
  induction h with
  | read => rfl
  | sym _ ih => simp [Desc.ends,ih]
  | trans _ _ il ir => simp [Desc.ends,il,ir]

theorem typed {k : Nat} {s : SortTy} {C : Br} {off : Nat} {d : Desc} {x y : E}
    (h : Scoped k s C off d x y) : OK k [] x (.obj s.level) ∧ OK k [] y (.obj s.level) := by
  induction h with
  | read hx hy _ => exact ⟨hx,hy⟩
  | sym _ ih => exact ⟨ih.2,ih.1⟩
  | trans _ _ il ir => exact ⟨il.1,ir.2⟩

structure Between (C D : Br) (i j : Nat) : Prop where
  witness : ∃ P, D = P++C ∧ j = i+P.length

theorem Between.refl (C : Br) (i : Nat) : Between C C i i :=
  ⟨⟨[],rfl,(Nat.add_zero _).symm⟩⟩

theorem Between.keep {C D : Br} {i j p : Nat} {a : Signed}
    (h : Between C D i j) (pre : C[i+p]? = some a) : D[j+p]? = some a := by
  obtain ⟨P,rfl,rfl⟩ := h.witness
  rw [show i+P.length+p = P.length+(i+p) by omega,StockPreparedNatPair.hereOrOld]
  exact pre

theorem Between.extend {C D F : Br} {i j : Nat} (h : Between C D i j)
    (next : ∃ P, F = P++D) : Between C F i (j+(F.length-D.length)) := by
  obtain ⟨P,p,jp⟩ := h.witness
  obtain ⟨Q,q⟩ := next
  have len : F.length-D.length = Q.length := by rw [q,List.length_append]; omega
  exact ⟨⟨Q++P,by rw [q,p,List.append_assoc],by rw [len,jp,List.length_append]; omega⟩⟩

/-- Build either variance of the exact old Local method route; supplying a
valid caller-side input is not supplying any material for the new jobs. -/
theorem pass {k rank : Nat} {t : SortTy} {C : Br} {off : Nat} {d : Desc} {x y : E}
    (lower : t.level < rank) (H : Scoped k (.set t) C off d x y) :
    ∀ {R : Br} {j : Nat} {a b : E} {q : Desc} {rev : Bool},
      Between C R off j → OK k [] a (.obj t.level) → OK k [] b (.obj t.level) →
      pos (if rev then .ap y b else .ap x a) ∈ R →
      Nonempty (Pass k rank t d j x y a b q rev R) := by
  induction H with
  | read hx hy at' =>
    intro R j a b q rev G ha hb input
    exact ⟨read lower (closedOfOK hx) (closedOfOK hy) ha hb (G.keep at') input⟩
  | @sym d x y H ih =>
    intro R j a b q rev G ha hb input
    have back : pos (if !rev then .ap y a else .ap x b) ∈ R := by
      cases rev <;> exact input
    obtain ⟨p⟩ := ih (q := .sym q) (rev := !rev) G hb ha back
    exact ⟨flip p⟩
  | trans p q ih ih' =>
    intro R j a b e rev G ha hb input
    cases rev
    · obtain ⟨first⟩ := ih (q := e) (rev := false) G ha hb input
      obtain ⟨second⟩ := ih' (q := (there e).raise (first.roof.length-R.length)) (rev := false)
        (G.extend first.extendsRoof) hb hb first.returned
      exact ⟨composeForward first second⟩
    · obtain ⟨first⟩ := ih' (q := there e) (rev := true) G hb hb input
      obtain ⟨second⟩ := ih (q := e.raise (first.roof.length-R.length)) (rev := true)
        (G.extend first.extendsRoof) ha hb first.returned
      exact ⟨composeReverse first second⟩

theorem prepareShape {k : Nat} {t : SortTy} {r : Request} {x y : E}
    (sort : r.sort = .set t) (fit : t.level < k)
    (p : Scoped k (.set t) r.roof 0 r.d x y)
    (mode : goal r.sort r.mode x y = some (.equality (.set t) x y))
    (at' : r.roof[r.negativePort]? = some (neg (.equality (.set t) x y))) :
    ∃ sk rs, prepare k r = some sk ∧ Shape k (.set t : SortTy).level r.roof sk rs := by
  let J : CodeRoof := ⟨t,x,y,r.roof⟩
  have G : Between r.roof J.L 0 (J.L.length-r.roof.length) := by
    obtain ⟨P,e⟩ := J.leftPrefix
    refine ⟨⟨P,e,?_⟩⟩
    rw [e,List.length_append]
    change P.length+r.roof.length-r.roof.length = 0+P.length
    omega
  have GR : Between r.roof J.R 0 (J.R.length-r.roof.length) := by
    obtain ⟨P,e⟩ := J.rightPrefix
    refine ⟨⟨P,e,?_⟩⟩
    rw [e,List.length_append]
    change P.length+r.roof.length-r.roof.length = 0+P.length
    omega
  have sub : t.level < (SortTy.set t).level := Nat.lt_succ_self _
  obtain ⟨left⟩ := pass sub p (q := J.readPair) (rev := false) G
    (show OK k [] J.a (.obj t.level) from .p fit) (show OK k [] J.b (.obj t.level) from .p fit) J.firstLeft
  obtain ⟨right⟩ := pass sub p (q := J.readPair) (rev := true) GR
    (show OK k [] J.a (.obj t.level) from .p fit) (show OK k [] J.b (.obj t.level) from .p fit) J.firstRight
  have want : goal (.set t) r.mode x y = some (.equality (.set t) x y) := sort ▸ mode
  obtain ⟨u,got,valid⟩ := actualShape (r := r) J rfl sort (ends p) want at'
    (closedOfOK (typed p).1) (closedOfOK (typed p).2) fit left right
  exact ⟨u,left.jobs++right.jobs,got,valid⟩

end StockScopedDescMove
