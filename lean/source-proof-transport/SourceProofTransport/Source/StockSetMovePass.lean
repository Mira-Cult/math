import SourceProofTransport.Source.StockDiagonalMoveTwo

/-! Scoped method descriptor normalization only. The visible finite
roster is constructed before a lower Tree is supplied. -/
namespace StockSetMovePass
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelationTermSelf StockBucketOrderedFill
open StockDiagonalOpenIff StockDiagonalOpeningPoint StockDiagonalMoveTwo
open StockLinkedNumberTotal

structure Pass (k rank : Nat) (t : SortTy) (d : Desc) (off : Nat)
    (x y a b : E) (q : Desc) (rev : Bool) (C : Br) where
  roof : Br
  jobs : List Request
  extendsRoof : ∃ P, roof = P++C
  returned : pos (if rev then .ap x a else .ap y b) ∈ roof
  finishShape : ∀ {next : Continue} {p : Sketch} {rs : List Request},
    next roof = some p → Shape k rank roof p rs →
    ∃ u, move t d off a b q rev C next = some u ∧ Shape k rank C u (jobs++rs)

theorem afterOpenPrefix (t : SortTy) (x y a b : E) (rev : Bool) (C : Br) :
    ∃ P, routeRoof (.equality t a b) x a y b rev (afterOpen t x y a b C) = P++C := by
  refine ⟨routeRoof (.equality t a b) x a y b rev (afterOpen t x y a b []),?_⟩
  cases rev <;> rfl

def read {k rank : Nat} {t : SortTy} {x y a b : E} {C : Br} {q : Desc} {i off : Nat} {rev : Bool}
    (lower : t.level < rank) (hx : ClosedAt 0 x) (hy : ClosedAt 0 y)
    (aOK : OK k [] a (.obj t.level)) (bOK : OK k [] b (.obj t.level))
    (hit : C[off+i]? = some (pos (.equality (.set t) x y)))
    (input : pos (if rev then .ap y b else .ap x a) ∈ C) :
    Pass k rank t (.read x y i) off x y a b q rev C where
  roof := routeRoof (.equality t a b) x a y b rev (afterOpen t x y a b C)
  jobs := [aperture (.equality t a b) t x a y b (q.raise 2) .relation (afterOpen t x y a b C)]
  extendsRoof := afterOpenPrefix t x y a b rev C
  returned := methodNew _ _ _ _ _ _ rev
  finishShape := by
    intro next p rs go cert
    obtain ⟨u,act,shape⟩ := openingLegal (q := q) lower hx hy aOK bOK (memAt hit) input go cert
    have port : atPort C (off+i) (pos (.equality (.set t) x y)) = true := decide_eq_true hit
    exact ⟨u,by simp [move,port,act],shape⟩

def flip {k rank : Nat} {t : SortTy} {d q : Desc} {off : Nat} {x y a b : E} {rev : Bool} {C : Br}
    (h : Pass k rank t d off y x b a (.sym q) (!rev) C) :
    Pass k rank t (.sym d) off x y a b q rev C where
  roof := h.roof
  jobs := h.jobs
  extendsRoof := h.extendsRoof
  returned := by cases rev <;> exact h.returned
  finishShape := by
    intro next p rs yes ok
    obtain ⟨u,act,shape⟩ := h.finishShape yes ok
    exact ⟨u,by simpa only [move] using act,shape⟩

theorem prefixChain {A B C : Br} (f : ∃ P, B = P++A) (g : ∃ P, C = P++B) :
    ∃ P, C = P++A := by
  obtain ⟨p,hp⟩ := f
  obtain ⟨q,hq⟩ := g
  exact ⟨q++p,(hq.trans (congrArg (q++·) hp)).trans (List.append_assoc q p A).symm⟩

def composeForward {k rank : Nat} {t : SortTy} {d e q : Desc} {off : Nat}
    {x y z a b : E} {C : Br}
    (h : Pass k rank t d off x y a b q false C)
    (j : Pass k rank t e (off+(h.roof.length-C.length)) y z b b
      ((there q).raise (h.roof.length-C.length)) false h.roof) :
    Pass k rank t (.trans d e) off x z a b q false C where
  roof := j.roof
  jobs := h.jobs++j.jobs
  extendsRoof := prefixChain h.extendsRoof j.extendsRoof
  returned := j.returned
  finishShape := by
    intro next p rs yes ok
    obtain ⟨v,jr,jg⟩ := j.finishShape yes ok
    let trace : Continue := fun H => move t e (off+(H.length-C.length)) b b
      ((there q).raise (H.length-C.length)) false H next
    have on : trace h.roof = some v := jr
    obtain ⟨u,hr,hg⟩ := h.finishShape on jg
    refine ⟨u,?_,?_⟩
    · change move t d off a b q false C trace = some u
      exact hr
    · simpa only [List.append_assoc] using hg

def composeReverse {k rank : Nat} {t : SortTy} {d e q : Desc} {off : Nat}
    {x y z a b : E} {C : Br}
    (j : Pass k rank t e off y z b b (there q) true C)
    (h : Pass k rank t d (off+(j.roof.length-C.length)) x y a b
      (q.raise (j.roof.length-C.length)) true j.roof) :
    Pass k rank t (.trans d e) off x z a b q true C where
  roof := h.roof
  jobs := j.jobs++h.jobs
  extendsRoof := prefixChain j.extendsRoof h.extendsRoof
  returned := h.returned
  finishShape := by
    intro next p rs yes ok
    obtain ⟨v,hr,hg⟩ := h.finishShape yes ok
    let trace : Continue := fun H => move t d (off+(H.length-C.length)) a b
      (q.raise (H.length-C.length)) true H next
    have on : trace j.roof = some v := hr
    obtain ⟨u,jr,jg⟩ := j.finishShape on hg
    refine ⟨u,?_,?_⟩
    · change move t e off b b (there q) true C trace = some u
      exact jr
    · simpa only [List.append_assoc] using jg

end StockSetMovePass
