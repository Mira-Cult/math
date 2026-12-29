import SourceProofTransport.Source.StockShapeWell

/-! The actual signed descriptor grammar is closed under emitted lower
work. Scope is a literal inherited prefix and operation variance is
matched. No lower material is fed back into any header. -/
namespace StockScopedDescChildren
open Z3Source RichGentzen RichGentzen.Signed StockGroundTarget
open StockSealedRelationTermSelf StockBucketOrderedFill StockSetMovePass
open StockSetRefutePass StockDiagonalMoveTwo StockScopedDescMove
open StockDiagonalOpeningPoint StockDiagonalOpenIff
open StockPALeavesSymbolicThree (leftT)

theorem raiseScopes {k : Nat} {s : SortTy} {C : Br} {off : Nat} {d : Desc} {x y : E}
    (h : Scoped k s C off d x y) (P : Br) :
    Scoped k s (P++C) off (d.raise P.length) x y := by
  induction h with
  | @read x y i tx ty at' =>
    apply Scoped.read tx ty
    rw [show off+(P.length+i) = P.length+(off+i) by omega,StockPreparedNatPair.hereOrOld]
    exact at'
  | sym _ ih => exact .sym ih
  | trans _ _ il ir => exact .trans il ir

theorem raiseAdd {k : Nat} {s : SortTy} {C : Br} {off : Nat} {d : Desc} {x y : E}
    (h : Scoped k s C off d x y) (m n : Nat) :
    (d.raise m).raise n = d.raise (n+m) := by
  induction h with
  | read => simp [Desc.raise,Nat.add_assoc]
  | sym _ ih => simp [Desc.raise,ih]
  | trans _ _ il ir => simp [Desc.raise,il,ir]

theorem scopeAfter {k : Nat} {s : SortTy} {C R : Br} {d : Desc} {x y : E}
    (h : Scoped k s C 0 d x y) (e : ∃ P, R = P++C) :
    Scoped k s R 0 (d.raise (R.length-C.length)) x y := by
  obtain ⟨P,rfl⟩ := e
  have n : (P++C).length-C.length = P.length := by simp
  rw [n]
  exact raiseScopes h P

def Code (k : Nat) (r : Request) : Prop :=
  ∃ x y g, Scoped k r.sort r.roof 0 r.d x y ∧
    goal r.sort r.mode x y = some g ∧ r.roof[r.negativePort]? = some (neg g)

theorem codeTyped {k : Nat} {r : Request} (h : Code k r) (w : well k r.roof = true) :
    TypedRequest k r := by
  obtain ⟨x,y,g,e,mode,row⟩ := h
  exact ⟨w,x,y,g,ends e,mode,(typed e).1,(typed e).2,row⟩

theorem openingCode {k : Nat} {t : SortTy} {x y a b : E} {q : Desc} {C : Br}
    (aQ : Scoped k t C 0 q a b) :
    Code k (aperture (.equality t a b) t x a y b (q.raise 2) .relation (afterOpen t x y a b C)) := by
  let j := aperture (.equality t a b) t x a y b (q.raise 2) .relation (afterOpen t x y a b C)
  let D := afterOpen t x y a b C
  have first : Scoped k t D 0 (q.raise 2) a b :=
    raiseScopes aQ [pos (.arr (.equality t a b) (E.iff (.ap x a) (.ap y b))),
      pos (.all t.level (E.plug a 1 (relBody t x y)))]
  have second : Scoped k t j.roof 0 j.d a b :=
    raiseScopes first [neg (.equality t a b),
      neg (.conj (.equality t a b) (.neg (E.iff (.ap x a) (.ap y b))))]
  exact ⟨a,b,.equality t a b,second,rfl,rfl⟩

/-- Source-facing local recursive rule. The current Q is the explicitly
scoped argument relation, not an equal-looking evaluator result. -/
theorem passCode {k rank : Nat} {t : SortTy} {C : Br} {off : Nat}
    {d : Desc} {x y : E}
    (lower : t.level < rank) (H : Scoped k (.set t) C off d x y) :
    ∀ {R : Br} {j : Nat} {a b : E} {q : Desc} {rev : Bool},
      Between C R off j → Scoped k t R 0 q a b →
      pos (if rev then .ap y b else .ap x a) ∈ R →
      ∃ O : Pass k rank t d j x y a b q rev R, ∀ r ∈ O.jobs, r.sort = t ∧ Code k r := by
  induction H with
  | @read x y i hx hy at' =>
    intro R j a b q rev G arg input
    let P : Pass k rank t (.read x y i) j x y a b q rev R :=
      read lower (closedOfOK hx) (closedOfOK hy) (typed arg).1 (typed arg).2 (G.keep at') input
    refine ⟨P,?_⟩
    intro r mem
    have eq : r = aperture (.equality t a b) t x a y b (q.raise 2) .relation (afterOpen t x y a b R) :=
      List.mem_singleton.mp mem
    subst r
    exact ⟨rfl,openingCode arg⟩
  | @sym d x y H ih =>
    intro R j a b q rev G arg input
    have back : pos (if !rev then .ap y a else .ap x b) ∈ R := by cases rev <;> exact input
    obtain ⟨p,hp⟩ := ih (q := .sym q) (rev := !rev) G (.sym arg) back
    exact ⟨flip p,hp⟩
  | trans p q ih ih' =>
    intro R j a b e rev G arg input
    cases rev
    · obtain ⟨first,H1⟩ := ih (q := e) (rev := false) G arg input
      obtain ⟨next,H2⟩ := ih' (q := (there e).raise (first.roof.length-R.length)) (rev := false)
        (G.extend first.extendsRoof) (scopeAfter (.trans (.sym arg) arg) first.extendsRoof) first.returned
      exact ⟨composeForward first next,fun r h => (List.mem_append.mp h).elim (H1 r) (H2 r)⟩
    · obtain ⟨first,H1⟩ := ih' (q := there e) (rev := true) G (.trans (.sym arg) arg) input
      obtain ⟨next,H2⟩ := ih (q := e.raise (first.roof.length-R.length)) (rev := true)
        (G.extend first.extendsRoof) (scopeAfter arg first.extendsRoof) first.returned
      exact ⟨composeReverse first next,fun r h => (List.mem_append.mp h).elim (H1 r) (H2 r)⟩

theorem exactChildStep {k : Nat} {t : SortTy} {r : Request}
    (hk : t.level < k) (sort : r.sort = .set t)
    (code : Code k r) (wf : well k r.roof = true) :
    ∃ sk rs, prepare k r = some sk ∧ Shape k (.set t : SortTy).level r.roof sk rs ∧
      ∀ v ∈ rs, v.sort = t ∧ Code k v ∧ well k v.roof = true := by
  obtain ⟨x,y,g,H,target,loc⟩ := code
  have scope : Scoped k (.set t) r.roof 0 r.d x y := sort ▸ H
  have want : goal (.set t) r.mode x y = some g := sort ▸ target
  have result : g = .equality (.set t) x y := by
    cases m : r.mode with
    | relation => simpa [goal,m] using want.symm
    | good =>
      by_cases same : x = y
      · subst y
        simpa [goal,m,E.guard] using (want.symm)
      · simp [goal,m,same] at want
  subst g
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
  have aOK : OK k [] J.a (.obj t.level) := .p hk
  have bOK : OK k [] J.b (.obj t.level) := .p hk
  have argL : Scoped k t J.L 0 J.readPair J.a J.b := .read aOK bOK rfl
  have argR : Scoped k t J.R 0 J.readPair J.a J.b := .read aOK bOK rfl
  obtain ⟨l,hl⟩ := passCode sub scope (rev := false) G argL J.firstLeft
  obtain ⟨rr,hr⟩ := passCode sub scope (rev := true) GR argR J.firstRight
  obtain ⟨sk,eq,shape⟩ := actualShape (r := r) J rfl sort (ends scope) want loc
    (closedOfOK (typed scope).1) (closedOfOK (typed scope).2) hk l rr
  refine ⟨sk,l.jobs++rr.jobs,eq,shape,?_⟩
  intro v mem
  have vCode := (List.mem_append.mp mem).elim (hl v) (hr v)
  exact ⟨vCode.1,vCode.2,StockShapeWell.each shape wf v mem⟩

end StockScopedDescChildren
