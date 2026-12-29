import SourceProofTransport.Source.StockNatCovFrame
import SourceProofTransport.Source.StockPreparedTheorySource

/-! The signed initial guards come from the exact sealed source ports,
not a source formula membership search or a fabricated initial window. -/
namespace StockIndOriginalGuardTable
open Z3Source RichGentzen RichGentzen.Signed
open StockTheoryLeafEnvelope StockNatMatrixCov StockNatCovGuardFrame StockNatCovNumFrame

def keys (c : Ctx) : List (SortTy × Nat) :=
  (List.range c.length).flatMap (fun n =>
    let s := SortTy.ofLevel n
    (List.range (c.depth s)).map fun i => (s,i))

theorem keyFound (c : Ctx) (t : SortTy) (i : Nat) (allowed : c.allows t = true)
    (hi : i < c.depth t) : (t,i) ∈ keys c := by
  have level : t.level < c.length := of_decide_eq_true allowed
  have eq : SortTy.ofLevel t.level = t := SortTy.level_injective (SortTy.level_ofLevel t.level)
  apply List.mem_flatMap.mpr
  refine ⟨t.level,List.mem_range.mpr level,?_⟩
  rw [eq]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem boxed (n : Cursor) (t : SortTy) (i : Nat) (allow : n.ctx.allows t = true)
    (hi : i < n.ctx.depth t) :
    ∃ p ∈ guardPorts n, p.coordinate = .guard t i := by
  let xs := keys n.ctx
  obtain ⟨j,f⟩ := List.mem_iff_getElem?.mp (keyFound n.ctx t i allow hi)
  have bound := (List.getElem?_eq_some_iff.mp f).choose
  have hz : (xs.zip (List.range xs.length))[j]? = some ((t,i),j) := by
    exact List.getElem?_zip_eq_some.mpr ⟨f,List.getElem?_range bound⟩
  refine ⟨⟨j,.guard t i (guardSource t i n.binders.reverse),.guard t i,pos (.guard t (nominal n.binders t i))⟩,?_,rfl⟩
  apply List.mem_iff_getElem?.mpr
  refine ⟨j,?_⟩
  change ((xs.zip (List.range xs.length)).map (fun ((s,i),j) =>
    Port.mk j (.guard s i (guardSource s i n.binders.reverse)) (.guard s i)
      (pos (.guard s (nominal n.binders s i)))))[j]? = _
  rw [List.getElem?_map,hz]
  rfl

theorem sign {n : Cursor} {p : Port} {t : SortTy} {i : Nat}
    (mem : p ∈ guardPorts n) (coord : p.coordinate = .guard t i) :
    p.row = pos (.guard t (nominal n.binders t i)) := by
  unfold guardPorts at mem
  obtain ⟨⟨⟨s,j⟩,idx⟩,_,rfl⟩ := List.mem_map.mp mem
  have eq : SourcePos.guard s j = .guard t i := coord
  cases eq
  rfl

structure Table (r : Request) : Prop where
  rows : r.ports.map Port.row = r.target
  indices : r.ports.map Port.index = List.range r.target.length
  every : ∀ p ∈ r.ports, ∀ t i, p.coordinate = .guard t i → p.row = pos (.guard t (nominal r.scope t i))
  found : ∀ t i, r.context.allows t = true → i < r.context.depth t →
    ∃ p ∈ r.ports, p.coordinate = .guard t i

theorem physical {r : Request} (T : Table r) {p : Port} (m : p ∈ r.ports) :
    p.index < r.target.length ∧ r.target[p.index]? = some p.row := by
  obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp m
  have eqI : (List.range r.target.length)[j]? = some p.index := by rw [← T.indices,List.getElem?_map,e]; rfl
  have jH := (List.getElem?_eq_some_iff.mp eqI).choose
  have h : p.index = j := by
    rw [List.getElem?_range (by simpa using jH)] at eqI
    exact (Option.some.inj eqI).symm
  have b : j < r.target.length := by simpa using jH
  exact ⟨by rwa [h],by rw [h,← T.rows,List.getElem?_map,e]; rfl⟩

theorem source {R : Root} {path : Site} (s : Sealed R path) (a : Fm)
    (rule : s.request.rule = .ind a) : Table s.request := by
  obtain ⟨N,q,Nat,inferred,shape⟩ := StockTheorySourceView.ownView s
  have direct : N.proof = .ind a :=
    StockTheorySourceView.indOrigin (shape.sourceRule.trans (congrArg some rule))
  have inf : infer N.ctx (.ind a) = some q := direct ▸ inferred
  have Q : q = ⟨[],[indFormula a]⟩ := by
    unfold infer at inf
    split at inf
    · exact (Option.some.inj inf).symm
    · contradiction
  subst q
  let p := s.request
  let b := StockNominalShells.bracket (nominal N.binders) N.ctx ⟨[],[indFormula a]⟩
  let gs := guardPorts N
  let ps := gs ++ [Port.mk gs.length .result (.right 0) (neg (form (nominal N.binders) (indFormula a)))]
  have causal : reserveAt R path N ⟨[],[indFormula a]⟩ = some p := by
    have e := s.issued
    unfold StockTheoryLeafEnvelope.reserve at e
    rw [Nat] at e
    change (infer N.ctx N.proof).bind (reserveAt R path N) = _ at e
    rwa [inferred] at e
  have C : (if ps.map Port.row = b ∧ ps.map Port.index = List.range b.length then
      some (Request.mk R path N.targetPath N.binders N.ctx (.ind a) ⟨[],[indFormula a]⟩ ps b)
      else none) = some p := by
    unfold reserveAt at causal
    rw [direct] at causal
    exact causal
  split at C
  · rename_i agree
    have values := Option.some.inj C
    have eP : p.ports = ps := (congrArg Request.ports values).symm
    have eC : p.target = b := (congrArg Request.target values).symm
    refine ⟨by rw [eP,eC]; exact agree.1,by rw [eP,eC]; exact agree.2,?_,?_⟩
    · intro y at' t i key
      change y ∈ p.ports at at'
      rw [eP] at at'
      rcases List.mem_append.mp at' with g | tail
      · rw [shape.scope]
        exact sign g key
      · have eq := List.mem_singleton.mp tail
        rw [eq] at key
        cases key
    · intro t i allow row
      rw [shape.context] at allow row
      obtain ⟨y,g,k⟩ := boxed N t i allow row
      have pin : y ∈ p.ports := by rw [eP]; exact List.mem_append_left _ g
      exact ⟨y,pin,k⟩
  · contradiction

def old (r : Request) : List GuardCell :=
  r.ports.filterMap (fun p =>
    match p.coordinate with
    | .guard s i => some ⟨s,i,nominal r.scope s i,r.target.length-p.index⟩
    | _ => none)

structure Pick (r : Request) (g : GuardCell) : Prop where
  tag : g.tag = nominal r.scope g.sort g.index
  lower : 0 < g.fromTail
  upper : g.fromTail ≤ r.target.length
  face : r.target[r.target.length-g.fromTail]? = some (pos (.guard g.sort g.tag))

theorem allOld {r : Request} (T : Table r) {g : GuardCell} (m : g ∈ old r) : Pick r g := by
  obtain ⟨p,hp,e⟩ := List.mem_filterMap.mp m
  cases q : p.coordinate with
  | left i | right i => simp [q] at e
  | guard s i =>
    have eq : (⟨s,i,nominal r.scope s i,r.target.length-p.index⟩ : GuardCell) = g := by simpa [q] using e
    subst g
    obtain ⟨b,h⟩ := physical T hp
    have ix : r.target.length-(r.target.length-p.index) = p.index := by omega
    have lo : 0 < r.target.length-p.index := by omega
    have hi : r.target.length-p.index ≤ r.target.length := Nat.sub_le _ _
    refine ⟨rfl,lo,hi,?_⟩
    change r.target[r.target.length-(r.target.length-p.index)]? = _
    rw [ix,h,T.every p hp s i q]

theorem oldFound {r : Request} (T : Table r) (t : SortTy) (i : Nat)
    (allow : r.context.allows t = true) (hi : i < r.context.depth t) :
    ∃ g ∈ old r, g.sort = t ∧ g.index = i := by
  obtain ⟨p,m,h⟩ := T.found t i allow hi
  refine ⟨⟨t,i,nominal r.scope t i,r.target.length-p.index⟩,List.mem_filterMap.mpr ⟨p,m,?_⟩,rfl,rfl⟩
  simp [h]

end StockIndOriginalGuardTable
