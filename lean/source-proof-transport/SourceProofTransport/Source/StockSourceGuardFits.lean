import SourceProofTransport.Source.StockSingletonSourcePorts

/-! Every selected guard port of an actually sealed original source
is an in-scope source guard, not merely a signed formula in a roof. -/
namespace StockSourceGuardFits
open Z3Source RichGentzen RichGentzen.Signed StockTheoryLeafEnvelope

theorem keyFits {c : Ctx} {s : SortTy} {i : Nat} (H : (s,i) ∈ StockIndOriginalGuardTable.keys c) :
    c.allows s = true ∧ i < c.depth s := by
  obtain ⟨n,N,V⟩ := List.mem_flatMap.mp H
  obtain ⟨j,J,e⟩ := List.mem_map.mp V
  have t : SortTy.ofLevel n = s := congrArg Prod.fst e
  have same : j = i := congrArg Prod.snd e
  rw [same,t] at J
  refine ⟨decide_eq_true ?_,List.mem_range.mp J⟩
  change s.level < c.length
  rw [← t,SortTy.level_ofLevel]
  exact List.mem_range.mp N

theorem guardFits {N : Cursor} {p : Port} {s : SortTy} {i : Nat}
    (mem : p ∈ guardPorts N) (key : p.coordinate = .guard s i) :
    N.ctx.allows s = true ∧ i < N.ctx.depth s := by
  unfold guardPorts at mem
  obtain ⟨⟨⟨a,j⟩,n⟩,H,rfl⟩ := List.mem_map.mp mem
  have eq : SourcePos.guard a j = .guard s i := key
  cases eq
  obtain ⟨j0,look⟩ := List.mem_iff_getElem?.mp H
  have u := (List.getElem?_zip_eq_some.mp look).1
  exact keyFits (List.mem_iff_getElem?.mpr ⟨j0,u⟩)

theorem atAt {R : Root} {path : Site} {N : Cursor} {q : Seq} {r : Request}
    (D : reserveAt R path N q = some r) {p : Port} (M : p ∈ r.ports) {s : SortTy} {i : Nat}
    (key : p.coordinate = .guard s i) : p ∈ guardPorts N := by
  unfold reserveAt at D
  cases h : asRule N.proof with
  | none => simp [h] at D
  | some k =>
    cases hs : q.suc with
    | nil => simp [h,hs] at D
    | cons a tail =>
      cases tail with
      | cons b tail => simp [h,hs] at D
      | nil =>
        let gs := guardPorts N
        let ν := nominal N.binders
        let out : Signed := neg (form ν a)
        let C := StockNominalShells.bracket ν N.ctx q
        let rows :=
          match k,q.ant with
          | .eqSubst _ _ _ _, [eq,subject] =>
            some [Port.mk gs.length .equalityInput (.left 0) (pos (form ν eq)),
                  Port.mk (gs.length+1) .subjectInput (.left 1) (pos (form ν subject)),
                  Port.mk (gs.length+2) .result (.right 0) out]
          | .eqSubst _ _ _ _, _ => none
          | _,[] => some [Port.mk gs.length .result (.right 0) out]
          | _,_ => none
        have Q : (do
            let ls ← rows
            let ps := gs ++ ls
            if ps.map Port.row = C ∧ ps.map Port.index = List.range C.length then
              some (Request.mk R path N.targetPath N.binders N.ctx k q ps C) else none) = some r := by
          rw [h,hs] at D
          exact D
        cases eq : rows with
        | none => simp [eq] at Q
        | some ls =>
          by_cases f : (gs++ls).map Port.row = C ∧ (gs++ls).map Port.index = List.range C.length
          · have e : Request.mk R path N.targetPath N.binders N.ctx k q (gs++ls) C = r :=
              Option.some.inj (by simpa only [eq,Option.bind_eq_bind,Option.bind,ite_eq_left f] using Q)
            rw [← e] at M
            have b : p ∈ gs ++ ls := M
            rcases List.mem_append.mp b with left | right
            · exact left
            · cases k <;> cases A : q.ant <;> simp [rows,A] at eq
              all_goals try (subst ls; simp_all [out,gs])
              rename_i k _ _ _ l L
              cases L with
              | nil => simp at eq
              | cons u us =>
                cases us <;> simp at eq
                subst ls
                simp only [List.mem_cons,List.not_mem_nil,or_false] at right
                rcases right with E | E | E <;> rw [E] at key <;> cases key
          · simp only [eq,Option.bind_eq_bind,Option.bind,ite_eq_right f] at Q
            contradiction

theorem original {R : Root} {path : Site} (s : Sealed R path)
    {p : Port} (m : p ∈ s.request.ports) {t : SortTy} {i : Nat}
    (h : p.coordinate = .guard t i) :
    s.request.context.allows t = true ∧ i < s.request.context.depth t := by
  obtain ⟨N,q,S,I,V⟩ := StockTheorySourceView.ownView s
  have eq : reserveAt R path N q = some s.request := by
    have s' := s.issued
    unfold reserve at s'
    rw [S] at s'
    change (infer N.ctx N.proof).bind (reserveAt R path N) = _ at s'
    rwa [I] at s'
  rw [V.context]
  exact guardFits (atAt eq m h) h

end StockSourceGuardFits
