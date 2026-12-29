import SourceProofTransport.Lazy.StockLazyUnifiedPreparation

set_option warningAsError true

namespace StockLazyUnifiedPreparation
open Z3Source RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Cursor nominal)
open StockLazyLogicalPlan (scopeFrame recipeChoices)
open StockCanonicalArc (Hop Op Wanted)

theorem guardWidth (ν : Names) (c : Ctx) :
    (StockNominalShells.guardsAt ν c).length = (freeGuards c).length := by
  simp only [StockNominalShells.guardsAt,freeGuards,List.length_flatMap,List.length_map]

theorem leftSlot {c : Ctx} {q : Seq} (ν : Names) (extra : Br) {i : Nat} {a : Fm}
    (e : q.ant[i]? = some a) :
    (extra ++ StockNominalShells.bracket ν c q)[StockLogicalBase.physical c q extra.length (.old .left i)]? = some (pos (form ν a)) := by
  have inLeft : i < q.ant.length := (List.getElem?_eq_some_iff.mp e).1
  simp only [StockLogicalBase.physical,StockNominalShells.bracket,List.append_assoc]
  let w := (StockNominalShells.guardsAt ν c).length
  have same : (freeGuards c).length = w := (guardWidth ν c).symm
  rw [same,List.getElem?_append_right (by omega)]
  have f : extra.length + w + i - extra.length = w+i := by omega
  rw [f,List.getElem?_append_right (by exact Nat.le_add_right _ _)]
  have g : w+i-w = i := by omega
  rw [g,List.getElem?_append_left (by simpa only [List.length_map] using inLeft)]
  simp only [List.getElem?_map,e,Option.map_some]

theorem rightSlot {c : Ctx} {q : Seq} (ν : Names) (extra : Br) {i : Nat} {a : Fm}
    (e : q.suc[i]? = some a) :
    (extra ++ StockNominalShells.bracket ν c q)[StockLogicalBase.physical c q extra.length (.old .right i)]? = some (neg (form ν a)) := by
  simp only [StockLogicalBase.physical,StockNominalShells.bracket,List.append_assoc]
  let w := (StockNominalShells.guardsAt ν c).length
  have same : (freeGuards c).length = w := (guardWidth ν c).symm
  rw [same,List.getElem?_append_right (by omega)]
  have f : extra.length + w + q.ant.length + i - extra.length = w+q.ant.length+i := by omega
  rw [f,List.getElem?_append_right (by omega)]
  have g : w+q.ant.length+i-w = q.ant.length+i := by omega
  rw [g,List.getElem?_append_right (by simp only [List.length_map]; omega)]
  have j : q.ant.length+i-q.ant.length = i := by omega
  rw [List.length_map,j]
  simp only [List.getElem?_map,e,Option.map_some]

/-- The arbitrary source NegR yields exactly one primitive checked hop,
not just successful preparation on a fixed root. -/
theorem authoredNegR {u : Cursor} {p : Pf} {q : Seq}
    (own : u.proof = .negR p) (accepted : infer u.ctx u.proof = some q) :
    ∃ x : Wanted, recipeChoices u u.sourcePath = some ([x],none) ∧
      WalkOK u.ctx.length (StockNominalShells.bracket (nominal u.binders) u.ctx q)
        x.reads (x.arc.formArc.added ++ StockNominalShells.bracket (nominal u.binders) u.ctx q) := by
  have pd : infer u.ctx (.negR p) = some q := own ▸ accepted
  cases child : infer u.ctx p with
  | none => simp [infer,child] at pd
  | some kid =>
    cases kid with
    | mk ga de =>
      cases ga with
      | nil => simp [infer,child] at pd
      | cons a L =>
        have A : q = ⟨L,.neg a :: de⟩ := (Option.some.inj (by simpa [infer,child] using pd)).symm
        subst q
        let ν := nominal u.binders
        have focus : (StockNominalShells.bracket ν u.ctx ⟨L,.neg a::de⟩)[StockLogicalBase.physical u.ctx ⟨L,.neg a::de⟩ 0 (.old .right 0)]? =
              some (neg (E.neg (form ν a))) := rightSlot (c:=u.ctx) (q:=⟨L,.neg a::de⟩) ν [] (i:=0) (a:=.neg a) rfl
        have walk : WalkOK u.ctx.length (StockNominalShells.bracket ν u.ctx ⟨L,.neg a::de⟩)
            [⟨.notF (form ν a),some (StockLogicalBase.physical u.ctx ⟨L,.neg a::de⟩ 0 (.old .right 0))⟩]
            ([pos (form ν a)] ++ StockNominalShells.bracket ν u.ctx ⟨L,.neg a::de⟩) :=
          .step focus rfl .done
        unfold recipeChoices
        simp only [own,StockCanonicalArcAll.logical,pd,child,Option.bind_eq_bind,Option.bind_some]
        exact ⟨_,rfl,walk⟩

#print axioms leftSlot
#print axioms rightSlot
#print axioms authoredNegR
end StockLazyUnifiedPreparation
