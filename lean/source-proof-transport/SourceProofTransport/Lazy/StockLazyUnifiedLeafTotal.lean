import SourceProofTransport.Lazy.StockLazyUnifiedFront

set_option warningAsError true

namespace StockLazyUnifiedFront
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope
open StockLazyShellLocal (Handle Leaf)

private def guardKeyList (c : Ctx) : List (SortTy × Nat) :=
  (List.range c.length).flatMap fun i =>
    let s := SortTy.ofLevel i
    (List.range (c.depth s)).map fun j => (s,j)

theorem guardPortsRows (n : Cursor) :
    (guardPorts n).map Port.row = StockNominalShells.guardsAt (nominal n.binders) n.ctx := by
  let keys := guardKeyList n.ctx
  unfold guardPorts
  rw [List.map_map]
  change (keys.zip (List.range keys.length)).map (fun z =>
    pos (.guard z.1.1 (nominal n.binders z.1.1 z.1.2))) = _
  have fst : (keys.zip (List.range keys.length)).map Prod.fst = keys :=
    List.map_fst_zip (by simp)
  let mark := fun q : SortTy × Nat => pos (.guard q.1 (nominal n.binders q.1 q.2))
  calc
    (keys.zip (List.range keys.length)).map (fun z => mark z.1) =
      ((keys.zip (List.range keys.length)).map Prod.fst).map mark := by simp [List.map_map,Function.comp_def]
    _ = keys.map mark := congrArg (List.map mark) fst
    _ = _ := by simp [keys,guardKeyList,mark,StockNominalShells.guardsAt,List.map_flatMap,List.map_map,Function.comp_def]

theorem guardPortsIndex (n : Cursor) :
    (guardPorts n).map Port.index = List.range (guardPorts n).length := by
  unfold guardPorts
  simp only [List.length_map,List.length_zip,List.length_range,Nat.min_self,List.map_map]
  exact List.map_snd_zip (by simp)

theorem guardPortsWidth (n : Cursor) :
    (guardPorts n).length = (StockNominalShells.guardsAt (nominal n.binders) n.ctx).length := by
  rw [← guardPortsRows,List.length_map]

def PlainTheory : Rule → Prop
  | .eqSubst .. => False
  | _ => True

theorem reservePlain {R : Root} {n : Cursor} {p : Site} {r : Rule}
    (eq : asRule n.proof = some r) (plain : PlainTheory r) (out : Fm) :
    ∃ s, reserveAt R p n ⟨[],[out]⟩ = some s := by
  cases r <;> try exact False.elim plain
  all_goals
    simp [reserveAt,eq,Option.bind_eq_bind,guardPortsRows,guardPortsIndex,guardPortsWidth,
      StockNominalShells.bracket,List.range_succ]

theorem reserveEqSubst {R : Root} {n : Cursor} {p : Site} {s : SortTy} {x y : Tm} {a : Fm}
    (eq : asRule n.proof = some (.eqSubst s x y a)) (eqF subj out : Fm) :
    ∃ g, reserveAt R p n ⟨[eqF,subj],[out]⟩ = some g := by
  simp [reserveAt,eq,Option.bind_eq_bind,guardPortsRows,guardPortsIndex,guardPortsWidth,
    StockNominalShells.bracket,List.range_succ]

theorem originalLeafTotal {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (kind : (asRule u.source.cursor.proof).isSome = true) :
    ∃ p : Leaf u, Leaf.prepare u = some p := by
  have inhabited : ∃ (w : Request), reserveAt R u.source.path u.source.cursor u.source.header = some w := by
    have accepted := u.source.checked
    cases src : u.source.cursor.proof <;> simp only [src,asRule,Option.isSome_none,Bool.false_eq_true] at kind
    all_goals try contradiction
    all_goals rw [src] at accepted
    all_goals simp only [infer] at accepted
    all_goals split at accepted <;> try contradiction
    all_goals
      have z := congrArg asRule src
      simp only [asRule] at z
      have h := (Option.some.inj accepted).symm
      rw [h]
      first | exact reservePlain (R:=R) (n:=u.source.cursor) (p:=u.source.path) z trivial _
            | exact reserveEqSubst (R:=R) (n:=u.source.cursor) (p:=u.source.path) z _ _ _
  obtain ⟨w,e⟩ := inhabited
  refine ⟨⟨w,e⟩,?_⟩
  unfold Leaf.prepare
  split
  · rename_i absent
    rw [e] at absent
    contradiction
  · rename_i a got
    have same := Option.some.inj (got.symm.trans e)
    cases same
    rfl


theorem theoryNoTerminal {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (kind : (asRule h.source.cursor.proof).isSome = true) :
    StockLazyTerminal.prepare h = none := by
  unfold StockLazyTerminal.prepare
  split <;> simp_all [asRule]

theorem exactTheoryHead {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (h : Handle R k F)
    (kind : (asRule h.source.cursor.proof).isSome = true)
    (p : Leaf h) (issued : Leaf.prepare h = some p) :
    originalHead hk h = .demand p (.named F) := by
  have noT := theoryNoTerminal h kind
  unfold originalHead
  split <;> simp_all [asRule]

theorem exactTheoryPending {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k) (h : Handle R k F)
    (g : StockLazyUnifiedCell.Env (Code R k) k C F) (kind : (asRule h.source.cursor.proof).isSome = true) :
    ∃ p : Leaf h, Leaf.prepare h = some p ∧
      next hk (.exec (.authored h) g) = .pending ⟨F,F,h,p,.named F,g⟩ := by
  obtain ⟨p,issued⟩ := originalLeafTotal h kind
  have result : revealHead hk (.authored h) = .demand p (.named F) := exactTheoryHead hk h kind p issued
  exact ⟨p,issued,by simp only [next,result]⟩

#print axioms exactTheoryPending

#print axioms originalLeafTotal
end StockLazyUnifiedFront
