import SourceProofTransport.Lazy.StockLazyUnifiedFront

set_option warningAsError true

namespace StockLazyUnifiedFront
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCommand StockLazyUnifiedCell

def directRule : Pf → Bool
  | .wkL .. | .wkR .. | .ctrL .. | .ctrR .. | .unfocusL .. | .unfocusR ..
  | .cut .. | .andR .. | .id .. | .botL => true
  | _ => false

def Head.IsImmediate {R : Root} {k : Nat} {F : Frame} : Head R k F → Prop
  | .rule _ | .ident .. => True
  | _ => False

theorem directTerminal {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (recognised : h.source.cursor.proof = .botL ∨ ∃ a, h.source.cursor.proof = .id a) :
    ∃ t, StockLazyTerminal.prepare h = some t := by
  unfold StockLazyTerminal.prepare
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · rename_i noBot noId
    rcases recognised with e|⟨a,e⟩
    · exact False.elim (noBot e)
    · exact False.elim (noId a e)

theorem directImmediate {R : Root} {k : Nat} {F : Frame} (hk : 1 < k) (h : Handle R k F)
    (direct : directRule h.source.cursor.proof = true) : (originalHead hk h).IsImmediate := by
  unfold originalHead
  split <;> try exact True.intro
  rename_i wkL wkR uL uR cL cR cut andR
  have tr : h.source.cursor.proof = .botL ∨ ∃ a, h.source.cursor.proof = .id a := by
    cases src : h.source.cursor.proof <;> simp only [src,directRule] at direct
    all_goals first
      | exact .inl rfl
      | exact .inr ⟨_,rfl⟩
      | contradiction
      | exact False.elim (wkL _ _ src)
      | exact False.elim (wkR _ _ src)
      | exact False.elim (uL _ _ src)
      | exact False.elim (uR _ _ src)
      | exact False.elim (cL _ src)
      | exact False.elim (cR _ src)
      | exact False.elim (cut _ _ _ src)
      | exact False.elim (andR _ _ src)
  obtain ⟨t,yes⟩ := directTerminal h tr
  rw [yes]
  cases t <;> exact True.intro

theorem immediateGo {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k) (p : Code R k F)
    (g : Env (Code R k) k C F) (ok : (revealHead hk p).IsImmediate) :
    ∃ q, next hk (.exec p g) = .act (.go q) := by
  cases h : revealHead hk p with
  | rule i => exact ⟨exec i g,by simp only [next,h]⟩
  | ident l r => exact ⟨.play (g.read l) (g.read r) (.nil _),by simp only [next,h]⟩
  | demand | guard | uncompiled => rw [h] at ok; contradiction

theorem directGo {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k) (h : Handle R k F)
    (g : Env (Code R k) k C F) (direct : directRule h.source.cursor.proof = true) :
    ∃ q, next hk (.exec (.authored h) g) = .act (.go q) :=
  immediateGo hk (.authored h) g (directImmediate hk h direct)

#print axioms directGo
end StockLazyUnifiedFront
