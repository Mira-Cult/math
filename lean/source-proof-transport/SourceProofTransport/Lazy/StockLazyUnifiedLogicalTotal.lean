import SourceProofTransport.Lazy.StockLazyUnifiedDirect
import SourceProofTransport.Lazy.StockLazyUnifiedSelectedGo
import SourceProofTransport.Lazy.StockLazyUnifiedQuantTotal
import SourceProofTransport.Lazy.StockLazyUnifiedNegR
import SourceProofTransport.Lazy.StockLazyUnifiedThree
import SourceProofTransport.Lazy.StockLazyUnifiedPos
import SourceProofTransport.Lazy.StockLazyUnifiedBinary

set_option warningAsError true

namespace StockLazyUnifiedFront
open Z3Source RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root asRule)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedCommand StockLazyUnifiedCell StockLazyUnifiedPreparation

theorem allSourceLogical {R : Root} {k : Nat} {C F : Frame} (hk : 1 < k) (h : Handle R k F)
    (g : Env (Code R k) k C F) (logical : asRule h.source.cursor.proof = none) :
    ∃ q, next hk (.exec (.authored h) g) = .act (.go q) := by
  by_cases direct : directRule h.source.cursor.proof = true
  · exact directGo hk h g direct
  have route : requiresRecipe h.source.cursor.proof = true := by
    cases src : h.source.cursor.proof <;> simp_all [directRule,requiresRecipe,asRule]
  have supplies : ∃ i : Instr (Code R k) k F, selectPlan h = some (.rule i) := by
    cases src : h.source.cursor.proof <;>
      simp only [src,requiresRecipe,Bool.false_eq_true] at route <;> try contradiction
    case negL p =>
      obtain ⟨x,one,gx,mono⟩ := prepareNegL h src
      exact compiledUnary h x one gx mono
    case negR p =>
      obtain ⟨x,one,gx,a,ops⟩ := prepareNegR h src
      exact compiledUnary h x one gx (ops.symm ▸ .cons trivial .nil)
    case andL1 b p =>
      obtain ⟨x,one,gx,mono⟩ := prepareAndL1 h src
      exact compiledUnary h x one gx mono
    case andL2 a p =>
      obtain ⟨x,one,gx,mono⟩ := prepareAndL2 h src
      exact compiledUnary h x one gx mono
    case impR p =>
      obtain ⟨x,one,gx,K,A,B,Z,ops⟩ := prepareImpR h src
      exact compiledUnary h x one gx (ops.symm ▸ .cons trivial (.cons trivial (.cons trivial .nil)))
    case orR1 b p =>
      obtain ⟨x,one,gx,K,A,B,Z,ops⟩ := prepareOrR1 h src
      exact compiledUnary h x one gx (ops.symm ▸ .cons trivial (.cons trivial (.cons trivial .nil)))
    case orR2 a p =>
      obtain ⟨x,one,gx,K,A,B,Z,ops⟩ := prepareOrR2 h src
      exact compiledUnary h x one gx (ops.symm ▸ .cons trivial (.cons trivial (.cons trivial .nil)))
    case impL l r =>
      obtain ⟨x,y,head,gx,gy,shape⟩ := prepareImpL h src
      exact compiledBinary h x y head gx gy shape
    case orL l r =>
      obtain ⟨x,y,head,gx,gy,shape⟩ := prepareOrL h src
      exact compiledBinary h x y head gx gy shape
    case allR => exact compiled_allR h src
    case exL => exact compiled_exL h src
    case allL => exact compiled_allL h hk src
    case exR => exact compiled_exR h hk src
  obtain ⟨i,f⟩ := supplies
  exact ⟨exec i g,selectedGo hk h g route i f⟩

#print axioms allSourceLogical
end StockLazyUnifiedFront
