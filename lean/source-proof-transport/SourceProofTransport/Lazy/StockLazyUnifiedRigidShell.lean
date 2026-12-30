
import SourceProofTransport.Lazy.StockLazyUnifiedRigidCompile

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open Z3Source RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal

def shellKids {R : Root} {k : Nat} {F : Frame} : Shell R k F → Pf × Pf
  | .cut _ _ _ _ L R | .andF _ _ _ _ _ L R =>
    (L.h.source.cursor.proof,R.h.source.cursor.proof)

def isCut {R : Root} {k : Nat} {F : Frame} : Shell R k F → Bool
  | .cut .. => true
  | .andF .. => false

theorem shellTransport {R : Root} {k : Nat} {F D : Frame}
    (e : F = D) (s : Shell R k F) :
    shellKids (e ▸ s) = shellKids s ∧ isCut (e ▸ s) = isCut s := by
  cases e
  exact ⟨rfl,rfl⟩

theorem cutOrigin {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (a : Fm) (L K : Pf) (own : h.source.cursor.proof = .cut a L K) (hk : 1 < k)
    (input : CutInput h.source.cursor.ctx a L K h.source.header) :
    let out := revealCutHeader h a L K own input hk
    shellKids out = (L,K) ∧ isCut out = true := by
  dsimp only
  rcases h with ⟨s,height,frame,sort⟩
  unfold revealCutHeader
  dsimp only
  generalize splitFrame _ _ _ = layout
  cases layout with
  | mk G M e gEq mEq =>
    generalize splitFrame _ _ mEq = sides
    cases sides with
    | mk P D f pEq dEq =>
      cases f
      exact shellTransport _ (revealAuthCut ..)

theorem andOrigin {R : Root} {k : Nat} {F : Frame} (h : Handle R k F)
    (L K : Pf) (own : h.source.cursor.proof = .andR L K)
    (input : AndInput h.source.cursor.ctx L K h.source.header) :
    let out := revealAndHeader h L K own input
    shellKids out = (L,K) ∧ isCut out = false := by
  rcases h with ⟨s,height,frame,sort⟩
  unfold revealAndHeader
  dsimp only
  generalize splitFrame _ _ _ = layout
  cases layout with
  | mk P M e pEq mEq =>
    cases M with
    | nil => simp [bracket] at mEq
    | cons row D =>
      rcases row with ⟨r,v⟩
      have pair := List.cons.inj mEq
      cases pair with
      | intro he ht =>
        cases he
        exact shellTransport _ (revealAuthAnd ..)

#print axioms cutOrigin
#print axioms andOrigin
end Aperture.Tier.RigidLazyCompiler
