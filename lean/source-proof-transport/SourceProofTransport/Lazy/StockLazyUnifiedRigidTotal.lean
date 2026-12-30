
import SourceProofTransport.Lazy.StockLazyUnifiedRigidDirectTotal
import SourceProofTransport.Lazy.StockLazyUnifiedRigidRoutes
import SourceProofTransport.Lazy.StockLazyUnifiedRigidComplete

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open Z3Source StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedPreparation
open StockIndexedCutTree.Full.Graft.LazyStructural (weakenL weakenR contractL contractR)

def IsRigid : Pf → Prop
  | .id .. | .botL => True
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p |
    .negL p | .negR p | .andL1 _ p | .andL2 _ p | .impR p | .orR1 _ p | .orR2 _ p => IsRigid p
  | .cut _ l r | .andR l r | .impL l r | .orL l r => IsRigid l ∧ IsRigid r
  | _ => False

def nodes : Pf → Nat
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p |
    .negL p | .negR p | .andL1 _ p | .andL2 _ p | .impR p | .orR1 _ p | .orR2 _ p => nodes p+1
  | .cut _ l r | .andR l r | .impL l r | .orL l r => nodes l+nodes r+1
  | _ => 1

theorem positiveNodes (p : Pf) : 0 < nodes p := by
  cases p <;> simp [nodes]

theorem useMono {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (u : Handle R k F) {p : Pf} {i : Nat} (enough : 4*nodes p+1 ≤ i)
    (v : StockLazyShellLocal.View R k F) (head : StockLazyUnifiedFront.revealHead hk (.authored u) =
      .rule (StockLazyUnifiedFront.thinView v)) (actual : v.h.source.cursor.proof = p)
    (kid : ∀ {D : Frame} (h : Handle R k D), h.source.cursor.proof = p →
      ∀ j, 4*nodes p ≤ j → Uses hk j (.authored h)) :
    Uses hk i (.authored u) := by
  cases i with
  | zero => omega
  | succ j => exact usesThinHead hk (.authored u) j v head (kid _ actual j (by omega))

theorem useBranch {R : Root} {k : Nat} {F : Frame} (hk : 1 < k)
    (u : Handle R k F) {L K : Pf} {i : Nat}
    (enough : 4*(nodes L+nodes K)+2 ≤ i)
    (s : StockLazyShellLocal.Shell R k F)
    (head : StockLazyUnifiedFront.revealHead hk (.authored u) = .rule (StockLazyUnifiedFront.shellHead s))
    (actual : shellKids s = (L,K))
    (left : ∀ {D : Frame} (h : Handle R k D), h.source.cursor.proof = L →
      ∀ j, 4*nodes L ≤ j → Uses hk j (.authored h))
    (right : ∀ {D : Frame} (h : Handle R k D), h.source.cursor.proof = K →
      ∀ j, 4*nodes K ≤ j → Uses hk j (.authored h)) :
    Uses hk i (.authored u) := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i =>
      let G {D : Frame} (v : Handle R k D) := Uses hk i (.authored v)
      exact usesShellHead (Good:=@G) hk (.authored u) i s head (fun l r own =>
        let e := Prod.mk.inj (own.symm.trans actual)
        ⟨left _ e.1 i (by omega),right _ e.2 i (by omega)⟩) (fun _ h => h)

theorem sourceRigidAt {R : Root} {k : Nat} (hk : 1 < k) (p : Pf) (r : IsRigid p) :
    ∀ {F : Frame} (u : Handle R k F), u.source.cursor.proof = p →
      ∀ i, 4 * nodes p ≤ i → Uses hk i (.authored u) := by
  induction p with
  | id a =>
    intro F u own i bound
    cases i with
    | zero => simp [nodes] at bound
    | succ i => exact usesTerminal hk u i (.inr ⟨a,own⟩)
  | botL =>
    intro F u own i bound
    cases i with
    | zero => simp [nodes] at bound
    | succ i => exact usesTerminal hk u i (.inl own)
  | wkL a p ih =>
    intro F u own i bound
    have enough : 4*nodes p+1 ≤ i := by simp only [nodes] at bound; omega
    exact useMono hk u enough _ (source_wkL hk u a p own) (weakenLChild u a p own) (ih r)
  | wkR a p ih =>
    intro F u own i bound
    have enough : 4*nodes p+1 ≤ i := by simp only [nodes] at bound; omega
    exact useMono hk u enough _ (source_wkR hk u a p own) (weakenRChild u a p own) (ih r)
  | ctrL p ih =>
    intro F u own i bound
    have enough : 4*nodes p+1 ≤ i := by simp only [nodes] at bound; omega
    exact useMono hk u enough _ (source_ctrL hk u p own) (contractLChild u p own) (ih r)
  | ctrR p ih =>
    intro F u own i bound
    have enough : 4*nodes p+1 ≤ i := by simp only [nodes] at bound; omega
    exact useMono hk u enough _ (source_ctrR hk u p own) (contractRChild u p own) (ih r)
  | unfocusL j p ih =>
    intro F u own i bound
    have enough : 4*nodes p+1 ≤ i := by simp only [nodes] at bound; omega
    exact useMono hk u enough _ (source_unfocusL hk u j p own) (unfocusChild u .left j p own) (ih r)
  | unfocusR j p ih =>
    intro F u own i bound
    have enough : 4*nodes p+1 ≤ i := by simp only [nodes] at bound; omega
    exact useMono hk u enough _ (source_unfocusR hk u j p own) (unfocusChild u .right j p own) (ih r)
  | cut a L K il ir =>
    intro F u own i bound
    have enough : 4*(nodes L+nodes K)+2 ≤ i := by simp only [nodes] at bound; omega
    exact useBranch hk u enough _ (source_cut hk u a L K own) (cutOrigin u a L K own hk _).1 (il r.1) (ir r.2)
  | andR L K il ir =>
    intro F u own i bound
    have enough : 4*(nodes L+nodes K)+2 ≤ i := by simp only [nodes] at bound; omega
    exact useBranch hk u enough _ (source_andR hk u L K own) (andOrigin u L K own _).1 (il r.1) (ir r.2)
  | negL p ih =>
    intro F u own i bound
    have enough : 4*nodes p+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,w,geo,_⟩ := prepareNegL u own
    have ch : UnarySource u.source.cursor.proof p := by rw [own]; rfl
    exact authoredUnaryUses hk u p ch w geo enough (ih r)
  | negR p ih =>
    intro F u own i bound
    have enough : 4*nodes p+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,w,geo,_⟩ := prepareNegR u own
    have ch : UnarySource u.source.cursor.proof p := by rw [own]; rfl
    exact authoredUnaryUses hk u p ch w geo enough (ih r)
  | andL1 b p ih =>
    intro F u own i bound
    have enough : 4*nodes p+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,w,geo,_⟩ := prepareAndL1 u own
    have ch : UnarySource u.source.cursor.proof p := by rw [own]; rfl
    exact authoredUnaryUses hk u p ch w geo enough (ih r)
  | andL2 a p ih =>
    intro F u own i bound
    have enough : 4*nodes p+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,w,geo,_⟩ := prepareAndL2 u own
    have ch : UnarySource u.source.cursor.proof p := by rw [own]; rfl
    exact authoredUnaryUses hk u p ch w geo enough (ih r)
  | impR p ih =>
    intro F u own i bound
    have enough : 4*nodes p+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,w,geo,_⟩ := prepareImpR u own
    have ch : UnarySource u.source.cursor.proof p := by rw [own]; rfl
    exact authoredUnaryUses hk u p ch w geo enough (ih r)
  | orR1 b p ih =>
    intro F u own i bound
    have enough : 4*nodes p+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,w,geo,_⟩ := prepareOrR1 u own
    have ch : UnarySource u.source.cursor.proof p := by rw [own]; rfl
    exact authoredUnaryUses hk u p ch w geo enough (ih r)
  | orR2 a p ih =>
    intro F u own i bound
    have enough : 4*nodes p+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,w,geo,_⟩ := prepareOrR2 u own
    have ch : UnarySource u.source.cursor.proof p := by rw [own]; rfl
    exact authoredUnaryUses hk u p ch w geo enough (ih r)
  | impL L K il ir =>
    intro F u own i bound
    have enough : 4*(nodes L+nodes K)+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,y,w,gl,gr,_⟩ := prepareImpL u own
    have ch : ForkSource u.source.cursor.proof L K := by rw [own]; exact ⟨rfl,rfl⟩
    apply authoredBinaryUses hk u L K ch w gl gr enough
    intro D h e t fuel
    rcases e with e|e
    · exact il r.1 h e t (by omega)
    · exact ir r.2 h e t (by omega)
  | orL L K il ir =>
    intro F u own i bound
    have enough : 4*(nodes L+nodes K)+4 ≤ i := by simpa [nodes,Nat.mul_add] using bound
    obtain ⟨x,y,w,gl,gr,_⟩ := prepareOrL u own
    have ch : ForkSource u.source.cursor.proof L K := by rw [own]; exact ⟨rfl,rfl⟩
    apply authoredBinaryUses hk u L K ch w gl gr enough
    intro D h e t fuel
    rcases e with e|e
    · exact il r.1 h e t (by omega)
    · exact ir r.2 h e t (by omega)
  | _ => contradiction

theorem actualRigidCompilation {R : Root} {k : Nat} {F : Frame}
    (hk : 1 < k) (u : Handle R k F) (rigid : IsRigid u.source.cursor.proof) :
    ∃ body : Body F, ∃ exact : Emits hk (.authored u) body,
      compile? hk (4 * nodes u.source.cursor.proof) (.authored u) = some ⟨body,exact⟩ := by
  obtain ⟨out,e⟩ := Option.isSome_iff_exists.mp
    (sourceRigidAt hk u.source.cursor.proof rigid u rfl _ (Nat.le_refl _))
  exact ⟨out.1,out.2,e⟩

#print axioms actualRigidCompilation
end Aperture.Tier.RigidLazyCompiler
