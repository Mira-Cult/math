import SourceProofTransport.Source.StockHigherCovNatScope
import SourceProofTransport.Source.StockScopedDescChildren

/-! Uniform family bridging authored compound Nat argument descriptors
to exact set-pointer descriptors at the other finite ranks. -/
namespace StockHigherScopedOperand
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockScopedDescMove StockHigherCovNatScope

theorem natType {k C off d a b} (H : Here k C off d a b) :
    OK k [] a (.obj 0) ∧ OK k [] b (.obj 0) := by
  induction H with
  | read l r _ => exact ⟨l,r⟩
  | term p _ ty => exact ⟨ty,ty⟩
  | sym _ ih => exact ⟨ih.2,ih.1⟩
  | trans _ _ ia ib => exact ⟨ia.1,ib.2⟩

theorem natEnds {k C off d a b} (H : Here k C off d a b) : d.ends = some (a,b) := by
  induction H with
  | read => rfl
  | term => rfl
  | sym _ ih => simp [Desc.ends,ih]
  | trans _ _ ia ib => simp [Desc.ends,ia,ib]

theorem natPrefix {k C off d a b} (H : Here k C off d a b) (P : Br) :
    Here k (P++C) off (d.raise P.length) a b := by
  induction H with
  | @read x y i tx ty e =>
    apply Here.read tx ty
    rw [show off+(P.length+i) = P.length+(off+i) by omega,StockPreparedNatPair.hereOrOld]
    exact e
  | term p base typed =>
    have lift : Between C (P++C) off (off+P.length) := ⟨⟨P,rfl,rfl⟩⟩
    have b := termBaseLater lift p base
    apply Here.term (p.raise P.length)
    · rw [raiseJoin]
      change StockPreparedNatPair.Base k ⟨p.authored,p.values,(p.raise (P.length+off)).basis⟩ (P++C)
      rw [Nat.add_comm P.length off]
      exact b
    · exact typed
  | sym _ ih => exact .sym ih
  | trans _ _ left right => exact .trans left right

def Bound (k : Nat) (s : SortTy) (C : Br) (d : Desc) (x y : E) : Prop :=
  match s with
  | .nat => Here k C 0 d x y
  | .set t => Scoped k (.set t) C 0 d x y

theorem types {k s C d x y} (b : Bound k s C d x y) : OK k [] x (.obj s.level) ∧ OK k [] y (.obj s.level) := by
  cases s
  · exact natType b
  · exact StockScopedDescMove.typed b

theorem ends {k s C d x y} (b : Bound k s C d x y) : d.ends = some (x,y) := by
  cases s
  · exact natEnds b
  · exact StockScopedDescMove.ends b

theorem rev {k s C d x y} (b : Bound k s C d x y) : Bound k s C (.sym d) y x := by
  cases s
  · exact Here.sym b
  · exact Scoped.sym b

theorem chain {k s C d e x y z} (l : Bound k s C d x y) (r : Bound k s C e y z) : Bound k s C (.trans d e) x z := by
  cases s
  · exact Here.trans l r
  · exact Scoped.trans l r

theorem preface {k s C d x y} (b : Bound k s C d x y) (P : Br) :
    Bound k s (P++C) (d.raise P.length) x y := by
  cases s
  · exact natPrefix b P
  · exact StockScopedDescChildren.raiseScopes b P

theorem later {k s C D d x y} (b : Bound k s C d x y) (e : ∃ P, D = P++C) :
    Bound k s D (d.raise (D.length-C.length)) x y := by
  obtain ⟨P,rfl⟩ := e
  have len : (P++C).length-C.length = P.length := by simp
  rw [len]
  exact preface b P

def Code (k : Nat) (r : Request) : Prop :=
  ∃ x y g, Bound k r.sort r.roof r.d x y ∧ goal r.sort r.mode x y = some g ∧
    r.roof[r.negativePort]? = some (neg g)

theorem higher {k : Nat} {r : Request} {s : SortTy} (same : r.sort = .set s) (h : Code k r) :
    StockScopedDescChildren.Code k r := by
  obtain ⟨x,y,g,B,goal,row⟩ := h
  have a : Scoped k (.set s) r.roof 0 r.d x y := by rw [same] at B; exact B
  exact ⟨x,y,g,by rw [same]; exact a,goal,row⟩

theorem scopedNat {k C off d x y} (b : Scoped k .nat C off d x y) : Here k C off d x y := by
  induction b with
  | read a b at' => exact Here.read a b at'
  | sym _ ih => exact Here.sym ih
  | trans _ _ i j => exact Here.trans i j

theorem legacy {k : Nat} {r : Request} (h : StockScopedDescChildren.Code k r) : Code k r := by
  obtain ⟨x,y,g,B,goal,row⟩ := h
  have v : Bound k r.sort r.roof r.d x y := by
    generalize e : r.sort = s at B ⊢
    cases s
    · exact scopedNat B
    · exact B
  exact ⟨x,y,g,v,goal,row⟩

theorem zero {k : Nat} {r : Request} (hk : 1 < k) (sort : r.sort = .nat)
    (typed : well k r.roof = true) (gate : Code k r) :
    ∃ t, StockBucketTinyProof.NatPremises k r t := by
  obtain ⟨x,y,g,B,G,U⟩ := gate
  have T := types B
  have X : OK k [] x (.obj 0) := by have u := T.1; rw [sort] at u; exact u
  have Y : OK k [] y (.obj 0) := by have u := T.2; rw [sort] at u; exact u
  have L : Here k r.roof 0 r.d x y := by have u := B; rw [sort] at u; exact u
  obtain ⟨pass⟩ := exposeExact L (Between.refl _ _)
  exact (StockNatExposurePass.preparePass hk sort (ends B) (by rwa [sort] at G) typed U pass X Y).2

end StockHigherScopedOperand
