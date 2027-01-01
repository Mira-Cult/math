import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLBoundedPath
import OrdinalAnalysisAdaptersGroundReaderFunctional436.StrongMajorization
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.WKLFinite
open Ground.Elementary Ground.Elementary.Functional

abbrev H := F→F→Nat
abbrev HType := Ty.arr FTy (.arr FTy .nat)
abbrev oneF : F := fun _=>1
abbrev zeroF : F := fun _=>0

theorem powMono {a b : Nat} (h : a≤b) : (2:Nat)^a≤2^b := by
  induction b with
  | zero=>
    have e : a=0:=by omega
    subst a
    exact Nat.le_refl _
  | succ b ih=>
    by_cases e:a=b+1
    · subst a; exact Nat.le_refl _
    · rw [Nat.pow_succ]
      have le:=ih (by omega)
      omega

theorem reachBoundMono {a b : Nat} (h:a≤b) : reachBound a≤reachBound b :=
  powMono (by omega : a+2≤b+2)

theorem oneStrong : Strong FTy oneF oneF := by
  intro x y _
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩
theorem reachStrong : Strong FTy reachBound reachBound := by
  intro x y h
  exact ⟨reachBoundMono h,reachBoundMono h⟩
theorem binaryStrong {B : F} (h : ∀ j,B j≤1) : Strong FTy B oneF := by
  intro x y _
  exact ⟨h x,Nat.le_refl _⟩
theorem witnessStrong {g : F} (h : ∀ j,g j≤reachBound j) : Strong FTy g reachBound := by
  intro x y hl
  exact ⟨Nat.le_trans (h x) (reachBoundMono hl),reachBoundMono hl⟩

def depthBound (h : H) := h oneF reachBound+1
def requestBound (a : F) (h : H) := testBound a (depthBound h)

structure Certificate (T a : F) (h : H) (N : Nat) : Type where
  B : F
  g : F
  request : Nat
  binary : ∀ j,B j≤1
  reaches : ∀ j,g j≤reachBound j
  bound : request≤testBound a N
  correct : antecedent T a request→consequent T B g (h B g)

theorem certificateAt (T a : F) (h hs : H) (hh : Strong HType h hs) :
    Nonempty (Certificate T a h (depthBound hs)) := by
  rcases finiteAlternative T a (depthBound hs) with fail|good
  · obtain ⟨m,hm,hn⟩:=fail
    exact ⟨⟨oneF,zeroF,m,fun _=>Nat.le_refl _,fun _=>Nat.zero_le _,hm,fun bad=>False.elim (hn bad)⟩⟩
  · obtain ⟨B,g,hB,hg,ok⟩:=good
    have le : h B g≤hs oneF reachBound := strongApp (strongApp hh (binaryStrong hB)) (witnessStrong hg)
    exact ⟨⟨B,g,0,hB,hg,Nat.zero_le _,fun _=>ok (h B g) (by unfold depthBound; omega)⟩⟩

/-- Least internal finite depth, not an infinite path selector. -/
theorem leastDepth {P : Nat→Prop} (h : ∃ n,P n) : ∃ n,P n ∧ ∀ k<n,¬P k := by
  classical
  obtain ⟨n,hn⟩:=h
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases q : ∃ k<n,P k
    · obtain ⟨k,hk,hp⟩:=q
      exact ih k hk hp
    · exact ⟨n,hn,fun k hk hp=>q ⟨k,hk,hp⟩⟩

abbrev HasCertificate (T a : F) (h : H) (N : Nat) := Nonempty (Certificate T a h N)
noncomputable def firstDepth (T a : F) (h : H) (ok : ∃ N,HasCertificate T a h N) : Nat :=
  Classical.choose (leastDepth ok)
theorem firstDepthLe (T a : F) (h : H) (ok : ∃ N,HasCertificate T a h N)
    (N : Nat) (w : HasCertificate T a h N) : firstDepth T a h ok≤N := by
  apply Nat.le_of_not_gt
  exact fun bad=>(Classical.choose_spec (leastDepth ok)).2 N bad w

noncomputable def firstCert (T a : F) (h : H) (ok : ∃ N,HasCertificate T a h N) :
    Certificate T a h (firstDepth T a h ok) :=
  Classical.choice (Classical.choose_spec (leastDepth ok)).1

structure Payload where
  B : F
  g : F
  request : Nat

noncomputable def payload (T a : F) (h : H) : Payload := by
  classical
  exact if ok : ∃ N,HasCertificate T a h N then
    let c:=firstCert T a h ok
    ⟨c.B,c.g,c.request⟩
  else ⟨oneF,zeroF,0⟩

theorem payloadBinary (T a : F) (h : H) : ∀ j,(payload T a h).B j≤1 := by
  classical
  unfold payload
  split
  · rename_i ok
    exact (firstCert T a h ok).binary
  · exact fun _=>Nat.le_refl _

theorem payloadReach (T a : F) (h : H) : ∀ j,(payload T a h).g j≤reachBound j := by
  classical
  unfold payload
  split
  · rename_i ok
    exact (firstCert T a h ok).reaches
  · exact fun _=>Nat.zero_le _

theorem payloadCorrect (T a : F) (h hs : H) (hh : Strong HType h hs) :
    antecedent T a (payload T a h).request →
      consequent T (payload T a h).B (payload T a h).g (h (payload T a h).B (payload T a h).g) := by
  classical
  have ok : ∃ N,HasCertificate T a h N := ⟨depthBound hs,certificateAt T a h hs hh⟩
  unfold payload
  rw [dite_eq_left ok]
  exact (firstCert T a h ok).correct

theorem requestControlled (T a as : F) (h hs : H) (ha : Strong FTy a as)
    (hh : Strong HType h hs) : (payload T a h).request≤requestBound as hs := by
  classical
  have cert := certificateAt T a h hs hh
  have ok : ∃ N,HasCertificate T a h N := ⟨depthBound hs,cert⟩
  unfold payload
  rw [dite_eq_left ok]
  have le:=firstDepthLe T a h ok (depthBound hs) cert
  have pow:=powMono le
  have al : a (2^(firstDepth T a h ok))≤as (2^(depthBound hs)) := (ha _ _ pow).1
  have bd:=(firstCert T a h ok).bound
  change (firstCert T a h ok).request≤_
  exact Nat.le_trans bd (Nat.add_le_add pow al)

theorem depthBoundMono {h hs : H} (hh : Strong HType h hs) : depthBound h≤depthBound hs := by
  have q := strongApp (strongApp hh oneStrong) reachStrong
  change h oneF reachBound≤hs oneF reachBound at q
  unfold depthBound
  omega

theorem requestBoundMono {a as : F} {h hs : H} (ha : Strong FTy a as)
    (hh : Strong HType h hs) : requestBound a h≤requestBound as hs := by
  have le:=powMono (depthBoundMono hh)
  have al := (ha _ _ le).1
  unfold requestBound testBound
  change a (2^(depthBound h))≤as (2^(depthBound hs)) at al
  omega

#print axioms certificateAt
#print axioms payloadCorrect
#print axioms requestControlled
end Ground.Elementary.WKLFinite
