import Z2PackedRestart

namespace Z2PackedRecurrence
open TMLib.Sparse Z2WarmExact Z2CanonicalCut Z2PhysicalSelection
open Z2ExactPackedGrowth Z2PackedRestart NearPackedReassembly NearPackedCut Z2LexicalBM4Shadow
open NearWarmLink

def Fence (H : Nat) (q : Config) : Prop :=
  ∃ (r s : Nat) (t : Int → Nat), H=r+1 ∧
    q=C 19 ((r:Int)+(s:Int)+3) (Z2Fence93Exact.before r s t) ∧
    ∀ x, (r:Int)+3 ≤ x → x < (r:Int)+(s:Int)+3 → t x=2 ∨ t x=6

theorem fence {H k : Nat} {A : Matrix} {q : Config}
    (pos : 0<H) (G : Graph H A q) (drop : DropRun A k (seed H)) :
    Fence H q := by
  obtain ⟨t,a,eq,canon,root,rep⟩ := G
  obtain ⟨i,d,live,left,right,ink,last⟩ := physicalLastLive canon root.1 pos rep
  obtain ⟨_,B⟩ := matchCut root.1 live drop (Or.inl rfl)
  have len := (packedCut root.1 live).2.1
  rw [← B] at len
  have ii : i=1 := by simp [seed] at len; omega
  subst i
  have ar := Z2ArchiveShape.archiveBounds canon root.1 pos rep
  let E := a A.length
  have h2 : a 2=(H:Int)+2 := ar.1
  change d<a 2 at right
  have dVal : d=(H:Int)+1 := by
    by_cases e : d<(H:Int)+1
    · have z : (H:Int)+1<E := by
        have hh : a 2≤E := by
          by_cases w : A.length=2
          · simp [E,w]
          · exact Int.le_of_lt (canon.order 2 _ (by have := canon.widthPositive; omega) (by omega))
        omega
      have rr := ar.2.2 ((H:Int)+1) (by omega) (by omega)
      exact (last _ e z rr).elim
    · omega
  let r := H-1
  let s := (E-((H:Int)+2)).toNat
  have hE : (H:Int)+2≤E := by
    rw [← h2]
    by_cases w : A.length=2
    · simp [E,w]
    · exact Int.le_of_lt (canon.order 2 _ (by have := canon.widthPositive; omega) (by omega))
  have Hval : H=r+1 := by dsimp [r]; omega
  have split : (r:Int)+3=(H:Int)+2 := by omega
  have endEq : (r:Int)+(s:Int)+3=E := by dsimp [s]; omega
  have tailOK (x : Int) (lo : (r:Int)+3≤x) (hi : x<(r:Int)+(s:Int)+3) :
      t x=2 ∨ t x=6 := by
    rw [endEq] at hi
    have notR : t x≠3 := last _ (by omega) hi
    rcases canon.cover x (by rw [canon.root]; omega) hi with ⟨j,jw,e⟩ | e | e
    · exact Or.inr (e ▸ canon.heading j jw)
    · exact Or.inl e
    · exact (notR e).elim
  have frame : t=Z2Fence93Exact.before r s t := by
    funext x
    by_cases m : x= -1
    · subst x
      rw [← canon.root]
      simpa [Z2Fence93Exact.before,canon.root] using canon.heading 0 (by have := canon.widthPositive; omega)
    by_cases z : x=0
    · subst x
      have h := canon.heading 1 (by have := canon.widthPositive; omega)
      simpa [Z2Fence93Exact.before,canon.first] using h
    by_cases one : x=1
    · subst x
      simpa [Z2Fence93Exact.before] using ar.2.1
    by_cases neg : x< -1
    · simp [Z2Fence93Exact.before,m,z,one,canon.farLeft x neg,
        show ¬ 2≤x by omega,show ¬ (r:Int)+3≤x by omega]
    by_cases payload : x<(H:Int)+2
    · have hit := ar.2.2 x (by omega) payload
      simp [Z2Fence93Exact.before,m,z,one,split,show 2≤x by omega,payload,hit]
    by_cases mid : x<E
    · simp [Z2Fence93Exact.before,m,z,one,split,payload,endEq,mid,show (H:Int)+2≤x by omega]
    · simp [Z2Fence93Exact.before,m,z,one,split,payload,endEq,mid,canon.eof x (by omega)]
  exact ⟨r,s,t,Hval,by rw [eq,endEq,← frame],tailOK⟩

set_option maxRecDepth 10000 in
theorem register {H : Nat} {q : Config} (F : Fence H q) :
    ∃ t d, 0<t ∧ go (step raw) t q = (d,[0]) ∧ Graph (H+1) (restart (H+1)) d := by
  obtain ⟨r,s,a,Hval,c,own⟩ := F
  have h := Z2Restart93Exact.fenceToNext r s a own
  have shape : Z2Restart93Exact.restarted r=install (r+2) := by
    funext x
    rw [Z2Restart93Exact.restartWord]
    simp [install,show (r:Int)+2+2=(r:Int)+4 by omega,
      show (r:Int)+2+3=(r:Int)+5 by omega,show (r:Int)+2+4=(r:Int)+6 by omega,
      show (r:Int)+2+5=(r:Int)+7 by omega,show 2*((r:Int)+2)+5=2*(r:Int)+9 by omega]
  have head : 2*(r:Int)+9=2*((r+2:Nat):Int)+5 := by omega
  rw [shape,head] at h
  have Heq : H+1=r+2 := by omega
  refine ⟨2*r*r+23*r+s+58,C 19 (2*((r+2:Nat):Int)+5) (install (r+2)),by omega,?_,?_⟩
  · rw [c]
    change go (system raw 22).step _ _ = _
    rw [NearTMLibLink.go_eq (system raw 22)]
    exact Prod.ext h.1 h.2
  · rw [Heq]
    exact graphInstalled (r+2) (by omega)

def contract (P : WordPlanProduction) : NearWarmLink.Contract (step raw) (Config.blank 22) where
  G := Graph
  F := Fence
  boot := bootGraph
  grow := by
    intro h a b k c pos G drop above pivot
    obtain ⟨t,d,paid,run,g⟩ := Z2ExactPackedGrowth.grow P pos G drop above pivot
    refine ⟨t,d,paid,?_,g⟩
    change go (system raw 22).step _ _ = _
    rw [NearTMLibLink.go_eq (system raw 22)]
    exact Prod.ext run.1 run.2
  fence := by
    intro h a k c pos G drop
    exact ⟨0,c,rfl,fence pos G drop⟩
  register := by
    intro h c _ f
    exact register f

theorem recurrenceAndPaid (P : WordPlanProduction) :
    PRE0Recurs (system raw 22) ∧
      ∀ t, Paid raw ((system raw 22).run t) := by
  apply NearTMLibLink.recurrenceAndPaid raw 22 (contract P)
  intro h a c G
  obtain ⟨t,k,eq,_,_,_⟩ := G
  rw [eq]

#print axioms recurrenceAndPaid
end Z2PackedRecurrence
