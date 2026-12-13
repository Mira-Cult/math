import Z2PhysicalSelection
import NearXRSeeds
import Z2Prelude93BootExact

namespace Z2ArchiveShape
open TMLib.Sparse Z2WarmExact Z2CanonicalCut Z2PhysicalSelection
open NearTrailingXR NearXRCommitted NearPackedReassembly Z2LexicalBM4Shadow

def Fixed (H : Nat) (A : Matrix) : Prop :=
  Rooted H A ∧ ∀ col ∈ A, col.length=H

theorem secondParent (H : Nat) (tail : Matrix) (r : Nat) (hr : r<H) :
    parent (List.replicate H 0::List.replicate H 1::tail) r 1=some 0 := by
  induction r with
  | zero => simp [parent,greatestBelow,entryLt,entry,hr]
  | succ r ih =>
    have q := ih (by omega)
    simp [parent,greatestBelow,entryLt,entry,hr,q,ancestors]

theorem bodyGet {t : Int → Nat} {a : Nat → Int} {i k : Nat} (h : k<(body t a i).length) :
    (body t a i)[k]=t (a i+1+(k:Int)) := by
  simp [body]

theorem onlyR (w : List Nat)
    (plain : ∀ x∈w, x=2 ∨ x=3) (no : w.count 2=0) :
    w=List.replicate w.length 3 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ax := plain a (by simp)
    rcases ax with eq | eq
    · subst a; simp at no
    · subst a
      have zz := ih (fun v hv => plain v (List.mem_cons_of_mem _ hv)) (by simpa using no)
      simpa [List.replicate_succ] using (congrArg (List.cons 3) zz)

theorem secondBody {A : Matrix} {a : Nat → Int} {t : Int → Nat} {H : Nat}
    (geom : Canonical t a A.length) (root : Rooted H A) (pos : 0<H)
    (rep : Encodes A (body t a)) :
    body t a 1=2::List.replicate H 3 := by
  have hw := geom.widthPositive
  have heading := geom.firstX 1 (by omega) (by omega)
  have headlt : a 1+1<a 2 := heading.1
  have len : 0<(body t a 1).length := by simp [body]; omega
  have b0 := bodyGet (t:=t) (a:=a) (i:=1) (k:=0) len
  cases e : body t a 1 with
  | nil => simp [e] at len
  | cons x xs =>
    have qq : t (a 1+1+((0:Nat):Int))=2 := by simpa using heading.2
    have xx : x=2 := by simpa [e] using b0.trans qq
    subst x
    have zero : xs.count 2=0 := by
      have old := geom.slots 1 (by omega)
      have slots : (body t a 1).count 2=(offsets t (a 1) (a 2)).length := by
        rw [List.count_eq_length_filter]
        simp [body,offsets,List.filter_map,Function.comp_def]
      rw [← slots,e] at old
      simp at old; omega
    have plain : ∀ x∈xs, x=2 ∨ x=3 := by
      intro x hx
      have xw : x∈body t a 1 := by rw [e]; exact List.mem_cons_of_mem _ hx
      obtain ⟨z,l,r,tz⟩ := bodyMember.mp xw
      rw [← tz]
      exact geom.body 1 (by omega) z l r
    have all := onlyR xs plain zero
    have tr := (rep 1 (by omega))
    have hl : (parentTrace 1 0 (body t a 1)).length=H := by
      obtain ⟨tail,rt⟩ := root.1
      have witness : (parentTrace 1 0 (body t a 1))[H-1]?=some 0 := by
        rw [tr,rt]
        exact secondParent H tail (H-1) (by omega)
      have stop : (parentTrace 1 0 (body t a 1))[H]?=none := by
        rw [tr,rt]
        apply parentRowsEnd (body:=List.replicate H 1)
        · simp
        · simp
      have lo := (List.getElem?_eq_some_iff.mp witness).1
      have hi := List.getElem?_eq_none_iff.mp stop
      omega
    rw [traceLength,e,all] at hl
    simp at hl
    simpa [hl] using (congrArg (List.cons 2) all)

theorem archiveBounds {A : Matrix} {a : Nat → Int} {t : Int → Nat} {H : Nat}
    (geom : Canonical t a A.length) (root : Rooted H A) (pos : 0<H)
    (rep : Encodes A (body t a)) :
    a 2=(H:Int)+2 ∧ t 1=2 ∧ ∀ x, 2≤x → x<(H:Int)+2 → t x=3 := by
  have bodyEq := secondBody geom root pos rep
  have length := congrArg List.length bodyEq
  have step := geom.firstX 1 (by omega) (by have := geom.widthPositive; omega)
  have two : a 2=(H:Int)+2 := by
    simp [body,geom.first] at length
    have lo : a 1+1<a 2 := step.1
    rw [geom.first] at lo
    omega
  refine ⟨two,by simpa [geom.first] using step.2,?_⟩
  intro x lo hi
  let n := (x-1).toNat
  have nb : n<(body t a 1).length := by simp [bodyEq,n]; omega
  have ink := bodyGet nb
  have e : a 1+1+(n:Int)=x := by simp [geom.first,n]; omega
  rw [e] at ink
  have ni : 0<n := by dsimp [n]; omega
  rw [← ink]
  have h : (body t a 1)[n]?=some 3 := by
    obtain ⟨j,e⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
    have jb : j<H := by rw [e,bodyEq] at nb; simp at nb; omega
    rw [e]
    simp [bodyEq,jb]
  rw [List.getElem?_eq_getElem nb] at h
  exact Option.some.inj h

#print axioms archiveBounds
end Z2ArchiveShape
