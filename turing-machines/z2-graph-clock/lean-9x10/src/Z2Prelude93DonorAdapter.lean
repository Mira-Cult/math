import Z2Prelude93DonorAdmission
import Z2DonorReach93Exact

namespace Z2Prelude93DonorAdapter
open Z2Prelude93DonorAdmission Z2CanonicalCut
open TMLib.Sparse Z2WarmExact Z2RefundLink
open Z2DonorSchedule93Exact Z2HeaderWave93Exact

def segment (t : Int → Nat) (x : Int) (n : Nat) : List Nat :=
  (List.range n).map (fun j : Nat => t (x+j))

theorem segmentReads (t : Int → Nat) (x : Int) (n : Nat) :
    Reads t x (segment t x n) := by
  intro i hi
  simp [segment]

theorem segmentPlain {t : Int → Nat} {x : Int} {n : Nat}
    (read : ∀ k<n, t (x+(k:Int))=2 ∨ t (x+(k:Int))=3) :
    PlainBody (segment t x n) := by
  intro v hv
  obtain ⟨j,jr,rfl⟩ := List.mem_map.mp hv
  exact read j (List.mem_range.mp jr)

theorem joinReads {t : Int → Nat} {h : Int} {a b : List Nat}
    (A : Reads t h a) (B : Reads t (h+(a.length:Int)) b) :
    Reads t h (a++b) := by
  intro i hi
  by_cases il : i<a.length
  · rw [List.getElem_append_left il]
    exact A i il
  · rw [List.getElem_append_right (by omega)]
    rw [show h+(i:Int)=h+(a.length:Int)+((i-a.length:Nat):Int) by omega]
    exact B _ (by simp only [List.length_append] at hi; omega)

theorem singleReads {t : Int → Nat} {x : Int} {v : Nat} (e : t x=v) :
    Reads t x [v] := by
  intro j hj
  have jz : j=0 := by simp at hj; omega
  subst j; simpa using e

/-- Finite header enumeration converted to Theory's actual words and
    physical Reads predicate. Nothing about a traversal is assumed. -/
theorem freshInterval (t : Int → Nat) (a : Nat → Int) (j n : Nat) (nonzero : 0<n)
    (heading : ∀ k, j≤k → k<j+n → t (a k)=1)
    (first : ∀ k, j≤k → k<j+n → a k+1<a (k+1) ∧ t (a k+1)=2)
    (rest : ∀ k, j≤k → k<j+n → ∀ x, a k+1<x → x<a (k+1) → t x=2 ∨ t x=3) :
    ∃ w, FreshRoster w ∧ Reads t (a j) (1::w) ∧ a (j+n)=a j+(((1::w).length:Nat):Int) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    let L := (a (j+1)-(a j+2)).toNat
    let w := segment t (a j+2) L
    have firstJ := first j (by omega) (by omega)
    have R : PlainBody w := segmentPlain (by
      intro k hk
      apply rest j (by omega) (by omega)
      · omega
      · dsimp [L] at hk; omega)
    have two : Reads t (a j) [1,2] := by
      have s := joinReads (singleReads (heading j (by omega) (by omega)))
        (singleReads firstJ.2)
      exact s
    have localRead : Reads t (a j) (1::2::w) :=
      joinReads two (segmentReads t (a j+2) L)
    have interval : a (j+1)=a j+(((1::2::w).length:Nat):Int) := by
      simp [w,segment,L] <;> omega
    by_cases z : n=0
    · subst n
      exact ⟨2::w,.last R,localRead,interval⟩
    obtain ⟨tail,shape,read,e⟩ := ih (j+1) (by omega)
      (fun k lo hi => heading k (by omega) (by omega))
      (fun k lo hi => first k (by omega) (by omega))
      (fun k lo hi => rest k (by omega) (by omega))
    rw [interval] at read e
    have joined := joinReads localRead read
    refine ⟨2::w ++ 1::tail,.more R shape,joined,?_⟩
    rw [show j+(n+1)=j+1+n by omega,e]
    simp
    omega

theorem adapt {t pre out : Int → Nat} {a : Nat → Int} {w j i : Nat} {d o : Int}
    (geom : Canonical t a w) (iw : i<w) (lastR : a i<d) (inside : d<a (i+1)) (ent : Z2Prelude93DonorAdmission.Entry t pre out a j i d o) :
    Z2DonorSchedule93Exact.Entry out (a j+1) (a (j+1)) (a i) d := by
  have ji := ent.pivotIndex
  have root : a j+1≤a (j+1) := by
    have lt := geom.order j (j+1) (by omega) (by omega)
    omega
  have uC : a (j+1)≤a i := by
    by_cases e : j+1=i
    · simp [e]
    · exact Int.le_of_lt (geom.order (j+1) i (by omega) (by omega))
  refine
    { order := ⟨root,uC,lastR⟩
      pivot := ?_
      noLateSuppression := ?_
      strict := ?_
      cutoff := ent.lastHeading
      right := ?_
      blank := ent.virgin }
  · intro z lo hi
    rw [ent.pivot z (by omega) hi]
    have q := geom.body j (by omega) z (by omega) hi
    split
    · exact Or.inr (Or.inr rfl)
    · exact q.elim Or.inl (Or.inr ∘ Or.inl)
  · intro x y lo xy yu rx
    exact no31AfterR ent (by omega) xy yu rx (geom.body j (by omega) y (by omega) yu)
  · by_cases e : j+1=i
    · exact Or.inl (by rw [e])
    · right
      obtain ⟨word,roster,rr,ee⟩ := freshInterval out a (j+1) (i-(j+1)) (by omega)
        (fun k lo hi => ent.strictHeading k (by omega) (by omega))
        (fun k lo hi => by
          have l := geom.firstX k (by omega) (by omega)
          exact ⟨l.1,(ent.strictBody k (by omega) (by omega) (a k+1)
                       (by omega) l.1).trans l.2⟩)
        (fun k lo hi z zl zr => by
          rw [ent.strictBody k (by omega) (by omega) z (by omega) zr]
          exact geom.body k (by omega) z (by omega) zr)
      rw [show j+1+(i-(j+1))=i by omega] at ee
      exact ⟨word,roster,rr,ee⟩
  · intro z l r
    rw [ent.lastBody z l r]
    have h := geom.body i iw z l (by omega)
    rcases h with e | e <;> simp [e]

/-- Fully paid nonwarm physical q19→q19. The deterministic Schedule and
    its Lane are returned, not premises. Numeric X/R expansion on this
    final tape is a separate correspondence. -/
theorem actualNonWarmGraphMove {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let c := a i
    let b := (offsets t c d).length
    let p := a (i-b)
    let up := a (i-b+1)
    let v := postCount t a i d
    ∃ E' q, ∃ n steps : Nat, E'=c+(n:Int)+1 ∧
      Schedule c (p+1) d (donorTape t a i d) E' q ∧
      Z2DonorReach93Exact.Lane q c E' ∧ 0<steps ∧
      Leg raw (C 19 (a w) t)
        (paidBeforeRefund t a w i d + paidRefund v p up c d + steps)
        (C 19 E' (committed q c n)) [] := by
  have adm := adapt g.layout g.index g.above g.below (toDonor g).2
  obtain ⟨E',q,n,steps,e,sched,lane,pos,leg,_⟩ :=
    Z2DonorReach93Exact.actualDonorToCut adm
  exact ⟨E',q,n,steps,e,sched,lane,pos,composeDonor g leg⟩

#print axioms actualNonWarmGraphMove
#print axioms adapt
end Z2Prelude93DonorAdapter
