import Z2ExactPackedGrowth

namespace Z2PackedRestart
open TMLib.Sparse Z2WarmExact Z2CanonicalCut Z2PhysicalSelection
open Z2ExactPackedGrowth NearWarmLink NearTrailingXR Z2LexicalBM4Shadow

def addresses (H : Nat) : Nat → Int
  | 0 => -1 | 1 => 0 | 2 => (H:Int)+2 | _ => 2*(H:Int)+5

def install (H : Nat) (x : Int) : Nat :=
  if x= -1 ∨ x=0 ∨ x=(H:Int)+2 then 6
  else if x=1 ∨ x=(H:Int)+3 ∨ x=(H:Int)+4 then 2
  else if (2≤x ∧ x<(H:Int)+2) ∨ ((H:Int)+5≤x ∧ x<2*(H:Int)+5) then 3
  else 0

private theorem secondX (H : Nat) : install H 1=2 := by
  unfold install
  split <;> (try split) <;> (try split) <;> omega

private theorem thirdX1 (H : Nat) : install H ((H:Int)+3)=2 := by
  unfold install
  split <;> (try split) <;> (try split) <;> omega

private theorem thirdX2 (H : Nat) : install H ((H:Int)+4)=2 := by
  unfold install
  split <;> (try split) <;> (try split) <;> omega

private theorem secondR (H : Nat) (x : Int) (l : 2≤x) (r : x<(H:Int)+2) :
    install H x=3 := by
  unfold install
  split <;> (try split) <;> (try split) <;> omega

private theorem thirdR (H : Nat) (x : Int) (l : (H:Int)+5≤x) (r : x<2*(H:Int)+5) :
    install H x=3 := by
  unfold install
  split <;> (try split) <;> (try split) <;> omega

theorem literalWords (H : Nat) (i : Nat) (iw : i<3) :
    body (install H) (addresses H) i=restartWords H i := by
  have ci : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases ci with rfl|rfl|rfl
  · rfl
  · have len : (((H:Int)+2-(0+1)).toNat)=H+1 := by omega
    simp only [body,addresses,len,restartWords]
    apply List.ext_getElem?
    intro k
    by_cases hk : k<H+1
    · have nk : k<((List.range (H+1)).map (fun j : Nat => install H (0+1+j))).length := by simp [hk]
      rw [List.getElem?_eq_getElem nk,List.getElem_map]
      simp only [List.getElem_range,Int.zero_add]
      cases k with
      | zero => simpa using secondX H
      | succ k =>
        have hi : k<H := by omega
        have rr := secondR H (1+((k:Int)+1)) (by omega) (by omega)
        simp [rr,hi]
    · rw [List.getElem?_eq_none (by simp;omega), List.getElem?_eq_none (by simp;omega)]
  · have len : ((2*(H:Int)+5-((H:Int)+2+1)).toNat)=H+2 := by omega
    simp only [body,addresses,len,restartWords,show (2:Nat)≠1 by decide,if_false]
    apply List.ext_getElem?
    intro k
    by_cases hk : k<H+2
    · have nk : k<((List.range (H+2)).map (fun j : Nat => install H ((H:Int)+2+1+j))).length := by simp [hk]
      rw [List.getElem?_eq_getElem nk,List.getElem_map]
      simp only [List.getElem_range]
      have hsep (x : Int) (h : (H:Int)+3≤x) : x≠ -1 ∧ x≠0 ∧ x≠(H:Int)+2 := by omega
      rcases k with _|_ |k
      · rw [show (H:Int)+2+1+(0:Nat)=(H:Int)+3 by omega]; simp [thirdX1]
      · rw [show (H:Int)+2+1+((0+1:Nat):Int)=(H:Int)+4 by omega]; simp [thirdX2]
      · have hi : k<H := by omega
        let x := (H:Int)+2+1+((k+2:Nat):Int)
        have low : (H:Int)+5≤x := by dsimp [x]; omega
        have up : x<2*(H:Int)+5 := by dsimp [x]; omega
        change some (install H x)=_
        simp [thirdR H x low up,hi]
    · rw [List.getElem?_eq_none (by simp;omega), List.getElem?_eq_none (by simp;omega)]

theorem installedCanon (H : Nat) :
    Canonical (install H) (addresses H) 3 := by
  refine
    { widthPositive := by decide
      root := rfl
      first := rfl
      order := ?_
      heading := ?_
      eof := ?_
      farLeft := ?_
      firstX := ?_
      body := ?_
      slots := ?_ }
  · intro i j ij jb
    have ci : i=0 ∨ i=1 ∨ i=2 := by omega
    have cj : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases ci with rfl|rfl|rfl <;> rcases cj with rfl|rfl|rfl <;> simp [addresses] at * <;> omega
  · intro i hi
    have ci : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases ci with rfl|rfl|rfl <;> simp [addresses,install]
  · intro z zz
    change 2*(H:Int)+5≤z at zz
    simp [install,show z ≠ -1 by omega,show z ≠ 0 by omega,show z ≠ 1 by omega,
      show z ≠ (H:Int)+2 by omega,show z ≠ (H:Int)+3 by omega,show z ≠ (H:Int)+4 by omega,
      show ¬ z<(H:Int)+2 by omega,show ¬ z<2*(H:Int)+5 by omega]
  · intro z zz
    simp [install,show z ≠ -1 by omega,show z ≠ 0 by omega,show z ≠ 1 by omega,
      show z ≠ (H:Int)+2 by omega,show z ≠ (H:Int)+3 by omega,show z ≠ (H:Int)+4 by omega,
      show ¬ 2≤z by omega,show ¬ (H:Int)+5≤z by omega]
  · intro i ip iw
    have ci : i=1 ∨ i=2 := by omega
    rcases ci with rfl|rfl
    · exact ⟨by simp [addresses]; omega,secondX H⟩
    · refine ⟨by simp [addresses]; omega,?_⟩
      change install H ((H:Int)+2+1)=2
      rw [show (H:Int)+2+1=(H:Int)+3 by omega]
      exact thirdX1 H
  · intro i iw z a b
    have ci : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases ci with rfl|rfl|rfl
    · simp [addresses] at a b; omega
    · simp [addresses] at a b
      by_cases ze : z=1
      · exact Or.inl (ze.symm ▸ secondX H)
      · exact Or.inr (secondR H z (by omega) b)
    · simp [addresses] at a b
      by_cases ze : z=(H:Int)+3
      · exact Or.inl (ze.symm ▸ thirdX1 H)
      by_cases zf : z=(H:Int)+4
      · exact Or.inl (zf.symm ▸ thirdX2 H)
      · exact Or.inr (thirdR H z (by omega) b)
  · intro i hi
    have eq : (body (install H) (addresses H) i).count 2 =
        (offsets (install H) (addresses H i) (addresses H (i+1))).length := by
      rw [List.count_eq_length_filter]
      simp [body,offsets,List.filter_map,Function.comp_def]
    rw [← eq,literalWords H i hi]
    have ci : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases ci with rfl|rfl|rfl <;> simp [restartWords,List.count_replicate]

theorem graphInstalled (H : Nat) (pos : 0<H) :
    Graph H (restart H) (C 19 (2*(H:Int)+5) (install H)) := by
  have eq := NearPackedCut.nearRestart H pos
  have len : (restart H).length=3 := by rw [restart,eq]; rfl
  refine ⟨install H,addresses H,?_,?_,?_,?_⟩
  · simp [len,addresses]
  · rw [len]; exact installedCanon H
  · rw [restart,eq]
    refine ⟨⟨⟨[List.replicate H 1],rfl⟩,?_⟩,?_⟩ <;> simp
  · intro i hi r
    rw [literalWords H i (by simpa [len] using hi)]
    exact restartEncoded H pos i hi r

theorem bootGraph : ∃ t d, go (step raw) t (Config.blank 22)=(d,[]) ∧ Graph 1 (restart 1) d := by
  have e : Z2Prelude93BootExact.firstTape=install 1 := by
    funext x
    have h : (2≤x ∧ x<3 ∨ 6≤x ∧ x<7) ↔ x=2 ∨ x=6 := by omega
    simp [Z2Prelude93BootExact.firstTape,install,h]
  have h := Z2Prelude93BootExact.exactBoot
  rw [e] at h
  refine ⟨35,C 19 7 (install 1),?_,graphInstalled 1 (by decide)⟩
  change go (system raw 22).step 35 _ = _
  rw [NearTMLibLink.go_eq (system raw 22)]
  exact Prod.ext h.1 h.2

end Z2PackedRestart
