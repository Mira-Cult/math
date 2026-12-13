import NearPackedCut

namespace NearWarmLink
open Z2LexicalBM4Shadow NearFirstFence NearPackedCut

def restart (h : Nat) := expand (NearGeneratedRoute.near h) 1

theorem restartFinite (h : Nat) (pos : 0<h) :
    ∃ n, FirstFence (restart h) n (seed h) := by
  by_cases isOne : h=1
  · subst h
    refine ⟨4,.move ?_ (.move ?_ (.move ?_ (.move ?_ (.hit ?_))))⟩ <;> decide
  · have he : h-2+2=h := by omega
    obtain ⟨n,b,t,_⟩ := nearStage (h-2)
    rw [he] at t
    have e := NearFenceResidual.result t ⟨[2::List.replicate (h-1) 0],rfl⟩
    subst b
    cases t with
    | move _ tail => exact ⟨_,tail⟩

section
variable {C : Type} (step : C → C × List Nat)

def go : Nat → C → C × List Nat
  | 0,c => (c,[])
  | n+1,c => let x := step c
               let y := go n x.1
               (y.1,x.2++y.2)

theorem goAdd (a b : Nat) (c : C) :
    go step (a+b) c =
      ((go step b (go step a c).1).1,
       (go step a c).2 ++ (go step b (go step a c).1).2) := by
  induction a generalizing c with
  | zero => simp [go]
  | succ a ih => rw [Nat.succ_add]; simp [go,ih,List.append_assoc]

structure Contract (initial : C) where
  G : Nat → Matrix → C → Prop
  F : Nat → C → Prop
  boot : ∃ t c, go step t initial = (c,[]) ∧ G 1 (restart 1) c
  grow : ∀ {h a b k c}, 0<h → G h a c → DropRun a k b →
    2<b.length → topAt b (b.length-1) ≠ none →
    ∃ t d, 0<t ∧ go step t c = (d,[]) ∧ G h (expand b 1) d
  fence : ∀ {h a k c}, 0<h → G h a c → DropRun a k (seed h) →
    ∃ t d, go step t c = (d,[]) ∧ F h d
  register : ∀ {h c}, 0<h → F h c →
    ∃ t d, 0<t ∧ go step t c = (d,[0]) ∧ G (h+1) (restart (h+1)) d

theorem toFence {i : C} (p : Contract step i) (h : Nat) (pos : 0<h)
    {n a c} (f : FirstFence a n (seed h)) (g : p.G h a c) :
    ∃ t d, go step t c = (d,[]) ∧ p.F h d := by
  induction n using Nat.strong_induction_on generalizing a c with
  | h n ih =>
    obtain ⟨k,b,le,l,rem⟩ := firstLeg f
    cases l with
    | fence pops w =>
      have o := NearFirstFence.exact rem
      have zero : n-k=0 := by
        by_contra bad
        have impossible := o.2.2 0 (by omega)
        change 2<b.length at impossible
        omega
      have eq : b=seed h := by simpa [zero,NearCapOneTermination.walk] using o.1
      subst b
      exact p.fence pos g pops
    | grow pops above pivot =>
      obtain ⟨t,d,_,native,pd⟩ := p.grow pos g pops above pivot
      obtain ⟨u,e,last,fe⟩ := ih _ (by omega) rem pd
      exact ⟨t+u,e,by rw [goAdd,native]; simpa using last,fe⟩

theorem epochs {i : C} (p : Contract step i) (h k : Nat) (pos : 0<h)
    {c : C} (r : p.G h (restart h) c) :
    ∃ t d, k≤t ∧ go step t c = (d,List.replicate k 0) ∧ p.G (h+k) (restart (h+k)) d := by
  induction k generalizing h c with
  | zero => exact ⟨0,c,by omega,rfl,r⟩
  | succ k ih =>
    obtain ⟨n,stop⟩ := restartFinite h pos
    obtain ⟨a,x,t₁,fx⟩ := toFence step p h pos stop r
    obtain ⟨b,y,bp,t₂,ry⟩ := p.register pos fx
    obtain ⟨d,z,kd,t₃,rz⟩ := ih (h+1) (by omega) ry
    have eq : h+1+k = h+(k+1) := by omega
    refine ⟨a+(b+d),z,by omega,?_,eq ▸ rz⟩
    rw [goAdd,t₁,goAdd,t₂,t₃]
    simp only [List.nil_append,List.singleton_append]
    exact congrArg (fun events => (z,events)) List.replicate_succ.symm

/-- Conditional only on the named chart-specific port witnesses.
    No arbitrary prepared starts and no real tick equality with the source. -/
theorem blankPrefixes {i : C} (p : Contract step i) (k : Nat) :
    ∃ t d, k≤t ∧ go step t i = (d,List.replicate k 0) ∧ p.G (1+k) (restart (1+k)) d := by
  obtain ⟨t,c,boot,g⟩ := p.boot
  obtain ⟨u,d,ku,out,rel⟩ := epochs step p 1 k (by decide) g
  exact ⟨t+u,d,by omega,by rw [goAdd,boot]; simpa using out,rel⟩
end

#print axioms restartFinite
#print axioms blankPrefixes
end NearWarmLink
