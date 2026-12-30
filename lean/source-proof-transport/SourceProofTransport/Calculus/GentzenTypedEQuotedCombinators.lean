import SourceProofTransport.Calculus.GentzenTypedEStructuralQuote

namespace Aperture.Tier.GentzenTypedECompositional
open Aperture.Pure.Oracle (E Data Dialogue Job Total)
open Aperture.Pure (extend)

theorem Budget.weaken {j m n P} (h : Budget j m P) (le : m ≤ n) : Budget j n P :=
  h.map (fun p => .pad p le) (fun _ x => x)

theorem product_budget {A B R : Candidate} {ρ : Env} {i j fst snd : Nat}
    (ha : A (ρ i)) (hb : B (ρ j)) :
    BFn (fst+snd+4) (BFn fst A (BFn snd B R)) R
      (.clos (.bind (.call 0 (i+1)) (.call 0 (j+2))) ρ) := by
  intro k hk
  have first : Budget (.run (.call 0 (i+1)) (extend k ρ)) (fst+1) (BFn snd B R) :=
    (hk _ ha).map (Bill.call (ρ:=extend k ρ) (i:=0) (j:=i+1)) (fun _ h => h)
  have full := first.chain
    (f := fun f => .run (.call 0 (j+2)) (extend f (extend k ρ)))
    (fun f h => (h _ hb).map (Bill.call (ρ:=extend f (extend k ρ)) (i:=0) (j:=j+2)) (fun _ x => x))
    Bill.bind
  have out := full.map Bill.beta (fun _ h => h)
  have e : ((fst+1)+(snd+1)+1)+1 = fst+snd+4 := by omega
  exact e ▸ out

abbrev QuotedCase (fst snd : Nat) (A B R : Candidate) :=
  BFn 2 (BFn fst A R) (BFn (max fst snd+2) (BFn snd B R) R)

theorem left_budget {A B R : Candidate} {ρ : Env} {i fst snd : Nat}
    (ha : A (ρ i)) :
    QuotedCase fst snd A B R (.clos (.lam (.call 1 (i+2))) ρ) := by
  intro k hk
  apply Budget.leaf (Bill.beta .lam)
  intro r _hr
  have pending :
    Budget (.run (.call 1 (i+2)) (extend r (extend k ρ))) (fst+1) R :=
    (hk _ ha).map (Bill.call (ρ:=extend r (extend k ρ)) (i:=1) (j:=i+2)) (fun _ x => x)
  exact (pending.map Bill.beta (fun _ h => h)).weaken
    (Nat.add_le_add_right (Nat.le_max_left fst snd) 2)

theorem right_budget {A B R : Candidate} {ρ : Env} {i fst snd : Nat}
    (hb : B (ρ i)) :
    QuotedCase fst snd A B R (.clos (.lam (.call 0 (i+2))) ρ) := by
  intro k _hk
  apply Budget.leaf (Bill.beta .lam)
  intro r hr
  have pending :
    Budget (.run (.call 0 (i+2)) (extend r (extend k ρ))) (snd+1) R :=
    (hr _ hb).map (Bill.call (ρ:=extend r (extend k ρ)) (i:=0) (j:=i+2)) (fun _ x => x)
  exact (pending.map Bill.beta (fun _ h => h)).weaken
    (Nat.add_le_add_right (Nat.le_max_right fst snd) 2)

theorem case_budget {A B R : Candidate} {ρ : Env} {s l r fst snd : Nat}
    (hs : QuotedCase fst snd A B R (ρ s))
    (hl : BFn fst A R (ρ l)) (hr : BFn snd B R (ρ r)) :
    Budget (.run (.bind (.call s l) (.call 0 (r+1))) ρ) (max fst snd+7) R := by
  have h : Budget (.run (.call s l) ρ) 3 (BFn (max fst snd+2) (BFn snd B R) R) :=
    (hs _ hl).map (Bill.call (ρ:=ρ) (i:=s) (j:=l)) (fun _ x => x)
  have d := h.chain (f:=fun u => .run (.call 0 (r+1)) (extend u ρ))
    (fun u hu => (hu _ hr).map (Bill.call (ρ:=extend u ρ) (i:=0) (j:=r+1)) (fun _ x => x))
    Bill.bind
  have e : 3 + (max fst snd+2+1) + 1 = max fst snd+7 := by omega
  exact e ▸ d

theorem delimiter_budget {A B R : Candidate} {ρ : Env} {c f k : Data}
    {enter run finish outer : Nat}
    (hc : BFn outer (BFn (enter+run+4) A R) R c)
    (hf : BFn enter A (BFn run (BFn finish B R) R) f)
    (hk : BFn finish B R k) :
    Budget (.run bindFrame (extend k (extend f (extend c ρ)))) (outer+3) R := by
  let l := extend k (extend f (extend c ρ))
  have adapter : BFn (enter+run+4) A R (.clos bindFrameBody l) := by
    intro a ha
    have go : Budget (.run (.call 2 0) (extend a l)) (enter+1) (BFn run (BFn finish B R) R) :=
      (hf a ha).map (Bill.call (ρ:=extend a l) (i:=2) (j:=0)) (fun _ x => x)
    have seq := go.chain (f:=fun q => .run (.call 0 2) (extend q (extend a l)))
      (fun q hq => (hq k hk).map (Bill.call (ρ:=extend q (extend a l)) (i:=0) (j:=2)) (fun _ x => x))
      Bill.bind
    have full := seq.map Bill.beta (fun _ x => x)
    have e : ((enter+1)+(run+1)+1)+1 = enter+run+4 := by omega
    exact e ▸ full
  have quote := (Budget.leaf Bill.lam adapter).chain
    (f:=fun h => .run (.call 3 0) (extend h l))
    (fun h hh => (hc h hh).map (Bill.call (ρ:=extend h l) (i:=3) (j:=0)) (fun _ x => x))
    Bill.bind
  have e : 1+(outer+1)+1 = outer+3 := by omega
  exact e ▸ quote

theorem reset_budget {R : Candidate} {ρ : Env} {c : Data} {n : Nat}
    (hc : BFn n (BFn 2 R R) R c) :
    Budget (.invoke c (.clos (.ret 0) ρ)) n R :=
  hc _ (fun _a ha => Budget.leaf (.beta .ret) ha)

#print axioms product_budget
#print axioms case_budget
#print axioms delimiter_budget

end Aperture.Tier.GentzenTypedECompositional
