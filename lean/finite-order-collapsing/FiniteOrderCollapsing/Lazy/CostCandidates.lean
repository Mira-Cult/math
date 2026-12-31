import FiniteOrderCollapsing.Lazy.CostFuel
import GradedClocks.Internal.ApertureTierRuns
set_option autoImplicit false
set_option maxRecDepth 1024
namespace FiniteTrace.StructuralMajorant
open LazyMajorant (GoodCost foldOne)
open Aperture.Tier

/-- Candidates are predicates closed under the actual symbolic
join, provided every indexed member is successfully computed and
satisfies the predicate. No predicate of proofs is involved. -/
structure Candidate where
  holds : Value → Prop
  join : ∀ h, (∀ n, ∃ f v, member f h n=some v ∧ holds v) → holds (.join h)
instance : CoeFun Candidate (fun _=>Value→Prop) := ⟨Candidate.holds⟩

def Computes (P : Candidate) (f x : Value) : Prop :=
  ∃ fuel c y,applyValue fuel f x=some (c,y)∧GoodCost c∧P y

def allCandidate {α : Type} (P : α→Candidate) : Candidate where
  holds v := ∀ x,P x v
  join h hm x := (P x).join h (fun n => by
    obtain ⟨f,v,hv,hP⟩:=hm n
    exact ⟨f,v,hv,hP x⟩)

def topCandidate : Candidate where
  holds _ := True
  join _ _ := trivial

theorem goodSumCons {c : Cost} {l : List Cost} (hc : GoodCost c) (hl : ∀ p∈l,GoodCost p) :
    ∀ p∈c::l,GoodCost p := by
  intro p hp
  rcases List.mem_cons.mp hp with h|h
  · exact h ▸ hc
  · exact hl p h

theorem goodPair (c d : Cost) (hc : GoodCost c) (hd : GoodCost d) :
    GoodCost (.sum [c,d]) :=
  .sum (goodSumCons hc (goodSumCons hd (by simp)))

def arrowCandidate (P Q : Candidate) : Candidate where
  holds f := ∀ x,P x→Computes Q f x
  join h hm x hx := by
    have steps : ∀ n, ∃ fm fv fa c y,member fm h n=some fv ∧
      applyValue fa fv x=some (c,y)∧GoodCost c∧Q y := by
      intro n
      obtain ⟨fm,fv,hf,hP⟩:=hm n
      obtain ⟨fa,c,y,ha,hc,hy⟩:=hP x hx
      exact ⟨fm,fv,fa,c,y,hf,ha,hc,hy⟩
    let fm n:=Classical.choose (steps n)
    let fv n:=Classical.choose (Classical.choose_spec (steps n))
    let fa n:=Classical.choose (Classical.choose_spec (Classical.choose_spec (steps n)))
    let c n:=Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (steps n))))
    let y n:=Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (steps n)))))
    have all n : member (fm n) h n=some (fv n)∧applyValue (fa n) (fv n) x=some (c n,y n)∧GoodCost (c n)∧Q (y n):=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (steps n)))))
    let hf n:=(all n).1
    let ha n:=(all n).2.1
    let hc n:=(all n).2.2.1
    let hy n:=(all n).2.2.2
    have hCost : GoodCost (.applyCosts h x) := .family fm fa fv y c hf ha hc
    have hResult : Q (.join (.applyResults h x)) := Q.join _ (fun n=>by
      let k:=max (fm n) (fa n)
      refine ⟨k+1,y n,?_,hy n⟩
      have hm' := (fuelMono (Nat.le_max_left (fm n) (fa n))).2.2 _ _ _ (hf n)
      have ha' := (fuelMono (Nat.le_max_right (fm n) (fa n))).2.1 _ _ _ (ha n)
      change ((member k h n).bind fun v=>(applyValue k v x).bind fun p=>some p.2)=some (y n)
      simp [k,hm',ha'])
    exact ⟨1,.sum [.applyCosts h x,.one],.join (.applyResults h x),rfl,goodPair _ _ hCost .one,hResult⟩

def semantics : Alg Candidate where
  base := topCandidate
  arrow := arrowCandidate
  forallR _ P := allCandidate P
  ap _ F x := F x

theorem exactAlg : Strict semantics := by intro _ _ _; rfl

theorem iterFoldGood (P : Candidate) {f x : Value}
    (hf : arrowCandidate P P f) (hx : P x) (n : Nat) :
    ∃ fuel parts y, (List.range n).foldlM (foldOne fuel f) ([],x)=some (parts,y) ∧
      (∀ c∈parts,GoodCost c) ∧ P y := by
  induction n with
  | zero => exact ⟨0,[],x,rfl,by simp,hx⟩
  | succ n ih =>
    obtain ⟨ff,parts,y,hf₀,hparts,hy⟩:=ih
    obtain ⟨fa,c,z,ha,hc,hz⟩:=hf y hy
    let k:=max ff fa
    have foldMono {l : List Nat} {p q : List Cost × Value}
        (h : l.foldlM (foldOne ff f) p = some q) :
        l.foldlM (foldOne k f) p = some q := by
      induction l generalizing p with
      | nil => exact h
      | cons i is ih =>
        change (foldOne ff f p i).bind (fun v=>is.foldlM (foldOne ff f) v)=some q at h
        change (foldOne k f p i).bind (fun v=>is.foldlM (foldOne k f) v)=some q
        obtain ⟨v,hv,hr⟩:=Option.bind_eq_some_iff.mp h
        change (applyValue ff f p.2).bind (fun w=>some (w.1::.one::p.1,w.2))=some v at hv
        obtain ⟨w,hw,he⟩:=Option.bind_eq_some_iff.mp hv
        apply Option.bind_eq_some_iff.mpr
        refine ⟨v,?_,ih hr⟩
        change (applyValue k f p.2).bind (fun w=>some (w.1::.one::p.1,w.2))=some v
        exact Option.bind_eq_some_iff.mpr ⟨w,(fuelMono (Nat.le_max_left ff fa)).2.1 _ _ _ hw,he⟩
    refine ⟨k,c::.one::parts,z,?_,goodSumCons hc (goodSumCons .one hparts),hz⟩
    rw [List.range_succ,List.foldlM_append]
    simp only [List.foldlM_cons,List.foldlM_nil]
    change ((List.range n).foldlM (foldOne k f) ([],x)).bind
      (fun v=>(foldOne k f v n).bind some)=some (c::.one::parts,z)
    rw [foldMono hf₀]
    change ((applyValue k f y).bind (fun w=>some (w.1::.one::parts,w.2))).bind some=some (c::.one::parts,z)
    rw [(fuelMono (Nat.le_max_right ff fa)).2.1 _ _ _ ha]
    rfl

theorem churchValue (α : Dict Candidate) (n : Nat) : sem semantics N α (.num n) := by
  intro P f hf
  change Computes (arrowCandidate P P) (.num n) f
  refine ⟨1,.one,.iter n f,rfl,.one,?_⟩
  intro x hx
  change Computes P (.iter n f) x
  obtain ⟨fuel,parts,y,hp,hgoods,hy⟩:=iterFoldGood P hf hx n
  refine ⟨fuel+1,.sum (.one::parts++[.one]),y,?_,?_,hy⟩
  · change (((List.range n).foldlM (foldOne fuel f) ([],x)).bind
      (fun p=>some (Cost.sum (.one::p.1++[.one]),p.2)))=some (Cost.sum (.one::parts++[.one]),y)
    rw [hp]
    rfl
  · apply GoodCost.sum
    apply goodSumCons .one
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact hgoods c h
    · have h':=List.mem_singleton.mp h
      subst c; exact .one

theorem drawValue (α : Dict Candidate) : sem semantics N α (.join .allNumerals) :=
  (sem semantics N α).join _ (fun n=>⟨1,.num n,rfl,churchValue α n⟩)

#print axioms arrowCandidate
#print axioms churchValue
#print axioms drawValue
end FiniteTrace.StructuralMajorant
