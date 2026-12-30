import FiniteOrderCollapsing.Lazy.LazyMajorant
namespace FiniteTrace.LazyMajorant
open StructuralMajorant

def IterLayout (fuel n : Nat) (f x : Value) (parts : List Cost) : Prop :=
  parts.length=2*n ∧
  (∀ j, j<n → ∃ w c y receipt,
    verify receipt (.iter j f (.head x)) = some w ∧
    applyValue fuel f w = some (c,y) ∧
    parts[2*(n-j)-2]? = some c) ∧
  (∀ j, j<n → parts[2*(n-j)-1]? = some .one)

theorem iterLayout {fuel n : Nat} {f x : Value} {parts : List Cost} {v : Value}
    (hf : (List.range n).foldlM (foldOne fuel f) ([],x) = some (parts,v)) :
    IterLayout fuel n f x parts := by
  induction n generalizing parts v with
  | zero =>
    simp at hf
    obtain ⟨rfl,_⟩ := hf
    simp [IterLayout]
  | succ n ih =>
    rw [List.range_succ,List.foldlM_append] at hf
    simp only [List.foldlM_cons,List.foldlM_nil] at hf
    change (((List.range n).foldlM (foldOne fuel f) ([],x)).bind fun p => (foldOne fuel f p n).bind some) = some (parts,v) at hf
    simp only [Option.bind_eq_some_iff] at hf
    obtain ⟨⟨ps,uv⟩,hh,p,hp,hs⟩ := hf
    cases hs
    change ((applyValue fuel f uv).bind fun r => some (r.1 :: .one :: ps,r.2)) = some (parts,v) at hp
    simp only [Option.bind_eq_some_iff] at hp
    obtain ⟨⟨ca,av⟩,hc,hr⟩ := hp
    simp at hr
    obtain ⟨rfl,rfl⟩ := hr
    obtain ⟨hlen,hcall,hstep⟩ := ih hh
    refine ⟨by simp [hlen]; omega,?_,?_⟩
    · intro j hj
      by_cases hj' : j=n
      · subst j
        obtain ⟨a,ha⟩ := iterFoldReceipt (eagerReceipts fuel).2.1 hh
        exact ⟨uv,ca,av,a,ha,hc,by simp⟩
      · obtain ⟨w,c,y,a,ha,hc,hidx⟩ := hcall j (by omega)
        refine ⟨w,c,y,a,ha,hc,?_⟩
        rw [show 2*(n+1-j)-2=(2*(n-j)-2)+2 by omega]
        simpa using hidx
    · intro j hj
      by_cases hj' : j=n
      · subst j; simp
      · have he := hstep j (by omega)
        rw [show 2*(n+1-j)-1=(2*(n-j)-1)+2 by omega]
        simpa using he

#print axioms iterLayout
end FiniteTrace.LazyMajorant

namespace FiniteTrace.LazyMajorant
open StructuralMajorant

inductive GoodCost : Cost → Prop where
  | one : GoodCost .one
  | sum {parts : List Cost} : (∀ c ∈ parts, GoodCost c) → GoodCost (.sum parts)
  | family {h : Family} {x : Value} (fm fa : Nat → Nat) (fv yv : Nat → Value) (cost : Nat → Cost) :
      (∀ i, member (fm i) h i = some (fv i)) →
      (∀ i, applyValue (fa i) (fv i) x = some (cost i,yv i)) →
      (∀ i, GoodCost (cost i)) → GoodCost (.applyCosts h x)

inductive Aligned : CostD → Cost → Prop where
  | one : Aligned .one .one
  | root {e : Expr} {fuel : Nat} {c : Cost} {v : Value} :
      evaluate fuel e [] = some (c,v) → Aligned (.root e) (.sum [.one,c])
  | evalLeaf {e : Expr} {env : List Value} :
      leaf (.eval e env) emptyReceipt = true → Aligned (.eval e env) .one
  | evalApp {f x : Expr} {env : List Value} {fuel : Nat} {cf cx ca : Cost} {fv xv yv : Value} :
      evaluate fuel f env = some (cf,fv) →
      evaluate fuel x env = some (cx,xv) →
      applyValue fuel fv xv = some (ca,yv) →
      Aligned (.eval (.app f x) env) (.sum [ca,.one,cx,.one,cf,.one])
  | callClos {fd xd : ExprD} {rf rx : Nat} {b : Expr} {env : List Value} {xv yv : Value} {fuel : Nat} {c : Cost} :
      verify rf fd = some (.clos b env) → verify rx xd = some xv →
      evaluate fuel b (xv::env) = some (c,yv) →
      Aligned (.call fd xd) (.sum [c,.one])
  | callNum {fd xd : ExprD} {rf rx n : Nat} {xv : Value} :
      verify rf fd = some (.num n) → verify rx xd = some xv →
      Aligned (.call fd xd) .one
  | callIter {fd xd : ExprD} {rf rx n fuel : Nat} {fv xv yv : Value} {parts : List Cost} :
      verify rf fd = some (.iter n fv) → verify rx xd = some xv →
      (List.range n).foldlM (foldOne fuel fv) ([],xv) = some (parts,yv) →
      Aligned (.call fd xd) (.sum (.one::parts++[.one]))
  | callJoin {fd xd : ExprD} {rf rx : Nat} {h : Family} {xv : Value} :
      verify rf fd = some (.join h) → verify rx xd = some xv →
      Aligned (.call fd xd) (.sum [.applyCosts h xv,.one])
  | family {h : Family} {xv : Value} : Aligned (.family h xv) (.applyCosts h xv)

theorem alignEval {fuel : Nat} {e : Expr} {env : List Value} {c : Cost} {v : Value}
    (h : evaluate fuel e env = some (c,v)) : Aligned (.eval e env) c := by
  cases fuel with
  | zero => simp [evaluate] at h
  | succ fuel =>
    cases e with
    | var i =>
      simp only [evaluate,Option.map_eq_some_iff] at h
      obtain ⟨w,hw,hp⟩ := h
      cases hp
      exact .evalLeaf rfl
    | lam b | draw =>
      simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      exact .evalLeaf rfl
    | app f x =>
      change ((evaluate fuel f env).bind fun cf => (evaluate fuel x env).bind fun cx => (applyValue fuel cf.2 cx.2).bind fun ca => some (.sum [ca.1,.one,cx.1,.one,cf.1,.one],ca.2)) = some (c,v) at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨cf,fv⟩,hf,⟨cx,xv⟩,hx,⟨ca,av⟩,hc,hr⟩ := h
      simp at hr
      obtain ⟨rfl,_⟩ := hr
      exact .evalApp hf hx hc

theorem alignCall {fuel : Nat} {fd xd : ExprD} {rf rx : Nat} {f x c v}
    (hf : verify rf fd = some f) (hx : verify rx xd = some x)
    (h : applyValue fuel f x = some (c,v)) : Aligned (.call fd xd) c := by
  cases fuel with
  | zero => simp [applyValue] at h
  | succ fuel =>
    cases f with
    | clos b env =>
      change ((evaluate fuel b (x::env)).bind fun cb => some (.sum [cb.1,.one], cb.2)) = some (c,v) at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨cb,w⟩,hw,hr⟩ := h
      simp at hr
      obtain ⟨rfl,_⟩ := hr
      exact .callClos hf hx hw
    | num n =>
      simp only [applyValue,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      exact .callNum hf hx
    | join h' =>
      simp only [applyValue,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      exact .callJoin hf hx
    | iter n f =>
      change (((List.range n).foldlM (foldOne fuel f) ([],x)).bind fun p => some (.sum (.one :: p.1 ++ [.one]),p.2)) = some (c,v) at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨ps,w⟩,hw,hr⟩ := h
      simp at hr
      obtain ⟨rfl,_⟩ := hr
      exact .callIter hf hx hw

theorem familyCertificate {fm fa i : Nat} {h : Family} {f x v : Value} {c : Cost}
    (hm : member fm h i = some f) (ha : applyValue fa f x = some (c,v)) :
    ∃ s, certifiedChild (.applyCosts h x) i s = some c := by
  have a := (machineComplete fm).2.2 h i f hm [.awaitCost x]
  have b := (machineComplete fa).2.1 f x c v ha []
  obtain ⟨s,hs⟩ := Reach.hasSteps (a.trans (Reach.next (by rfl) b))
  exact ⟨s,by simp [certifiedChild,certifiedCost,hs,resultCost]⟩

theorem leafCallNum {fd xd : ExprD} {rf rx : Nat} {f x : Value} {r : Receipt}
    (hf : verify rf fd = some f) (hx : verify rx xd = some x)
    (h : leaf (.call fd xd) r = true) : ∃ n, f = .num n := by
  have he : heads ⟨rf,rx⟩ fd xd = some (f,x) := by simp [heads,hf,hx]
  cases e : heads r fd xd with
  | none => simp [leaf,e] at h
  | some p =>
    rcases p with ⟨fv,xv⟩
    obtain ⟨_,rfl,rfl⟩ := headsUnique he e
    cases f <;> simp_all [leaf]

theorem leafIff {d : CostD} {c : Cost} (h : Aligned d c) :
    (∃ r, leaf d r = true) ↔ c = .one := by
  cases h with
  | one => exact ⟨fun _ => rfl,fun _ => ⟨emptyReceipt,rfl⟩⟩
  | evalLeaf h => exact ⟨fun _ => rfl,fun _ => ⟨emptyReceipt,h⟩⟩
  | root _ | evalApp _ _ _ | family => simp [leaf]
  | @callNum fd xd rf rx n xv hf hx =>
    exact ⟨fun _ => rfl,fun _ => ⟨⟨rf,rx⟩,by simp [leaf,heads,hf,hx]⟩⟩
  | callClos hf hx _ | callIter hf hx _ | callJoin hf hx =>
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨n,hn⟩ := leafCallNum hf hx hr
      contradiction
    · intro h; contradiction

#print axioms alignEval
#print axioms alignCall
#print axioms familyCertificate
#print axioms leafIff
end FiniteTrace.LazyMajorant

namespace FiniteTrace.LazyMajorant
open StructuralMajorant

/-- First-head receipt choice for a call is unique, including failed
    child indices. A known pair of heads completely fixes the layout. -/
theorem callNextNone {fd xd : ExprD} {f x : Value} {rf rx i : Nat}
    (hf : verify rf fd = some f) (hx : verify rx xd = some x)
    (h : callChild f x i = none) : ∀ r, next (.call fd xd) i r = none := by
  intro r
  have hc : heads ⟨rf,rx⟩ fd xd = some (f,x) := by simp [heads,hf,hx]
  cases e : heads r fd xd with
  | none => simp [next,e]
  | some p =>
    rcases p with ⟨fv,xv⟩
    obtain ⟨_,rfl,rfl⟩ := headsUnique hc e
    simp [next,e,h]

theorem leafNoChild {c : CostD} {r : Receipt} (h : leaf c r = true) :
    ∀ i s, next c i s = none := by
  intro i s
  cases c with
  | one => simp [next]
  | root _ | family _ _ => simp [leaf] at h
  | eval e env =>
    cases e <;> simp_all [leaf,next]
  | call f x =>
    cases e : heads r f x with
    | none => simp [leaf,e] at h
    | some p =>
      rcases p with ⟨fv,xv⟩
      cases fv <;> simp_all [leaf]
      rename_i n
      cases e' : heads s f x with
      | none => simp [next,e']
      | some q =>
        rcases q with ⟨fw,xw⟩
        obtain ⟨_,rfl,rfl⟩ := headsUnique e e'
        simp [next,e',callChild]

def Synced (d : CostD) (c : Cost) (i : Nat) : Prop :=
  ((∀ r, next d i r = none) ∧ (∀ s, certifiedChild c i s = none)) ∨
  ∃ r s d' c', next d i r = some d' ∧ certifiedChild c i s = some c' ∧
    Aligned d' c' ∧ GoodCost c'

theorem sumFound {d d' : CostD} {parts : List Cost} {i : Nat} {r : Receipt} {c' : Cost}
    (hd : next d i r = some d') (hc : parts[i]? = some c')
    (a : Aligned d' c') (g : GoodCost (.sum parts)) : Synced d (.sum parts) i := by
  cases g with
  | sum hg => exact Or.inr ⟨r,0,d',c',hd,by simp [certifiedChild,hc],a,hg _ (List.mem_of_getElem? hc)⟩

theorem sumMissing {d : CostD} {parts : List Cost} {i : Nat}
    (hd : ∀ r, next d i r = none) (hc : parts[i]? = none) : Synced d (.sum parts) i :=
  Or.inl ⟨hd,fun s => by simp [certifiedChild,hc]⟩

theorem iteratorSynced {fd xd : ExprD} {rf rx n fuel : Nat} {fv xv yv : Value} {parts : List Cost}
    (hf : verify rf fd = some (.iter n fv)) (hx : verify rx xd = some xv)
    (hfold : (List.range n).foldlM (foldOne fuel fv) ([],xv) = some (parts,yv))
    (g : GoodCost (.sum (.one::parts++[.one]))) (i : Nat) :
    Synced (.call fd xd) (.sum (.one::parts++[.one])) i := by
  obtain ⟨hlen,hcall,hstep⟩ := iterLayout hfold
  by_cases hb : i<2*n+2
  · by_cases hz : i=0
    · subst i
      exact sumFound ((callNext (r := ⟨rf,rx⟩) hf hx).trans (show callChild (.iter n fv) xv 0 = some .one from iteratorEndChild ..)) rfl .one g
    · by_cases he : i=2*n+1
      · subst i
        have hl : (Cost.one::parts++[.one])[2*n+1]?=some .one := by
          rw [List.cons_append,List.getElem?_cons_succ,List.getElem?_append_right (by omega),hlen]
          simp
        exact sumFound ((callNext (r := ⟨rf,rx⟩) hf hx).trans (show callChild (.iter n fv) xv (2*n+1) = some .one from iteratorEntryChild ..)) hl .one g
      · by_cases hp : i%2=0
        · obtain ⟨j,hj,eq⟩ : ∃ j, j<n ∧ i=2*(n-j) := ⟨n-i/2,by omega,by omega⟩
          subst i
          have hl : (Cost.one::parts++[.one])[2*(n-j)]?=some .one := by
            rw [List.cons_append,show 2*(n-j)=2*(n-j)-1+1 by omega,List.getElem?_cons_succ,List.getElem?_append_left (by omega)]
            exact hstep j hj
          exact sumFound ((callNext (r := ⟨rf,rx⟩) hf hx).trans (show callChild (.iter n fv) xv (2*(n-j)) = some .one from iteratorStepChild hj _ _)) hl .one g
        · obtain ⟨j,hj,eq⟩ : ∃ j, j<n ∧ i=2*(n-j)-1 := ⟨n-(i+1)/2,by omega,by omega⟩
          subst i
          obtain ⟨w,c,yv',a,ha,hc,hidx⟩ := hcall j hj
          have hl : (Cost.one::parts++[.one])[2*(n-j)-1]?=some c := by
            rw [List.cons_append,show 2*(n-j)-1=2*(n-j)-2+1 by omega,List.getElem?_cons_succ,List.getElem?_append_left (by omega)]
            exact hidx
          exact sumFound ((callNext (r := ⟨rf,rx⟩) hf hx).trans (show callChild (.iter n fv) xv (2*(n-j)-1) = some (.call (.head fv) (.iter j fv (.head xv))) from iteratorCallChild hj _ _)) hl (alignCall (show verify 0 (.head fv)=some fv from rfl) ha hc) g
  · have hnone : (Cost.one::parts++[.one])[i]? = none := by
      apply List.getElem?_eq_none
      simp [hlen]; omega
    exact sumMissing (callNextNone hf hx (by simp [callChild,iteratorChild,hb])) hnone

#print axioms iteratorSynced
end FiniteTrace.LazyMajorant

namespace FiniteTrace.LazyMajorant
open StructuralMajorant

theorem syncedChildren {d : CostD} {c : Cost} (al : Aligned d c) (g : GoodCost c) (i : Nat) :
    Synced d c i := by
  cases al with
  | one => exact Or.inl ⟨leafNoChild (show leaf .one emptyReceipt=true from rfl) i,fun _ => rfl⟩
  | evalLeaf h => exact Or.inl ⟨leafNoChild h i,fun _ => rfl⟩
  | @root e fuel c v he =>
    obtain hz|ho|hg : i=0 ∨ i=1 ∨ 2≤i := by omega
    · subst i; exact sumFound (r := emptyReceipt) rfl rfl .one g
    · subst i; exact sumFound (r := emptyReceipt) rfl rfl (alignEval he) g
    · apply sumMissing
      · intro r
        simp [next,show i≠0 by omega,show i≠1 by omega]
      · exact List.getElem?_eq_none (by simpa)
  | @evalApp f x env fuel cf cx ca fv xv yv hf hx ha =>
    obtain ⟨rf,hrf⟩ := (eagerReceipts fuel).1 f env cf fv hf
    obtain ⟨rx,hrx⟩ := (eagerReceipts fuel).1 x env cx xv hx
    obtain h0|h1|h2|h3|h4|h5|h6 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ 6≤i := by omega
    · subst i; exact sumFound (r := emptyReceipt) rfl rfl (alignCall hrf hrx ha) g
    · subst i; exact sumFound (r := emptyReceipt) rfl rfl .one g
    · subst i; exact sumFound (r := emptyReceipt) rfl rfl (alignEval hx) g
    · subst i; exact sumFound (r := emptyReceipt) rfl rfl .one g
    · subst i; exact sumFound (r := emptyReceipt) rfl rfl (alignEval hf) g
    · subst i; exact sumFound (r := emptyReceipt) rfl rfl .one g
    · obtain ⟨j,rfl⟩ : ∃ j, i=j+6 := ⟨i-6,by omega⟩
      apply sumMissing
      · intro r; simp [next]
      · exact List.getElem?_eq_none (by simp)
  | @callClos fd xd rf rx b env xv yv fuel c hf hx he =>
    obtain h0|h1|h2 : i=0 ∨ i=1 ∨ 2≤i := by omega
    · subst i; exact sumFound ((callNext (r := ⟨rf,rx⟩) hf hx).trans rfl) rfl (alignEval he) g
    · subst i; exact sumFound ((callNext (r := ⟨rf,rx⟩) hf hx).trans rfl) rfl .one g
    · exact sumMissing (callNextNone hf hx (by simp [callChild,show i≠0 by omega,show i≠1 by omega])) (List.getElem?_eq_none (by simpa))
  | @callNum fd xd rf rx n xv hf hx =>
    exact Or.inl ⟨callNextNone hf hx rfl,fun _ => rfl⟩
  | callIter hf hx hh => exact iteratorSynced hf hx hh g i
  | @callJoin fd xd rf rx h xv hf hx =>
    obtain h0|h1|h2 : i=0 ∨ i=1 ∨ 2≤i := by omega
    · subst i; exact sumFound ((callNext (r := ⟨rf,rx⟩) hf hx).trans rfl) rfl .family g
    · subst i; exact sumFound ((callNext (r := ⟨rf,rx⟩) hf hx).trans rfl) rfl .one g
    · exact sumMissing (callNextNone hf hx (by simp [callChild,show i≠0 by omega,show i≠1 by omega])) (List.getElem?_eq_none (by simpa))
  | @family h xv =>
    cases g with
    | family fm fa fv yv cost hm ha hg =>
      obtain ⟨r,hr⟩ := (eagerReceipts (fm i)).2.2 h i (fv i) (hm i)
      obtain ⟨s,hs⟩ := familyCertificate (hm i) (ha i)
      exact Or.inr ⟨emptyReceipt,s,.call (.member h i) (.head xv),cost i,rfl,hs,
        alignCall hr (show verify 0 (.head xv)=some xv from rfl) (ha i),hg i⟩

def TagDomain (d : CostD) (p : List Nat) : Prop :=
  ∃ q r, pathTags q=p ∧ check d q r=true

def EagerDomain (c : Cost) (p : List Nat) : Prop :=
  ∃ q : List (Nat × Nat), q.map Prod.fst=p ∧ StructuralMajorant.checked c q=true

theorem domainNil (d : CostD) (c : Cost) (h : Aligned d c) :
    TagDomain d [] ↔ EagerDomain c [] := by
  have hl := leafIff h
  constructor
  · rintro ⟨q,r,hq,hr⟩
    cases q with
    | nil =>
      have eq := hl.mp ⟨r,hr⟩
      subst c
      exact ⟨[],rfl,by simp [StructuralMajorant.checked]⟩
    | cons _ _ => simp [pathTags] at hq
  · rintro ⟨q,hq,hr⟩
    cases q with
    | nil =>
      have eq : c=.one := by cases c <;> simp_all [StructuralMajorant.checked]
      obtain ⟨r,hr⟩ := hl.mpr eq
      exact ⟨[],r,rfl,hr⟩
    | cons _ _ => simp at hq

theorem domainIso {d : CostD} {c : Cost} (h : Aligned d c) (g : GoodCost c) (p : List Nat) :
    TagDomain d p ↔ EagerDomain c p := by
  induction p generalizing d c with
  | nil => exact domainNil d c h
  | cons i p ih =>
    rcases syncedChildren h g i with ⟨hn,hm⟩ | ⟨r,s,d',c',hd,hc,hal,hgood⟩
    · constructor
      · rintro ⟨q,a,hq,ha⟩
        cases q with
        | nil => simp [pathTags] at hq
        | cons x q =>
          rcases x with ⟨j,z⟩
          simp only [pathTags,List.map_cons,List.cons.injEq] at hq
          obtain ⟨rfl,_⟩ := hq
          simp [check,hn] at ha
      · rintro ⟨q,hq,ha⟩
        cases q with
        | nil => simp at hq
        | cons x q =>
          rcases x with ⟨j,z⟩
          simp only [List.map_cons,List.cons.injEq] at hq
          obtain ⟨rfl,_⟩ := hq
          simp [StructuralMajorant.checked,hm] at ha
    · constructor
      · rintro ⟨q,a,hq,ha⟩
        cases q with
        | nil => simp [pathTags] at hq
        | cons x q =>
          rcases x with ⟨j,z⟩
          simp only [pathTags,List.map_cons,List.cons.injEq] at hq
          obtain ⟨rfl,hq⟩ := hq
          cases e : next d j z with
          | none => simp [check,e] at ha
          | some dd =>
            obtain ⟨rfl,rfl⟩ := nextUnique hd e
            simp only [check,hd] at ha
            obtain ⟨v,hv,hv'⟩ := (ih hal hgood).mp ⟨q,a,hq,ha⟩
            exact ⟨(j,s)::v,by simp [hv],by simp [StructuralMajorant.checked,hc,hv']⟩
      · rintro ⟨q,hq,ha⟩
        cases q with
        | nil => simp at hq
        | cons x q =>
          rcases x with ⟨j,z⟩
          simp only [List.map_cons,List.cons.injEq] at hq
          obtain ⟨rfl,hq⟩ := hq
          cases e : certifiedChild c j z with
          | none => simp [StructuralMajorant.checked,e] at ha
          | some cc =>
            have eq := childCertificateUnique hc e
            subst z
            have eq' := Option.some.inj (hc.symm.trans e)
            subst cc
            simp only [StructuralMajorant.checked,hc] at ha
            obtain ⟨v,a,hv,hv'⟩ := (ih hal hgood).mpr ⟨q,hq,ha⟩
            exact ⟨(j,r)::v,a,by simp [pathTags]; exact hv,by simp [check,hd,hv']⟩

#print axioms syncedChildren
#print axioms domainIso
end FiniteTrace.LazyMajorant
