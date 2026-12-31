import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.CostNormalizedHost
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open StructuralTrace (Tag)
open LazyMajorant
open FiniteTrace.LazyNumeric
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteOrderAnalysis.HenkinDecoratedWords
open FiniteOrderAnalysis.HenkinWordOrder
open Aperture.PRA (at3)
noncomputable section

abbrev host3 (r : PR 3) (p a b : Nat) := at3 r p a b

structure CrossGood (r : PR 3) (p : Nat) (xs ys : List Nat) (cross : Nat→Nat→Ordering) : Prop where
  lt : ∀ i j,i<xs.length→j<ys.length→cross i j=.lt→ host3 r p (readSupport xs i) (readSupport ys j)=1
  eq : ∀ i j,i<xs.length→j<ys.length→cross i j=.eq→ readSupport xs i=readSupport ys j

theorem listEqNorm {r : PR 3} {p : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r p xs ys cross) {l k : List Nat}
    (hl : ∀ i∈l,i<xs.length) (hk : ∀ j∈k,j<ys.length)
    (he : StructuralTrace.listCmp cross l k=.eq) :
    l.map (readSupport xs)=k.map (readSupport ys) := by
  induction l generalizing k with
  | nil=>cases k <;> simp_all [StructuralTrace.listCmp]
  | cons i l ih=>
    cases k with
    | nil=>simp [StructuralTrace.listCmp] at he
    | cons j k=>
      simp only [StructuralTrace.listCmp] at he
      cases e:cross i j <;> simp [e] at he
      rw [List.map_cons,List.map_cons,h.eq i j (hl _ List.mem_cons_self) (hk _ List.mem_cons_self) e,
        ih (fun a ha=>hl a (List.mem_cons_of_mem _ ha)) (fun a ha=>hk a (List.mem_cons_of_mem _ ha)) he]

theorem lexPackCons (top : Bool) (r : PR 3) (p a b : Nat) (t u : List Nat) :
    host3 (lexPR top r) p (pack (a::t)) (pack (b::u))=
      if a=b then host3 (lexPR top r) p (pack t) (pack u) else host3 r p a b := by
  rw [packConsNat,packConsNat]
  have h:=ModelSyntax.lexCons top r p a b (pack t) (pack u)
  by_cases e:a=b
  · rw [ite_eq_left e] at h ⊢;exact h
  · rw [ite_eq_right e] at h ⊢;exact h

theorem listLtNorm {r : PR 3} {p : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r p xs ys cross) (irr : ∀ a,host3 r p a a≠1) {l k : List Nat}
    (hl : ∀ i∈l,i<xs.length) (hk : ∀ j∈k,j<ys.length)
    (he : StructuralTrace.listCmp cross l k=.lt) :
    l.map (readSupport xs)≠k.map (readSupport ys) ∧
    host3 (lexPR false r) p (pack (l.map (readSupport xs))) (pack (k.map (readSupport ys)))=1 := by
  induction l generalizing k with
  | nil=>
    cases k with
    | nil=>contradiction
    | cons j k=>
      refine ⟨by simp,?_⟩
      change ModelSyntax.lex false r p (Aperture.PRA.Z:Nat) (pack (readSupport ys j::k.map (readSupport ys)))=Aperture.PRA.O
      rw [ModelSyntax.lexZeroLeft]
      simp [pack,show (Aperture.PRA.Z:Nat)=0 from rfl]
  | cons i l ih=>
    cases k with
    | nil=>contradiction
    | cons j k=>
      simp only [StructuralTrace.listCmp] at he
      cases e:cross i j <;> simp [e] at he
      · have hs:=h.lt i j (hl _ List.mem_cons_self) (hk _ List.mem_cons_self) e
        have hn : readSupport xs i≠readSupport ys j := by
          intro q;rw [q] at hs;exact irr _ hs
        refine ⟨fun q=>hn (List.cons.inj q).1,?_⟩
        rw [List.map_cons,List.map_cons,lexPackCons,ite_eq_right hn,hs]
      · have eq := h.eq i j (hl _ List.mem_cons_self) (hk _ List.mem_cons_self) e
        obtain ⟨hn,hc⟩:=ih (fun a ha=>hl a (List.mem_cons_of_mem _ ha))
          (fun a ha=>hk a (List.mem_cons_of_mem _ ha)) he
        refine ⟨fun q=>hn (List.cons.inj q).2,?_⟩
        rw [List.map_cons,List.map_cons,lexPackCons,ite_eq_left eq,hc]

theorem alphaPack (r : PR 3) (p : Nat) (a b : List Nat) :
    host3 (alphaPR r) p (pack a) (pack b) =
    if a.length<b.length then 1 else if a.length=b.length then host3 (lexPR false r) p (pack a) (pack b) else 0 := by
  change (alphaPR r).eval (cons p (cons (pack a) (cons (pack b) Fin.elim0)))=_
  unfold alphaPR
  rw [runLt,runEq]
  simp only [runOne,runInc,PR.eval,cons,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]
  -- The remaining length calculations are the exact word-code parity.
  change (if unary lengthCode (pack a)<unary lengthCode (pack b) then 1 else
    if unary lengthCode (pack a)=unary lengthCode (pack b) then host3 (lexPR false r) p (pack a) (pack b) else 0)=_
  rw [lengthHostExact a,lengthHostExact b]

theorem markHost (r : PR 3) (p t u x y a b : Nat) :
    host3 (costMarkPR r) p (node t [x,a]) (node u [y,b]) =
      if t<u then 1 else if t=u then (if u=0 then (if x<y then 1 else 0) else host3 (alphaPR r) p x y) else 0 := by
  change (costMarkPR r).eval (cons p (cons (node t [x,a]) (cons (node u [y,b]) Fin.elim0)))=_
  unfold costMarkPR
  simp only [runLt,runEq,runChoose,runInc,runThree,fieldAll,PR.eval,cons,Fin.cases_zero,
    Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,node,unpack_pack,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rfl

end
end FiniteTrace.LazyFlat

namespace FiniteTrace.LazyFlat
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open StructuralTrace (Tag)
open LazyMajorant FiniteTrace.LazyNumeric
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteOrderAnalysis.HenkinDecoratedWords
noncomputable section

def TagAllowedIndices (xs : List Nat) : Tag→Prop
  | .fixed _=>True
  | .indices l=>∀ i∈l,i<xs.length

theorem childIndices {xs : List Nat} {c d : CostD} {m : Mark}
    (h : child xs.length c m=some d) : TagAllowedIndices xs m.tag := by
  rcases m with ⟨t,r⟩
  rw [lazyChildEq] at h
  split at h
  · rename_i ht
    cases t with
    | fixed=>trivial
    | indices l=>
      have hh : isFamily c=true ∧ StructuralTrace.listOK xs.length l=true := by simpa [tagAllowed] using ht
      exact ((StructuralTrace.listOKIff _ _).mp hh.2).1
  · contradiction

theorem normalizeTagEq {r : PR 3} {p : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r p xs ys cross) {a b : Tag}
    (ha : TagAllowedIndices xs a) (hb : TagAllowedIndices ys b)
    (e : StructuralTrace.tagCmp cross a b=.eq) :
    normalizedTag xs a=normalizedTag ys b ∧ tagIndex a=tagIndex b := by
  cases a <;> cases b
  · rename_i i j
    have eq : i=j := Nat.compare_eq_eq.mp e
    subst j;exact ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  · rename_i l k
    simp only [StructuralTrace.tagCmp] at e
    cases eq:Ord.compare l.length k.length <;> simp [eq] at e
    have eLen : l.length=k.length := Nat.compare_eq_eq.mp eq
    have eList:=listEqNorm h ha hb e
    exact ⟨by simp [normalizedTag,eList],eLen⟩

theorem normalizeTagLt {r : PR 3} {p : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r p xs ys cross) (irr : ∀ a,host3 r p a a≠1) {a b : Tag}
    (ha : TagAllowedIndices xs a) (hb : TagAllowedIndices ys b)
    (e : StructuralTrace.tagCmp cross a b=.lt) (v w : Nat) :
    normalizedTag xs a≠normalizedTag ys b ∧
    host3 (costMarkPR r) p (node (normalizedTag xs a).1 [(normalizedTag xs a).2,v])
      (node (normalizedTag ys b).1 [(normalizedTag ys b).2,w])=1 := by
  cases a <;> cases b
  · rename_i i j
    have k : i<j := Nat.compare_eq_lt.mp e
    exact ⟨by simp [normalizedTag,ne_of_lt k],by simp [normalizedTag,markHost,k]⟩
  · exact ⟨by simp [normalizedTag],by simp [normalizedTag,markHost]⟩
  · contradiction
  · rename_i l k
    simp only [StructuralTrace.tagCmp] at e
    cases eq : Ord.compare l.length k.length <;> simp [eq] at e
    · have hlt : l.length<k.length := Nat.compare_eq_lt.mp eq
      have hne : pack (l.map (readSupport xs))≠pack (k.map (readSupport ys)) := by
        intro q
        have e := congrArg List.length (show l.map (readSupport xs)=k.map (readSupport ys) from by
          simpa only [unpack_pack] using congrArg unpack q)
        simp only [List.length_map] at e
        omega
      exact ⟨by simpa [normalizedTag] using hne,by simp [normalizedTag,markHost,alphaPack,hlt]⟩
    · have heq : l.length=k.length := Nat.compare_eq_eq.mp eq
      obtain ⟨hn,hc⟩:=listLtNorm h irr ha hb e
      refine ⟨?_,?_⟩
      · simp only [normalizedTag,Prod.mk.injEq,true_and]
        intro q
        exact hn (by simpa only [unpack_pack] using congrArg unpack (congrArg Prod.snd q))
      · simp [normalizedTag,markHost,alphaPack,heq,hc]

theorem normalizedMarkLt {r : PR 3} {p : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r p xs ys cross) (irr : ∀ a,host3 r p a a≠1)
    {a b : Mark} (ha : TagAllowedIndices xs a.tag) (hb : TagAllowedIndices ys b.tag)
    (e : StructuralTrace.tagCmp cross a.tag b.tag=.lt) :
    normalizedMark xs a≠normalizedMark ys b ∧ host3 (costMarkPR r) p (normalizedMark xs a) (normalizedMark ys b)=1 := by
  obtain ⟨hn,hc⟩:=normalizeTagLt h irr ha hb e (receiptCode a.receipt) (receiptCode b.receipt)
  refine ⟨?_,hc⟩
  intro e
  unfold normalizedMark at e
  obtain ⟨et,ep⟩:=exprShape e
  exact hn (Prod.ext et (List.cons.inj ep).1)

theorem normalizedPathStrict {r : PR 3} {par : Nat} {xs ys : List Nat} {cross : Nat→Nat→Ordering}
    (h : CrossGood r par xs ys cross) (irr : ∀ a,host3 r par a a≠1)
    {c : CostD} {p q : Path} {rp rq : Receipt}
    (hp : check xs.length c p rp=true) (hq : check ys.length c q rq=true)
    (he : StructuralTrace.pathCmp cross (erase p) (erase q)=.lt) :
    host3 (costHistoryPR r) par (normalizedPath xs p) (normalizedPath ys q)=1 := by
  induction p generalizing c q with
  | nil=>
    cases q with
    | nil=>contradiction
    | cons b q=>
      simp only [check] at hp hq
      cases hd : child ys.length c b with
      | none=>simp [hd] at hq
      | some d=>
        have no := leafNoChild hp (tagIndex b.tag) b.receipt
        rw [nextOfChild hd] at no
        contradiction
  | cons a p ih=>
    cases q with
    | nil=>contradiction
    | cons b q=>
      simp only [check] at hp hq
      cases ea : child xs.length c a with
      | none=>simp [ea] at hp
      | some d=>
        cases eb : child ys.length c b with
        | none=>simp [eb] at hq
        | some e=>
          simp only [ea] at hp
          simp only [eb] at hq
          simp only [erase,List.map_cons,StructuralTrace.pathCmp] at he
          change host3 (lexPR true (costMarkPR r)) par (pack (normalizedMark xs a::p.map (normalizedMark xs))) (pack (normalizedMark ys b::q.map (normalizedMark ys)))=1
          rw [lexPackCons]
          cases tagEq:StructuralTrace.tagCmp cross a.tag b.tag <;> simp [tagEq] at he
          · obtain ⟨hn,hs⟩:=normalizedMarkLt h irr (childIndices ea) (childIndices eb) tagEq
            exact (ite_eq_right hn).trans hs
          · obtain ⟨ht,hi⟩:=normalizeTagEq h (childIndices ea) (childIndices eb) tagEq
            have na:=nextOfChild ea
            have nb:=nextOfChild eb
            rw [hi] at na
            obtain ⟨hr,hed⟩:=nextUnique na nb
            subst e
            have eq : normalizedMark xs a=normalizedMark ys b := by
              unfold normalizedMark;rw [ht,hr]
            rw [ite_eq_left eq]
            exact ih hp hq he

#print axioms normalizedPathStrict
end
end FiniteTrace.LazyFlat
