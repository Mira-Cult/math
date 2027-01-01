import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TransportTableRuntime
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedCoherence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics
variable {I : Index} (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
variable (wf : WellFounded (@beforeTag I)) {g : Nat} (sys : RawOccurrences (Tags I) beforeTag g)

def ClassLe (a b : Tags I) : Prop := a=b∨beforeTag a b

theorem classLeOf {a b : Tags I} (h : TagLe I a.val b.val) : ClassLe a b := by
  rcases h with h|h
  · exact .inl (Subtype.ext h)
  · exact .inr h

theorem classLeLower (e : Encoding I) {a b c : Tags I} (h : beforeTag a b) (q : ClassLe b c) : beforeTag a c := by
  rcases q with h'|h'
  · exact h' ▸ h
  · exact tagTrans e a.property b.property c.property h h'

theorem classLeTrans (e : Encoding I) {a b c : Tags I} (h : ClassLe a b) (q : ClassLe b c) : ClassLe a c := by
  rcases h with h|h
  · subst b; exact q
  · exact .inr (classLeLower e h q)

/-- The local induction data at a requested ceiling. Extract/vector are
needed strictly below that ceiling. Source folds at the ceiling itself
consume only smaller-coordinate high inputs. -/
structure TransportBasis (a0 : Tags I) (source target : sys.Occ) where
  labels : ∀ b,sys.label b=b.val
  ns : NodeWitness g (sys.package source)
  nt : NodeWitness g (sys.package target)
  sourceLower : ∀ b,beforeTag b a0→beforeTag b (sys.tag source)
  targetLower : ∀ b,beforeTag b a0→beforeTag b (sys.tag target)
  es : LowerExtractRep wf sys a0 source
  et : LowerExtractRep wf sys a0 target
  vs : LowerVectorRep wf sys a0 source
  vt : LowerVectorRep wf sys a0 target
  fs : ∀ a,ClassLe a a0→∀ (t : ClassTree wf a) x,STree wf sys a t x→∀ R (h:LAnswer wf sys a (fun c _=>SLocal wf sys c source) R),
    h.rep (t.unroll wf) (apps (.spec (fieldAt (foldType PL L) 4 (sys.package source)) R) (h.handlers wf sys ++ [x]))
  ft : ∀ a,ClassLe a a0→∀ (t : ClassTree wf a) x,STree wf sys a t x→∀ R (h:LAnswer wf sys a (fun c _=>SLocal wf sys c target) R),
    h.rep (t.unroll wf) (apps (.spec (fieldAt (foldType PL L) 4 (sys.package target)) R) (h.handlers wf sys ++ [x]))

theorem MutualMapRep.prefix {a : Tags I} {x y : Term} (h : Silent x y) (r : MutualMapRep wf sys a y) : MutualMapRep wf sys a x := by
  refine ⟨?_,?_⟩
  · intro t k hk
    exact streePrefix wf sys a _ (silentAppL (rawProjectPrefix [.arr L L,.arr L L] (.arr L L) 1 h) k) (r.1 t k hk)
  · intro t k hk
    exact streePrefix wf sys a _ (silentAppL (rawProjectPrefix [.arr L L,.arr L L] (.arr L L) 0 h) k) (r.2 t k hk)

def TransportResult (a0 : Tags I) (d : Decorated) (t : Term) : Prop :=
  ∃ v,Silent t v ∧ Value v ∧ ∀ a : Tags I,DecoratedCoherent C q a.val d→ClassLe a a0→∀ b,ClassLe b a→
    ∀ k,NumRep b.val k→MutualMapRep wf sys b (.app v k)

theorem transportResultPrefix {a0 : Tags I} {d : Decorated} {x y : Term} (h : Silent x y)
    (r : TransportResult C q wf sys a0 d y) : TransportResult C q wf sys a0 d x := by
  obtain ⟨v,e,hv,hr⟩:=r
  exact ⟨v,silentTrans h e,hv,hr⟩

theorem transportResultRead {a0 : Tags I} {d : Decorated} {t : Term}
    (r : TransportResult C q wf sys a0 d t) (a : Tags I) (hd : DecoratedCoherent C q a.val d) (h : ClassLe a a0)
    (b : Tags I) (hb : ClassLe b a) (k : Term) (hk : NumRep b.val k) : MutualMapRep wf sys b (.app t k) := by
  obtain ⟨v,e,hv,hr⟩:=r
  exact MutualMapRep.prefix wf sys (silentAppL e k) (hr a hd h b hb k hk)

theorem transportResultAfter {a0 : Tags I} {d : Decorated} {x y : Term} (h : Silent x y)
    (r : TransportResult C q wf sys a0 d x) : TransportResult C q wf sys a0 d y := by
  obtain ⟨v,e,hv,hr⟩:=r
  exact ⟨v,silentCancel h e hv,hv,hr⟩

variable {a0 : Tags I} {source target : sys.Occ} (B : TransportBasis wf sys a0 source target)

include e B

theorem extendMapsRep (a : Tags I) (ha0 : ClassLe a a0) (tag low : Term) (htag : NumRep a.val tag)
    (hlow : LowerTableRep wf sys a low) (b : Tags I) (hb : ClassLe b a) (k : Term) (hk : NumRep b.val k) :
    MutualMapRep wf sys b (.app (rawExtendMapsAt PL L PL L (sys.package source) (sys.package target) tag low) k) := by
  obtain ⟨v,vr,vv,he⟩:=rawExtendMapsRun (sys.package source) (sys.package target) tag low k a.val b.val htag hk
  apply MutualMapRep.prefix wf sys he
  rcases hb with h|h
  · subst b
    simp only [ite_true]
    exact mutualMapsRep wf sys a source target
      (fun b h=>B.sourceLower b (classLeLower e h ha0)) (fun b h=>B.targetLower b (classLeLower e h ha0)) B.ns B.nt low hlow
      (fun b h=>B.es b (classLeLower e h ha0)) (fun b h=>B.et b (classLeLower e h ha0))
      (fun b h=>B.vs b (classLeLower e h ha0)) (fun b h=>B.vt b (classLeLower e h ha0))
      (B.fs a ha0) (B.ft a ha0)
  · have ne : a.val≠b.val := fun hh=>wf.irrefl.irrefl _ (Subtype.ext hh ▸ h)
    rw [ite_eq_right ne]
    exact hlow b h v (B.labels b ▸ vr)

theorem transportLeafRep (a : Nat) (k : Term) (hk : NumRep a k) :
    TransportResult C q wf sys a0 (.leaf a) (.app (rawTransportLeaf PL L PL L (sys.package source) (sys.package target)) k) := by
  obtain ⟨v,e',hv⟩:=hk
  refine ⟨_,rawTransportLeafRun _ _ _ _ e' hv.1,.lam _ _,?_⟩
  intro b hd hb0 c hc k hk
  have be : b.val=a := hd.tag.symm
  have vr : NumRep b.val v:=be.symm ▸ ⟨v,.refl _,hv⟩
  apply extendMapsRep e wf sys B b hb0 _ _ vr _ c hc k hk
  intro j hj u hu
  cases hd with
  | leaf bi hvalid hkind=>
    have eq:=C.zeroExact b.val hvalid hkind
    change I.before j.val b.val=true at hj
    rw [eq] at hj
    rcases C.min j.val j.property with h|h
    · rw [h] at hj; exact False.elim (tagIrrefl e C.bottomValid hj)
    · exact False.elim (tagAsymm e C.bottomValid j.property h hj)

include S

theorem transportSuccRep (a : Nat) (d : Decorated) (k r : Term) (hk : NumRep a k)
    (hr : TransportResult C q wf sys a0 d r) :
    TransportResult C q wf sys a0 (.succ a d) (.app (.app (rawTransportSucc PL L PL L (sys.package source) (sys.package target)) k) r) := by
  obtain ⟨v,ke,hv⟩:=hk
  obtain ⟨w,we,wv,wr⟩:=hr
  refine ⟨_,rawTransportSuccRun _ _ _ _ _ _ ke hv.1 we wv,.lam _ _,?_⟩
  intro b hd hb0 c hc k hk
  have be : b.val=a := hd.tag.symm
  have vr : NumRep b.val v:=be.symm ▸ ⟨v,.refl _,hv⟩
  apply extendMapsRep e wf sys B b hb0 _ _ vr _ c hc k hk
  intro j hj u hu
  cases hd with
  | succ bi μ d hi h hc'=>
    let lower : Tags I := ⟨μ,hc'.valid⟩
    have hl : beforeTag lower b := (C.succValid b.val μ hi h).2
    have hj' : ClassLe j lower:= classLeOf (S.cover b.val μ hi h j.val j.property hj)
    exact wr lower hc' (classLeTrans e (.inr hl) hb0) j hj' u ((B.labels j) ▸ hu)

omit S
include hq

theorem transportLimitRep (a : Nat) (cover : Nat→Nat) (d : Nat→Decorated) (k c f : Term) (hk : NumRep a k)
    (hc : ∀ n u,NumRep n u→NumRep (cover n) (.app c u))
    (hf : ∀ n u,NumRep n u→TransportResult C q wf sys a0 (d n) (.app f u)) :
    TransportResult C q wf sys a0 (.limit a cover d)
      (.app (.app (.app (rawTransportLimit PL L PL L (sys.package source) (sys.package target)) k) c) f) := by
  obtain ⟨v,ke,hv⟩:=hk
  obtain ⟨cv,ce,cvv,cr⟩:=maskRepValue hc
  obtain ⟨w,we,wv,_⟩:=hf 0 (numeral 0) (canonicalNumRep 0)
  obtain ⟨A,b,u,fe,ue,uv,be⟩:=silentAppToValue we wv _ _ rfl
  let fv : Term := .lam A b
  have fvv : Value fv:=.lam _ _
  have fr : ∀ n u,NumRep n u→TransportResult C q wf sys a0 (d n) (.app fv u) := by
    intro n u hu; exact transportResultAfter C q wf sys (silentAppL fe u) (hf n u hu)
  refine ⟨_,rawTransportLimitRun _ _ _ _ _ _ _ _ ke hv.1 ce cvv fe fvv,.lam _ _,?_⟩
  intro b hd hb0 j hj k hk
  have btag : b.val=a := hd.tag.symm
  have vr : NumRep b.val v:=btag.symm ▸ ⟨v,.refl _,hv⟩
  apply extendMapsRep e wf sys B b hb0 _ _ vr _ j hj k hk
  intro l hl x hx
  obtain ⟨u,ue,uv⟩:=hx
  refine MutualMapRep.prefix wf sys (silentTrans (silentAppR ue (.lam _ _)) (rawTransportLowApply cv fv u uv.1)) ?_
  cases hd with
  | limit i f ds hi h hc'=>
    let n:=q b.val l.val
    let lower:Tags I:=⟨f n,(hc' n).valid⟩
    have hlt:beforeTag lower b:=(C.limitValid b.val f hi h n).2
    have hbelow:ClassLe l lower:=.inr (hq b.val f hi h l.val l.property hl)
    have un : NumRep l.val u:=by rw [←B.labels l]; exact ⟨u,.refl _,uv⟩
    exact transportResultRead C q wf sys (fr n (.app cv u) (cr l.val u un)) lower (hc' n) (classLeTrans e (.inr hlt) hb0) l hbelow u un

include S

noncomputable def transportAnswer : JAnswer g (MapTable L L) where
  kind:=mapTableG (LG _ _) (LG _ _)
  leaf:=rawTransportLeaf PL L PL L (sys.package source) (sys.package target)
  succ:=rawTransportSucc PL L PL L (sys.package source) (sys.package target)
  limit:=rawTransportLimit PL L PL L (sys.package source) (sys.package target)
  leafValue:=.lam _ _
  succValue:=.lam _ _
  limitValue:=.lam _ _
  rep:=TransportResult C q wf sys a0
  closePrefix:=transportResultPrefix C q wf sys
  leafLaw a k:=transportLeafRep C e q wf sys B a k
  succLaw a d k r:=transportSuccRep C e S q wf sys B a d k r
  limitLaw a cover children k c f:=transportLimitRep C e q hq wf sys B a cover children k c f

/-- Actual selected transport-table execution. The mutual maps at a
root use only previously folded strictly lower maps, even at a limit
where the supplied cover chooses the numerical child. -/
theorem transportTableSelected (d : Decorated) (tree : Term) (r : JRep g d tree) :
    TransportResult C q wf sys a0 d (rawTransportTable PL L PL L tree (sys.package source) (sys.package target)) :=
  r.fold (transportAnswer C e S q hq wf sys B)

#print axioms transportTableSelected
end NativeLongAsk.IterativeCollapseTerms.Abstract
