import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedRepresentation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedRecordFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNumeralTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (cn cnTerm MaskRep)

/-- The actual selected query shape of a decorated tree. Each edge is
one real numerical reply, with only a finite private prefix before it.
Successor nodes ask once, ignoring the reply; limits select exactly
the supplied numerical child. -/
inductive DDialogue : Decorated → Term → Prop
  | zero {a : Nat} {t v : Term} : Silent t v → Value v → DDialogue (.leaf a) t
  | succ {a : Nat} {d : Decorated} {t f : Term} :
      Silent t (.ask f) → Value f →
      (∀ n, DDialogue d (.app f (numeral n))) → DDialogue (.succ a d) t
  | limit {a : Nat} {q : Nat→Nat} {ds : Nat→Decorated} {t f : Term} :
      Silent t (.ask f) → Value f →
      (∀ n, DDialogue (ds n) (.app f (numeral n))) → DDialogue (.limit a q ds) t

theorem DDialogue.prefix {d : Decorated} {t u : Term} (e : Silent t u) (r : DDialogue d u) : DDialogue d t := by
  cases r with
  | zero h v=>exact .zero (silentTrans e h) v
  | succ h v hchild=>exact .succ (silentTrans e h) v hchild
  | limit h v hchild=>exact .limit (silentTrans e h) v hchild

def DialogueThunk : Ty := .arr CN CN

theorem dialogueThunkG (g : Nat) : Graded g [] DialogueThunk .star := .arr (cnGraded _ _) (cnGraded _ _)

/-- The fold result itself is a value after private evaluation, and
forcing it on any represented zero runs the entire actual dialogue. -/
def DThunkRep (d : Decorated) (t : Term) : Prop :=
  ∃ v, Silent t v ∧ Value v ∧ ∀ k, NumRep 0 k → DDialogue d (.app v k)

theorem DThunkRep.prefix {d : Decorated} {t u : Term} (e : Silent t u) (r : DThunkRep d u) : DThunkRep d t := by
  obtain ⟨v,h,hv,p⟩:=r
  exact ⟨v,silentTrans e h,hv,p⟩

theorem DThunkRep.after {d : Decorated} {t u : Term} (e : Silent t u) (r : DThunkRep d t) : DThunkRep d u := by
  obtain ⟨v,h,hv,p⟩:=r
  exact ⟨v,silentCancel e h hv,hv,p⟩

theorem DThunkRep.force {d : Decorated} {t k : Term} (r : DThunkRep d t) (hk : NumRep 0 k) : DDialogue d (.app t k) := by
  obtain ⟨v,h,hv,p⟩:=r
  exact (p k hk).prefix (silentAppL h k)

def readLeaf : Term := .lam CN (.lam CN (numeral 0))
def readSucc : Term := .lam CN (.lam DialogueThunk (.lam CN (.ask (.lam CN (.app (.var 2) (numeral 0))))))
def readLimit : Term := .lam CN (.lam (.arr CN CN) (.lam (.arr CN DialogueThunk)
  (.lam CN (.ask (.lam CN (.app (.app (.var 2) (.var 0)) (numeral 0)))))))

theorem readLeafTyped (g : Nat) : GTyped g [] [] readLeaf (.arr CN DialogueThunk) := by
  unfold readLeaf
  refine .lam (cnGraded _ _) (.lam (cnGraded _ _) ?_)
  rw [←cnTerm (g:=g) (Δ:=[]) (Γ:=[CN,CN])]
  exact (cn 0).typed

theorem readSuccTyped (g : Nat) : GTyped g [] [] readSucc (arrows [CN,DialogueThunk] DialogueThunk) := by
  unfold readSucc
  refine .lam (cnGraded _ _) (.lam (dialogueThunkG g) (.lam (cnGraded _ _) (.ask (.lam (cnGraded _ _) (.app (.var rfl (dialogueThunkG g)) ?_)))))
  rw [←cnTerm (g:=g) (Δ:=[]) (Γ:=[CN,CN,DialogueThunk,CN])]
  exact (cn 0).typed

theorem readLimitTyped (g : Nat) : GTyped g [] [] readLimit (arrows [CN,.arr CN CN,.arr CN DialogueThunk] DialogueThunk) := by
  unfold readLimit
  refine .lam (cnGraded _ _) (.lam (.arr (cnGraded _ _) (cnGraded _ _))
    (.lam (.arr (cnGraded _ _) (dialogueThunkG g)) (.lam (cnGraded _ _) (.ask (.lam (cnGraded _ _)
      (.app (.app (.var rfl (.arr (cnGraded _ _) (dialogueThunkG g))) (.var rfl (cnGraded _ _))) ?_))))))
  rw [←cnTerm (g:=g) (Δ:=[]) (Γ:=[CN,CN,.arr CN DialogueThunk,.arr CN CN,CN])]
  exact (cn 0).typed

theorem readLeafLaw (a : Nat) (k : Term) (hk : NumRep a k) : DThunkRep (.leaf a) (.app readLeaf k) := by
  obtain ⟨v,ev,hv⟩:=hk
  have h := silentTrans (silentAppR ev (.lam CN _)) (silentBeta CN (.lam CN (numeral 0)) hv.1)
  have e : (Term.lam CN (numeral 0)).plug v = .lam CN (numeral 0) := by
    unfold Term.plug
    simp only [Term.sub,canonicalNumeralSub]
  rw [e] at h
  refine ⟨_,h,.lam _ _,?_⟩
  intro k hk
  obtain ⟨w,ew,hw⟩:=hk
  have h := silentTrans (silentAppR ew (.lam CN _)) (silentBeta CN (numeral 0) hw.1)
  have e : (numeral 0).plug w=numeral 0 := canonicalNumeralSub _ _
  rw [e] at h
  exact .zero h (canonicalNumValue 0).1

/-- Forcing a thunk after its dummy Church-numeral input has evaluated. -/
theorem forceSuccThunk (d : Decorated) (v : Term) (rv : ∀ k,NumRep 0 k→DDialogue d (.app v k))
    (k : Term) (hk : NumRep 0 k) (a : Nat) :
    DDialogue (.succ a d) (.app (.lam CN (.ask (.lam CN (.app (v.ren (·+2)) (numeral 0))))) k) := by
  obtain ⟨w,ew,hw⟩:=hk
  refine DDialogue.prefix (silentAppR ew (.lam _ _)) ?_
  have h := silentBeta CN (.ask (.lam CN (.app (v.ren (·+2)) (numeral 0)))) hw.1
  have e : (Term.ask (.lam CN (.app (v.ren (·+2)) (numeral 0)))).plug w =
    .ask (.lam CN (.app (v.ren (·+1)) (numeral 0))) := by
    unfold Term.plug
    simp only [Term.sub,termSubRen,canonicalNumeralSub,Term.upSub]
    have hren (t : Term) : t.ren (·+1)=t.sub (fun i=>.var (i+1)) := by rw [←termSubRen,termSubId]
    rw [hren]
    rfl
  rw [e] at h
  refine .succ h (.lam _ _) ?_
  intro n
  have e := silentBeta CN (.app (v.ren (·+1)) (numeral 0)) (canonicalNumValue n).1
  unfold Term.plug at e
  simp only [Term.sub,termSubRen,termSubId,canonicalNumeralSub] at e
  exact (rv _ (canonicalNumRep 0)).prefix e

theorem readSuccLaw (a : Nat) (d : Decorated) (k r : Term) (hk : NumRep a k) (hr : DThunkRep d r) :
    DThunkRep (.succ a d) (.app (.app readSucc k) r) := by
  obtain ⟨w,ew,hw⟩:=hk
  obtain ⟨v,ev,hv,rv⟩:=hr
  have h:=telescopePending [CN,DialogueThunk] [k,r] [w,v]
    (.lam CN (.ask (.lam CN (.app (.var 2) (numeral 0)))) ) rfl (.cons ew hw.1 (.cons ev hv .nil))
  unfold readSucc
  refine ⟨.lam CN (.ask (.lam CN (.app (v.ren (·+2)) (numeral 0)))),?_,.lam _ _,?_⟩
  · have e : env [w,v].reverse 0=v:=rfl
    simpa only [apps,lams,Term.sub,Term.upSub,canonicalNumeralSub,termRen_comp,e] using h
  · intro u hu; exact forceSuccThunk d v rv u hu a

def limitAsk (f : Term) : Term :=
  .ask (.lam CN (.app (.app (f.ren (·+2)) (.var 0)) (numeral 0)))
def limitThunk (f : Term) : Term := .lam CN (limitAsk f)

theorem forceLimitThunk (a : Nat) (q : Nat→Nat) (ds : Nat→Decorated) (f : Term)
    (rf : ∀ n k,NumRep n k→DThunkRep (ds n) (.app f k))
    (k : Term) (hk : NumRep 0 k) :
    DDialogue (.limit a q ds) (.app (limitThunk f) k) := by
  obtain ⟨w,ew,hw⟩:=hk
  refine DDialogue.prefix (silentAppR ew (.lam _ _)) ?_
  have h:=silentBeta CN (limitAsk f) hw.1
  have e : (limitAsk f).plug w =
    .ask (.lam CN (.app (.app (f.ren (·+1)) (.var 0)) (numeral 0))) := by
    unfold limitAsk Term.plug
    simp only [Term.sub,termSubRen,canonicalNumeralSub,Term.upSub]
    have hren (t : Term) : t.ren (·+1)=t.sub (fun i=>.var (i+1)) := by rw [←termSubRen,termSubId]
    rw [hren]
    rfl
  rw [e] at h
  refine .limit h (.lam _ _) ?_
  intro n
  have he:=silentBeta CN (.app (.app (f.ren (·+1)) (.var 0)) (numeral 0)) (canonicalNumValue n).1
  unfold Term.plug at he
  simp only [Term.sub,termSubRen,termSubId,canonicalNumeralSub] at he
  exact ((rf n _ (canonicalNumRep n)).force (canonicalNumRep 0)).prefix he

theorem readLimitLaw (a : Nat) (q : Nat→Nat) (ds : Nat→Decorated) (k c f : Term)
    (hk : NumRep a k) (hc : ∀ n u,NumRep n u→NumRep (q n) (.app c u))
    (hf : ∀ n u,NumRep n u→DThunkRep (ds n) (.app f u)) :
    DThunkRep (.limit a q ds) (.app (.app (.app readLimit k) c) f) := by
  obtain ⟨w,ew,hw⟩:=hk
  obtain ⟨cv,ec,hcv,cr⟩:=maskRepValue hc
  obtain ⟨u,eu,vu,ru⟩:=hf 0 _ (canonicalNumRep 0)
  obtain ⟨A,b,x,ef,ex,vx,er⟩:=silentAppToValue eu vu _ _ rfl
  let fv:=Term.lam A b
  have fr : ∀ n k,NumRep n k→DThunkRep (ds n) (.app fv k):=
    fun n k hk=>(hf n k hk).after (silentAppL ef k)
  have h:=telescopePending [CN,.arr CN CN,.arr CN DialogueThunk] [k,c,f] [w,cv,fv]
    (.lam CN (.ask (.lam CN (.app (.app (.var 2) (.var 0)) (numeral 0)))) ) rfl
    (.cons ew hw.1 (.cons ec hcv (.cons ef (.lam _ _) .nil)))
  unfold readLimit
  refine ⟨limitThunk fv,?_,.lam _ _,?_⟩
  · have e : env [w,cv,fv].reverse 0=fv:=rfl
    simpa only [apps,lams,Term.sub,Term.upSub,canonicalNumeralSub,termRen_comp,e,limitThunk,limitAsk] using h
  · intro k hk; exact forceLimitThunk a q ds fv fr k hk

def dialogueAnswer (g : Nat) : JAnswer g DialogueThunk where
  kind:=dialogueThunkG g
  leaf:=readLeaf
  succ:=readSucc
  limit:=readLimit
  leafValue:=.lam _ _
  succValue:=.lam _ _
  limitValue:=.lam _ _
  rep:=DThunkRep
  closePrefix:=DThunkRep.prefix
  leafLaw:=readLeafLaw
  succLaw:=readSuccLaw
  limitLaw:=readLimitLaw

def readDecorated (g : Nat) (t : Term) : Term :=
  .app ((dialogueAnswer g).run t) (numeral 0)

theorem readDecoratedRep {g : Nat} {d : Decorated} {t : Term} (r : JRep g d t) :
    DDialogue d (readDecorated g t) :=
  (r.fold (dialogueAnswer g)).force (canonicalNumRep 0)

#print axioms readDecoratedRep
end NativeLongAsk.IterativeCollapseTerms
