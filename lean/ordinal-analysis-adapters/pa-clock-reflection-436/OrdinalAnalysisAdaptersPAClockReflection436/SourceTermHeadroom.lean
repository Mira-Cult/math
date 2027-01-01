import OrdinalAnalysisAdaptersPAClockReflection436.SourceLinearReserve
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA
open PALogic.Spec.PA.Signed.Preproof (power3 power3Zero power3Succ power3Growth power3Mono)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

theorem squareLinearPower (x:M)(hx:lit 2≤ₚx):timesM x (S x)≤ₚpower3 x:=by
  have hs:∀n:M,timesM (lit 2⊕ₚn) (S (lit 2⊕ₚn))≤ₚpower3 (lit 2⊕ₚn):=by
    apply Model.induction (fun n:M=>timesM (lit 2⊕ₚn) (S (lit 2⊕ₚn))≤ₚpower3 (lit 2⊕ₚn)) (by unfold timesM power3 LEq;pra_matrix)
    · rw [addZ]
      have a:timesM (lit 2:M) (S (lit 2))=lit 6:=by
        change timesM (lit 2:M) (S (S (S Z)))=_
        repeat rw [timesMSuccRight]
        rw [timesMZeroRight]
        simp only [lit,addS,addZ]
      have b:power3 (lit 2:M)=lit 9:=by
        change power3 (S (S Z))=_
        repeat rw [power3Succ]
        rw [power3Zero]
        simp only [O,addS,addZ]
        try rfl
      rw [a,b]
      exact leTrans (leStep _) (leTrans (leStep _) (leStep _))
    · intro n ih
      rw [addS,power3Succ]
      let v:=lit 2⊕ₚn
      have twoLe:lit 2≤ₚv:=leParts _ _
      have h:S (S v)≤ₚv⊕ₚv:=by
        have h' := leAddLeft v twoLe
        change v⊕ₚS (S Z)≤ₚv⊕ₚv at h'
        rwa [addS,addS,addZ] at h'
      have p:timesM (S v) (S (S v))≤ₚtimesM (S v) (v⊕ₚv):=by
        rw [mulMComm (S v),mulMComm (S v) (v⊕ₚv)]
        exact mulMLe _ _ _ h
      rw [mulMAddRight,mulMComm (S v) v] at p
      exact leTrans p (leTrans (leTrans (leAddRight ih _) (leAddLeft _ ih)) (leParts _ _))
  exact invSub _ _ hx ▸ hs (x⊖ₚlit 2)

theorem logTermHeadroom (B k c v:M)(hb:lit 4≤ₚB)(ready:markerReserve B k≤ₚc)
    (bound:v≤ₚpower3 (timesM B (S (timesM B (S k))))):
    v≤ₚc:=by
  let x:=timesM B (S k)
  have le:B≤ₚx:=by
    have p:=mulMLe O (S k) B (leSucc (leZ k))
    rw [mulMOneLeft,mulMComm (S k) B] at p
    exact p
  have x2:lit 2≤ₚx:=leTrans (leTrans (leStep _) (leStep _)) (leTrans hb le)
  have p:timesM B (S x)≤ₚpower3 x:=leTrans (mulMLe _ _ _ le) (squareLinearPower _ x2)
  exact leTrans bound (leTrans (power3Mono _ _ p)
    (leTrans (power3Mono _ _ (leTrans (leParts _ B) (leStep _))) ready))

/-- With a logarithmic bound on the variable values, the polynomial
growth of any fixed original arithmetic term is paid by a linear
increase of that exponent. The model variables themselves may be
nonstandard. -/
theorem termLogBound (t:Term)(e x:M)(env:∀i∈t.vars,val (.var i) e≤ₚpower3 x):
    val t e≤ₚpower3 (timesM (lit (termWeight t)) (S x)):=by
  induction t with
  |var i=>
    change val (.var i) e≤ₚpower3 (timesM (O:M) (S x))
    rw [mulMOneLeft]
    exact leTrans (env i (by simp [Term.vars])) (power3Mono _ _ (leStep _))
  |zero=>rw [valZero];exact leZ _
  |succ t ih=>
    have h:=ih (by simpa [Term.vars] using env)
    change val (.succ t) e≤ₚpower3 (timesM (lit (termWeight t+1)) (S x))
    rw [valSucc]
    change S (val t e)≤ₚpower3 (timesM (S (lit (termWeight t))) (S x))
    rw [timesMSucc]
    have le:S (timesM (lit (termWeight t)) (S x))≤ₚtimesM (lit (termWeight t)) (S x)⊕ₚS x:=by rw [addS];exact leSucc (leParts _ _)
    exact leTrans (leSucc h) (leTrans (nextPowBound _) (power3Mono _ _ le))
  |add t u ih jh=>
    have h:=ih (fun i hi=>env i (by simp [Term.vars,hi]))
    have j:=jh (fun i hi=>env i (by simp [Term.vars,hi]))
    have litAdd (a b:Nat):(lit (a+b):M)=lit a⊕ₚlit b:=by
      induction b with
      |zero=>rw [Nat.add_zero];change lit a=lit a⊕ₚZ;rw [addZ]
      |succ b ih=>change S (lit (a+b))=lit a⊕ₚS (lit b);rw [addS,ih]
    change val (.add t u) e≤ₚpower3 (timesM (lit (termWeight t+termWeight u+1)) (S x))
    rw [valAdd]
    change val t e⊕ₚval u e≤ₚpower3 (timesM (S (lit (termWeight t+termWeight u))) (S x))
    rw [timesMSucc,litAdd,mulMAddLeft]
    have le:S (timesM (lit (termWeight t)) (S x)⊕ₚtimesM (lit (termWeight u)) (S x))≤ₚ
      (timesM (lit (termWeight t)) (S x)⊕ₚtimesM (lit (termWeight u)) (S x))⊕ₚS x:=by rw [addS];exact leSucc (leParts _ _)
    exact leTrans (leTrans (leAddRight h _) (leAddLeft _ j)) (leTrans (doublePowBound _ _) (power3Mono _ _ le))
  |mul t u ih jh=>
    have h:=ih (fun i hi=>env i (by simp [Term.vars,hi]))
    have j:=jh (fun i hi=>env i (by simp [Term.vars,hi]))
    have litAdd (a b:Nat):(lit (a+b):M)=lit a⊕ₚlit b:=by
      induction b with
      |zero=>rw [Nat.add_zero];change lit a=lit a⊕ₚZ;rw [addZ]
      |succ b ih=>change S (lit (a+b))=lit a⊕ₚS (lit b);rw [addS,ih]
    change val (.mul t u) e≤ₚpower3 (timesM (lit (termWeight t+termWeight u+1)) (S x))
    rw [valMul]
    change timesM (val t e) (val u e)≤ₚpower3 (timesM (S (lit (termWeight t+termWeight u))) (S x))
    rw [timesMSucc,litAdd,mulMAddLeft]
    have m:timesM (val t e) (val u e)≤ₚtimesM
      (power3 (timesM (lit (termWeight t)) (S x))) (power3 (timesM (lit (termWeight u)) (S x))) := by
      apply leTrans (mulMLe _ _ _ h)
      rw [mulMComm _ (val u e),mulMComm _ (power3 (timesM (lit (termWeight u)) (S x)))]
      exact mulMLe _ _ _ j
    rw [←pow3Mul] at m
    exact leTrans m (power3Mono _ _ (leParts _ _))
#print axioms squareLinearPower
#print axioms logTermHeadroom
#print axioms termLogBound
end PALogic.Spec.PA.Signed.FalsePlan
