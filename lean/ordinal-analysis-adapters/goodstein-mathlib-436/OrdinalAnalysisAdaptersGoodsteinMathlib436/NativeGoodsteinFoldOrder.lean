import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeCNFRepeat

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open BeeperPA.Ordinal.Coding.Model
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def prefixM (b n k:M):=foldDigitM k b n (tableM readoutStep b n)

theorem prefixZero (b n:M):prefixM b n Z=Z:=foldDigitZero _ _ _
theorem prefixSucc (b n k:M)(large:O<ₚb):
    prefixM b n (S k)=repeatM (digitM b n k) (readoutM b k) (prefixM b n k):=by
  by_cases lt:k<ₚn
  · exact readoutFoldTerm _ _ _ lt
  · have le:n≤ₚk:=(leOrLt n k).resolve_right lt
    unfold prefixM
    rw [foldDigitSucc,digitZeroBeyond _ _ _ large le,repeatZero,repeatZero]

theorem prefixStable (b n k:M)(large:O<ₚb)(le:n≤ₚk):prefixM b n k=readoutM b n:=by
  refine Model.induction (fun i=>n≤ₚi→prefixM b n i=readoutM b n)
    (by unfold prefixM foldDigitM tableM readoutM LEq;pra_matrix) ?_ ?_ k le
  · intro h
    have e:n=Z:=by unfold LEq at h;rw [subZ] at h;exact h
    rw [e,readoutEqModel];rfl
  · intro i ih hi
    rcases leOrLt n i with l|g
    · rw [prefixSucc _ _ _ large,digitZeroBeyond _ _ _ large l,repeatZero,ih l]
    · have e:n=S i:=by
        rcases ltOrEq hi with lt|eq
        · exact False.elim (notLT _ (leTrans lt g))
        · exact eq
      rw [←e,readoutEqModel];rfl

theorem prefixHeadBelow (b n k e:M)(large:O<ₚb)
    (h:∀ j:M,j<ₚk→lessM (readoutM b j) e=O):HeadBelow e (prefixM b n k):=by
  have all:∀ i:M,i≤ₚ k→HeadBelow e (prefixM b n i):=by
    intro i
    refine Model.induction (fun i=>i≤ₚk→HeadBelow e (prefixM b n i))
      (by unfold HeadBelow prefixM foldDigitM tableM lessM LEq;pra_matrix) ?_ ?_ i
    · intro _;rw [prefixZero];exact Or.inl rfl
    · intro j ih bound
      have l:j≤ₚk:=leTrans (leStep _) bound
      rw [prefixSucc _ _ _ large]
      by_cases nz:digitM b n j=Z
      · rw [nz,repeatZero];exact ih l
      · exact Or.inr ((repeatHead _ _ _ nz).symm ▸ h j bound)
  exact all k (leR _)

theorem remainderPowerStep (b n e:M)(bn:b≠Z):
    remM n (powerM (S e) b)=
      timesM (digitM b n e) (powerM e b)⊕ₚremM n (powerM e b):=by
  let d:=powerM e b
  let q:=quotM n (powerM (S e) b)
  let r:=remM n d
  let c:=digitM b n e
  have dn:d≠Z:=powerPositive b e bn
  have rlt:r<ₚd:=remBound n d dn
  have clt:c<ₚb:=digitBound b n e bn
  have hp:powerM (S e) b=timesM d b:=powerSucc _ _
  have nz:powerM (S e) b≠Z:=powerPositive b _ bn
  have rb:timesM c d⊕ₚr<ₚpowerM (S e) b:=by
    rw [hp,mulMComm d b]
    have h:S (timesM c d⊕ₚr)≤ₚtimesM (S c) d:=by
      rw [timesMSucc,←addS];exact leAddLeft _ rlt
    exact leTrans h (mulMLe _ _ _ clt)
  have eq:timesM q (powerM (S e) b)⊕ₚ(timesM c d⊕ₚr)=n:=by
    rw [hp,mulMComm d b,←mulMAssoc,←addAssoc,←mulMAddLeft]
    rw [←digitStep b n e bn]
    exact quotRem n d
  exact remainderUnique n _ q _ nz rb eq

theorem prefixLess (b n m k:M)(large:O<ₚb)
    (h:∀ i:M,i<ₚk→∀ j:M,j<ₚi→lessM (readoutM b j) (readoutM b i)=O) :
    lessM (prefixM b n k) (prefixM b m k)=O ↔
       remM n (powerM k b)<ₚremM m (powerM k b):=by
  have bn:b≠Z:=fun z=>noSuccZ _ (z ▸ large)
  have all:∀ i:M,i≤ₚk→
      ((lessM (prefixM b n i) (prefixM b m i)=O →
        remM n (powerM i b)<ₚremM m (powerM i b)) ∧
        (remM n (powerM i b)<ₚremM m (powerM i b) → lessM (prefixM b n i) (prefixM b m i)=O)):=by
    intro i
    refine Model.induction (fun i=>i≤ₚk→((lessM (prefixM b n i) (prefixM b m i)=O →
        remM n (powerM i b)<ₚremM m (powerM i b)) ∧
        (remM n (powerM i b)<ₚremM m (powerM i b) → lessM (prefixM b n i) (prefixM b m i)=O)))
      (by unfold prefixM foldDigitM tableM lessM powerM remM LTh LEq;pra_matrix) ?_ ?_ i
    · intro _
      rw [prefixZero,prefixZero,lessZeroRight,powerZero]
      have rz (x:M):remM x O=Z:=by
        apply remainderUnique x O x Z (Equations.nz _) (leR _)
        rw [mulMOneRight,addZ]
      rw [rz,rz]
      exact ⟨fun h=>False.elim (Equations.nz _ h.symm),fun h=>False.elim (notLT _ h)⟩
    · intro i ih bound
      have le:i≤ₚk:=leTrans (leStep _) bound
      have hn:=prefixHeadBelow b n i (readoutM b i) large (h i bound)
      have hm:=prefixHeadBelow b m i (readoutM b i) large (h i bound)
      rw [prefixSucc _ _ _ large,prefixSucc _ _ _ large,remainderPowerStep _ _ _ bn,remainderPowerStep _ _ _ bn]
      let x:=digitM b n i;let y:=digitM b m i
      let p:=powerM i b;let r:=remM n p;let s:=remM m p
      have pn:p≠Z:=powerPositive b i bn
      have rb:r<ₚp:=remBound _ _ pn
      have sb:s<ₚp:=remBound _ _ pn
      have sep (a b u v:M)(lt:a<ₚb)(hu:u<ₚp):timesM a p⊕ₚu<ₚtimesM b p⊕ₚv:=by
        have bnd:S (timesM a p⊕ₚu)≤ₚtimesM (S a) p:=by
          rw [timesMSucc,←addS];exact leAddLeft _ hu
        exact leTrans (leTrans bnd (mulMLe _ _ _ lt)) (leParts _ _)
      change (lessM (repeatM x (readoutM b i) (prefixM b n i)) (repeatM y (readoutM b i) (prefixM b m i))=O → timesM x p⊕ₚr<ₚtimesM y p⊕ₚs) ∧
        (timesM x p⊕ₚr<ₚtimesM y p⊕ₚs → lessM (repeatM x (readoutM b i) (prefixM b n i)) (repeatM y (readoutM b i) (prefixM b m i))=O)
      rcases leOrLt x y with l|g
      · rcases ltOrEq l with lt|eq
        · exact ⟨fun _=>sep x y r s lt rb,fun _=>repeatLessCount _ _ _ _ _ lt hn⟩
        · rw [eq,repeatLessSame]
          constructor
          · intro ll
            have l:=(ih le).1 ll
            exact (show S (timesM y p⊕ₚr)≤ₚtimesM y p⊕ₚs from by rw [←addS];exact leAddLeft _ l)
          · intro l
            rcases leOrLt s r with sr|rs
            · have bad:=leTrans l (leAddLeft (timesM y p) sr)
              exact False.elim (notLT _ bad)
            · exact (ih le).2 rs
      · have rev:=repeatLessCount y x (readoutM b i) (prefixM b m i) (prefixM b n i) g hm
        have revNum:=sep y x s r g sb
        constructor
        · intro bad
          have self:=lessTrans _ _ _ bad rev
          rw [lessIrreflexive] at self
          exact False.elim (Equations.nz _ self.symm)
        · intro bad
          exact False.elim (notLT _ (leTrans bad (leTrans (leStep _) revNum)))
  exact ⟨(all k (leR _)).1,(all k (leR _)).2⟩

#print axioms prefixStable
#print axioms prefixHeadBelow
#print axioms prefixLess
end OrdinalProperties.Goodstein.Model
