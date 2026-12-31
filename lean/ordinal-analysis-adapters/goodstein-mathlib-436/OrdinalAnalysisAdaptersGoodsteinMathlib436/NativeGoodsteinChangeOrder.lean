import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinReadoutOrder

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def changePrefix (b c n k:M):=sumM k (pairN b c) n (tableM changeStep (pairN b c) n)

theorem changePrefixZero (b c n:M):changePrefix b c n Z=Z:=sumZero _ _ _
theorem changePrefixSucc (b c n k:M)(large:O<ₚb):
    changePrefix b c n (S k)=changePrefix b c n k⊕ₚ
      timesM (digitM b n k) (powerM (changeM k (pairN b c)) c):=by
  by_cases lt:k<ₚn
  · exact changeSumTerm _ _ _ _ lt
  · have le:n≤ₚk:=(leOrLt n k).resolve_right lt
    unfold changePrefix
    rw [sumSucc,digitZeroBeyond _ _ _ large le,timesMZero,timesMZero,addZ]

theorem changePrefixStable (b c n k:M)(large:O<ₚb)(le:n≤ₚk):
    changePrefix b c n k=changeM n (pairN b c):=by
  refine Model.induction (fun i=>n≤ₚi→changePrefix b c n i=changeM n (pairN b c))
    (by unfold changePrefix sumM tableM changeM LEq;pra_matrix) ?_ ?_ k le
  · intro h
    have e:n=Z:=by unfold LEq at h;rw [subZ] at h;exact h
    rw [e,changeEq];rfl
  · intro i ih hi
    rcases leOrLt n i with l|g
    · rw [changePrefixSucc _ _ _ _ large,digitZeroBeyond _ _ _ large l,timesMZero,addZ,ih l]
    · have e:n=S i:=by
        rcases ltOrEq hi with lt|eq
        · exact False.elim (notLT _ (leTrans lt g))
        · exact eq
      rw [←e,changeEq];rfl

theorem powerMono (b e f:M)(large:O<ₚb)(h:e≤ₚf):powerM e b≤ₚpowerM f b:=by
  have bn:b≠Z:=fun z=>noSuccZ _ (z ▸ large)
  refine Model.induction (fun i=>e≤ₚi→powerM e b≤ₚpowerM i b)
    (by unfold powerM LEq;pra_matrix) ?_ ?_ f h
  · intro z;unfold LEq at z;rw [subZ] at z;rw [z];exact leR _
  · intro i ih le
    rcases leOrLt e i with l|g
    · have q:=mulMLt O b (powerM i b) large (powerPositive b i bn)
      rw [mulMOneLeft,mulMComm b,powerSucc] at *
      exact leTrans (ih l) (leTrans (leStep _) q)
    · rcases ltOrEq le with lt|eq
      · exact False.elim (notLT _ (leTrans lt g))
      · rw [eq];exact leR _

theorem changePrefixBound (b c n k:M)(large:O<ₚb)(bc:b≤ₚc)
    (inc:∀ i:M,i≤ₚk→∀ j:M,j<ₚi→changeM j (pairN b c)<ₚchangeM i (pairN b c)):
    changePrefix b c n k<ₚpowerM (changeM k (pairN b c)) c:=by
  have cn:O<ₚc:=leTrans large bc
  have cne:c≠Z:=fun z=>noSuccZ _ (z ▸ cn)
  have bne:b≠Z:=fun z=>noSuccZ _ (z ▸ large)
  refine Model.induction (fun i=>i≤ₚk→changePrefix b c n i<ₚpowerM (changeM i (pairN b c)) c)
    (by unfold changePrefix sumM tableM changeM powerM LTh LEq;pra_matrix) ?_ ?_ k (leR _)
  · intro _
    rw [changePrefixZero]
    have nz:=powerPositive c (changeM Z (pairN b c)) cne
    rw [←pos nz];exact leSucc (leZ _)
  · intro i ih bound
    have low:=ih (leTrans (leStep _) bound)
    have expLe:=inc (S i) bound i (leR _)
    rw [changePrefixSucc _ _ _ _ large,addComm]
    let p:=powerM (changeM i (pairN b c)) c
    let a:=digitM b n i
    have dlt:a<ₚc:=leTrans (digitBound b n i bne) bc
    have h:S (timesM a p⊕ₚchangePrefix b c n i)≤ₚtimesM (S a) p:=by
      rw [timesMSucc,←addS];exact leAddLeft _ low
    exact leTrans (leTrans h (mulMLe _ _ _ dlt)) (by
      rw [mulMComm c p,←powerSucc]
      exact powerMono c _ _ cn expLe)

theorem changePrefixLess (b c n m k:M)(large:O<ₚb)(bc:b≤ₚc)
    (h:∀ i:M,i<ₚk→∀ j:M,j<ₚi→changeM j (pairN b c)<ₚchangeM i (pairN b c)):
    changePrefix b c n k<ₚchangePrefix b c m k ↔
       remM n (powerM k b)<ₚremM m (powerM k b):=by
  have bn:b≠Z:=fun z=>noSuccZ _ (z ▸ large)
  have all:∀ i:M,i≤ₚk→
      ((changePrefix b c n i<ₚchangePrefix b c m i →
        remM n (powerM i b)<ₚremM m (powerM i b)) ∧
       (remM n (powerM i b)<ₚremM m (powerM i b)→
        changePrefix b c n i<ₚchangePrefix b c m i)):=by
    intro i
    refine Model.induction (fun i=>i≤ₚk→
      ((changePrefix b c n i<ₚchangePrefix b c m i →
        remM n (powerM i b)<ₚremM m (powerM i b)) ∧
       (remM n (powerM i b)<ₚremM m (powerM i b)→
        changePrefix b c n i<ₚchangePrefix b c m i)))
      (by unfold changePrefix sumM tableM powerM remM LTh LEq;pra_matrix) ?_ ?_ i
    · intro _
      rw [changePrefixZero,changePrefixZero,powerZero]
      have rz(x:M):remM x O=Z:=by
        apply remainderUnique x O x Z (Equations.nz _) (leR _)
        rw [mulMOneRight,addZ]
      rw [rz,rz];exact ⟨id,id⟩
    · intro i ih bound
      have le:i≤ₚk:=leTrans (leStep _) bound
      have hn:=changePrefixBound b c n i large bc (fun j hj l hl=>h j (leTrans (leSucc hj) bound) l hl)
      have hm:=changePrefixBound b c m i large bc (fun j hj l hl=>h j (leTrans (leSucc hj) bound) l hl)
      rw [changePrefixSucc _ _ _ _ large,changePrefixSucc _ _ _ _ large,
        remainderPowerStep _ _ _ bn,remainderPowerStep _ _ _ bn]
      let x:=digitM b n i;let y:=digitM b m i
      let p:=powerM i b;let r:=remM n p;let s:=remM m p
      let q:=powerM (changeM i (pairN b c)) c
      let u:=changePrefix b c n i;let v:=changePrefix b c m i
      have pn:p≠Z:=powerPositive b i bn
      have rb:r<ₚp:=remBound _ _ pn
      have sb:s<ₚp:=remBound _ _ pn
      have sep (a b p u v:M)(lt:a<ₚb)(hu:u<ₚp):timesM a p⊕ₚu<ₚtimesM b p⊕ₚv:=by
        have bnd:S (timesM a p⊕ₚu)≤ₚtimesM (S a) p:=by
          rw [timesMSucc,←addS];exact leAddLeft _ hu
        exact leTrans (leTrans bnd (mulMLe _ _ _ lt)) (leParts _ _)
      have cancel (p r s:M):p⊕ₚr<ₚp⊕ₚs ↔ r<ₚs:=by
        constructor
        · intro l
          rcases leOrLt s r with sr|rs
          · exact False.elim (notLT _ (leTrans l (leAddLeft p sr)))
          · exact rs
        · intro l;change S (p⊕ₚr)≤ₚp⊕ₚs;rw [←addS];exact leAddLeft _ l
      rw [addComm u,addComm v]
      change (timesM x q⊕ₚu<ₚtimesM y q⊕ₚv → timesM x p⊕ₚr<ₚtimesM y p⊕ₚs)∧
        (timesM x p⊕ₚr<ₚtimesM y p⊕ₚs→timesM x q⊕ₚu<ₚtimesM y q⊕ₚv)
      rcases leOrLt x y with l|g
      · rcases ltOrEq l with lt|eq
        · exact ⟨fun _=>sep x y p r s lt rb,fun _=>sep x y q u v lt hn⟩
        · rw [eq,cancel,cancel];exact ih le
      · have rev:=sep y x q v u g hm
        have revNum:=sep y x p s r g sb
        exact ⟨fun bad=>False.elim (notLT _ (leTrans bad (leTrans (leStep _) rev))),
          fun bad=>False.elim (notLT _ (leTrans bad (leTrans (leStep _) revNum)))⟩
  exact ⟨(all k (leR _)).1,(all k (leR _)).2⟩

def changeCompareBelow : PR 2 :=
  let bc:=one second (.proj 1)
  let m:=one first (.proj 1)
  ltIf (two changeProgram (.proj 0) bc) (two changeProgram m bc) (constant 1) .zero

def changeMonotoneCheck : PR 2 :=
  two (every changeCompareBelow) (.proj 0) (pair (.proj 0) (.proj 1))

theorem changeMonotoneCheckIff (m bc:M):
    at2 changeMonotoneCheck m bc=O↔∀ j:M,j<ₚm→changeM j bc<ₚchangeM m bc:=by
  unfold changeMonotoneCheck at2
  rw [twoE,Equations.proj,pairE,Equations.proj,Equations.proj,everyIff]
  change (∀ i:M,i<ₚm→at2 changeCompareBelow i (pairN m bc)=O) ↔ _
  have iffAt (j:M):at2 changeCompareBelow j (pairN m bc)=O↔changeM j bc<ₚchangeM m bc:=by
    unfold at2 changeCompareBelow
    constructor
    · intro hh
      by_contra no
      let xs := push j (push (pairN m bc) Fin.elim0)
      let u : PR 2:=two changeProgram (.proj 0) (one second (.proj 1))
      let v : PR 2:=two changeProgram (one first (.proj 1)) (one second (.proj 1))
      have uv : eval u xs=changeM j bc:=by
        unfold u xs
        rw [twoE,oneE,Equations.proj,Equations.proj]
        change changeM j (G (pairN m bc))=_
        rw [sndPair]
      have vv : eval v xs=changeM m bc:=by
        unfold v xs
        rw [twoE,oneE,oneE,Equations.proj]
        change changeM (F (pairN m bc)) (G (pairN m bc))=_
        rw [fstPair,sndPair]
      have rev : eval v xs≤ₚeval u xs:=by
        rw [uv,vv]
        exact (leOrLt (changeM m bc) (changeM j bc)).resolve_right no
      have eq:=ltIfNo u v (constant 1) .zero xs rev
      change eval (ltIf u v (constant 1) .zero) xs=O at hh
      rw [eq,Equations.zero] at hh;exact Equations.nz _ hh.symm
    · intro hh
      rw [ltIfYes _ _ _ _ _ (by
        rw [twoE,twoE,oneE,oneE]
        simp only [Equations.proj]
        change changeM j (G (pairN m bc))<ₚchangeM (F (pairN m bc)) (G (pairN m bc))
        simpa only [fstPair,sndPair] using hh),constE];rfl
  exact ⟨fun h j hj=>(iffAt j).mp (h j hj),fun h j hj=>(iffAt j).mpr (h j hj)⟩

theorem changeIncreasing (b c n m:M)(large:O<ₚb)(bc:b≤ₚc)(lt:n<ₚm):
    changeM n (pairN b c)<ₚchangeM m (pairN b c):=by
  have all:∀ x:M,at2 changeMonotoneCheck x (pairN b c)=O:=by
    apply strongBool changeMonotoneCheck (pairN b c)
    intro x ih
    apply (changeMonotoneCheckIff x _).mpr
    intro j hj
    have hp:=changePrefixLess b c j x x large bc (fun k hk i hi=>
      (changeMonotoneCheckIff k _).mp (ih k hk) i hi)
    rw [changePrefixStable _ _ _ _ large (leTrans (leStep _) hj),changePrefixStable _ _ _ _ large (leR _)] at hp
    have xlt:x<ₚpowerM x b:=powerGrowth b x large
    have jlt:j<ₚpowerM x b:=leTrans hj (leTrans (leStep _) xlt)
    rw [remainderSmall _ _ jlt,remainderSmall _ _ xlt] at hp
    exact hp.mpr hj
  exact (changeMonotoneCheckIff m _).mp (all m) n lt

#print axioms changeIncreasing
end OrdinalProperties.Goodstein.Model
