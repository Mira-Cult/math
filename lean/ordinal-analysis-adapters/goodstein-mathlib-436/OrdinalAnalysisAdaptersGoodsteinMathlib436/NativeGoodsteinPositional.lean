import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinMarkerModel
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinProduct

/-! Exact Euclidean positional arithmetic for the native hereditary
numeral and ordinal-marker programs, uniformly in arbitrary PRA models. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem quotientSmall (a b:M) (h:a<ₚb) : quotM a b=Z:=by
  have bn:b≠Z:=fun e=>noSuccZ _ (e ▸ h)
  apply quotientUnique a b Z a bn h
  rw [timesMZero,addZero]

theorem remainderSmall (a b:M) (h:a<ₚb) : remM a b=a:=by
  have bn:b≠Z:=fun e=>noSuccZ _ (e ▸ h)
  apply remainderUnique a b Z a bn h
  rw [timesMZero,addZero]

theorem quotientOne (a:M) : quotM a O=a:=by
  apply quotientUnique a O a Z (Equations.nz _) (leR _)
  rw [mulMOneRight,addZ]

theorem quotientProduct (n b d:M) (bn:b≠Z)(dn:d≠Z):
    quotM n (timesM d b)=quotM (quotM n d) b:=by
  let q:=quotM n d
  let r:=remM n d
  let a:=quotM q b
  let c:=remM q b
  have rlt:r<ₚd:=remBound n d dn
  have clt:c<ₚb:=remBound q b bn
  have hq:timesM q d⊕ₚr=n:=quotRem n d
  have hq2:timesM a b⊕ₚc=q:=quotRem q b
  have nz:timesM d b≠Z:=mulMPositive d b dn bn
  have rb:timesM c d⊕ₚr<ₚtimesM d b:=by
    have h:S (timesM c d⊕ₚr)≤ₚtimesM (S c) d:=by
      rw [timesMSucc,←addS];exact leAddLeft _ rlt
    exact leTrans h (mulMComm b d ▸ mulMLe (S c) b d clt)
  have eq:timesM a (timesM d b)⊕ₚ(timesM c d⊕ₚr)=n:=by
    rw [←addAssoc,mulMComm d b,←mulMAssoc,←mulMAddLeft,hq2,hq]
  exact quotientUnique n (timesM d b) a _ nz rb eq

theorem powerPositive (b e:M)(nz:b≠Z) : powerM e b≠Z:=by
  refine Model.induction (fun i=>powerM i b≠Z) (by unfold powerM;pra_matrix) ?_ ?_ e
  · rw [powerZero];exact Equations.nz _
  · intro i ih;rw [powerSucc];exact mulMPositive _ _ ih nz

theorem powerGrowth (b e:M)(large:O<ₚb):e<ₚpowerM e b:=by
  have bn:b≠Z:=fun h=>noSuccZ _ (h ▸ large)
  refine Model.induction (fun i=>i<ₚpowerM i b) (by unfold powerM LTh LEq;pra_matrix) ?_ ?_ e
  · rw [powerZero];exact leR _
  · intro i ih
    rw [powerSucc]
    have pn:powerM i b≠Z:=powerPositive b i bn
    have q:powerM i b<ₚtimesM b (powerM i b):=by
      simpa only [mulMOneLeft] using mulMLt O b (powerM i b) large pn
    rw [mulMComm b (powerM i b)] at q
    exact leTrans (leSucc ih) q

theorem digitZeroBeyond (b n e:M)(large:O<ₚb)(h:n≤ₚe):
    digitM b n e=Z:=by
  rw [digitEq]
  have ht:n<ₚpowerM e b:=leTrans (leSucc h) (powerGrowth b e large)
  rw [quotientSmall _ _ ht,remZero]

theorem digitStep (b n e:M)(nz:b≠Z):
    quotM n (powerM e b)=
      timesM (quotM n (powerM (S e) b)) b⊕ₚdigitM b n e:=by
  rw [powerSucc,quotientProduct n b (powerM e b) nz (powerPositive b e nz),digitEq,quotRem]

theorem digitBound (b n e:M)(nz:b≠Z):digitM b n e<ₚb:=by
  rw [digitEq];exact remBound _ b nz

#print axioms quotientProduct
#print axioms digitZeroBeyond
#print axioms digitStep
end OrdinalProperties.Goodstein.Model
