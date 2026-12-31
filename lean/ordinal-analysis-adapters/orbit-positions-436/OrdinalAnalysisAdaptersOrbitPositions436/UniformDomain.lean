import OrdinalAnalysisAdaptersOrbitPositions436.CollapseCoherentEffective
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt)

def domainCode : Domain→Nat
 | .empty=>0 | .successor=>1 | .numeric=>2 | .high μ=>μ+3

def seedDomain {I:Index}(C:CoherentTags I)(i:Nat):Nat:=
  match C.kind i with
  | .zero=>1
  | .succ μ=>μ+3
  | .limit _=>2

def limitValue {I:Index}(C:CoherentTags I)(i n:Nat):Nat:=
  match C.kind i with
  | .limit f=>f n
  | _=>0

/-- Joint computability of the actual classifier and all its local
limit-child functions, rather than merely pointwise recursive selectors. -/
structure UniformTags {I:Index}(C:CoherentTags I):Prop where
  seedComp : Computable (seedDomain C)
  childrenComp : Computable₂ (limitValue C)

theorem UniformTags.local {I:Index}{C:CoherentTags I}(U:UniformTags C):
    RecursiveTagChildren C where
  limitComp:=by
    intro i f h
    exact (U.childrenComp.comp (Computable.const i) Computable.id).of_eq
      (fun n=>by simp [limitValue,h])

def domainCollapseCode (f:Nat→Nat→Bool)(i q:Nat):Nat:=
  if q=0 then 0
  else if q<3 then 2
  else if f (q-3) i then q else 2

theorem domainCollapseCodeExact (I:Index)(i:Nat)(d:Domain):
    domainCollapseCode I.before i (domainCode d)=domainCode (d.collapse I i):=by
  cases d with
  | empty|successor|numeric=>rfl
  | high μ=>
    have h:¬μ+3<3:=by omega
    by_cases q:I.before μ i=true <;>simp [domainCollapseCode,domainCode,Domain.collapse,h,q]

theorem domainCollapseCodeComp {f:Nat→Nat→Bool}(hf:Computable₂ f):
    Computable₂ (domainCollapseCode f):=by
  have z:Computable (fun p:Nat×Nat=>decide (p.2=0)):=boolEqComp Computable.snd (Computable.const 0)
  have l:Computable (fun p:Nat×Nat=>decide (p.2<3)):=ltComp Computable.snd (Computable.const 3)
  have c:Computable (fun p:Nat×Nat=>f (p.2-3) p.1):=
    hf.comp (subComp Computable.snd (Computable.const 3)) Computable.fst
  exact (ifComp z (Computable.const 0) (ifComp l (Computable.const 2)
    (ifComp c Computable.snd (Computable.const 2)))).to₂.of_eq
    (fun p=>by rcases p with ⟨i,q⟩;by_cases hz:q=0 <;>by_cases hl:q<3 <;>simp [hz,hl,domainCollapseCode])

def domainStep {I:Index}(C:CoherentTags I)(n:Nat)(l:List Nat):Nat:=
  if n=0 then 0
  else if rawRight n≠0 then prev 0 n l (rawRight n)
  else if rawLeft n=0 then seedDomain C (rawTag n)
  else domainCollapseCode I.before (rawTag n) (prev 0 n l (rawLeft n))

def domainNum {I:Index}(C:CoherentTags I):Nat→Nat:=tableAt (domainStep C)

theorem domainStepComp {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Computable₂ (domainStep C):=by
  let X:=Nat×List Nat
  have hn:Computable (fun p:X=>p.1):=Computable.fst
  have hl:Computable (fun p:X=>p.2):=Computable.snd
  have hright:=rawRightComp.comp hn
  have hleft:=rawLeftComp.comp hn
  have htag:=rawTagComp.comp hn
  exact (ifComp (boolEqComp hn (Computable.const 0)) (Computable.const 0)
    (ifComp (boolNotComp (boolEqComp hright (Computable.const 0)))
      (prevComp 0 hn hl hright)
      (ifComp (boolEqComp hleft (Computable.const 0)) (U.seedComp.comp htag)
        ((domainCollapseCodeComp R.beforeComp).comp htag (prevComp 0 hn hl hleft))))).to₂.of_eq
    (fun p=>by rcases p with ⟨n,l⟩;by_cases h:n=0 <;>by_cases hr:rawRight n=0 <;>by_cases ha:rawLeft n=0 <;>
      simp [domainStep,h,hr,ha])

theorem domainNumComp {I:Index}(C:CoherentTags I)(U:UniformTags C)(R:RecursiveIndex I):
    Computable (domainNum C):=tableAtComp (domainStepComp C U R)

theorem rawCodeNonzero (i:Nat)(a b:RawTerm):code (.cons i a b)≠0:=Nat.succ_ne_zero _

theorem domainNumExact {I:Index}(C:CoherentTags I)(t:RawTerm):
    domainNum C (code t)=domainCode (domain C t):=by
  induction t with
  | zero=>rfl
  | cons i a t ia it=>
    cases t with
    | cons j b t=>
      rw [domainNum,tableAt,domainStep,ite_eq_right (rawCodeNonzero i a _),rawRightCode]
      rw [ite_eq_left (rawCodeNonzero j b t),prevTable _ _ _ _ (code_tail_lt i a (.cons j b t))]
      change domainNum C (code (.cons j b t))=_
      rw [it,domain]
    | zero=>
      rw [domainNum,tableAt,domainStep,ite_eq_right (rawCodeNonzero i a _),rawRightCode]
      change (if 0≠0 then _ else if rawLeft (code (.cons i a .zero))=0 then _ else _)=_
      simp only [not_true_eq_false,ne_eq,ite_false,rawLeftCode,rawTagCode]
      cases a with
      | zero=>
        rw [domain]
        cases h:C.kind i <;>simp [seedDomain,h,ParameterFreeReaders.Buchholz.code,domainCode]
      | cons j b t=>
        rw [ite_eq_right (rawCodeNonzero j b t),prevTable _ _ _ _ (code_arg_lt i (.cons j b t) .zero)]
        change domainCollapseCode I.before i (domainNum C (code (.cons j b t)))=_
        rw [ia,domain,domainCollapseCodeExact]

theorem domainNumAll {I:Index}(C:CoherentTags I)(n:Nat):
    domainNum C n=domainCode (domain C (uncode n)):=by
  have h:=domainNumExact C (uncode n)
  simpa [code_uncode] using h

#print axioms UniformTags.local
#print axioms domainNumExact
end NativeLongAsk.OrderSemantic.OrbitPosition
