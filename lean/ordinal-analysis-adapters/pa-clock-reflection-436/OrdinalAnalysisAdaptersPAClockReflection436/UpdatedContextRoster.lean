import OrdinalAnalysisAdaptersPAClockReflection436.UpdatedContextRow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open Aperture.Graded.ArrowFloor.Candidate (args3)
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (varPR)
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
attribute [local irreducible] graphTemplate mkImp maskedContext updatedLookupProof rosterSynthesize maskedRowFormula

theorem graphTemplateCross {m l:Nat}(p:PR m)(o:PR k)(o':PR l)(ts:Fin m→PR k)(us:Fin m→PR l)
    (t:PR k)(u:PR l)(v:Fin k→M)(w:Fin l→M)
    (hT:∀ i,VTerm (eval (ts i) v))(hU:∀ i,VTerm (eval (us i) w))
    (ht:VTerm (eval t v))(hu:VTerm (eval u w))
    (hargs:∀ i,eval (ts i) v=eval (us i) w)(hres:eval t v=eval u w)
    (hO:eval o v=eval o' w):
    eval (graphTemplate p o ts t) v=eval (graphTemplate p o' us u) w := by
  apply canonicalFormulaEq (graphTemplateValid _ _ _ _ _ hT ht) (graphTemplateValid _ _ _ _ _ hU hu)
  rw [graphTemplateRaw _ _ _ _ _ (Z:M),graphTemplateRaw _ _ _ _ _ (Z:M),hO,hres]
  have eq:(fun i:Fin m=>Aperture.PRA.Packed.G (eval (ts i) v))=(fun i:Fin m=>Aperture.PRA.Packed.G (eval (us i) w)):=funext (fun i=>congrArg Aperture.PRA.Packed.G (hargs i))
  rw [eq]

theorem updateContextCross {l:Nat}(src:PR 2)(o n f x e e':PR k)(O N F X E E':PR l)
    (v:Fin k→M)(w:Fin l→M)
    (ho:eval o v=eval O w)(hn:eval n v=eval N w)(hf:eval f v=eval F w)(hx:eval x v=eval X w)
    (he:eval e v=eval E w)(he':eval e' v=eval E' w)
    (hE:VTerm (eval e v))(hE':VTerm (eval e' v)):
    eval (updateContext src o n f x e e') v=eval (updateContext src O N F X E E') w:=by
  have hgEq:eval (maskedContext src o e n f) v=eval (maskedContext src O E N F) w:=by
    unfold maskedContext maskParam
    rw [twoE,twoE,pairE,pairE,pairE,pairE,ho,hn,hf,he]
  have huEq:eval (updateGraph o x (mkVar x) e e') v=eval (updateGraph O X (mkVar X) E E') w:=by
    unfold updateGraph
    apply graphTemplateCross _ _ _ _ _ _ _ _ _
      (fun j=>Fin.cases (numeralAtValid _ _) (fun q=>Fin.cases (validVar _ _) (fun r=>Fin.cases hE (fun z=>z.elim0) r) q) j)
      (fun j=>Fin.cases (numeralAtValid _ _) (fun q=>Fin.cases (validVar _ _) (fun r=>Fin.cases (he ▸ hE) (fun z=>z.elim0) r) q) j)
      hE' (he' ▸ hE')
    · intro j
      refine Fin.cases ?_ (fun q=>Fin.cases ?_ (fun r=>Fin.cases he (fun z=>z.elim0) r) q) j
      · simp only [args3,Fin.cases_zero,numeralAt,oneE,hx]
      · change eval (mkVar x) v=eval (mkVar X) w
        simp only [mkVar,canonTE,var,taggedModel,hx]
    · exact he'
    · exact ho
  unfold updateContext
  simp only [mkAnd,mkNeg,mkImp,canonFE,PALogic.Spec.PA.Certificate.NumericalCheck.neg,taggedModel,imp,binModel,rawModel,sndPair,hgEq,huEq]

def updateRosterParam (o n parent child x e e':PR k):PR k:=
  Aperture.Code.pair (Aperture.Code.pair o n)
    (Aperture.Code.pair (Aperture.Code.pair parent child) (Aperture.Code.pair x (Aperture.Code.pair e e')))

def updateRosterRow (d:UpdateSourceData)(src dst:PR 2):PR 2:=
  let i:PR 2:=.proj 0
  let p:PR 2:=.proj 1
  let o:=one first (one first p)
  let n:=one second (one first p)
  let parent:=one first (one first (one second p))
  let child:=one second (one first (one second p))
  let x:=one first (one second (one second p))
  let e:=one first (one second (one second (one second p)))
  let e':=one second (one second (one second (one second p)))
  let g:=updateContext src o n parent x e e'
  let goal:=two (maskedRowFormula dst) i (maskParam o e' child)
  let cp:=chooseZero (two dst i child)
     (weakenCode g (mkEq mkZero mkZero) (eqReflProof mkZero))
     (updatedLookupProof d src o n parent x e e' i)
  Aperture.Code.pair goal cp

theorem updateRosterRowValid (d:UpdateSourceData)(src dst:PR 2)(o n parent child x e e' i:M)
    (hd:d.Valid)(hb:d.Bounded o)(he:VTerm e)(he':VTerm e')
    (hlo:∀y,o<ₚy→at2 varPR (Aperture.PRA.Packed.G e) y=Z)(hlo':∀y,o<ₚy→at2 varPR (Aperture.PRA.Packed.G e') y=Z)
    (hi:i<ₚn)(hn:n≤ₚo)(hx:x≤ₚo)
    (hm:i≠x→at2 dst i child≠Z→at2 src i parent≠Z):
    let param:=pairN (pairN o n) (pairN (pairN parent child) (pairN x (pairN e e')))
    let v:=push o (push n (push parent (push x (push e (push e' Fin.elim0)))))
    let ctx:=eval (updateContext src (.proj 0) (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5)) v
    let res:=at2 (updateRosterRow d src dst) i param
    Aperture.PRA.Packed.F res=Aperture.PRA.Packed.F (at2 (maskedRow dst) i (pairN (pairN o e') child)) ∧
    VForm (Aperture.PRA.Packed.F res) ∧ VProof (Aperture.PRA.Packed.G res) (at2 (mkImp (.proj 0) (.proj 1)) ctx (Aperture.PRA.Packed.F res)):=by
  let param:=pairN (pairN o n) (pairN (pairN parent child) (pairN x (pairN e e')))
  let v:=push i (push param Fin.elim0)
  let ip:PR 2:=.proj 0
  let pp:PR 2:=.proj 1
  let op:=one first (one first pp)
  let np:=one second (one first pp)
  let ap:=one first (one first (one second pp))
  let bp:=one second (one first (one second pp))
  let xp:=one first (one second (one second pp))
  let ep:=one first (one second (one second (one second pp)))
  let epp:=one second (one second (one second (one second pp)))
  have hp:eval pp v=param:=by rw [Equations.proj];rfl
  have oi:eval ip v=i:=by rw [Equations.proj];rfl
  have oo:eval op v=o:=by simp only [op,oneE,hp,param,fE,fstPair]
  have on:eval np v=n:=by simp only [np,oneE,hp,param,fE,gE,fstPair,sndPair]
  have oa:eval ap v=parent:=by simp only [ap,oneE,hp,param,fE,gE,fstPair,sndPair]
  have ob:eval bp v=child:=by simp only [bp,oneE,hp,param,fE,gE,fstPair,sndPair]
  have ox:eval xp v=x:=by simp only [xp,oneE,hp,param,fE,gE,fstPair,sndPair]
  have oe:eval ep v=e:=by simp only [ep,oneE,hp,param,fE,gE,fstPair,sndPair]
  have oe':eval epp v=e':=by simp only [epp,oneE,hp,param,fE,gE,fstPair,sndPair]
  let ctx:=updateContext src op np ap xp ep epp
  let goal:=two (maskedRowFormula dst) ip (maskParam op epp bp)
  let cp:=chooseZero (two dst ip bp) (weakenCode ctx (mkEq mkZero mkZero) (eqReflProof mkZero))
    (updatedLookupProof d src op np ap xp ep epp ip)
  let w:=push o (push n (push parent (push x (push e (push e' Fin.elim0)))))
  let ctx':PR 6:=updateContext src (.proj 0) (.proj 1) (.proj 2) (.proj 3) (.proj 4) (.proj 5)
  let wo:PR 6:=.proj 0
  let wn:PR 6:=.proj 1
  let wf:PR 6:=.proj 2
  let wx:PR 6:=.proj 3
  let we:PR 6:=.proj 4
  let we':PR 6:=.proj 5
  have owo:eval wo w=o:=by rw [Equations.proj];rfl
  have own:eval wn w=n:=by rw [Equations.proj];rfl
  have owf:eval wf w=parent:=by rw [Equations.proj];rfl
  have owx:eval wx w=x:=by rw [Equations.proj];rfl
  have owe:eval we w=e:=by rw [Equations.proj];rfl
  have owe':eval we' w=e':=by rw [Equations.proj];rfl
  have hctx:eval ctx v=eval ctx' w:=
    updateContextCross src op np ap xp ep epp wo wn wf wx we we' v w
      (oo.trans owo.symm) (on.trans own.symm) (oa.trans owf.symm) (ox.trans owx.symm)
      (oe.trans owe.symm) (oe'.trans owe'.symm) (oe.symm ▸ he) (oe'.symm ▸ he')
  have hg:=andCodeValid (maskedContext src op ep np ap) (updateGraph op xp (mkVar xp) ep epp) v
    (maskedContextValid _ _ _ _ _ _ (oe.symm ▸ he)) (updateGraphValid _ _ _ _ _ _ (validVar _ _) (oe.symm ▸ he) (oe'.symm ▸ he'))
  have hgoal:eval goal v=at2 (maskedRowFormula dst) i (pairN (pairN o e') child):=by
    unfold goal maskParam;rw [twoE,pairE,pairE,oi,oo,oe',ob]
  have hf:=maskedRowValid dst o e' child i he'
  change Aperture.PRA.Packed.F (eval (Aperture.Code.pair goal cp) v)=Aperture.PRA.Packed.F (at2 (maskedRow dst) i (pairN (pairN o e') child)) ∧
    VForm (Aperture.PRA.Packed.F (eval (Aperture.Code.pair goal cp) v)) ∧
    VProof (Aperture.PRA.Packed.G (eval (Aperture.Code.pair goal cp) v))
      (at2 (mkImp (.proj 0) (.proj 1)) (eval ctx' w) (Aperture.PRA.Packed.F (eval (Aperture.Code.pair goal cp) v)))
  rw [pairE,fstPair,sndPair,hgoal,maskedRowField]
  refine ⟨rfl,hf,?_⟩
  unfold cp
  rw [chooseE,twoE,oi,ob]
  by_cases hz:at2 dst i child=Z
  · rw [hz,condZ,maskedRowRead,hz,condZ]
    have hp:=weakenValid ctx (mkEq mkZero mkZero) (eqReflProof mkZero) v hg
      (validEq _ _ _ (validZero _) (validZero _)) (eqReflProofValid _ _ (validZero _))
    have eq:eval (mkEq mkZero mkZero :PR 2) v=eval (mkEq mkZero mkZero :PR 1) (push Z Fin.elim0):=by
      simp only [mkEq,canonFE,eq,binModel,rawModel,mkZero,canonTE,zero,taggedModel,Equations.zero,sndPair]
    simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,hctx,eq] at hp ⊢
    exact hp
  · rw [condNZ hz,maskedRowRead,condNZ hz]
    have hp:=updatedLookupProofValid d src op np ap xp ep epp ip v hd (oo.symm ▸ hb)
      (by unfold LowTerm;rw [oe,oo];exact ⟨he,hlo⟩)
      (by unfold LowTerm;rw [oe',oo];exact ⟨he',hlo'⟩)
      (by rw [oi,on];exact hi) (by rw [on,oo];exact hn) (by rw [ox,oo];exact hx)
      (by rw [oi,ox,oa];intro h;exact hm h hz)
    have eq:=agreementRowCross op epp ip v (oe'.symm ▸ he')
    rw [oo,oe',oi] at eq
    change VProof (eval (updatedLookupProof d src op np ap xp ep epp ip) v)
      (eval (mkImp ctx (lookupGraph op ip epp (mkVar ip))) v) at hp
    have hp':VProof (eval (updatedLookupProof d src op np ap xp ep epp ip) v)
      (at2 (mkImp (.proj 0) (.proj 1)) (eval ctx v) (eval (lookupGraph op ip epp (mkVar ip)) v)):=by
      simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj] at hp ⊢
      exact hp
    rw [hctx,←eq] at hp'
    exact hp'

def updatedContextProof (d:UpdateSourceData)(src dst:PR 2)(o n parent child x e e':PR k):PR k:=
  rosterSynthesize (updateRosterRow d src dst) (updateContext src o n parent x e e') n
    (updateRosterParam o n parent child x e e')

theorem updatedContextProofValid (d:UpdateSourceData)(src dst:PR 2)(o n parent child x e e':PR k)(v:Fin k→M)
    (hd:d.Valid)(hb:d.Bounded (eval o v))(he:LowTerm o e v)(he':LowTerm o e' v)
    (hn:eval n v≤ₚeval o v)(hx:eval x v≤ₚeval o v)
    (hm:∀ i,i<ₚeval n v→i≠eval x v→at2 dst i (eval child v)≠Z→at2 src i (eval parent v)≠Z):
    VProof (eval (updatedContextProof d src dst o n parent child x e e') v)
      (eval (mkImp (updateContext src o n parent x e e') (maskedContext dst o e' n child)) v):=by
  let ctx:=updateContext src o n parent x e e'
  let dstParam:=pairN (pairN (eval o v) (eval e' v)) (eval child v)
  let param:=eval (updateRosterParam o n parent child x e e') v
  have hp:param=pairN (pairN (eval o v) (eval n v)) (pairN (pairN (eval parent v) (eval child v)) (pairN (eval x v) (pairN (eval e v) (eval e' v)))):=by unfold param updateRosterParam;rw [pairE,pairE,pairE,pairE,pairE,pairE]
  let w:=push (eval o v) (push (eval n v) (push (eval parent v) (push (eval x v) (push (eval e v) (push (eval e' v) Fin.elim0)))))
  let wo:PR 6:=.proj 0
  let wn:PR 6:=.proj 1
  let wf:PR 6:=.proj 2
  let wx:PR 6:=.proj 3
  let we:PR 6:=.proj 4
  let we':PR 6:=.proj 5
  have hctx:eval ctx v=eval (updateContext src wo wn wf wx we we') w:=
    updateContextCross src o n parent x e e' wo wn wf wx we we' v w
      (by rw [Equations.proj];rfl) (by rw [Equations.proj];rfl) (by rw [Equations.proj];rfl)
      (by rw [Equations.proj];rfl) (by rw [Equations.proj];rfl) (by rw [Equations.proj];rfl) he.1 he'.1
  have hg:=andCodeValid (maskedContext src o e n parent) (updateGraph o x (mkVar x) e e') v
    (maskedContextValid _ _ _ _ _ _ he.1) (updateGraphValid _ _ _ _ _ _ (validVar _ _) he.1 he'.1)
  have rows (i:M)(hi:i<ₚeval n v):=
    updateRosterRowValid d src dst (eval o v) (eval n v) (eval parent v) (eval child v) (eval x v)
      (eval e v) (eval e' v) i hd hb he.1 he'.1 he.2 he'.2 hi hn hx (hm i hi)
  have good:=rosterSynthesizeValid (updateRosterRow d src dst) (maskedRow dst) (eval ctx v) Z (eval n v) param dstParam hg
    (fun i hi=>by rw [hp,hctx];exact (rows i hi).2)
    (fun i hi=>by rw [hp];exact (rows i hi).1)
  change VProof _ (at2 (mkImp (.proj 0) (.proj 1)) (eval ctx v)
    (rosterFormula Z (at2 (maskedRows dst) (eval n v) dstParam) (eval n v))) at good
  rw [←maskedFormulaRead] at good
  have hdst:eval (maskedContext dst o e' n child) v=at2 (maskedFormula dst) (eval n v) dstParam:=by unfold maskedContext maskParam;rw [twoE,pairE,pairE]
  unfold updatedContextProof rosterSynthesize
  rw [oneE,twoE,pairE,twoE]
  unfold rosterSynthesize at good
  rw [at3,oneE,twoE,Equations.proj,pairE,Equations.proj,twoE,Equations.proj,Equations.proj,gE] at good
  simp only [at2,mkImp,canonFE,imp,binModel,rawModel,Equations.proj,hdst] at good ⊢
  exact good

#print axioms updateRosterRowValid
#print axioms updatedContextProofValid
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
