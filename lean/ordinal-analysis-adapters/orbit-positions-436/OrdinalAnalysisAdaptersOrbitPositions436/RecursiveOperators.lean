import OrdinalAnalysisAdaptersOrbitPositions436.NumericOperators
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code code_arg_lt code_tail_lt pair_strict)
open Aperture.Batch (decoded encoded)
open Aperture.Bridge Aperture.Code

structure RecursiveIndex (I:Index):Prop where
  validComp:Computable I.valid
  beforeComp:Computable₂ I.before

theorem zeroRecursive:RecursiveIndex zeroIndex:=by
  constructor
  · exact boolEqComp Computable.id (Computable.const 0)
  · exact (Computable.const false).to₂

theorem oneRecursive:RecursiveIndex oneIndex:=by
  constructor
  · exact Primrec.nat_le.decide.to_comp.comp Computable.id (Computable.const 1)
  · exact Primrec.nat_lt.decide.to_comp

theorem boolOrComp {X:Type}[Primcodable X]{p q:X→Bool}(hp:Computable p)(hq:Computable q):
    Computable (fun n=>p n||q n):=ifComp hp (Computable.const true) hq |>.of_eq (fun n=>by cases p n <;>rfl)

theorem ltComp {X:Type}[Primcodable X]{p q:X→Nat}(hp:Computable p)(hq:Computable q):
    Computable (fun n=>decide (p n<q n)):=Primrec.nat_lt.decide.to_comp.comp hp hq

theorem sumRecursive {I J:Index}(h:RecursiveIndex I)(k:RecursiveIndex J):RecursiveIndex (sumIndex I J):=by
  constructor
  · apply (ifComp (boolEqComp fstComp (Computable.const 0)) (h.validComp.comp sndComp)
      (ifComp (boolEqComp fstComp (Computable.const 1))
        (boolAndComp (k.validComp.comp sndComp) (boolNotComp (boolEqComp sndComp (Computable.const J.bottom))))
        (Computable.const false))).of_eq
    intro n;by_cases a:(dec n).1=0 <;>by_cases b:(dec n).1=1 <;>simp [sumIndex,a,b]
  · apply (ifComp (ltComp (fstComp.comp Computable.fst) (fstComp.comp Computable.snd)) (Computable.const true)
      (ifComp (boolNotComp (boolEqComp (fstComp.comp Computable.fst) (fstComp.comp Computable.snd))) (Computable.const false)
        (ifComp (boolEqComp (fstComp.comp Computable.fst) (Computable.const 0))
          (h.beforeComp.comp (sndComp.comp Computable.fst) (sndComp.comp Computable.snd))
          (k.beforeComp.comp (sndComp.comp Computable.fst) (sndComp.comp Computable.snd))))).to₂.of_eq
    intro p;rcases p with ⟨a,b⟩
    by_cases q:(dec a).1<(dec b).1 <;>by_cases r:(dec a).1=(dec b).1 <;>by_cases s:(dec a).1=0 <;>simp [sumIndex,q,r,s]

theorem orbitRecursive (I:Nat→Index)
    (hv:Computable₂ (fun i n=>(I i).valid n))
    (hb:Computable (fun p:Nat×Nat×Nat=>(I p.1).before p.2.1 p.2.2))
    (ht:Computable (fun i=>(I i).bottom)):RecursiveIndex (orbitIndex I):=by
  constructor
  · apply (ifComp (boolEqComp Computable.id (Computable.const 0)) (Computable.const true)
      (boolAndComp (hv.comp (fstComp.comp predComp) (sndComp.comp predComp))
        (boolOrComp (boolEqComp (fstComp.comp predComp) (Computable.const 0))
          (boolNotComp (boolEqComp (sndComp.comp predComp) (ht.comp (fstComp.comp predComp))))))).of_eq
    intro n;by_cases q:n=0 <;>simp [orbitIndex,q]
  · have hx:Computable (fun p:Nat×Nat=>(dec (p.1-1)).1):=fstComp.comp (predComp.comp Computable.fst)
    have hy:Computable (fun p:Nat×Nat=>(dec (p.2-1)).1):=fstComp.comp (predComp.comp Computable.snd)
    apply (ifComp (boolEqComp Computable.fst (Computable.const 0)) (Computable.const false)
      (ifComp (boolEqComp Computable.snd (Computable.const 0)) (Computable.const true)
        (ifComp (ltComp hx hy) (Computable.const true)
          (ifComp (boolNotComp (boolEqComp hx hy)) (Computable.const false)
            (hb.comp (hx.pair ((sndComp.comp (predComp.comp Computable.fst)).pair (sndComp.comp (predComp.comp Computable.snd))))))))).to₂.of_eq
    intro p;rcases p with ⟨a,b⟩
    by_cases q:a=0 <;>by_cases r:b=0 <;>by_cases s:(dec (a-1)).1<(dec (b-1)).1 <;>by_cases t:(dec (a-1)).1=(dec (b-1)).1 <;>simp [orbitIndex,q,r,s,t]


end NativeLongAsk.OrderSemantic.OrbitPosition
