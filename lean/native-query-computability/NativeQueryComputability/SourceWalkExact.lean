import NativeQueryComputability.SourceWalkStack
import NativeQueryComputability.SourceWalkFinish
import NativeQueryComputability.SourceExchangeLeaf
/-! Actual Stock derivation traversal exactness. The source certificate
is the original infer proof and the original fold/supply compiler. -/
-- A shared explicit reduction set is used for the finite rule family.
set_option linter.unusedSimpArgs false
namespace NativeQuery.SourceWalkExact
open Z3Source Aperture.Tier.Source
open NativeQuery.SourceLogicalEvents NativeQuery.SourceWalkState
open NativeQuery.SourceWalkFinish NativeQuery.SourceWalkStack
open NativeQuery.ComputableSourceWalk NativeQuery.SourcePortMachine
open NativeQuery.FrameAddressMachine (History Represents)
open NativeQuery.SourceFormulaTypeComputable NativeQuery.SourceStableMachine NativeQuery.SourceStabilityEvents
open NativeQuery.SourceNumberEvents NativeQuery.SourceQuantifierEvents
open Aperture.Tier (Ty)
local infixr:67 " +: " => Frame.push
open Aperture.Graded.PrimitiveDescent.Walk (proof form node term)
open Aperture.Batch (decode decoded)
open scoped Aperture.ComputabilityBridge.CanonicalStockCoding
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable

def kitW (complex : Env→Nat→Events) : Kit Env Events :=
  ⟨firstState,secondState,finishState complex,[]⟩
def W (complex : Env→Nat→Events) (e : Env) (p : Pf) : Events :=
  walk (kitW complex) e (proof p)
theorem effective (complex : Env→Nat→Events) (hc : Computable₂ complex) :
    Effective (kitW complex) := ⟨firstStatePrim.to_comp,secondStatePrim.to_comp,finishStateComputable complex hc⟩
theorem WComp (complex : Env→Nat→Events) (hc : Computable₂ complex) : Computable₂ (W complex) :=
  Computable₂.mk ((walkComputable (kitW complex) (effective complex hc)).comp Computable.fst
    (Computable.encode.comp Computable.snd))

def envAt {c : Ctx} {Δ : Frame c} {L K : List Fm} (h : History) (l : Ls Δ L) (k : Rs Δ K) : Env :=
  (c,h,addresses l,addresses k)
theorem WIdent (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} (h : History) (a : Fm)
    (l : Ls Δ [a]) (k : Rs Δ [a]) :
    W complex (envAt h l k) (.id a)=emitProof (ident c a) Δ l k := by
  rw [W,walk,identExact]
  simp [proof,node,hasChild,rule,decoded,kitW,finishState,envAt,top,topExact]
theorem WBottom (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} (h : History)
    (l : Ls Δ [.bot]) (k : Rs Δ []) :
    W complex (envAt h l k) .botL=emitProof (bottom c) Δ l k := by
  rw [W,walk,bottomExact]
  simp [proof,node,hasChild,rule,decoded,kitW,finishState,envAt,top,topExact]

theorem WWkL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm} (h : History) (a : Fm)
    (p : Pf) (l : Ls Δ (a::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.wkL a p)=W complex (envAt h l.tail k) p := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,topExact,firstCode,W]
theorem WWkR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm} (h : History) (a : Fm)
    (p : Pf) (l : Ls Δ L) (k : Rs Δ (a::K)) :
    W complex (envAt h l k) (.wkR a p)=W complex (envAt h l k.tail) p := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,topExact,firstCode,W]
theorem WCtrL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm} {a : Fm} (h : History)
    (p : Pf) (l : Ls Δ (a::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.ctrL p)=W complex (envAt h (.add l.top l.typed l) k) p := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,topExact,firstCode,W,duplicate,top,addresses]
theorem WCtrR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm} {a : Fm} (h : History)
    (p : Pf) (l : Ls Δ L) (k : Rs Δ (a::K)) :
    W complex (envAt h l k) (.ctrR p)=W complex (envAt h l (.add k.top k.typed k)) p := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,topExact,firstCode,W,duplicate,top,addresses]
theorem WNegL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm} {a : Fm} (h : History)
    (p : Pf) (l : Ls Δ (.neg a::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.negL p)=W complex (envAt h l.tail (.add l.top l.typed k)) p := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,topExact,firstCode,W,top,addresses]

theorem seqAtProof {c : Ctx} {p : Pf} {q : Seq} (hp : infer c p=some q) : seqAt c (proof p)=q := by
  have h : proofAt (proof p)=p := by
    unfold proofAt
    change ((Encodable.decode (α:=Pf) (Encodable.encode p)).getD .botL)=p
    simp [Encodable.encodek]
  simp [seqAt,h,hp]
theorem antProof {c : Ctx} {p : Pf} {a : Fm} {L K : List Fm} (hp : infer c p=some ⟨a::L,K⟩) :
    antAt c (proof p)=a := by simp [antAt,seqAtProof hp]
theorem sucProof {c : Ctx} {p : Pf} {a : Fm} {L K : List Fm} (hp : infer c p=some ⟨L,a::K⟩) :
    sucAt c (proof p)=a := by simp [sucAt,seqAtProof hp]
theorem WUnfocusL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K M : List Fm} (h : History) (a : Fm)
    (i : Nat) (e : insertAt? i a L=some M) (p : Pf) (l : Ls Δ M) (k : Rs Δ K) :
    W complex (envAt h l k) (.unfocusL i p)=W complex (envAt h ((Ports.select i a L e).val l) k) p := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,data,NativeQuery.SourcePortMachine.selectExact]
theorem WUnfocusR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K M : List Fm} (h : History) (a : Fm)
    (i : Nat) (e : insertAt? i a K=some M) (p : Pf) (l : Ls Δ L) (k : Rs Δ M) :
    W complex (envAt h l k) (.unfocusR i p)=W complex (envAt h l ((Ports.select i a K e).val k)) p := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,data,NativeQuery.SourcePortMachine.selectExact]
theorem WNegR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a : Fm} {L K : List Fm} (h : History)
    {p : Pf} (hp : infer c p=some ⟨a::L,K⟩) (l : Ls Δ L) (k : Rs Δ (.neg a::K)) :
    W complex (envAt h l k) (.negR p)=bindE (dual a) G
      (lamE (ty a) G (W complex (envAt (Δ:=ty a+:Δ) (.cons (0,0) h) (.add (a:=a) 0 rfl (l.up (ty a))) (k.tail.up (ty a))) p))
      (callE (k.top+1) 0) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,antProof hp,Nat.succ_eq_add_one]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
theorem WCut (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a : Fm} {L K : List Fm} (h : History)
    (p q : Pf) (l : Ls Δ L) (k : Rs Δ K) :
    W complex (envAt h l k) (.cut a p q)=bindE (dual a) G
      (lamE (ty a) G (W complex (envAt (Δ:=ty a+:Δ) ((0,0)::h) (.add (a:=a) 0 rfl (l.up (ty a))) (k.up (ty a))) q))
      (W complex (envAt (Δ:=dual a+:Δ) ((0,0)::h) (l.up (dual a)) (.add (a:=a) 0 rfl (k.up (dual a)))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,secondState,finishState,envAt,firstCode,secondCode,W,topExact,top,
    addresses,up,shift,data,typeFoldExact,Nat.succ_eq_add_one]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
theorem WImpL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a b : Fm} {L K : List Fm} (h : History)
    {p q : Pf} (hp : infer c p=some ⟨L,a::K⟩) (hq : infer c q=some ⟨b::L,K⟩)
    (l : Ls Δ (.imp a b::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.impL p q)=bindE (dual a) G
      (lamE (ty a) G (bindE (ty b) G (callE (l.top+1) 0)
        (W complex (envAt (Δ:=ty b+:ty a+:Δ) ((0,0)::(0,0)::h) (.add (a:=b) 0 rfl ((l.tail.up (ty a)).up (ty b))) ((k.up (ty a)).up (ty b))) q)))
      (W complex (envAt (Δ:=dual a+:Δ) ((0,0)::h) (l.tail.up (dual a)) (.add (a:=a) 0 rfl (k.up (dual a)))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,secondState,finishState,envAt,firstCode,secondCode,W,topExact,top,
    addresses,up,shift,antProof hq,sucProof hp,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  simp only [List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem WImpR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a b : Fm} {L K : List Fm} (h : History)
    {p : Pf} (hp : infer c p=some ⟨a::L,b::K⟩)
    (l : Ls Δ L) (k : Rs Δ (.imp a b::K)) :
    W complex (envAt h l k) (.impR p)=bindE (fn (ty a) (ty b)) G
      (lamE (ty a) (ty b) (realizeE (ty b)
        (W complex (envAt (Δ:=dual b+:ty a+:Δ) ((0,0)::(0,0)::h) (.add (a:=a) 1 rfl ((l.up (ty a)).up (dual b))) (.add (a:=b) 0 rfl ((k.tail.up (ty a)).up (dual b)))) p)
        (stableCode ((0,0)::(0,0)::h) (form b))))
      (callE (k.top+1) 0) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,antProof hp,sucProof hp,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  simp only [List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]

theorem WAndL1 (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a b : Fm} {L K : List Fm} (h : History)
    {p : Pf} (hp : infer c p=some ⟨a::L,K⟩) (l : Ls Δ (.and a b::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.andL1 b p)=andOpenE (ty a) (ty b) l.top
      (W complex (envAt (Δ:=ty b+:ty a+:Δ) ((0,0)::(0,0)::h) (.add (a:=a) 1 rfl ((l.tail.up (ty a)).up (ty b))) ((k.up (ty a)).up (ty b))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,antProof hp,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc,data,typeFoldExact]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  simp only [List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem WAndL2 (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a b : Fm} {L K : List Fm} (h : History)
    {p : Pf} (hp : infer c p=some ⟨b::L,K⟩) (l : Ls Δ (.and a b::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.andL2 a p)=andOpenE (ty a) (ty b) l.top
      (W complex (envAt (Δ:=ty b+:ty a+:Δ) ((0,0)::(0,0)::h) (.add (a:=b) 0 rfl ((l.tail.up (ty a)).up (ty b))) ((k.up (ty a)).up (ty b))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,antProof hp,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc,data,typeFoldExact]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  simp only [List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem WAndR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a b : Fm} {L K : List Fm} (h : History)
    {p q : Pf} (hp : infer c p=some ⟨L,a::K⟩) (hq : infer c q=some ⟨L,b::K⟩)
    (l : Ls Δ L) (k : Rs Δ (.and a b::K)) :
    W complex (envAt h l k) (.andR p q)=bindE (dual a) G
      (lamE (ty a) G (bindE (dual b) G
        (lamE (ty b) G (bindE (ty (.and a b)) G (pairE (ty a) (ty b) 1 0) (callE (k.top+3) 0)))
        (W complex (envAt (Δ:=dual b+:ty a+:Δ) ((0,0)::(0,0)::h) ((l.up (ty a)).up (dual b)) (.add (a:=b) 0 rfl ((k.tail.up (ty a)).up (dual b)))) q)))
      (W complex (envAt (Δ:=dual a+:Δ) ((0,0)::h) (l.up (dual a)) (.add (a:=a) 0 rfl (k.tail.up (dual a)))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,secondState,finishState,envAt,firstCode,secondCode,W,topExact,top,
    addresses,up,shift,sucProof hp,sucProof hq,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  simp only [List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
  rfl
theorem WOrL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a b : Fm} {L K : List Fm} (h : History)
    {p q : Pf} (hp : infer c p=some ⟨a::L,K⟩) (hq : infer c q=some ⟨b::L,K⟩)
    (l : Ls Δ (.or a b::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.orL p q)=bindE (dual a) G
      (lamE (ty a) G (W complex (envAt (Δ:=ty a+:Δ) ((0,0)::h) (.add (a:=a) 0 rfl (l.tail.up (ty a))) (k.up (ty a))) p))
      (bindE (dual b) G
        (lamE (ty b) G (W complex (envAt (Δ:=ty b+:dual a+:Δ) ((0,0)::(0,0)::h) (.add (a:=b) 0 rfl ((l.tail.up (dual a)).up (ty b))) ((k.up (dual a)).up (ty b))) q))
        (bindE (fn (dual b) G) G (callE (l.top+2) 1) (callE 0 1))) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,secondState,finishState,envAt,firstCode,secondCode,W,topExact,top,
    addresses,up,shift,antProof hp,antProof hq,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  simp only [List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem WOrR1 (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a b : Fm} {L K : List Fm} (h : History)
    {p : Pf} (hp : infer c p=some ⟨L,a::K⟩) (l : Ls Δ L) (k : Rs Δ (.or a b::K)) :
    W complex (envAt h l k) (.orR1 b p)=bindE (dual a) G
      (lamE (ty a) G (bindE (ty (.or a b)) G (injectE (ty a) (ty b) 1) (callE (k.top+2) 0)))
      (W complex (envAt (Δ:=dual a+:Δ) ((0,0)::h) (l.up (dual a)) (.add (a:=a) 0 rfl (k.tail.up (dual a)))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,sucProof hp,data,typeFoldExact,Nat.succ_eq_add_one]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  rfl
theorem WOrR2 (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {a b : Fm} {L K : List Fm} (h : History)
    {p : Pf} (hp : infer c p=some ⟨L,b::K⟩) (l : Ls Δ L) (k : Rs Δ (.or a b::K)) :
    W complex (envAt h l k) (.orR2 a p)=bindE (dual b) G
      (lamE (ty b) G (bindE (ty (.or a b)) G (injectE (ty a) (ty b) 0) (callE (k.top+2) 0)))
      (W complex (envAt (Δ:=dual b+:Δ) ((0,0)::h) (l.up (dual b)) (.add (a:=b) 0 rfl (k.tail.up (dual b)))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,sucProof hp,data,typeFoldExact,Nat.succ_eq_add_one]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  rfl

-- The original source binder maps only change annotations,
-- followed by one or two actual frame entries.
theorem addressesMap {Γ : List Ty} {T U : Fm→Ty} {L : List Fm} (p : Ports Γ T L)
    (f : Fm→Fm) (h : ∀ a,T a=U (f a)) : addresses (p.map f h)=addresses p := by
  induction p <;> simp_all [Ports.map,addresses]
theorem addressesPromoted {Γ : List Ty} {T : Fm→Ty} {L : List Fm} (p : Ports Γ T L)
    (t : SortTy) (h : ∀ a,T (next t a)=Aperture.Tier.rename (Aperture.Tier.bump t.level) (T a)) :
    addresses (p.promoted t h)=addresses p := by
  induction p <;> simp_all [Ports.promoted,addresses]
theorem numAboveAddr {c : Ctx} {Δ : Frame c} {L : List Fm} (e : c.allows .nat=true) (l : Ls Δ L) :
    addresses (Num.above e l)=up 1 (addresses l) := by
  unfold Num.above
  erw [NativeQuery.SourcePortMachine.upExact,addressesMap]
  rfl
theorem numBelowAddr {c : Ctx} {Δ : Frame c} {L : List Fm} (e : c.allows .nat=true) (l : Rs Δ L) :
    addresses (Num.below e l)=up 1 (addresses l) := by
  unfold Num.below
  erw [NativeQuery.SourcePortMachine.upExact,addressesMap]
  rfl
theorem setAboveAddr {c : Ctx} {Δ : Frame c} {L : List Fm} (t : SortTy) (e : c.allows (.set t)=true) (l : Ls Δ L) :
    addresses (above t e l)=up 2 (addresses l) := by
  unfold above
  erw [NativeQuery.SourcePortMachine.upExact,NativeQuery.SourcePortMachine.upExact,addressesPromoted]
  simp [up,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem setBelowAddr {c : Ctx} {Δ : Frame c} {L : List Fm} (t : SortTy) (e : c.allows (.set t)=true) (l : Rs Δ L) :
    addresses (below t e l)=up 2 (addresses l) := by
  unfold below
  erw [NativeQuery.SourcePortMachine.upExact,NativeQuery.SourcePortMachine.upExact,addressesPromoted]
  simp [up,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]

theorem WNumAllL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm} (h : History) (a : Fm) (x : NumTm)
    {p : Pf} (hp : infer c p=some ⟨a.subst .nat 0 (.num x)::L,K⟩)
    (l : Ls Δ (.all .nat a::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.allL .nat a (.num x) p)=bindE G G
      (actualNumber h (Aperture.Graded.PrimitiveDescent.Walk.num x))
      (bindE (ty (a.subst .nat 0 (.num x))) G (callE (l.top+1) 0)
        (W complex (envAt (Δ:=ty (a.subst .nat 0 (.num x))+:G+:Δ) ((0,0)::(0,0)::h)
          (.add (a:=a.subst .nat 0 (.num x)) 0 rfl ((l.tail.up G).up (ty (a.subst .nat 0 (.num x)))))
          ((k.up G).up (ty (a.subst .nat 0 (.num x))))) p)) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,antProof hp,data,term,SortTy.level]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  simp only [List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem WSetAllL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm}
    (h : History) (t : SortTy) (a : Fm) (i : Nat)
    {p : Pf} (hp : infer c p=some ⟨a.subst (.set t) 0 (.setVar t i)::L,K⟩)
    (l : Ls Δ (.all (.set t) a::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.allL (.set t) a (.setVar t i) p)=bindE (ty (a.subst (.set t) 0 (.setVar t i))) G
      (useE t.level i (ty a) (ty (a.subst (.set t) 0 (.setVar t i))) l.top
        (NativeQuery.FrameAddressMachine.lookup 1 t.level h i) (NativeQuery.FrameAddressMachine.lookup 2 t.level h i))
      (W complex (envAt (Δ:=ty (a.subst (.set t) 0 (.setVar t i))+:Δ) ((0,0)::h)
        (.add (a:=a.subst (.set t) 0 (.setVar t i)) 0 rfl (l.tail.up _)) (k.up _)) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,antProof hp,data,term,SortTy.level,typeFoldExact]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
theorem WNumExR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm} (h : History) (a : Fm) (x : NumTm)
    {p : Pf} (hp : infer c p=some ⟨L,a.subst .nat 0 (.num x)::K⟩)
    (l : Ls Δ L) (k : Rs Δ (.ex .nat a::K)) :
    W complex (envAt h l k) (.exR .nat a (.num x) p)=bindE (dual (a.subst .nat 0 (.num x))) G
      (lamE (ty a) G (bindE (ty (.ex .nat a)) G
        (numPackageE (ty a) (actualNumber ((0,0)::(0,0)::h) (Aperture.Graded.PrimitiveDescent.Walk.num x))) (callE (k.top+2) 0)))
      (W complex (envAt (Δ:=dual (a.subst .nat 0 (.num x))+:Δ) ((0,0)::h)
        (l.up _) (.add (a:=a.subst .nat 0 (.num x)) 0 rfl (k.tail.up _))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,sucProof hp,data,term,SortTy.level,typeFoldExact]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  rfl
theorem WSetExR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm}
    (h : History) (t : SortTy) (a : Fm) (i : Nat)
    {p : Pf} (hp : infer c p=some ⟨L,a.subst (.set t) 0 (.setVar t i)::K⟩)
    (l : Ls Δ L) (k : Rs Δ (.ex (.set t) a::K)) :
    W complex (envAt h l k) (.exR (.set t) a (.setVar t i) p)=bindE (dual (a.subst (.set t) 0 (.setVar t i))) G
      (lamE (ty (a.subst (.set t) 0 (.setVar t i))) G (bindE (ty (.ex (.set t) a)) G
        (setPackageE t.level i (ty a) (ty (a.subst (.set t) 0 (.setVar t i))) 0
          (NativeQuery.FrameAddressMachine.lookup 1 t.level h i+1) (NativeQuery.FrameAddressMachine.lookup 2 t.level h i+1)) (callE (k.top+2) 0)))
      (W complex (envAt (Δ:=dual (a.subst (.set t) 0 (.setVar t i))+:Δ) ((0,0)::h)
        (l.up _) (.add (a:=a.subst (.set t) 0 (.setVar t i)) 0 rfl (k.tail.up _))) p) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,sucProof hp,data,term,SortTy.level,typeFoldExact]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  rfl

theorem sortCodeExact (s : SortTy) : sortCode s.level=s := by
  change sortCode (Encodable.encode s)=s
  simp [sortCode,Encodable.encodek]

theorem sortCodeZero : sortCode 0=SortTy.nat := by
  simpa only [SortTy.level] using (sortCodeExact SortTy.nat)
theorem sortCodeSucc (t : SortTy) : sortCode (t.level+1)=.set t := sortCodeExact (.set t)
theorem WNumAllR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm}
    (h : History) (a : Fm) (e : c.allows .nat=true)
    (p : Pf) (l : Ls Δ L) (k : Rs Δ (.all .nat a::K)) :
    W complex (envAt h l k) (.allR .nat a ⟨L,K⟩ p)=numAllRBody (ty a) k.top
      (W complex (envAt (Δ:=dual a+:Δ.pushNum e) ((0,0)::(1,0)::h)
        ((Num.above e l).up _) (.add (a:=a) 0 rfl ((Num.below e k.tail).up _))) p)
      (stableCode ((0,0)::(1,0)::h) (form a)) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,data,SortTy.level,typeFoldExact,sortSize,enterSort,sortCodeExact,sortCodeZero,sortCodeSucc]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  repeat' erw [addressesMap]
  simp [up,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem WSetAllR (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm}
    (h : History) (t : SortTy) (a : Fm) (e : c.allows (.set t)=true)
    (p : Pf) (l : Ls Δ L) (k : Rs Δ (.all (.set t) a::K)) :
    W complex (envAt h l k) (.allR (.set t) a ⟨L,K⟩ p)=setAllRBody t.level (ty a) k.top
      (W complex (envAt (Δ:=dual a+:Δ.enter t e) ((0,0)::(2,t.level)::h)
        ((above t e l).up _) (.add (a:=a) 0 rfl ((below t e k.tail).up _))) p)
      (stableCode ((0,0)::(2,t.level)::h) (form a)) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,data,SortTy.level,typeFoldExact,sortSize,enterSort,sortCodeExact,sortCodeZero,sortCodeSucc]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  repeat' erw [addressesPromoted]
  simp [up,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem WNumExL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm}
    (h : History) (a : Fm) (e : c.allows .nat=true)
    (p : Pf) (l : Ls Δ (.ex .nat a::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.exL .nat a ⟨L,K⟩ p)=bindE (fn G (dual a)) G
      (lamE G (dual a) (lamE (ty a) G
        (W complex (envAt (Δ:=ty a+:Δ.pushNum e) ((0,0)::(1,0)::h)
          (.add (a:=a) 0 rfl ((Num.above e l.tail).up _)) ((Num.below e k).up _)) p))) (callE (l.top+1) 0) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,data,SortTy.level,typeFoldExact,sortSize,enterSort,sortCodeExact,sortCodeZero,sortCodeSucc]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  repeat' erw [addressesMap]
  simp [up,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]
theorem WSetExL (complex : Env→Nat→Events) {c : Ctx} {Δ : Frame c} {L K : List Fm}
    (h : History) (t : SortTy) (a : Fm) (e : c.allows (.set t)=true)
    (p : Pf) (l : Ls Δ (.ex (.set t) a::L)) (k : Rs Δ K) :
    W complex (envAt h l k) (.exL (.set t) a ⟨L,K⟩ p)=bindE (allT t.level (dual a)) G
      (genE t.level (methods t.level 0 (dual a))
        (lamE (stT t.level 0) (fn (gdT t.level 0) (dual a))
          (lamE (gdT t.level 0) (dual a) (lamE (ty a) G
            (W complex (envAt (Δ:=ty a+:Δ.enter t e) ((0,0)::(2,t.level)::h)
              (.add (a:=a) 0 rfl ((above t e l.tail).up _)) ((below t e k).up _)) p)))))
      (callE (l.top+1) 0) := by
  rw [W,walk]
  simp [proof,node,hasChild,rule,decoded,isBinary,kitW,firstState,finishState,envAt,firstCode,W,topExact,top,
    addresses,up,shift,data,SortTy.level,typeFoldExact,sortSize,enterSort,sortCodeExact,sortCodeZero,sortCodeSucc]
  repeat' erw [NativeQuery.SourcePortMachine.upExact]
  repeat' erw [addressesPromoted]
  simp [up,List.map_map,Function.comp_def,Nat.succ_eq_add_one,Nat.add_assoc]

#print axioms WNumAllR
#print axioms WSetExL
#print axioms WNumAllL
#print axioms WSetExR
#print axioms WImpR
#print axioms WOrR2
#print axioms WIdent
#print axioms WBottom
#print axioms WWkL
#print axioms WNegL
end NativeQuery.SourceWalkExact
