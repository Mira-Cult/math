import OrdinalAnalysisAdaptersOrbitPositions436.PositionSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Bridge Aperture.Code

/-- A coherent index's numerical order and admitted domain. These are
the original tags, not names in the target structural syntax. -/
structure Index where
  valid : Nat→Bool
  before : Nat→Nat→Bool
  bottom : Nat
  top : Nat

/-- Explicit left/right numerical conversion, with exact order on the
admitted source tags. A decoder is permitted to reject all other names. -/
structure Encoding (I:Index) where
  encode : Nat→Key
  decode : Key→Option Nat
  exactInverse : ∀ n,I.valid n=true→decode (encode n)=some n
  syntactic : ∀ n,I.valid n=true→positionSyntax (encode n)=true
  exactOrder : ∀ a b,I.valid a=true→I.valid b=true→
    (Key.LT (encode a) (encode b)↔I.before a b=true)

theorem Encoding.inj {I:Index}(e:Encoding I){a b:Nat}(ha:I.valid a=true)(hb:I.valid b=true)
    (h:e.encode a=e.encode b):a=b:=by
  have q:=congrArg e.decode h
  rw [e.exactInverse a ha,e.exactInverse b hb] at q
  exact Option.some.inj q

def Encoding.domain {I:Index}(e:Encoding I)(k:Key):Bool:=
  match e.decode k with
  | none=>false
  | some n=>I.valid n && decide (e.encode n=k)

theorem Encoding.domainExact {I:Index}(e:Encoding I)(k:Key):
    e.domain k=true↔∃ n,I.valid n=true∧e.encode n=k:=by
  constructor
  · intro h
    cases q:e.decode k with
    | none=>simp [domain,q] at h
    | some n=>exact ⟨n,(by simpa [domain,q] using h)⟩
  · rintro ⟨n,hn,rfl⟩
    simp [domain,e.exactInverse n hn,hn]

/-- The literal PR comparator is independent of the encoding/decoding
functions and of source expression evaluation. -/
theorem Encoding.numericOrder {I:Index}(e:Encoding I)(a b:Nat)
    (ha:I.valid a=true)(hb:I.valid b=true):
    test positionComparePR (e.encode a).code (e.encode b).code=1↔I.before a b=true:=by
  rw [positionCompareExact,e.exactOrder a b ha hb]

def zeroIndex:Index:=⟨fun n=>n=0,fun _ _=>false,0,0⟩
def oneIndex:Index:=⟨fun n=>n≤1,fun a b=>a<b,0,1⟩

def zeroEncoding:Encoding zeroIndex where
  encode _:=Z
  decode k:=if k=Z then some 0 else none
  exactInverse n hn:=by simp [zeroIndex] at hn;subst n;simp
  syntactic _ _:=rfl
  exactOrder _ _ _ _:=by simp [zeroIndex,Key.irrefl]

def oneEncoding:Encoding oneIndex where
  encode n:=if n=0 then Z else S
  decode k:=if k=Z then some 0 else if k=S then some 1 else none
  exactInverse n hn:=by
    have h:n≤1:=by simpa [oneIndex] using hn
    have q:n=0∨n=1:=by omega
    rcases q with rfl|rfl <;>rfl
  syntactic n hn:=by split <;>rfl
  exactOrder a b ha hb:=by
    have h:a≤1:=by simpa [oneIndex] using ha
    have k:b≤1:=by simpa [oneIndex] using hb
    have ha':a=0∨a=1:=by omega
    have hb':b=0∨b=1:=by omega
    rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl <;>simp [oneIndex,Key.irrefl]
    · exact Key.LT.tag (by change 0<1;decide)
    · intro h;exact Nat.not_succ_le_zero _ h.tagLE

open Aperture.Batch (encode decode decoded encoded)

def sumIndex (I J:Index):Index where
  valid n:=
    let p:=decode n
    if p.1=0 then I.valid p.2
    else if p.1=1 then J.valid p.2&&decide (p.2≠J.bottom) else false
  before a b:=
    let x:=decode a
    let y:=decode b
    if x.1<y.1 then true
    else if x.1≠y.1 then false
    else if x.1=0 then I.before x.2 y.2 else J.before x.2 y.2
  bottom:=encode 0 I.bottom
  top:=if J.bottom=J.top then encode 0 I.top else encode 1 J.top

def sumEncode {I J:Index}(e:Encoding I)(f:Encoding J)(n:Nat):Key:=
  let p:=decode n
  if p.1=0 then L (e.encode p.2) else R (f.encode p.2)

def sumDecode {I J:Index}(e:Encoding I)(f:Encoding J):Key→Option Nat
 | .pair 2 k (.atom 0)=>(e.decode k).map (encode 0)
 | .pair 3 k (.atom 0)=>(f.decode k).map (encode 1)
 | _=>none

theorem sumValidCases {I J:Index}{n:Nat}(h:(sumIndex I J).valid n=true):
    ((decode n).1=0∧I.valid (decode n).2=true)∨
    ((decode n).1=1∧J.valid (decode n).2=true∧(decode n).2≠J.bottom):=by
  change (if (decode n).1=0 then I.valid (decode n).2 else if (decode n).1=1 then J.valid (decode n).2&&decide ((decode n).2≠J.bottom) else false)=true at h
  split at h
  · rename_i e;exact .inl ⟨e,h⟩
  · split at h
    · rename_i e;simp at h;exact .inr ⟨e,h.1,h.2⟩
    · contradiction

def sumEncoding {I J:Index}(e:Encoding I)(f:Encoding J):Encoding (sumIndex I J) where
  encode:=sumEncode e f
  decode:=sumDecode e f
  exactInverse n hn:=by
    rcases sumValidCases hn with ⟨tag,h⟩|⟨tag,h,_⟩
    · simp only [sumEncode,tag,ite_true,L,sumDecode,e.exactInverse _ h,Option.map_some]
      exact congrArg some (by rw [←tag,encoded])
    · simp only [sumEncode,tag,Nat.one_ne_zero,ite_false,R,sumDecode,f.exactInverse _ h,Option.map_some]
      exact congrArg some (by rw [←tag,encoded])
  syntactic n hn:=by
    rcases sumValidCases hn with ⟨tag,h⟩|⟨tag,h,_⟩
    · simp [sumEncode,tag,L,positionSyntax,e.syntactic _ h]
    · simp [sumEncode,tag,R,positionSyntax,f.syntactic _ h]
  exactOrder a b ha hb:=by
    rcases sumValidCases ha with ⟨ta,ha⟩|⟨ta,ha,_⟩ <;>
      rcases sumValidCases hb with ⟨tb,hb⟩|⟨tb,hb,_⟩
    · simp [sumEncode,sumIndex,ta,tb,compareL,e.exactOrder _ _ ha hb]
    · simp [sumEncode,sumIndex,ta,tb,LBeforeR]
    · simp [sumEncode,sumIndex,ta,tb]
      intro h;have q:=h.tagLE;change 3≤2 at q;omega
    · simp [sumEncode,sumIndex,ta,tb,compareR,f.exactOrder _ _ ha hb]

/-- Orbit uses the actual numerical block tag, with one distinguished
endpoint 0; later member zero tags are omitted. -/
def orbitIndex (I:Nat→Index):Index where
  valid n:=
    if n=0 then true else
    let p:=decode (n-1)
    (I p.1).valid p.2 && (decide (p.1=0)||decide (p.2≠(I p.1).bottom))
  before a b:=
    if a=0 then false else if b=0 then true else
    let x:=decode (a-1)
    let y:=decode (b-1)
    if x.1<y.1 then true else if x.1≠y.1 then false else (I x.1).before x.2 y.2
  bottom:=encode 0 (I 0).bottom+1
  top:=0

def orbitEncode {I:Nat→Index}(e:∀ i,Encoding (I i))(n:Nat):Key:=
  if n=0 then BTop else
    let p:=decode (n-1)
    B p.1 ((e p.1).encode p.2)

def orbitDecode {I:Nat→Index}(e:∀ i,Encoding (I i)):Key→Option Nat
 | .atom 5=>some 0
 | .pair 4 (.atom i) p=>((e i).decode p).map (fun n=>encode i n+1)
 | _=>none

theorem orbitValid {I:Nat→Index}{n:Nat}(hn:(orbitIndex I).valid (n+1)=true):
    (I (decode n).1).valid (decode n).2=true:=by
  simp [orbitIndex] at hn
  exact hn.1

def orbitEncoding {I:Nat→Index}(e:∀ i,Encoding (I i)):Encoding (orbitIndex I) where
  encode:=orbitEncode e
  decode:=orbitDecode e
  exactInverse n hn:=by
    cases n with
    | zero=>rfl
    | succ n=>
      have h:=orbitValid hn
      simp [orbitEncode,B,orbitDecode,(e _).exactInverse _ h,encoded]
  syntactic n hn:=by
    cases n with
    | zero=>rfl
    | succ n=>
      simp [orbitEncode,B,positionSyntax,(e _).syntactic _ (orbitValid hn)]
  exactOrder a b ha hb:=by
    cases a with
    | zero=>
      cases b with
      | zero=>simp [orbitEncode,orbitIndex,Key.irrefl]
      | succ b=>
        simp [orbitEncode,orbitIndex]
        intro h;have h:=h.tagLE;change 5≤4 at h;omega
    | succ a=>
      cases b with
      | zero=>simp [orbitEncode,orbitIndex,BBeforeTop]
      | succ b=>
        simp only [orbitEncode,orbitIndex,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,compareB]
        by_cases h:(decode a).1=(decode b).1
        · simp [h]
          rw [h]
          exact (e (decode b).1).exactOrder _ _ (by simpa only [h] using orbitValid ha) (orbitValid hb)
        · simp [h]

/-- Pointwise transport of a local fundamental sequence, including its
strictness and coverage of each strict predecessor. -/
theorem transportFundamental {I:Index}(e:Encoding I)(s:Nat→Nat)(a:Nat)
    (ha:I.valid a=true)(hs:∀ n,I.valid (s n)=true∧I.before (s n) a=true)
    (cov:∀ b,I.valid b=true→I.before b a=true→∃ n,I.before b (s n)=true):
    (∀ n,e.domain (e.encode (s n))=true∧Key.LT (e.encode (s n)) (e.encode a))∧
    (∀ k,e.domain k=true→Key.LT k (e.encode a)→∃ n,Key.LT k (e.encode (s n))) :=by
  constructor
  · intro n
    exact ⟨(e.domainExact _).mpr ⟨s n,(hs n).1,rfl⟩,(e.exactOrder _ _ (hs n).1 ha).mpr (hs n).2⟩
  · intro k hk h
    obtain ⟨b,hb,rfl⟩:=(e.domainExact _).mp hk
    obtain ⟨n,hn⟩:=cov b hb ((e.exactOrder b a hb ha).mp h)
    exact ⟨n,(e.exactOrder _ _ hb (hs n).1).mpr hn⟩

#print axioms sumEncoding
#print axioms orbitEncoding
#print axioms transportFundamental
end NativeLongAsk.OrderSemantic.OrbitPosition
