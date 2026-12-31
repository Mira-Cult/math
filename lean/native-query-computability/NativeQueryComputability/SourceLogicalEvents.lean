import NativeQueryComputability.SourceCheckEvents
import NativeQueryComputability.FrameAddressMachine

/-! Erasure of the original checked sequent rule constructors to
local events, independent of proof witnesses. These are the local
recipes consumed by a source proof traversal. -/
namespace NativeQuery.SourceLogicalEvents
open Z3Source Aperture.Tier Aperture.Tier.Source
open NativeQuery.SourceCheckEvents NativeQuery.SourcePortMachine
open scoped NativeQuery.AddressedTypeCoding NativeQuery.NativeSyntaxPrimcodable
local infixr:67 " +: " => Frame.push

abbrev Events := List Event

def emitProof {c : Ctx} {L K : List Fm} (d : Proof c L K) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ K) : Events :=
  events (d.typed Δ l k).typing

def emitStable {c : Ctx} {a : Fm} (s : Stable c a) (Δ : Frame c) : Events :=
  events (s.typed Δ).typing

def callE (i j : Nat) : Events := [event 4 none none i j]
def retE (a : Ty) (i : Nat) : Events := [event 0 (direct a) none i]
def lamE (a b : Ty) (body : Events) : Events := body++[event 1 (direct a) (direct b)]
def bindE (a b : Ty) (p q : Events) : Events := p++q++[event 5 (direct a) (direct b)]

variable {c : Ctx} {a b : Fm} {L K : List Fm}

theorem identExact (Δ : Frame c) (l : Ls Δ [a]) (k : Rs Δ [a]) :
    emitProof (ident c a) Δ l k=callE k.top l.top := rfl
theorem bottomExact (Δ : Frame c) (l : Ls Δ [.bot]) (k : Rs Δ []) :
    emitProof (bottom c) Δ l k=retE Ty.ground l.top := rfl
theorem wkLExact (d : Proof c L K) (Δ : Frame c) (l : Ls Δ (a::L)) (k : Rs Δ K) :
    emitProof (wkL a d) Δ l k=emitProof d Δ l.tail k := rfl
theorem wkRExact (d : Proof c L K) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (a::K)) :
    emitProof (wkR a d) Δ l k=emitProof d Δ l k.tail := rfl
theorem ctrLExact (d : Proof c (a::a::L) K) (Δ : Frame c) (l : Ls Δ (a::L)) (k : Rs Δ K) :
    emitProof (ctrL d) Δ l k=emitProof d Δ (.add l.top l.typed l) k := rfl
theorem ctrRExact (d : Proof c L (a::a::K)) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (a::K)) :
    emitProof (ctrR d) Δ l k=emitProof d Δ l (.add k.top k.typed k) := rfl
theorem unfocusLExact {M : List Fm} (i : Nat) (e : insertAt? i a L=some M)
    (d : Proof c (a::L) K) (Δ : Frame c) (l : Ls Δ M) (k : Rs Δ K) :
    emitProof (unfocusL i e d) Δ l k=emitProof d Δ ((Ports.select i a L e).val l) k := rfl
theorem unfocusRExact {M : List Fm} (i : Nat) (e : insertAt? i a K=some M)
    (d : Proof c L (a::K)) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ M) :
    emitProof (unfocusR i e d) Δ l k=emitProof d Δ l ((Ports.select i a K e).val k) := rfl
theorem negLExact (d : Proof c L (a::K)) (Δ : Frame c) (l : Ls Δ (.neg a::L)) (k : Rs Δ K) :
    emitProof (negL d) Δ l k=emitProof d Δ l.tail (.add l.top l.typed k) := rfl
theorem negRExact (d : Proof c (a::L) K) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.neg a::K)) :
    emitProof (negR d) Δ l k=bindE (dual a) Ty.ground
      (lamE (ty a) Ty.ground (emitProof d (ty a+:Δ) (.add 0 rfl (l.up _)) (k.tail.up _)))
      (callE (k.top+1) 0) := rfl
theorem cutExact (d : Proof c L (a::K)) (e : Proof c (a::L) K) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ K) :
    emitProof (cut d e) Δ l k=bindE (dual a) Ty.ground
      (lamE (ty a) Ty.ground (emitProof e (ty a+:Δ) (.add 0 rfl (l.up _)) (k.up _)))
      (emitProof d (dual a+:Δ) (l.up _) (.add 0 rfl (k.up _))) := rfl
theorem impLExact (d : Proof c L (a::K)) (e : Proof c (b::L) K) (Δ : Frame c) (l : Ls Δ (.imp a b::L)) (k : Rs Δ K) :
    emitProof (impL d e) Δ l k=bindE (dual a) Ty.ground
      (lamE (ty a) Ty.ground (bindE (ty b) Ty.ground (callE (l.top+1) 0)
        (emitProof e (ty b+:ty a+:Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _))))
      (emitProof d (dual a+:Δ) (l.tail.up _) (.add 0 rfl (k.up _))) := rfl
theorem realizeExact (s : Stable c a) (d : Proof c L (a::K)) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ K) :
    events (realizeTyped s d Δ l k).typing=
      bindE (jt (ty a)) (ty a)
        (lamE (dual a) Ty.ground (emitProof d (dual a+:Δ) (l.up _) (.add 0 rfl (k.up _))))
        (bindE (sty (ty a)) (ty a) (emitStable s (jt (ty a)+:Δ)) (callE 0 1)) := rfl
theorem impRExact (s : Stable c b) (d : Proof c (a::L) (b::K)) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.imp a b::K)) :
    emitProof (impR s d) Δ l k=bindE (fn (ty a) (ty b)) Ty.ground
      (lamE (ty a) (ty b) (events (realizeTyped s d (ty a+:Δ) (.add 0 rfl (l.up _)) (k.tail.up _)).typing))
      (callE (k.top+1) 0) := rfl

def andOpenE (a b : Ty) (i : Nat) (body : Events) : Events :=
  bindE (fn a (fn b Ty.ground)) Ty.ground
    (lamE a (fn b Ty.ground) (lamE b Ty.ground body)) (callE (i+1) 0)

theorem andL1Exact (d : Proof c (a::L) K) (Δ : Frame c) (l : Ls Δ (.and a b::L)) (k : Rs Δ K) :
    emitProof (andL1 b d) Δ l k=andOpenE (ty a) (ty b) l.top
      (emitProof d (ty b+:ty a+:Δ) (.add 1 rfl ((l.tail.up _).up _)) ((k.up _).up _)) := rfl
theorem andL2Exact (d : Proof c (b::L) K) (Δ : Frame c) (l : Ls Δ (.and a b::L)) (k : Rs Δ K) :
    emitProof (andL2 a d) Δ l k=andOpenE (ty a) (ty b) l.top
      (emitProof d (ty b+:ty a+:Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)) := rfl

def pairE (a b : Ty) (i j : Nat) : Events :=
  lamE (fn a (fn b Ty.ground)) Ty.ground
    (bindE (fn b Ty.ground) Ty.ground (callE 0 (i+1)) (callE 0 (j+2)))

theorem andRExact (d : Proof c L (a::K)) (e : Proof c L (b::K)) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.and a b::K)) :
    emitProof (andR d e) Δ l k=bindE (dual a) Ty.ground
      (lamE (ty a) Ty.ground (bindE (dual b) Ty.ground
        (lamE (ty b) Ty.ground (bindE (ty (.and a b)) Ty.ground
          (pairE (ty a) (ty b) 1 0) (callE (k.top+3) 0)))
        (emitProof e (dual b+:ty a+:Δ) ((l.up _).up _) (.add 0 rfl ((k.tail.up _).up _)))))
      (emitProof d (dual a+:Δ) (l.up _) (.add 0 rfl (k.tail.up _))) := rfl

theorem orLExact (d : Proof c (a::L) K) (e : Proof c (b::L) K) (Δ : Frame c) (l : Ls Δ (.or a b::L)) (k : Rs Δ K) :
    emitProof (orL d e) Δ l k=bindE (dual a) Ty.ground
      (lamE (ty a) Ty.ground (emitProof d (ty a+:Δ) (.add 0 rfl (l.tail.up _)) (k.up _)))
      (bindE (dual b) Ty.ground
        (lamE (ty b) Ty.ground (emitProof e (ty b+:dual a+:Δ) (.add 0 rfl ((l.tail.up _).up _)) ((k.up _).up _)))
        (bindE (fn (dual b) Ty.ground) Ty.ground (callE (l.top+2) 1) (callE 0 1))) := rfl

def injectE (a b : Ty) (i : Nat) := lamE (fn a Ty.ground) (fn (fn b Ty.ground) Ty.ground)
    (lamE (fn b Ty.ground) Ty.ground (callE i 2))

theorem orR1Exact (d : Proof c L (a::K)) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.or a b::K)) :
    emitProof (orR1 b d) Δ l k=bindE (dual a) Ty.ground
      (lamE (ty a) Ty.ground (bindE (ty (.or a b)) Ty.ground (injectE (ty a) (ty b) 1) (callE (k.top+2) 0)))
      (emitProof d (dual a+:Δ) (l.up _) (.add 0 rfl (k.tail.up _))) := rfl
theorem orR2Exact (d : Proof c L (b::K)) (Δ : Frame c) (l : Ls Δ L) (k : Rs Δ (.or a b::K)) :
    emitProof (orR2 a d) Δ l k=bindE (dual b) Ty.ground
      (lamE (ty b) Ty.ground (bindE (ty (.or a b)) Ty.ground (injectE (ty a) (ty b) 0) (callE (k.top+2) 0)))
      (emitProof d (dual b+:Δ) (l.up _) (.add 0 rfl (k.tail.up _))) := rfl

#print axioms andL1Exact
#print axioms andRExact
#print axioms orLExact
#print axioms orR2Exact
#print axioms identExact
#print axioms cutExact
#print axioms impLExact
#print axioms realizeExact
#print axioms impRExact
end NativeQuery.SourceLogicalEvents
