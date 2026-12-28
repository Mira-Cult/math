import GradedClocks.Internal.ApertureGradedLinkCode

namespace Aperture.Graded.Code
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code hiding base flags link liftCode liftExact gapCode gapExact testFlag lookup
  liftedLookup lookupExact getCode getExact Transition legalLoop legalCode legalCodeExact

abbrev V := Box Nat Nat

-- A cached summary contains the colour, age and original payload.
def summary (c i u : Nat) := encode c (encode i u) + 1

def shifted (m : Link) (r : Bool) (v : Nat) :=
  if v = 0 then 0 else
    let c := (decode (v-1)).1
    let data := (decode (v-1)).2
    match m.get r c (decode data).1 with
    | none => 0
    | some j =>
      if c != 0 && m.get r (c-1) 0 != some 0 then 0 else summary c j (decode data).2

def shiftSummary (m r v : E) :=
  let c := hd v
  let j := getCode r c m (left (tl v))
  let keep := consCode c (pair (one pred j) (right (tl v)))
  let z : E := constant 0
  chooseZero v z (chooseZero j z (chooseZero c keep
    (eqIf (getCode r (one pred c) m z) (constant 1) keep z)))

theorem shiftExact {m r : E} {s l b} (hm : unary m s = link l)
    (hr : unary r s = bit b) (v : E) :
    unary (shiftSummary m r v) s = shifted l b (unary v s) := by
  have support := getExact (s := s) hr (predEq (hd v) s) hm
    (i := constant 0) (j := 0) (constEq 0 s)
  have hg := getExact hr (hdEq v s) hm (i := left (tl v)) rfl
  simp only [hdEq,leftEq,tlEq] at support hg
  simp only [shiftSummary,zeroEq,ifEq,support,constEq,consEq,pairEq,predEq,shifted,hg,
    hdEq,rightEq,tlEq]
  split
  · rfl
  · generalize (decode (unary v s - 1)).1 = c
    generalize (decode (decode (unary v s - 1)).2).1 = i
    cases l.get b c i with
    | none => rfl
    | some j =>
      cases l.get b (c-1) 0 with
      | none => cases c <;> simp [opt,summary]
      | some m => cases c <;> cases m <;> simp [opt,summary]

def frame (tag args : Nat) (cache := 0) := encode (encode tag args) cache

def box : V → Nat
  | .dot => frame 0 0 (summary 0 0 (frame 1 0))
  | .endMark => frame 1 0
  | .gate x => frame 2 (box x)
  | .tag c i u => frame 3 (summary c i (box u)) (summary c i (box u))
  | .clos p l => frame 4 (encode p (encode l.length (pack (l.map box))))
  | .arr u v z r f => frame 5 (encode u (encode v (encode z (encode (bit r) (box f)))))
  | .pair u z r f => frame 6 (encode u (encode z (encode (bit r) (box f))))
  | .num n b => frame 7 (encode n (bit b))
  | .iter n f => frame 8 (encode n (box f))
  | .guard h m r f =>
    frame 9 (encode h (encode (link m) (encode (bit r) (box f))))
      (shifted m r (decode (box f)).2)

def cache : Option (Nat × Nat × V) → Nat
  | none => 0
  | some (c,i,u) => summary c i (box u)

theorem cacheExact (v : V) : (decode (box v)).2 = cache (atom v) := by
  cases v with
  | guard h m r f =>
    rw [box,frame,decoded,cacheExact f,atom]
    cases atom f with
    | none => rfl
    | some t =>
      obtain ⟨c,i,u⟩ := t
      simp only [cache,summary,shifted,decoded,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
        Option.bind_eq_bind,Option.bind_some]
      cases m.get r c i with
      | none => rfl
      | some j =>
        simp only [Option.bind_some]
        split <;> rfl
  | _ => simp [box,frame,decoded,cache,atom]

def make (tag : Nat) (args : E) (v : E := constant 0) := pair (pair (constant tag) args) v
def makeGuard (h m r f : E) :=
  make 9 (pair h (pair m (pair r f))) (shiftSummary m r (right f))

theorem guardExact {m r f : E} {s l b v} (hm : unary m s = link l)
    (hr : unary r s = bit b) (hf : unary f s = box v) (h : E) :
    unary (makeGuard h m r f) s = box (.guard (unary h s) l b v) := by
  rw [makeGuard,make,pairEq,shiftExact hm hr]
  simp only [clock_code,hm,hr,hf,box,frame]

def protect (d : Nat) (f : E) :=
  makeGuard (constant d) (constant (link (.shift 0))) (constant 0) f

theorem protectExact {f : E} {s v} (hf : unary f s = box v) (d : Nat) :
    unary (protect d f) s = box (wrap d v) := by
  rw [protect,guardExact (constEq (link (.shift 0)) s)
    (b := false) (constEq 0 s) hf,constEq,wrap]

def pool (l : List V) := encode l.length (pack (l.map box))
def prepend (x l : E) := pair (inc (left l)) (consCode x (right l))

theorem prependExact {x l : E} {s v vs} (hx : unary x s = box v) (hl : unary l s = pool vs) :
    unary (prepend x l) s = pool (v::vs) := by
  simp only [prepend,clock_code,hx,hl,pool,List.length_cons,List.map_cons,pack]

def moveSlot (d : Nat) := makeGuard (constant d) (constant (link (.shift 1)))
    (constant 0) (.proj 0)

def movePool (d : Nat) (l : E) :=
  pair (left l) (two (mapCode (moveSlot d)) (left l) (right l))

theorem moveExact (d : Nat) {l : E} {s vs} (hl : unary l s = pool vs) :
    unary (movePool d l) s = pool (vs.map (.guard d (.shift 1) false)) := by
  have per (x : V) : unary (moveSlot d) (box x) = box (.guard d (.shift 1) false x) := by
    rw [moveSlot,guardExact (constEq (link (.shift 1)) _) (b := false)
      (constEq 0 _) (v := x) (varEq _),constEq]
  have map := runMap (moveSlot d) (vs.map box)
  rw [List.length_map] at map
  have evalTwo (g : PR 2) (x y : E) :
      unary (two g x y) s = test g (unary x s) (unary y s) := runTwo _ _ _ _
  simp only [movePool,pairEq,evalTwo,leftEq,rightEq,hl,pool,decoded,map,List.length_map,
    List.map_map,Function.comp_def,per]

#print axioms cacheExact
#print axioms moveExact
end Aperture.Graded.Code
