import GradedClocks.ClosedOpening.Numerical.Interface

/-!
# Executing the encoded Build and Wire decisions

Search terms · captured pool | suspended Second frame | Wire hit |
illegal digit | terminal refusal | full stencil

Both callbacks return zero for rejection. The two instructions have
different consequences. A refused Build consumes the digit and returns
the code for a blocked state. A refused Wire has no successor.
-/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical
open Aperture.Bridge Aperture.KB
open Aperture.Batch hiding bit
open Aperture.Code hiding link gapCode gapExact
open Aperture.Graded.Code

def buildMacro (d : Nat) (x k l result : E) : E :=
  let tag := hd result
  let arg := tl result
  let build (q tail : E) := ret x (Graded.Code.push 1 (pair q l) tail)
  chooseZero result block
    (chooseZero tag (readPool l arg k)
      (eqIf tag (constant 1) (ret (protect d (make 4 (pair arg l))) k)
        (eqIf tag (constant 2) (build (left arg) (Graded.Code.push 2 (pair (right arg) l) k))
          (eqIf tag (constant 3)
            (build (left arg) (Graded.Code.push 5 (constant 0)
              (Graded.Code.push 7 (pair (right arg) (pair (constant 0) (constant 0))) k)))
            (build arg (Graded.Code.push 5 (constant 0)
              (Graded.Code.push 6 (pair (constant d) (pair (constant (link (gap 1))) (constant 1))) k)))))))

theorem buildMacro_exact {n d s a : Nat} {x k l result : E}
    {v : Cell} {ks : List Frame} {q : Plan} {vs : List Cell}
    (hx : unary x s = box (payload.box v)) (hk : unary k s = stack (ks.map payload.frame))
    (hl : unary l s = pool (vs.map payload.box))
    (he : unary result s = buildAnswer (q.build n d vs.length a)) :
    unary (buildMacro d x k l result) s =
      optionStateCode (next n d a (.run v (.build q vs :: ks))) := by
  cases h : q.build n d vs.length a with
  | none =>
    rw [refuse a v ks h]
    simp only [buildMacro,zeroEq,he,h,buildAnswer,ite_true,block,constEq]
    rfl
  | some m =>
    simp only [next,legalDigit,ite_true,step,board,h,Option.getD_some,optionStateCode,stateCode]
    cases m <;>
      simp (config := { decide := true }) only
        [buildMacro,clock_code,he,h,buildAnswer,moveCode,readExact hl hk,hx,hk,hl]
    · simp only [pick,List.getElem?_map]
      rename_i i
      cases vs[i]? <;> rfl
    · simp only [wrap,Relabel.state,Relabel.box,Relabel.each,state,box]
      rfl
    all_goals rfl

def wireMacro (d : Nat) (x k z r result : E) : E :=
  let tag := hd result
  let arg := tl result
  let data := pair z (pair r x)
  chooseZero result (constant 0)
    (chooseZero tag (ret (makeGuard (constant d) (gapCode z) (neg r) x) k)
      (eqIf tag (constant 1) (hitCode d arg x k z r)
        (eqIf tag (constant 2)
          (ret (protect d (make 5 (pair (left arg) (pair (right arg) data)))) k)
          (ret (protect d (make 6 (pair arg data))) k))))

theorem wireMacro_exact {n d s a : Nat} {x k z r result : E}
    {v : Cell} {ks : List Frame} {w : Raw.Stencil 0} {i : Nat} {b : Bool}
    (hx : unary x s = box (payload.box v)) (hk : unary k s = stack (ks.map payload.frame))
    (hz : unary z s = i) (hr : unary r s = bit b)
    (he : unary result s = wireAnswer w a) :
    unary (wireMacro d x k z r result) s =
      optionStateCode (next n d a (.run v (.wire w i b :: ks))) := by
  by_cases ha : a = Raw.wireCode w
  · have rev : unary (neg r) s = bit (!b) := by rw [negEq,hr,negBit]
    have blank := guardExact (gapExact z s) rev hx (constant d)
    simp only [wireAnswer,ite_eq_left ha] at he
    simp only [next,legalDigit,decide_eq_true_eq,ite_eq_left ha,step,board,optionStateCode,stateCode]
    cases hw : Raw.decide w <;>
      simp (config := { decide := true }) only
        [wireMacro,clock_code,he,hw,decisionCode,blank,hitExact d _ hx hk hr,hx,hk,hz,hr]
    · rfl
    · rw [Relabel.transfer]
    all_goals simp only [wrap,Relabel.state,Relabel.box,state,box] <;> rfl
  · simp only [wireAnswer,ite_eq_right ha] at he
    simp only [wireMacro,zeroEq,he,ite_true,constEq,next,legalDigit,decide_eq_true_eq,ite_eq_right ha,
      optionStateCode]

/-! ## Instructions that transport opaque payloads

Search terms · atom cache | guard shift | pool map | instruction stack

The same relabel acts on live data, on data saved in frames, and on
the original box returned by a successful atom lookup.
-/
namespace Opaque
variable {P W : Type} (e : Relabel P W Nat Nat) {s : Nat}
  {v : Box P W} {vs : List (Box P W)} {ks : List (Op P W)} {x l k : E}

theorem cacheExact (v : Box P W) :
    (decode (box (e.box v))).2 = match atom v with
    | none => 0
    | some (c,i,u) => summary c i (box (e.box u)) := by
  rw [Graded.Code.cacheExact,e.address]
  cases atom v with
  | none => rfl
  | some t => obtain ⟨_,_,_⟩ := t; rfl

theorem guardExact {m r : E} {u : Link} {b : Bool}
    (hm : unary m s = link u) (hr : unary r s = bit b)
    (hx : unary x s = box (e.box v)) (h : E) :
    unary (makeGuard h m r x) s = box (e.box (.guard (unary h s) u b v)) := by
  rw [Graded.Code.guardExact hm hr hx,Relabel.box]

theorem protectExact (hx : unary x s = box (e.box v)) (d : Nat) :
    unary (protect d x) s = box (e.box (wrap d v)) := by
  rw [Graded.Code.protectExact hx,wrap,wrap,Relabel.box]

theorem prependExact (hx : unary x s = box (e.box v))
    (hl : unary l s = pool (vs.map e.box)) :
    unary (prepend x l) s = pool ((v :: vs).map e.box) :=
  Graded.Code.prependExact hx hl

theorem moveExact (d : Nat) (hl : unary l s = pool (vs.map e.box)) :
    unary (movePool d l) s = pool ((vs.map (.guard d (.shift 1) false)).map e.box) := by
  rw [Graded.Code.moveExact d hl]
  simp only [List.map_map,Function.comp_def,Relabel.box]

theorem retExact (hx : unary x s = box (e.box v))
    (hk : unary k s = stack (ks.map e.frame)) :
    unary (ret x k) s = state (e.state (.run v ks)) + 1 := by
  rw [retEq,hx,hk,Relabel.state,state]

theorem pushExact {op : Op P W} {t : Nat} {data : E}
    (h : encode t (unary data s) = instr (e.frame op))
    (hk : unary k s = stack (ks.map e.frame)) :
    unary (Graded.Code.push t data k) s = stack ((op :: ks).map e.frame) := by
  rw [pushEq,h,hk,List.map_cons,stackCons]

end Opaque
end Aperture.Graded.Port.Numerical
