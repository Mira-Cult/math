
import ParameterFreeReaders.NamedTypes

namespace ParameterFreeReaders.RowReaders
open Ty Term

def J (A : Ty) : Ty := .arr (.arr A .nat) .nat

def H (B L Y : Ty) : Ty := .arr .nat (.arr B (.arr L Y))
def C (B L Y : Ty) : Ty := .arr .nat (.arr B (.arr (H B L Y) Y))
def P (B L : Ty) : Ty := .all (.arr (C B L (J (.var 0))) (J (.var 0)))
def W (B L : Ty) : Ty := J (P B L)

theorem J_pf {A} (h : A.parameterFree) : (J A).parameterFree := ⟨⟨h,True.intro⟩,True.intro⟩
theorem H_pf {B L Y} (b : B.parameterFree) (l : L.parameterFree)
    (y : Y.parameterFree) : (H B L Y).parameterFree := ⟨True.intro,b,l,y⟩
theorem C_pf {B L Y} (b : B.parameterFree) (l : L.parameterFree)
    (y : Y.parameterFree) : (C B L Y).parameterFree := ⟨True.intro,b,H_pf b l y,y⟩

theorem J_closed {A n} (h : A.closedAt n) : (J A).closedAt n := ⟨⟨h,True.intro⟩,True.intro⟩
theorem H_closed {B L Y n} (b : B.closedAt n) (l : L.closedAt n)
    (y : Y.closedAt n) : (H B L Y).closedAt n := ⟨True.intro,b,l,y⟩
theorem C_closed {B L Y n} (b : B.closedAt n) (l : L.closedAt n)
    (y : Y.closedAt n) : (C B L Y).closedAt n := ⟨True.intro,b,H_closed b l y,y⟩

theorem P_closed {B L} (b : B.closedAt 0) (l : L.closedAt 0) : (P B L).closedAt 0 :=
  ⟨C_closed (Ty.closed_mono b (by decide)) (Ty.closed_mono l (by decide))
    (J_closed (by simp [Ty.closedAt])),J_closed (by simp [Ty.closedAt])⟩

theorem P_pf {B L} (b : B.closedAt 0) (l : L.closedAt 0)
    (bp : B.parameterFree) (lp : L.parameterFree) : (P B L).parameterFree :=
  ⟨(P_closed b l),C_pf bp lp (J_pf True.intro),J_pf True.intro⟩

def app2 (t a b : Term) : Term := .app (.app t a) b
def app3 (t a b c : Term) : Term := .app (app2 t a b) c

/-- The row-closure realizer printed in Article 6. De Bruijn term
indices are resolved by the actual typing judgment below. -/
def closureTerm : Term :=
  let callback : Term := .lam (app2 (.spec (.var 0)) (.var 5) (.var 1))
  let predecessors : Term := .lam (.lam (.lam (.lam
    (.app (app3 (.var 6) (.var 3) (.var 2) (.var 1)) callback))))
  let poly : Term := .gen (.lam (app3 (.var 0) (.var 4) (.var 3) predecessors))
  .lam (.lam (.lam (.lam (.app (.var 0) poly))))

def ClosureType (B L : Ty) : Ty :=
  .arr .nat (.arr B (.arr (H B L (W B L)) (W B L)))

/-- Specialization of the closed row universal at its bound variable
preserves the paper's parameter-free level. -/
theorem rowInstantiate {B L} (b : B.closedAt 0) (l : L.closedAt 0) (X : Ty) :
    (Ty.arr (C B L (J (.var 0))) (J (.var 0))).instantiate X =
      .arr (C B L (J X)) (J X) := by
  simp only [Ty.instantiate,Ty.subst,C,H,J]
  rw [Ty.subst_closed _ b,Ty.subst_closed _ l]

theorem closureTypePF {B L} (b : B.closedAt 0) (l : L.closedAt 0)
    (bp : B.parameterFree) (lp : L.parameterFree) : (ClosureType B L).parameterFree := by
  have wp := J_pf (P_pf b l bp lp)
  exact ⟨True.intro,bp,H_pf bp lp wp,wp⟩

#print axioms P_pf
#print axioms rowInstantiate

end ParameterFreeReaders.RowReaders



namespace ParameterFreeReaders.RowReaders

/-- The closed-polymorphic row constructor is an actual typed reader,
not an added instruction or proof checker. -/
theorem closureTyped {B L : Ty} (b : B.closedAt 0) (l : L.closedAt 0)
    (bp : B.parameterFree) (lp : L.parameterFree) :
    Typed [] closureTerm (ClosureType B L) := by
  let P' := P B L
  let W' := W B L
  let H' := H B L W'
  let X := Ty.var 0
  let Q := C B L (J X)
  let Γ := [Ty.arr P' .nat,H',B,.nat]
  let Γq := Q::Γ
  let Γw := Ty.arr X .nat::L::B::Ty.nat::Γq
  have pp : P'.parameterFree := P_pf b l bp lp
  have wp : W'.parameterFree := J_pf pp
  have hp : H'.parameterFree := H_pf bp lp wp
  have pc : P'.closedAt 0 := P_closed b l
  have wc : W'.closedAt 0 := J_closed pc
  have hc : H'.closedAt 0 := H_closed b l wc
  have qp : Q.parameterFree := C_pf bp lp (J_pf (by trivial))
  have xp : X.parameterFree := by trivial
  have sub : (Ty.arr (C B L (J (.var 0))) (J (.var 0))).instantiate X =
      .arr Q (J X) := rowInstantiate b l X
  have ha : Typed (P'::Γw) (.var 0) P' := .var rfl pp
  have hspec : Typed (P'::Γw) (.spec (.var 0)) (.arr Q (J X)) := by
    rw [← sub]
    apply Typed.spec xp
    · rw [sub]; exact ⟨qp,J_pf xp⟩
    · exact ha
  have hq : Typed (P'::Γw) (.var 5) Q := .var rfl qp
  have hk : Typed (P'::Γw) (.var 1) (.arr X .nat) := .var rfl ⟨xp,True.intro⟩
  let cb : Term := .lam (app2 (.spec (.var 0)) (.var 5) (.var 1))
  let preBody : Term := .app (app3 (.var 6) (.var 3) (.var 2) (.var 1)) cb
  let pre : Term := .lam (.lam (.lam (.lam preBody)))
  let body : Term := app3 (.var 0) (.var 4) (.var 3) pre
  let polyTerm : Term := .gen (.lam body)
  have callback : Typed Γw cb (.arr P' .nat) := .lam pp (.app (.app hspec hq) hk)
  have hh : Typed Γw (.var 6) H' := .var rfl hp
  have hu : Typed Γw (.var 3) .nat := .var rfl True.intro
  have hb' : Typed Γw (.var 2) B := .var rfl bp
  have hl : Typed Γw (.var 1) L := .var rfl lp
  have hbody : Typed Γw preBody .nat := .app (.app (.app (.app hh hu) hb') hl) callback
  have pred : Typed Γq pre (H B L (J X)) :=
    .lam True.intro (.lam bp (.lam lp (.lam ⟨xp,True.intro⟩ hbody)))
  have q : Typed Γq (.var 0) Q := .var rfl qp
  have v : Typed Γq (.var 4) .nat := .var rfl True.intro
  have bv : Typed Γq (.var 3) B := .var rfl bp
  have cbody : Typed Γq body (J X) := .app (.app (.app q v) bv) pred
  have ctxEq : Γ.map (Ty.rename Nat.succ) = Γ := by
    simp [Γ,Ty.rename,Ty.rename_closed _ pc,Ty.rename_closed _ hc,Ty.rename_closed _ b]
  have poly : Typed Γ polyTerm P' := by
    apply Typed.gen pc
    rw [ctxEq]
    exact .lam qp cbody
  have k : Typed Γ (.var 0) (.arr P' .nat) := .var rfl ⟨pp,True.intro⟩
  exact .lam True.intro (.lam bp (.lam hp (.lam ⟨pp,True.intro⟩ (.app k poly))))

#print axioms closureTyped

end ParameterFreeReaders.RowReaders



namespace ParameterFreeReaders.RowReaders

def LeastnessType (B L A : Ty) : Ty :=
  .arr (.arr (J A) A) (.arr (C B L A) (.arr (W B L) A))

/-- Realizer of row leastness with an explicit stability map J(A)→A.
The old row binder is opened at A and its predecessor map stabilized. -/
def leastnessTerm : Term :=
  let pred : Term := .lam (.lam (.lam (.app (.var 11) (app3 (.var 4) (.var 2) (.var 1) (.var 0)))))
  let converted : Term := .lam (.lam (.lam (.lam
    (.app (.var 0) (app3 (.var 7) (.var 3) (.var 2) pred)))))
  let callback : Term := .lam (app2 (.spec (.var 0)) converted (.var 1))
  .lam (.lam (.lam (.app (.var 2) (.lam (.app (.var 1) callback)))))

theorem leastnessTyped {B L A : Ty} (b : B.closedAt 0) (l : L.closedAt 0)
    (bp : B.parameterFree) (lp : L.parameterFree) (ap : A.parameterFree) :
    Typed [] leastnessTerm (LeastnessType B L A) := by
  let JA := J A
  let P' := P B L
  let W' := W B L
  let CT := C B L A
  let CJ := C B L JA
  let HJ := H B L JA
  let HA := H B L A
  let S := Ty.arr JA A
  let K := Ty.arr A .nat
  let Γ := [W',CT,S]
  let Γk := K::Γ
  let Γa := P'::Γk
  let Γc := K::HJ::B::Ty.nat::Γa
  let Γp := L::B::Ty.nat::Γc
  have jap : JA.parameterFree := J_pf ap
  have pp : P'.parameterFree := P_pf b l bp lp
  have wp : W'.parameterFree := J_pf pp
  have ctp : CT.parameterFree := C_pf bp lp ap
  have cjp : CJ.parameterFree := C_pf bp lp jap
  have hjp : HJ.parameterFree := H_pf bp lp jap
  have sp : S.parameterFree := ⟨jap,ap⟩
  have kp : K.parameterFree := ⟨ap,True.intro⟩
  let predBody : Term := .app (.var 11) (app3 (.var 4) (.var 2) (.var 1) (.var 0))
  let pred : Term := .lam (.lam (.lam predBody))
  let convBody : Term := .app (.var 0) (app3 (.var 7) (.var 3) (.var 2) pred)
  let converted : Term := .lam (.lam (.lam (.lam convBody)))
  let cb : Term := .lam (app2 (.spec (.var 0)) converted (.var 1))
  have stp : Typed Γp (.var 11) S := .var rfl sp
  have hp : Typed Γp (.var 4) HJ := .var rfl hjp
  have up : Typed Γp (.var 2) .nat := .var rfl True.intro
  have b'p : Typed Γp (.var 1) B := .var rfl bp
  have lp' : Typed Γp (.var 0) L := .var rfl lp
  have predT : Typed Γc pred HA :=
    .lam True.intro (.lam bp (.lam lp (.app stp (.app (.app (.app hp up) b'p) lp'))))
  have step : Typed Γc (.var 7) CT := .var rfl ctp
  have vc : Typed Γc (.var 3) .nat := .var rfl True.intro
  have bc : Typed Γc (.var 2) B := .var rfl bp
  have kc : Typed Γc (.var 0) K := .var rfl kp
  have convT : Typed Γa converted CJ :=
    .lam True.intro (.lam bp (.lam hjp (.lam kp (.app kc (.app (.app (.app step vc) bc) predT)))))
  have sub : (Ty.arr (C B L (J (.var 0))) (J (.var 0))).instantiate A =
      .arr CJ JA := rowInstantiate b l A
  have aspec : Typed Γa (.spec (.var 0)) (.arr CJ JA) := by
    rw [← sub]
    apply Typed.spec ap
    · rw [sub]; exact ⟨cjp,jap⟩
    · exact .var rfl pp
  have ka : Typed Γa (.var 1) K := .var rfl kp
  have cbT : Typed Γk cb (.arr P' .nat) := .lam pp (.app (.app aspec convT) ka)
  have wk : Typed Γk (.var 1) W' := .var rfl wp
  have st : Typed Γ (.var 2) S := .var rfl sp
  exact .lam sp (.lam ctp (.lam wp (.app st (.lam kp (.app wk cbT)))))

#print axioms leastnessTyped

end ParameterFreeReaders.RowReaders



namespace ParameterFreeReaders.RowReaders

def stBot : Term := .lam (.app (.var 0) (.lam (.var 0)))

def stJ : Term := .lam (.lam (.app (.var 1) (.lam (.app (.var 0) (.var 1)))))

def stArrow : Term :=
  .lam (.lam (.lam (.app (.var 2)
    (.lam (.app (.var 2) (.lam (.app (.var 1) (.app (.var 0) (.var 2)))))))))

theorem stBotTyped : Typed [] stBot (.arr (J .nat) .nat) := by
  exact .lam (J_pf True.intro) (.app (.var rfl (J_pf True.intro))
    (.lam True.intro (.var rfl True.intro)))

theorem stJTyped {A : Ty} (h : A.parameterFree) :
    Typed [] stJ (.arr (J (J A)) (J A)) := by
  have ja : (J A).parameterFree := J_pf h
  have ka : (Ty.arr A .nat).parameterFree := ⟨h,True.intro⟩
  exact .lam (J_pf ja) (.lam ka
    (.app (.var rfl (J_pf ja))
      (.lam ja (.app (.var rfl ja) (.var rfl ka)))))

theorem stArrowTyped {A B : Ty} (ha : A.parameterFree) (hb : B.parameterFree) :
    Typed [] stArrow (.arr (.arr (J B) B) (.arr (J (.arr A B)) (.arr A B))) := by
  have jab : (J (.arr A B)).parameterFree := J_pf ⟨ha,hb⟩
  have jp : (J B).parameterFree := J_pf hb
  have stp : (Ty.arr (J B) B).parameterFree := ⟨jp,hb⟩
  have kp : (Ty.arr B .nat).parameterFree := ⟨hb,True.intro⟩
  exact .lam stp (.lam jab (.lam ha
    (.app (.var rfl stp)
      (.lam kp (.app (.var rfl jab)
        (.lam ⟨ha,hb⟩ (.app (.var rfl kp) (.app (.var rfl ⟨ha,hb⟩) (.var rfl ha)))))))))

#print axioms stBotTyped
#print axioms stJTyped
#print axioms stArrowTyped

end ParameterFreeReaders.RowReaders

