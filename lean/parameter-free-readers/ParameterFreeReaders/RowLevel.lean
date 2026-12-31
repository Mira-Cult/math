import ParameterFreeReaders.LogicLevel

namespace ParameterFreeReaders.RowReaders

theorem P_level (B L : Ty) :
    (P B L).level = max B.level L.level + 1 := by
  simp [P,C,H,J,Ty.level]
  exact Nat.max_eq_right (Nat.le_max_left _ _)

theorem P_atLevel {m B L} (bc : B.closedAt 0) (lc : L.closedAt 0)
    (bp : AtLevel m B) (lp : AtLevel m L) (h : max B.level L.level+1≤m) :
    AtLevel m (P B L) :=
  ⟨P_pf bc lc bp.1 lp.1,by rw [P_level]; exact h⟩

theorem closureLevelTyped {m : Nat} {B L : Ty} (b : B.closedAt 0) (l : L.closedAt 0)
    (bp : AtLevel m B) (lp : AtLevel m L) (hlvl : max B.level L.level+1≤m) :
    LevelTyped m [] closureTerm (ClosureType B L) := by
  let P' := P B L
  let W' := W B L
  let H' := H B L W'
  let X := Ty.var 0
  let Q := C B L (J X)
  let Γ := [Ty.arr P' .nat,H',B,.nat]
  let Γq := Q::Γ
  let Γw := Ty.arr X .nat::L::B::Ty.nat::Γq
  have pp : AtLevel m P' := P_atLevel b l bp lp hlvl
  have wp : AtLevel m W' := J_atLevel pp
  have hp : AtLevel m H' := H_atLevel bp lp wp
  have pc : P'.closedAt 0 := P_closed b l
  have wc : W'.closedAt 0 := J_closed pc
  have hc : H'.closedAt 0 := H_closed b l wc
  have qp : AtLevel m Q := C_atLevel bp lp (J_atLevel (show AtLevel m (.var 0) from ⟨True.intro,Nat.zero_le _⟩))
  have xp : AtLevel m X := ⟨True.intro,Nat.zero_le _⟩
  have sub : (Ty.arr (C B L (J (.var 0))) (J (.var 0))).instantiate X =
      .arr Q (J X) := rowInstantiate b l X
  have ha : LevelTyped m (P'::Γw) (.var 0) P' := .var rfl pp
  have hspec : LevelTyped m (P'::Γw) (.spec (.var 0)) (.arr Q (J X)) := by
    rw [← sub]
    apply LevelTyped.spec xp
    · rw [sub]; exact (arrowAtLevel qp (J_atLevel xp))
    · exact ha
  have hq : LevelTyped m (P'::Γw) (.var 5) Q := .var rfl qp
  have hk : LevelTyped m (P'::Γw) (.var 1) (.arr X .nat) := .var rfl (arrowAtLevel xp (natAtLevel m))
  let cb : Term := .lam (app2 (.spec (.var 0)) (.var 5) (.var 1))
  let preBody : Term := .app (app3 (.var 6) (.var 3) (.var 2) (.var 1)) cb
  let pre : Term := .lam (.lam (.lam (.lam preBody)))
  let body : Term := app3 (.var 0) (.var 4) (.var 3) pre
  let polyTerm : Term := .gen (.lam body)
  have callback : LevelTyped m Γw cb (.arr P' .nat) := .lam pp (.app (.app hspec hq) hk)
  have hh : LevelTyped m Γw (.var 6) H' := .var rfl hp
  have hu : LevelTyped m Γw (.var 3) .nat := .var rfl (natAtLevel m)
  have hb' : LevelTyped m Γw (.var 2) B := .var rfl bp
  have hl : LevelTyped m Γw (.var 1) L := .var rfl lp
  have hbody : LevelTyped m Γw preBody .nat := .app (.app (.app (.app hh hu) hb') hl) callback
  have pred : LevelTyped m Γq pre (H B L (J X)) :=
    .lam (natAtLevel m) (.lam bp (.lam lp (.lam (arrowAtLevel xp (natAtLevel m)) hbody)))
  have q : LevelTyped m Γq (.var 0) Q := .var rfl qp
  have v : LevelTyped m Γq (.var 4) .nat := .var rfl (natAtLevel m)
  have bv : LevelTyped m Γq (.var 3) B := .var rfl bp
  have cbody : LevelTyped m Γq body (J X) := .app (.app (.app q v) bv) pred
  have ctxEq : Γ.map (Ty.rename Nat.succ) = Γ := by
    simp [Γ,Ty.rename,Ty.rename_closed _ pc,Ty.rename_closed _ hc,Ty.rename_closed _ b]
  have poly : LevelTyped m Γ polyTerm P' := by
    apply LevelTyped.gen pc pp.2
    rw [ctxEq]
    exact .lam qp cbody
  have k : LevelTyped m Γ (.var 0) (.arr P' .nat) := .var rfl (arrowAtLevel pp (natAtLevel m))
  exact .lam (natAtLevel m) (.lam bp (.lam hp (.lam (arrowAtLevel pp (natAtLevel m)) (.app k poly))))


theorem leastnessLevelTyped {m : Nat} {B L A : Ty} (b : B.closedAt 0) (l : L.closedAt 0)
    (bp : AtLevel m B) (lp : AtLevel m L) (hlvl : max B.level L.level+1≤m) (ap : AtLevel m A) :
    LevelTyped m [] leastnessTerm (LeastnessType B L A) := by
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
  have jap : AtLevel m JA := J_atLevel ap
  have pp : AtLevel m P' := P_atLevel b l bp lp hlvl
  have wp : AtLevel m W' := J_atLevel pp
  have ctp : AtLevel m CT := C_atLevel bp lp ap
  have cjp : AtLevel m CJ := C_atLevel bp lp jap
  have hjp : AtLevel m HJ := H_atLevel bp lp jap
  have sp : AtLevel m S := (arrowAtLevel jap (ap))
  have kp : AtLevel m K := (arrowAtLevel ap (natAtLevel m))
  let predBody : Term := .app (.var 11) (app3 (.var 4) (.var 2) (.var 1) (.var 0))
  let pred : Term := .lam (.lam (.lam predBody))
  let convBody : Term := .app (.var 0) (app3 (.var 7) (.var 3) (.var 2) pred)
  let converted : Term := .lam (.lam (.lam (.lam convBody)))
  let cb : Term := .lam (app2 (.spec (.var 0)) converted (.var 1))
  have stp : LevelTyped m Γp (.var 11) S := .var rfl sp
  have hp : LevelTyped m Γp (.var 4) HJ := .var rfl hjp
  have up : LevelTyped m Γp (.var 2) .nat := .var rfl (natAtLevel m)
  have b'p : LevelTyped m Γp (.var 1) B := .var rfl bp
  have lp' : LevelTyped m Γp (.var 0) L := .var rfl lp
  have predT : LevelTyped m Γc pred HA :=
    .lam (natAtLevel m) (.lam bp (.lam lp (.app stp (.app (.app (.app hp up) b'p) lp'))))
  have step : LevelTyped m Γc (.var 7) CT := .var rfl ctp
  have vc : LevelTyped m Γc (.var 3) .nat := .var rfl (natAtLevel m)
  have bc : LevelTyped m Γc (.var 2) B := .var rfl bp
  have kc : LevelTyped m Γc (.var 0) K := .var rfl kp
  have convT : LevelTyped m Γa converted CJ :=
    .lam (natAtLevel m) (.lam bp (.lam hjp (.lam kp (.app kc (.app (.app (.app step vc) bc) predT)))))
  have sub : (Ty.arr (C B L (J (.var 0))) (J (.var 0))).instantiate A =
      .arr CJ JA := rowInstantiate b l A
  have aspec : LevelTyped m Γa (.spec (.var 0)) (.arr CJ JA) := by
    rw [← sub]
    apply LevelTyped.spec ap
    · rw [sub]; exact (arrowAtLevel cjp (jap))
    · exact .var rfl pp
  have ka : LevelTyped m Γa (.var 1) K := .var rfl kp
  have cbT : LevelTyped m Γk cb (.arr P' .nat) := .lam pp (.app (.app aspec convT) ka)
  have wk : LevelTyped m Γk (.var 1) W' := .var rfl wp
  have st : LevelTyped m Γ (.var 2) S := .var rfl sp
  exact .lam sp (.lam ctp (.lam wp (.app st (.lam kp (.app wk cbT)))))


#print axioms closureLevelTyped
#print axioms leastnessLevelTyped

end ParameterFreeReaders.RowReaders

namespace ParameterFreeReaders.ObjectID
open RowReaders

theorem HReverse_atLevel {m B L Y} (bp : AtLevel m B) (lp : AtLevel m L) (yp : AtLevel m Y) :
    AtLevel m (HReverse B L Y) :=
  arrowAtLevel (natAtLevel m) (arrowAtLevel lp (arrowAtLevel bp yp))

theorem CReverse_atLevel {m B L Y} (bp : AtLevel m B) (lp : AtLevel m L) (yp : AtLevel m Y) :
    AtLevel m (CReverse B L Y) :=
  arrowAtLevel (natAtLevel m) (arrowAtLevel bp (arrowAtLevel (HReverse_atLevel bp lp yp) yp))

theorem rowClosureLevelTyped {m : Nat} {B L : Ty}
    (bc : B.closedAt 0) (lc : L.closedAt 0)
    (bp : AtLevel m B) (lp : AtLevel m L) (hlvl : max B.level L.level+1≤m) :
    LevelTyped m [] rowClosureTerm (CReverse B L (W B L)) := by
  let Y := W B L
  let Γ := [HReverse B L Y,B,.nat]
  have yp : AtLevel m Y := J_atLevel (P_atLevel bc lc bp lp hlvl)
  have hp : AtLevel m (HReverse B L Y) := HReverse_atLevel bp lp yp
  have pred : LevelTyped m Γ (.lam (.lam (.lam (app3 (.var 3) (.var 2) (.var 0) (.var 1)))))
      (H B L Y) :=
    .lam (natAtLevel m) (.lam bp (.lam lp (.app (.app (.app (.var rfl hp)
      (.var rfl (natAtLevel m))) (.var rfl lp)) (.var rfl bp))))
  exact .lam (natAtLevel m) (.lam bp (.lam hp
    (.app (.app (.app ((closureLevelTyped bc lc bp lp hlvl).closedInContext Γ)
      (.var rfl (natAtLevel m))) (.var rfl bp)) pred)))

theorem rowLeastnessLevelTyped {m : Nat} {B L A : Ty} {st : Term}
    (bc : B.closedAt 0) (lc : L.closedAt 0) (bp : AtLevel m B)
    (lp : AtLevel m L) (hlvl : max B.level L.level+1≤m) (ap : AtLevel m A)
    (hst : LevelTyped m [] st (.arr (J A) A)) :
    LevelTyped m [] (rowLeastnessTerm st) (.arr (CReverse B L A) (.arr .nat (.arr (W B L) A))) := by
  let Y := W B L
  let Γ := [Y,.nat,CReverse B L A]
  have yp : AtLevel m Y := J_atLevel (P_atLevel bc lc bp lp hlvl)
  have hp : AtLevel m (HReverse B L A) := HReverse_atLevel bp lp ap
  have hc : AtLevel m (H B L A) := H_atLevel bp lp ap
  have cp : AtLevel m (CReverse B L A) := CReverse_atLevel bp lp ap
  let Γh := H B L A::B::Ty.nat::Γ
  have flipPred : LevelTyped m Γh
      (.lam (.lam (.lam (app3 (.var 3) (.var 2) (.var 0) (.var 1)))))
      (HReverse B L A) :=
    .lam (natAtLevel m) (.lam lp (.lam bp
      (.app (.app (.app (.var rfl hc) (.var rfl (natAtLevel m)))
        (.var rfl bp)) (.var rfl lp))))
  have flipStep : LevelTyped m Γ
      (.lam (.lam (.lam (app3 (.var 5) (.var 2) (.var 1)
        (.lam (.lam (.lam (app3 (.var 3) (.var 2) (.var 0) (.var 1)))))))))
      (C B L A) :=
    .lam (natAtLevel m) (.lam bp (.lam hc
      (.app (.app (.app (.var rfl cp) (.var rfl (natAtLevel m))) (.var rfl bp)) flipPred)))
  exact .lam cp (.lam (natAtLevel m) (.lam yp
    (.app (.app (.app ((leastnessLevelTyped bc lc bp lp hlvl ap).closedInContext Γ)
      (hst.closedInContext Γ)) flipStep) (.var rfl yp))))

#print axioms rowClosureLevelTyped
#print axioms rowLeastnessLevelTyped

end ParameterFreeReaders.ObjectID
