
import ParameterFreeReaders.ChronologicalLevel

namespace ParameterFreeReaders.CPS

/-- Delayed conditional: count zero selects the second thunk, and a
positive count selects the first. Neither branch is run eagerly. -/
def choose (condition yes no : Term) : Term :=
  .app (.recur condition (.lam no.weaken)
    (.lam (.lam (.lam (yes.rename (fun i => i+3)))))) (.num 0)

theorem chooseLevelTyped {m Γ condition yes no A}
    (hc : LevelTyped m Γ condition .nat)
    (hy : LevelTyped m Γ yes A) (hn : LevelTyped m Γ no A) :
    LevelTyped m Γ (choose condition yes no) A := by
  have ha := hy.atLevel
  have thp : AtLevel m (.arr .nat A) := arrowAtLevel (natAtLevel m) ha
  have base : LevelTyped m Γ (.lam no.weaken) (.arr .nat A) :=
    .lam (natAtLevel m) (hn.weakenTerm _)
  have step : LevelTyped m Γ (.lam (.lam (.lam (yes.rename (fun i => i+3)))))
      (.arr .nat (.arr (.arr .nat A) (.arr .nat A))) :=
    .lam (natAtLevel m) (.lam thp (.lam (natAtLevel m)
      (hy.renameTerm _ _ (fun _ _ h => h))))
  exact .app (.recur hc base step) .num

/-- Fresh operation codes used by the closed numerical service.
The companion arithmetic adapter provides their literal PR programs. -/
structure ServiceCodes where
  needed : Nat
  append : Nat
  lookup : Nat
  failure : Nat
  failIndex : Nat
  successor : Nat

/-- One actual fresh draw, immediately tested against the previous
reply. On failure the continuation is discarded. Otherwise pass the
updated finite store as both the returned value and current state. -/
def fillOne (C : ServiceCodes) : Term :=
  let body : Term := choose (.prim C.failure (.var 3) (.var 1))
    (.prim C.failIndex (.var 3) (.num 0))
    (.app (.app (.var 2) (.var 0)) (.var 0))
  let afterDraw : Term := .app (.lam body) (.prim C.append (.var 2) (.var 0))
  .lam (.lam (.app (.lam afterDraw) .draw))

theorem fillOneLevelTyped (C : ServiceCodes) : LevelTyped 0 [] (fillOne C) (M .nat) := by
  let K := Ty.arr .nat (.arr .nat .nat)
  let Γs := [K,Ty.nat]
  let Γa := Ty.nat::Γs
  let Γz := Ty.nat::Γa
  have hn := natAtLevel 0
  have hk : AtLevel 0 K := continuationAtLevel hn
  have cond : LevelTyped 0 Γz (.prim C.failure (.var 3) (.var 1)) .nat :=
    .prim (.var rfl hn) (.var rfl hn)
  have failure : LevelTyped 0 Γz (.prim C.failIndex (.var 3) (.num 0)) .nat :=
    .prim (.var rfl hn) .num
  have success : LevelTyped 0 Γz (.app (.app (.var 2) (.var 0)) (.var 0)) .nat :=
    .app (.app (.var rfl hk) (.var rfl hn)) (.var rfl hn)
  have afterDraw : LevelTyped 0 Γa
    (.app (.lam (choose (.prim C.failure (.var 3) (.var 1))
      (.prim C.failIndex (.var 3) (.num 0)) (.app (.app (.var 2) (.var 0)) (.var 0))))
      (.prim C.append (.var 2) (.var 0))) .nat :=
    .app (.lam hn (chooseLevelTyped cond failure success))
      (.prim (.var rfl hn) (.var rfl hn))
  exact .lam hn (.lam hk (.app (.lam hn afterDraw) .draw))

def fillStep (C : ServiceCodes) : Term :=
  .lam (.lam (bind (.var 0) (fillOne C)))

theorem fillStepLevelTyped (C : ServiceCodes) (Γ : List Ty) :
    LevelTyped 0 Γ (fillStep C) (.arr .nat (.arr (M .nat) (M .nat))) := by
  have hn := natAtLevel 0
  have hm := M_atLevel hn
  exact .lam hn (.lam hm (bindLevelTyped hn hn (.var rfl hm)
    ((fillOneLevelTyped C).closedInContext _)))

/-- Read a specified address from the retained finite store. If it is
not already present, fill precisely the missing suffix by draw, with
an abort at the first failed adjacent comparison. The arithmetic
primitives determine the finite count and literal store operations. -/
def readService (C : ServiceCodes) : Term :=
  let fill : Term := .recur (.prim C.needed (.var 2) (.var 1)) (ret (.var 1)) (fillStep C)
  let callback : Term := .lam (.lam (.app (.app (.var 2)
    (.prim C.lookup (.var 0) (.var 4))) (.var 0)))
  .lam (.lam (.lam (.app (.app fill (.var 1)) callback)))

theorem readServiceLevelTyped (C : ServiceCodes) :
    LevelTyped 0 [] (readService C) (.arr .nat (M .nat)) := by
  have hn := natAtLevel 0
  have hk := continuationAtLevel hn
  let K := Ty.arr .nat (.arr .nat .nat)
  let Γ := [K,Ty.nat,Ty.nat]
  have fill : LevelTyped 0 Γ
      (.recur (.prim C.needed (.var 2) (.var 1)) (ret (.var 1)) (fillStep C)) (M .nat) :=
    .recur (.prim (.var rfl hn) (.var rfl hn))
      (retLevelTyped (.var rfl hn)) (fillStepLevelTyped C Γ)
  have cb : LevelTyped 0 Γ
      (.lam (.lam (.app (.app (.var 2) (.prim C.lookup (.var 0) (.var 4))) (.var 0)))) K :=
    .lam hn (.lam hn (.app (.app (.var rfl hk) (.prim (.var rfl hn) (.var rfl hn))) (.var rfl hn)))
  exact .lam hn (.lam hn (.lam hk (.app (.app fill (.var rfl hn)) cb)))

/-- Fill the store through the final returned failing index plus one.
If no earlier abort occurred, the addressed correctness theorem
guarantees this last fill aborts. The fallback returning i is
well-typed but unreachable under that correctness hypothesis. -/
def finalizeContinuation (C : ServiceCodes) : Term :=
  .lam (.lam (.app (.app (.app (readService C)
    (.prim C.successor (.var 1) (.num 0))) (.var 0)) (.lam (.lam (.var 3)))))

theorem finalizeLevelTyped (C : ServiceCodes) :
    LevelTyped 0 [] (finalizeContinuation C) (.arr .nat (.arr .nat .nat)) := by
  have hn := natAtLevel 0
  have hsvc := (readServiceLevelTyped C).closedInContext [Ty.nat,Ty.nat]
  exact .lam hn (.lam hn
    (.app (.app (.app hsvc (.prim (.var rfl hn) .num)) (.var rfl hn))
      (.lam hn (.lam hn (.var rfl hn)))))

/-- Concrete grade-clean compiler: the initial store is zero and the
closed level-zero read service/finalizer introduce no polymorphic
interfaces. -/
def chronological (C : ServiceCodes) (readCode : Nat) (t : Term) : Term :=
  .app (.app (translate readCode (readService C) t) (.num 0)) (finalizeContinuation C)

theorem chronologicalLevelTyped {m t} (h : LevelTyped m [] t .nat) (C : ServiceCodes) (readCode : Nat) :
    LevelTyped m [] (chronological C readCode t) .nat :=
  .app (.app (translateLevelTyped h readCode (readService C) (readServiceLevelTyped C)) .num)
    ((finalizeLevelTyped C).mono (Nat.zero_le m))

#print axioms readServiceLevelTyped
#print axioms chronologicalLevelTyped

end ParameterFreeReaders.CPS

