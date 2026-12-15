import Rules
import OneWitness
import Algebra

/-! Transfer to rules using a single existential position by comparing full states. -/

namespace OnePosition
open scoped Classical
noncomputable section
variable {α U V' : Type} {n : ℕ}
def translate : UnaryDyn.QF U V' → Formula U V'
  | .top => .yes
  | .bit x u => .atom u x
  | .lt x y => .before x y
  | .neg p => .neg (translate p)
  | .conj p q => .conj (translate p) (translate q)

theorem corresponds (q : UnaryDyn.QF U V') (b : Fin n → U → Bool) (v : V' → Fin n) :
    holds b v (translate q) ↔ q.eval (b ∘ v) (fun i j => v i < v j) := by
  induction q <;> simp_all [translate,holds,UnaryDyn.QF.eval]

def port (P : UnaryDyn.Program (Option α) U 1) : Rules α U :=
  ⟨P.init, P.initAnswer, fun a u => translate (P.update a u), fun a => translate (P.reply a)⟩

def asPair (s : UnaryDyn.State U n) : State U n := (s.bits,s.answer)

theorem environment (x i : Fin n) (p : Fin 1 → Fin n) :
    UnaryDyn.env x i p = values x i (p 0) := by
  funext v
  rcases v with (v|v)
  · cases v <;> rfl
  · rw [Fin.eq_zero v]
    rfl

theorem transport_step (P : UnaryDyn.Program (Option α) U 1) (s : UnaryDyn.State U n)
    (i : Fin n) (a : Option α) :
    step (port P) (asPair s) (i,a) = asPair (P.step s i a) := by
  apply Prod.ext
  · funext x u
    apply Bool.eq_iff_iff.mpr
    simp only [step,port,asPair,UnaryDyn.Program.step,decide_eq_true_iff,corresponds]
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨fun _ => w,?_⟩
      rw [environment]
      exact hw
    · rintro ⟨p,hp⟩
      rw [environment] at hp
      exact ⟨p 0,hp⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [step,port,asPair,UnaryDyn.Program.step,decide_eq_true_iff]
    exact decide_eq_true_iff.trans (corresponds (P.reply a) s.bits (fun _ => i))

theorem transport (P : UnaryDyn.Program (Option α) U 1) (es : List (Fin n × Option α)) :
    run (port P) es = asPair (P.execute es) := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e h =>
    obtain ⟨i,a⟩ := e
    rw [UnaryDyn.Program.execute_snoc]
    unfold run at *
    rw [List.foldl_append]
    change step (port P) _ (i,a) = _
    rw [h]
    exact transport_step P _ i a

theorem maintains {L : Language α} (h : UnaryDyn.UnaryExistential L 1) : One L := by
  obtain ⟨U,hU,P,hP⟩ := h
  refine ⟨U,hU,port P,fun n es => ?_⟩
  rw [transport]
  exact hP n es

theorem all_regular [Finite α] (L : Language α) (h : L.IsRegular) : One L :=
  maintains (UnaryDyn.regular_one_witness L h)

theorem separator :
    let L : Language Bool := ({w | ¬ [true,true] <:+: w} : Language Bool)
    L.IsRegular ∧ One L ∧ ¬ UnaryDyn.SigmaTwoGroup L :=
  ⟨UnaryDyn.no_aa_regular, maintains UnaryDyn.no_aa_one_witness,
    UnaryDyn.no_aa_not_sigmaTwoGroup⟩

theorem upper_even_for_one :
    ¬ ∀ L : Language Bool, L.IsRegular → One L → UnaryDyn.SigmaTwoGroup L :=
  fun h => separator.2.2 (h _ separator.1 separator.2.1)

#print axioms all_regular
#print axioms separator
#print axioms upper_even_for_one
#print axioms OnePosition.transport
#print UnaryDyn.SigmaTwoGroup
#print Language.IsRegular

end
end OnePosition
