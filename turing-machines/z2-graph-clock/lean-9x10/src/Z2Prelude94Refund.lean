import Z2Prelude94TraceAux
import Z2Prelude93RefundExact
namespace Z2Prelude94Refund
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Prelude94Trace
open Z2RefundExact (ReplyAdmits response Cell playTape playCost)
private theorem arms3 (a : Nat) (ok : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5) :
    raw 3 a = some ⟨a,.left,.work 3,none⟩ := by
  rcases ok with e | e | e | e <;> subst a <;> decide
private theorem arms0 (a : Nat) (ok : a = 1 ∨ a = 2 ∨ a = 3) :
    raw 0 a = some ⟨a,.right,.work 0,none⟩ := by
  rcases ok with e | e | e <;> subst a <;> decide

theorem replySafe {t : Int → Nat} {o v f y : Int} (g : ReplyAdmits t o v f y) :
    Trace (C 6 y t) (1+(2*(y-o)).toNat) (C 6 (y-1) (response t v)) [] := by
  have ord := g.order
  have arms15 (a : Nat) (ok : a=3 ∨ a=5) : raw 15 a=some ⟨a,.right,.work 15,none⟩ := by
    rcases ok with rfl|rfl <;> decide
  let u := patch t y 17
  let w := response u v
  have a : Trace (C 6 y t) 1 (C 3 (y-1) u) [] :=
    Z2Prelude94Trace.kick (d:=.left) g.debtor (by decide) rfl
  have b := Z2Prelude94Trace.scanLeft 3 (y-1) o u (by omega) (by
    intro z zl zr
    rw [show u z=t z by simp [u,patch,show z≠y by omega]]
    exact arms3 _ (g.findOwner z zl (by omega)))
  have c : Trace (C 3 o u) 1 (C 8 (o+1) u) [] := by
    have ink : u o=27 ∨ u o=31 := by
      simpa [u,patch,show o≠y by omega] using g.owner
    have row : raw 3 (u o) = some ⟨u o,.right,.work 8,none⟩ := by
      rcases ink with k | k <;> rw [k] <;> decide
    have z := Z2Prelude94Trace.kick (h':=o+1) rfl row rfl (fun e => (by decide : (3:Nat)≠1) (congrArg Prod.fst e))
    rwa [patch_self] at z
  have d := Z2Prelude94Trace.scanRight 8 (o+1) v u (by omega) (by
    intro z zl zr
    rw [show u z=2 by simp [u,patch,show z≠y by omega,g.findTarget z (by omega) zr]]
    decide)
  have e : Trace (C 8 v u) 1 (C 0 (v+1) w) [] := by
    have ink : u v=1 ∨ u v=3 := by simpa [u,patch,show v≠y by omega] using g.target
    rcases ink with e | e
    · have z := Z2Prelude94Trace.kick (h':=v+1) e
        (show raw 8 1 = some ⟨1,.right,.work 0,none⟩ by decide) rfl
      simpa [w,response,e] using z
    · have z := Z2Prelude94Trace.kick (h':=v+1) e
        (show raw 8 3 = some ⟨31,.right,.work 0,none⟩ by decide) rfl
      simpa [w,response,e] using z
  have ff := Z2Prelude94Trace.scanRight 0 (v+1) f w (by omega) (by
    intro z zl zr
    rw [show w z=t z by simp [w,response,u,patch,show z≠v by omega,show z≠y by omega]]
    exact arms0 _ (g.headToStock z (by omega) zr))
  have gg : Trace (C 0 f w) 1 (C 15 (f+1) w) [] := by
    have ink : w f=5 := by
      simp [w,response,u,patch,show f≠v by omega,show f≠y by omega,g.stock]
    have z := Z2Prelude94Trace.kick (h':=f+1) ink
      (show raw 0 5 = some ⟨5,.right,.work 15,none⟩ by decide) rfl
    have eq : patch w f 5 = w := by rw [← ink]; exact patch_self _ _
    rwa [eq] at z
  have hh := Z2Prelude94Trace.scanRight 15 (f+1) y w (by omega) (by
    intro z zl zr
    rw [show w z=t z by simp [w,response,u,patch,show z≠v by omega,show z≠y by omega]]
    exact arms15 _ (g.findDebt z (by omega) zr))
  have last : Trace (C 15 y w) 1 (C 6 (y-1) (response t v)) [] := by
    have rr : w y=17 := by simp [w,response,u,patch,show y≠v by omega]
    have z := Z2Prelude94Trace.kick (h':=y-1) rr
      (show raw 15 17 = some ⟨3,.left,.work 6,none⟩ by decide) rfl
    have eq : patch w y 3 = response t v := by
      funext z
      by_cases ey : z=y
      · simp [w,response,patch,ey,show y≠v by omega,g.debtor]
      by_cases ev : z=v
      · simp [w,response,u,patch,ev,show v≠y by omega]
      · simp [w,response,u,patch,ey,ev]
    rwa [eq] at z
  have z := ((((((((a.comp b).comp c).comp d).comp e).comp ff).comp gg).comp hh).comp last)
  rw [show 1+(y-1-o).toNat+1+(v-(o+1)).toNat+1+(f-(v+1)).toNat+1+
       (y-(f+1)).toNat+1 = 1+(2*(y-o)).toNat by omega] at z
  exact z

theorem restoreXSafe (t : Int → Nat) (y : Int) (ink : t y=5) :
    Trace (C 6 y t) 1 (C 6 (y-1) (patch t y 2)) [] :=
  Z2Prelude94Trace.kick (d:=.left) ink (by decide) rfl


theorem paidSafe (cmd : Cell) (t : Int → Nat) (y : Int) (ok : cmd.ok t y) :
    Trace (C 6 y t) (cmd.cost y) (C 6 (y-1) (cmd.rewrite t y)) [] := by
  cases cmd with
  | X => exact restoreXSafe t y ok
  | R o v f => exact replySafe (o:=o) (v:=v) (f:=f) ok
theorem playSafe (cmd : Nat → Cell) (t : Int → Nat) (start : Int) (n : Nat)
    (ok : ∀ i<n, (cmd i).ok (playTape cmd t start i) (start-i)) :
    Trace (C 6 start t) (playCost cmd start n)
      (C 6 (start-n) (playTape cmd t start n)) [] := by
  have a := Z2Prelude94Trace.roster (fun i => C 6 (start-i) (playTape cmd t start i))
    (fun i => (cmd i).cost (start-i)) n (by
      intro i hi
      have z := paidSafe (cmd i) _ _ (ok i hi)
      rw [show start-(i:Int)-1=start-((i+1:Nat):Int) by omega] at z
      exact z)
  simpa [playTape,playCost] using a


end Z2Prelude94Refund
#print axioms Z2Prelude94Refund.playSafe
