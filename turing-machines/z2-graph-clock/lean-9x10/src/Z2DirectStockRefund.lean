import Z2DirectStockStock
import Z2Prelude93RefundExact
namespace Z2DirectStockRefund
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DirectStockStock (color paint paintPatch)
open Z2RefundExact (ReplyAdmits response Cell playTape playCost)
def pc (c : Config) : Config := {c with tape := paint c.tape}
abbrev PTrace (c : Config) (n : Nat) (d : Config) (w : List Nat) :=
  Trace (pc c) n (pc d) w
private theorem kick {q q' a b : Nat} {h h' : Int} {t : Int→Nat} {d : Direction}
    (rr : t h=a) (row : Z2DirectStockCold.raw q (color a)=some ⟨color b,d,.work q',none⟩) (mv : d.move h=h') :
    PTrace (C q h t) 1 (C q' h' (patch t h b)) [] := by
  have read : paint t h=color a := congrArg color rr
  have leg := Z2DirectStockStock.kick read row mv
  unfold PTrace pc
  change Trace (C q h (paint t)) 1 (C q' h' (paint (patch t h b))) []
  rwa [paintPatch]
private theorem scanLeft (q : Nat) (a b : Int) (t : Int→Nat) (ord : b≤a)
    (rows : ∀ x, b<x→x≤a → Z2DirectStockCold.raw q (color (t x))=some ⟨color (t x),.left,.work q,none⟩) :
    PTrace (C q a t) (a-b).toNat (C q b t) [] :=
  Z2DirectStockStock.scanLeft q a b (paint t) ord rows
private theorem scanRight (q : Nat) (a b : Int) (t : Int→Nat) (ord : a≤b)
    (rows : ∀ x, a≤x→x<b → Z2DirectStockCold.raw q (color (t x))=some ⟨color (t x),.right,.work q,none⟩) :
    PTrace (C q a t) (b-a).toNat (C q b t) [] :=
  Z2DirectStockStock.scanRight q a b (paint t) ord rows

private theorem arms3 (a : Nat) (ok : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5) :
    Z2DirectStockCold.raw 10 (color a) = some ⟨color a,.left,.work 10,none⟩ := by
  rcases ok with e | e | e | e <;> subst a <;> decide
private theorem arms0 (a : Nat) (ok : a = 1 ∨ a = 2 ∨ a = 3) :
    Z2DirectStockCold.raw 4 (color a) = some ⟨color a,.right,.work 4,none⟩ := by
  rcases ok with e | e | e <;> subst a <;> decide

theorem replySafe {t : Int → Nat} {o v f y : Int} (g : ReplyAdmits t o v f y) :
    PTrace (C 17 y t) (1+(2*(y-o)).toNat) (C 17 (y-1) (response t v)) [] := by
  have ord := g.order
  have arms15 (a : Nat) (ok : a=3 ∨ a=5) : Z2DirectStockCold.raw 13 (color a)=some ⟨color a,.right,.work 13,none⟩ := by
    rcases ok with rfl|rfl <;> decide
  let u := patch t y 17
  let w := response u v
  have a : PTrace (C 17 y t) 1 (C 10 (y-1) u) [] :=
    kick (d:=.left) g.debtor (by decide) rfl
  have b := scanLeft 10 (y-1) o u (by omega) (by
    intro z zl zr
    rw [show u z=t z by simp [u,patch,show z≠y by omega]]
    exact arms3 _ (g.findOwner z zl (by omega)))
  have c : PTrace (C 10 o u) 1 (C 15 (o+1) u) [] := by
    have ink : u o=27 ∨ u o=31 := by
      simpa [u,patch,show o≠y by omega] using g.owner
    have row : Z2DirectStockCold.raw 10 (color (u o)) = some ⟨color (u o),.right,.work 15,none⟩ := by
      rcases ink with k | k <;> rw [k] <;> decide
    have z := kick (h':=o+1) rfl row rfl
    rwa [patch_self] at z
  have d := scanRight 15 (o+1) v u (by omega) (by
    intro z zl zr
    rw [show u z=2 by simp [u,patch,show z≠y by omega,g.findTarget z (by omega) zr]]
    decide)
  have e : PTrace (C 15 v u) 1 (C 4 (v+1) w) [] := by
    have ink : u v=1 ∨ u v=3 := by simpa [u,patch,show v≠y by omega] using g.target
    rcases ink with e | e
    · have z := kick (b:=1) (h':=v+1) e
        (show Z2DirectStockCold.raw 15 (color 1) = some ⟨color 1,.right,.work 4,none⟩ by decide) rfl
      simpa [w,response,e] using z
    · have z := kick (b:=31) (h':=v+1) e
        (show Z2DirectStockCold.raw 15 (color 3) = some ⟨color 31,.right,.work 4,none⟩ by decide) rfl
      simpa [w,response,e] using z
  have ff := scanRight 4 (v+1) f w (by omega) (by
    intro z zl zr
    rw [show w z=t z by simp [w,response,u,patch,show z≠v by omega,show z≠y by omega]]
    exact arms0 _ (g.headToStock z (by omega) zr))
  have gg : PTrace (C 4 f w) 1 (C 13 (f+1) w) [] := by
    have ink : w f=5 := by
      simp [w,response,u,patch,show f≠v by omega,show f≠y by omega,g.stock]
    have z := kick (b:=5) (h':=f+1) ink
      (show Z2DirectStockCold.raw 4 (color 5) = some ⟨color 5,.right,.work 13,none⟩ by decide) rfl
    have eq : patch w f 5 = w := by rw [← ink]; exact patch_self _ _
    rwa [eq] at z
  have hh := scanRight 13 (f+1) y w (by omega) (by
    intro z zl zr
    rw [show w z=t z by simp [w,response,u,patch,show z≠v by omega,show z≠y by omega]]
    exact arms15 _ (g.findDebt z (by omega) zr))
  have last : PTrace (C 13 y w) 1 (C 17 (y-1) (response t v)) [] := by
    have rr : w y=17 := by simp [w,response,u,patch,show y≠v by omega]
    have z := kick (b:=3) (h':=y-1) rr
      (show Z2DirectStockCold.raw 13 (color 17) = some ⟨color 3,.left,.work 17,none⟩ by decide) rfl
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
    PTrace (C 17 y t) 1 (C 17 (y-1) (patch t y 2)) [] :=
  kick (d:=.left) ink (by decide) rfl


theorem paidSafe (cmd : Cell) (t : Int → Nat) (y : Int) (ok : cmd.ok t y) :
    PTrace (C 17 y t) (cmd.cost y) (C 17 (y-1) (cmd.rewrite t y)) [] := by
  cases cmd with
  | X => exact restoreXSafe t y ok
  | R o v f => exact replySafe (o:=o) (v:=v) (f:=f) ok
theorem playSafe (cmd : Nat → Cell) (t : Int → Nat) (start : Int) (n : Nat)
    (ok : ∀ i<n, (cmd i).ok (playTape cmd t start i) (start-i)) :
    PTrace (C 17 start t) (playCost cmd start n)
      (C 17 (start-n) (playTape cmd t start n)) [] := by
  have a := Z2DirectStockStock.roster (fun i => pc (C 17 (start-i) (playTape cmd t start i)))
    (fun i => (cmd i).cost (start-i)) n (by
      intro i hi
      have z := paidSafe (cmd i) _ _ (ok i hi)
      rw [show start-(i:Int)-1=start-((i+1:Nat):Int) by omega] at z
      exact z)
  simpa [PTrace,playTape,playCost] using a


end Z2DirectStockRefund
#print axioms Z2DirectStockRefund.playSafe
