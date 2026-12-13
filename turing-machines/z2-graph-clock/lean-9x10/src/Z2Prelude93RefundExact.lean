import Z2Prelude93CountedExact

namespace Z2RefundExact
open TMLib.Sparse Z2WarmExact Z2CountedExact

private theorem arms3 (a : Nat) (ok : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5) :
    raw 3 a = some ⟨a,.left,.work 3,none⟩ := by
  rcases ok with e | e | e | e <;> subst a <;> decide
private theorem arms0 (a : Nat) (ok : a = 1 ∨ a = 2 ∨ a = 3) :
    raw 0 a = some ⟨a,.right,.work 0,none⟩ := by
  rcases ok with e | e | e <;> subst a <;> decide
private theorem arms15 (a : Nat) (ok : a = 3 ∨ a = 5) :
    raw 15 a = some ⟨a,.right,.work 15,none⟩ := by
  rcases ok with e | e <;> subst a <;> decide
private theorem arms1 (a : Nat) (ok : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 31) :
    raw 1 a = some ⟨a,.left,.work 1,none⟩ := by
  rcases ok with e | e | e | e <;> subst a <;> decide

structure ReplyAdmits (t : Int → Nat) (o v f y : Int) : Prop where
  order : o < v ∧ v < f ∧ f < y
  debtor : t y = 3
  owner : t o = 27 ∨ t o = 31
  target : t v = 1 ∨ t v = 3
  stock : t f = 5
  findOwner : ∀ z, o < z → z < y → t z = 1 ∨ t z = 2 ∨ t z = 3 ∨ t z = 5
  findTarget : ∀ z, o < z → z < v → t z = 2
  headToStock : ∀ z, v < z → z < f → t z = 1 ∨ t z = 2 ∨ t z = 3
  findDebt : ∀ z, f < z → z < y → t z = 3 ∨ t z = 5

def response (t : Int → Nat) (v : Int) : Int → Nat :=
  patch t v (if t v=3 then 31 else 1)

/-- A genuine R debt performs exactly one source R suppression or a real
    no-target return, then refunds its own debtor. -/
theorem reply {t : Int → Nat} {o v f y : Int} (g : ReplyAdmits t o v f y) :
    Leg raw (C 6 y t) (1+(2*(y-o)).toNat) (C 6 (y-1) (response t v)) [] := by
  have ord := g.order
  let u := patch t y 17
  let w := response u v
  have a : Leg raw (C 6 y t) 1 (C 3 (y-1) u) [] :=
    kick (d:=.left) g.debtor (by decide) rfl
  have b := scanLeft (T:=raw) 3 (y-1) o u (by omega) (by
    intro z zl zr
    rw [show u z=t z by simp [u,patch,show z≠y by omega]]
    exact arms3 _ (g.findOwner z zl (by omega)))
  have c : Leg raw (C 3 o u) 1 (C 8 (o+1) u) [] := by
    have ink : u o=27 ∨ u o=31 := by
      simpa [u,patch,show o≠y by omega] using g.owner
    have row : raw 3 (u o) = some ⟨u o,.right,.work 8,none⟩ := by
      rcases ink with k | k <;> rw [k] <;> decide
    have z := kick (h':=o+1) rfl row rfl
    rwa [patch_self] at z
  have d := scanRight (T:=raw) 8 (o+1) v u (by omega) (by
    intro z zl zr
    rw [show u z=2 by simp [u,patch,show z≠y by omega,g.findTarget z (by omega) zr]]
    decide)
  have e : Leg raw (C 8 v u) 1 (C 0 (v+1) w) [] := by
    have ink : u v=1 ∨ u v=3 := by simpa [u,patch,show v≠y by omega] using g.target
    rcases ink with e | e
    · have z := kick (h':=v+1) e
        (show raw 8 1 = some ⟨1,.right,.work 0,none⟩ by decide) rfl
      simpa [w,response,e] using z
    · have z := kick (h':=v+1) e
        (show raw 8 3 = some ⟨31,.right,.work 0,none⟩ by decide) rfl
      simpa [w,response,e] using z
  have ff := scanRight (T:=raw) 0 (v+1) f w (by omega) (by
    intro z zl zr
    rw [show w z=t z by simp [w,response,u,patch,show z≠v by omega,show z≠y by omega]]
    exact arms0 _ (g.headToStock z (by omega) zr))
  have gg : Leg raw (C 0 f w) 1 (C 15 (f+1) w) [] := by
    have ink : w f=5 := by
      simp [w,response,u,patch,show f≠v by omega,show f≠y by omega,g.stock]
    have z := kick (h':=f+1) ink
      (show raw 0 5 = some ⟨5,.right,.work 15,none⟩ by decide) rfl
    have eq : patch w f 5 = w := by rw [← ink]; exact patch_self _ _
    rwa [eq] at z
  have hh := scanRight (T:=raw) 15 (f+1) y w (by omega) (by
    intro z zl zr
    rw [show w z=t z by simp [w,response,u,patch,show z≠v by omega,show z≠y by omega]]
    exact arms15 _ (g.findDebt z (by omega) zr))
  have last : Leg raw (C 15 y w) 1 (C 6 (y-1) (response t v)) [] := by
    have rr : w y=17 := by simp [w,response,u,patch,show y≠v by omega]
    have z := kick (h':=y-1) rr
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

theorem restoreX (t : Int → Nat) (y : Int) (ink : t y=5) :
    Leg raw (C 6 y t) 1 (C 6 (y-1) (patch t y 2)) [] :=
  kick (d:=.left) ink (by decide) rfl

theorem publish (t : Int → Nat) (p c : Int) (ord : p<c)
    (rr : t c=1) (pv : t p=27)
    (span : ∀ z, p<z → z<c → t z=1 ∨ t z=2 ∨ t z=3 ∨ t z=31) :
    Leg raw (C 6 c t) (1+(c-p).toNat) (C 23 (p+1) (patch (patch t c 5) p 6)) [] := by
  let u := patch t c 5
  have a : Leg raw (C 6 c t) 1 (C 1 (c-1) u) [] :=
    kick (d:=.left) rr (by decide) rfl
  have b := scanLeft (T:=raw) 1 (c-1) p u (by omega) (by
    intro z zl zr
    rw [show u z=t z by simp [u,patch,show z≠c by omega]]
    exact arms1 _ (span z zl (by omega)))
  have d : Leg raw (C 1 p u) 1 (C 23 (p+1) (patch u p 6)) [] :=
    kick (d:=.right) (a:=27) (by simp [u,patch,show p≠c by omega,pv]) (by decide) rfl
  have z := (a.comp b).comp d
  rw [show 1+(c-1-p).toNat+1 = 1+(c-p).toNat by omega] at z
  exact z

theorem noSuppression (t : Int → Nat) (v : Int) (e : t v=1) : response t v=t := by
  calc
    response t v = patch t v 1 := by simp [response,e]
    _ = t := by rw [← e]; exact patch_self _ _

theorem soundSuppression (t : Int → Nat) (v : Int) (e : t v=3) :
    response t v=patch t v 31 := by simp [response,e]

/-- Small local proof-carrying instruction set, not new paid opcodes. -/
inductive Cell where
  | X
  | R (owner target firstStock : Int)

def Cell.cost (cmd : Cell) (y : Int) : Nat :=
  match cmd with
  | .X => 1
  | .R o _ _ => 1+(2*(y-o)).toNat

def Cell.rewrite (cmd : Cell) (t : Int → Nat) (y : Int) : Int → Nat :=
  match cmd with
  | .X => patch t y 2
  | .R _ v _ => response t v

def Cell.ok (cmd : Cell) (t : Int → Nat) (y : Int) : Prop :=
  match cmd with
  | .X => t y=5
  | .R o v f => ReplyAdmits t o v f y

theorem Cell.paid (cmd : Cell) (t : Int → Nat) (y : Int) (ok : cmd.ok t y) :
    Leg raw (C 6 y t) (cmd.cost y) (C 6 (y-1) (cmd.rewrite t y)) [] := by
  cases cmd with
  | X => exact restoreX t y ok
  | R o v f => exact reply (o:=o) (v:=v) (f:=f) ok

def playTape (cmd : Nat → Cell) (t : Int → Nat) (start : Int) : Nat → Int → Nat
  | 0 => t
  | i+1 => (cmd i).rewrite (playTape cmd t start i) (start-i)

def playCost (cmd : Nat → Cell) (start : Int) (n : Nat) : Nat :=
  ((List.range n).map (fun i => (cmd i).cost (start-i))).sum

theorem play (cmd : Nat → Cell) (t : Int → Nat) (start : Int) (n : Nat)
    (ok : ∀ i<n, (cmd i).ok (playTape cmd t start i) (start-i)) :
    Leg raw (C 6 start t) (playCost cmd start n)
      (C 6 (start-n) (playTape cmd t start n)) [] := by
  have a := roster (T:=raw) (fun i => C 6 (start-i) (playTape cmd t start i))
    (fun i => (cmd i).cost (start-i)) n (by
      intro i hi
      have z := (cmd i).paid _ _ (ok i hi)
      rw [show start-(i:Int)-1=start-((i+1:Nat):Int) by omega] at z
      exact z)
  simpa [playTape,playCost] using a

/-- All stock cells and the final publication, including zero R instances
    and finite mixtures of live and exhausted R requests. -/
theorem refund (cmd : Nat → Cell) (t : Int → Nat) (E c p : Int) (n : Nat)
    (length : E-1-(n:Int)=c)
    (ok : ∀ i<n, (cmd i).ok (playTape cmd t (E-1) i) (E-1-i))
    (ord : p<c)
    (lc : playTape cmd t (E-1) n c=1)
    (pv : playTape cmd t (E-1) n p=27)
    (span : ∀ z, p<z → z<c → let a := playTape cmd t (E-1) n z
      a=1 ∨ a=2 ∨ a=3 ∨ a=31) :
    Leg raw (C 6 (E-1) t) (playCost cmd (E-1) n + (1+(c-p).toNat))
      (C 23 (p+1) (patch (patch (playTape cmd t (E-1) n) c 5) p 6)) [] := by
  have a := play cmd t (E-1) n ok
  rw [length] at a
  exact a.comp (publish _ p c ord lc pv span)

theorem xOnlyKeepsUnreached (t : Int → Nat) (start : Int) (n : Nat) (z : Int)
    (low : z ≤ start-(n:Int)) :
    playTape (fun _ => Cell.X) t start n z = t z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ne : z ≠ start-(n:Int) := by omega
    simp only [playTape,Cell.rewrite,patch,if_neg ne]
    exact ih (by omega)

theorem xOnlyCost (start : Int) (n : Nat) :
    playCost (fun _ => Cell.X) start n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [playCost,List.range_succ,Cell.cost] at ih ⊢ <;> omega

/-- No-R is an actual loop over all stock X cells, with no borrowed owner
    or assumed per-iteration read. -/
theorem refundAllX (t : Int → Nat) (E c p : Int) (n : Nat)
    (length : E-1-(n:Int)=c)
    (stock : ∀ i<n, t (E-1-(i:Int))=5)
    (ord : p<c) (lc : t c=1) (pv : t p=27)
    (span : ∀ z, p<z → z<c → t z=1 ∨ t z=2 ∨ t z=3 ∨ t z=31) :
    Leg raw (C 6 (E-1) t) (n+(1+(c-p).toNat))
      (C 23 (p+1) (patch (patch (playTape (fun _ => Cell.X) t (E-1) n) c 5) p 6)) [] := by
  have z := refund (fun _ => Cell.X) t E c p n length (by
    intro i hi
    change playTape (fun _ => Cell.X) t (E-1) i (E-1-i)=5
    rw [xOnlyKeepsUnreached _ _ _ _ (by omega)]
    exact stock i hi) ord
    (by rw [xOnlyKeepsUnreached _ _ _ _ (by omega)]; exact lc)
    (by rw [xOnlyKeepsUnreached _ _ _ _ (by omega)]; exact pv)
    (by
      intro z zp zc
      simp only [xOnlyKeepsUnreached t (E-1) n z (by omega)]
      exact span z zp zc)
  rwa [xOnlyCost] at z

#print axioms refundAllX
#print axioms refund
#print axioms reply
#print axioms publish
end Z2RefundExact
