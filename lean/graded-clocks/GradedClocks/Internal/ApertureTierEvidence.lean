import GradedClocks.Internal.ApertureTierRoute
import GradedClocks.Internal.ApertureTierStabilize
import GradedClocks.Internal.ApertureTierNumber

/-! Extensional equality at any set grade is evidence for two
    implications at the actual member. If the member changes, the
    class must instead use its supplied equality method. -/

namespace Aperture.Tier.Source.Exchange
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
open Z3Source
local infixr:67 " +: " => Frame.push

variable {c : Ctx} {e a b u w : Fm} {i j : Nat} {g : Stream} {R : PRel}
  {v : Assignment} {ρ : Pure.Oracle.Env} {Δ : Frame c}

structure Evidence (c : Ctx) (e a b : Fm) where
  term : Frame c → Nat → E
  typed : ∀ Δ f, Δ.types[f]? = some (ty e) →
    Check (grade c) Δ.types (term Δ f) (biT (ty a) (ty b))
  sound : ∀ Δ f g R (v : Assignment) ρ, Ready v g R Δ ρ → sem g R e v (ρ f) →
    Comp g (Bi g R (sem g R a v) (sem g R b v)) (.run (term Δ f) ρ)

def side {α : Type} (rev : Bool) (x y : α) := if rev then y else x

def project (rev : Bool) (s f x : Nat) : E :=
  .bind (.lam (.bind (.lam (.lam (.bind (.call (side rev 1 0) (x+3)) (.call 3 0))))
    (.call (f+2) 0))) (.call (s+1) 0)

def projectTyped {r : Nat} (rev : Bool) {Γ : List Ty} {s f x : Nat} {A B : Ty}
    (hs : Γ[s]? = some (sty (side rev B A))) (hf : Γ[f]? = some (biT A B))
    (hx : Γ[x]? = some (side rev A B)) :
    Check r Γ (project rev s f x) (side rev B A) :=
  .bind (a := jt (side rev B A)) (.lam
    (.bind (a := fn (fn A B) (fn (fn B A) N))
      (.lam (.lam (.bind (a := side rev B A)
        (.call (a := side rev A B) (by cases rev <;> rfl) hx)
        (.call (a := side rev B A) rfl rfl))))
      (.call (a := fn (fn A B) (fn (fn B A) N)) hf rfl)))
    (.call (a := jt (side rev B A)) hs rfl)

theorem projectSound (rev : Bool) {s f x : Nat} {P Q : PRel}
    (hs : Stab g R (side rev Q P) (ρ s)) (hf : Bi g R P Q (ρ f))
    (hx : side rev P Q (ρ x)) :
    Comp g (side rev Q P) (.run (project rev s f x) ρ) := by
  have con : J g R (side rev Q P) (.clos (.bind (.lam (.lam
      (.bind (.call (side rev 1 0) (x+3)) (.call 3 0)))) (.call (f+2) 0)) ρ) := by
    intro k hk
    have run : Arr g (Arr g P Q) (Arr g (Arr g Q P) R)
        (.clos (.lam (.bind (.call (side rev 1 0) (x+3)) (.call 3 0))) (extend k ρ)) := by
      intro y hy
      refine ⟨_,.beta .lam,?_⟩
      intro z hz
      have h : Arr g (side rev P Q) (side rev Q P)
          (extend z (extend y (extend k ρ)) (side rev 1 0)) := by
        cases rev
        · exact hy
        · exact hz
      obtain ⟨v,hv,cv⟩ := h _ hx
      obtain ⟨r,hr,ok⟩ := hk _ cv
      exact ⟨r,.beta (.bind (.call hv) (.call hr)),ok⟩
    obtain ⟨r,hr,ok⟩ := hf _ run
    exact ⟨r,.beta (.bind .lam (.call hr)),ok⟩
  obtain ⟨r,hr,ok⟩ := hs _ con
  exact ⟨r,.bind .lam (.call hr),ok⟩

def select (rev : Bool) (p : Evidence c e a b) (s : Stable c (side rev b a)) :
    To c e (side rev a b) (side rev b a) where
  term := fun Δ f x => .bind (p.term Δ f)
    (.bind (s.term (biT (ty a) (ty b) +: Δ)) (project rev 0 1 (x+2)))
  typed := by
    intro Δ f x he hx
    have st := s.typed (biT (ty a) (ty b) +: Δ)
    cases rev <;> exact .bind (p.typed _ _ he)
      (.bind st (projectTyped _ (A := ty a) (B := ty b) rfl rfl hx))
  sound := by
    intro Δ f x g R v ρ ok he hx
    obtain ⟨y,hy,cy⟩ := p.sound _ _ _ _ v ρ ok he
    obtain ⟨z,hz,cz⟩ := s.sound _ g R v _ (pushReady ok (biT (ty a) (ty b)) y)
    have h : Comp g (sem g R (side rev b a) v)
        (.run (project rev 0 1 (x+2)) (extend z (extend y ρ))) := by
      cases rev <;> exact projectSound _ (P := sem g R a v) (Q := sem g R b v) cz cy hx
    obtain ⟨r,hr,good⟩ := h
    exact ⟨r,.bind hy (.bind hz hr),good⟩

def both (p : Evidence c e a b) (l : Stable c a) (r : Stable c b) :
    Change c e a b := (select false p r, select true p l)

def numberPair (c : Ctx) (i j : Nat) (t : NumTm) (h : t.wf c = true) :
    Evidence c (equation .nat i j) (.memN t i) (.memN t j) where
  term := fun Δ f => .bind (number t Δ) (.call (f+1) 0)
  typed := fun Δ _ he => .bind (numberTyped t Δ h) (.call (a := N) he rfl)
  sound := by
    intro Δ f g R v ρ ok he
    obtain ⟨z,hz,cz⟩ := he (num v.nums t)
    exact ⟨z,.bind (numberRun _ _ h ok) (.call hz),cz⟩

def atNum (c : Ctx) (t : NumTm) (i : Nat) (ht : t.wf c = true)
    (hi : i < c.depth .real) : Stable c (.memN t i) where
  term := fun Δ => .bind (number t Δ) (.call (Δ.st .nat i+1) 0)
  typed := fun Δ => .bind (numberTyped t Δ ht) (.call (a := N) (Δ.fields _ _ hi).1 rfl)
  sound := by
    intro Δ g R v ρ ok
    obtain ⟨z,hz,cz⟩ := (ok.2 .nat i hi).1 (num v.nums t)
    exact ⟨z,.bind (numberRun _ _ ht ok) (.call hz),cz⟩

theorem pointPair (k i j x : Nat) :
    inst k 0 (Alias.long k x) (biT (point k i 0) (point k j 0)) =
      biT (point k i x) (point k j x) := by
  rw [Alias.resolved k]
  simp only [biT,andT,fn,N,rename,point,Alias.renamed]
  simp only [Alias.replace, Nat.ne_of_lt (Nat.lt_succ_self k),ite_false,ite_true]

def headPair (t : SortTy) (h : c.allows (.set t) = true)
    (i j x : Nat) (hx : x < c.depth (.set t)) :
    Evidence c (equation (.set t) i j) (member t x i) (member t x j) where
  term := fun Δ f => use f (Δ.st t x) (Δ.gd t x)
  typed := by
    intro Δ f he
    rw [equationTy] at he
    have v := useTyped (a := biT (point t.level i 0) (point t.level j 0))
      (authorized h) he (Δ.fields t x hx).1 (Δ.fields t x hx).2
    rw [memberTy,memberTy]
    rw [pointPair] at v
    exact v
  sound := by
    intro Δ f g R v ρ ok he
    rw [equationSem] at he
    rw [memberSem,memberSem]
    exact useSound (P := fun X => Bi g R (v.sets (t.level+1) i X) (v.sets (t.level+1) j X))
      he (ok.2 _ _ hx).1 (ok.2 _ _ hx).2

abbrev ending (j z a b : Nat) :=
  fn (eqT j a b) (biT (point j z a) (point j z b))

theorem endingVia (r : Rename) (j z a b : Nat) :
    rename r (ending j z a b) = ending j (r (j+1) z) (r j a) (r j b) := by
  simp only [ending,biT,andT,fn,N,rename,(natural j).eq,point,Alias.renamed]

theorem firstArg (j z a : Nat) :
    inst j 0 (Alias.long j a) (allT j (ending j z 1 0)) =
      allT j (ending j z (a+1) 0) := by
  rw [Alias.resolved _,(natural j).each,endingVia]
  simp only [lift,up,Alias.replace,Nat.ne_of_lt (Nat.lt_succ_self j),ite_false,ite_true]

theorem secondArg (j z a b : Nat) :
    inst j 0 (Alias.long j b) (ending j z (a+1) 0) = ending j z a b := by
  rw [Alias.resolved _,endingVia]
  simp only [Alias.replace,Tier.lower,Nat.ne_of_lt (Nat.lt_succ_self j),Nat.zero_ne_add_one,
    Nat.zero_lt_succ,Nat.succ_sub_one,ite_false,ite_true]

def useGuard (h s d u w f : Nat) : E :=
  .bind (use h s d) (.bind (use 0 (u+1) (w+1)) (.call 0 (f+2)))

def guardTyped {Γ : List Ty} {r k z h s d u w f : Nat} (hk : k ≤ r)
    (hh : Γ[h]? = some (gdT (k+1) z))
    (hs : Γ[s]? = some (stT k i)) (hd : Γ[d]? = some (gdT k i))
    (hu : Γ[u]? = some (stT k j)) (hw : Γ[w]? = some (gdT k j))
    (hf : Γ[f]? = some (eqT k i j)) :
    Check r Γ (useGuard h s d u w f) (biT (point k z i) (point k z j)) := by
  have l := useTyped (a := allT k (ending k z 1 0)) hk hh hs hd
  rw [firstArg] at l
  have b := useTyped (Γ := allT k (ending k z (i+1) 0) :: Γ) (a := ending k z (i+1) 0)
    (f := 0) (s := u+1) (d := w+1) hk rfl hu hw
  rw [secondArg] at b
  exact .bind l (.bind b (.call (a := eqT k i j) rfl hf))

def argPair (t : SortTy) (h : c.allows (.set t) = true)
    (i j z : Nat) (hi : i < c.depth (.set t)) (hj : j < c.depth (.set t))
    (hz : z < c.depth (.set (.set t))) :
    Evidence c (equation t i j) (member t i z) (member t j z) where
  term := fun Δ f => useGuard (Δ.gd (.set t) z) (Δ.st t i)
    (Δ.gd t i) (Δ.st t j) (Δ.gd t j) f
  typed := by
    intro Δ f he
    rw [equationTy] at he
    rw [memberTy,memberTy]
    exact guardTyped (authorized h) (Δ.fields (.set t) z hz).2 (Δ.fields t i hi).1
      (Δ.fields t i hi).2 (Δ.fields t j hj).1 (Δ.fields t j hj).2 he
  sound := by
    intro Δ f g R v ρ ok he
    rw [equationSem] at he
    rw [memberSem,memberSem]
    obtain ⟨sx,dx⟩ := ok.2 _ _ hi
    obtain ⟨sy,dy⟩ := ok.2 _ _ hj
    have p := (ok.2 _ _ hz).2
    obtain ⟨a,ha,ca⟩ := p (v.sets t.level i) _ sx
    obtain ⟨b,hb,cb⟩ := ca _ dx
    obtain ⟨u,hu,cu⟩ := cb (v.sets t.level j) _ sy
    obtain ⟨l,hl,cl⟩ := cu _ dy
    obtain ⟨r,hr,good⟩ := cl _ he
    exact ⟨r,.bind (.bind .ret (.bind (.call ha) (.call hb)))
      (.bind (.bind .ret (.bind (.call hu) (.call hl))) (.call hr)),good⟩

end Aperture.Tier.Source.Exchange
