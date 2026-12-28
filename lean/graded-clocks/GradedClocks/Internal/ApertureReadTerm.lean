import GradedClocks.Internal.ApertureOnline

namespace Aperture.Pure.Online
open Cache
open Syntax (Proper)

abbrev Action := List Nat → (Nat → List Nat → Obs) → Obs

def Replies (st : State) (u : Nat → List Nat → Obs) (k : Value) :=
  ∀ i v, Num i v → Calls k v (fun g => ∀ q τ, st q τ → Runs (.call g τ .done) (u i q))

def Computes (st : State) (a : Action) (f : Value) :=
  ∀ p σ, st p σ → Calls f σ (fun g => ∀ k u, Replies st u k → Runs (.call g k .done) (a p u))

def Service (st : State) (op : Nat → Action) (f : Value) :=
  ∀ i v, Num i v → Calls f v (Computes st (op i))

def ask (e : Test) (i : Nat) : Action :=
  fun p u => fill e (i+1-p.length) p (fun q => u (lookup q i) q)

def interpret (op : Nat → Action) : Addressed.Query → Action
  | .answer i => fun p u => u i p
  | .read i k => fun p u => op i p (fun j q => interpret op (k j) q u)

def finish (e : Test) (i : Nat) (p : List Nat) :=
  ask e (i+1) p (fun _ _ => .leaf)

theorem interpreted (e : Test) (q : Addressed.Query) (p : List Nat) :
    interpret (ask e) q p (finish e) = reader e q p := by
  induction q generalizing p with
  | answer => rfl
  | read i k ih => simp only [interpret,ask,reader,ih]

variable {e : Test} (L : Library e)

def sweep : S := .app (.app
  (.app (.app L.missing.term (.var 2)) (.var 1)) (step L.push.term)) base

-- λi σ k. sweep σ (λτ. k (fetch i τ) τ)
def body : S := .app (.app (sweep L) (.var 1))
    (.lam (.app (.app (.var 1) (.app (.app L.fetch.term (.var 3)) (.var 0))) (.var 0)))
def read : S := .lam (.lam (.lam (body L)))

def stepTyped (Γ : List Proper) : CBV Γ (step L.push.term) (.arr Fill Fill) :=
  .lam (.lam (.lam (.app (a := Next)
    (.app (a := N) (.app (a := N) (L.push.typed _) (.var rfl)) .draw)
    (.lam (.app (a := Next) (.app (a := N) (.var rfl) (.var rfl)) (.var rfl))))))

def iterAt {Γ m} (d : CBV Γ m N) : CBV Γ m (.arr (.arr Fill Fill) (.arr Fill Fill)) :=
  .spec (a := .arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) (.proper Fill) d

def readTyped (Γ : List Proper) : CBV Γ (read L) Read := by
  refine .lam (.lam (.lam (.app (a := Next) (.app (a := N) ?_ (.var rfl))
    (.lam (.app (a := N) (.app (a := N) (.var rfl)
      (.app (a := N) (.app (a := N) (L.fetch.typed _) (.var rfl)) (.var rfl))) (.var rfl))))))
  exact .app (a := Fill) (.app (a := .arr Fill Fill)
    (iterAt (.app (a := N) (.app (a := N) (L.missing.typed _) (.var rfl)) (.var rfl)))
    (stepTyped L _)) (.lam (.lam (.app (a := N) (.var rfl) (.var rfl))))

theorem binaryOK {ρ : Locals} {m fn p i a b}
    (h : Yields m ρ (Binary L.st fn)) (hi : Num i (ρ a)) (hp : L.st p (ρ b)) :
    Yields (.app (.app m (.var a)) (.var b)) ρ (Num (fn i p)) := by
  intro k t post
  apply Runs.app
  apply Runs.app
  apply h
  intro f hf
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hf i _ hi
  intro g hg
  exact .arg (.var (.fn (hg p _ hp _ _ post)))

theorem sweepOK {ρ : Locals} {i p} (hi : Num i (ρ 2)) (hp : L.st p (ρ 1)) :
    Yields (sweep L) ρ (Fills e L.st (i+1-p.length)) := by
  apply app _ (baseOK L ρ)
  intro k t post
  apply Runs.app
  apply binaryOK L (L.missing.sound ρ) hi hp
  intro d hd
  apply Runs.arg
  apply stepOK L
  intro f hf
  exact .fn (hd (Fills e L.st) f hf k t post)

theorem readOK (ρ : Locals) : Yields (read L) ρ (Service L.st (ask e)) := by
  apply lam
  intro i v hi k t post
  apply Runs.beta
  apply Runs.lam
  apply post
  intro p σ hp l u cont
  apply Runs.beta
  apply Runs.lam
  apply cont
  intro a obs ha
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply sweepOK L (i := i) (p := p) hi hp
  intro f hf
  apply Runs.arg
  apply Runs.var
  apply Runs.fn
  apply hf p σ hp
  intro g hg
  apply Runs.arg
  apply Runs.lam
  apply Runs.fn
  apply hg _ (fun q => obs (lookup q i) q)
  intro q τ hτ
  apply Runs.beta
  apply Runs.app
  apply Runs.app
  apply Runs.var
  apply Runs.arg
  apply binaryOK L (i := i) (p := q) (L.fetch.sound _) hi hτ
  intro x hx
  apply Runs.fn
  apply ha _ _ hx
  intro b hb
  exact .arg (.var (.fn (hb q τ hτ)))

end Aperture.Pure.Online
