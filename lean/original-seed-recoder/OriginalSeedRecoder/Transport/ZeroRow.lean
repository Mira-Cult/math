import OriginalSeedRecoder.Transport.ZeroPayload
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

def valTest (K : Channels) (W : PR 1) (γ d x y t k a b i q l vl el : M) :=

      either (both (test k (lit 0)) (both (test x Exec.dot) (both (test y Exec.dot) (test t token)))) (
      either (both (test k (lit 1)) (both (vl) (both (test x (Exec.tagged a b (px l))) (both (test y (Exec.tagged a b (py l))) (both (test t (tagged a b i)) (both (readN i (ty l)) (both (savedN (px l)) (savedN (py l))))))))) (
      either (both (test k (lit 2)) (both (el) (both (test x (closure a (px l))) (both (test y (closure (F a) (py l))) (both (test t (arrow b i)) (both (neatN (ty l)) (both (typedN K d (consN O Z) (consN b (weak (ty l))) a i q) (at1 (bodyGate W) (pairN γ a))))))))) (
      either (both (test k (lit 3)) (both (el) (both (test x (closure a (px l))) (both (test y (closure (F a) (py l))) (both (test t (uni b)) (both (neatN (ty l)) (both (movableN (ty l)) (both (typedN K d (consN Z Z) (lift (weak (ty l))) a b q) (at1 (bodyGate W) (pairN γ a)))))))))) (
      either (both (test k (lit 4)) (both (vl) (both (test x (Exec.guardBox a b i (px l))) (both (test y (Exec.guardBox a b i (py l))) (both (BoolCode.le a d) (K.mvN a b i (ty l) t)))))) (
      either (both (test k (lit 5)) (both (vl) (both (test x (wrappedA (F (wd a)) (G (wd a)) b i (px l))) (both (test y (wrappedA (P (F a)) (P (F a)) b i (py l))) (both (test (wt a) (lit 2)) (both (K.wrN d a b i (ty l) t) (at1 W (pairN γ a)))))))) (both (test k (lit 6)) (both (vl) (both (test x (wrappedU (wd a) b i (px l))) (both (test y (wrappedU (P (F a)) b i (py l))) (both (test (wt a) (lit 3)) (both (K.wrN d a b i (ty l) t) (at1 W (pairN γ a)))))))))))))
def ValClaim (K : Channels) (W : PR 1) (γ d x y t k a b i q l : M) (V E : Prop) :=
  (k = (lit 0) ∧ x = Exec.dot ∧ y = Exec.dot ∧ t = token) ∨
  (k = (lit 1) ∧ V ∧ x = (Exec.tagged a b (px l)) ∧ y = (Exec.tagged a b (py l)) ∧ t = (tagged a b i) ∧ read i (ty l) ∧ Exec.Saved (px l) ∧ Exec.Saved (py l)) ∨
  (k = (lit 2) ∧ E ∧ x = (closure a (px l)) ∧ y = (closure (F a) (py l)) ∧ t = (arrow b i) ∧ Neat (ty l) ∧ Typed K d (consN O Z) (consN b (weak (ty l))) a i q ∧ BodyOK W γ a) ∨
  (k = (lit 3) ∧ E ∧ x = (closure a (px l)) ∧ y = (closure (F a) (py l)) ∧ t = (uni b) ∧ Neat (ty l) ∧ Movable (ty l) ∧ Typed K d (consN Z Z) (lift (weak (ty l))) a b q ∧ BodyOK W γ a) ∨
  (k = (lit 4) ∧ V ∧ x = (Exec.guardBox a b i (px l)) ∧ y = (Exec.guardBox a b i (py l)) ∧ a ≤ₚ d ∧ K.Moves a b i (ty l) t) ∨
  (k = (lit 5) ∧ V ∧ x = (wrappedA (F (wd a)) (G (wd a)) b i (px l)) ∧ y = (wrappedA (P (F a)) (P (F a)) b i (py l)) ∧ wt a = (lit 2) ∧ K.Wires d a b i (ty l) t ∧ WireOK W γ a) ∨
  (k = (lit 6) ∧ V ∧ x = (wrappedU (wd a) b i (px l)) ∧ y = (wrappedU (P (F a)) b i (py l)) ∧ wt a = (lit 3) ∧ K.Wires d a b i (ty l) t ∧ WireOK W γ a)
theorem valTestIff (K : Channels) (W : PR 1) (γ d x y t k a b i q l vl el : M) :
    valTest K W γ d x y t k a b i q l vl el = O ↔
      ValClaim K W γ d x y t k a b i q l (vl = O) (el = O) := by
  simp only [valTest,ValClaim,BoolCode.both_iff,BoolCode.either_iff,BoolCode.test_iff,
    BoolCode.le_iff,saved_iff,read_iff,neatN_iff,Movable,Typed,BodyOK,WireOK,Channels.Moves,Channels.Wires]

def envTest (x y t m l r vl er : M) :=
  either (both (test m Z) (both (test x Z) (both (test y Z) (test t Z))))
    (both (test m O) (both (test x (Exec.prepend (px l) (px r)))
      (both (test y (Exec.prepend (py l) (py r)))
        (both (test t (consN (ty l) (ty r))) (both vl er)))))

def EnvClaim (x y t m l r : M) (V E : Prop) :=
    (m = Z ∧ x = Z ∧ y = Z ∧ t = Z) ∨
    (m = O ∧ x = Exec.prepend (px l) (px r) ∧ y = Exec.prepend (py l) (py r) ∧
      t = consN (ty l) (ty r) ∧ V ∧ E)
theorem envTestIff (x y t m l r vl er : M) :
    envTest x y t m l r vl er = O ↔ EnvClaim x y t m l r (vl = O) (er = O) := by
  simp only [envTest,EnvClaim,BoolCode.both_iff,BoolCode.either_iff,BoolCode.test_iff]

def permitted (t d : M) := both (mobileN O t) (both (BoolCode.le (height t) d) (no (test t bot)))
theorem permittedIff (t d : M) : permitted t d = O ↔ valid t ∧ height t ≤ₚ d ∧ t ≠ bot := by
  simp only [permitted,BoolCode.both_iff,BoolCode.le_iff,BoolCode.no_iff,BoolCode.test_iff,valid,mobile,Ne]

def last (K : Channels) (W : PR 1) (u : M) :=
  let c := F (F u)
  let l := lo c
  let r := hi c
  let γ := F (G (F u))
  let d := G (G (F u))
  let m := aux c
  let vl := both (test (mode l) Z) (F (G u))
  let el := both (test (mode l) O) (F (G u))
  let er := both (test (mode r) O) (G (G u))
  cond (mode c)
    (both (permitted (ty c) d)
      (valTest K W γ d (px c) (py c) (ty c) (kOf m) (aOf m) (bOf m) (iOf m) (qOf m) l vl el))
    (envTest (px c) (py c) (ty c) m l r vl er)

theorem lastE (K : Channels) (W : PR 1) (u : M) :
    at1 (last K W sym) u = last K W u := by
  simp only [last,valTest,envTest,permitted,sym,omega_quote]

def recData (K : Channels) (W : PR 1) : Recursor := ⟨Z,G sym,G sym,last K W sym⟩
def okN (K : Channels) (W : PR 1) (γ d c : M) := (recData K W).go c (pairN γ d)
def Val (K : Channels) (W : PR 1) (γ d c : M) := mode c = Z ∧ okN K W γ d c = O
def Env (K : Channels) (W : PR 1) (γ d c : M) := mode c = O ∧ okN K W γ d c = O

def validates (K : Channels) (W : PR 1) (o u : M) :=
  let γ := F u
  let d := F (G u)
  let x := F (G (G u))
  let y := F (G (G (G u)))
  let t := F (G (G (G (G u))))
  let c := G (G (G (G (G u))))
  both (test (px c) x) (both (test (py c) y) (both (test (ty c) t)
    (both (test (mode c) o) (okN K W γ d c))))

def instanceOf (K : Channels) (W : PR 1) : Runtime :=
  ⟨validates K W Z sym,validates K W O sym,bodyGate W,W⟩
def Holds (K : Channels) (W : PR 1) (γ d x y t c : M) := (instanceOf K W).Holds γ d x y t c
def Entries (K : Channels) (W : PR 1) (γ d x y t c : M) := (instanceOf K W).Entries γ d x y t c

variable {K : Channels} {W : PR 1} {γ d x y t c : M}
theorem holdsIff : Holds K W γ d x y t c ↔ px c = x ∧ py c = y ∧ ty c = t ∧ Val K W γ d c := by
  simp only [Holds,Runtime.Holds,Runtime.holdN,instanceOf,validates,okN,sym,omega_quote,
    fstPair,sndPair,Val,BoolCode.both_iff,BoolCode.test_iff]

theorem entriesIff : Entries K W γ d x y t c ↔ px c = x ∧ py c = y ∧ ty c = t ∧ Env K W γ d c := by
  simp only [Entries,Runtime.Entries,Runtime.entriesN,instanceOf,validates,okN,sym,omega_quote,
    fstPair,sndPair,Env,BoolCode.both_iff,BoolCode.test_iff]

end Aperture.PRA.Finite.Expr.Data
