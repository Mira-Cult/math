import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroKont
import OriginalSeedRecoder.Transport.ZeroBody
import OriginalSeedRecoder.Arithmetic.PRAAtoms
import OriginalSeedRecoder.Transport.OmegaTicket

/-! Both physical payloads and the object type are held in a closed
row. The only descendants of an environment cons are its first value
and its remaining environment. A closure stores the body certificate in
a separate field and its captured environment in the left child. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

def mode (c : M) := dOf (head c)
def px (c : M) := namesOf (head c)
def py (c : M) := typesOf (head c)
def ty (c : M) := ticketOf (head c)
def aux (c : M) := outOf (head c)
def row (o x y t m l r : M) := tree (scope o x y t m) l r

def tokenCert : M := row Z Exec.dot Exec.dot token (mark (lit 0) Z Z Z Z Z) Z Z
def tagCert (c z a l : M) := row Z (Exec.tagged c z (px l)) (Exec.tagged c z (py l))
  (tagged c z a) (mark (lit 1) c z a Z Z) l Z
def closure (p l : M) := Exec.frame 4 (pairN p l)
def funCert (p a b u l : M) := row Z (closure p (px l)) (closure (F p) (py l))
  (arrow a b) (mark (lit 2) p a b u Z) l Z
def nameCert (p a u l : M) := row Z (closure p (px l)) (closure (F p) (py l))
  (uni a) (mark (lit 3) p a Z u Z) l Z
def guardCert (h m r t l : M) := row Z (Exec.guardBox h m r (px l)) (Exec.guardBox h m r (py l))
  t (mark (lit 4) h m r Z Z) l Z
def wrappedA (u v z r f : M) := Exec.frame 5 (pairN u (pairN v (pairN z (pairN r f))))
def wrappedU (u z r f : M) := Exec.frame 6 (pairN u (pairN z (pairN r f)))
def arrCert (w z r t l : M) := row Z
  (wrappedA (F (wd w)) (G (wd w)) z r (px l)) (wrappedA (P (F w)) (P (F w)) z r (py l))
  t (mark (lit 5) w z r Z Z) l Z
def uniCert (w z r t l : M) := row Z (wrappedU (wd w) z r (px l)) (wrappedU (P (F w)) z r (py l))
  t (mark (lit 6) w z r Z Z) l Z
def nilCert : M := row O Z Z Z Z Z Z
def consCert (l r : M) := row O (Exec.prepend (px l) (px r)) (Exec.prepend (py l) (py r))
  (consN (ty l) (ty r)) O l r

def savedN (x : M) := both (no (test (Exec.tag x) (lit 1))) (no (test (Exec.tag x) (lit 2)))
def readN (a t : M) := both (test a (args (name (lo (lo a))) (hi a))) (test t (reveal a))

theorem saved_iff (x : M) : savedN x = O ↔ Exec.Saved x := by
  simp only [savedN,Exec.Saved,BoolCode.both_iff,BoolCode.no_iff,BoolCode.test_iff,Ne]
theorem read_iff (a t : M) : readN a t = O ↔ read a t := by
  simp only [readN,read,reveal,BoolCode.both_iff,BoolCode.test_iff]

theorem rowDecode {c : M} (h : c ≠ Z) : row (mode c) (px c) (py c) (ty c) (aux c) (lo c) (hi c) = c := by
  rw [row,mode,px,py,ty,aux,showScope,tree_decode h]


declare_model_quote qZExecDot for Exec.dot []

declare_model_quote qZExecFrame for Exec.frame static [n] [a, b] unfolding [Exec.frame]

declare_model_quote qZExecSummary for Exec.summary [a, b, c]

declare_model_quote qZExecTagged for Exec.tagged [a, b, c]

declare_model_quote qZExecGuard for Exec.guardBox [a, b, c, d] unfolding [Exec.guardBox, Exec.summaryAt]

declare_model_quote qZExecPrepend for Exec.prepend [a, b]

declare_model_quote qZWD for wd [a]

declare_model_quote qZWT for wt [a]

declare_model_quote qZPX for px [a]

declare_model_quote qZPY for py [a]

declare_model_quote qZTY for ty [a]

declare_model_quote qZAX for aux [a]

declare_model_quote qZMode for mode [a]

declare_model_quote qZRow for row [a, b, c, d, e, f, g]

declare_model_quote qZSave for savedN [a] unfolding [savedN, Exec.tag]

declare_model_quote qZRead for readN [a, b]

declare_model_quote qZClosure for closure [a, b]

declare_model_quote qZWrappedA for wrappedA [a, b, c, d, e]

declare_model_quote qZWrappedU for wrappedU [a, b, c, d]

declare_model_quote qZTokenCert for tokenCert []

declare_model_quote qZTagCert for tagCert [a, b, c, d]

declare_model_quote qZFunCert for funCert [a, b, c, d, e]

declare_model_quote qZNameCert for nameCert [a, b, c, d]

declare_model_quote qZGuardCert for guardCert [a, b, c, d, e]

declare_model_quote qZArrCert for arrCert [a, b, c, d, e]

declare_model_quote qZUniCert for uniCert [a, b, c, d, e]

declare_model_quote qZNilCert for nilCert []

declare_model_quote qZConsCert for consCert [a, b]

end Aperture.PRA.Finite.Expr.Data
