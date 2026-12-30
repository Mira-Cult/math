import GradedClocks.Internal.ApertureTierOracle
import GradedClocks.Internal.ApertureTierPair
import SourceProofTransport.Calculus.GentzenOrdinalEPlan

set_option warningAsError true

namespace Aperture.Tier.LazyProofE
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (E Data Eval initial result)
open Aperture.Tier.Source.Tame (Check)
open Aperture.Tier.Source.AndIntro (join pairBody openBoth openTyped)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual Mark)
open Aperture.Descent (Stream)
open Native (typedSeed)

abbrev base : Ty := .ground
abbrev value : Ty := .arr base base
abbrev negative (a : Ty) := Ty.arr a base
abbrev positive (a : Ty) := Ty.arr (negative a) base
abbrev offer : Ty := positive value
abbrev pair : Ty := Source.andT offer offer

/-- The atom in this fixture is the source formula not Bot. A produced
function handles the actual Bot argument, without portfolio matching. -/
def finish : E := .bind .zero (.call 1 0)
def arm (body : E) : E := .bind (.lam body) (.call 1 0)
def identity : E := .ret 0
def sentinel : E := .succ 0

/-- The two computations in join are *lambda allocations*. Their
bodies remain dormant; this is not original Source.andR. -/
def givePair (L R : E) : E := .bind (join (.lam (arm L)) (.lam (arm R))) (.call 1 0)
def splitUsingLeft : E := openBoth 0 (.call 1 4)
def launched (L R : E) : E :=
  .bind (.lam finish) (.bind (.lam (givePair L R)) (.bind (.lam splitUsingLeft) (.call 1 0)))

def finishTyped (Γ : List Ty) : Check 0 Γ (.lam finish) (negative value) :=
  .lam (.bind .zero (.call (a:=base) rfl rfl))

def armTyped (Γ : List Ty) (b : E)
    (h : Check 0 (base::negative value::Γ) b base) :
    Check 0 Γ (.lam (arm b)) offer :=
  .lam (.bind (.lam h) (.call (a:=value) rfl rfl))

def goodArm (Γ : List Ty) : Check 0 Γ (.lam (arm identity)) offer :=
  armTyped Γ identity (.ret rfl)

def altArm (Γ : List Ty) : Check 0 Γ (.lam (arm sentinel)) offer :=
  armTyped Γ sentinel (.succ rfl)

def lazyJoin {Γ : List Ty} {m n : E} (p : Check 0 Γ m offer) (q : Check 0 (offer::Γ) n offer) :
    Check 0 Γ (join m n) pair :=
  .bind p (.bind q (Source.AndIntro.pairTyped rfl rfl))

def giveTyped (Γ : List Ty) (R : E) (typedR : Check 0 (offer::negative pair::Γ) (.lam (arm R)) offer) :
    Check 0 Γ (.lam (givePair identity R)) (positive pair) :=
  .lam (.bind (lazyJoin (goodArm _) typedR) (.call (a:=pair) rfl rfl))

def splitTyped (Γ : List Ty) :
    Check 0 (positive pair::negative value::Γ) (.lam splitUsingLeft) (negative pair) :=
  .lam (openTyped (a:=offer) (b:=offer) rfl (.call (a:=negative value) rfl rfl))

def launchTyped (Γ : List Ty) (R : E) (typedR : Check 0
    (offer::negative pair::negative value::Γ) (.lam (arm R)) offer) :
    Check 0 Γ (launched identity R) base :=
  .bind (finishTyped Γ) (.bind (giveTyped _ R typedR) (.bind (splitTyped _)
    (.call (a:=negative pair) rfl rfl)))

def source : Native.Ask.Source 0 :=
  ⟨launched identity identity,(launchTyped _ identity (goodArm _)).typing⟩

def changedDormant : Native.Ask.Source 0 :=
  ⟨launched identity sentinel,(launchTyped _ sentinel (altArm _)).typing⟩


theorem openActual {g : Stream} {ρc ρp : Aperture.Pure.Oracle.Env}
    {i a b : Nat} {M : E} {y : Data} {n : Nat}
    (has : ρc i = .clos (pairBody a b) ρp)
    (tail : Actual g (.run M (extend (ρp b) (extend (ρp a) ρc))) y
      (List.replicate n Mark.tick)) :
    Actual g (.run (openBoth i M) ρc) y (List.replicate (n+10) Mark.tick) := by
  let S : Data := .clos (.lam M) ρc
  let Su : Data := .clos M (extend (ρp a) ρc)
  unfold openBoth
  refine Actual.bind (x:=S) Actual.lam (Actual.call ?_)
  change Actual g (.invoke (ρc i) S) y (List.replicate (n+7) Mark.tick)
  rw [has]
  refine Actual.beta ?_
  unfold pairBody
  refine Actual.bind (x:=Su) (p:=List.replicate 3 Mark.tick) (q:=List.replicate (n+2) Mark.tick) ?_ ?_
  · exact Actual.call (.beta Actual.lam)
  · exact Actual.call (.beta tail)

def pairCapture (ρ : Aperture.Pure.Oracle.Env) (R : E) : Aperture.Pure.Oracle.Env :=
  let root := extend (.clos finish ρ) ρ
  let caller := extend (.clos (givePair identity R) root) root
  let atF := extend (.clos splitUsingLeft caller) root
  let both := extend (.clos (arm identity) atF) atF
  extend (.clos (arm R) both) both

/-- Real selected E derivation. The body of R is not inspected; the
actual pair nevertheless transports the right closure into the receiver
at slot0, while slot1 still contains the chosen left closure. -/
theorem exactLazy {g : Stream} (ρ : Aperture.Pure.Oracle.Env) (R : E) :
    Actual g (.run (launched identity R) ρ) (.num 0) (List.replicate 37 Mark.tick) := by
  unfold launched givePair splitUsingLeft join
  refine Actual.bind Actual.lam (Actual.bind Actual.lam (Actual.bind Actual.lam (Actual.call (.beta ?_))))
  refine Actual.bind (Actual.bind Actual.lam (Actual.bind Actual.lam Actual.lam)) (Actual.call (.beta ?_))
  refine openActual (ρp:=pairCapture ρ R) (a:=1) (b:=0) (i:=0) ?_ ?_
  · rfl
  · unfold finish arm identity
    exact Actual.call (.beta (Actual.bind Actual.lam
    (Actual.call (.beta (Actual.bind Actual.zero (Actual.call (.beta Actual.ret)))))))

theorem nominalNoRead (g : Stream) :
    Aperture.Pure.Oracle.Run g (.run source.term initial) (.num 0) :=
  (exactLazy initial identity).erases

theorem dormantNoRead (g : Stream) :
    Aperture.Pure.Oracle.Run g (.run changedDormant.term initial) (.num 0) :=
  (exactLazy initial sentinel).erases

/-- Public program calibration applies to the newly constructed typing,
without requiring a Source.fold derivation or the legacy E output. -/
theorem boundedNew {e : Aperture.Pure.Online.Test} (L : Aperture.Pure.Online.Library e) :
    let typed := typedSeed (source.readerTyped L)
    let w := guardFor typed.proof
    let ok := admits typed.proof (Nat.le_refl w)
    let body := Graded.Raw.annotate (Factor.program typed.proof) ok
    Graded.Clean (Graded.Raw.rules body) Graded.start ∧
      Tree.Below (Graded.Raw.runTree (Factor.program typed.proof) ok false) (Graded.cap 1 w false) := by
  exact ⟨(Native.budget (source.readerTyped L) (Nat.le_refl _)).1,
    (Native.budget (source.readerTyped L) (Nat.le_refl _)).2.2.2.1⟩

theorem deliversNew {e : Aperture.Pure.Online.Test} (L : Aperture.Pure.Online.Library e) (r : Stream) :
    let typed := typedSeed (source.readerTyped L)
    let w := guardFor typed.proof
    let ok := admits typed.proof (Nat.le_refl w)
    let body := Graded.Raw.annotate (Factor.program typed.proof) ok
    ∃ (x : Graded.Raw.Value (Factor.used typed.proof) w) (es xs : List Event),
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered w x ∧
      Graded.Trace (Graded.clock 1 w) Graded.clockLabel Graded.start xs
        (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered w (Graded.Raw.erase x) ∧
      xs.map Event.external = es ∧ xs.length = es.length := by
  dsimp only
  obtain ⟨_,x,es,xs,raw,del,clk,er,labels,length,_,_⟩ :=
    Native.delivery (source.readerTyped L) (Nat.le_refl _) r
  exact ⟨x,es,xs,raw,del,clk,er,labels,length⟩

#print axioms deliversNew
#print axioms source
#print axioms exactLazy
#print axioms boundedNew
end Aperture.Tier.LazyProofE
