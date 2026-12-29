import SourceProofTransport.Sponsor.StockSponsorScope

/-!
**Search terms** · finite budget derivation | price formation |
source-independent warrant | sponsorship | local type checking

Formation of open prices. Each rule checks finite data, with no mention
of the command interpreter, possible runs, semantic suppliers or orders.
Cut is function binding. The two priced sides use the same signed port.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedFront.ScopeCredit
open ScopedSem (Algebra Objects Stack eval visible padding selectedD)
open RichGentzen.Internal (Typed opened room)

/-- Arithmetic prices only need the positive equality slots actually used.
No assumptions about truth, derivability or endpoints of equations. -/
def Lines (F : Frame) (xs : List (Role × Nat)) : Prop :=
  ∀ r i, (r,i) ∈ xs → ∃ a b, F[i]? = some ⟨r,pos (.eq a b)⟩

theorem fromLine {x y : E} (d : ILine k F x y) : Lines F d.hypotheses := by
  induction d with
  | hyp x y h =>
    intro r i mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact ⟨x,y,h.hit⟩
  | sym _ ih | succ _ ih | inj _ _ _ ih => exact ih
  | trans _ _ ih jh | add _ _ ih jh | mul _ _ ih jh =>
    intro r i mem
    exact (List.mem_append.mp mem).elim (ih _ _) (jh _ _)
  | _ => intro _ _ mem; contradiction

/-- A finite proof term, with ordered formula labels local to its ports.
Even the general identity rule needs two exact occurrences. -/
inductive Grant (k : Nat) : Frame → Plan → Type where
  | zero {F : Frame} : Grant k F .stop
  | cap {F : Frame} {p : Plan} : Grant k F p → Grant k F (.reserve p)
  | both {F : Frame} {p q : Plan} (b : Bool) : Grant k F p → Grant k F q → Grant k F (.both b p q)
  | route {F D : Frame} {p : Plan} (m : ThinMap F D) : Grant k D p → Grant k F (thin (routeIndices m) p)
  | bind {F : Frame} {l r : Role} {p q : Plan} (a : E) : OK k [] a .fm →
      Grant k (⟨l,neg a⟩::F) p → Grant k (⟨r,pos a⟩::F) q → Grant k F (cut p q)
  | split {F : Frame} {x l r : Role} {a b : E} {p : Plan} (h : Read F x (pos (.conj a b))) :
      Grant k (⟨l,pos a⟩::⟨r,pos b⟩::F) p → Grant k F (splitAt h.slot p)
  | pair {F : Frame} {x l r : Role} {a b : E} {p q : Plan} (h : Read F x (neg (.conj a b))) :
      Grant k (⟨l,neg a⟩::F) p → Grant k (⟨r,neg b⟩::F) q → Grant k F (offer h.slot p q)
  | gen {F : Frame} {x r : Role} {s : Nat} {a : E} {p : Plan} (n : Nat) (h : Read F x (neg (.all s a))) :
      bound (bracket F) ≤ n →
      Grant k (⟨r,neg (E.plug (.p s n) 0 a)⟩::F) p → Grant k F (family h.slot p)
  | deny {F : Frame} {x r : Role} {a : E} {p : Plan} (h : Read F x (pos (.neg a))) :
      Grant k (⟨r,neg a⟩::F) p → Grant k F (extend h.slot denyOut p)
  | affirm {F : Frame} {x r : Role} {a : E} {p : Plan} (h : Read F x (neg (.neg a))) :
      Grant k (⟨r,pos a⟩::F) p → Grant k F (extend h.slot affirmOut p)
  | spec {F : Frame} {x r : Role} {s : Nat} {a : E} {p : Plan} (t : E) (h : Read F x (pos (.all s a))) : OK k [] t (.obj s) →
      Grant k (⟨r,pos (E.plug t 0 a)⟩::F) p → Grant k F (extend h.slot selectBody p)
  | betaP {F : Frame} {x r : Role} {s : Nat} {a t : E} {p : Plan} (h : Read F x (pos (.ap (.abs s a) t))) :
      Grant k (⟨r,pos (E.plug t 0 a)⟩::F) p → Grant k F (aliasAt h.slot p)
  | betaN {F : Frame} {x r : Role} {s : Nat} {a t : E} {p : Plan} (h : Read F x (neg (.ap (.abs s a) t))) :
      Grant k (⟨r,neg (E.plug t 0 a)⟩::F) p → Grant k F (aliasAt h.slot p)
  | halt {F : Frame} {x : Role} (h : Read F x (pos .bot)) : Grant k F (haltAt h.slot)
  | linkAt {F : Frame} {x y : Role} {a : E} (h : Read F x (pos a)) (j : Read F y (neg a)) :
      Grant k F (link h.slot j.slot)
  | via {F : Frame} {x : Role} {a b : E} (xs : List (Role × Nat)) (h : Read F x (neg (.eq a b))) :
      Lines F xs → Grant k F (.reserve (.use (lineArgs xs (.one useLine (.slot h.slot))) .unit))
  | endAt {F : Frame} (xs : List (Role × Nat)) :
      Lines F xs → Grant k F (.reserve (.use (lineArgs xs (.one .stop .unit)) .unit))

theorem lineN {ρ : Scope} {g : Store} (w : Fits k ρ F g) (xs : List (Role × Nat))
    (lines : Lines F xs) (q : Arg) (hq : N ground (q.fill g)) :
    N ground ((lineArgs xs q).fill g) := by
  induction xs with
  | nil => exact hq
  | cons head xs ih =>
    rcases head with ⟨r,i⟩
    obtain ⟨a,b,hit⟩ := lines r i List.mem_cons_self
    have p : P ground (get g i) := w.read (r:=r) (m:=pos (.eq a b)) ⟨i,hit⟩
    exact passN p (ih (fun _ _ mem => lines _ _ (List.mem_cons_of_mem _ mem)))

theorem makeP {ρ : Scope} {g : Store} {a : E} {r : Role} {p : Plan}
    (f : typed k (bracket F)) (sorts : Typed k (visible ρ)) (w : Fits k ρ F g)
    (h : OK k [] a .fm) (l : Safe k (⟨r,neg a⟩::F) p) :
    P (port k ρ a) (.fn p g) :=
  fun _ hq => Funded.fn (l (typed_neg h f) _ sorts _ (w.cons hq))

/-- Soundness by induction on the finite formation tree, including both
premises of every split reserve and every use of a lexical assumption. -/
theorem Grant.safe {p : Plan} (u : Grant k F p) : Safe k F p := by
  induction u <;> intro f ρ sorts g w
  case zero => exact .zero
  case cap ih => exact .cap (ih f ρ sorts g w)
  case both b _ _ ih jh => exact .both b (ih f ρ sorts g w) (jh f ρ sorts g w)
  case route m _ ih =>
    exact .cap (ih (fun _ h => f _ (m.subset h)) ρ sorts _ (w.pull m))
  case bind a ha _ _ ih jh =>
    exact .cap (jh (typed_pos ha f) ρ sorts _ (w.cons (makeP f sorts w ha ih)))
  case split h _ ih =>
    have valid : OK k [] (.conj _ _) .fm := f _ h.mem
    cases valid with
    | conj l r =>
      apply Funded.cap
      apply w.read h
      apply splitN
      intro u v hl hr
      apply ih (typed_pos l (typed_pos r f)) ρ sorts
      apply Fits.cons
      · exact w.cons hr
      · exact hl
  case pair h _ _ ih jh =>
    have valid : OK k [] (.conj _ _) .fm := f _ h.mem
    cases valid with
    | conj l r =>
      exact .cap (pairP (makeP f sorts w l ih) (makeP f sorts w r jh) _ (w.read h))
  case gen _ h hf _ ih =>
    exact .cap (outP (oldFamily f sorts w h hf ih) _ (w.read h))
  case deny h _ ih =>
    have valid : OK k [] (.neg _) .fm := f _ h.mem
    cases valid with
    | neg inner =>
      exact .cap (ih (typed_neg inner f) ρ sorts _ (w.cons (denyN (w.read h))))
  case affirm h _ ih =>
    have valid : OK k [] (.neg _) .fm := f _ h.mem
    cases valid with
    | neg inner =>
      exact .cap (ih (typed_pos inner f) ρ sorts _ (w.cons (affirmP (w.read h))))
  case spec t h ht _ ih =>
    have valid : OK k [] (.all _ _) .fm := f _ h.mem
    cases valid with
    | all _ ha =>
      have contract := (select_actual sorts ha ht (w.read h)).2
      exact .cap (ih (typed_pos (opened ha ht) f) ρ sorts _ (w.cons contract))
  case betaP h _ ih =>
    have valid : OK k [] (.ap (.abs _ _) _) .fm := f _ h.mem
    obtain ⟨ht,eq⟩ := ScopedSem.beta (M:=algebra k) (σ:=padding) sorts valid
    apply Funded.cap
    apply ih (typed_pos ht f) ρ sorts
    apply w.cons
    simp only [signed,port]
    rw [←eq]
    exact w.read h
  case betaN h _ ih =>
    have valid : OK k [] (.ap (.abs _ _) _) .fm := f _ h.mem
    obtain ⟨ht,eq⟩ := ScopedSem.beta (M:=algebra k) (σ:=padding) sorts valid
    apply Funded.cap
    apply ih (typed_neg ht f) ρ sorts
    apply w.cons
    simp only [signed,port]
    rw [←eq]
    exact w.read h
  case halt h => exact .cap (w.read h _ (stopN _))
  case linkAt h j => exact .cap (w.read h _ (w.read j))
  case via xs h lines =>
    exact .cap (lineN w xs lines (.one useLine (.slot h.slot)) (useN (w.read h)) .unit rfl)
  case endAt xs lines =>
    exact .cap (lineN w xs lines (.one .stop .unit) (stopN _) .unit rfl)

#print axioms Grant.safe

end StockSponsor
