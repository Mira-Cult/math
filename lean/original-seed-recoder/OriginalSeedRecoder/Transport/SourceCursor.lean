import OriginalSeedRecoder.Transport.SourceSink

/-! A quantifier-free invariant may follow the input. It may mention an
    arbitrary numerical parameter. The hypothesis for growing one zone
    is used *outside* the arithmetic induction formula. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)


variable (p : M → M → M → Prop)
abbrev checks (p : M → M → M → Prop) :=
  Test (M:=M) (fun u => p (F u) (F (G u)) (G (G u)))

def offset (b x : M) := delayN (S (A b)) (I b) x

def route (x b z i a : M) :=
  Normal (scope z) → p z i a → p (sink b z x) (i ⊕ₚ offset b x) a
def card (x b z i a : M) :=
  pairN x (pairN b (pairN z (pairN i a)))
def parse {α : Sort _} (f : M → M → M → M → M → α) (v : M) :=
  f (F v) (F (G v)) (F (G (G v))) (F (G (G (G v)))) (G (G (G (G v))))
theorem parsed {α : Sort _} (f : M → M → M → M → M → α) (x b z i a : M) :
    parse f (card x b z i a) = f x b z i a := by
  simp only [parse,card,fstPair,sndPair]
theorem expose (v : M) : ∃ x b z i a, v = card x b z i a := by
  exact ⟨_,_,_,_,_,show v = parse card v from by simp only [parse,card,pair_decode]⟩

def reader (r : PR 1) (x b z i a : PR 1) :=
  either (BoolCode.no (both (BoolCode.test (View.chScope (raising Z Z) (scope z)) (scope z))
    (at1 r (pairN z (pairN i a)))))
    (at1 r (pairN (sink b z x) (pairN (i ⊕ₚ offset b x) a)))

theorem negPairImp (x y z : Prop) : (¬(x ∧ y) ∨ z) ↔ (x → y → z) := by
  by_cases t : x ∧ y
  · exact ⟨fun w _ _ => w.resolve_left (fun q => q t),fun h => .inr (h t.1 t.2)⟩
  · exact ⟨fun _ c d => (t ⟨c,d⟩).elim,fun _ => .inl t⟩

theorem readerIff (t : checks p) (v : M) :
    at1 (parse (reader t.code) sym) v = O ↔ parse (route p) v := by
  have E (z i a : M) : at1 t.code (pairN z (pairN i a)) = O ↔ p z i a := by
    rw [t.eval,fstPair,sndPair,fstPair,sndPair]
  simp only [parse,reader,route,View.Normal,raising,offset,omega_quote,
    BoolCode.either_iff,BoolCode.no_iff,ne_eq,BoolCode.both_iff,BoolCode.test_iff,E]
  exact negPairImp _ _ _

def descend (x b z i a : M) :=
  card (G (G x)) b (grow z (target b z (F (G x)))) (S i) a

theorem bySpine (t : checks p)
    (step : ∀ x b z i a : M, (F x = lit 4 → parse (route p) (descend x b z i a)) → route p x b z i a)
    (x b z i a : M) : route p x b z i a := by
  have all : ∀ u : M, at1 (parse (reader t.code) sym) u = O := by
    apply treeInduction first _ [parse descend sym]
    intro u ih
    obtain ⟨y,j,m,o,e,rfl⟩ := expose u
    rw [readerIff,parsed]
    apply step
    intro k
    have r := ih (parse descend sym) (by simp)
    have eq : at1 (parse descend sym) (card y j m o e) = descend y j m o e := by
      simp only [parse,descend,card,omega_quote,fstPair,sndPair]
    rw [eq,readerIff,fE,fE,card,fstPair] at r
    refine r ?_
    rw [descend,card,fstPair]
    exact leTrans (leSucc (fieldR _)) (strictData (by rw [k];exact leLiteral (show 1 ≤ 4 by decide)))
  have h := (readerIff p t _).mp (all (card x b z i a))
  rw [parsed] at h
  exact h

#print axioms bySpine
end Relay
end Aperture.PRA.Finite.Expr.Plain
