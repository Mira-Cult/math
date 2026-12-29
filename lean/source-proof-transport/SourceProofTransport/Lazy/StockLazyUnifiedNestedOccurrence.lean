import SourceProofTransport.Lazy.StockLazyUnifiedOccurrenceWorld

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Objects Stack eval visible push)

variable {R : Root} {k : Nat} {hk : 1 < k}

def Included (A B : CoreTests R k) : Prop :=
  ∀ {C a} (p : PCore (Code R k) k C a), A.admits p → B.admits p

theorem Included.base {A B : CoreTests R k} (h : Included A B)
    {C : Frame} {a : E} {p : CCell R k C (pos a)} (b : CoreBase A a p) :
    CoreBase B a p := by
  cases b with
  | neutral r => exact .neutral r
  | core p haveA => exact .core p (h p haveA)

theorem cross_neg_antitone {A B : CoreTests R k} (h : Included A B)
    {C : Frame} {a : E} {q : CCell R k C (neg a)} (old : CrossNeg (hk:=hk) B q) :
    CrossNeg (hk:=hk) A q := by
  intro D w b p haveA n z
  exact old w p (h.base haveA) z

theorem cross_pos_monotone {A B : CoreTests R k} (h : Included A B)
    {C : Frame} {a : E} {p : CCell R k C (pos a)} (old : CrossPos (hk:=hk) A p) :
    CrossPos (hk:=hk) B p := by
  intro D w b q haveB n z
  exact old w q (cross_neg_antitone h haveB) z

/-- Testing only the fully realized authored object admits more
positive roots. This is a directed refinement; its converse is not
used for negative or handed providers. -/
theorem selected_all_inclusion {s : Nat} (X : ActualInstances R k s) :
    Included (crossAlls (hk:=hk) X.candidate) (selectedAlls (hk:=hk) X) := by
  intro C a p h
  cases p with
  | family hf ha P g =>
    change crossAllTest (hk:=hk) X.candidate (.family hf ha P g) at h
    change selectionTest (hk:=hk) X (.family hf ha P g)
    simp only [crossAllTest,selectionTest] at h ⊢
    split at h
    · rename_i same
      cases same
      simp only [↓reduceDIte] at h ⊢
      intro D w t ht d auth q good
      exact h w ht d (X.exactTag t d auth) q good
    · contradiction
  | _ => exact h

theorem not_antitone {A B : CoreTests R k} (h : Included A B) :
    Included (crossNot (hk:=hk) B) (crossNot (hk:=hk) A) := by
  intro C a p old
  cases p with
  | deny q => exact cross_neg_antitone h old
  | _ => exact old

theorem and_monotone {A B D E' : CoreTests R k} (h : Included A B) (j : Included D E') :
    Included (crossAnd (hk:=hk) A D) (crossAnd (hk:=hk) B E') := by
  intro C a p old
  cases p with
  | pair p q => exact ⟨cross_pos_monotone h old.1,cross_pos_monotone j old.2⟩
  | _ => exact old

def Occurrence.narrow {A : CoreTests R k} {C : Frame} {a : E}
    {p : CCell R k C (pos a)} (o : Occurrence p hk) (h : Included o.candidate A) :
    Occurrence p hk :=
  ⟨A,cross_pos_monotone h o.realizes⟩

/-- A nested quantified value returned by an earlier genuine Spec
can be focused again at its own selected slot. A broader already
checked positive root is moved to its lawful selected witness tests;
the value and all original captures are literally unchanged. -/
def Occurrence.selectedFromSemantic (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {C : Frame} {s : Nat} {a : E} (sorts : Typed k (visible ρ))
    {p : CCell R k C (pos (E.all s a))} (o : Occurrence p hk)
    (attached : o.candidate = (eval (crossAlgebra R k hk) ρ σ (E.all s a)).2) :
    Occurrence p hk :=
  o.narrow (A:=selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts)) (by
    rw [attached]
    intro D b core good
    exact selected_all_inclusion (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s a sorts) core good)

/-- Exact returned-cell composition for two nested quantifier uses.
The first Spec's output is the second supplier. This includes the
canonical higher-sort Comp object as the first actual witness. -/
theorem nested_selected_spec (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {C : Frame} {s j : Nat} {a t u : E}
    (sorts : Typed k (visible ρ)) (body : OK k [s] (E.all j a) .fm)
    (secondBody : OK k [j] (E.plug t 1 a) .fm)
    (ht : t.kind k [] = some (.obj s)) (hu : u.kind k [] = some (.obj j))
    (tv : paint (visible ρ) t = t) (uv : paint (visible ρ) u = u)
    (p : CCell R k C (pos (E.all s (E.all j a))))
    (held : CrossPos (hk:=hk)
      (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s (E.all j a) sorts)) p) :
    CrossPos (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug u 0 (E.plug t 1 a))).2
      (.specOut u hu (.specOut t ht p)) := by
  have first : CrossPos (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug t 0 (E.all j a))).2
      (.specOut t ht p) := selected_projected_spec ρ σ sorts body ht tv p held
  let c : Occurrence (.specOut t ht p) hk :=
    ⟨(eval (crossAlgebra R k hk) ρ σ (E.plug t 0 (E.all j a))).2,first⟩
  let w := c.selectedFromSemantic ρ σ sorts (by rfl)
  apply selected_projected_spec ρ σ sorts secondBody hu uv
  exact w.realizes

/-- Two actual authored AllT heads, with the second using precisely
the first returned quantified cell at its newly bound slot zero. This
is an accessibility constructor, not a payment or an invented event. -/
theorem nested_selected_heads (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    {s j : Nat} {a t u : E}
    (sorts : Typed k (visible ρ)) (body : OK k [s] (E.all j a) .fm)
    (ht : t.kind k [] = some (.obj s)) (hu : u.kind k [] = some (.obj j))
    (tv : paint (visible ρ) t = t) (uv : paint (visible ρ) u = u)
    {C F : Frame} {r z l : Role} (original : Code R k F)
    (read : Read F r (pos (E.all s (E.all j a))))
    (second : Code R k (⟨z,pos (E.all j (E.plug t 1 a))⟩::F))
    (rest : Code R k (⟨l,pos (E.plug u 0 (E.plug t 1 a))⟩::⟨z,pos (E.all j (E.plug t 1 a))⟩::F))
    (g : Env (Code R k) k C F)
    (head1 : revealHead hk original = .rule (.allT s (E.all j a) t z read ht second))
    (head2 : revealHead hk second = .rule (.allT j (E.plug t 1 a) u l ⟨0,rfl⟩ hu rest))
    (held : CrossPos (hk:=hk)
      (selectedAlls (hk:=hk) (sourceInstances (crossAlgebra R k hk) ρ σ s (E.all j a) sorts)) (g.read read))
    (ih :
      CrossPos (hk:=hk) (eval (crossAlgebra R k hk) ρ σ (E.plug u 0 (E.plug t 1 a))).2
        (.specOut u hu (.specOut t ht (g.read read))) →
      accessible hk (.exec rest (.cons (.specOut u hu (.specOut t ht (g.read read)))
        (.cons (.specOut t ht (g.read read)) g)))) :
    accessible hk (.exec original g) := by
  have secondBody : OK k [j] (E.plug t 1 a) .fm := by
    have typed : OK k [] (E.all j (E.plug t 1 a)) .fm :=
      RichGentzen.Internal.opened body (OK.ofCheck ht)
    cases typed with
    | all _ matrix => exact matrix
  let after1 := Env.cons (r:=⟨z,pos (E.all j (E.plug t 1 a))⟩) (.specOut t ht (g.read read)) g
  apply accessible_go hk (y:=.exec second after1)
  · rw [next,head1]; rfl
  · apply accessible_go hk
      (y:=.exec rest (.cons (.specOut u hu (.specOut t ht (g.read read))) after1))
    · rw [next,head2]; rfl
    · exact ih (nested_selected_spec ρ σ sorts body secondBody ht hu tv uv _ held)

#print axioms nested_selected_heads
#print axioms selected_all_inclusion
#print axioms nested_selected_spec
end StockLazyUnifiedFront.ScopeCredit

