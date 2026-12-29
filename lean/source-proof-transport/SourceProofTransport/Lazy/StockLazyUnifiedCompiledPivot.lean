import SourceProofTransport.Lazy.StockLazyUnifiedOrientedPivot

set_option warningAsError true

namespace StockLazyUnifiedFront.ScopeCredit
open RichGentzen RichGentzen.Signed RichGentzen.Internal StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle View)
open StockLazyUnifiedCell StockLazyUnifiedCommand StockLazyUnifiedPlay
open ScopedSem (Algebra Objects Stack eval visible pullNames)

variable {R : Root} {k : Nat} {hk : 1 < k}

theorem Included.refl (X : CoreTests R k) : Included X X := fun _ h => h
theorem Included.trans {X Y Z : CoreTests R k} (h : Included X Y) (j : Included Y Z) :
    Included X Z := fun core valid => j core (h core valid)

/-- Both connectives are interpreted in the same cross-syntax pole.
The universal case takes all admissible semantic witnesses; the fixed
carrier is still CoreTests, not a recursively larger type universe. -/
def orientedAlgebra (R : Root) (k : Nat) (hk : 1 < k) : Algebra (CoreTests R k) :=
  { crossAlgebra R k hk with not := crossNot (hk:=hk), and := crossAnd (hk:=hk) }

structure PivotCones (center : CoreTests R k) where
  producer : CoreTests R k
  consumer : CoreTests R k
  produceInto : Included producer center
  demandFrom : Included center consumer

def PivotCones.exact (X : CoreTests R k) : PivotCones X :=
  ⟨X,X,Included.refl X,Included.refl X⟩

theorem PivotCones.aligned {X : CoreTests R k} (p : PivotCones X) :
    Included p.producer p.consumer := by
  intro C a q ok
  exact p.demandFrom q (p.produceInto q ok)

/-- Constructor-only authored pivot selection. Not reverses the cones;
And preserves them. At the real quantifier address the selected cone
admits only the typed object supplied by the actual captured valuation.
Both directions require no analyst-chosen comparator or material run. -/
def compilePivot (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k))
    (sorts : Typed k (visible ρ)) (a : E) :
    PivotCones (eval (orientedAlgebra R k hk) ρ σ a).2 :=
  match a with
  | .neg b =>
    let B := compilePivot ρ σ sorts b
    ⟨crossNot (hk:=hk) B.consumer,crossNot (hk:=hk) B.producer,
      not_antitone B.demandFrom,not_antitone B.produceInto⟩
  | .conj b c =>
    let B := compilePivot ρ σ sorts b
    let C := compilePivot ρ σ sorts c
    ⟨crossAnd (hk:=hk) B.producer C.producer,crossAnd (hk:=hk) B.consumer C.consumer,
      and_monotone B.produceInto C.produceInto,and_monotone B.demandFrom C.demandFrom⟩
  | .all s b =>
    let X := sourceInstances (orientedAlgebra R k hk) ρ σ s b sorts
    ⟨crossAlls (hk:=hk) X.candidate,selectedAlls (hk:=hk) X,
      Included.refl _,selected_all_inclusion X⟩
  | .slot j => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ (.slot j)).2
  | .p s j => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ (.p s j)).2
  | .zero => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ .zero).2
  | .succ x => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ (.succ x)).2
  | .add x y => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ (.add x y)).2
  | .mul x y => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ (.mul x y)).2
  | .abs s x => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ (.abs s x)).2
  | .bot => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ .bot).2
  | .eq x y => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ (.eq x y)).2
  | .ap x y => PivotCones.exact (eval (orientedAlgebra R k hk) ρ σ (.ap x y)).2

theorem actual_compiled_pivot {C F : Frame} {a : E} {l r : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (sorts : Typed k (visible ρ))
    (source : Handle R k F) (L : View R k (⟨l,neg a⟩::F)) (T : View R k (⟨r,pos a⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g) (wf : a.kind k [] = some .fm)
    (compiled : originalHead hk source = .rule (.cut a l r wf (.view L) (.view T)))
    (left : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg a))
      (d : Occurrence q hk), d.candidate = (compilePivot (hk:=hk) ρ σ sorts a).producer →
      OccurrenceEnv hk (.cons (r:=⟨l,neg a⟩) q (w.env g)) →
      accessible hk (.exec (.view L) (.cons q (w.env g))))
    (right : ∀ (o : Occurrence (.clos (.view L) g) hk),
      o.candidate = (compilePivot (hk:=hk) ρ σ sorts a).consumer →
      OccurrenceEnv hk (.cons (r:=⟨r,pos a⟩) (.clos (.view L) g) g) →
      accessible hk (.exec (.view T) (.cons (.clos (.view L) g) g))) :
    accessible hk (.exec (.authored source) g) :=
  original_oriented_cut source L T g world wf compiled _ _ (compilePivot (hk:=hk) ρ σ sorts a).aligned left right

/-- A source-owned selected quantifier can use the one selected cone
on both sides instead. This is the correct composition when the
original binder satisfies only its owned inputs, not unrelated d's. -/
theorem actual_selected_quant_pivot {C F : Frame} {s : Nat} {a : E} {l r : Role}
    (ρ : Objects (CoreTests R k)) (σ : Stack (CoreTests R k)) (sorts : Typed k (visible ρ))
    (source : Handle R k F) (L : View R k (⟨l,neg (E.all s a)⟩::F))
    (T : View R k (⟨r,pos (E.all s a)⟩::F))
    (g : Env (Code R k) k C F) (world : OccurrenceEnv hk g)
    (wf : (E.all s a).kind k [] = some .fm)
    (compiled : originalHead hk source = .rule (.cut (E.all s a) l r wf (.view L) (.view T)))
    (left : ∀ {D : Frame} (w : Future C D) (q : CCell R k D (neg (E.all s a)))
      (d : Occurrence q hk), d.candidate = (compilePivot (hk:=hk) ρ σ sorts (E.all s a)).consumer →
      OccurrenceEnv hk (.cons (r:=⟨l,neg (E.all s a)⟩) q (w.env g)) →
      accessible hk (.exec (.view L) (.cons q (w.env g))))
    (right : ∀ (o : Occurrence (.clos (.view L) g) hk),
      o.candidate = (compilePivot (hk:=hk) ρ σ sorts (E.all s a)).consumer →
      OccurrenceEnv hk (.cons (r:=⟨r,pos (E.all s a)⟩) (.clos (.view L) g) g) →
      accessible hk (.exec (.view T) (.cons (.clos (.view L) g) g))) :
    accessible hk (.exec (.authored source) g) :=
  original_oriented_cut source L T g world wf compiled _ _ (Included.refl _) left right

theorem actual_beta_pair {C : Frame} {s : Nat} {a t : E} (ρ : Objects (CoreTests R k))
    (σ : Stack (CoreTests R k)) (sorts : Typed k (visible ρ))
    (typed : OK k [] (.ap (.abs s a) t) .fm)
    (p : CCell R k C (pos (.ap (.abs s a) t))) (q : CCell R k C (neg (E.plug t 0 a)))
    (offer : CrossPos (hk:=hk) (eval (orientedAlgebra R k hk) ρ σ (.ap (.abs s a) t)).2 p)
    (demand : CrossNeg (hk:=hk) (compilePivot (hk:=hk) ρ σ sorts (E.plug t 0 a)).consumer q) :
    accessible hk (.play p q (.forth rfl (.nil _))) := by
  have d : CrossNeg (hk:=hk) (eval (orientedAlgebra R k hk) ρ σ (E.plug t 0 a)).2 q :=
    cross_neg_antitone (compilePivot (hk:=hk) ρ σ sorts (E.plug t 0 a)).demandFrom demand
  rw [← (ScopedSem.beta (M:=orientedAlgebra R k hk) (σ:=σ) sorts typed).2] at d
  exact offer (.id _) q d (.forth rfl (.nil _))

#print axioms compilePivot
#print axioms actual_compiled_pivot
#print axioms actual_selected_quant_pivot
#print axioms actual_beta_pair
end StockLazyUnifiedFront.ScopeCredit

