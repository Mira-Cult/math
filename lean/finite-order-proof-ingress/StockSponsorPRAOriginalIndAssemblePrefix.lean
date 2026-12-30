import StockSponsorPRAOriginalIndStencil

/-! Same historical induction program through its first owned Fresh.
The residual term is the actual compiled AllT/testBody continuation,
not a second implementation of check or induction. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Z3Source (Ctx Fm)
open RichGentzen (Br E Tree bound)
open RichGentzen.Signed (neg pos)
open StockIndMatrixEnvelope (WBody instBody)
open StockPALeavesSymbolicThree (impT rightF)
open StockPALeavesSymbolicSix (rightT)
open StockPALeavesSymbolicThree (testBody)

namespace IndFirst

def tail (l : Scope) (c : Ctx) (φ : Fm) (P S B : E) (T : Tree) (C : Br) : Tree :=
  let F := Induction.outer P S B C
  let n := bound F
  let a := E.p 0 n
  let na := E.number a
  let pa := instBody P a
  let H := rightF na pa (neg (E.arr na pa) :: F)
  let body := WBody P
  let w := E.abs 0 body
  let i := E.invariant w
  let j := E.induct w
  let g := E.conj i j
  let m := E.ap w a
  let V := pos (E.arr g m) :: H
  let B' := Induction.guard P S B C
  let yes := Tree.betaT 0 body a (.andT na pa
    (StockCanonicalSpec.identity pa (pos na :: pos pa :: pos (.conj na pa) :: rightT g m V)))
  let both := Tree.andF i j (Induction.invariant l c C φ P (neg i :: B')) T
  .allT 1 (testBody a) w (impT g m both yes)

end IndFirst

variable {X : Type} {u : X → Nat}
variable {l : X → Scope} {c : X → Ctx} {a : X → Fm}
variable {P S B : X → E} {T : X → Tree} {C : X → Br}

def Rep.IndFirst_tail (l₁ : Rep u l) (c₁ : Rep u c) (a₁ : Rep u a)
    (p : Rep u P) (s : Rep u S) (b : Rep u B) (t : Rep u T) (d : Rep u C) :
    Rep u (fun x => IndFirst.tail (l x) (c x) (a x) (P x) (S x) (B x) (T x) (C x)) := by
  simp only [IndFirst.tail]
  assemble_words

namespace IndFirst

def emitAssemble (l₁ : Rep u l) (c₁ : Rep u c) (a₁ : Rep u a)
    (p : Rep u P) (s : Rep u S) (b : Rep u B) (t : Rep u T) (d : Rep u C) :
    Rep u (fun x => Induction.assemble (l x) (c x) (a x) (P x) (S x) (B x) (T x) (C x)) := by
  let k := Rep.K (u := u) 0
  let gg := k.E_slot.E_number
  let step := k.E_all (gg.E_arr (p.E_arr s))
  let raw := gg.E_arr p
  let goal := k.E_all raw
  let F := p.Induction_outer s b d
  let n := F.RichGentzen_bound
  let v := k.E_p n
  let q := v.E_number
  let W := p.StockIndMatrixEnvelope_instBody v
  let later := l₁.IndFirst_tail c₁ a₁ p s b t d
  exact b.StockPALeavesSymbolicThree_impF (step.E_arr goal)
    (step.StockPALeavesSymbolicThree_impF goal
      (k.Tree_fresh raw n (q.StockPALeavesSymbolicThree_impF W later)))

theorem realAssemblePrefix (l₁ : Rep u l) (c₁ : Rep u c) (a₁ : Rep u a)
    (p : Rep u P) (s : Rep u S) (b : Rep u B) (t : Rep u T) (d : Rep u C) :
    (l₁.Induction_assemble c₁ a₁ p s b t d).out.pr =
      (emitAssemble l₁ c₁ a₁ p s b t d).out.pr := rfl

#print axioms realAssemblePrefix
end IndFirst
end StockSponsor.Static
