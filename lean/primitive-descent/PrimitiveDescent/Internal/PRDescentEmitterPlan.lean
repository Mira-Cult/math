import PrimitiveDescent.Internal.PRDescentEmit

/-! Typed proof plans for the 29 source-constructor emission lemmas.

Each macro only exposes the obligations of the pre-existing checked
walker constructors. The route-specific port expressions and attachment
proof remain typed terms supplied by each constructor. Intentional local
binder names are shared with those terms, as in a declaration macro.
No code, evaluator, source-admission predicate or semantic axiom changes.
-/
namespace Aperture.Graded.PrimitiveDescent.Walk

set_option hygiene false in
macro "descent_leaf_row " tag:num : tactic => do
  let n := tag.getNat
  unless (n < 3 || 24 ≤ n) && n ≤ 29 do
    Lean.Macro.throwErrorAt tag "leaf row requires a leaf-constructor tag"
  `(tactic| (
  intro N L R l
  rw [proof]
  refine noChild (K:=emitter) (t:=$tag) (by decide) (by decide) ?_))

set_option hygiene false in
macro "descent_unary_row " tag:num " using " child:term : tactic => `(tactic| (
  intro N L R l
  rw [proof]
  refine singleChild (K:=emitter) (t:=$tag) (by decide) (by decide) (by decide)
    $child ?_ ?_))

set_option hygiene false in
macro "descent_binary_row " tag:num " [" a:term ", " b:term "]" : tactic => `(tactic| (
  intro N L R l
  rw [proof]
  refine twoChildren (K:=emitter) (t:=$tag) (by decide) (by decide)
    $a $b ?_ ?_ ?_))

set_option hygiene false in
macro "descent_open_ports" : tactic => `(tactic| (
  refine routeOpen ?_
  intro D V z hd hv
  obtain ⟨hg,hn,ha,hb,hl⟩ := takePorts hv))

set_option hygiene false in
macro "descent_side_ports" : tactic => `(tactic| (
  refine routeSide ?_
  intro V z hv
  obtain ⟨hg,hn,ha,hb,hl⟩ := takePorts hv))

set_option hygiene false in
macro "descent_close" : tactic => `(tactic| (
  refine routeClose ?_
  intro D P V X Y z hd hp hv hx hy))

set_option hygiene false in
macro "descent_close_ports" : tactic => `(tactic| (
  refine routeClose ?_
  intro D P V X Y z hd hp hv hx hy
  obtain ⟨hg,hn,ha,hb,hl⟩ := takePorts hv))

end Aperture.Graded.PrimitiveDescent.Walk
