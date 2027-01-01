import Mathlib.Computability.Primrec.List
import ArithmeticCodingMathlib.ComputableListFold

/-! Primitive-recursive evaluation of finite-branching, bounded-depth
recursion with changing arguments. Explicit frontiers permit ordinary
primitive recursion, rather than recursing on a function space. -/
set_option autoImplicit false
namespace FiniteBranchingFold

variable {A B : Type}
variable (sub : A → List A) (base : A → B) (join : A → List B → B)

def evaluate : Nat → A → B
  | 0,a => base a
  | n+1,a => join a ((sub a).map (evaluate n))

def expand (xs : List (List A)) : List (List A) :=
  ((xs.headD []).flatMap sub)::xs

def frontiers (roots : List A) : Nat → List (List A)
  | 0=>[roots]
  | n+1=>expand sub (frontiers roots n)

theorem frontiersNonempty (roots : List A) (n : Nat) :
    frontiers sub roots n ≠ [] := by
  cases n <;> simp [frontiers,expand]

theorem expandAppend {xs ys : List (List A)} (h : xs ≠ []) :
    expand sub (xs++ys) = expand sub xs ++ ys := by
  cases xs with
  | nil => contradiction
  | cons x xs => rfl

theorem frontiersSucc (roots : List A) (n : Nat) :
    frontiers sub roots (n+1) = frontiers sub (roots.flatMap sub) n ++ [roots] := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change expand sub (frontiers sub roots (n+1)) = expand sub (frontiers sub (roots.flatMap sub) n) ++ [roots]
    rw [ih,expandAppend sub (frontiersNonempty sub _ _)]

def collapseStep (state : List B × List B) (a : A) : List B × List B :=
  ((state.1.drop (sub a).length),join a (state.1.take (sub a).length)::state.2)

def collapse (xs : List A) (ys : List B) : List B :=
  ((xs.foldl (collapseStep sub join) (ys,[])).2).reverse

theorem collapseFold (xs : List A) (f : A → B) (tail acc : List B) :
    xs.foldl (collapseStep sub join) ((xs.flatMap sub).map f ++ tail,acc) =
      (tail,(xs.map (fun a=>join a ((sub a).map f))).reverse ++ acc) := by
  induction xs generalizing tail acc with
  | nil=>simp
  | cons a xs ih=>
    simp only [List.flatMap_cons,List.map_append,List.append_assoc,List.foldl_cons,collapseStep]
    have e : (sub a).length = ((sub a).map f).length := by simp
    rw [e,List.drop_left,List.take_left]
    rw [ih]
    simp

theorem collapseExact (xs : List A) (f : A → B) :
    collapse sub join xs ((xs.flatMap sub).map f) =
      xs.map (fun a=>join a ((sub a).map f)) := by
  unfold collapse
  have h := collapseFold sub join xs f [] []
  simpa using congrArg (fun p : List B × List B=>p.2.reverse) h

def solve (layers : List (List A)) : List B :=
  match layers with
  | []=>[]
  | x::xs=>xs.foldl (fun prev level=>collapse sub join level prev) (x.map base)

theorem solveAppend {layers : List (List A)} (x : List A) (h : layers≠[]) :
    solve sub base join (layers++[x]) =
      collapse sub join x (solve sub base join layers) := by
  cases layers with
  | nil=>contradiction
  | cons a as=>simp [solve,List.foldl_append]

theorem solveExact (roots : List A) (n : Nat) :
    solve sub base join (frontiers sub roots n) = roots.map (evaluate sub base join n) := by
  induction n generalizing roots with
  | zero=>rfl
  | succ n ih=>
    rw [frontiersSucc,solveAppend sub base join _ (frontiersNonempty sub _ _),ih,
      collapseExact]
    rfl

/-- A natural size that strictly decreases along every immediate child
turns structurally recursive local equations into finite-depth
evaluation. The base case is not reached when depth exceeds size. -/
theorem evaluateStructural (size : A → Nat) (f : A → B)
    (smaller : ∀ a b,b ∈ sub a → size b < size a)
    (step : ∀ a,f a=join a ((sub a).map f)) (a : A) (n : Nat)
    (enough : size a < n) : evaluate sub base join n a=f a := by
  induction n generalizing a with
  | zero=>omega
  | succ n ih=>
    rw [evaluate,step a]
    congr 1
    apply List.map_congr_left
    intro b hb
    exact ih b (by have h:=smaller a b hb; omega)

section
variable [Primcodable A] [Primcodable B]
variable (hs : Primrec sub) (hb : Primrec base) (hj : Primrec₂ join)

private theorem headDPrim {C : Type*} [Primcodable C] (d : C) :
    Primrec (fun xs : List C=>xs.headD d) :=
  (Primrec.option_getD.comp Primrec.list_head? (Primrec.const d)).of_eq fun xs=>by cases xs <;> rfl

include hs in
theorem expandPrim : Primrec (expand sub) := by
  unfold expand
  exact Primrec.list_cons.comp
    (Primrec.list_flatMap (headDPrim []) (hs.comp Primrec.snd))
    Primrec.id

include hs in
theorem frontiersPrim : Primrec (fun p : List A × Nat=>frontiers sub p.1 p.2) := by
  have h := Primrec.nat_rec (Primrec.list_cons.comp (Primrec.id : Primrec (id : List A→List A)) (Primrec.const []))
    ((expandPrim sub hs).comp (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun p q=>by induction q with | zero=>rfl | succ n ih=>simp only [frontiers,ih]

include hs hj in
theorem collapseStepPrim :
    Primrec₂ (collapseStep sub join) := by
  unfold collapseStep
  have H : Primrec (fun p : (List B × List B) × A => (sub p.2).length) :=
    Primrec.list_length.comp (hs.comp Primrec.snd)
  exact (Primrec.list_drop.comp H (Primrec.fst.comp Primrec.fst)).pair
    (Primrec.list_cons.comp
      (hj.comp Primrec.snd (Primrec.list_take.comp H (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.fst))

include hs hj in
theorem collapsePrim : Primrec₂ (collapse sub join) := by
  unfold collapse
  exact Primrec.list_reverse.comp (Primrec.snd.comp
    (Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const []))
      ((collapseStepPrim sub join hs hj).comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd)).to₂))

include hs hb hj in
theorem solvePrim : Primrec (solve sub base join) := by
  have H : Primrec (fun layers : List (List A)=>
      (layers.tail).foldl (fun prev level=>collapse sub join level prev) ((layers.headD []).map base)) :=
    Primrec.list_foldl Primrec.list_tail
      (Primrec.list_map (headDPrim []) (hb.comp Primrec.snd).to₂)
      ((collapsePrim sub join hs hj).comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  apply H.of_eq
  intro xs
  cases xs <;> rfl

include hs hb hj in
theorem evaluateForestPrim :
    Primrec (fun p : List A × Nat=>p.1.map (evaluate sub base join p.2)) :=
  ((solvePrim sub base join hs hb hj).comp (frontiersPrim sub hs)).of_eq fun p=>solveExact sub base join p.1 p.2


include hs hb hj in
theorem evaluatePrim :
    Primrec (fun p : A × Nat=>evaluate sub base join p.2 p.1) := by
  have H : Primrec (fun p : A × Nat=>[p.1].map (evaluate sub base join p.2)) :=
    (evaluateForestPrim sub base join hs hb hj).comp
      ((Primrec.list_cons.comp Primrec.fst (Primrec.const [])).pair Primrec.snd)
  exact (Primrec.option_getD.comp (Primrec.list_head?.comp H) (hb.comp Primrec.fst)).of_eq fun p=>rfl

end

section
variable [Primcodable A] [Primcodable B]
variable (hs : Computable sub) (hb : Computable base) (hj : Computable₂ join)

theorem mapComputable {C D E : Type} [Primcodable C] [Primcodable D] [Primcodable E]
    (f : C → List D) (g : C → D → E) (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a => (f a).map (g a)) := by
  have H : Computable (fun a=> (f a).foldl (fun ys x=>g a x::ys) ([] : List E)) :=
    Computable.listFoldl f _ _ hf (Computable.const [])
      (Primrec.list_cons.to_comp.comp
        (hg.comp Computable.fst (Computable.snd.comp Computable.snd))
        (Computable.fst.comp Computable.snd))
  exact (Primrec.list_reverse.to_comp.comp H).of_eq fun a=>by
    induction f a with
    | nil=>rfl
    | cons x xs ih=>
      have e : ∀ (acc : List E), (xs.foldl (fun ys x=>g a x::ys) acc).reverse=
          acc.reverse++xs.map (g a) := by
        clear ih
        induction xs with
        | nil=>intro acc; simp
        | cons y ys h=>intro acc; rw [List.foldl_cons,h]; simp
      rw [List.foldl_cons,e]
      rfl

theorem flatMapComputable {C D E : Type} [Primcodable C] [Primcodable D] [Primcodable E]
    (f : C → List D) (g : C → D → List E) (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a => (f a).flatMap (g a)) := by
  have H : Computable (fun a => (f a).foldl (fun ys x=>ys++g a x) ([] : List E)) :=
    Computable.listFoldl f _ _ hf (Computable.const [])
      (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp Computable.fst (Computable.snd.comp Computable.snd)))
  apply H.of_eq
  intro a
  have e : ∀ (xs : List D) (acc : List E), xs.foldl (fun ys x=>ys++g a x) acc =
      acc++xs.flatMap (g a) := by
    intro xs; induction xs with
    | nil=>intro acc; simp
    | cons x xs ih=>intro acc; rw [List.foldl_cons,ih]; simp
  simpa using e (f a) []

include hs in
theorem expandComputable : Computable (expand sub) := by
  exact Primrec.list_cons.to_comp.comp
    (flatMapComputable (fun xs : List (List A)=>xs.headD []) (fun _ a=>sub a)
      (headDPrim []).to_comp (hs.comp Computable.snd)) Computable.id

include hs in
theorem frontiersComputable : Computable (fun p : List A × Nat=>frontiers sub p.1 p.2) := by
  have H := Computable.nat_rec (Computable.snd : Computable (Prod.snd : List A×Nat→Nat))
    (Primrec.list_cons.to_comp.comp Computable.fst (Computable.const []))
    ((expandComputable sub hs).comp (Computable.snd.comp Computable.snd)).to₂
  exact H.of_eq fun p=>by induction p.2 with | zero=>rfl | succ n ih=>simp only [frontiers,ih]

include hs hj in
theorem collapseStepComputable : Computable₂ (collapseStep sub join) := by
  unfold collapseStep
  have H : Computable (fun p : (List B × List B) × A => (sub p.2).length) :=
    Primrec.list_length.to_comp.comp (hs.comp Computable.snd)
  exact (Primrec.list_drop.to_comp.comp H (Computable.fst.comp Computable.fst)).pair
    (Primrec.list_cons.to_comp.comp
      (hj.comp Computable.snd (Primrec.list_take.to_comp.comp H (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.fst))

include hs hj in
theorem collapseComputable : Computable₂ (collapse sub join) := by
  unfold collapse
  exact Primrec.list_reverse.to_comp.comp (Computable.snd.comp
    (Computable.listFoldl Prod.fst (fun p : List A × List B=>(p.2,[])) _
      Computable.fst (Computable.snd.pair (Computable.const []))
      ((collapseStepComputable sub join hs hj).comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))))

include hs hb hj in
theorem solveComputable : Computable (solve sub base join) := by
  have H : Computable (fun layers : List (List A)=>
      (layers.tail).foldl (fun prev level=>collapse sub join level prev) ((layers.headD []).map base)) :=
    Computable.listFoldl List.tail _ _ Primrec.list_tail.to_comp
      (mapComputable (fun xs : List (List A)=>xs.headD []) (fun _ a=>base a)
        (headDPrim []).to_comp (hb.comp Computable.snd))
      ((collapseComputable sub join hs hj).comp (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))
  exact H.of_eq fun xs=>by cases xs <;> rfl

include hs hb hj in
theorem evaluateForestComputable :
    Computable (fun p : List A × Nat=>p.1.map (evaluate sub base join p.2)) :=
  ((solveComputable sub base join hs hb hj).comp (frontiersComputable sub hs)).of_eq fun p=>solveExact sub base join p.1 p.2

include hs hb hj in
theorem evaluateComputable :
    Computable (fun p : A × Nat=>evaluate sub base join p.2 p.1) := by
  have H : Computable (fun p : A × Nat=>[p.1].map (evaluate sub base join p.2)) :=
    (evaluateForestComputable sub base join hs hb hj).comp
      ((Primrec.list_cons.to_comp.comp Computable.fst (Computable.const [])).pair Computable.snd)
  exact (Primrec.option_getD.to_comp.comp (Primrec.list_head?.to_comp.comp H) (hb.comp Computable.fst)).of_eq fun p=>rfl

include hs hb hj in
theorem structuralComputable (size : A→Nat) (hsize : Computable size)
    (f : A→B) (smaller : ∀ a b,b∈sub a→size b<size a)
    (step : ∀ a,f a=join a ((sub a).map f)) : Computable f :=
  ((evaluateComputable sub base join hs hb hj).comp
    (Computable.id.pair (Computable.succ.comp hsize))).of_eq fun a=>
      evaluateStructural sub base join size f smaller step a (size a+1) (Nat.lt_succ_self _)

end
#print axioms solveExact
#print axioms evaluateForestPrim
#print axioms evaluateComputable
end FiniteBranchingFold
