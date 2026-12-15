import Stair28.TwoProtectorReturn

namespace Stair28.TwoProtectorRestart
open TMLib.Generic
open Geometry (LR)
open TwoProtectorReturn
set_option autoImplicit false

abbrev C6 := Config 6 6 Int
def atR (q : Q) (h : Int) (l r : List Ink) : C6 := view q ⟨RESTORE,h,l,r⟩
def atL (q : Q) (h : Int) (l r : List Ink) : C6 := view q (LAt RESTORE h l r)
theorem atLR (q : Q) (h : Int) (x : Ink) (l r : List Ink) :
    atL q h (x::l) r = atR q h l (x::r) := rfl

private theorem step_raw (q q' : Q) (z : Z) (w : Ink) (d : LR) (m : Bool)
    (rule : trans6 q (shade z.read) = arm (shade w) d q' m) :
    target.step (view q z) = (view q' (z.move w d z.state),.executed m false) := by
  have tape : (view q z).write (shade w) = fun x => shade ((z.move w d z.state).cells x) := by
    funext x
    rw [Z.cells_move]
    by_cases hx : x = z.head <;> simp [Config.write,view,Z.view,hx]
  cases d <;> simp [target,Machine.step,view,Z.cells_here,rule,arm,Z.move,Geometry.line] at *
  · exact tape
  · exact tape

/-- Each step owns the full native tick, not just the clock count. -/
inductive Path6 : C6 → List Bool → C6 → Prop
  | done (c : C6) : Path6 c [] c
  | link {c n out : C6} {m : Bool} {obs : List Bool}
      (step : target.step c = (n,.executed m false)) (later : Path6 n obs out) :
      Path6 c (m::obs) out

namespace Path6

theorem append {a b c : C6} {x y : List Bool} (u : Path6 a x b) (v : Path6 b y c) :
    Path6 a (x++y) c := by
  induction u with
  | done => exact v
  | link h _ ih => exact .link h (ih v)

theorem exec {a b : C6} {marks : List Bool} (p : Path6 a marks b) :
    target.advance marks.length a = b ∧
    ∀ t (lt : t < marks.length), (target.step (target.advance t a)).2 =
      .executed marks[t] false := by
  induction p with
  | done => simp [Machine.advance]
  | @link a n out m events step _ ih =>
    constructor
    · simpa only [List.length_cons,Machine.advance,step] using ih.1
    · intro t lt
      cases t with
      | zero => rw [Machine.advance,step]; rfl
      | succ t =>
        rw [Machine.advance,step]
        exact ih.2 t (by simpa using lt)

theorem then_R {q q' : Q} {h : Int} {l r : List Ink} {x w : Ink} {m : Bool}
    {obs : List Bool} {out : C6}
    (hr : trans6 q (shade x) = arm (shade w) .right q' m)
    (rest : Path6 (atR q' (h+1) (w::l) r) obs out) :
    Path6 (atR q h l (x::r)) (m::obs) out :=
  .link (step_raw q q' ⟨RESTORE,h,l,x::r⟩ w .right m hr) rest

theorem then_L {q q' : Q} {h : Int} {l r : List Ink} {x w : Ink} {m : Bool}
    {obs : List Bool} {out : C6}
    (hr : trans6 q (shade x) = arm (shade w) .left q' m)
    (rest : Path6 (atL q' (h-1) l (w::r)) obs out) :
    Path6 (atL q h (x::l) r) (m::obs) out :=
  .link (step_raw q q' ⟨RESTORE,h,l,x::r⟩ w .left m hr) rest

end Path6

/-- The two physical protector writes and paid first X after the real mark. -/
theorem marked_handoff (p : Int) (bank : List Ink) :
    Path6 (atR 1 p (B::B::bank) [G]) [true,false,false,false]
      (atR 0 (p-2) bank [X,P,P]) := by
  apply Path6.then_L (q:=1) (q':=1) (h:=p) (l:=B::B::bank)
    (r:=[]) (x:=G) (w:=P) rfl
  apply Path6.then_L (q:=1) (q':=3) (h:=p-1) (l:=B::bank)
    (r:=[P]) (x:=B) (w:=P) rfl
  rw [atLR]
  apply Path6.then_R (q:=3) (q':=5) (h:=p-1-1) (l:=bank)
    (r:=[P,P]) (x:=B) (w:=X) rfl
  have step : Path6 (atL 5 (p-1-1+1) (P::X::bank) [P]) [false]
      (atL 0 (p-1-1+1-1) (X::bank) [P,P]) :=
    Path6.then_L (q:=5) (q':=0) (r:=[P]) (x:=P) (w:=P) rfl (.done _)
  simpa only [atLR,show p-1-1+1-1=p-2 by omega] using step

/-- The same three native moves as old paid feed, but actual B pays
the height loan on the right; the separate legacy B on the left is
the consumed coupon. -/
theorem paid6_one (h : Int) (l r : List Ink) :
    Path6 (atR 0 h (B::l) (X::r)) (off 3) (atR 0 (h-1) l (X::X::r)) := by
  apply Path6.then_L (q:=0) (q':=3) (l:=B::l) (r:=r) (x:=X) (w:=B) rfl
  rw [atLR]
  apply Path6.then_R (q:=3) (q':=5) (l:=l) (r:=B::r) (x:=B) (w:=X) rfl
  have last : Path6 (atL 5 (h-1+1) (B::X::l) r) [false]
      (atL 0 (h-1+1-1) (X::l) (X::r)) :=
    Path6.then_L (q:=5) (q':=0) (l:=X::l) (r:=r) (x:=B) (w:=X) rfl (.done _)
  simpa only [atLR,show h-1+1-1=h-1 by omega,List.replicate_succ,List.replicate_zero] using last

theorem paid6 (h : Int) (n : Nat) (r : List Ink) :
    Path6 (atR 0 h (run B n) (X::r)) (off (3*n))
      (atR 0 (h-n) [] (run X (n+1)++r)) := by
  induction n generalizing h r with
  | zero => simpa using Path6.done (atR 0 h [] (X::r))
  | succ n ih =>
    have first := paid6_one h (run B n) r
    have tail := ih (h-1) (X::r)
    have time : 3+3*n = 3*(n+1) := by omega
    have hh : h-1-(n:Int)=h-((n+1:Nat):Int) := by omega
    have xx : run X (n+1) ++ X::r=run X (n+1+1)++r := by
      simpa only [List.append_assoc,List.singleton_append,run_succ] using
        congrArg (fun xs => xs++r) (run_snoc X (n+1))
    rw [hh,xx] at tail
    simpa only [off_sum,time,run_succ,List.append_assoc,List.cons_append] using first.append tail


/-- No coupon remains: a final X creates one real P, then borrowing
that P reaches the next blank guard without another expansion. -/
theorem terminal6 (h : Int) (r : List Ink) :
    Path6 (atR 0 h [] (X::r)) (off 6) (atR 0 (h-2) [] (G::P::X::r)) := by
  change Path6 _ [false,false,false,false,false,false] _
  apply Path6.then_L (q:=0) (q':=3) (l:=[]) (r:=r) (x:=X) (w:=B) rfl
  change Path6 (atR 3 (h-1) [] (G::B::r)) _ _
  apply Path6.then_R (q:=3) (q':=5) (l:=[]) (r:=B::r) (x:=G) (w:=P) rfl
  rw [show h-1+1=h by omega]
  apply Path6.then_L (q:=5) (q':=0) (l:=[P]) (r:=r) (x:=B) (w:=X) rfl
  apply Path6.then_L (q:=0) (q':=4) (l:=[]) (r:=X::r) (x:=P) (w:=P) rfl
  change Path6 (atR 4 (h-1-1) [] (G::P::X::r)) _ _
  apply Path6.then_R (q:=4) (q':=5) (l:=[]) (r:=P::X::r) (x:=G) (w:=G) rfl
  have last : Path6 (atL 5 (h-1-1+1) [P,G] (X::r)) [false]
      (atL 0 (h-1-1+1-1) [G] (P::X::r)) :=
    Path6.then_L (q:=5) (q':=0) (l:=[G]) (r:=X::r) (x:=P) (w:=P) rfl (.done _)
  simpa only [atLR,show h-1-1+1-1 = h-2 by omega] using last

private theorem collect6 (h : Int) (l : List Ink) (n : Nat) :
    Path6 (atR 1 h l (run P n)) (off n) (atR 1 (h+n) (run B n++l) []) := by
  induction n generalizing h l with
  | zero => simpa using Path6.done (atR 1 h l [])
  | succ n ih =>
    have tail := ih (h+1) (B::l)
    have head := Path6.then_R (q:=1) (q':=1) (x:=P) (w:=B) (m:=false) rfl tail
    have t : run B n ++ B::l = run B (n+1)++l := by
      simpa only [List.append_assoc,List.singleton_append,run_succ] using
        congrArg (fun xs => xs++l) (run_snoc B n)
    rw [t] at head
    simpa only [off_succ,run_succ,show h+1+(n:Int)=h+((n+1:Nat):Int) by omega] using head

private theorem blankAt (q : Q) (h : Int) (l : List Ink) : atR q h l [] = atR q h l [G] := by
  refine congrArg (fun f => Config.mk (some q) h f) ?_
  funext x
  change shade ((⟨RESTORE,h,l,[]⟩ : Z).cells x) =
    shade ((⟨RESTORE,h,l,[G]⟩ : Z).cells x)
  unfold Z.cells
  by_cases hx : x < h
  · simp [hx]
  · cases (x-h).toNat <;> simp [hx]

/-- Full zero-word restart on the unchanged two-protector encoding.
The old published theorem gives the identical mark word, head,
and stable boundary for every z. -/
theorem restart6 (h : Int) (z : Nat) :
    Path6 (atR 0 h [] (G::run P (z+1)))
      (false :: (off (z+1) ++ [true] ++ off (3*z+9)))
      (atR 0 (h-2) [] (G::P::run X (z+1)++[P,P])) := by
  let p : Int := h+1+((z+1:Nat):Int)
  have collect := collect6 (h+1) [B] (z+1)
  rw [run_snoc,run_succ] at collect
  have start := Path6.then_R (q:=0) (q':=1) (x:=G) (w:=B) (m:=false) rfl collect
  have marked := marked_handoff p (run B z)
  have pay := paid6 (p-2) z [P,P]
  have hp : p-2-(z:Int)=h := by dsimp [p]; omega
  rw [hp] at pay
  have last := terminal6 h (run X z++[P,P])
  have go := pay.append (by simpa only [run_succ,List.cons_append] using last)
  have loop := marked.append go
  have hs : [true,false,false,false] ++ (off (3*z) ++ off 6) =
      [true] ++ off (3*z+9) := by
    change [true] ++ off 3 ++ (off (3*z) ++ off 6) = _
    rw [List.append_assoc,off_sum,off_sum,show 3+(3*z+6)=3*z+9 by omega]
  rw [hs] at loop
  rw [run_succ B z] at start
  rw [blankAt 1 (h+1+((z+1:Nat):Int)) (B::B::run B z)] at start
  have whole := start.append loop
  simpa only [List.cons_append,List.append_assoc,run_succ] using whole

/-- Eight primitive cold moves from the genuinely blank target,
marking at tick 1 and publishing exactly the first two zeros. -/
theorem cold6 :
    Path6 target.initial [false,true,false,false,false,false,false,false]
      (atR 0 (-2) [] [G,P,P,P]) := by
  have eq : target.initial = atR 0 0 [] [] := by
    refine congrArg (fun tape => Config.mk (some 0) (0:Int) tape) ?_
    funext x
    change (0:I) = shade ((⟨RESTORE,0,[],[]⟩ : Z).cells x)
    by_cases hx : x < 0 <;> simp [Z.cells,hx,shade]
  rw [eq,blankAt]
  apply Path6.then_R (q:=0) (q':=1) (l:=[]) (r:=[]) (x:=G) (w:=B) rfl
  change Path6 (atR 1 1 [B] []) _ _
  rw [blankAt 1 1 [B]]
  change Path6 (atL 1 1 [G,B] []) _ _
  apply Path6.then_L (q:=1) (q':=1) (l:=[B]) (r:=[]) (x:=G) (w:=P) rfl
  apply Path6.then_L (q:=1) (q':=3) (l:=[]) (r:=[P]) (x:=B) (w:=P) rfl
  change Path6 (atR 3 (-1) [] [G,P,P]) _ _
  apply Path6.then_R (q:=3) (q':=5) (l:=[]) (r:=[P,P]) (x:=G) (w:=P) rfl
  apply Path6.then_L (q:=5) (q':=0) (l:=[P]) (r:=[P]) (x:=P) (w:=P) rfl
  apply Path6.then_L (q:=0) (q':=4) (l:=[]) (r:=[P,P]) (x:=P) (w:=P) rfl
  change Path6 (atR 4 (-2) [] [G,P,P,P]) _ _
  apply Path6.then_R (q:=4) (q':=5) (l:=[]) (r:=[P,P,P]) (x:=G) (w:=G) rfl
  exact Path6.then_L (q:=5) (q':=0) (l:=[G]) (r:=[P,P]) (x:=P) (w:=P) rfl (.done _)


theorem cold_events (t : Nat) (ht : t < 8) :
    target.eventSystem.BeepAt t ↔ machine.eventSystem.BeepAt t := by
  rw [target.eventSystem_beep,machine.eventSystem_beep]
  have k := cold6.exec.2 t ht
  have old := cold_path.observation ht
  rw [Z.blank_view] at old
  change (target.step (target.advance t target.initial)).2.beep = true ↔ _
  rw [k]
  change ([false,true,false,false,false,false,false,false] : List Bool)[t] = true ↔ _
  exact (Iff.of_eq (congrArg (fun b => b = true) old)).symm

theorem cold_boundary : target.run 8 = atR 0 (-2) [] [G,P,P,P] := cold6.exec.1

theorem zero_events (h : Int) (z t : Nat) (ht : t < 4*z+12) :
    let src : Z := ⟨FETCH,h,[],G::run P (z+1)⟩
    let dst := atR 0 h [] (G::run P (z+1))
    (target.step (target.advance t dst)).2.beep =
      (machine.step (machine.advance t src.view)).2.beep := by
  have scope : t < (false :: (off (z+1) ++ [true] ++ off (3*z+9))).length :=
    (restart_ticks z).symm ▸ ht
  have a := (restart6 h z).exec.2 t scope
  have b := (restart h z).observation scope
  simp only [a]
  exact b.symm

end Stair28.TwoProtectorRestart
