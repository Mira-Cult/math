import WidthFivePaths
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace NativeQuery.ClockGatePaths
open Aperture.Graded Aperture.Tree Ordinal
open NativeQuery.ClockFiniteLower NativeQuery.TreeOrdinalInterpretation
noncomputable section

/-- Rank increment by an *actual callable physical box*: the witness is a
path of the original clock, valid with every suffix, not a typed script. -/
def Adds (b : Ordinal.{0}) (f : V) : Prop :=
  ∀ a k, ∃ y, Path 0 5 (.run a (.call f::k)) (.run y k) ∧
    ∀ hy : ObsAcc 0 5 y, ∃ ha : ObsAcc 0 5 a,
      ObsRank 0 5 a ha+b ≤ ObsRank 0 5 y hy

theorem addsGuard {b : Ordinal.{0}} {f:V}(h : Adds b f)(i:Nat)(r:Bool)(hi : 0 < i):
    Adds b (idGuard i r f) := by
  intro a k
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨y,p,hr⟩:=h (idGuard j (!r) a) (idReturn j r::k)
  refine ⟨idGuard j r y,?_ ,?_⟩
  · exact .next 0 (.inr rfl) (p.trans (.next 0 (.inr rfl) (.refl _)))
  · intro hy
    have hy' := obsAccEq 0 5 _ _ (atomIdGuard j r y) hy
    obtain ⟨ha,bnd⟩:=hr hy'
    let ha' := obsAccEq 0 5 _ _ (atomIdGuard j (!r) a) ha
    refine ⟨ha',?_⟩
    exact (obsRankEq 0 5 _ _ (atomIdGuard j (!r) a) ha ha') ▸
      ((obsRankEq 0 5 _ _ (atomIdGuard j r y) hy hy').symm ▸ bnd)

theorem addsWrap {b : Ordinal.{0}}{f:V}(h:Adds b f):Adds b (wrap 5 f):=
  addsGuard h 5 false (by decide)

theorem addsArgs {b : Ordinal.{0}}(s:List Guard)(hs:∀ z∈s,2≤z.1){f:V}(h:Adds b f):
    Adds b (args s f):=by
  induction s generalizing f with
  | nil=>exact h
  | cons z s ih=>
    obtain ⟨i,r⟩:=z
    exact ih (fun a ha=>hs a (List.mem_cons_of_mem _ ha))
      (addsGuard h _ _ (by have v:=hs (i,r) List.mem_cons_self; simp at v; omega))

theorem addsReturns {b : Ordinal.{0}}(s:List Guard)(hs:∀ z∈s,2≤z.1){f:V}(h:Adds b f):
    Adds b (afterReturns s f):=by
  induction s with
  | nil=>exact h
  | cons z s ih=>
    obtain ⟨i,r⟩:=z
    exact addsGuard (ih (fun a ha=>hs a (List.mem_cons_of_mem _ ha))) _ _
      (by have v:=hs (i,r) List.mem_cons_self; simp at v;omega)

theorem numeralTwo : ∀ z∈numeralGuards 1,2≤z.1:=by decide
theorem iterTwo : ∀ z∈iterGuardList 1,2≤z.1:=by decide
theorem stepTwo : ∀ z∈stepGuardList 1,2≤z.1:=by decide

theorem addsBaseClosure (p:Nat)(l:List V)(i:Nat)(hb:l[i]?=some (basal 5)):
    Adds (1:Ordinal.{0}) (.clos (p+2) l):=by
  intro a k
  refine ⟨gateBox 5 p (a::l),?_ ,?_⟩
  · take_step 0
    exact gateBuild 0 1 p a (a::l) (i+1) hb
      (by have hlt:= (List.getElem?_eq_some_iff.mp hb).choose; simp;omega) k
  · exact gateBase 0 1 p a l

/-- Iterate an arbitrary such actual physical operator via the ordinary
numerical loop. Positive guards around a stored step are harmless. -/
theorem addsLoop {b : Ordinal.{0}}{f:V}(h:Adds b f)(n:Nat)(a:V)(k:List I):
    ∃ y,Path 0 5 (.run a (.loop n f::k)) (.run y k)∧
      ∀ hy:ObsAcc 0 5 y,∃ ha:ObsAcc 0 5 a,
      ObsRank 0 5 a ha+b*(n:Ordinal.{0})≤ObsRank 0 5 y hy:=by
  induction n generalizing a with
  | zero=>exact ⟨a,.next 0 (.inr rfl) (.refl _),fun ha=>⟨ha,by simp⟩⟩
  | succ n ih=>
    obtain ⟨z,p,hz⟩:=addsWrap h a (.loop n f::k)
    obtain ⟨y,q,hy⟩:=ih z
    refine ⟨y,.next 0 (.inr rfl) (p.trans q),?_⟩
    intro ha
    obtain ⟨hz',hzy⟩:=hy ha
    obtain ⟨ha',haz⟩:=hz hz'
    refine ⟨ha',?_⟩
    have he:((n+1:Nat):Ordinal.{0})=1+(n:Ordinal.{0}):=by exact_mod_cast Nat.add_comm n 1
    rw [he,mul_add,mul_one,←add_assoc]
    exact (add_le_add haz le_rfl).trans hzy

/-- A closure builds a gate which on each query iterates the captured
physical operator. This is the genuine higher-order rank multiplication. -/
theorem addsSuccessorClosure (j:Nat)(f:V)(l:List V)(i:Nat)(hb:l[i]?=some (basal 5))
    (hf:Adds (omega0^(j:Ordinal.{0})) f):
    Adds (omega0^((j+1:Nat):Ordinal.{0})) (.clos 4 (f::l)):=by
  intro a k
  let x:=gateBox 5 2 (a::f::l)
  refine ⟨x,?_ ,?_⟩
  · take_step 0
    exact gateBuild 0 1 2 a (a::f::l) (i+2) hb
      (by have hlt: i<l.length:=(List.getElem?_eq_some_iff.mp hb).choose; simp;omega) k
  · intro hx
    obtain ⟨ha,_⟩:=gateBase 0 1 2 a (f::l) hx
    refine ⟨ha,?_⟩
    rw [Nat.cast_succ,Ordinal.opow_add_one,←Ordinal.iSup_mul_natCast,Ordinal.add_iSup]
    apply Ordinal.iSup_le
    intro n
    let z:=args (iterGuardList 1) a
    let w:=args (numeralGuards 1) f
    have hw:Adds (omega0^(j:Ordinal.{0})) w:=addsArgs _ numeralTwo hf
    obtain ⟨y,p,hy⟩:=addsLoop hw n z (returns (iterGuardList 1) (gateReturn 1++[.observe]))
    let out:=gateReturns 1 (afterReturns (iterGuardList 1) y)
    have hpath:Path 0 5 (step (clock 0 5) x [] n (.ask (gateF 5 2 (a::f::l)))) (.run out [.observe]):=
      (gateEnterTail 0 1 2 n (a::f::l) x []).trans
        ((pickedLoopSetup 0 1 n _ a f l (gateReturn 1++[.observe])).trans
        (p.trans ((guardReturn 0 5 (iterGuardList 1) y (gateReturn 1++[.observe])).trans
          (finishGate 0 1 _ [.observe]))))
    obtain ⟨hout,hr⟩:=gateReplyBound 0 1 2 n (a::f::l) out hx hpath
    have eq:atom out=atom y:=(gateReturnsAtom 1 _).trans (atomAfterReturns _ _)
    let hy':=obsAccEq 0 5 _ _ eq hout
    obtain ⟨hz,hzy⟩:=hy hy'
    have ea:atom z=atom a:=atomArgs _ _
    have haEq:ObsRank 0 5 z hz=ObsRank 0 5 a ha:=obsRankEq 0 5 _ _ ea hz ha
    have hyEq:ObsRank 0 5 out hout=ObsRank 0 5 y hy':=obsRankEq 0 5 _ _ eq hout hy'
    rw [haEq,←hyEq] at hzy
    exact hzy.trans (le_self_add.trans hr)

#print axioms addsGuard
#print axioms addsLoop
#print axioms addsSuccessorClosure
end
end NativeQuery.ClockGatePaths
