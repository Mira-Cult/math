import InfinitaryTyped.Normalize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedTactic false
namespace Aperture.InfinitaryTyped
open Ordinal NativeQuery.TreeOrdinalInterpretation
open scoped Ordinal

theorem rankPos (a:Ordinal.{0}):1≤ω^a:=by
  simpa only [zero_add] using (Order.add_one_le_iff.mpr (opow_pos a omega0_pos))

theorem twoAddBound {a x y:Ordinal.{0}}(hx:x≤ω^a)(hy:y≤ω^a):
    x+y+1≤ω^(a+1):=by
  have b:ω^a<ω^(a+1):=(opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _)
  exact (isPrincipal_add_omega0_opow (a+1)
    (isPrincipal_add_omega0_opow (a+1) (hx.trans_lt b) (hy.trans_lt b))
    ((rankPos a).trans_lt b)).le

theorem oneAddBound {a x:Ordinal.{0}}(hx:x≤ω^a):x+1≤ω^(a+1):=by
  have h:=twoAddBound hx (y:=0) bot_le
  simpa using h

theorem Term.rankContractApp (k:Nat){Γ a b}(f:Term Γ (.arr a b))(x:Term Γ a):
    (contractApp k f x).rank≤max f.rank x.rank+max f.rank x.rank+1:=by
  have leSelf : max f.rank x.rank≤max f.rank x.rank+max f.rank x.rank:=le_self_add
  cases f <;> try exact add_le_add_left leSelf 1
  case lam t=>
    simp only [contractApp]
    split
    · apply (rankBeta t x).trans
      have m:t.rank≤max (Term.lam t).rank x.rank:=(le_of_lt (lt_add_one _)).trans (le_max_left _ _)
      exact (add_le_add (le_max_right _ _) m).trans (le_of_lt (lt_add_one _))
    · exact add_le_add_left leSelf 1

theorem Term.rankContractFst (k:Nat){Γ a b}(p:Term Γ (.prod a b)):
    (contractFst k p).rank≤p.rank+1:=by
  cases p <;> try exact le_rfl
  case pair x y=>
    simp only [contractFst]
    split
    · exact (le_max_left _ _).trans ((le_of_lt (lt_add_one _)).trans (le_of_lt (lt_add_one _)))
    · exact le_rfl

theorem Term.rankContractSnd (k:Nat){Γ a b}(p:Term Γ (.prod a b)):
    (contractSnd k p).rank≤p.rank+1:=by
  cases p <;> try exact le_rfl
  case pair x y=>
    simp only [contractSnd]
    split
    · exact (le_max_right _ _).trans ((le_of_lt (lt_add_one _)).trans (le_of_lt (lt_add_one _)))
    · exact le_rfl

theorem Term.rankPass {Γ a}(t:Term Γ a)(k:Nat):
    (t.pass k).rank≤ω^t.rank:=by
  induction t with
  | var | leaf=>exact bot_le
  | lam b ih=>exact oneAddBound ih
  | app f x ih jh=>
    have m:max (f.pass k).rank (x.pass k).rank≤ω^(max f.rank x.rank):=
      max_le (ih.trans (opow_le_opow_right omega0_pos (le_max_left _ _)))
        (jh.trans (opow_le_opow_right omega0_pos (le_max_right _ _)))
    exact (rankContractApp k _ _).trans (twoAddBound m m)
  | pair x y ih jh=>
    have m:max (x.pass k).rank (y.pass k).rank≤ω^(max x.rank y.rank):=
      max_le (ih.trans (opow_le_opow_right omega0_pos (le_max_left _ _)))
        (jh.trans (opow_le_opow_right omega0_pos (le_max_right _ _)))
    exact oneAddBound m
  | fst p ih=>exact (rankContractFst k _).trans (oneAddBound ih)
  | snd p ih=>exact (rankContractSnd k _).trans (oneAddBound ih)
  | node f ih=>
    change (⨆ n,(f n|>.pass k).rank+1)≤ω^(⨆ n,(f n).rank+1)
    apply Ordinal.iSup_le
    intro n
    exact (oneAddBound (ih n)).trans
      (opow_le_opow_right omega0_pos (Ordinal.le_iSup (fun n=>(f n).rank+1) n))

theorem Term.normalizeBelow {Γ a}(t:Term Γ a)(k:Nat)(h:t.rank<ε₀):
    (t.normalize k).rank<ε₀:=by
  induction k generalizing t with
  | zero=>exact h
  | succ k ih=>
    apply ih
    apply (rankPass t (k+1)).trans_lt
    rw [←omega0_opow_epsilon 0] at h ⊢
    rw [omega0_opow_epsilon 0] at h
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr h

def Term.leading {Γ a}:Term Γ a→Bool
 | .leaf | .node _ | .lam _ | .pair _ _=>true
 | _=>false

theorem Term.arrowIntro {Γ a b}{t:Term Γ (.arr a b)}(h:t.leading=true):t.introForm=true:=by
  cases t <;> simp_all [leading,introForm]

theorem Term.prodIntro {Γ a b}{t:Term Γ (.prod a b)}(h:t.leading=true):t.introForm=true:=by
  cases t <;> simp_all [leading,introForm]

theorem Term.closedLeading {Γ a}(t:Term Γ a)(hΓ:Γ=[])(h:t.normalAbove 1):t.leading=true:=by
  induction t with
  | var v=>subst_vars;cases v
  | leaf | node | lam | pair=>rfl
  | @app Γ a b f x ih jh=>
    obtain e:=arrowIntro (ih hΓ h.1)
    rcases h.2.2 with l|l
    · simp [Ty.level] at l
    · rw [e] at l;contradiction
  | @fst Γ a b p ih=>
    obtain e:=prodIntro (ih hΓ h.1)
    rcases h.2 with l|l
    · simp [Ty.level] at l
    · rw [e] at l;contradiction
  | @snd Γ a b p ih=>
    obtain e:=prodIntro (ih hΓ h.1)
    rcases h.2 with l|l
    · simp [Ty.level] at l
    · rw [e] at l;contradiction

theorem Term.closedGroundRank {Γ a}(t:Term Γ a)(hΓ:Γ=[])(ha:a=Ty.o)
    (h:t.normalAbove 1)(e:Env Γ):
    NativeQuery.TreeOrdinalInterpretation.rank (cast (congrArg Denote ha) (t.eval e))=t.rank:=by
  induction t with
  | leaf=>rfl
  | node f ih=>
    have eq:ha=rfl:=Subsingleton.elim _ _
    rw [eq]
    change (⨆ n,NativeQuery.TreeOrdinalInterpretation.rank ((f n).eval e)+1)=_
    simp only [rank]
    congr 1;funext n
    have z:=ih n hΓ rfl (h n) e
    exact congrArg (fun v:Ordinal.{0}=>v+1) z
  | var v=>subst_vars;cases v
  | lam=>contradiction
  | pair=>contradiction
  | app f x ih jh=>have b:=closedLeading (.app f x) hΓ h;contradiction
  | fst p ih=>have b:=closedLeading (.fst p) hΓ h;contradiction
  | snd p ih=>have b:=closedLeading (.snd p) hΓ h;contradiction

theorem Term.groundBound (t:Term [] .o)(k:Nat)(h:t.ceiling k)(hr:t.rank<ε₀)(e:Env []):
    NativeQuery.TreeOrdinalInterpretation.rank (t.eval e)<ε₀:=by
  rw [←normalizeEval t k e]
  have n:=normalizeNormal k (normalOfCeiling h)
  change NativeQuery.TreeOrdinalInterpretation.rank (cast (congrArg Denote (rfl:Ty.o=Ty.o)) ((t.normalize k).eval e))<ε₀
  rw [closedGroundRank (t.normalize k) rfl rfl n e]
  exact normalizeBelow t k hr

#print axioms Term.rankPass
#print axioms Term.groundBound
end Aperture.InfinitaryTyped
