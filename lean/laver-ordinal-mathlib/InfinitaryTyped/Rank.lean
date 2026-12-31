import InfinitaryTyped.Syntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
namespace Aperture.InfinitaryTyped
open Ordinal
open scoped Ordinal

theorem Term.rankSubst {Γ Δ a}(t:Term Γ a)(r:Sub Γ Δ)(β:Ordinal.{0})
    (h:∀ {b}(v:Var Γ b),(r v).rank≤β):
    (t.subst r).rank≤β+t.rank:=by
  induction t generalizing Δ with
  | var v=>simpa only [subst,rank,add_zero] using h v
  | @lam Γ a b t ih=>
    have h' : ∀ {c}(v:Var (a::Γ) c),(r.lift v).rank≤β:=by
      intro c v
      cases v with
      | zero=>exact bot_le
      | succ v=>rw [Sub.lift,Term.weaken,rankRename];exact h v
    simp only [subst,rank,←add_assoc]
    exact add_le_add_left (ih r.lift h') _
  | app f x ih jh=>
    simp only [subst,rank,←add_assoc]
    apply add_le_add_left
    apply max_le
    · exact (ih r h).trans (add_le_add_right (le_max_left _ _) _)
    · exact (jh r h).trans (add_le_add_right (le_max_right _ _) _)
  | pair f x ih jh=>
    simp only [subst,rank,←add_assoc]
    apply add_le_add_left
    apply max_le
    · exact (ih r h).trans (add_le_add_right (le_max_left _ _) _)
    · exact (jh r h).trans (add_le_add_right (le_max_right _ _) _)
  | fst p ih=>simp only [subst,rank,←add_assoc];exact add_le_add_left (ih r h) _
  | snd p ih=>simp only [subst,rank,←add_assoc];exact add_le_add_left (ih r h) _
  | leaf=>simp only [subst,rank,add_zero,zero_le]
  | node f ih=>
    simp only [subst,rank]
    apply Ordinal.iSup_le
    intro n
    apply (add_le_add_left (ih n r h) _).trans
    rw [add_assoc]
    exact add_le_add_right (Ordinal.le_iSup (fun m=>(f m).rank+1) n) _

theorem Term.rankBeta {Γ a b}(t:Term (a::Γ) b)(u:Term Γ a):
    (t.beta u).rank≤u.rank+t.rank:=by
  apply rankSubst
  intro c v
  cases v with
  | zero=>exact le_rfl
  | succ v=>exact bot_le

def Term.introForm {Γ a}:Term Γ a→Bool
 | .lam _ | .pair _ _=>true
 | _=>false

def Term.normalAbove (k:Nat){Γ a}:Term Γ a→Prop
 | .var _ | .leaf=>True
 | .lam b=>normalAbove k b
 | @Term.app _ a b f x=>normalAbove k f∧normalAbove k x∧((Ty.arr a b).level<k∨f.introForm=false)
 | .pair a b=>normalAbove k a∧normalAbove k b
 | @Term.fst _ a b p=>normalAbove k p∧((Ty.prod a b).level<k∨p.introForm=false)
 | @Term.snd _ a b p=>normalAbove k p∧((Ty.prod a b).level<k∨p.introForm=false)
 | .node f=>∀ n,normalAbove k (f n)

def Term.ceiling (k:Nat){Γ a}:Term Γ a→Prop
 | .var _=>a.level≤k
 | @Term.lam _ a b t=>(Ty.arr a b).level≤k∧ceiling k t
 | .app f x=>ceiling k f∧ceiling k x
 | @Term.pair _ a b f x=>(Ty.prod a b).level≤k∧ceiling k f∧ceiling k x
 | .fst p | .snd p=>ceiling k p
 | .leaf=>True
 | .node f=>∀ n,ceiling k (f n)

theorem Term.ceilingType {k Γ a}{t:Term Γ a}(h:t.ceiling k):a.level≤k:=by
  induction t with
  | var=>exact h
  | lam=>exact h.1
  | app f x ih _=>have := ih h.1;simp [Ty.level] at this;omega
  | pair=>exact h.1
  | fst p ih=>have := ih h;simp [Ty.level] at this;omega
  | snd p ih=>have := ih h;simp [Ty.level] at this;omega
  | leaf=>exact Nat.zero_le _
  | node f ih=>exact Nat.zero_le _

theorem Term.normalOfCeiling {k Γ a}{t:Term Γ a}(h:t.ceiling k):
    t.normalAbove (k+1):=by
  induction t with
  | var | leaf=>trivial
  | lam b ih=>exact ih h.2
  | app f x ih jh=>exact ⟨ih h.1,jh h.2,.inl (Nat.lt_succ_of_le (ceilingType h.1))⟩
  | pair a b ih jh=>exact ⟨ih h.2.1,jh h.2.2⟩
  | fst p ih=>exact ⟨ih h,.inl (Nat.lt_succ_of_le (ceilingType h))⟩
  | snd p ih=>exact ⟨ih h,.inl (Nat.lt_succ_of_le (ceilingType h))⟩
  | node f ih=>exact fun n=>ih n (h n)

theorem Term.introRename {Γ Δ a}(t:Term Γ a)(r:Ren Γ Δ):
    (t.rename r).introForm=t.introForm:=by cases t <;> rfl

theorem Term.normalRename {k Γ Δ a}{t:Term Γ a}(h:t.normalAbove k)(r:Ren Γ Δ):
    (t.rename r).normalAbove k:=by
  induction t generalizing Δ with
  | var | leaf=>trivial
  | lam b ih=>exact ih h r.lift
  | app f x ih jh=>exact ⟨ih h.1 r,jh h.2.1 r,by simpa only [introRename] using h.2.2⟩
  | pair a b ih jh=>exact ⟨ih h.1 r,jh h.2 r⟩
  | fst p ih=>exact ⟨ih h.1 r,by simpa only [introRename] using h.2⟩
  | snd p ih=>exact ⟨ih h.1 r,by simpa only [introRename] using h.2⟩
  | node f ih=>exact fun n=>ih n (h n) r

/-- Substitution can only introduce a root constructor where the substituted
variable has smaller type; a high variable must remain neutral. -/
def Sub.respects (k:Nat){Γ Δ}(r:Sub Γ Δ):Prop:=
  ∀ {a}(v:Var Γ a),(r v).normalAbove k∧(k≤a.level→(r v).introForm=false)

theorem Sub.respectsLift {k Γ Δ a}{r:Sub Γ Δ}(h:r.respects k):
    Sub.respects k (r.lift (a:=a)):=by
  intro b v
  cases v with
  | zero=>exact ⟨trivial,fun _=>rfl⟩
  | succ v=>exact ⟨Term.normalRename (h v).1 _,fun e=>by simpa only [Sub.lift,Term.weaken,Term.introRename] using (h v).2 e⟩

theorem Term.introSubstHigh {k Γ Δ a}(t:Term Γ a)(r:Sub Γ Δ)(h:r.respects k)(ha:k≤a.level):
    (t.subst r).introForm=t.introForm:=by
  cases t with
  | var v=>exact (h v).2 ha
  | _=>rfl

theorem Term.normalSubst {k Γ Δ a}{t:Term Γ a}(h:t.normalAbove k)(r:Sub Γ Δ)(hr:r.respects k):
    (t.subst r).normalAbove k:=by
  induction t generalizing Δ with
  | var v=>exact (hr v).1
  | leaf=>trivial
  | lam b ih=>exact ih h r.lift (Sub.respectsLift hr)
  | @app Γ a b f x ih jh=>
    refine ⟨ih h.1 r hr,jh h.2.1 r hr,?_⟩
    rcases h.2.2 with p|p
    · exact .inl p
    · by_cases e:(Ty.arr a b).level<k
      · exact .inl e
      · exact .inr ((introSubstHigh f r hr (Nat.le_of_not_gt e)).trans p)
  | pair a b ih jh=>exact ⟨ih h.1 r hr,jh h.2 r hr⟩
  | @fst Γ a b p ih=>
    refine ⟨ih h.1 r hr,?_⟩
    rcases h.2 with q|q
    · exact .inl q
    · by_cases e:(Ty.prod a b).level<k
      · exact .inl e
      · exact .inr ((introSubstHigh p r hr (Nat.le_of_not_gt e)).trans q)
  | @snd Γ a b p ih=>
    refine ⟨ih h.1 r hr,?_⟩
    rcases h.2 with q|q
    · exact .inl q
    · by_cases e:(Ty.prod a b).level<k
      · exact .inl e
      · exact .inr ((introSubstHigh p r hr (Nat.le_of_not_gt e)).trans q)
  | node f ih=>exact fun n=>ih n (h n) r hr

theorem Term.normalBeta {k Γ a b}{t:Term (a::Γ) b}{u:Term Γ a}
    (ht:t.normalAbove k)(hu:u.normalAbove k)(ha:a.level<k):
    (t.beta u).normalAbove k:=by
  apply normalSubst ht
  intro c v
  cases v with
  | zero=>exact ⟨hu,fun h=>False.elim (Nat.not_le_of_gt ha h)⟩
  | succ v=>exact ⟨trivial,fun _=>rfl⟩

#print axioms Term.rankSubst
#print axioms Term.normalBeta
end Aperture.InfinitaryTyped
