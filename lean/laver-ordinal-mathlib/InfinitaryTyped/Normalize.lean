import InfinitaryTyped.Rank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
namespace Aperture.InfinitaryTyped
open Ordinal
open scoped Ordinal

def Term.contractApp (k:Nat){Γ a b}(f:Term Γ (.arr a b))(x:Term Γ a):Term Γ b:=
  match f with
  | .lam t=>if (Ty.arr a b).level=k then t.beta x else .app f x
  | _=>.app f x

def Term.contractFst (k:Nat){Γ a b}(p:Term Γ (.prod a b)):Term Γ a:=
  match p with
  | .pair x _=>if (Ty.prod a b).level=k then x else .fst p
  | _=>.fst p

def Term.contractSnd (k:Nat){Γ a b}(p:Term Γ (.prod a b)):Term Γ b:=
  match p with
  | .pair _ y=>if (Ty.prod a b).level=k then y else .snd p
  | _=>.snd p

theorem Term.evalContractApp (k:Nat){Γ a b}(f:Term Γ (.arr a b))(x:Term Γ a)(e:Env Γ):
    (contractApp k f x).eval e=(Term.app f x).eval e:=by
  cases f <;> try rfl
  case lam t=>simp only [contractApp];split
              · exact evalBeta t x e
              · rfl

theorem Term.evalContractFst (k:Nat){Γ a b}(p:Term Γ (.prod a b))(e:Env Γ):
    (contractFst k p).eval e=(Term.fst p).eval e:=by
  cases p <;> try rfl
  case pair x y=>simp only [contractFst];split <;> rfl

theorem Term.evalContractSnd (k:Nat){Γ a b}(p:Term Γ (.prod a b))(e:Env Γ):
    (contractSnd k p).eval e=(Term.snd p).eval e:=by
  cases p <;> try rfl
  case pair x y=>simp only [contractSnd];split <;> rfl

def Term.pass (k:Nat){Γ a}:Term Γ a→Term Γ a
 | .var v=>.var v
 | .lam b=>.lam (pass k b)
 | .app f x=>contractApp k (pass k f) (pass k x)
 | .pair f x=>.pair (pass k f) (pass k x)
 | .fst p=>contractFst k (pass k p)
 | .snd p=>contractSnd k (pass k p)
 | .leaf=>.leaf
 | .node f=>.node fun n=>pass k (f n)

theorem Term.evalPass (k:Nat){Γ a}(t:Term Γ a)(e:Env Γ):
    (t.pass k).eval e=t.eval e:=by
  induction t with
  | var=>rfl
  | lam b ih=>funext x;exact ih (e.cons x)
  | app f x ih jh=>rw [pass,evalContractApp];simp only [eval,ih,jh]
  | pair f x ih jh=>simp only [pass,eval,ih,jh]
  | fst p ih=>rw [pass,evalContractFst];simp only [eval,ih]
  | snd p ih=>rw [pass,evalContractSnd];simp only [eval,ih]
  | leaf=>rfl
  | node f ih=>simp only [pass,eval,ih]

theorem Term.introPassHigh (k:Nat){Γ a}(t:Term Γ a)
    (h:k≤a.level):(t.pass k).introForm=t.introForm:=by
  cases t with
  | @app Γ u v f x=>
    simp only [pass]
    generalize e:f.pass k=F
    cases F <;> try rfl
    case lam b=>
      simp only [contractApp]
      have ne:(Ty.arr u a).level≠k:=by simp [Ty.level];omega
      simp only [ne,ite_false];rfl
  | @fst Γ u v p=>
    simp only [pass]
    generalize e:p.pass k=P
    cases P <;> try rfl
    case pair x y=>
      simp only [contractFst]
      have ne:(Ty.prod a v).level≠k:=by simp [Ty.level];omega
      simp only [ne,ite_false];rfl
  | @snd Γ u v p=>
    simp only [pass]
    generalize e:p.pass k=P
    cases P <;> try rfl
    case pair x y=>
      simp only [contractSnd]
      have ne:(Ty.prod u a).level≠k:=by simp [Ty.level];omega
      simp only [ne,ite_false];rfl
  | _=>rfl

theorem Term.normalContractApp (k:Nat){Γ a b}{f:Term Γ (.arr a b)}{x:Term Γ a}
    (hf:f.normalAbove k)(hx:x.normalAbove k)
    (h:(Ty.arr a b).level≤k∨f.introForm=false):
    (contractApp k f x).normalAbove k:=by
  cases f with
  | lam t=>
    have l:(Ty.arr a b).level≤k:=h.resolve_right (by simp [introForm])
    by_cases e:(Ty.arr a b).level=k
    · simp only [contractApp,e,ite_true]
      exact normalBeta hf hx (by simp [Ty.level] at e;omega)
    · simp only [contractApp,e,ite_false]
      exact ⟨hf,hx,.inl (Nat.lt_of_le_of_ne l e)⟩
  | _=>exact ⟨hf,hx,.inr rfl⟩

theorem Term.normalContractFst (k:Nat){Γ a b}{p:Term Γ (.prod a b)}
    (hp:p.normalAbove k)(h:(Ty.prod a b).level≤k∨p.introForm=false):
    (contractFst k p).normalAbove k:=by
  cases p with
  | pair x y=>
    have l:(Ty.prod a b).level≤k:=h.resolve_right (by simp [introForm])
    by_cases e:(Ty.prod a b).level=k
    · simp only [contractFst,e,ite_true];exact hp.1
    · simp only [contractFst,e,ite_false];exact ⟨hp,.inl (Nat.lt_of_le_of_ne l e)⟩
  | _=>exact ⟨hp,.inr rfl⟩

theorem Term.normalContractSnd (k:Nat){Γ a b}{p:Term Γ (.prod a b)}
    (hp:p.normalAbove k)(h:(Ty.prod a b).level≤k∨p.introForm=false):
    (contractSnd k p).normalAbove k:=by
  cases p with
  | pair x y=>
    have l:(Ty.prod a b).level≤k:=h.resolve_right (by simp [introForm])
    by_cases e:(Ty.prod a b).level=k
    · simp only [contractSnd,e,ite_true];exact hp.2
    · simp only [contractSnd,e,ite_false];exact ⟨hp,.inl (Nat.lt_of_le_of_ne l e)⟩
  | _=>exact ⟨hp,.inr rfl⟩

theorem Term.normalPass {Γ a}{t:Term Γ a}(k:Nat)(h:t.normalAbove (k+1)):
    (t.pass k).normalAbove k:=by
  induction t with
  | var | leaf=>trivial
  | lam b ih=>exact ih h
  | @app Γ a b f x ih jh=>
    apply normalContractApp k (ih h.1) (jh h.2.1)
    by_cases e:(Ty.arr a b).level≤k
    · exact .inl e
    · exact .inr ((introPassHigh k f (by omega)).trans
        (h.2.2.resolve_left (by omega)))
  | pair x y ih jh=>exact ⟨ih h.1,jh h.2⟩
  | @fst Γ a b p ih=>
    apply normalContractFst k (ih h.1)
    by_cases e:(Ty.prod a b).level≤k
    · exact .inl e
    · exact .inr ((introPassHigh k p (by omega)).trans
        (h.2.resolve_left (by omega)))
  | @snd Γ a b p ih=>
    apply normalContractSnd k (ih h.1)
    by_cases e:(Ty.prod a b).level≤k
    · exact .inl e
    · exact .inr ((introPassHigh k p (by omega)).trans
        (h.2.resolve_left (by omega)))
  | node f ih=>exact fun n=>ih n (h n)

def Term.normalize {Γ a}(t:Term Γ a):Nat→Term Γ a
 | 0=>t
 | k+1=>(t.pass (k+1)).normalize k

theorem Term.normalizeNormal {Γ a}{t:Term Γ a}(k:Nat)(h:t.normalAbove (k+1)):
    (t.normalize k).normalAbove 1:=by
  induction k generalizing t with
  | zero=>exact h
  | succ k ih=>exact ih (normalPass (k+1) h)

theorem Term.normalizeEval {Γ a}(t:Term Γ a)(k:Nat)(e:Env Γ):
    (t.normalize k).eval e=t.eval e:=by
  induction k generalizing t with
  | zero=>rfl
  | succ k ih=>rw [normalize,ih,evalPass]

#print axioms Term.normalizeNormal
#print axioms Term.normalizeEval
end Aperture.InfinitaryTyped
