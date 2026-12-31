import NativeRawForwardBridge
import OrderFormation

/-! Finite proof certificates for the original RawTypedFwd grammar. A
certificate includes actual forward-conversion witnesses: finite chains
of original TyStep reductions. This checker accepts the Ask rule as
well as the six usual typed formation rules. -/
namespace NativeQuery.NativeRawCertificate
open NativeLongAsk NativeLongAsk.FinitePlan.Numeric NativeLongAsk.OrderFormation

def ladder : Kind→Option Nat
  | .star=>some 0
  | .arr a .star=>(ladder a).map Nat.succ
  | _=>none

theorem ladderExact (n : Nat) : ladder (levelKind n)=some n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [levelKind,ladder,ih]

theorem ladderSound {k : Kind} {n : Nat} (h : ladder k=some n) : k=levelKind n := by
  induction k generalizing n with
  | star=>simp [ladder] at h; subst n; rfl
  | arr a b ia ib=>
    cases b with
    | arr x y=>simp [ladder] at h
    | star=>
      cases e : ladder a with
      | none=>simp [ladder,e] at h
      | some j=>simp [ladder,e] at h; subst n; rw [ia e]; rfl

def longLevel (g : Nat) (ctx : Nat→Nat) : Ty→Option Nat
  | .var i=>if (kindSort (ctx i)).level<g then some (ctx i) else none
  | .arr a b=>if longLevel g ctx a=some 0 ∧ longLevel g ctx b=some 0 then some 0 else none
  | .all k b=>do
    let n ← ladder k
    if (kindSort n).level<g ∧ longLevel g (setExtend n ctx) b=some 0 then some 0 else none
  | .lam k b=>do
    let n ← ladder k
    if (kindSort (n+1)).level<g ∧ longLevel g (setExtend n ctx) b=some 0 then some (n+1) else none
  | .app f a=>do
    let k ← longLevel g ctx f
    match k with
    | 0=>none
    | n+1=>if (kindSort (n+1)).level<g ∧ longLevel g ctx a=some n then some 0 else none

theorem longLevelComplete {g : Nat} {ctx : Nat→Nat} {a : Ty} {n : Nat}
    (h : RawLongTy g ctx a n) : longLevel g ctx a=some n := by
  induction h <;> simp_all [longLevel,ladderExact]

theorem longLevelSound {g : Nat} {ctx : Nat→Nat} {a : Ty} {n : Nat}
    (h : longLevel g ctx a=some n) : RawLongTy g ctx a n := by
  induction a generalizing ctx n with
  | var i=>
    simp only [longLevel] at h
    split at h
    · cases Option.some.inj h; exact .var rfl (by assumption)
    · contradiction
  | arr a b ia ib=>
    simp only [longLevel] at h
    split at h
    · rename_i hh; cases Option.some.inj h
      exact .arr (ia hh.1) (ib hh.2)
    · contradiction
  | all k b ih=>
    cases e : ladder k with
    | none=>simp [longLevel,e] at h
    | some j=>
      have eq := ladderSound e
      simp only [longLevel,e] at h
      dsimp at h
      split at h
      · rename_i hh; cases Option.some.inj h
        rw [eq]; exact .all hh.1 (ih hh.2)
      · contradiction
  | lam k b ih=>
    cases e : ladder k with
    | none=>simp [longLevel,e] at h
    | some j=>
      have eq := ladderSound e
      simp only [longLevel,e] at h
      dsimp at h
      split at h
      · rename_i hh; cases Option.some.inj h
        rw [eq]; exact .lam hh.1 (ih hh.2)
      · contradiction
  | app f a if' ia=>
    cases e : longLevel g ctx f with
    | none=>simp [longLevel,e] at h
    | some j=>
      cases j with
      | zero=>simp [longLevel,e] at h
      | succ j=>
        simp only [longLevel,e] at h
        dsimp at h
        split at h
        · rename_i hh; cases Option.some.inj h
          exact .app hh.1 (if' e) (ia hh.2)
        · contradiction

def conversion (a : Ty) : List Ty→Option Ty
  | []=>some a
  | b::p=>if b∈reductions a then conversion b p else none

theorem conversionSound {a b : Ty} {p : List Ty} (h : conversion a p=some b) : RawTyFwd a b := by
  induction p generalizing a with
  | nil=>cases Option.some.inj h; exact .refl _
  | cons x xs ih=>
    simp only [conversion] at h
    split at h
    · exact .step (reductionsExact.mp (by assumption)) (ih h)
    · contradiction

theorem conversionComplete {a b : Ty} (h : RawTyFwd a b) : ∃ p, conversion a p=some b := by
  induction h with
  | refl a=>exact ⟨[],rfl⟩
  | step h h' ih=>
    rename_i x y z
    obtain ⟨p,hp⟩:=ih
    exact ⟨y::p,by simp [conversion,reductionsExact.mpr h,hp]⟩

inductive Certificate where
  | var : Nat→Certificate
  | lam : Ty→Certificate→Certificate
  | app : Certificate→Certificate→Certificate
  | gen : Nat→Certificate→Certificate
  | spec : Certificate→Ty→Certificate
  | ask : Certificate→Certificate
  | conv : Certificate→List Ty→Certificate

def check (g : Nat) (ctx : Nat→Nat) (Γ : List Ty) : Certificate→Option (Term×Ty)
  | .var i=>do
    let a ← Γ[i]?
    pure (.var i,a)
  | .lam a p=>if longLevel g ctx a=some 0 then do
      let (t,b) ← check g ctx (a::Γ) p
      pure (.lam a t,.arr a b)
    else none
  | .app p q=>do
    let (f,.arr a b) ← check g ctx Γ p | none
    let (x,c) ← check g ctx Γ q
    if a=c then pure (.app f x,b) else none
  | .gen n p=>if (kindSort n).level<g then do
      let (t,b) ← check g (setExtend n ctx) (Γ.map (fun a=>a.ren (·+1))) p
      pure (.gen (levelKind n) t,.all (levelKind n) b)
    else none
  | .spec p a=>do
    let (f,.all k b) ← check g ctx Γ p | none
    let n ← ladder k
    if longLevel g ctx a=some n then pure (.spec f a,b.plug a) else none
  | .ask p=>do
    let (f,.arr a b) ← check g ctx Γ p | none
    if a=CN then pure (.ask f,b) else none
  | .conv p c=>do
    let (t,a) ← check g ctx Γ p
    let b ← conversion a c
    pure (t,b)

theorem checkComplete {g : Nat} {ctx : Nat→Nat} {Γ : List Ty} {t : Term} {a : Ty}
    (h : RawTypedFwd g ctx Γ t a) : ∃ p, check g ctx Γ p=some (t,a) := by
  induction h with
  | var h=>
    rename_i ctx' Γ' i a'
    exact ⟨.var i,by simp [check,h]⟩
  | lam h ht ih=>
    rename_i ctx' Γ' a' b m
    obtain ⟨p,hp⟩ := ih
    exact ⟨.lam a' p,by simp [check,longLevelComplete h,hp]⟩
  | app hf hx ihf ihx=>
    obtain ⟨p,hp⟩ := ihf
    obtain ⟨q,hq⟩ := ihx
    exact ⟨.app p q,by simp [check,hp,hq]⟩
  | gen h ht ih=>
    rename_i ctx' Γ' n b m
    obtain ⟨p,hp⟩ := ih
    exact ⟨.gen n p,by simp [check,h,hp]⟩
  | spec hf h ih=>
    rename_i ctx' Γ' f n b a'
    obtain ⟨p,hp⟩ := ih
    exact ⟨.spec p a',by simp [check,hp,ladderExact,longLevelComplete h]⟩
  | ask hf ih=>
    obtain ⟨p,hp⟩ := ih
    exact ⟨.ask p,by simp [check,hp]⟩
  | conv ht hc ih=>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨c,hc'⟩ := conversionComplete hc
    exact ⟨.conv p c,by simp [check,hp,hc']⟩

theorem checkSound {g : Nat} {ctx : Nat→Nat} {Γ : List Ty} {p : Certificate} {t : Term} {a : Ty}
    (h : check g ctx Γ p=some (t,a)) : RawTypedFwd g ctx Γ t a := by
  induction p generalizing ctx Γ t a with
  | var i=>
    cases e : Γ[i]? with
    | none=>simp [check,e] at h
    | some b=>simp [check,e] at h; rcases h with ⟨rfl,rfl⟩; exact .var e
  | lam b p ih=>
    simp only [check] at h
    split at h
    · rename_i hb
      cases e : check g ctx (b::Γ) p with
      | none=>simp [e] at h
      | some q=>
        obtain ⟨u,c⟩:=q
        simp [e] at h; rcases h with ⟨rfl,rfl⟩
        exact .lam (longLevelSound hb) (ih e)
    · contradiction
  | app p q ip iq=>
    cases e : check g ctx Γ p with
    | none=>simp [check,e] at h
    | some r=>
      obtain ⟨f,u⟩:=r
      cases u <;> simp [check,e] at h
      rename_i b c
      cases he : check g ctx Γ q with
      | none=>simp [he] at h
      | some r=>
        obtain ⟨x,d⟩:=r
        simp [he] at h
        rcases h with ⟨rfl,rfl,rfl⟩
        exact .app (ip e) (iq he)
  | gen n p ih=>
    simp only [check] at h
    split at h
    · rename_i hn
      cases e : check g (setExtend n ctx) (Γ.map (fun a=>a.ren (·+1))) p with
      | none=>simp [e] at h
      | some r=>
        obtain ⟨u,b⟩:=r
        simp [e] at h; rcases h with ⟨rfl,rfl⟩
        exact .gen hn (ih e)
    · contradiction
  | spec p u ih=>
    cases e : check g ctx Γ p with
    | none=>simp [check,e] at h
    | some r=>
      obtain ⟨f,b⟩:=r
      cases b <;> simp [check,e] at h
      rename_i k b
      cases he : ladder k with
      | none=>simp [he] at h
      | some n=>
        simp only [he,Option.bind_some] at h
        split at h
        · rename_i hu; simp at h; rcases h with ⟨rfl,rfl⟩
          rw [ladderSound he] at e
          exact .spec (ih e) (longLevelSound hu)
        · contradiction
  | ask p ih=>
    cases e : check g ctx Γ p with
    | none=>simp [check,e] at h
    | some r=>
      obtain ⟨f,u⟩:=r
      cases u <;> simp [check,e] at h
      rename_i b c
      rcases h with ⟨rfl,rfl,rfl⟩
      exact .ask (ih e)
  | conv p c ih=>
    cases e : check g ctx Γ p with
    | none=>simp [check,e] at h
    | some r=>
      obtain ⟨u,b⟩:=r
      simp [check,e] at h
      cases he : conversion b c with
      | none=>simp [he] at h
      | some d=>simp [he] at h; rcases h with ⟨rfl,rfl⟩
                exact .conv (ih e) (conversionSound he)

#print axioms longLevelSound
#print axioms longLevelComplete
#print axioms checkSound
#print axioms checkComplete
end NativeQuery.NativeRawCertificate
