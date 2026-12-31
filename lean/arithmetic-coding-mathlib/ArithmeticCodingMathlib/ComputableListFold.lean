import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List


/-! List folds whose step is total recursive, not necessarily primitive
recursive. This is a generic numerical programming utility. -/
namespace Computable
variable {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]

def foldStep (h : α→σ→β→σ) (a : α) (s : σ × List β) : σ × List β :=
  match s.2 with
  | [] => s
  | b::bs => (h a s.1 b,bs)

def foldIter (h : α→σ→β→σ) (a : α) : Nat→σ × List β→σ × List β
  | 0,s => s
  | n+1,s => foldStep h a (foldIter h a n s)

omit [Primcodable α] [Primcodable β] [Primcodable σ] in
theorem foldIterComm (h : α→σ→β→σ) (a : α) (n : Nat) (s : σ×List β) :
    foldIter h a n (foldStep h a s)=foldStep h a (foldIter h a n s) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [foldIter,ih]

omit [Primcodable α] [Primcodable β] [Primcodable σ] in
theorem foldIterExact (h : α→σ→β→σ) (a : α) (l : List β) (x : σ) :
    foldIter h a l.length (x,l) = (l.foldl (h a) x,[]) := by
  induction l generalizing x with
  | nil=>rfl
  | cons b bs ih=>
    rw [List.length_cons, foldIter, ← foldIterComm]
    exact ih (h a x b)

def uncons (l : List β) : Option (β × List β) :=
  match l with | []=>none | b::bs=>some (b,bs)
theorem unconsPrim : Primrec (@uncons β) :=
  (Primrec.list_casesOn Primrec.id (Primrec.const none) (Primrec₂.option_some_iff.mpr Primrec₂.right)).of_eq fun l=>by cases l <;> rfl

theorem foldStepComp (h : α→σ→β→σ)
    (hh : Computable (fun p : α×σ×β => h p.1 p.2.1 p.2.2)) :
    Computable₂ (foldStep h) := by
  apply Computable₂.mk
  have hp : Computable (fun p : (α×(σ×List β)) × (β×List β) =>
      (h p.1.1 p.1.2.1 p.2.1, p.2.2)) :=
    (hh.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst)) (Computable.fst.comp Computable.snd)))).pair
      (Computable.snd.comp Computable.snd)
  exact (Computable.option_casesOn (unconsPrim.to_comp.comp (Computable.snd.comp Computable.snd))
    Computable.snd hp.to₂).of_eq fun p=>by cases h' : p.2.2 <;> simp [uncons,foldStep,h']

theorem listFoldl (f : α→List β) (g : α→σ) (h : α→σ→β→σ)
    (hf : Computable f) (hg : Computable g)
    (hh : Computable (fun p : α×σ×β => h p.1 p.2.1 p.2.2)) :
    Computable (fun a=> (f a).foldl (h a) (g a)) := by
  have hr :=  Computable.nat_rec (Computable.list_length.comp hf) (hg.pair hf)
    ((foldStepComp h hh).comp Computable.fst (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.fst.comp hr).of_eq fun a=>?_ 
  have e : ∀ n, Nat.rec (motive:=fun _=>σ×List β) (g a,f a)
      (fun _ s=> foldStep h a s) n=foldIter h a n (g a,f a) := by
    intro n; induction n with |zero=>rfl |succ n ih=>simp [foldIter,ih]
  rw [e,foldIterExact]
end Computable

