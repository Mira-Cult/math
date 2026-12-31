import ParameterFreeReaders.BuchholzWords

namespace ParameterFreeReaders.Buchholz

def wordTerm : List Principal → Term
  | [] => .zero
  | (i,a)::w => .cons i a (wordTerm w)

theorem wordTermLetters (t : Term) : wordTerm (letters t)=t := by
  induction t with
  | zero => rfl
  | cons i a t _ ih => simp [letters,wordTerm,ih]

theorem lettersWordTerm (w : List Principal) : letters (wordTerm w)=w := by
  induction w with
  | nil => rfl
  | cons p w ih => obtain ⟨i,a⟩ := p; simp [letters,wordTerm,ih]

end ParameterFreeReaders.Buchholz
