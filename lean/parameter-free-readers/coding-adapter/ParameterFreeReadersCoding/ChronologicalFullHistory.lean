import ParameterFreeReadersCoding.ChronologicalDrawTree
import ParameterFreeReaders.DrawHistory

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge CPS ParameterFreeReaders.Stream

def ChronologicalReader.HistoryWitness {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    (replies labels : List Nat) : Prop :=
  ∃ g c, streamPrefix g replies.length=replies ∧
    DrawUntil d.op g replies.length (.eval d.term [] .done) 0 labels c

theorem ChronologicalReader.historyExists {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    {xs : List Nat} (h : d.DrawPrefix xs) :
    ∃ ys, d.HistoryWitness xs ys := by
  obtain ⟨g,c,hg,hpath⟩ := h
  obtain ⟨ys,e,he⟩ := hpath.until (Nat.zero_le _) (Nat.le_refl _)
  exact ⟨ys,g,e,hg,he⟩

theorem equalPrefixAgree {g h : Nat → Nat} {n}
    (hp : streamPrefix g n=streamPrefix h n) : ∀ i<n,g i=h i := by
  intro i hi
  have he := congrArg (fun l : List Nat => l[i]?) hp
  rw [prefixLookup g n i hi,prefixLookup h n i hi] at he
  exact Option.some.inj he

theorem ChronologicalReader.historyUnique {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    {xs ys zs : List Nat} (h : d.HistoryWitness xs ys) (h' : d.HistoryWitness xs zs) : ys=zs := by
  obtain ⟨g,c,hg,hy⟩ := h
  obtain ⟨g',c',hg',hz⟩ := h'
  exact (hy.unique hz (equalPrefixAgree (hg.trans hg'.symm))).1

theorem ChronologicalReader.historyLegal {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    {xs ys : List Nat} (h : d.HistoryWitness xs ys) :
    History.Legal (LabelStep d.op) (.eval d.term [] .done) ys := by
  obtain ⟨_,_,_,he⟩ := h
  exact he.legal

theorem streamPrefix_append_drop {g : Nat → Nat} {xs : List Nat} {a : Nat}
    (h : streamPrefix g (xs++[a]).length=xs++[a]) : streamPrefix g xs.length=xs := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<xs.length
  · rw [prefixLookup g _ _ hi]
    have hi' : i<(xs++[a]).length := by simp; omega
    have he := congrArg (fun l : List Nat => l[i]?) h
    rw [prefixLookup g _ _ hi',List.getElem?_append_left hi] at he
    exact he
  · rw [List.getElem?_eq_none (by rw [prefixLength]; omega),List.getElem?_eq_none (by omega)]

theorem ChronologicalReader.historyExtend {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    {xs ys zs : List Nat} {a : Nat}
    (h : d.HistoryWitness xs ys) (h' : d.HistoryWitness (xs++[a]) zs) :
    ∃ tail : List Nat, tail≠[] ∧ zs=ys++tail := by
  obtain ⟨g,c,hg,hy⟩ := h
  obtain ⟨g',c',hg',hz⟩ := h'
  obtain ⟨as,bs,e,he,ha,hb⟩ := hz.split (k:=xs.length) (Nat.zero_le _) (by simp)
  have hag := equalPrefixAgree (hg.trans (streamPrefix_append_drop hg').symm)
  have hh := (hy.unique ha hag).1
  exact ⟨bs,hb.nonempty (by simp),he.trans (by rw [hh])⟩

/-- Canonical actual full history up to the last reply. Classical choice
only picks a witness of an already unique finite microstep trace. -/
noncomputable def ChronologicalReader.historyOf {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    (xs : List Nat) (h : d.DrawPrefix xs) : LegalHistory d.op d.term :=
  ⟨Classical.choose (d.historyExists h),d.historyLegal (Classical.choose_spec (d.historyExists h))⟩

theorem ChronologicalReader.historyOfWitness {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    (xs : List Nat) (h : d.DrawPrefix xs) : d.HistoryWitness xs (d.historyOf xs h).val :=
  Classical.choose_spec (d.historyExists h)

theorem ChronologicalReader.historyOfAppend {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    (xs : List Nat) (a : Nat) (h : d.DrawPrefix xs) (h' : d.DrawPrefix (xs++[a])) :
    ∃ tail : List Nat, tail≠[] ∧ (d.historyOf (xs++[a]) h').val=(d.historyOf xs h).val++tail :=
  d.historyExtend (d.historyOfWitness xs h) (d.historyOfWitness (xs++[a]) h')

theorem ChronologicalReader.historyOfNil {m : Nat} {p : PR 2} (d : ChronologicalReader p m)
    (h : d.DrawPrefix []) : (d.historyOf [] h).val=[] :=
  d.historyUnique (d.historyOfWitness [] h) ⟨fun _ => 0,_,rfl,.stop _⟩

#print axioms ChronologicalReader.historyOfAppend
#print axioms ChronologicalReader.historyOfNil

end ParameterFreeReaders.Buchholz
