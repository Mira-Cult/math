import Z2WarmOverlay96
namespace Z2Split20Cold
open TMLib.Sparse TMLib.Stream Z2WarmExact
def rows : List Entry := [
  ⟨0,0,⟨7,.right,.work 29,none⟩⟩,
  ⟨1,0,⟨2,.right,.work 2,none⟩⟩,
  ⟨1,1,⟨1,.right,.work 1,none⟩⟩,
  ⟨1,2,⟨2,.right,.work 1,none⟩⟩,
  ⟨1,3,⟨3,.right,.work 1,none⟩⟩,
  ⟨2,0,⟨1,.left,.work 3,none⟩⟩,
  ⟨2,1,⟨1,.right,.work 2,none⟩⟩,
  ⟨2,2,⟨2,.right,.work 2,none⟩⟩,
  ⟨2,3,⟨3,.right,.work 2,none⟩⟩,
  ⟨2,4,⟨4,.right,.work 2,none⟩⟩,
  ⟨2,5,⟨5,.right,.work 2,none⟩⟩,
  ⟨2,6,⟨6,.right,.work 2,none⟩⟩,
  ⟨2,12,⟨1,.right,.work 2,none⟩⟩,
  ⟨112,1,⟨1,.left,.work 112,none⟩⟩,
  ⟨3,1,⟨1,.left,.work 3,none⟩⟩,
  ⟨112,2,⟨2,.left,.work 112,none⟩⟩,
  ⟨3,2,⟨2,.left,.work 3,none⟩⟩,
  ⟨112,3,⟨3,.left,.work 112,none⟩⟩,
  ⟨3,3,⟨3,.left,.work 3,none⟩⟩,
  ⟨112,4,⟨4,.left,.work 112,none⟩⟩,
  ⟨3,4,⟨4,.left,.work 3,none⟩⟩,
  ⟨3,5,⟨5,.left,.work 3,none⟩⟩,
  ⟨3,6,⟨6,.left,.work 3,none⟩⟩,
  ⟨112,7,⟨8,.right,.work 4,none⟩⟩,
  ⟨3,7,⟨7,.right,.work 113,none⟩⟩,
  ⟨3,8,⟨1,.right,.work 7,none⟩⟩,
  ⟨3,16,⟨2,.right,.work 2,none⟩⟩,
  ⟨4,1,⟨1,.right,.work 4,none⟩⟩,
  ⟨4,2,⟨2,.right,.work 4,none⟩⟩,
  ⟨4,3,⟨3,.right,.work 4,none⟩⟩,
  ⟨4,4,⟨4,.right,.work 13,none⟩⟩,
  ⟨113,5,⟨1,.right,.work 7,none⟩⟩,
  ⟨5,1,⟨5,.right,.work 8,none⟩⟩,
  ⟨5,5,⟨5,.right,.work 14,none⟩⟩,
  ⟨5,12,⟨5,.right,.work 8,none⟩⟩,
  ⟨111,1,⟨12,.left,.work 111,none⟩⟩,
  ⟨6,1,⟨12,.left,.work 6,none⟩⟩,
  ⟨6,2,⟨2,.left,.work 6,none⟩⟩,
  ⟨111,3,⟨3,.left,.work 111,none⟩⟩,
  ⟨6,3,⟨3,.left,.work 6,none⟩⟩,
  ⟨6,6,⟨6,.left,.work 6,none⟩⟩,
  ⟨111,7,⟨11,.left,.work 18,none⟩⟩,
  ⟨6,8,⟨7,.right,.work 7,none⟩⟩,
  ⟨7,1,⟨8,.right,.work 2,none⟩⟩,
  ⟨7,2,⟨7,.right,.work 5,none⟩⟩,
  ⟨7,3,⟨14,.right,.work 9,none⟩⟩,
  ⟨7,4,⟨8,.right,.work 16,none⟩⟩,
  ⟨7,5,⟨7,.right,.work 11,none⟩⟩,
  ⟨7,6,⟨3,.right,.work 7,none⟩⟩,
  ⟨7,12,⟨8,.right,.work 2,none⟩⟩,
  ⟨8,1,⟨4,.right,.work 14,none⟩⟩,
  ⟨8,2,⟨2,.right,.work 5,none⟩⟩,
  ⟨8,3,⟨3,.right,.work 8,none⟩⟩,
  ⟨8,5,⟨5,.right,.work 1,none⟩⟩,
  ⟨8,12,⟨4,.right,.work 14,none⟩⟩,
  ⟨9,0,⟨3,.left,.work 10,none⟩⟩,
  ⟨9,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨9,2,⟨2,.right,.work 9,none⟩⟩,
  ⟨9,3,⟨3,.right,.work 9,none⟩⟩,
  ⟨9,4,⟨4,.right,.work 9,none⟩⟩,
  ⟨9,5,⟨5,.right,.work 9,none⟩⟩,
  ⟨9,11,⟨7,.right,.work 13,none⟩⟩,
  ⟨10,1,⟨1,.left,.work 10,none⟩⟩,
  ⟨10,2,⟨2,.left,.work 10,none⟩⟩,
  ⟨10,3,⟨3,.left,.work 10,none⟩⟩,
  ⟨10,4,⟨4,.left,.work 10,none⟩⟩,
  ⟨10,5,⟨5,.left,.work 10,none⟩⟩,
  ⟨10,6,⟨6,.right,.work 15,none⟩⟩,
  ⟨10,7,⟨2,.right,.work 4,none⟩⟩,
  ⟨10,8,⟨8,.right,.work 15,none⟩⟩,
  ⟨10,14,⟨3,.right,.work 7,none⟩⟩,
  ⟨11,0,⟨0,.left,.work 12,none⟩⟩,
  ⟨11,1,⟨1,.right,.work 11,none⟩⟩,
  ⟨11,2,⟨7,.right,.work 11,none⟩⟩,
  ⟨11,3,⟨3,.right,.work 11,none⟩⟩,
  ⟨12,1,⟨0,.left,.work 12,none⟩⟩,
  ⟨12,3,⟨9,.left,.work 111,none⟩⟩,
  ⟨12,7,⟨0,.left,.work 12,none⟩⟩,
  ⟨13,3,⟨3,.right,.work 13,none⟩⟩,
  ⟨13,4,⟨4,.right,.work 13,none⟩⟩,
  ⟨13,6,⟨3,.left,.work 17,none⟩⟩,
  ⟨13,9,⟨10,.left,.work 112,none⟩⟩,
  ⟨13,10,⟨0,.left,.work 17,none⟩⟩,
  ⟨13,12,⟨4,.left,.work 10,none⟩⟩,
  ⟨14,1,⟨1,.right,.work 14,none⟩⟩,
  ⟨14,2,⟨2,.right,.work 5,none⟩⟩,
  ⟨14,3,⟨3,.right,.work 14,none⟩⟩,
  ⟨14,4,⟨1,.right,.work 8,none⟩⟩,
  ⟨14,5,⟨5,.right,.work 1,none⟩⟩,
  ⟨14,12,⟨1,.right,.work 14,none⟩⟩,
  ⟨15,1,⟨1,.right,.work 15,none⟩⟩,
  ⟨15,2,⟨2,.right,.work 4,none⟩⟩,
  ⟨15,3,⟨6,.right,.work 4,none⟩⟩,
  ⟨16,0,⟨1,.right,.work 2,none⟩⟩,
  ⟨16,1,⟨1,.right,.work 16,none⟩⟩,
  ⟨16,2,⟨16,.right,.work 16,none⟩⟩,
  ⟨16,3,⟨3,.right,.work 16,none⟩⟩,
  ⟨16,4,⟨4,.right,.work 16,none⟩⟩,
  ⟨16,5,⟨5,.right,.work 16,none⟩⟩,
  ⟨17,2,⟨5,.left,.work 6,none⟩⟩,
  ⟨17,3,⟨6,.left,.work 10,none⟩⟩,
  ⟨17,4,⟨1,.left,.work 17,none⟩⟩,
  ⟨18,1,⟨1,.right,.work 9,none⟩⟩,
  ⟨18,3,⟨3,.right,.work 9,none⟩⟩,
  ⟨18,7,⟨7,.right,.work 20,some 0⟩⟩,
  ⟨20,11,⟨8,.right,.work 21,none⟩⟩,
  ⟨21,12,⟨1,.right,.work 22,none⟩⟩,
  ⟨22,3,⟨3,.right,.work 22,none⟩⟩,
  ⟨22,9,⟨3,.right,.work 23,none⟩⟩,
  ⟨23,0,⟨3,.right,.work 24,none⟩⟩,
  ⟨24,0,⟨15,.right,.work 25,none⟩⟩,
  ⟨25,0,⟨1,.left,.work 26,none⟩⟩,
  ⟨26,1,⟨12,.left,.work 6,none⟩⟩,
  ⟨26,3,⟨3,.left,.work 26,none⟩⟩,
  ⟨26,15,⟨5,.left,.work 26,none⟩⟩,
  ⟨29,0,⟨1,.right,.work 30,none⟩⟩,
  ⟨30,0,⟨3,.right,.work 31,none⟩⟩,
  ⟨31,0,⟨2,.right,.work 32,none⟩⟩,
  ⟨32,0,⟨1,.left,.work 33,none⟩⟩,
  ⟨33,2,⟨5,.left,.work 34,none⟩⟩,
  ⟨34,3,⟨3,.left,.work 35,none⟩⟩,
  ⟨35,1,⟨7,.left,.work 36,none⟩⟩,
  ⟨36,7,⟨9,.left,.work 37,none⟩⟩,
  ⟨37,0,⟨1,.right,.work 38,none⟩⟩,
  ⟨38,9,⟨2,.left,.work 39,none⟩⟩,
  ⟨39,1,⟨7,.right,.work 40,none⟩⟩,
  ⟨40,2,⟨7,.right,.work 41,none⟩⟩,
  ⟨41,7,⟨5,.right,.work 42,none⟩⟩,
  ⟨42,3,⟨3,.right,.work 43,none⟩⟩,
  ⟨43,5,⟨5,.right,.work 44,none⟩⟩,
  ⟨44,1,⟨1,.right,.work 45,none⟩⟩,
  ⟨45,0,⟨2,.right,.work 46,none⟩⟩,
  ⟨46,0,⟨1,.left,.work 47,none⟩⟩,
  ⟨47,2,⟨2,.left,.work 48,none⟩⟩,
  ⟨48,1,⟨1,.left,.work 49,none⟩⟩,
  ⟨49,5,⟨5,.left,.work 50,none⟩⟩,
  ⟨50,3,⟨3,.left,.work 51,none⟩⟩,
  ⟨51,5,⟨5,.left,.work 52,none⟩⟩,
  ⟨52,7,⟨0,.right,.work 53,none⟩⟩,
  ⟨53,5,⟨0,.left,.work 54,none⟩⟩,
  ⟨54,0,⟨7,.right,.work 55,none⟩⟩,
  ⟨55,0,⟨1,.right,.work 56,none⟩⟩,
  ⟨56,3,⟨14,.right,.work 57,none⟩⟩,
  ⟨57,5,⟨5,.right,.work 58,none⟩⟩,
  ⟨58,1,⟨1,.right,.work 59,none⟩⟩,
  ⟨59,2,⟨2,.right,.work 60,none⟩⟩,
  ⟨60,1,⟨1,.right,.work 61,none⟩⟩,
  ⟨61,0,⟨3,.left,.work 62,none⟩⟩,
  ⟨62,1,⟨1,.left,.work 63,none⟩⟩,
  ⟨63,2,⟨2,.left,.work 64,none⟩⟩,
  ⟨64,1,⟨1,.left,.work 65,none⟩⟩,
  ⟨65,5,⟨5,.left,.work 66,none⟩⟩,
  ⟨66,14,⟨3,.right,.work 67,none⟩⟩,
  ⟨67,5,⟨7,.right,.work 68,none⟩⟩,
  ⟨68,1,⟨1,.right,.work 69,none⟩⟩,
  ⟨69,2,⟨7,.right,.work 70,none⟩⟩,
  ⟨70,1,⟨1,.right,.work 71,none⟩⟩,
  ⟨71,3,⟨3,.right,.work 72,none⟩⟩,
  ⟨72,0,⟨0,.left,.work 73,none⟩⟩,
  ⟨73,3,⟨9,.left,.work 74,none⟩⟩,
  ⟨74,1,⟨7,.left,.work 75,none⟩⟩,
  ⟨75,7,⟨9,.left,.work 76,none⟩⟩,
  ⟨76,1,⟨1,.right,.work 77,none⟩⟩,
  ⟨77,9,⟨7,.right,.work 78,none⟩⟩,
  ⟨78,7,⟨4,.left,.work 79,none⟩⟩,
  ⟨79,7,⟨2,.right,.work 80,none⟩⟩,
  ⟨80,4,⟨4,.right,.work 81,none⟩⟩,
  ⟨81,9,⟨5,.left,.work 82,none⟩⟩,
  ⟨82,4,⟨4,.left,.work 83,none⟩⟩,
  ⟨83,2,⟨2,.left,.work 84,none⟩⟩,
  ⟨84,1,⟨1,.left,.work 85,none⟩⟩,
  ⟨85,7,⟨0,.right,.work 86,none⟩⟩,
  ⟨86,1,⟨1,.right,.work 87,none⟩⟩,
  ⟨87,2,⟨2,.right,.work 88,none⟩⟩,
  ⟨88,4,⟨4,.right,.work 89,none⟩⟩,
  ⟨89,5,⟨0,.left,.work 90,none⟩⟩,
  ⟨90,4,⟨1,.left,.work 91,none⟩⟩,
  ⟨91,2,⟨5,.left,.work 92,none⟩⟩,
  ⟨92,1,⟨7,.left,.work 93,none⟩⟩,
  ⟨93,0,⟨7,.right,.work 94,none⟩⟩,
  ⟨94,7,⟨0,.right,.work 95,none⟩⟩,
  ⟨95,5,⟨5,.right,.work 96,none⟩⟩,
  ⟨96,1,⟨1,.right,.work 97,none⟩⟩,
  ⟨97,0,⟨1,.left,.work 98,none⟩⟩,
  ⟨98,1,⟨1,.left,.work 99,none⟩⟩,
  ⟨99,5,⟨5,.left,.work 100,none⟩⟩,
  ⟨100,0,⟨1,.right,.work 101,none⟩⟩,
  ⟨101,5,⟨7,.right,.work 102,none⟩⟩,
  ⟨102,1,⟨1,.right,.work 103,none⟩⟩,
  ⟨103,1,⟨1,.right,.work 104,none⟩⟩,
  ⟨104,0,⟨0,.left,.work 105,none⟩⟩,
  ⟨105,1,⟨0,.left,.work 106,none⟩⟩,
  ⟨106,1,⟨0,.left,.work 107,none⟩⟩,
  ⟨107,7,⟨0,.left,.work 108,none⟩⟩,
  ⟨108,1,⟨0,.left,.work 109,none⟩⟩,
  ⟨109,7,⟨0,.left,.work 110,none⟩⟩,
  ⟨110,3,⟨9,.left,.work 111,none⟩⟩,
]
abbrev raw : Table := ofEntries rows
set_option maxRecDepth 10000 in
theorem chart : UniqueKeys rows ∧ rows.length=197 ∧
    (rows.flatMap fun e=>[e.read,e.arm.write]).eraseDups.length=16 ∧
    (rows.map Entry.state).eraseDups.length=111 := by unfold UniqueKeys; decide
private def writes : List (Int×Nat) := [(0,7),(1,1),(2,3),(3,2),(4,1),(3,5),(2,3),(1,7),(0,9),(-1,1),(0,2),(-1,7),(0,7),(1,5),(2,3),(3,5),(4,1),(5,2),(6,1),(5,2),(4,1),(3,5),(2,3),(1,5),(0,0),(1,0),(0,7),(1,1),(2,14),(3,5),(4,1),(5,2),(6,1),(7,3),(6,1),(5,2),(4,1),(3,5),(2,3),(3,7),(4,1),(5,7),(6,1),(7,3),(8,0),(7,9),(6,7),(5,9),(4,1),(5,7),(6,4),(5,2),(6,4),(7,5),(6,4),(5,2),(4,1),(3,0),(4,1),(5,2),(6,4),(7,0),(6,1),(5,5),(4,7),(3,7),(4,0),(5,5),(6,1),(7,1),(6,1),(5,5),(4,1),(5,7),(6,1),(7,1),(8,0),(7,0),(6,0),(5,0),(4,0),(3,0),(2,9),(1,12),(0,11),(-1,7),(0,8),(1,1),(2,3),(3,3),(4,15),(5,1),(4,5),(3,3),(2,3),(1,12),(0,7),(1,8),(2,3),(3,3),(4,5),(5,1),(6,1),(5,1),(4,5),(3,3),(2,3),(1,1),(2,14),(3,3),(4,5),(5,1),(6,1),(7,3),(6,1),(5,1),(4,5),(3,3),(2,3),(3,14),(4,5),(5,1),(6,1),(7,3),(8,3),(7,3),(6,1),(5,1),(4,5),(3,3),(4,7),(5,1),(6,1),(7,3),(8,3)]
private def replayTape : Int→Nat := writes.foldl (fun u (x,a)=>patch u x a) (fun _=>0)
def seedTape (x : Int) : Nat :=
  if x=-1 ∨ x=0 ∨ x=4 then 7
  else if x=1 ∨ x=5 ∨ x=6 then 1
  else if x=2 ∨ x=3 ∨ x=7 ∨ x=8 then 3 else 0
private theorem tapeEq : replayTape=seedTape := by
  funext x
  by_cases h0 : x=-1
  · subst x; decide
  by_cases h1 : x=0
  · subst x; decide
  by_cases h2 : x=1
  · subst x; decide
  by_cases h3 : x=2
  · subst x; decide
  by_cases h4 : x=3
  · subst x; decide
  by_cases h5 : x=4
  · subst x; decide
  by_cases h6 : x=5
  · subst x; decide
  by_cases h7 : x=6
  · subst x; decide
  by_cases h8 : x=7
  · subst x; decide
  by_cases h9 : x=8
  · subst x; decide
  simp [replayTape,writes,patch,seedTape,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exactBoot : Leg raw (Config.blank 0) 135 (C 11 9 seedTape) [0] := by
  constructor
  · rw [←tapeEq]
    rfl
  · decide
abbrev Trace := Leg raw

/- Proof-only colours:
   9 = erased R at selected d; 10 = borrowed d; 11 = turned header; 12 = due X.
   14 = R loan; 15 = warm stop; 16 = heading loan; 18 = west 9. 111=cleanup, 112=stock turn, 113=heading turn. -/
def due (a : Nat) := if a=1 then 12 else a
def strip (t : Int → Nat) (a b : Int) (f : Nat → Nat) (x : Int) :=
  if a ≤ x ∧ x < b then f (t x) else t x

theorem sweepL (q : Nat) (t : Int → Nat) (a b : Int) (n : Nat) (f : Nat → Nat)
    (eq : a+(n:Int)=b)
    (rule : ∀ x, a≤x → x<b → raw q (t x)=some ⟨f (t x),.left,.work q,none⟩) :
    Trace (C q (b-1) t) n (C q (a-1) (strip t a b f)) [] := by
  induction n generalizing a with
  | zero =>
    have e : a=b := by omega
    have same : strip t a b f=t := by funext x; unfold strip; split <;> omega
    rw [same,e]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have p := ih (a+1) (by omega) (fun x lo hi => rule x (by omega) hi)
    rw [show a+1-1=a by omega] at p
    have r : strip t (a+1) b f a=t a := by simp [strip]
    have z := one (T:=raw) r (rule a (by omega) (by omega))
    have eqt : patch (strip t (a+1) b f) a (f (t a))=strip t a b f := by
      funext x; simp only [patch,strip]; split_ifs <;> first | omega | subst x; rfl
    rw [eqt] at z
    exact p.comp z

theorem sweepR (q : Nat) (t : Int → Nat) (a b : Int) (n : Nat) (f : Nat → Nat)
    (eq : a+(n:Int)=b)
    (rule : ∀ x, a≤x → x<b → raw q (t x)=some ⟨f (t x),.right,.work q,none⟩) :
    Trace (C q a t) n (C q b (strip t a b f)) [] := by
  induction n generalizing b with
  | zero =>
    have e : a=b := by omega
    have same : strip t a b f=t := by funext x; unfold strip; split <;> omega
    rw [same,e]
    exact ⟨rfl,rfl⟩
  | succ n ih =>
    have p := ih (b-1) (by omega) (fun x lo hi => rule x lo (by omega))
    have r : strip t a (b-1) f (b-1)=t (b-1) := by simp [strip]
    have z := one (T:=raw) r (rule (b-1) (by omega) (by omega))
    have eqt : patch (strip t a (b-1) f) (b-1) (f (t (b-1)))=strip t a b f := by
      funext x; simp only [patch,strip]; split_ifs <;> first | omega | subst x; rfl
    rw [eqt,show Direction.right.move (b-1)=b by simp [Direction.move]] at z
    exact p.comp z

theorem pivotOwner (t : Int→Nat) (h : Int) (n : Nat)
    (atPivot : t h=8) (inside : ∀ x, h<x → x≤h+(n:Int) → t x∈[1,2,3,6]) :
    Trace (C 6 (h+(n:Int)) t) (n+1)
      (C 7 (h+1) (patch (strip t (h+1) (h+1+(n:Int)) due) h 7)) [] := by
  have p := sweepL 6 t (h+1) (h+1+(n:Int)) n due rfl (by
    intro x lo hi
    have v := inside x (by omega) (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with v|v|v|v <;> rw [v] <;> decide)
  rw [show h+1+(n:Int)-1=h+(n:Int) by omega,show h+1-1=h by omega] at p
  have here : strip t (h+1) (h+1+(n:Int)) due h=8 := by simp [strip,atPivot]
  exact p.comp (one (T:=raw) here (show raw 6 8=some ⟨7,.right,.work 7,none⟩ by decide))

end Z2Split20Cold
#print axioms Z2Split20Cold.chart
#print axioms Z2Split20Cold.exactBoot
#print axioms Z2Split20Cold.pivotOwner
