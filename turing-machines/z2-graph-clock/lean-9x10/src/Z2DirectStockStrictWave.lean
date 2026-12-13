import Z2DirectStockStrictClose
import Z2HeaderCaller93Exact
namespace Z2DirectStockStrictWave
open Z2DirectStockHot (mark prep)
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DirectStockStrictPass (word word_length shade first assign passExact)
open Z2DirectStockStrictClose (closed finishWave)
open Z2DonorBody93Exact (Corridor)
open Z2HeaderWave93Exact (Mode Reads overlay overlayNil overlayCons overlayAt overlayOutside rule pass)
open Z2HeaderCaller93Exact
local notation "raw17" => Z2DirectStockCold.raw

private theorem wordColors {w : List Nat} (all : ∀ a∈w, a=1 ∨ a=2 ∨ a=3 ∨ a=14)
    (f : Bool) : ∀ a∈word f w, a∈[1,2,3,4,5] := by
  induction w generalizing f with
  | nil => simp [word]
  | cons x xs ih =>
    intro a ha
    simp only [word,List.mem_cons] at ha
    rcases ha with rfl|ha
    · rcases all x (by simp) with rfl|rfl|rfl|rfl <;> cases f <;> decide
    · exact ih (fun v hv=>all v (List.mem_cons_of_mem x hv)) _ a ha

private theorem enter (hot : Bool) (t : Int→Nat) (h c : Int) (low:h+1<c) (x : Nat) (m : Mode)
    (hdr : t h=2) (fst : t (h+1)=shade true x) (ev : rule .first x=some (3,m)) :
    Trace (C 7 h (prep hot t h c)) 2 (C (assign m) (h+2) (prep hot (patch (patch t h 7) (h+1) 5) (h+2) c)) [] := by
  let a := patch t h 7
  have k : mark hot 2=2 := by cases hot <;> rfl
  have p := Z2DirectStockHot.here hot (b:=c) (by omega) hdr
  rw [k] at p
  have aa := one (T:=raw17) p (show raw17 7 2=some ⟨7,.right,.work 5,none⟩ by decide)
  rw [Z2DirectStockHot.write] at aa
  have rr : a (h+1)=shade true x := by simp [a,patch,show h+1≠h by omega,fst]
  have bb : raw17 5 (mark hot (shade true x))=some ⟨5,.right,.work (assign m),none⟩ := by
    by_cases y:x=2
    · simp [rule,y] at ev
      rcases ev with rfl
      subst x; cases hot <;> decide
    · by_cases z:x=3
      · simp [rule,z] at ev
        rcases ev with rfl
        subst x; cases hot <;> decide
      · simp [rule,y,z] at ev
  have run := aa.comp (one (Z2DirectStockHot.here hot low rr) bb)
  rw [show Direction.right.move h=h+1 from rfl,Z2DirectStockHot.write] at run
  simpa [a,Direction.move,show h+1+1=h+2 by omega] using run

/-- All-length strict header wave, with actual mode-dependent body colors.
    The logical pass is the original typed roster pass. This proof covers the
    issued first-cell owner, the real EOF author, and the local return. -/
theorem strictExact (hot : Bool) (t : Int→Nat) (h : Int) (w : List Nat) (n : Nat)
    (r : Roster w) (read : Reads t (h+1) (word true w)) (hdr : t h=2)
    (last : t (h+1+(w.length:Int))=5)
    (tail : Corridor [1,2,3] t (h+1+(w.length:Int)) (h+1+(w.length:Int)+(n:Int)+1))
    (virgin : ∀ x,h+1+(w.length:Int)+(n:Int)+1≤x → t x=0) :
    ∃ out,
      (∃ m, pass .first w=some (modeOf m,3::out)) ∧
      Trace (C 7 h (prep hot t h (h+1+(w.length:Int)))) (2*(w.length+n+2)+4)
        (C 7 (h+2)
          (closed (overlay (patch (patch t h 7) (h+1) 5) (h+2) (word false out))
            h (h+1+(w.length:Int)+(n:Int)+1))) [] := by
  obtain ⟨m,w',plan,typed⟩ := rosterPass r
  obtain ⟨out,e⟩ := stampedFirst typed
  subst w'
  refine ⟨out,⟨m,plan⟩,?_⟩
  cases w with
  | nil => cases m <;> simp [pass,modeOf] at plan
  | cons x xs =>
    let c := h+1+(((x::xs).length:Nat):Int)
    let E := c+(n:Int)+1
    let a := patch (patch t h 7) (h+1) 5
    let b := overlay a (h+2) (word false out)
    cases ev : rule .first x with
    | none => simp [pass,ev] at plan
    | some yz =>
      obtain ⟨y,s⟩ := yz
      cases evTail : pass s xs with
      | none => simp [pass,ev,evTail] at plan
      | some zo =>
        obtain ⟨z,ys⟩ := zo
        simp [pass,ev,evTail] at plan
        rcases plan with ⟨rfl,rfl,rfl⟩
        have tr := read 0 (by simp)
        have front := enter hot t h c (by dsimp [c]; omega) x s hdr (by simpa [word] using tr) ev
        have f : first s=false := by
          by_cases e:x=2
          · simp [rule,e] at ev
            subst s; rfl
          by_cases e':x=3
          · simp [rule,e'] at ev
            subst s; rfl
          · simp [rule,e,e'] at ev
        have prev : (x==1)=false := ((Z2DirectStockStrictPass.localRule ev).2.1).trans f
        have bodyRead : Reads a (h+2) (word (first s) xs) := by
          intro i hi
          have le : i<xs.length := by simpa only [word_length] using hi
          have rr := read (i+1) (by simp; omega)
          simp only [word,List.getElem_cons_succ,prev] at rr
          have tape : a (h+2+(i:Int))=t (h+2+(i:Int)) := by
            simp only [a,patch,if_neg (show h+2+(i:Int)≠h by omega),
              if_neg (show h+2+(i:Int)≠h+1 by omega)]
          rw [tape]
          simpa only [f,show h+2+(i:Int)=h+1+((i+1:Nat):Int) by omega] using rr
        obtain ⟨len,run⟩ := passExact hot a (h+2) s (modeOf m) xs ys bodyRead evTail
        have cl : c=h+2+(xs.length:Int) := by dsimp [c]; omega
        rw [f,←cl] at run
        change Trace _ _ (C (assign (modeOf m)) c b) [] at run
        have bSame (u : Int) (lo : c≤u) : b u=t u := by
          rw [show b u=overlay a (h+2) (word false ys) u from rfl,
            overlayOutside _ _ _ _ (Or.inr (by rw [word_length,len]; omega))]
          simp [a,patch,show u≠h by omega,
            show u≠h+1 by omega]
        have bH : b h=7 := by
          simp [b,overlay,a,patch,show ¬ h+2≤h by omega,show h≠h+1 by omega]
        have bNext : b (h+1)=5 := by simp [b,overlay,a,patch,show ¬ h+2≤h+1 by omega]
        have bTail : Corridor [1,2,3] b c E := by
          intro u lo hi
          rw [bSame u (by omega)]
          exact tail u lo hi
        have bBack : ∀ u,h+1<u→u<E→b u∈[1,2,3,4,5] := by
          intro u lo hi
          by_cases mid:u<c
          · let i := (u-(h+2)).toNat
            have ie : u=h+2+(i:Int) := by dsimp [i]; omega
            have ix : i<(word false ys).length := by
              rw [word_length,len]
              omega
            rw [ie,show b=overlay a (h+2) (word false ys) from rfl,overlayAt _ _ _ ix]
            exact wordColors (fun v hv => stampedAlphabet typed v (List.mem_cons_of_mem _ hv)) false
              _ (List.getElem_mem ix)
          · rw [bSame u (by omega)]
            by_cases eq:u=c
            · rw [eq,last]; simp
            · have ee := tail u (by omega) hi
              simp only [List.mem_cons,List.not_mem_nil,or_false] at ee ⊢
              rcases ee with v|v|v <;> simp [v]
        have lastLeg := finishWave b h c (assign (modeOf m)) n (by cases m <;> decide)
          (by omega) bH bNext (by rw [bSame c (by omega)]; exact last)
          bTail bBack (fun u hu=>by rw [bSame u (by omega)]; exact virgin u hu)
        have whole := (front.comp run).comp lastLeg.1
        have eq : (c+(n:Int)+1-h).toNat = (x::xs).length+n+2 := by simp only [List.length_cons]; omega
        rw [eq,show 2+xs.length+(n+((x::xs).length+n+2)+5)=2*((x::xs).length+n+2)+4 by simp; omega] at whole
        exact whole

end Z2DirectStockStrictWave
#print axioms Z2DirectStockStrictWave.strictExact
