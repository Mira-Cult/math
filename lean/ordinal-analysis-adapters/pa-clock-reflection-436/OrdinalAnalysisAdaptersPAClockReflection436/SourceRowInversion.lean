import OrdinalAnalysisAdaptersPAModel436.PACertificateConstructorModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formHeightPR termHeightPR formSubPR formValidPR
/-- Raw-row dispatch, without assuming that the model's packed fields
are an externally finite Lean list. -/
theorem rawSelectModel (ts:List Nat)(tag:Nat)(w s:M)(h:tag∈ts):
    eval (select ts) (vec (pairN (lit tag) w) s)=eval (rule tag) (vec (pairN (lit tag) w) s) := by
  induction ts with
  | nil=>contradiction
  | cons t ts ih=>
    unfold select
    rw [eqIfE',oneE,Equations.proj,fE,constE]
    change (if F (pairN (lit tag) w)=lit t then _ else _)=_
    rw [fstPair]
    by_cases e:tag=t
    · subst t;rw [ite_eq_left rfl]
    · rw [ite_eq_right (fun he=>e (litInjective _ _ he))]
      exact ih ((List.mem_cons.mp h).resolve_left e)
theorem rawRowRuleModel (tag:Nat)(h:tag<19)(w:M):
    at1 rows (pairN (lit tag) w)=
      eval (rule tag) (vec (pairN (lit tag) w) (at1 (tablePR step) (pairN (lit tag) w))) := by
  rw [rows,courseExact]
  unfold at2 step
  exact rawSelectModel _ _ _ _ (List.mem_range.mpr h)

theorem rawField (i tag:Nat)(w s:M):
    eval (fld i) (vec (pairN (lit tag) w) s)=at2 wordGetDPR (lit i) w := by
  rw [fld,twoE,constE,payload,oneE,Equations.proj,gE]
  change at2 wordGetDPR (lit i) (G (pairN (lit tag) w))=_
  rw [sndPair]

private theorem bitsNZ {k:Nat}(gs:List (PR k))(v:Fin k→M):
    eval (allBits gs) v≠Z↔∀ a∈gs,eval a v≠Z := by
  induction gs with
  | nil=>rw [allBits,constE];exact ⟨fun _ _ hm=>False.elim (List.not_mem_nil hm),fun _=>Equations.nz _⟩
  | cons g gs ih=>
    rw [allBits,chooseE]
    by_cases h:eval g v=Z
    · rw [h,condZ,Equations.zero]
      exact ⟨fun e=>False.elim (e rfl),fun H=>False.elim (H _ List.mem_cons_self h)⟩
    · rw [condNZ h,ih]
      constructor
      · intro H a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact h
        · exact H a ha
      · intro H a ha;exact H a (List.mem_cons_of_mem _ ha)

/-- Invert any original nonzero checked rule row into its actual word
length, all numerical guards, and literal emitted pair. -/
theorem checkedRawRead (tag n:Nat)(w s:M)(gs:List (PR 2))(h p:PR 2)
    (ok:eval (checked n gs h p) (vec (pairN (lit tag) w) s)≠Z):
    at1 wordLengthPR w=lit n∧
    (∀ g∈gs,eval g (vec (pairN (lit tag) w) s)≠Z)∧
    eval (checked n gs h p) (vec (pairN (lit tag) w) s)=
      pairN (eval h (vec (pairN (lit tag) w) s)) (eval p (vec (pairN (lit tag) w) s)) := by
  let v:=vec (pairN (lit tag) w) s
  let L:=eqBit (one wordLengthPR payload) (constant n)
  have H:eval (allBits (L::gs)) v≠Z:=by
    intro z
    apply ok
    unfold checked
    rw [chooseE]
    change cond (eval (allBits (L::gs)) v) _ _=Z
    rw [z,condZ,Equations.zero]
  have Gs:=(bitsNZ (L::gs) v).mp H
  have len:at1 wordLengthPR w=lit n:=by
    have hh:=Gs L List.mem_cons_self
    unfold L eqBit at hh
    rw [eqIfE',oneE,payload,oneE,Equations.proj,gE,constE,constE,Equations.zero] at hh
    change (if at1 wordLengthPR (G (pairN (lit tag) w))=lit n then (lit 1:M) else Z)≠Z at hh
    rw [sndPair] at hh
    by_cases e:at1 wordLengthPR w=lit n
    · exact e
    · rw [ite_eq_right e] at hh;exact False.elim (hh rfl)
  refine ⟨len,fun g hg=>Gs g (List.mem_cons_of_mem _ hg),?_⟩
  unfold checked
  rw [chooseE]
  change cond (eval (allBits (L::gs)) v) _ _=_
  rw [condNZ H,pairE]

theorem canonicalFormNonzero (f:M)(h:at1 formValidPR f≠Z):VForm f := by
  have e:at1 formValidPR f=Z∨at1 formValidPR f=O:=by
    rw [formValidPR]
    unfold at1
    simp only [chooseE,oneE,Equations.proj,fE,gE,eqIfE',constE,Equations.zero]
    change cond (at1 formHeightPR (G f)) Z (if F f=at1 formHeightPR (G f) then O else Z)=Z ∨ cond (at1 formHeightPR (G f)) Z (if F f=at1 formHeightPR (G f) then O else Z)=O
    by_cases h : at1 formHeightPR (G f)=Z
    · rw [h,condZ];exact .inl rfl
    · rw [condNZ h];split
      · exact .inr rfl
      · exact .inl rfl
  exact e.resolve_left h

theorem wordLengthTwo (w:M)(h:at1 wordLengthPR w=lit 2):∃ a b:M,w=word [a,b] := by
  rcases splitWord w with z|⟨a,r,eq⟩
  · rw [z,lengthZero] at h;exact False.elim (Equations.nz _ h.symm)
  · rw [eq,lengthCons] at h
    have hr:at1 wordLengthPR r=O:=Equations.inj _ _ h
    rcases splitWord r with rz|⟨b,u,er⟩
    · rw [rz,lengthZero] at hr;exact False.elim (Equations.nz _ hr.symm)
    · rw [er,lengthCons] at hr
      have hz:at1 wordLengthPR u=Z:=Equations.inj _ _ hr
      rcases splitWord u with uz|⟨c,v,uv⟩
      · rw [eq,er,uz];exact ⟨a,b,rfl⟩
      · rw [uv,lengthCons] at hz;exact False.elim (Equations.nz _ hz)
theorem wordLengthRoster (w:M)(n:Nat)(h:at1 wordLengthPR w=lit n):
    ∃ xs:List M,xs.length=n∧w=word xs := by
  induction n generalizing w with
  | zero =>
    rcases splitWord w with z|⟨a,r,e⟩
    · exact ⟨[],rfl,z⟩
    · rw [e,lengthCons] at h;exact False.elim (Equations.nz _ h)
  | succ n ih =>
    rcases splitWord w with z|⟨a,r,e⟩
    · rw [z,lengthZero] at h;exact False.elim (Equations.nz _ h.symm)
    · rw [e,lengthCons] at h
      have hr:at1 wordLengthPR r=lit n:=Equations.inj _ _ h
      obtain ⟨xs,hx,ex⟩:=ih r hr
      exact ⟨a::xs,by simp [hx],by rw [e,ex];rfl⟩

theorem wordLengthThree (w:M)(h:at1 wordLengthPR w=lit 3):∃ a b c:M,w=word [a,b,c] := by
  obtain ⟨xs,hx,ex⟩:=wordLengthRoster w 3 h
  rcases xs with _|⟨a,xs⟩
  · simp at hx
  rcases xs with _|⟨b,xs⟩
  · simp at hx
  rcases xs with _|⟨c,xs⟩
  · simp at hx
  rcases xs with _|⟨d,xs⟩
  · exact ⟨a,b,c,ex⟩
  · simp at hx
theorem wordLengthFour (w:M)(h:at1 wordLengthPR w=lit 4):∃ a b c d:M,w=word [a,b,c,d] := by
  obtain ⟨xs,hx,ex⟩:=wordLengthRoster w 4 h
  rcases xs with _|⟨a,xs⟩
  · simp at hx
  rcases xs with _|⟨b,xs⟩
  · simp at hx
  rcases xs with _|⟨c,xs⟩
  · simp at hx
  rcases xs with _|⟨d,xs⟩
  · simp at hx
  rcases xs with _|⟨e,xs⟩
  · exact ⟨a,b,c,d,ex⟩
  · simp at hx
#print axioms wordLengthRoster
#print axioms rawRowRuleModel
#print axioms checkedRawRead
#print axioms wordLengthTwo
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
