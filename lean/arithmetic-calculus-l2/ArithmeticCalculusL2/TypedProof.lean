import ArithmeticCalculusL2.RawProof
import ArithmeticCalculusL2.ScopedAt
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace ArithmeticCalculusL2
noncomputable section
open Z3Source ArithmeticCalculusL2.Scoped
namespace Checked
variable {c:Ctx}{G D:List Fm}{a b:Fm}
theorem wf (p:Checked c G D):(Z3Source.Seq.mk G D).wf c=true:=OpenWf.checked p.checked
theorem leftWf (p:Checked c G D){a:Fm}(h:a∈G):a.wf c=true:=
 (List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.wf).1) a h
theorem rightWf (p:Checked c G D){a:Fm}(h:a∈D):a.wf c=true:=
 (List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.wf).2) a h
theorem insertEnd (a:Fm)(G:List Fm):insertAt? G.length a G=some (G++[a]):=by
 induction G with
 | nil=>rfl
 | cons b G ih=>simp [insertAt?,ih]
def appendL (p:Checked c G D)(a:Fm)(h:a.wf c=true):Checked c (G++[a]) D:=
 moveL _ (insertEnd a G) (wkL a h p)
def appendR (p:Checked c G D)(a:Fm)(h:a.wf c=true):Checked c G (D++[a]):=
 moveR _ (insertEnd a D) (wkR a h p)
def appendManyL (p:Checked c G D)(H:List Fm)(h:∀ x∈H,x.wf c=true):Checked c (G++H) D:=by
 induction H generalizing G with
 | nil=>simpa using p
 | cons a H ih=>
   have z:=ih (appendL p a (h _ (.head _))) (fun x hx=>h x (.tail _ hx))
   simpa [List.append_assoc] using z
def singletonHyp (G:List Fm)(ha:a∈G)(h:∀ x∈G,x.wf c=true):Checked c G [a]:=by
 induction G with
 | nil=>contradiction
 | cons b G ih=>
   by_cases e:a=b
   · subst a; exact appendManyL (hyp c b (h _ (.head _))) G (fun x hx=>h x (.tail _ hx))
   · exact wkL b (h _ (.head _)) (ih ((List.mem_cons.mp ha).resolve_left e) (fun x hx=>h x (.tail _ hx)))
def mp (p:Checked c G [.imp a b])(q:Checked c G [a]):Checked c G [b]:=by
 have w:=p.rightWf (a:=.imp a b) (by simp)
 have ha:a.wf c=true := (Bool.and_eq_true_iff.mp w).1
 have hb:b.wf c=true := (Bool.and_eq_true_iff.mp w).2
 have wctx : ∀ x∈G,x.wf c=true:=fun x hx=>p.leftWf hx
 let h:Checked c (b::G) [b]:=appendManyL (hyp c b hb) G wctx
 exact cut _ w (appendR p b hb) (impL (appendR q b hb) h)
def applyCut (p:Checked c G [a])(q:Checked c (a::G) [b]):Checked c G [b]:=
 cut a (p.rightWf (by simp)) (appendR p b (q.rightWf (by simp))) q
def contradiction (p:Checked c G [a])(q:Checked c G [.neg a]):Checked c G []:=
 cut (.neg a) (q.rightWf (by simp)) q (negL p)
def exFalso (p:Checked c G [])(a:Fm)(h:a.wf c=true):Checked c G [a]:=
 wkR a h p
def classical (p:Checked c (.neg a::G) [])(h:a.wf c=true):Checked c G [a]:=by
 let aa:=hyp c a h
 let dn:Checked c [.neg (.neg a)] [a]:=negL (negR aa)
 let dnc:=appendManyL dn G (fun x hx=>p.leftWf (.tail _ hx))
 let dp:Checked c G [.neg (.neg a)]:=negR p
 exact applyCut dp dnc
end Checked
abbrev Typed {n r:Nat} (G:List (F n r))(a:F n r):Type:=Checked [n,r] (G.map F.raw) [a.raw]
variable {n r:Nat}{G:List (F n r)}{a b:F n r}
theorem typedWf (G:List (F n r))(D:List (F n r)):
 (Z3Source.Seq.mk (G.map F.raw) (D.map F.raw)).wf [n,r]=true:=by
 simp [Z3Source.Seq.wf,List.all_map,F.wf]
def assumption (h:a∈G):Typed G a:=
 Checked.singletonHyp _ (List.mem_map.mpr ⟨a,h,rfl⟩) (by
  intro x hx
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
  exact a.wf)
def introImp (p:Typed (a::G) b):Typed G (.imp a b):=Checked.impR p
def applyImp (p:Typed G (.imp a b))(q:Typed G a):Typed G b:=Checked.mp p q
def weaken (p:Typed G b):Typed (a::G) b:=Checked.wkL a.raw a.wf p
def cut (p:Typed G a)(q:Typed (a::G) b):Typed G b:=Checked.applyCut p q
def andIntro (p:Typed G a)(q:Typed G b):Typed G (.and a b):=Checked.andR p q
def andLeft (p:Typed G (.and a b)):Typed G a:=
 cut p (Checked.andL1 b.raw b.wf (assumption (a:=a) (G:=a::G) (.head _)))
def andRight (p:Typed G (.and a b)):Typed G b:=
 cut p (Checked.andL2 a.raw a.wf (assumption (a:=b) (G:=b::G) (.head _)))
def allIntroN {a:F (n+1) r} (p:Typed (G.map F.num) a):Typed G (.allN a):=by
 have hg:(G.map F.num).map F.raw=(G.map F.raw).map (Fm.lift .nat 0):=by simp [List.map_map,Function.comp_def,F.rawNum]
 rw [Typed,hg] at p
 exact Checked.allR .nat a.raw rfl a.wf (typedWf G []) p
def allIntroR {a:F n (r+1)} (p:Typed (G.map F.real) a):Typed G (.allR a):=by
 have hg:(G.map F.real).map F.raw=(G.map F.raw).map (Fm.lift .real 0):=by simp [List.map_map,Function.comp_def,F.rawReal]
 rw [Typed,hg] at p
 exact Checked.allR .real a.raw rfl a.wf (typedWf G []) p
def allElimN {a:F (n+1) r}(p:Typed G (.allN a))(w:N n):Typed G (a.sub w):=by
 let q:=assumption (a:=a.sub w) (G:=a.sub w::G) (.head _)
 have h:=F.rawSub a w
 change Checked [n,r] ((a.sub w).raw::G.map F.raw) [(a.sub w).raw] at q
 rw [h] at q
 change Checked [n,r] (G.map F.raw) [(a.sub w).raw]
 rw [h]
 exact Checked.applyCut p (Checked.allL .nat a.raw (.num w.raw) rfl a.wf (w.has _) q)
def allElimR {a:F n (r+1)}(p:Typed G (.allR a))(w:Fin r):Typed G (a.sel w):=by
 let q:=assumption (a:=a.sel w) (G:=a.sel w::G) (.head _)
 have h:=F.rawSel a w
 change Checked [n,r] ((a.sel w).raw::G.map F.raw) [(a.sel w).raw] at q
 rw [h] at q
 change Checked [n,r] (G.map F.raw) [(a.sel w).raw]
 rw [h]
 exact Checked.applyCut p (Checked.allL .real a.raw (.setVar .nat w.val) rfl a.wf (setHas w _) q)
#print axioms Checked.mp
#print axioms Checked.classical
#print axioms allIntroN
#print axioms allElimR
end
end ArithmeticCalculusL2
