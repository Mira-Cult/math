import ArithmeticCalculusL2.NamedSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace ArithmeticCalculusL2
open ArithmeticCalculusL2.Scoped Z3Source
noncomputable section
variable {n r:Nat}{G:List (F n r)}{a b c:F n r}
abbrev Absurd (G:List (F n r)) := Checked [n,r] (G.map F.raw) []
def absurd (p:Typed G a)(q:Typed G (.neg a)):Absurd G:=Checked.contradiction p q
def absurdBot (p:Typed G (.bot)):Absurd G:=by
 let q:Checked [n,r] (.bot::G.map F.raw) []:=Checked.appendManyL (Checked.bot [n,r]) _ (by
   intro x hx;obtain ⟨f,_,rfl⟩:=List.mem_map.mp hx;exact f.wf)
 exact Checked.cut .bot rfl p q
def negIntro (p:Absurd (a::G)):Typed G (.neg a):=Checked.negR p
def contra (p:Absurd (.neg a::G)):Typed G a:=Checked.classical p a.wf
def falseElim (p:Absurd G)(b:F n r):Typed G b:=Checked.exFalso p b.raw b.wf
def contrad (p:Typed G a)(q:Typed G (.neg a))(b:F n r):Typed G b:=falseElim (absurd p q) b
def orIntroL (p:Typed G a)(b:F n r):Typed G (.or a b):=Checked.orR1 b.raw b.wf p
def orIntroR (a:F n r)(p:Typed G b):Typed G (.or a b):=Checked.orR2 a.raw a.wf p
def orElim (p:Typed G (.or a b))(q:Typed (a::G) c)(s:Typed (b::G) c):Typed G c:=
 Checked.applyCut p (Checked.orL q s)
def exIntroN {a:F (n+1) r}(w:N n)(p:Typed G (a.sub w)):Typed G (.exN a):=by
 change Checked [n,r] (G.map F.raw) [(a.sub w).raw] at p
 rw [F.rawSub] at p
 exact Checked.exR .nat a.raw (.num w.raw) rfl a.wf (w.has _) p
def exIntroR {a:F n (r+1)}(w:Fin r)(p:Typed G (a.sel w)):Typed G (.exR a):=by
 change Checked [n,r] (G.map F.raw) [(a.sel w).raw] at p
 rw [F.rawSel] at p
 exact Checked.exR .real a.raw (.setVar .nat w.val) rfl a.wf (setHas w _) p
def exElimN {a:F (n+1) r}(p:Typed G (.exN a))(q:Typed (a::G.map F.num) b.num):Typed G b:=by
 change Checked [n+1,r] (a.raw::(G.map F.num).map F.raw) [b.num.raw] at q
 have hg:(G.map F.num).map F.raw=(G.map F.raw).map (Fm.lift .nat 0):=by simp [List.map_map,Function.comp_def,F.rawNum]
 rw [hg,F.rawNum] at q
 exact Checked.applyCut p (Checked.exL .nat a.raw rfl a.wf (typedWf G [b]) q)
def exElimR {a:F n (r+1)}(p:Typed G (.exR a))(q:Typed (a::G.map F.real) b.real):Typed G b:=by
 change Checked [n,r+1] (a.raw::(G.map F.real).map F.raw) [b.real.raw] at q
 have hg:(G.map F.real).map F.raw=(G.map F.raw).map (Fm.lift .real 0):=by simp [List.map_map,Function.comp_def,F.rawReal]
 rw [hg,F.rawReal] at q
 exact Checked.applyCut p (Checked.exL .real a.raw rfl a.wf (typedWf G [b]) q)
def closedHyp (p:Typed [] a)(G:List (F n r)):Typed G a:=
 Checked.appendManyL p _ (by intro x hx;obtain ⟨f,_,rfl⟩:=List.mem_map.mp hx;exact f.wf)
def k1 (a b:F n r):Typed [] (.imp a (.imp b a)):=
 introImp (introImp (assumption (.tail _ (.head _))))
def k2 (a b c:F n r):Typed [] (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c))):=
 introImp (introImp (introImp (applyImp
   (applyImp (assumption (.tail _ (.tail _ (.head _)))) (assumption (.head _)))
   (applyImp (assumption (.tail _ (.head _))) (assumption (.head _))))))
def k3 (a b:F n r):Typed [] (.imp (.imp (.neg b) (.neg a)) (.imp a b)):=
 introImp (introImp (contra (absurd (assumption (.tail _ (.head _)))
    (applyImp (assumption (.tail _ (.tail _ (.head _)))) (assumption (.head _))))))
def andNegative (p:Typed G (.and a b)):Typed G (.neg (.imp a (.neg b))):=
 negIntro (absurd (weaken (andRight p))
   (applyImp (assumption (.head _)) (weaken (andLeft p))))
#print axioms k1
#print axioms k2
#print axioms k3
#print axioms exElimR
end
end ArithmeticCalculusL2
