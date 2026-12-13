#!/usr/bin/env python3
"""Derive the no-rescan logical proof from the rebuilt typed 10+10 sources."""
from pathlib import Path
import re, sys
old=Path(sys.argv[1])

def edit(s,before,after,n=1):
    if s.count(before)!=n:
        raise ValueError(f"unexpected input at {before!r}: {s.count(before)}")
    return s.replace(before,after)

def logical(s):
    s=edit(s, '⟨112,7,⟨8,.right,.work 4,none⟩⟩','⟨112,7,⟨2,.right,.work 4,none⟩⟩')
    s=edit(s, '⟨6,8,⟨7,.right,.work 7,none⟩⟩','⟨6,7,⟨7,.right,.work 7,none⟩⟩,\n  ⟨6,8,⟨7,.right,.work 7,none⟩⟩')
    s=edit(s, '⟨10,7,⟨2,.right,.work 4,none⟩⟩,\n  ⟨10,8,⟨8,.right,.work 15,none⟩⟩','⟨10,7,⟨7,.right,.work 15,none⟩⟩')
    s=edit(s, '⟨13,9,⟨10,.left,.work 112,none⟩⟩,\n  ⟨13,10,⟨0,.left,.work 17,none⟩⟩','⟨13,9,⟨0,.left,.work 17,none⟩⟩')
    s=edit(s, '⟨13,12,⟨4,.left,.work 10,none⟩⟩','⟨13,12,⟨4,.left,.work 112,none⟩⟩')
    s=edit(s,'rows.length=197','rows.length=196')
    s=edit(s,'eraseDups.length=16','eraseDups.length=15')
    s=edit(s,'10 = borrowed d; ','')
    s=edit(s,'112=stock turn','112=stock burn')
    s=edit(s,'(atPivot : t h=8)','(atPivot : t h=7)')
    s=edit(s,' due h=8 :=',' due h=7 :=')
    s=edit(s,'show raw 6 8=some','show raw 6 7=some')
    return s

def stock(s):
    # The burn-exclusive left scan visits [1,2,3,4], then turns 7 into 2.
    # The distinct refund scan stops at 7 or 6, leaving either intact.
    s=s[:s.index('private theorem read1 (a : Nat)')]+"""
/-- No pivot purchase or return scan. The pivot already has its
    refund-phase paint. Erase the terminal reservation in one step. -/
theorem redeemSafe (t : Int → Nat) (p E : Int) (empty : t E = 0) (pivot : t p = 7) :
    Trace (C 13 E (patch t E 9)) 1 (C 17 (E-1) (patch t p 7)) [] := by
  have z := kick (d:=.left) (h':=E-1) (show patch t E 9 E=9 by simp [patch])
    (show raw17 13 9 = some ⟨0,.left,.work 17,none⟩ by decide) rfl
  have fresh : patch (patch t E 9) E 0 = t := by
    funext i
    by_cases he : i=E <;> simp [patch,he,empty]
  have same : patch t p 7 = t := by rw [←pivot]; exact patch_self _ _
  rw [same]
  rwa [fresh] at z
""" +s[s.index('def color (a : Nat)'):]
    s,n=re.subn(r'\b10\b','112',s)
    if n!=5: raise ValueError(f"expected 5 burner references, got {n}")
    return edit(s,'if a=27 then 8','if a=27 then 7')

def caller(s):
    s=edit(s,'(1+(2*(x m-p)).toNat)','1')
    s=edit(s,'(1+(2*(d-p)).toNat)','1',2)
    begin=s.index('  have b := redeemSafe')
    end=s.index('  have endEq',begin)
    return s[:begin]+"""  have b := redeemSafe (paint (burnTape t h x m)) p (x m)
    (by simp [paint,a₀.empty,color]) (by simp [paint,a₀.pivot,color])
"""+s[end:]

def adapt(u,s):
    if u=='Cold':s=logical(s)
    elif u=='Stock':s=stock(s)
    elif u=='StockCaller':s=caller(s)
    elif u=='RefundCaller':s=edit(s,'have atP : b p=8','have atP : b p=7')
    return s.replace('Z2Split20','Z2DirectStock')

units=[]
for file in (old/'typed-units').read_text().split():
    name=file.removeprefix('Z2Split20')
    if not name.isalpha() or name==file:raise ValueError(file)
    target='Z2DirectStock'+name
    Path(target+'.lean').write_text(adapt(name,(old/(file+'.lean')).read_text()))
    units.append(target)
Path('direct-units').write_text('\n'.join(units)+'\n')
