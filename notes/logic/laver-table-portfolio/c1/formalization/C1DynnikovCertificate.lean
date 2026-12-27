import Lean
import TropicalCert
import C1Dynnikov
namespace C1DynnikovCertificate
open TropicalCert C1Dynnikov
instance (r : TropicalCert.Rat) : Decidable (valid r) := by unfold valid; infer_instance
set_option maxRecDepth 10000

def r0 : TropicalCert.Rat := ⟨[[1]],[[]]⟩
def r1 : TropicalCert.Rat := ⟨[[0, 1]],[[]]⟩
def r2 : TropicalCert.Rat := ⟨[[0, 0, 1]],[[]]⟩
def r3 : TropicalCert.Rat := ⟨[[0, 0, 0, 1]],[[]]⟩
def r4 : TropicalCert.Rat := ⟨[[0, 0, 0, 0, 1]],[[]]⟩
def r5 : TropicalCert.Rat := ⟨[[0, 0, 0, 0, 0, 1]],[[]]⟩
def r6 : TropicalCert.Rat := ⟨[[0, 1]],[[0, 1], []]⟩
def r7 : TropicalCert.Rat := ⟨[[1, 1], [1]],[[0, 1]]⟩
def r8 : TropicalCert.Rat := ⟨[[1, 1], [1]],[[0, 1, 1]]⟩
def r9 : TropicalCert.Rat := ⟨[[0, 0, 0, 1], []],[[]]⟩
def r10 : TropicalCert.Rat := ⟨[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1]],[[0, 1, 1]]⟩
def r11 : TropicalCert.Rat := ⟨[[0, 1], []],[[]]⟩
def r12 : TropicalCert.Rat := ⟨[[1, 1], [1]],[[]]⟩
def r13 : TropicalCert.Rat := ⟨[[0, 1, 1]],[[1, 1], [1]]⟩
def r14 : TropicalCert.Rat := ⟨[[1, 1], [1], [0, 1, 1]],[[1, 1], [1]]⟩
def r15 : TropicalCert.Rat := ⟨[[1, 1], [1], [0, 1, 1]],[[]]⟩
def r16 : TropicalCert.Rat := ⟨[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1]],[[0, 1, 1]]⟩
def r17 : TropicalCert.Rat := ⟨[[0, 1, 1, 1]],[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1]]⟩
def r18 : TropicalCert.Rat := ⟨[[0, 0, 0, 1]],[[0, 0, 0, 1], []]⟩
def r19 : TropicalCert.Rat := ⟨[[0, 0, 1, 1]],[[0, 0, 0, 1], []]⟩
def r20 : TropicalCert.Rat := ⟨[[1, 0, 0, 1], [1]],[[0, 0, 1]]⟩
def r21 : TropicalCert.Rat := ⟨[[1, 0, 0, 1], [1]],[[1, 0, 0, 1], [1], [0, 0, 1]]⟩
def r22 : TropicalCert.Rat := ⟨[[1, 0, 1, 1]],[[1, 0, 0, 1], [1], [0, 0, 1]]⟩
def r23 : TropicalCert.Rat := ⟨[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1]],[[0, 0, 1]]⟩
def r24 : TropicalCert.Rat := ⟨[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1]],[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1], [0, 0, 1]]⟩
def r25 : TropicalCert.Rat := ⟨[[1, 1, 1, 1], [1, 0, 1, 1]],[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1]]⟩
def r26 : TropicalCert.Rat := ⟨[[1, 1, 1, 1], [1, 0, 1, 1]],[[1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]⟩
def r27 : TropicalCert.Rat := ⟨[[0, 0, 0, 0, 0, 1], []],[[]]⟩
def r28 : TropicalCert.Rat := ⟨[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1]],[[1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]⟩
def r29 : TropicalCert.Rat := ⟨[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1], [0, 0, 1]],[[0, 0, 1]]⟩
def r30 : TropicalCert.Rat := ⟨[[1, 1, 0, 1], [1, 0, 0, 1]],[[]]⟩
def r31 : TropicalCert.Rat := ⟨[[1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]],[[1, 1, 1, 1], [1, 0, 1, 1]]⟩
def r32 : TropicalCert.Rat := ⟨[[1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]],[[1, 1, 1, 1], [1, 0, 1, 1]]⟩
def r33 : TropicalCert.Rat := ⟨[[1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]],[[0, 0, 1]]⟩
def r34 : TropicalCert.Rat := ⟨[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]],[[1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]⟩
def r35 : TropicalCert.Rat := ⟨[[1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 1, 1]],[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]⟩
def r36 : TropicalCert.Rat := ⟨[[0, 0, 0, 0, 0, 1]],[[0, 0, 0, 0, 0, 1], []]⟩
def r37 : TropicalCert.Rat := ⟨[[0, 0, 0, 0, 1, 1]],[[0, 0, 0, 0, 0, 1], []]⟩
def r38 : TropicalCert.Rat := ⟨[[1, 0, 1, 1, 0, 1], [1, 0, 1, 1]],[[1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 0, 1, 0, 1]]⟩
def r39 : TropicalCert.Rat := ⟨[[1, 0, 1, 1, 0, 1], [1, 0, 1, 1]],[[1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 0, 1, 0, 1]]⟩
def r40 : TropicalCert.Rat := ⟨[[1, 0, 1, 1, 1, 1]],[[1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 0, 1, 0, 1]]⟩
def r41 : TropicalCert.Rat := ⟨[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]],[[0, 0, 1, 0, 1]]⟩
def r42 : TropicalCert.Rat := ⟨[[0, 1, 1, 1]],[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1, 1], [0, 1, 1]]⟩
def r43 : TropicalCert.Rat := ⟨[[2, 2, 0, 1], [2, 2], [2, 1, 0, 1], [2, 1], [2, 0, 0, 1], [2], [1, 2, 1, 1], [1, 2, 1], [1, 1, 1, 1], [1, 1, 1], [0, 2, 2, 1], [0, 2, 2]],[[0, 1, 1, 1]]⟩
def r44 : TropicalCert.Rat := ⟨[[2, 2, 0, 1], [2, 2], [2, 1, 0, 1], [2, 1], [2, 0, 0, 1], [2], [1, 2, 1, 1], [1, 2, 1], [1, 1, 1, 1], [1, 1, 1], [0, 2, 2, 1], [0, 2, 2]],[[1, 2, 1, 2], [1, 2, 0, 2, 1], [1, 2, 0, 1, 1], [1, 1, 1, 2], [1, 1, 0, 2, 1], [1, 1, 0, 1, 1], [0, 2, 1, 1, 1]]⟩
def r45 : TropicalCert.Rat := ⟨[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1, 1], [0, 1, 1, 0, 1]],[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]⟩
def r46 : TropicalCert.Rat := ⟨[[2, 2, 0, 1, 0, 1], [2, 2, 0, 1], [2, 2, 0, 0, 0, 1], [2, 2], [2, 1, 0, 1, 0, 1], [2, 1, 0, 1], [2, 1, 0, 0, 0, 1], [2, 1], [2, 0, 0, 1, 0, 1], [2, 0, 0, 1], [2, 0, 0, 0, 0, 1], [2], [1, 2, 1, 1, 0, 1], [1, 2, 1, 1], [1, 2, 1, 0, 0, 1], [1, 2, 1], [1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 1, 0, 0, 1], [1, 1, 1], [0, 2, 2, 1, 0, 1], [0, 2, 2, 1], [0, 2, 2, 0, 0, 1], [0, 2, 2]],[[1, 2, 1, 2, 0, 1], [1, 2, 1, 2], [1, 2, 0, 2, 1], [1, 2, 0, 1, 1], [1, 1, 1, 2, 0, 1], [1, 1, 1, 2], [1, 1, 0, 2, 1], [1, 1, 0, 1, 1], [0, 2, 1, 1, 1]]⟩
def r47 : TropicalCert.Rat := ⟨[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1, 1], [0, 1, 1]],[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1]]⟩
def r48 : TropicalCert.Rat := ⟨[[2, 2, 0, 1], [2, 2], [2, 1, 0, 1], [2, 1], [2, 0, 0, 1], [2], [1, 2, 1, 1], [1, 2, 1], [1, 1, 1, 1], [1, 1, 1], [0, 2, 2, 1], [0, 2, 2]],[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1]]⟩
def r49 : TropicalCert.Rat := ⟨[[1, 2, 1, 2], [1, 2, 0, 2, 1], [1, 2, 0, 1, 1], [1, 1, 1, 2], [1, 1, 0, 2, 1], [1, 1, 0, 1, 1], [0, 2, 1, 1, 1]],[[2, 2, 0, 1], [2, 2], [2, 1, 0, 1], [2, 1], [2, 0, 0, 1], [2], [1, 2, 1, 1], [1, 2, 1], [1, 1, 1, 1], [1, 1, 1], [0, 2, 2, 1], [0, 2, 2]]⟩
def r50 : TropicalCert.Rat := ⟨[[2, 2, 0, 1], [2, 2], [2, 1, 0, 1], [2, 1], [2, 0, 0, 1], [2], [1, 2, 1, 2], [1, 2, 1, 1], [1, 2, 1], [1, 2, 0, 2, 1], [1, 2, 0, 1, 1], [1, 1, 1, 2], [1, 1, 1, 1], [1, 1, 1], [1, 1, 0, 2, 1], [1, 1, 0, 1, 1], [0, 2, 2, 1], [0, 2, 2], [0, 2, 1, 1, 1]],[[2, 2, 0, 1], [2, 2], [2, 1, 0, 1], [2, 1], [2, 0, 0, 1], [2], [1, 2, 1, 1], [1, 2, 1], [1, 1, 1, 1], [1, 1, 1], [0, 2, 2, 1], [0, 2, 2]]⟩
def r51 : TropicalCert.Rat := ⟨[[1, 1], [1], [0, 1, 1, 1], [0, 1, 1], [0, 1, 0, 1, 1]],[[]]⟩
def r52 : TropicalCert.Rat := ⟨[[2, 2, 0, 1, 0, 1], [2, 2, 0, 1], [2, 2, 0, 0, 0, 1], [2, 2], [2, 1, 0, 1, 0, 1], [2, 1, 0, 1], [2, 1, 0, 0, 0, 1], [2, 1], [2, 0, 0, 1, 0, 1], [2, 0, 0, 1], [2, 0, 0, 0, 0, 1], [2], [1, 2, 1, 2, 0, 1], [1, 2, 1, 2], [1, 2, 1, 1, 0, 1], [1, 2, 1, 1], [1, 2, 1, 0, 0, 1], [1, 2, 1], [1, 2, 0, 2, 1], [1, 2, 0, 1, 1], [1, 1, 1, 2, 0, 1], [1, 1, 1, 2], [1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 1, 0, 2, 1], [1, 1, 0, 1, 1], [0, 2, 2, 1, 0, 1], [0, 2, 2, 1], [0, 2, 2, 0, 0, 1], [0, 2, 2], [0, 2, 1, 1, 1]],[[1, 2, 1, 2, 0, 1], [1, 2, 1, 2], [1, 2, 0, 2, 1], [1, 2, 0, 1, 1], [1, 1, 1, 2, 0, 1], [1, 1, 1, 2], [1, 1, 0, 2, 1], [1, 1, 0, 1, 1], [0, 2, 1, 1, 1]]⟩
def r53 : TropicalCert.Rat := ⟨[[0, 1, 0, 1, 1, 1]],[[1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1]]⟩
def r54 : TropicalCert.Rat := ⟨[[1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 1, 1]],[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1, 1], [0, 1, 1, 0, 1]]⟩
def r55 : TropicalCert.Rat := ⟨[[1, 1, 0, 1, 1, 1], [1, 1, 0, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 1, 1]],[[0, 0, 1, 0, 0, 1], [0, 0, 1]]⟩
def r56 : TropicalCert.Rat := ⟨[[1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1], [0, 1, 2, 0, 0, 1], [0, 1, 2]],[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]⟩
def r57 : TropicalCert.Rat := ⟨[[1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1], [0, 1, 2, 0, 0, 1], [0, 1, 2]],[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 2, 0, 0, 1], [0, 1, 2], [0, 1, 1, 0, 1]]⟩
def r58 : TropicalCert.Rat := ⟨[[1, 1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 1], [0, 1, 1, 0, 1, 1]],[[0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 0, 1]]⟩
def r59 : TropicalCert.Rat := ⟨[[1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1], [0, 1, 2, 1, 0, 1], [0, 1, 2, 1], [0, 1, 2, 0, 0, 1], [0, 1, 2], [0, 1, 1, 1, 1]],[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]⟩
def r60 : TropicalCert.Rat := ⟨[[0, 0, 1, 1], [0, 0, 1]],[[0, 0, 0, 1]]⟩
def r61 : TropicalCert.Rat := ⟨[[0, 0, 1, 1], [0, 0, 1]],[[0, 0, 0, 1, 1]]⟩
def r62 : TropicalCert.Rat := ⟨[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1]],[[0, 0, 0, 1, 1]]⟩
def r63 : TropicalCert.Rat := ⟨[[0, 0, 1, 1], [0, 0, 1]],[[]]⟩
def r64 : TropicalCert.Rat := ⟨[[0, 0, 0, 1, 1]],[[0, 0, 1, 1], [0, 0, 1]]⟩
def r65 : TropicalCert.Rat := ⟨[[0, 0, 1, 1], [0, 0, 1], [0, 0, 0, 1, 1]],[[0, 0, 1, 1], [0, 0, 1]]⟩
def r66 : TropicalCert.Rat := ⟨[[0, 0, 1, 1], [0, 0, 1], [0, 0, 0, 1, 1]],[[]]⟩
def r67 : TropicalCert.Rat := ⟨[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]],[[0, 0, 0, 1, 1]]⟩
def r68 : TropicalCert.Rat := ⟨[[0, 0, 0, 1, 1, 1]],[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r69 : TropicalCert.Rat := ⟨[[0, 0, 1, 0, 0, 1], [0, 0, 1]],[[0, 0, 0, 0, 1]]⟩
def r70 : TropicalCert.Rat := ⟨[[0, 0, 1, 0, 0, 1], [0, 0, 1]],[[0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 0, 1]]⟩
def r71 : TropicalCert.Rat := ⟨[[0, 0, 1, 0, 1, 1]],[[0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 0, 1]]⟩
def r72 : TropicalCert.Rat := ⟨[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]],[[0, 0, 0, 0, 1]]⟩
def r73 : TropicalCert.Rat := ⟨[[1, 1], [1]],[[0, 1, 1, 1], [0, 1, 1], [0, 1, 0, 1, 1]]⟩
def r74 : TropicalCert.Rat := ⟨[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1]],[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r75 : TropicalCert.Rat := ⟨[[1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1]],[[0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1]]⟩
def r76 : TropicalCert.Rat := ⟨[[0, 1, 1, 1], [0, 1, 1], [0, 1, 0, 1, 1]],[[1, 1], [1]]⟩
def r77 : TropicalCert.Rat := ⟨[[1, 1], [1], [0, 1, 1, 1], [0, 1, 1], [0, 1, 0, 1, 1]],[[1, 1], [1]]⟩
def r78 : TropicalCert.Rat := ⟨[[1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1]],[[0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1]]⟩
def r79 : TropicalCert.Rat := ⟨[[0, 0, 0, 1, 1, 1]],[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1]]⟩
def r80 : TropicalCert.Rat := ⟨[[0, 0, 0, 1, 1, 1]],[[0, 0, 0, 0, 0, 1], []]⟩
def r81 : TropicalCert.Rat := ⟨[[1, 0, 0, 0, 0, 1], [1]],[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r82 : TropicalCert.Rat := ⟨[[1, 0, 0, 0, 0, 1], [1]],[[1, 0, 0, 0, 0, 1], [1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r83 : TropicalCert.Rat := ⟨[[1, 0, 0, 1, 1, 1]],[[1, 0, 0, 0, 0, 1], [1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r84 : TropicalCert.Rat := ⟨[[1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1]],[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r85 : TropicalCert.Rat := ⟨[[1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1]],[[1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r86 : TropicalCert.Rat := ⟨[[1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 1]],[[1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1]]⟩
def r87 : TropicalCert.Rat := ⟨[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1]],[[1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1], [0, 1, 2, 1, 0, 1], [0, 1, 2, 1], [0, 1, 2, 0, 0, 1], [0, 1, 2], [0, 1, 1, 1, 1]]⟩
def r88 : TropicalCert.Rat := ⟨[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1], [0, 0, 0, 0, 1]],[[0, 0, 0, 0, 1]]⟩
def r89 : TropicalCert.Rat := ⟨[[1, 1, 2, 2, 0, 2], [1, 1, 2, 2, 0, 1], [1, 1, 2, 2], [1, 1, 2, 1, 0, 2], [1, 1, 2, 1, 0, 1], [1, 1, 2, 1], [1, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 0, 2, 2], [1, 1, 0, 1, 2], [1, 0, 2, 2, 0, 2], [1, 0, 2, 2, 0, 1], [1, 0, 2, 2], [1, 0, 2, 1, 0, 2], [1, 0, 2, 1, 0, 1], [1, 0, 2, 1], [1, 0, 1, 2, 1, 1], [1, 0, 1, 2, 1], [1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1], [1, 0, 0, 2, 2], [1, 0, 0, 1, 2]],[[1, 1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1], [0, 1, 2, 1, 1, 1], [0, 1, 2, 1, 1], [0, 1, 2, 0, 1, 1], [0, 1, 2, 0, 1], [0, 1, 1, 1, 2]]⟩
def r90 : TropicalCert.Rat := ⟨[[1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]],[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r91 : TropicalCert.Rat := ⟨[[1, 1, 0, 1, 1, 1], [1, 0, 0, 1, 1, 1]],[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]⟩
def r92 : TropicalCert.Rat := ⟨[[1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1], [0, 1, 2, 1, 0, 1], [0, 1, 2, 1], [0, 1, 2, 0, 0, 1], [0, 1, 2], [0, 1, 1, 1, 1]],[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1]]⟩
def r93 : TropicalCert.Rat := ⟨[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1], [1, 0, 0, 1, 1], [0, 1, 2, 1, 0, 1], [0, 1, 2, 1], [0, 1, 2, 0, 0, 1], [0, 1, 2], [0, 1, 1, 1, 1]],[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1]]⟩
def r94 : TropicalCert.Rat := ⟨[[1, 1, 2, 2, 0, 2], [1, 1, 2, 2, 0, 1], [1, 1, 2, 2], [1, 1, 2, 1, 0, 2], [1, 1, 2, 1, 0, 1], [1, 1, 2, 1], [1, 1, 1, 2, 1, 1], [1, 1, 1, 2, 1], [1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1], [1, 1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 1, 0, 2, 2], [1, 1, 0, 1, 2], [1, 0, 2, 2, 0, 2], [1, 0, 2, 2, 0, 1], [1, 0, 2, 2], [1, 0, 2, 1, 0, 2], [1, 0, 2, 1, 0, 1], [1, 0, 2, 1], [1, 0, 1, 2, 1, 1], [1, 0, 1, 2, 1], [1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1], [1, 0, 0, 2, 2], [1, 0, 0, 1, 2], [0, 1, 2, 1, 1, 1], [0, 1, 2, 1, 1], [0, 1, 2, 0, 1, 1], [0, 1, 2, 0, 1], [0, 1, 1, 1, 2]],[[1, 1, 1, 0, 1, 1], [1, 1, 1, 0, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1], [0, 1, 2, 1, 1, 1], [0, 1, 2, 1, 1], [0, 1, 2, 0, 1, 1], [0, 1, 2, 0, 1], [0, 1, 1, 1, 2]]⟩
def r95 : TropicalCert.Rat := ⟨[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]],[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1], [0, 0, 0, 0, 1]]⟩
def r96 : TropicalCert.Rat := ⟨[[0, 0, 2, 1, 1, 2], [0, 0, 2, 1, 1, 1], [0, 0, 2, 0, 1, 2], [0, 0, 2, 0, 1, 1], [0, 0, 1, 1, 2, 1]],[[0, 0, 2, 1, 0, 2], [0, 0, 2, 1, 0, 1], [0, 0, 2, 1], [0, 0, 2, 0, 0, 2], [0, 0, 2, 0, 0, 1], [0, 0, 2], [0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1], [0, 0, 0, 1, 2], [0, 0, 0, 0, 2]]⟩
def r97 : TropicalCert.Rat := ⟨[[1, 0, 2, 2, 0, 2], [1, 0, 2, 2, 0, 1], [1, 0, 2, 2], [1, 0, 2, 1, 0, 2], [1, 0, 2, 1, 0, 1], [1, 0, 2, 1], [1, 0, 1, 2, 1, 1], [1, 0, 1, 2, 1], [1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1], [1, 0, 0, 2, 2], [1, 0, 0, 1, 2]],[[1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1], [0, 0, 2, 1, 1, 1], [0, 0, 2, 1, 1], [0, 0, 2, 0, 1, 1], [0, 0, 2, 0, 1], [0, 0, 1, 1, 2]]⟩
def r98 : TropicalCert.Rat := ⟨[[1, 0, 2, 2, 0, 2], [1, 0, 2, 2, 0, 1], [1, 0, 2, 2], [1, 0, 2, 1, 0, 2], [1, 0, 2, 1, 0, 1], [1, 0, 2, 1], [1, 0, 1, 2, 1, 1], [1, 0, 1, 2, 1], [1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1], [1, 0, 0, 2, 2], [1, 0, 0, 1, 2]],[[1, 0, 2, 2, 0, 2], [1, 0, 2, 2, 0, 1], [1, 0, 2, 2], [1, 0, 2, 1, 0, 2], [1, 0, 2, 1, 0, 1], [1, 0, 2, 1], [1, 0, 1, 2, 1, 1], [1, 0, 1, 2, 1], [1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1], [1, 0, 0, 2, 2], [1, 0, 0, 1, 2], [0, 0, 2, 1, 1, 1], [0, 0, 2, 1, 1], [0, 0, 2, 0, 1, 1], [0, 0, 2, 0, 1], [0, 0, 1, 1, 2]]⟩

set_option maxHeartbeats 4000000 in
theorem cert_yb (xs : List Int) :
    left (right (left ((evaluate xs r0,evaluate xs r1),(evaluate xs r2,evaluate xs r3),(evaluate xs r4,evaluate xs r5)))) =
      right (left (right ((evaluate xs r0,evaluate xs r1),(evaluate xs r2,evaluate xs r3),(evaluate xs r4,evaluate xs r5)))) := by
  have h0 := (eval_min xs (a:=r1) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r1 rzero) (b:=r6) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h0
  have h1 := (eval_sub xs (a:=r0) (b:=r6) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r0 r6) (b:=r7) (g:=[[]]) (by decide) (by decide) (by decide))
  have h2 := (eval_sub xs (a:=r7) (b:=r2) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r7 r2) (b:=r8) (g:=[[]]) (by decide) (by decide) (by decide))
  have h3 := (eval_max xs (a:=r3) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r3 rzero) (b:=r9) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h3
  have h4 := (eval_add xs (a:=r8) (b:=r9) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r8 r9) (b:=r10) (g:=[[]]) (by decide) (by decide) (by decide))
  have h5 := (eval_max xs (a:=r1) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r1 rzero) (b:=r11) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h5
  have h6 := (eval_add xs (a:=r0) (b:=r11) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r0 r11) (b:=r12) (g:=[[]]) (by decide) (by decide) (by decide))
  have h7 := (eval_sub xs (a:=r9) (b:=r10) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r9 r10) (b:=r13) (g:=[[0, 0, 0, 1], []]) (by decide) (by decide) (by decide))
  have h8 := (eval_max xs (a:=r13) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r13 rzero) (b:=r14) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h8
  have h9 := (eval_add xs (a:=r12) (b:=r14) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r12 r14) (b:=r15) (g:=[[1, 1], [1]]) (by decide) (by decide) (by decide))
  have h10 := (eval_max xs (a:=r10) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r10 rzero) (b:=r16) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h10
  have h11 := (eval_sub xs (a:=r3) (b:=r16) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r3 r16) (b:=r17) (g:=[[]]) (by decide) (by decide) (by decide))
  have h12 := (eval_min xs (a:=r3) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r3 rzero) (b:=r18) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h12
  have h13 := (eval_add xs (a:=r2) (b:=r18) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r2 r18) (b:=r19) (g:=[[]]) (by decide) (by decide) (by decide))
  have h14 := (eval_add xs (a:=r6) (b:=r10) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r6 r10) (b:=r20) (g:=[[0, 2], [0, 1]]) (by decide) (by decide) (by decide))
  have h15 := (eval_min xs (a:=r20) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r20 rzero) (b:=r21) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h15
  have h16 := (eval_add xs (a:=r19) (b:=r21) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r19 r21) (b:=r22) (g:=[[0, 0, 0, 1], []]) (by decide) (by decide) (by decide))
  have h17 := (eval_add xs (a:=r1) (b:=r16) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r1 r16) (b:=r23) (g:=[[0, 1]]) (by decide) (by decide) (by decide))
  have h18 := (eval_min xs (a:=r23) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r23 rzero) (b:=r24) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h18
  have h19 := (eval_sub xs (a:=r22) (b:=r24) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r22 r24) (b:=r25) (g:=[[1, 0, 0, 1], [1], [0, 0, 1]]) (by decide) (by decide) (by decide))
  have h20 := (eval_sub xs (a:=r25) (b:=r4) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r25 r4) (b:=r26) (g:=[[]]) (by decide) (by decide) (by decide))
  have h21 := (eval_max xs (a:=r5) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r5 rzero) (b:=r27) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h21
  have h22 := (eval_add xs (a:=r26) (b:=r27) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r26 r27) (b:=r28) (g:=[[]]) (by decide) (by decide) (by decide))
  have h23 := (eval_max xs (a:=r23) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r23 rzero) (b:=r29) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h23
  have h24 := (eval_add xs (a:=r22) (b:=r29) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r22 r29) (b:=r30) (g:=[[1, 0, 1, 1], [1, 0, 1], [0, 0, 2]]) (by decide) (by decide) (by decide))
  have h25 := (eval_sub xs (a:=r27) (b:=r28) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r27 r28) (b:=r31) (g:=[[0, 0, 0, 0, 0, 1], []]) (by decide) (by decide) (by decide))
  have h26 := (eval_max xs (a:=r31) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r31 rzero) (b:=r32) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h26
  have h27 := (eval_add xs (a:=r30) (b:=r32) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r30 r32) (b:=r33) (g:=[[1, 1, 0, 1], [1, 0, 0, 1]]) (by decide) (by decide) (by decide))
  have h28 := (eval_max xs (a:=r28) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r28 rzero) (b:=r34) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h28
  have h29 := (eval_sub xs (a:=r5) (b:=r34) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r5 r34) (b:=r35) (g:=[[]]) (by decide) (by decide) (by decide))
  have h30 := (eval_min xs (a:=r5) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r5 rzero) (b:=r36) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h30
  have h31 := (eval_add xs (a:=r4) (b:=r36) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r4 r36) (b:=r37) (g:=[[]]) (by decide) (by decide) (by decide))
  have h32 := (eval_add xs (a:=r24) (b:=r28) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r24 r28) (b:=r38) (g:=[[1, 2, 0, 1], [1, 2], [1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 2, 1], [0, 1, 1]]) (by decide) (by decide) (by decide))
  have h33 := (eval_min xs (a:=r38) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r38 rzero) (b:=r39) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h33
  have h34 := (eval_add xs (a:=r37) (b:=r39) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r37 r39) (b:=r40) (g:=[[0, 0, 0, 0, 0, 1], []]) (by decide) (by decide) (by decide))
  have h35 := (eval_add xs (a:=r23) (b:=r34) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r23 r34) (b:=r41) (g:=[[1, 1, 0, 1], [1, 1], [1, 0, 0, 1], [1], [0, 1, 1]]) (by decide) (by decide) (by decide))
  have h36 := (eval_min xs (a:=r17) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r17 rzero) (b:=r42) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h36
  have h37 := (eval_sub xs (a:=r15) (b:=r42) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r15 r42) (b:=r43) (g:=[[]]) (by decide) (by decide) (by decide))
  have h38 := (eval_sub xs (a:=r43) (b:=r33) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r43 r33) (b:=r44) (g:=[[0, 0, 1]]) (by decide) (by decide) (by decide))
  have h39 := (eval_max xs (a:=r35) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r35 rzero) (b:=r45) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h39
  have h40 := (eval_add xs (a:=r44) (b:=r45) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r44 r45) (b:=r46) (g:=[[1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]) (by decide) (by decide) (by decide))
  have h41 := (eval_max xs (a:=r17) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r17 rzero) (b:=r47) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h41
  have h42 := (eval_add xs (a:=r15) (b:=r47) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r15 r47) (b:=r48) (g:=[[]]) (by decide) (by decide) (by decide))
  have h43 := (eval_sub xs (a:=r45) (b:=r46) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r45 r46) (b:=r49) (g:=[[1, 1, 1, 1, 0, 2], [1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1, 0, 2], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1, 1], [0, 1, 1, 0, 1]]) (by decide) (by decide) (by decide))
  have h44 := (eval_max xs (a:=r49) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r49 rzero) (b:=r50) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h44
  have h45 := (eval_add xs (a:=r48) (b:=r50) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r48 r50) (b:=r51) (g:=[[3, 3, 0, 2], [3, 3, 0, 1], [3, 3], [3, 2, 0, 2], [3, 2, 0, 1], [3, 2], [3, 1, 0, 2], [3, 1, 0, 1], [3, 1], [3, 0, 0, 2], [3, 0, 0, 1], [3], [2, 3, 1, 2], [2, 3, 1, 1], [2, 3, 1], [2, 2, 1, 2], [2, 2, 1, 1], [2, 2, 1], [2, 1, 1, 2], [2, 1, 1, 1], [2, 1, 1], [1, 3, 2, 2], [1, 3, 2, 1], [1, 3, 2], [1, 2, 2, 2], [1, 2, 2, 1], [1, 2, 2], [0, 3, 3, 1], [0, 3, 3]]) (by decide) (by decide) (by decide))
  have h46 := (eval_max xs (a:=r46) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r46 rzero) (b:=r52) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h46
  have h47 := (eval_sub xs (a:=r35) (b:=r52) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r35 r52) (b:=r53) (g:=[[2, 2, 1, 2, 0, 1], [2, 2, 1, 2], [2, 2, 1, 1, 0, 1], [2, 2, 1, 1], [2, 2, 0, 2, 1], [2, 2, 0, 1, 1], [2, 2, 0, 0, 1], [2, 1, 1, 2, 0, 1], [2, 1, 1, 2], [2, 1, 1, 1, 0, 1], [2, 1, 1, 1], [2, 1, 0, 2, 1], [2, 1, 0, 1, 1], [2, 1, 0, 0, 1], [2, 0, 1, 2, 0, 1], [2, 0, 1, 2], [2, 0, 1, 1, 0, 1], [2, 0, 1, 1], [2, 0, 0, 2, 1], [2, 0, 0, 1, 1], [2, 0, 0, 0, 1], [1, 2, 2, 1, 0, 1], [1, 2, 2, 1], [1, 2, 1, 1, 1], [1, 2, 1, 0, 1], [1, 1, 2, 1, 0, 1], [1, 1, 2, 1], [1, 1, 1, 1, 1], [1, 1, 1, 0, 1], [0, 2, 2, 0, 1]]) (by decide) (by decide) (by decide))
  have h48 := (eval_min xs (a:=r35) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r35 rzero) (b:=r54) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h48
  have h49 := (eval_add xs (a:=r33) (b:=r54) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r33 r54) (b:=r55) (g:=[[1, 1, 1, 1], [1, 1, 0, 1, 1], [1, 1, 0, 0, 1], [1, 0, 1, 1], [1, 0, 0, 1, 1], [1, 0, 0, 0, 1], [0, 1, 1, 0, 1]]) (by decide) (by decide) (by decide))
  have h50 := (eval_add xs (a:=r42) (b:=r46) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r42 r46) (b:=r56) (g:=[[1, 2, 0, 2], [1, 2, 0, 1], [1, 1, 0, 2], [1, 1, 0, 1], [0, 2, 1, 2], [0, 2, 1, 1]]) (by decide) (by decide) (by decide))
  have h51 := (eval_min xs (a:=r56) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r56 rzero) (b:=r57) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h51
  have h52 := (eval_add xs (a:=r55) (b:=r57) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r55 r57) (b:=r58) (g:=[[1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 1, 0, 0, 1], [1, 0, 1], [0, 1, 2, 0, 0, 1], [0, 1, 2]]) (by decide) (by decide) (by decide))
  have h53 := (eval_add xs (a:=r17) (b:=r52) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r17 r52) (b:=r59) (g:=[[1, 2, 0, 2], [1, 2, 0, 1], [1, 1, 0, 2], [1, 1, 0, 1], [0, 2, 1, 1]]) (by decide) (by decide) (by decide))
  have h54 := (eval_sub xs (a:=r2) (b:=r18) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r2 r18) (b:=r60) (g:=[[]]) (by decide) (by decide) (by decide))
  have h55 := (eval_sub xs (a:=r60) (b:=r4) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r60 r4) (b:=r61) (g:=[[]]) (by decide) (by decide) (by decide))
  have h56 := (eval_add xs (a:=r61) (b:=r27) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r61 r27) (b:=r62) (g:=[[]]) (by decide) (by decide) (by decide))
  have h57 := (eval_add xs (a:=r2) (b:=r9) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r2 r9) (b:=r63) (g:=[[]]) (by decide) (by decide) (by decide))
  have h58 := (eval_sub xs (a:=r27) (b:=r62) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r27 r62) (b:=r64) (g:=[[0, 0, 0, 0, 0, 1], []]) (by decide) (by decide) (by decide))
  have h59 := (eval_max xs (a:=r64) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r64 rzero) (b:=r65) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h59
  have h60 := (eval_add xs (a:=r63) (b:=r65) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r63 r65) (b:=r66) (g:=[[0, 0, 1, 1], [0, 0, 1]]) (by decide) (by decide) (by decide))
  have h61 := (eval_max xs (a:=r62) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r62 rzero) (b:=r67) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h61
  have h62 := (eval_sub xs (a:=r5) (b:=r67) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r5 r67) (b:=r68) (g:=[[]]) (by decide) (by decide) (by decide))
  have h63 := (eval_add xs (a:=r18) (b:=r62) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r18 r62) (b:=r69) (g:=[[0, 0, 0, 2], [0, 0, 0, 1]]) (by decide) (by decide) (by decide))
  have h64 := (eval_min xs (a:=r69) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r69 rzero) (b:=r70) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h64
  have h65 := (eval_add xs (a:=r37) (b:=r70) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r37 r70) (b:=r71) (g:=[[0, 0, 0, 0, 0, 1], []]) (by decide) (by decide) (by decide))
  have h66 := (eval_add xs (a:=r3) (b:=r67) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r3 r67) (b:=r72) (g:=[[0, 0, 0, 1]]) (by decide) (by decide) (by decide))
  have h67 := (eval_sub xs (a:=r7) (b:=r66) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r7 r66) (b:=r73) (g:=[[]]) (by decide) (by decide) (by decide))
  have h68 := (eval_max xs (a:=r68) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r68 rzero) (b:=r74) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h68
  have h69 := (eval_add xs (a:=r73) (b:=r74) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r73 r74) (b:=r75) (g:=[[0, 0, 1, 1], [0, 0, 1], [0, 0, 0, 1, 1]]) (by decide) (by decide) (by decide))
  have h70 := (eval_sub xs (a:=r74) (b:=r75) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r74 r75) (b:=r76) (g:=[[0, 0, 1, 1, 0, 2], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 2], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1]]) (by decide) (by decide) (by decide))
  have h71 := (eval_max xs (a:=r76) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r76 rzero) (b:=r77) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h71
  have h72 := (eval_add xs (a:=r12) (b:=r77) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r12 r77) (b:=r51) (g:=[[1, 1], [1]]) (by decide) (by decide) (by decide))
  have h73 := (eval_max xs (a:=r75) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r75 rzero) (b:=r78) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h73
  have h74 := (eval_sub xs (a:=r68) (b:=r78) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r68 r78) (b:=r53) (g:=[[0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]) (by decide) (by decide) (by decide))
  have h75 := (eval_min xs (a:=r68) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r68 rzero) (b:=r79) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h75
  have h76 := (eval_add xs (a:=r66) (b:=r79) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r66 r79) (b:=r80) (g:=[[0, 0, 1, 1], [0, 0, 1], [0, 0, 0, 1, 1]]) (by decide) (by decide) (by decide))
  have h77 := (eval_add xs (a:=r6) (b:=r75) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r6 r75) (b:=r81) (g:=[[0, 2], [0, 1]]) (by decide) (by decide) (by decide))
  have h78 := (eval_min xs (a:=r81) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r81 rzero) (b:=r82) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h78
  have h79 := (eval_add xs (a:=r80) (b:=r82) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r80 r82) (b:=r83) (g:=[[0, 0, 0, 0, 0, 1], []]) (by decide) (by decide) (by decide))
  have h80 := (eval_add xs (a:=r1) (b:=r78) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r1 r78) (b:=r84) (g:=[[0, 1]]) (by decide) (by decide) (by decide))
  have h81 := (eval_min xs (a:=r84) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r84 rzero) (b:=r85) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h81
  have h82 := (eval_sub xs (a:=r83) (b:=r85) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r83 r85) (b:=r86) (g:=[[1, 0, 0, 0, 0, 1], [1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]) (by decide) (by decide) (by decide))
  have h83 := (eval_sub xs (a:=r86) (b:=r71) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r86 r71) (b:=r87) (g:=[[0, 0, 0, 0, 1, 1]]) (by decide) (by decide) (by decide))
  have h84 := (eval_max xs (a:=r72) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r72 rzero) (b:=r88) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h84
  have h85 := (eval_add xs (a:=r87) (b:=r88) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r87 r88) (b:=r89) (g:=[[]]) (by decide) (by decide) (by decide))
  have h86 := (eval_max xs (a:=r84) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r84 rzero) (b:=r90) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h86
  have h87 := (eval_add xs (a:=r83) (b:=r90) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r83 r90) (b:=r91) (g:=[[1, 0, 0, 0, 0, 1], [1], [0, 0, 1, 1, 0, 1], [0, 0, 1, 1], [0, 0, 1, 0, 0, 1], [0, 0, 1], [0, 0, 0, 1, 1]]) (by decide) (by decide) (by decide))
  have h88 := (eval_sub xs (a:=r88) (b:=r89) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r88 r89) (b:=r92) (g:=[[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1], [0, 0, 0, 1, 2], [0, 0, 0, 0, 2]]) (by decide) (by decide) (by decide))
  have h89 := (eval_max xs (a:=r92) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r92 rzero) (b:=r93) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h89
  have h90 := (eval_add xs (a:=r91) (b:=r93) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r91 r93) (b:=r58) (g:=[[1, 1, 1, 2, 0, 1], [1, 1, 1, 2], [1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 0, 2, 1], [1, 0, 1, 2, 0, 1], [1, 0, 1, 2], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 0, 2, 1]]) (by decide) (by decide) (by decide))
  have h91 := (eval_max xs (a:=r89) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmax r89 rzero) (b:=r94) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h91
  have h92 := (eval_sub xs (a:=r72) (b:=r94) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rsub r72 r94) (b:=r59) (g:=[[0, 0, 1, 1, 1, 1], [0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1], [0, 0, 1, 0, 1], [0, 0, 0, 1, 2]]) (by decide) (by decide) (by decide))
  have h93 := (eval_min xs (a:=r72) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r72 rzero) (b:=r95) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h93
  have h94 := (eval_add xs (a:=r71) (b:=r95) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r71 r95) (b:=r96) (g:=[[]]) (by decide) (by decide) (by decide))
  have h95 := (eval_add xs (a:=r85) (b:=r89) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r85 r89) (b:=r97) (g:=[[1, 2, 0, 0, 0, 1], [1, 2], [1, 1, 0, 0, 0, 1], [1, 1], [1, 0, 0, 0, 0, 1], [1], [0, 2, 1, 1, 0, 1], [0, 2, 1, 1], [0, 2, 1, 0, 0, 1], [0, 2, 1], [0, 2, 0, 1, 1], [0, 1, 1, 1, 0, 1], [0, 1, 1, 1], [0, 1, 1, 0, 0, 1], [0, 1, 1], [0, 1, 0, 1, 1]]) (by decide) (by decide) (by decide))
  have h96 := (eval_min xs (a:=r97) (b:=rzero) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=rmin r97 rzero) (b:=r98) (g:=[[]]) (by decide) (by decide) (by decide))
  simp only [rzero_eval] at h96
  have h97 := (eval_add xs (a:=r96) (b:=r98) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r96 r98) (b:=r40) (g:=[[0, 0, 3, 2, 0, 3], [0, 0, 3, 2, 0, 2], [0, 0, 3, 2, 0, 1], [0, 0, 3, 2], [0, 0, 3, 1, 0, 3], [0, 0, 3, 1, 0, 2], [0, 0, 3, 1, 0, 1], [0, 0, 3, 1], [0, 0, 3, 0, 0, 3], [0, 0, 3, 0, 0, 2], [0, 0, 3, 0, 0, 1], [0, 0, 3], [0, 0, 2, 2, 1, 2], [0, 0, 2, 2, 1, 1], [0, 0, 2, 2, 1], [0, 0, 2, 1, 1, 2], [0, 0, 2, 1, 1, 1], [0, 0, 2, 1, 1], [0, 0, 2, 0, 1, 2], [0, 0, 2, 0, 1, 1], [0, 0, 2, 0, 1], [0, 0, 1, 2, 2, 1], [0, 0, 1, 2, 2], [0, 0, 1, 1, 2, 1], [0, 0, 1, 1, 2], [0, 0, 1, 0, 2, 1], [0, 0, 1, 0, 2], [0, 0, 0, 2, 3], [0, 0, 0, 1, 3]]) (by decide) (by decide) (by decide))
  have h98 := (eval_add xs (a:=r84) (b:=r94) (by decide) (by decide)).symm.trans
    (factor_sound xs (a:=radd r84 r94) (b:=r41) (g:=[[1, 1, 1, 1, 0, 2], [1, 1, 1, 1, 0, 1], [1, 1, 1, 1], [1, 1, 1, 0, 0, 2], [1, 1, 1, 0, 0, 1], [1, 1, 1], [1, 1, 0, 1, 1, 1], [1, 1, 0, 1, 1], [1, 0, 1, 1, 0, 2], [1, 0, 1, 1, 0, 1], [1, 0, 1, 1], [1, 0, 1, 0, 0, 2], [1, 0, 1, 0, 0, 1], [1, 0, 1], [1, 0, 0, 1, 1, 1], [1, 0, 0, 1, 1], [0, 1, 2, 2, 0, 2], [0, 1, 2, 2, 0, 1], [0, 1, 2, 2], [0, 1, 2, 1, 0, 2], [0, 1, 2, 1, 0, 1], [0, 1, 2, 1], [0, 1, 2, 0, 0, 2], [0, 1, 2, 0, 0, 1], [0, 1, 2], [0, 1, 1, 2, 1, 1], [0, 1, 1, 2, 1], [0, 1, 1, 1, 1, 1], [0, 1, 1, 1, 1], [0, 1, 0, 2, 2]]) (by decide) (by decide) (by decide))
  simp only [left,right,L,R,Fpos,p,n,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,h59,h60,h61,h62,h63,h64,h65,h66,h67,h68,h69,h70,h71,h72,h73,h74,h75,h76,h77,h78,h79,h80,h81,h82,h83,h84,h85,h86,h87,h88,h89,h90,h91,h92,h93,h94,h95,h96,h97,h98]

theorem exact_yb : LocalYB := by
  intro x y u v r s
  have h := cert_yb [x,y,u,v,r,s]
  simpa [evaluate,polyEval,om,monEval,r0,r1,r2,r3,r4,r5] using h

#print axioms exact_yb
end C1DynnikovCertificate
