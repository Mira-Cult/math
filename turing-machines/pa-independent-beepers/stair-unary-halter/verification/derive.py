from pathlib import Path
from sys import argv

stock=Path(argv[1])
out=Path(argv[2])
out.mkdir(parents=True,exist_ok=True)
for module in ('Return','Restart','Cut','Flights','Positive'):
    src=(stock/('TwoProtector'+module+'.lean')).read_text()
    if module=='Return':
        src=src.replace('| 1,0 => arm 4 .left 1 true','| 1,0 => some ⟨4, .left, none, false⟩')
        src=src.replace('  | 1,5 => arm 4 .left 3\n','')
        src=src.replace('  | 2,1 =>','  | 2,0 => arm 4 .right 5\n  | 2,1 =>')
        src=src.replace('  | 5,1 =>','  | 5,0 => arm 4 .left 0\n  | 5,1 =>')
    elif module=='Restart':
        s=src.index('/-- The two physical protector writes')
        a=src.index('private theorem collect6')
        b=src.index('/-- Full zero-word restart')
        src=src[:s]+src[a:b]+'\nend Stair28.TwoProtectorRestart\n'
        src=src.replace('private theorem collect6','theorem collect6').replace('private theorem blankAt','theorem blankAt')
    elif module=='Cut':
        src=src[:src.index('theorem for_zero')]+src[src.index('/-- Sliced constant-glyph scan'):]
    elif module=='Positive':
        src=src[:src.index('/-- Whole cold marked-process equality')]+ 'end Stair28.TwoProtectorPositive\n'
    (out/('UnaryBattle'+module+'.lean')).write_text(src.replace('TwoProtector','UnaryBattle'))
