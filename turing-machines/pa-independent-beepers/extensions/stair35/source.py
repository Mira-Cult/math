"""Readable author for the 35-arm, eight-ink Stair chart on an unwrapped Z²."""
G,X,U,O,J,K,M,R=range(8)
E,W,N,S="E","W","N","S"
D={E:(1,0),W:(-1,0),N:(0,1),S:(0,-1)}

def author():
    t={}; costs={}
    def arm(q,r,w,d,v,m=False):
        assert (q,r) not in t and d in D
        t[q,r]=(w,d,v,m)
    def keep(q,rr,d,v=None):
        for r in rr:arm(q,r,r,d,v or q)
    def charge(k):
        costs[k]=len(t)-sum(costs.values())

    arm("ENTRY",G,O,W,"BASE")
    keep("ENTRY",(U,),E)
    arm("ENTRY",J,U,E,"ENTRY")
    arm("ENTRY",O,J,W,"WEST")
    arm("ENTRY",R,J,N,"PUSH_TOP")
    keep("BASE",(U,),N,"CLIMB")
    arm("BASE",J,U,N,"CLIMB")
    arm("BASE",G,J,E,"COLOR",True)
    charge("fused author, dormant cleaning and actual zero shelf")

    keep("CLIMB",(X,),N)
    keep("CLIMB",(G,),S,"LOWER")
    arm("CLIMB",M,X,N,"NEXT")
    arm("LOWER",X,G,W,"LEDGE")
    arm("LOWER",U,O,W,"BASE")
    keep("LEDGE",(X,),W)
    keep("LEDGE",(G,),E,"SOURCE")
    keep("SOURCE",(G,X),S)
    arm("SOURCE",U,J,E,"ENTRY")
    arm("SOURCE",J,J,E,"ENTRY")
    arm("SOURCE",K,U,E,"SOURCE")
    charge("threshold contour, licensed first source")

    keep("WEST",(U,),W)
    arm("WEST",J,K,N,"NEXT")
    keep("WEST",(K,),N,"CLIMB")
    arm("NEXT",X,M,S,"DOWN")
    keep("NEXT",(G,),S,"SOURCE")
    keep("DOWN",(X,),S)
    keep("DOWN",(K,),E,"PULSE")
    keep("PULSE",(U,),E)
    keep("PULSE",(J,),N,"PUSH_TOP")
    keep("PUSH_TOP",(X,),N)
    arm("PUSH_TOP",G,X,S,"DOWN")
    keep("DOWN",(J,),W,"WEST")
    charge("whole positive column via one movable source tooth")

    arm("COLOR",O,R,E,"COLOR")
    keep("COLOR",(G,),W,"SOURCE")
    keep("SOURCE",(R,),W)
    charge("same-floor restart coupon coloring and real successor bit")
    return t,costs

def enc(word,left,row=0):
    return {(left+j,row+y):U if y==0 else X
            for j,h in enumerate(word) for y in range(h+1)}

def next_word(word):
    """Independent symbolic rule, not used by native author."""
    if word is None:return (0,1),1
    z=0
    while z<len(word) and not word[-1-z]:
        z+=1
    if z==len(word):return tuple(range(z+2)),1
    j=len(word)-z-1
    h=word[j]
    p=next((i for i in range(j-1,-1,-1) if word[i]<h),-1)
    y=word[:j]+(h-1,)
    donor=y[p+1:]
    return y+tuple(donor[k%len(donor)] for k in range(z+1)),0

def render():
    t,cost=author()
    index={}
    for s,r in t:
        if s not in index:index[s]=len(index)
    rows=[["---"]*8 for s in index]
    marked=[]
    for (s,r),(w,d,v,m) in t.items():
        rows[index[s]][r]=f"{w}{d}{index[v]}"
        if m:marked.append((index[s],r))
    chart="entry=0\n"+"".join(f"{i} "+" ".join(row)+"\n" for i,row in enumerate(rows))
    events="state\tread\tlabel\n"+"".join(f"{i}\t{r}\tbeep\n" for i,r in marked)
    return chart,events

if __name__=="__main__":
    import sys
    chart,events=render()
    print(chart,end="")
    print(events,end="",file=sys.stderr)
