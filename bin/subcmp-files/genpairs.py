"""random pairs of types for intersections and method lookup: genpairs.py MODE SEED N OUT  (modes circ tuple four inner va vlen tri uni; `pairs` in the text form of Julia)"""
import re,random,sys
mode,seed,N,OUT=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
def ty(r,d,vs,inv=False):
    x=r.random()
    if vs and x<.42: return r.choice(vs)
    if d==0 or x<.5: return r.choice(['Int','Any','Dog','Dog','Real','Tuple{}'])
    c=r.choice(['Vector','Vector','Ref','Animal','Animal','Bx','Type','Union','Tuple','Vararg','where','where','low'])
    if c=='Union': return 'Union{%s,%s}'%(ty(r,d-1,vs),ty(r,d-1,vs))
    if c=='Tuple': return 'Tuple{%s}'%','.join(ty(r,d-1,vs) for _ in range(r.randint(1,2)))
    if c=='Vararg': return 'Tuple{%sVararg{%s}}'%(r.choice(['',ty(r,d-1,vs)+',']),ty(r,d-1,vs))
    if c=='where': v='XYZ'[d%3]; return '(%s{%s} where %s<:%s)'%(r.choice(['Vector','Ref','Animal','Bx','Type']),v if r.random()<.7 else 'Vector{%s}'%v,v,ty(r,d-1,vs))
    if c=='low': return '%s{>:%s}'%(r.choice(['Vector','Ref']),ty(r,d-1,vs))
    return '%s{%s}'%(c,ty(r,d-1,vs))
def sig(r):
    n=r.choice([1,2,2,2,3]); vs='ABC'[:n]; W=[]
    for i,v in enumerate(vs):
        pr=list(vs[:i]); x=r.random()
        if i==0: W.append(v if x<.6 else '%s<:%s'%(v,ty(r,1,[])))
        elif x<.12: W.append(v)
        elif x<.72: W.append('%s<:%s'%(v,ty(r,2,pr*2)))
        elif x<.86: W.append('%s>:%s'%(v,ty(r,2,pr*2)))
        else: W.append('%s<:%s<:%s'%(r.choice(pr),v,ty(r,2,pr*2)))
    k=r.randint(1,3) if mode!='pair' else 2; l=list(vs)
    el=[r.choice(l) if r.random()<.35 else ty(r,2,l*2) for _ in range(k)]
    if mode=='pair': body='Pair{%s,%s}'%tuple(el)
    else:
        if r.random()<.15: el[-1]='Vararg{%s}'%el[-1]
        body='Tuple{%s}'%','.join(el)
        if r.random()<.3: body='%s{%s}'%(r.choice(['Ref','Vector']),body)
    return '%s where {%s}'%(body,', '.join(W))
SK=['Vector{%s}','Ref{%s}','%s','Pair{%s,%s}','Tuple{%s,%s}','Vector{Vector{%s}}','Ref{Union{%s,Vector{%s}}}','Ref{Union{Vector{%s},Vector{%s}}}','Type{%s}','Vector{Tuple{%s,%s}}','Vararg{Vector{%s}}','Vararg{Ref{%s}}','Bx{%s}','Vector{<:%s}','Ref{Tuple{%s,Vararg{%s}}}','Val{%s}']
BD=['%s','Vector{%s}','Animal{%s}','Ref{%s}','Bx{%s}','Tuple{%s}','Tuple{Vararg{%s}}','Union{%s,Vector{%s}}','Union{Int,%s}','Vector{<:%s}','Animal{<:%s}','(Vector{X} where X<:%s)','(Vector{X} where X<:Vector{%s})','Type{%s}','Tuple{%s,%s}','Vector{Vector{%s}}','Pair{%s,%s}','Union{Vector{%s},Animal{%s}}','NTuple{2,%s}','Vector{>:%s}']
def fill(r,p,vs): return p%tuple(r.choice(vs) if r.random()<.88 else r.choice(['Dog','Int','Tuple{}','Any']) for _ in range(p.count('%s')))
def circ(r,sk):
    n=r.choice([3,3,4] if mode=='four' else [1,2,2,2,2,3]); vs=list('ABCD'[:n]); W=[]
    for i,v in enumerate(vs):
        x=r.random(); pr=vs[:i]; b=lambda: fill(r,r.choice(BD),pr)
        if i==0: W.append(v if x<.65 else v+'<:'+r.choice(['Dog','Dog','Tuple{}','Int','Animal{Dog}','Vector{Int}','Real','Animal']))
        elif x<.08: W.append(v)
        elif x<.76: W.append(v+'<:'+b())
        elif x<.86: W.append(v+'>:'+b())
        else: W.append(r.choice(pr)+'<:'+v+'<:'+b())
    b=','.join(fill(r,p if r.random()<.9 else r.choice(SK[:10]),vs) for p in sk)
    return b,W
def circpair(r):
    sk=[r.choice(SK[:10]+SK[12:]) for _ in range(r.choice([1,2,2,2,3]))]
    if r.random()<.18: sk[-1]=r.choice(SK[10:12])
    w=r.choice(['Tuple{%s}']*5+['Ref{Tuple{%s}}','Vector{Tuple{%s}}'])
    return tuple('%s where {%s}'%(w%b,', '.join(W)) for b,W in(circ(r,sk),circ(r,sk)))
LF=['Int','Missing','String','Ref','Vector','Dog','Real','Any']
def leaf(r,vs): return r.choice(vs) if vs and r.random()<.6 else r.choice(LF)
def inn(r,vs,d=1):
    # a type with an inner where
    v='XYZ'[d]; w=r.choice(['%s','%s','%s<:'+leaf(r,vs),'%s>:'+leaf(r,vs)])%v; o=lambda: leaf(r,vs+[v])
    b=r.choice(['Vector{%s}'%v,'Ref{%s}'%v,'Union{%s,Vector{%s}}'%(o(),v),'Pair{%s,%s}'%(v,o()),'Pair{%s,Vector{Union{%s,%s}}}'%(v,o(),v),'Vector{<:Vector{<:%s}}'%o(),'Vector{Union{%s,%s}}'%(o(),v)])
    return '(%s where %s)'%(b,w)
def ty9(r,vs,W=()):
    x=r.random()
    if x<.3: return leaf(r,vs)
    if x<.62: return r.choice(W) if W and r.random()<.5 else inn(r,vs)
    return r.choice(['Vector{%s}','Ref{%s}','Union{Missing,%s}','Vector{Union{Missing,%s}}','Ref{Union{%s,Int}}','Vector{<:%s}'])%leaf(r,vs)
def inner(r):
    out=[]; W=[inn(r,['A']) for _ in range(2)]
    for _ in (0,1):
        n=r.choice([1,1,2,2,3]); vs=list('ABC'[:n]); wh=[]
        for i,v in enumerate(vs):
            pr=vs[:i]; w=[x for x in W if 'A' in pr or 'A' not in re.findall('[A-C]',x)]; x=r.random()
            wh.append(v if x<.4 else v+('<:' if x<.85 else '>:')+ty9(r,pr,w))
        w=W if 'A' in vs else ()
        el=[r.choice(['Vector{%s}','Ref{%s}','Vector{Union{Missing,%s}}','Ref{Union{%s,Vector{Int}}}','%s','Ref{Pair{Int,%s}}'])%(r.choice(vs) if r.random()<.6 else ty9(r,vs,w)) for _ in range(nel)] if out else None
        if el is None:
            nel=r.choice([1,2,2,2,3]); el=[r.choice(['Vector{%s}','Ref{%s}','Vector{Union{Missing,%s}}','Ref{Union{%s,Vector{Int}}}','%s','Ref{Pair{Int,%s}}'])%(r.choice(vs) if r.random()<.6 else ty9(r,vs,w)) for _ in range(nel)]
        out.append('Tuple{%s} where {%s}'%(','.join(el),', '.join(wh)))
    return tuple(out)
def vael(r,vs):
    m=lambda: r.choice([r.choice(vs),'Vector{%s}'%r.choice(vs),'Ref{%s}'%r.choice(vs),'Vector{Int}','Ref','Vector','Real','Dog','Tuple{%s}'%r.choice(vs)])
    return 'Union{%s}'%','.join(m() for _ in range(r.choice([2,2,3]))) if r.random()<.75 else m()
def va(r):
    k=r.randint(1,3); out=[]; tl=r.random()<.5
    for _ in (0,1):
        n=r.choice([1,2,2]); vs=list('AB'[:n]); wh=[v+r.choice(['','','<:Real','<:Union{Dog,Int}','<:Union{Real,Vector}']) for v in vs]
        el=['Tuple{%sVararg{%s}}'%(r.choice(['','','',vael(r,vs)+',']),vael(r,vs)) for _ in range(k)]
        if tl: el.append(('Vararg{%s}' if r.random()<.6 else '%s')%vael(r,vs))
        out.append('Tuple{%s} where {%s}'%(','.join(el),', '.join(wh)))
    return tuple(out)
def vlen(r):
    # values and lengths as parameters: Val{N}, NTuple{N,..}, variables below or above each other, nested Varargs in parameters
    out=[]
    for _ in (0,1):
        n=r.choice([1,2,2,3]); vs=['N','M','T'][:n] if r.random()<.6 else ['N','T','M'][:n]; wh=[]
        for i,v in enumerate(vs):
            pr=vs[:i]; x=r.random()
            wh.append(v if x<.5 or (not pr and x<.85) else v+(r.choice(['<:','<:','>:'])+r.choice(pr) if pr and x<.9 else r.choice(['<:Real','>:Int','<:Union{}','<:Tuple'])))
        L=[v for v in vs if v!='T' and v+'<:' not in ' '.join(w for w in wh if any(k in w for k in('Real','Int','Union','Tuple')))] or ['1']
        val=lambda: r.choice(vs+['1','2',':q']) if r.random()<.8 else 'Int'
        ln=lambda: r.choice(L+['0','1','2'])
        def tu(d):
            x=r.random(); e=lambda: r.choice(['Int','Integer','Any','String','Val{%s}'%val(),r.choice(vs)]) if d==0 or r.random()<.5 else r.choice([tu(d-1),'Ref{%s}'%tu(d-1)])
            if x<.45: return 'NTuple{%s,%s}'%(ln(),e())
            if x<.65: return 'Tuple{%s,Vararg{%s,%s}}'%(e(),e(),ln())
            if x<.85: return 'Tuple{Vararg{%s}}'%e()
            return 'Tuple{%s}'%e()
        out.append((vs,wh,val,ln,tu))
    k=r.randint(1,3); sk=[r.choice(['val','val','tu','tu','ptu','ptu','var','rval']) for _ in range(k)]; res=[]
    for vs,wh,val,ln,tu in out:
        el=[]
        for s in sk:
            if r.random()<.12: el.append('Any'); continue
            el.append({'val':lambda:'Val{%s}'%val(),'rval':lambda:'Ref{Val{%s}}'%val(),'tu':lambda:tu(1),'ptu':lambda:r.choice(['Ref{%s}','Vector{%s}'])%tu(2),'var':lambda:r.choice(vs)}[s]())
        if r.random()<.25: el[-1]='Vararg{%s}'%el[-1] if r.random()<.5 else 'Vararg{%s,%s}'%(el[-1],ln())
        res.append('Tuple{%s} where {%s}'%(','.join(el),', '.join(wh)))
    return tuple(res)
def tri(r):
    # variables in types that have to be below a bound, like Vector{T} for Vector{<:Int}
    out=[]; k=r.choice([1,2,2,2,3]); sk=[r.choice(['a','a','a','b','b','c']) for _ in range(k)]
    for _ in (0,1):
        n=r.choice([1,2,2,3]); vs=list('ABC'[:n]); wh=[]
        lf=lambda v: r.choice(v) if v and r.random()<.75 else r.choice(['Int','Real','Integer','Dog','Any','Tuple{Int}','Missing'])
        def ty(v,d):
            x=r.random()
            if d==0 or x<.25: return lf(v)
            c=r.choice(['Vector{%s}','Vector{<:%s}','Vector{<:%s}','Ref{%s}','Ref{<:%s}','Tuple{%s}','Pair','wh','Un'])
            if c=='Pair': return 'Pair{%s,%s}'%(r.choice(['','<:'])+ty(v,d-1),r.choice(['','<:'])+ty(v,d-1))
            if c=='Un': return 'Union{%s,%s}'%(lf(v),ty(v,d-1))
            if c=='wh': w='XYZ'[d]; return '(%s where %s<:%s)'%(r.choice(['Vector{%s}','Ref{%s}','Pair{%s,'+lf(v)+'}','Tuple{%s,%s}'.replace('%s,%s','%s,'+w)])%w,w,lf(v))
            return c%ty(v,d-1)
        for i,v in enumerate(vs):
            pr=vs[:i]; x=r.random()
            wh.append(v if x<.35 else v+r.choice(['<:','<:','<:','>:'])+(r.choice(pr) if pr and x<.7 else ty(pr,1)))
        el=[{'a':lambda:'Vector{%s}'%(r.choice(['','<:'])+ty(vs,2)),'b':lambda:'Ref{%s}'%(r.choice(['','<:'])+ty(vs,2)),'c':lambda:ty(vs,1)}[s]() for s in sk]
        out.append('Tuple{%s} where {%s}'%(','.join(el),', '.join(wh)))
    return tuple(out)
def uni(r):
    # unions in invariant parameters, exactly on one side and below a bound on the other, like Vector{<:Pair{Int,Union{Int,Dog}}} and Vector{Pair{A,Union{Int,B}}}
    k=r.choice([1,2,2,2,3]); L=['Int','Dog','Vector{Int}','Real','Tuple{}']; out=[]
    sk=[r.choice(['Vector{@Vector{%s}}','Vector{@Ref{%s}}','Vector{@Pair{!,%s}}','Ref{@%s}','Vector{@Vector{%s}}','Vector{%s}','Ref{%s}','Vector{@Tuple{!,%s}}','%s','Vector{@Bx{Union{!,Vector{%s}}}}']) for _ in range(k)]
    base=[r.sample(L,r.choice([2,2,3])) for _ in range(k)]   # the members of each union, for both sides
    for side in (0,1):
        n=r.choice([0,0,1,2]) if side==0 else r.choice([1,1,2,2,3]); vs='ABC'[:n]; wh=[]
        for i,v in enumerate(vs):
            pr=vs[:i]; x=r.random(); wh.append(v if x<.55 else v+'<:'+r.choice(['Real','Union{Int,Dog}','Any','Union{Dog,Vector{Int}}']) if x<.8 or not pr else v+r.choice(['<:','>:'])+r.choice([r.choice(pr),'Union{Int,%s}'%r.choice(pr),'Vector{%s}'%r.choice(pr)]))
        el=[]
        for s_,b in zip(sk,base):
            if r.random()<(.25 if side==0 else .08): el.append('Any'); continue
            m=list(b)
            for i in range(len(m)):
                if vs and r.random()<(.3 if side==0 else .5): m[i]=r.choice([r.choice(vs)]*3+['Vector{%s}'%r.choice(vs)])
                elif r.random()<.08: m[i]=r.choice(L)
            u='Union{%s}'%','.join(m) if r.random()<.75 or not vs else r.choice(vs)
            one=(lambda: r.choice(vs) if vs and r.random()<.6 else r.choice(L))
            t=(s_%u).replace('!',one()); t=t.replace('@','<:' if r.random()<(.6 if side==0 else .2) else '')
            if r.random()<.1: t=(s_%('Union{%s,X}'%m[0])).replace('!','X' if r.random()<.5 else one()).replace('@',''); t='(%s where X<:%s)'%(t,r.choice(L+list(vs))) if s_!='%s' else u
            el.append(t)
        out.append('Tuple{%s}%s'%(','.join(el),' where {%s}'%', '.join(wh) if wh else ''))
    r.random()<.5 and out.reverse(); return tuple(out)
G={'circ':circpair,'four':circpair,'inner':inner,'va':va,'vlen':vlen,'tri':tri,'uni':uni}
r=random.Random(f'{mode}{seed}')
with open(OUT,'w') as f:
    for _ in range(N): f.write('\t'.join(G[mode](r) if mode in G else (sig(r),sig(r)))+'\n')
