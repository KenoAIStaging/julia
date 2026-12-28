#!/usr/bin/env python3
"""subcmp.py MASTER NEXT OUTDIR [--minutes M] [--jobs J] [--seed S] [--only known,saved,new,isect]
Compares `<:`, typeintersect and method lookup of two builds (trees with usr/bin/julia): is there a case in which MASTER is right within a second, and NEXT is wrong, slower than a second, or crashes?
  known   known.jl: regressions that were found before; NEXT has to give the expected answer unless MASTER doesn't, either
  saved   q/*.gz: 1.1 million queries that master 3d0b6f470e answered within a second, with its answers; only NEXT is asked
  new     random queries of all generators (gen.jl) with a new seed, for both builds
  isect   random pairs (genpairs.py) with a new seed: which closed types are in the intersections and which methods are found
known-losses.tsv lists cases in which NEXT is known to be worse, with the branch behind them: these are asked, too, but only counted. `isect` also recognizes the most frequent kind
in new pairs (kind.jl). So REGRESSIONS at the end has only new ones. A listed case that is right again is reported as repaired: then take it out of the file.
An answer can depend on what the process did before, so every difference is asked again in processes of their own; what is lost then is judged by brute force (judge.jl).
Results: OUTDIR/report.txt (also printed); nothing outside of OUTDIR is written."""
import sys,os,re,glob,gzip,time,subprocess,threading,collections,argparse,random
D=os.path.dirname(os.path.abspath(__file__)); ap=argparse.ArgumentParser(usage=__doc__)
ap.add_argument('master'); ap.add_argument('next'); ap.add_argument('out'); ap.add_argument('--minutes',type=float,default=10); ap.add_argument('--jobs',type=int,default=48); ap.add_argument('--seed',type=int,default=int(time.time())%10**6); ap.add_argument('--modes',default='circ,tuple,four,inner,va,vlen,tri,uni'); ap.add_argument('--only',default='known,saved,new,isect')
a=ap.parse_args(); O=os.path.abspath(a.out); os.makedirs(O,exist_ok=True); T0=time.time(); LIM=3; SLOW=1e6; STEP=a.only.split(',')
JL={'master':os.path.abspath(a.master)+'/usr/bin/julia','next':os.path.abspath(a.next)+'/usr/bin/julia'}
for j in JL.values(): assert os.path.exists(j),j
os.makedirs(O+'/depot',exist_ok=True); ENV=dict(os.environ,JULIA_DEPOT_PATH=O+'/depot:'); rep=open(O+'/report.txt','w')
KNOWN={'saved':{},'isect':{}}   # (file, number) or 'X\tY' -> branch
for l in open(D+'/known-losses.tsv'):
    t=l.rstrip('\n').split('\t')
    if l[0]!='#' and len(t)==4: KNOWN[t[0]][(t[2],int(t[3])) if t[0]=='saved' else t[2]+'\t'+t[3]]=t[1]
def say(*x): s=' '.join(map(str,x)); print(s,flush=True); rep.write(s+'\n'); rep.flush()
def command(b,*args): return ['bash','-c','ulimit -c 0; ulimit -v 40000000; exec nice -n 5 "$@"','-',JL[b],'--startup-file=no','--history-file=no','-t1','--gcthreads=1',*map(str,args)]
def jl(b,*args,timeout=1500,out=subprocess.DEVNULL):
    return subprocess.run(command(b,*args),cwd=D,env=ENV,stdout=out,stderr=subprocess.DEVNULL,timeout=timeout,text=True)
def parallel(f,L,jobs=None,until=None):
    L=list(L)[::-1]; lock=threading.Lock(); R=[]
    def w():
        while not (until and time.time()>until):
            with lock:
                if not L: return
                x=L.pop()
            try: r=f(x)
            except subprocess.TimeoutExpired: r=None
            with lock: R.append((x,r))
    t=[threading.Thread(target=w) for _ in range(jobs or a.jobs)]; [x.start() for x in t]; [x.join() for x in t]; return R
def resume(b,script,first,out,rest,until=None):
    """run a worker that writes numbered lines to `out`; if it dies or takes too long at one, mark that and go on behind it (H: time limit, D: died)"""
    fr=1; os.path.exists(out) and os.remove(out)
    while not (until and time.time()>until):
        q=subprocess.Popen(command(b,script,*first,fr,out,*rest),cwd=D,env=ENV,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL); c=None; t0=time.time()
        while c is None:   # a query can also hang in a way that the alarm of the worker doesn't end
            try: c=q.wait(2)
            except subprocess.TimeoutExpired:
                if time.time()-max(t0,os.path.getmtime(out) if os.path.exists(out) else 0)>90: q.kill(); q.wait(); c=-14
        t=open(out,errors='replace').read() if os.path.exists(out) else ''
        if t.endswith('end\n'): return
        n=re.findall(r'^(\d+)\t',t,re.M)
        if not n: open(out+'.failed','w').write(str(c)); return
        if not t.endswith('\n'): open(out,'a').write(('H' if c in(-14,142) else 'D')+'\t3e6\n')
        fr=int(n[-1])+1
def answers(p):
    d={}
    for l in open(p,errors='replace') if os.path.exists(p) else ():
        t=l.rstrip('\n').split('\t')
        if t[0].isdigit() and len(t)>=3: d[int(t[0])]=(t[1],float(t[2]))
    return d
def judge(ch,name,asked=()):
    """ch: [(dir,file,number)]: ask again alone, then judge"""
    def one(x):
        (d,f,n),b=x
        try: r=jl(b,'one.jl',d,f,n,timeout=20,out=subprocess.PIPE).stdout.split()
        except subprocess.TimeoutExpired: return 'H',2e7
        return (r[0],float(r[1])) if len(r)==2 else ('D',0.)
    R=dict(parallel(one,[(c,b) for c in ch for b in JL])); lost=[]; bad=[]; C=collections.Counter()
    late=lambda c: (c,'next') in R and R[c,'next'][0] in '01' and R[c,'next'][1]>max(SLOW,3*R.get((c,'master'),(0,3e6))[1])
    for _ in 0,1:   # the machine can be busy
        for x,r in parallel(one,[(c,'next') for c in ch if late(c)],8):
            if r and r[1]<R[x][1]: R[x]=r
    for c in ch:
        m,x=R.get((c,'master')),R.get((c,'next'))
        if not m or not x: continue
        if m[0] in('H','D','7','8') or m[1]>SLOW: C['master gives no answer within 1 s']+=1; continue
        if x[0] in('H','D','7','8') or x[1]>max(SLOW,3*m[1]): bad.append((c,m,x)); continue
        C[m[0]+'->'+x[0]]+=m[0]!=x[0]
        if m[0]=='1' and x[0]=='0': lost.append(c)
    say(f'  {len(ch)} asked again alone:',dict(C))
    J={}
    if lost:
        ps=[lost[k::a.jobs] for k in range(a.jobs) if lost[k::a.jobs]]
        def go(k):
            p=f'{O}/{name}.judge{k}'; open(p,'w').writelines(' '.join(map(str,c))+'\n' for c in ps[k]); resume_judge(p)
        def resume_judge(p):
            o=p+'.out'; fr=1; os.path.exists(o) and os.remove(o); n=sum(1 for _ in open(p))
            while fr<=n:
                try: jl('next','judge.jl',p,fr,o,30)
                except subprocess.TimeoutExpired: pass
                t=open(o).read() if os.path.exists(o) else ''
                if t.endswith('end\n'): break
                if not t.endswith('\n'): open(o,'a').write('?\n')
                fr=max(fr+1,open(o).read().count('\n')+1)
        parallel(go,range(len(ps)))
        for p in glob.glob(f'{O}/{name}.judge*.out'):
            for l in open(p):
                t=l.rstrip('\n').split('\t')
                if len(t)>1: J[tuple(t[0].split())]=t[1:]
    j=collections.Counter((J.get(tuple(map(str,c))) or ['?'])[0][:1] for c in lost)
    say(f'  true on master, false in next: {len(lost)}; by brute force, master was right in {j["T"]}, wrong in {j["F"]}, unknown {len(lost)-j["T"]-j["F"]}')
    for c in lost:
        r=J.get(tuple(map(str,c))) or ['?']
        if r[0]!='F': say('  LOST',*c,r[0],' <: '.join(r[-2:])[:600])
    old={c:KNOWN['saved'][c[1:]] for c,_,_ in bad if name=='saved' and c[1:] in KNOWN['saved']}
    if name=='saved': say(f"  known-losses.tsv has {len(KNOWN['saved'])}: {len(old)} still slow or wrong"+''.join(f'\n  REPAIRED {k}' for k in KNOWN['saved'] if any(c[1:]==k for c in asked) and k not in {c[1:] for c in old}))
    bad=[b for b in bad if b[0] not in old]
    for c,m,x in sorted(bad,key=lambda b:b[1][1]): say('  '+({'H':'STOPPED after 20 s','D':'DIED','7':'STACK OVERFLOW','8':'ERROR'}.get(x[0]) or f'SLOW {x[1]/1e6:.1f} s')+f' (master: {m[0]} in {m[1]/1e3:.1f} ms)',*c)
    return len(bad)+sum((J.get(tuple(map(str,c))) or ['?'])[0]!='F' for c in lost)
def known():
    n=jl('next','known.jl',out=subprocess.PIPE).stdout.split(); R=dict(parallel(lambda x: (lambda s:s.split(None,1)[1] if ' ' in s else 'stopped or died')(run_known(*x)),[(q,b) for q in n for b in JL])); k=0
    for q in n:
        m,x=R[q,'master'],R[q,'next']
        if not x.startswith('ok'): k+=m.startswith('ok'); say(f'  {q}: {x}'+('' if m.startswith('ok') else f' (master: {m})'))
    say(f'known regressions: {len(n)} cases, {k} wrong only in next'); return k
def run_known(q,b):
    try: r=jl(b,'known.jl',q,timeout=20,out=subprocess.PIPE).stdout.strip().split('\n')[-1]
    except subprocess.TimeoutExpired: r=''
    return r
def compare(files,A,Bpat,name):
    n=0; ch=[]; C=collections.Counter()
    for d,f in files:
        x=A(d,f); y=answers(Bpat%f)
        for i,(r,t) in y.items():
            m=x.get(i)
            if m is None or m[0] in 'HD78' or m[1]>SLOW: continue
            n+=1
            if m[0]!=r or t>SLOW: C[m[0]+'->'+(r if m[0]!=r else 'slow')]+=1; ch.append((d,f,i))
    say(f'{name}: {n} queries that master answers within 1 s; different or slow: {dict(C)}'); return ch
def saved():
    d=O+'/saved'; os.makedirs(d,exist_ok=True); fs=sorted(glob.glob(D+'/q/*.gz')); random.Random(a.seed).shuffle(fs)   # in random order, if the time is short
    def go(p):
        f=os.path.basename(p)[:-3]; M=O+'/saved/'+f+'.master'
        with gzip.open(p,'rt') as z, open(d+'/'+f,'w') as q, open(M,'w') as m:
            for i,l in enumerate(z,1): t=l.rstrip('\n').split('\t'); q.write('\t'.join(t[2:])+'\n'); m.write(f'{i}\t{t[0]}\t{t[1]}\n')
        resume('next','ask.jl',(d,f),f'{d}/{f}.next',(LIM,),until=T0+a.minutes*60*.45)
    parallel(go,fs,until=T0+a.minutes*60*.45); files=[(d,os.path.basename(p)[:-3]) for p in fs if os.path.exists(f'{d}/{os.path.basename(p)[:-3]}.next')]
    ch=compare(files,lambda d,f:answers(f'{d}/{f}.master'),d+'/%s.next','saved'); return judge(ch,'saved',[(d,f,n) for f,n in KNOWN['saved'] if (d,f) in files])
def new():
    d=O+'/new'; os.makedirs(d,exist_ok=True); end=time.time()+a.minutes*60*.2; K=['ga','gb','gc','circ','deep1','deep2','deep3','deep4']
    def go(x):
        k,s=x; f=f'{k}.{s}'; jl('next','gen.jl',k,s,1000,f'{d}/{f}')
        if os.path.exists(f'{d}/{f}'): resume('master','ask.jl',(d,f),f'{d}/{f}.master',(1,),until=end); resume('next','ask.jl',(d,f),f'{d}/{f}.next',(LIM,),until=end+20)
        return f
    R=parallel(go,[(k,a.seed*1000+s) for s in range(1000) for k in K],until=end)
    return judge(compare([(d,f) for _,f in R if f],lambda d,f:answers(f'{d}/{f}.master'),d+'/%s.next',f'new (seed {a.seed})'),'new')
def rows(p):
    d={}
    for l in open(p,errors='replace') if os.path.exists(p) else ():
        t=l.rstrip('\n').split('\t')
        if t[0].isdigit(): d[int(t[0])]=t[1:]
    return d
def isect():
    d=O+'/isect'; os.makedirs(d,exist_ok=True); end=time.time()+a.minutes*60*.2; C=collections.Counter(); again=[]; out=[]; bad=[]
    def go(x):
        m,s=x; f=f'{d}/{m}.{s}'; subprocess.run([sys.executable,D+'/genpairs.py',m,str(s),'400',f],check=True)
        for b in JL: resume(b,'isect.jl',(f,),f'{f}.{b}',(LIM,),until=end+20)
        return f
    def listed(k):   # the known ones, 10 in a file
        f=f'{d}/known.{k}'; open(f,'w').writelines(l+'\n' for l in list(KNOWN['isect'])[k*10:k*10+10])
        for b in JL: resume(b,'isect.jl',(f,),f'{f}.{b}',(LIM,))
        return f
    R=parallel(listed,range((len(KNOWN['isect'])+9)//10))+parallel(go,[(m,a.seed*1000+s) for s in range(1000) for m in dict.fromkeys(a.modes.split(','))],until=end)
    for _,f in R:
        if not f: continue
        L=open(f).read().split('\n'); A,B=rows(f+'.master'),rows(f+'.next')
        for i in A.keys()&B.keys():
            x,y=A[i] or [''],B[i] or ['']; C['pairs']+=1
            if x[0] in 'HD' or len(x)<7 or 'StackOverflowError' in x[:5] or float(x[5])>SLOW: C['no answer from master']+=1; continue
            if y[0] in 'HD' or len(y)<7 or 'StackOverflowError' in y[:5] or float(y[5])>SLOW: again.append((L[i-1],None)); continue
            if x[:5]!=y[:5]: again.append((L[i-1],sorted(set(x[7:]+y[7:])))); C['different results']+=1
    for p in glob.glob(d+'/again*'): os.remove(p)
    def ask(x):   # some pairs (k,(l,w)) in one process
        n,ks,b=x; p=f'{d}/again{n}.{b}'; open(p+'.q','w').writelines(again[k][0]+'\n' for k in ks); open(p+'.w','w').writelines(f'{i}\t'+'\t'.join(again[k][1] or [])+'\n' for i,k in enumerate(ks,1))
        resume(b,'isect.jl',(p+'.q',),p,(20,p+'.w')); r=rows(p); return {k:r.get(i) for i,k in enumerate(ks,1)}
    def ask_all(L):
        T={}
        for (n,ks,b),r in parallel(ask,[x for x in L]): T.update({(k,b):v for k,v in (r or {}).items()})
        return T
    many=[k for k in range(len(again)) if again[k][1] is not None]; few=[k for k in range(len(again)) if again[k][1] is None]; c=max(1,min(60,len(many)//a.jobs+1))
    R=ask_all([(f's{k}',[k],b) for k in few for b in JL]+[(f'm{n}',many[n:n+c],b) for n in range(0,len(many),c) for b in JL]); won=0
    for k,(l,w) in enumerate(again):
        m,x=R.get((k,'master')),R.get((k,'next'))
        if not m or len(m)<7 or 'StackOverflowError' in m[:5] or float(m[5])>SLOW: continue
        if not x or len(x)<7 or 'StackOverflowError' in x[:5] or float(x[5])>SLOW: bad.append(('STOPPED or died' if not x or len(x)<7 else 'STACK OVERFLOW' if 'StackOverflowError' in x[:5] else f'SLOW {float(x[5])/1e6:.1f} s',l)); continue
        P,Q=(dict(s.rsplit('|',1) for s in r[7:]) for r in(m,x)); lost=[]; both=[s for s in P if P[s][:2]=='11' and Q.get(s,'')[:2]=='11']; g=0; got=[]
        for s in P:
            if P[s][:2]=='11' and s in Q and Q[s][:2]!='11': C['closed types that are below both only on master (often it is wrong)']+=1
        for s in both:
            for j,n in((2,'X∩Y'),(3,'Y∩X')):
                if P[s][j]=='1' and Q[s][j]=='0': lost.append(n+' lacks '+s)
                if P[s][j]=='0' and Q[s][j]=='1': g+=1; got.append(n)
        if both:   # so both methods apply to some call
            for j,n in((3,'lookup of X'),(4,'lookup of Y')):
                if '1' in m[j] and '1' not in x[j]: lost.append(n+' misses the method')
                g+='1' in x[j] and '1' not in m[j]
        won+=g>0
        if lost and got: lost[2:]=['but new in '+' and '.join(sorted(set(got)))]   # often only the direction that finds it has changed
        if lost: out.append((len(l),l,lost))
    now={o[1] for o in out}|{l for _,l in bad}; K=KNOWN['isect']; old=[l for l in K if l in now]; new=sorted(o for o in out if o[1] not in K); bad=[b for b in bad if b[1] not in K]
    kind=set()   # new pairs of the most frequent kind
    if new:
        f=d+'/kind'; open(f,'w').writelines(o[1]+'\n' for o in new); resume('next','kind.jl',(f,),f+'.next',(20,)); r=rows(f+'.next')
        for i,(_,l,x) in enumerate(new,1):
            v=r.get(i,['0'])[0]; v=int(v) if v.isdigit() else 0
            if all('misses the method' in w and v&(1 if 'of X' in w else 2) for w in x if not w.startswith('but')): kind.add(l)
        new=[o for o in new if o[1] not in kind]
    say(f'isect (seed {a.seed}): {dict(C)}; pairs that got better: {won}; with a loss: {len(new)} new, {len(kind)} new ones of the kind of subtype-chained-lower-bound; stopped, crashed or slow only in next: {len(bad)}')
    say(f'  known-losses.tsv has {len(K)}: {len(old)} still worse than master'+''.join('\n  REPAIRED ('+K[l]+') '+l.replace('\t','   and   ') for l in K if l not in now))
    for _,l,x in new[:40]: say('  LOST',l.replace('\t','   and   '),'\n      ','; '.join(x[:3]))
    for l in sorted(kind,key=len)[:40]: say('  known kind',l.replace('\t','   and   '))
    for w,l in bad[:15]: say('  '+w,l.replace('\t','   and   '))
    return len(new)+len(bad)
say(f'master {JL["master"]}\nnext   {JL["next"]}'); tot={}
for s in ('known','saved','new','isect'):
    if s in STEP: tot[s]=globals()[s](); say(f'  [{time.time()-T0:.0f} s]')
say('REGRESSIONS (new ones):',', '.join(f'{k} {v}' for k,v in tot.items()))
sys.exit(any(tot.values()))
