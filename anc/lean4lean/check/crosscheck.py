"""Verify membership, source association, and coverage using independent plain-text traces."""
import collections as c,hashlib,json,re,sys
from pathlib import Path
here=Path(__file__).resolve().parent.parent
logs=here/'logs'
anc=Path(sys.argv[1]).resolve()
if not __debug__: raise SystemExit('Run without -O. The checker requires assertions.')
def rows(f):
    return [line.split('\t') for line in f.read_text().splitlines()]
catalog=rows(here/'stage/closure.tsv')
assert len(catalog)==len({k for scope,t,m,k in catalog})==109565
assert c.Counter(scope for scope,t,m,k in catalog)=={'primary':109500,'paper':54,'review':11}
assert {k for scope,t,m,k in catalog if t=='axiom'}=={'Classical.choice','Quot.sound','propext'}
a=[(m,k) for scope,t,m,k in catalog if scope!='review']
assert len(set(m for m,k in a))==3275
assert len(set(m for _,_,m,_ in catalog))==3276
assert c.Counter(m for m,k in a)=={m:int(v) for m,v in rows(anc/'evidence/modules.tsv')}
modules={'.'.join(p.relative_to(anc/'src').with_suffix('').parts) for p in (anc/'src').rglob('*.lean')}
assert len(modules)==398
assert sorted((m,k) for m,k in a if m in modules)==sorted(map(tuple,rows(anc/'evidence/project.tsv')))
filt=['kummer','schanuel','monodrom','periodrelation','periodbounds']
assert sorted((m,k) for m,k in a if any(x in (m+'\t'+k).lower() for x in filt))==sorted(map(tuple,rows(anc/'evidence/special.tsv')))
print('Paper: 398 project modules, 109554 records, 3275 contributing modules, 13327 project records')
print('3 archived tables agree. With review: 109565 records, 3276 contributing modules')
print('Kinds:',dict(c.Counter(t for _,t,_,_ in catalog)))
def readlog(name):
    p=logs/(name+'.log.txt')
    return (p if p.exists() else logs/(name+'.log')).read_text(encoding='utf-8')
def exitstatus(name):
    return json.loads((logs/(name+'.json')).read_text())['exit']
roots=re.findall(r'^root (.+)$',readlog('extract'),re.M)
assert len(set(roots))==22 and roots[8:]==re.findall('^checked (.+)$',(anc/'evidence/kernel.log.txt').read_text(),re.M)
assert exitstatus('describe')==0
ax={name: set(a.replace('\n','').replace(' ','').split(',')) for name,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",readlog('describe'),re.S)}
assert set(ax)==set(roots)
allowed={'propext','Classical.choice','Quot.sound'}
assert ax['Paper.theoremOne']==allowed and all(x<=allowed for x in ax.values())
print('Per-target #print axioms: all 22 within the allowlist. All three used by',sum(s==allowed for s in ax.values()),'targets.')
assert 'SpectrumProof round trip OK: 109565 constant records, 0 imports, 0 extensions' in readlog('extract')
assert all(exitstatus(n)==0 for n in ['review','extract','mutate'])
if '--graph' in sys.argv: sys.exit(0)
def success(label,mod,targets):
    argv=json.loads((logs/(label+'.json')).read_text())['argv']
    assert argv==['lean4lean','--fresh','-v','--config:recDepth=2000000',mod], (label,argv)
    trace=readlog(label)
    assert exitstatus(label)==0 and trace.startswith(f'replaying {mod} with --fresh\n')
    assert not re.search(r'^PANIC|^uncaught exception|^error:|lean4lean found a problem',trace,re.M)
    declared=int(re.search(r'^checked (\d+) declarations\n?\Z',trace,re.M).group(1))
    added=re.findall(r'^adding (.+)$',trace,re.M)
    assert declared==len(added)
    names={s[len('thmDecl '):] for s in added if s.startswith('thmDecl ')}
    assert set(targets)<=names
    print(f'{mod}: {declared} successful addDecl calls, {len(targets)}/{len(targets)} target names present')
    return c.Counter(added)
assert exitstatus('lean-standard')==0 and readlog('lean-standard').endswith('OK\n')
assert re.findall(r'^checked (.+)$',readlog('lean-standard'),re.M)==roots[8:]
print('Lean standard kernel: 14 targets PASS')
fw=success('fresh','SpectrumProof',roots)
if (here/'targets.tsv').is_file():
    again=success('recheck','SpectrumProof',roots)
    assert again==fw
    def order(job):
        return [s for s in readlog(job).splitlines() if s.startswith('adding ')]
    assert order('fresh')==order('recheck')
    print('The two saved closure runs agree on all declaration additions in order.')
names={'definition':'defnDecl','theorem':'thmDecl','axiom':'axiomDecl','opaque':'opaqueDecl'}
direct=c.Counter(names[t]+' '+k for scope,t,m,k in catalog if t in names)
assert not(direct-fw)
other=fw-direct
assert all(s.startswith('inductDecl [') or s=='quotDecl' for s in other)
ind=[k for s in other if s.startswith('inductDecl [') for k in s[len('inductDecl ['):-1].split(', ')]
assert sorted(ind)==sorted(k for _,t,_,k in catalog if t=='inductive')
assert other['quotDecl']==4
print('Proof-specific replay: direct declaration names, inductive families and quotients accounted for.')
print('Constructors and recursors are regenerated and compared internally by Lean4Lean.')
if '--whole' in sys.argv:
    w=success('whole','Paper',roots[8:])
    expected=int(re.search(r'expected addDecl calls (\d+)',readlog('scopes')).group(1))
    assert w.total()==expected
    unused=sorted(x.split(' ',1)[1] for x in w if x.startswith('axiomDecl ') and x not in fw)
    print('Axioms in the broader import environment, absent from the proof graph:',unused)
    ad=c.Counter(names[t]+' '+k for scope,t,m,k in catalog if scope!='review' and t in names)
    assert not (ad-w)
    print('Full module trace agrees with the inventory and covers all direct theorem, definition, opaque and axiom names in the article subgraph.')
assert json.loads((logs/'control.json').read_text())['argv']==['lean4lean','--fresh','-v','--config:recDepth=2000000','WrongProof']
ctrl=readlog('control')
assert exitstatus('control')==1 and 'at Paper.theoremOne: (kernel) declaration type mismatch' in ctrl[-4000:] and 'True' in ctrl[-4000:] and 'Paper.TheoremOne' in ctrl[-4000:]
raw=(logs/'raw-control.txt').read_text()
assert raw.endswith('PASS\n') and 'declTypeMismatch' in raw and 'Inferred True. Expected Paper.TheoremOne.' in raw
print('Corrupted proof rejected at Paper.theoremOne with a declaration type mismatch.')
print('Direct check of the exception constructor and both types: PASS')
# Confirm all published line numbers in the saved transcripts. The order of independent
# declarations in new runs may vary, so new output trees are checked by names.
if (here/'targets.tsv').is_file() and '--whole' in sys.argv:
    target_rows=rows(here/'targets.tsv')[1:]
    assert len(target_rows)==22 and {r[1] for r in target_rows}==set(roots)
    for column,job in [(2,'fresh'),(3,'whole')]:
        by_line=readlog(job).splitlines()
        for row in target_rows:
            group,theorem=row[:2]
            assert group==('review' if theorem in roots[:8] else 'article')
            assert set(row[4].split(', '))==ax[theorem]
            if column==3 and group=='review':
                assert row[column]=='-'
            else:
                assert by_line[int(row[column])-1]=='adding thmDecl '+theorem
    print('Published target index: both line-number columns and 22 axiom lists agree.')
print('PASS')
