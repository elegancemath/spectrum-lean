"""Check the recorded evidence and its links to the source tree. Standard library only."""
import csv, hashlib, pathlib, re, sys, subprocess
P=pathlib.Path
root=P(__file__).resolve().parent.parent
ev=root/'evidence'
src=root/'src'
def check(x,why):
    if not x: raise SystemExit("Check failed: "+str(why))
def rows(path):
    return list(csv.reader(path.open(encoding='utf-8'),delimiter='\t'))
def distinct(path):
    a=rows(path)
    check(len(a)==len(set(tuple(r) for r in a)), path)
    return a
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def lines(path):
    return path.read_text(encoding='utf-8').splitlines()
sources=distinct(root/'origin/sources.tsv')[1:]
check(len(sources)==398,'source count')
check({f for f,*_ in sources}=={p.relative_to(src).as_posix() for p in src.rglob('*.lean')},'source inventory')
for f,o,v,b in sources:
    check(digest(src/f)==b, f)
    check(not re.search(r'(?m)^\s*(axiom|sorry|admit|native_decide)\b',(src/f).read_text()),f)
for simple in ['Printed','Challenge','Timeline']:
    imp=re.findall(r"^(?:(?:meta|public|private|all) )*import (?:all )?([\w.']+)",(src/(simple+'.lean')).read_text(),re.M)
    check(imp and all(m.startswith("Mathlib.") for m in imp),simple)
check(subprocess.check_output([sys.executable,'-ISB',str(root/'check/calibrate.py')])==(ev/'indices.tsv').read_bytes(),'indices')
ks=lines(ev/'kernel.log.txt')
check(ks[-1]=='OK','replay')
check('target Paper.theoremOne : Paper.TheoremOne' in ks,'main type')
check({s[6:] for s in ks if s.startswith('axiom ')}=={'propext','Classical.choice','Quot.sound'},'axioms')
targets=[l.split()[-1] for l in ks if l.startswith('checked ')]
check(len(set(targets))==len(targets)==14,'roots')
check({'Paper.theoremOne','Paper.main','Paper.obstruction','Paper.positivePower','Paper.timeline','Paper.seven','Compact29.checked','ELEGANCEMu.verified'}<=set(targets),'targets')
mods=dict(distinct(ev/'modules.tsv'))
n=sum(int(v) for v in mods.values())
check('modules '+str(len(mods)) in ks and 'declarations '+str(n) in ks,'module sizes')
local={f[:-5].replace('/','.') for f,*_ in sources}
project=set(tuple(r) for r in distinct(ev/'project.tsv'))
names={z[1] for z in project}
check(set(targets)<=names,'missing target in project')
check(len(project)==sum(int(v) for m,v in mods.items() if m in local),'project sizes')
check(all(m in local for m,_ in project),'unknown local module')
special=distinct(ev/'special.tsv')
check(all(m in {'Mathlib.Topology.Homotopy.Lifting','Mathlib.FieldTheory.KummerPolynomial'} for m,_ in special),'review keyword matches')
cross=distinct(root/'check/crosswalk.tsv')[1:]
for k,sec,label,m,name in cross:
    check((m,name) in project,(k,m,name))
r=lines(ev/'routes.log.txt')
check(r[-1]=='OK','route check')
routes=distinct(ev/'routes.tsv')[1:]
route_map={name:tag for tag,m,name in routes}
check(all((m,z) in project for tag,m,z in routes),'route outside the main replay')
check(route_map.get('Paper.theoremOne')=='primary' and route_map.get('Paper.main')=='exact','root tags')
check(route_map.get('Compact29.checked')=='primary' and route_map.get('ELEGANCEMu.verified')=='primary','compact branch')
check(not any(m in {'Finite25.Certificate','Finite25.Result','Compact29'} and tag!='primary' for tag,m,z in routes),'second derivation dependencies')
check(any(name.endswith('Review.viaExact') and tag=='exact' for tag,m,name in routes),'second derivation')
lean=(src/'Printed.lean').read_text()
check('2^(3*2^38*10^2782 : ℕ)' in lean and 'q : ℕ, Q ≤ q → ∀ p : ℤ' in lean and 'Irrational x' in lean,'printed statement')
check('Real.exp 1 + Real.pi' in lean and 'Nat.Coprime p.natAbs q' in lean,'number and convention')
print("Source files",len(sources))
print("Recorded kernel replay",n,"declarations in",len(mods),"modules and",len(targets),"roots")
print("Crosswalk",len({z[0] for z in cross}),"steps,",len({z[-1] for z in cross}),"distinct declarations")


ledger=distinct(ev/'build.tsv')[1:]
check({record[1] for record in ledger}==local and len(ledger)==398,'build ledger')
check(all(r[3]=='OK' and int(r[0])==i for i,r in enumerate(ledger,1)),'build statuses')
check(n==109554 and len(mods)==3275 and len(project)==13327,'article totals')
check(len(cross)==328 and len({z[-1] for z in cross})==295,'crosswalk cardinality')
check(len(lines(root/'origin/mathlib.sha256'))==len([m for m in mods if m.startswith("Mathlib.")])==2739,'library pins')
check('common 109457' in r and 'primary 109500' in r and 'exact 109481' in r,'two closing paths')
check('Paper.theoremOne : Paper.TheoremOne' in (ev/'paper.txt').read_text(),'elaborated declaration')
check('sorryAx' not in (ev/'paper.txt').read_text(),'axioms in summary')
# Review interfaces, frozen numeric labels, and the supplied reproduction.
ret=ev/'reproduction'
interfaces=distinct(root/'check/interfaces.tsv')[1:]
check(len(interfaces)==98,'interface count')
check({r[0] for r in interfaces}=={'3','4','8'},'interface sections')
for sec,step,f,num,decl in interfaces:
    check((f[:-5].replace('/','.'),decl) in project,decl)
    check(1<=int(num)<=len(lines(src/f)),f)
    check(decl.split('.')[-1] in lines(src/f)[int(num)-1],(f,num,decl))
check('Proposition 7.' not in (root/'check/crosswalk.tsv').read_text(),'numbering')
labels=distinct(root/'origin/stages.tsv')[1:]
indices=distinct(ev/'indices.tsv')
check([row[0] for row in labels]==list('1234567'),'stage numbering')
check([row[2] for row in labels]==[row[0] for row in indices],'stage alignment')
refs=distinct(root/'origin/references.tsv')[1:]
check(len(refs)==len(set(r[1] for r in refs))==30,'distinct URLs')
check(len(set(r[0] for r in refs))==15,'bibliography count')
check({t[1] for t in refs if t[0]=='L4L'}=={'https://arxiv.org/abs/2403.14064','https://github.com/digama0/lean4lean/commit/0985461090fdbfc0d69aaf3454bbf9fc25679431'},'checker references')
for k,url,target,method,obj in refs:
    check(url.startswith('https://') and '/main/' not in url and target and method,url)
    if url.startswith('https://github.com/'):
        check(re.fullmatch('[a-f0-9]{40}',obj) and re.search(r'/(?:blob|commit)/[a-f0-9]{40}(?:/|$)',url),url)
for f in ['kernel.log.txt','routes.log.txt','lean-version.txt']:
    check((ev/f).read_bytes()==(ret/f).read_bytes(),'saved second run '+f)
matched=lines(ret/'matched.sha256')
check(len(matched)==5 and {l.split()[1] for l in matched}=={'project.tsv','modules.tsv','routes.tsv','special.tsv','paper.txt'},'reproduction list')
for record in matched:
    h,filename=record.split()
    check(digest(ev/filename)==h,'independent comparison '+filename)
check('success 398 pending 0 failed []' in lines(ret/'cold_build.log.txt') and lines(ret/'cold_build.log.txt')[-1]=='Full Lean build, kernel replay and dependency checks OK','independent build transcript')
check(lines(ret/'independent_statement.log.txt')[0]=="'IndependentStatement.exactStatement' depends on axioms: [propext, Classical.choice, Quot.sound]",'independent statement log')
base={f:(o,z) for f,o,v,z in sources if o!='-'}
audit=distinct(ret/'upstream_audit.tsv')
check(len(audit)==len(base)==322 and {r[0] for r in audit}==set(base),'upstream file list')
for f,match,kind,h in audit:
    check(match=='MATCH' and h==base[f][0] and kind==('UNCHANGED' if h==base[f][1] else 'ADAPTED'),f)
print('Interface references',len(interfaces),'| bibliography targets',len(refs),'| matched external tables and contract',len(matched))
print("Integrity checks passed. This quick mode does not run Lean.")
