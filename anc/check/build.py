# Article I. Build just the transitive import graph of Paper.
# Modified by ELEGANCE (final construction), 2026-12-27. Adjust concurrency using JOBS.
# ELEGANCE (sixth-stage construction). Adapted from the fifth-stage construction on 26 December 2026.
import os,sys,pathlib,re,time,subprocess,collections,concurrent.futures as cf
P=pathlib.Path
dirs=[P.cwd()]
mods={}
for root in dirs:
 for p in root.rglob('*.lean'):
  mods['.'.join(p.relative_to(root).with_suffix('').parts)]=root,p.relative_to(root)
deps={}
def visit(k):
 if k in deps:return
 root,f=mods[k]
 ds=set(re.findall(r"^(?:(?:meta|public|private|all) )*import (?:all )?([\w.']+)",(root/f).read_text(),re.M))
 deps[k]=ds&mods.keys()
 for d in deps[k]:visit(d)
goal = sys.argv[1] if len(sys.argv)>1 else "Paper"
visit(goal)
depth={}
def cost(k, n):
 if depth.get(k,0)>=n:return
 depth[k]=n
 for d in deps[k]:cost(d,n+1)
cost(goal,1)
print('tasks, longest chain',len(deps),max(depth.values()),flush=True)
def out(k):
 root,f=mods[k];return root/f.with_suffix('.olean')
def run(k):
 root,f=mods[k];p=out(k);r=time.time()
 if p.exists() and (root/f).stat().st_mtime_ns<=p.stat().st_mtime_ns and all(out(d).stat().st_mtime_ns<=p.stat().st_mtime_ns for d in deps[k]):return True,0,''
 opt=[] if ("." not in k or k in ['MuAdd.Dirichlet','Joint.Arctan']) else ['-DautoImplicit=false']
 q=subprocess.run(['lean','-j2','-s65536',*opt,'-o',f.with_suffix('.olean'),f],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (dirs[0]/'log'/k).write_text(q.stdout)
 return q.returncode==0,round(time.time()-r,1),q.stdout[:570]
todo=set(deps);jobs={};ok=set();fail=set();t=time.time()
limit = int(os.getenv("JOBS","3"))
if limit < 1: raise SystemExit("JOBS must be positive")
with cf.ThreadPoolExecutor(limit) as pool:
 while True:
  for k in sorted([k for k in todo if deps[k]<=ok],key=lambda k:(-depth[k],k))[:limit-len(jobs)]:
   jobs[pool.submit(run,k)]=k;todo.remove(k)
  if not jobs:break
  for j in cf.wait(jobs,return_when=cf.FIRST_COMPLETED).done:
   k=jobs.pop(j);st,tt,log=j.result();(ok if st else fail).add(k)
   if tt>0:print(round(time.time()-t,2),len(ok),k,tt,'' if st else 'FAIL '+log,flush=True)
print('success',len(ok),'pending',len(todo),'failed',sorted(fail))
sys.exit(int(bool(fail or todo)))
