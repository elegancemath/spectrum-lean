"""Time one command and save the complete exit status separately from stdout/stderr."""
import sys,os,datetime,subprocess,time,json,resource,pathlib
out,cmd=pathlib.Path(sys.argv[1]),sys.argv[2:]
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
start=time.monotonic()
info=dict(start_utc=now(),argv=[os.path.basename(cmd[0])]+cmd[1:])
with open(str(out)+'.log','wb') as f:
    proc=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
info.update(finish_utc=now(),seconds=round(time.monotonic()-start,3),exit=proc.returncode,linux_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
pathlib.Path(str(out)+'.json').write_text(json.dumps(info,indent=2)+'\n')
print(info,flush=True)
sys.exit(proc.returncode if proc.returncode >=0 else 128-proc.returncode)
