import concurrent.futures as cf, os, re, subprocess, pathlib, sys, time
P=pathlib.Path
dest=P('.check')
dest.mkdir(exist_ok=True)
env=os.environ.copy()
env['LEAN_PATH']=str(dest.resolve())+os.pathsep+os.pathsep.join(p for p in env.get('LEAN_PATH','').split(os.pathsep) if p and P(p).resolve()!=P.cwd())
env['LEAN_NUM_THREADS']='1'
files={p.stem:p for p in P.cwd().glob('*.lean') if p.stem != 'Checks' and 'Probe' not in p.stem}
deps={k:set(re.findall(r'^(?:public )?import (\w+)',p.read_text(),re.M))&files.keys() for k,p in files.items()}
def build(k):
    src=files[k]
    out=dest/(k+'.olean')
    log=dest/(k+'.txt')
    if out.exists() and log.exists() and 'error:' not in log.read_text() and out.stat().st_mtime>max([src.stat().st_mtime]+[(dest/(j+'.olean')).stat().st_mtime for j in deps[k]]): return
    r=subprocess.run(['lean','-o',str(out),src.name],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log.write_text(r.stdout)
    if r.returncode or re.search('sorryAx|ofReduce|error:',r.stdout):
        print('FAILED',k,r.returncode,r.stdout[:400],flush=True)
        sys.exit(1)
    print('OK',k,flush=True)
done=set()
with cf.ThreadPoolExecutor(2) as pool:
    while done!=files.keys():
        step=sorted(k for k in files.keys()-done if deps[k]<=done)
        assert step
        list(pool.map(build,step))
        done.update(step)
print('SUCCESS',len(done))

