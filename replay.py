import re, subprocess, pathlib, os, concurrent.futures as cf, hashlib
P=pathlib.Path
dest=P('.check')
env=os.environ.copy()
env['LEAN_PATH']=str(dest.resolve())+os.pathsep+os.pathsep.join(p for p in env.get('LEAN_PATH','').split(os.pathsep) if p and P(p).resolve()!=P.cwd())
env['LEAN_NUM_THREADS']='1'
files=sorted(p for p in P.cwd().glob('*.lean') if p.stem != 'Checks' and 'Probe' not in p.stem)
def check(src):
    k=src.stem
    assert (dest/(k+'.olean')).stat().st_mtime>=src.stat().st_mtime
    log=(dest/(k+'.txt')).read_text().strip()
    assert not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|opaque)\b',src.read_text()),k
    names=[]
    for line in log.splitlines():
        m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
        assert m,line
        ax=set(m.group(2).split(", ")) if m.group(2) else set()
        assert ax<={'propext','Classical.choice','Quot.sound'},line
        names.append(m.group(1))
    r=subprocess.run(['leanchecker','-v',k],env=env,cwd=dest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    print(k, r.returncode, len(names),flush=True)
    assert r.returncode==0 and ('replaying '+k) in r.stdout,(k,r.stdout[:400])
    return k,hashlib.sha256(src.read_bytes()).hexdigest(),r.stdout.strip(),log,names
with cf.ThreadPoolExecutor(2) as pool:
    records=list(pool.map(check,files))
names=[x for r in records for x in r[4]]
allmods={s.stem:set(re.findall(r'^(?:public )?import (\w+)',s.read_text(),re.M))&{p.stem for p in files} for s in files}
heads=set(allmods)-set.union(*allmods.values())
print('Top level modules:',sorted(heads))
summary=f'{len(files)} modules. {len(names)} axiom reports. {len(set(names))} distinct declarations checked.'
print(summary)
out=[subprocess.check_output(['lean','--version'],text=True).strip(),'Mathlib v4.36.0',summary,'Replayed separately using leanchecker -v. Exit code 0 for each module.','Allowed logical dependencies: propext, Classical.choice, Quot.sound.','']
for k,sha,msg,log,nn in records:
    out.extend([k+'.lean  SHA256 '+sha,msg,log,''])
P('VERIFICATION.txt').write_text('\n'.join(out)+'\n')
