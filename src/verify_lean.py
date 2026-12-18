#!/usr/bin/env python3
"""Rebuild the enclosed Lean sources with Lean and Mathlib 4.19.0.
Run in the source root or pass the full path to this script.
Use "lake env python3 /path/to/src/verify_lean.py" from Mathlib 4.19.0
or set LEAN_PATH to your prebuilt Mathlib and package directories.
"""
import os,sys,subprocess,tempfile,re
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent.parent
folder=root/'lean'
exclude={'PrimeTest','CheckProbe','Probe'}
sources={p.stem:p for p in sorted(folder.glob('*.lean')) if p.stem not in exclude}
version=subprocess.check_output(['lean','--version'],text=True).strip()
print(version,flush=True)
if 'version 4.19.0' not in version: sys.exit('Use Lean 4.19.0')
if not sources:sys.exit("Missing lean/*.lean")
with tempfile.TemporaryDirectory(prefix='sphere-') as temp:
    env=dict(os.environ)
    original=env.get('LEAN_PATH','').split(os.pathsep)
    env['LEAN_PATH']=os.pathsep.join([temp]+[str(Path(p).resolve()) for p in original if p])
    built=[]
    names=[]
    def command(args):
        p=subprocess.run(['lean','-s','65536']+args,cwd=folder,env=env,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode or 'declaration uses \'sorry\'' in p.stdout:
            print(p.stdout)
            sys.exit(f'FAIL {args[-1]}')
        return p.stdout
    def build(module):
        if module in built:return
        path=sources[module]
        data=path.read_text()
        for dep in re.findall(r'^import ([\w.]+)',data,re.M):
            if dep in sources:build(dep)
        ns=re.findall(r'^namespace ([\w.]+)',data,re.M)
        assert len(ns)==1,(path,ns)
        pub=re.findall(r'^theorem (\S+)',data,re.M)
        assert pub,(module,'no public theorems found')
        names.extend(ns[0]+'.'+u for u in pub)
        command(['-o',str(Path(temp)/(module+'.olean')),path.name])
        print("PASS",module,len(pub),sha256(path.read_bytes()).hexdigest(),flush=True)
        built.append(module)
    for module in sources:build(module)
    if '--replay' in sys.argv or '--l4l' in sys.argv:
        direct=set()
        for name,src in sources.items():
            direct.update(m for m in re.findall(r'^import ([\w.]+)',src.read_text(),re.M) if m not in sources)
        base=Path(temp)/'TwistBase.lean'
        base.write_text(''.join(f'import {m}\n' for m in sorted(direct)))
        command(['--root='+temp,'-o',str(base.with_suffix('.olean')),str(base)])
    check=Path(temp)/'Audit.lean'
    check.write_text(''.join(f'import {m}\n' for m in built)+
                     ''.join(f'#print axioms {t}\n' for t in names))
    output=command([str(check)])
    seen=set()
    for name in sorted(names):
        m=re.search("'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",output)
        if not m:
            print(output);sys.exit("No axiom report for "+name)
        axioms=set(m[1].replace('\n',' ').replace(' ','').split(',')) if m[1] else set()
        if not axioms.issubset({'propext','Classical.choice','Quot.sound'}):
            sys.exit(f'Unexpected axioms {name} {axioms}')
        seen|=axioms
        print(name,','.join(sorted(axioms)) or 'none')
    print("PASS",len(built),"modules",len(names),"public theorems. Axioms used:",sorted(seen))

    if '--replay' in sys.argv:
        print('Relative kernel replay against combined external imports',flush=True)
        print(command(['--run',str(root/'audit'/'ReplayModules.lean'),'TwistBase']+built),flush=True)
    if '--l4l' in sys.argv:
        checker=os.environ.get('L4L','lean4lean')
        print('Independent relative checker. Imports are trusted for each module.',flush=True)
        errors=[]
        for mod in built:
            a=subprocess.run([checker,mod],cwd=folder,env=env,text=True,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if a.returncode:
                print('Lean4Lean FAIL',mod,a.returncode,a.stdout[:2000],flush=True);errors.append(mod)
            else:
                print('Lean4Lean PASS',mod,flush=True)
        if errors:sys.exit('Independent replay failed on: '+','.join(errors))
        print('Independent relative replay passed',len(built),'modules.')

