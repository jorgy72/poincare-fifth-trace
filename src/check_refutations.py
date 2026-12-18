#!/usr/bin/env python3
"""Four negative controls for Note 41. Builds only the three twist modules.
From a Mathlib v4.19.0 checkout run lake env python3 /.../src/check_refutations.py
Optional --built uses the existing Lean search path for those modules.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os, subprocess, sys

root=Path(__file__).resolve().parents[1]
def run(args,env):
    result=subprocess.run(['lean','-s','65536']+args,cwd=root/'lean',env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    return result.returncode,result.stdout
cases=[('trace5 (D 5) 2',56,55),('trace1 (D 3) 1',6,8),('states I 1',74,73),('trace5 I 1',30,29)]
with TemporaryDirectory() as tmp:
    env=dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join([tmp]+[str(Path(v).resolve()) for v in env.get('LEAN_PATH','').split(os.pathsep) if v])
    if '--built' not in sys.argv:
        for m in ['TwistRatios','TwistDecoder','TwistFirst']:
            code,out=run(['-o',str(Path(tmp)/(m+'.olean')),m+'.lean'],env)
            if code:sys.exit(out)
    test=Path(tmp)/'Control.lean'
    for flip in [False,True]:
        test.write_text('import TwistFirst\nopen Sphere.Twist Sphere.Twist.Shape\n'+''.join(
        f'example : {e} = {b if flip else a} := by decide +kernel\n' for e,a,b in cases))
        code,out=run([str(test)],env)
        if not flip:
            if code:sys.exit(out)
            print('PASS accepted all four correct test statements')
        else:
            # Demand one actual decision error per mutation, not a missing import.
            if not code or out.count('error:')!=len(cases) or out.count('decide')<len(cases):sys.exit(out or 'unexpected acceptance')
            for e,a,b in cases:print(f'PASS rejected false {e} = {b}, accepted {a}')
            print('First diagnostic:',out.split('error:',1)[1].splitlines()[0].strip())
