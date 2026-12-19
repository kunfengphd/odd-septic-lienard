"""Verify a completed check_remaining.py build, replay the supplementary
modules in the kernel, and load every project root in one Lean environment.

Supply --base and --out as for check_remaining.py. The --out directory
contains only the supplementary build and the audits generated here.
"""
import argparse,csv,os,sys,subprocess,json,collections,re,hashlib
from pathlib import Path
from check_remaining import execute,digest,ensure,put,printed_names

def writecsv(path,header,rows):
    with path.open('w',encoding='utf8',newline='') as fh:
        w=csv.writer(fh,lineterminator='\n')
        w.writerow(header)
        w.writerows(rows)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source',type=Path,default=Path(__file__).resolve().parent)
    ap.add_argument('--base',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--inventory-only',action='store_true',help='Collect axioms and inspect all roots, using the existing replay log.')
    a=ap.parse_args()
    src,base,out=a.source.resolve(),a.base.resolve(),a.out.resolve()
    ensure(len({src,base,out})==3,'Use different output directories.')
    sys.path.insert(0,str(src))
    import check_frontier as cf
    ensure(cf.HERE==src,'Wrong source directory')
    cf.verify_manifest()
    audit=src.parent/'audit'
    cfg=json.loads((audit/'frontier.json').read_text('utf8'))
    roots=cfg['roots']
    added=['Septic','T35Audit','T35BridgeAudit','T35ExtensionAudit','T35OddAudit','T3Audit']
    main=cf.plan(roots)
    extra=[m for m in cf.plan(added) if m not in main]
    allmods=main+extra
    ensure(len(main)==471 and len(extra)==45 and len(set(allmods))==516,'Wrong module counts')
    ensure(set(allmods)=={p.stem for p in src.glob('*.lean')},'Incomplete project')
    ensure(set(allmods)==set(cf.plan(roots+added)),'Incomplete root set')
    packages=[]
    for p in os.environ.get('LEAN_PATH','').split(os.pathsep):
        if not p:continue
        d=Path(p).resolve()
        if d==src or not d.is_dir():continue
        ensure(not {p.stem.casefold() for p in d.glob('*.olean')}&{m.casefold() for m in allmods},'Shadowed module')
        packages.append(d)
    env=os.environ.copy()
    env['ELAN_TOOLCHAIN']=(src/'lean-toolchain').read_text('utf8').strip()
    env['LEAN_PATH']=os.pathsep.join(map(str,[out,base]+packages))
    version=subprocess.check_output(['lean','--version'],cwd=out,env=env).decode('utf8')
    def work(m):return out if m in extra else base
    def imports(m):return cf.old.imports(cf.old.text(m))
    states={}
    build=[]
    artifacts=[]
    for w,names in ((base,main),(out,extra)):
        state=json.loads((w/'state.json').read_text('utf8'))
        ensure(set(state)==set(names)=={p.stem for p in w.glob('*.olean')},'Unexpected objects')
        for m in names:
            s=digest(src/(m+'.lean'))
            ensure(s==digest(w/(m+'.lean')),'Source differs: '+m)
            ensure(all(c not in allmods or c in states for c in imports(m)),'Invalid import order: '+m)
            signature=hashlib.sha256((version+s+''.join(states[c][0] for c in imports(m) if c in states)).encode()).hexdigest()
            obj=digest(w/(m+'.olean'))
            log=digest(w/(m+'.log'))
            ensure(state[m]==[signature,obj,log],'Invalid build record: '+m)
            states[m]=state[m]
            if w==out:build.append([len(build)+1,m,'supplement',s,obj,log,signature])
            split=bool(re.search(r'^module\s*$',cf.old.text(m),re.M))
            for ext in ('.olean','.olean.server','.olean.private','.ir','.ir.sig'):
                f=w/(m+ext)
                if ext in ('.olean.server','.olean.private'):
                    ensure(f.is_file()==split,'Unexpected or missing olean sidecar: '+m+ext)
                if f.is_file():artifacts.append([m,f.name,f.stat().st_size,digest(f)])
    writecsv(out/'supplement-build.csv',['order','module','replay_group','source_sha256','olean_sha256','build_log_sha256','input_signature'],build)
    writecsv(out/'all-objects.csv',['module','file','bytes','sha256'],artifacts)
    rows=(out/'supplement-build.log').read_text('utf8').splitlines()
    ensure([r.split()[-1] for r in rows if ' built ' in r]==extra,'Build order/log mismatch')
    print('Verified input signatures and build hashes:',len(states),'modules.',flush=True)

    direct=sorted({c for m in extra for c in imports(m) if c not in extra})
    ensure(not set(cf.plan(direct))&set(extra),'Replay imports a supplementary module.')
    plan=out/'supplement.plan'
    plantext='\n'.join(direct+['+'+m for m in extra])+'\n'
    log=out/'supplement.log'
    if not a.inventory_only:
        put(plan,plantext)
        print('Kernel replay of',len(extra),'modules.',flush=True)
        result=execute(['lean','-j1','-s65536','--run',str(audit/'ReplayExpansion.lean'),str(plan)],out,env)
        log.write_bytes(result.stdout)
        ensure(result.returncode==0,result.stdout.decode('utf8','replace')[-2000:])
    ensure(plan.read_text('utf8')==plantext,'Unexpected replay plan')
    output=log.read_text('utf8')
    matched=re.findall(r'^kernel replay (\S+) (\d+)$',output,re.M)
    ensure([m for m,n in matched]==extra,'Missing or reordered replay records')
    count=sum(int(n) for _,n in matched)
    ensure(output.splitlines()[-1]==f'done {len(extra)} modules, {count} entries','Incorrect replay count')
    print('Replayed:',len(extra),'modules,',count,'entries.',flush=True)

    def scan(mods):
        result={}
        checked=0
        for m in mods:
            ns=printed_names(cf,m)
            if not ns:continue
            checked+=len(ns)
            rows=cf.validate((work(m)/(m+'.log')).read_text('utf8'),ns)
            for name,ax in rows:
                deps=tuple(sorted(d.strip() for d in ax.split(',') if d.strip()))
                if name in result:ensure(result[name][0]==deps,'Inconsistent axiom dependencies: '+name)
                result.setdefault(name,(deps,[]))[1].append(m)
        return result,checked
    ax,checks=scan(extra)
    old,nold=scan(main)
    core,ncore=scan(roots)
    public=[name for m in extra for name in cf.old.inventory(m)]
    ensure(len(public)==len(set(public)) and set(public)<=set(ax),'Missing named supplementary theorem')
    theorem_sources=[(m,name) for m in allmods for name in cf.old.inventory(m)]
    source_names={n for _,n in theorem_sources}
    ensure(len(theorem_sources)==len(source_names),'Duplicate public theorem names')
    ensure(source_names<=set(ax)|set(old),'Missing named project theorem')
    writecsv(out/'supplement-axioms.csv',['declaration','axioms','audit_modules'],
             [[key,', '.join(v[0]),', '.join(v[1])] for key,v in sorted(ax.items())])
    writecsv(out/'all-axioms.csv',['declaration','axioms','audit_modules'],
             [[key,', '.join((ax.get(key) or old[key])[0]),
               ', '.join(old.get(key,((),[]))[1]+ax.get(key,((),[]))[1])] for key in sorted(set(old)|set(ax))])
    print('Checks:',checks,'Distinct:',len(ax),'Public supplementary theorem names:',len(public),flush=True)
    lines=['import '+m for m in roots+added]
    lines+=['import Lean.Util.CollectAxioms','import Lean.Elab.BuiltinCommand','',
            '/-! Confirm that all project modules load together and inventory the',
            'axioms of every declaration in the imported project module data. -/','']
    lean='\n'.join(lines)+r'''
open Lean
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let expected := "ALLNAMES".splitOn " "
  for s in expected do
    let some i := env.getModuleIdx? s.toName | throwError "Missing module {s}"
    let ds := env.header.moduleData[i.toNat]!
    IO.println s!"module {s} {ds.constants.size}"
    for ci in ds.constants do
      if let .axiomInfo .. := ci then throwError "New axiom {ci.name}"
      unless env.contains ci.name do throwError "Missing declaration {ci.name}"
      let kind := match ci with
        | .thmInfo .. => "theorem"
        | .opaqueInfo .. => "opaque"
        | .inductInfo .. => "inductive"
        | .ctorInfo .. => "constructor"
        | .recInfo .. => "recursor"
        | .defnInfo .. => "definition"
        | _ => "other"
      let safety := if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial" else "safe"
      let deps ← collectAxioms ci.name
      let list := String.intercalate "," (deps.toList.map toString)
      IO.println s!"constant\t{s}\t{kind}\t{ci.name}\t{list}\t{safety}"
  IO.println s!"all {expected.length} modules loaded"
'''.replace('ALLNAMES',' '.join(allmods))
    put(out/'SupplementAll.lean',lean)
    print('Loading 516 modules together.',flush=True)
    result=execute(['lean','-j1','-s65536','SupplementAll.lean'],out,env)
    (out/'SupplementAll.log').write_bytes(result.stdout)
    output=result.stdout.decode('utf8','replace').replace('\r\n','\n')
    ensure(result.returncode==0 and not re.search('warning:|error:|sorryAx',output),output[:800]+'\n'+output[-1100:])
    checked=re.findall(r'^module (\S+) (\d+)$',output,re.M)
    ensure([m for m,n in checked]==allmods and 'all 516 modules loaded' in output,'Partial import')
    records=[]
    tally=collections.Counter()
    for line in output.splitlines():
        if not line.startswith('constant\t'):continue
        _,m,kind,n,raw,safety=line.split('\t')
        dep=sorted(t for t in raw.split(',') if t)
        ensure(set(dep)<=cf.old.ALLOWED,(m,n,dep))
        for inventory in (ax,old):
            if n in inventory:ensure(tuple(dep)==inventory[n][0],('Axiom mismatch',n,dep,inventory[n]))
        if kind=='theorem':ensure(safety=='safe','Unsafe or partial theorem: '+n)
        records.append([m,kind,n,', '.join(dep),safety])
        tally[m]+=1
    ensure(all(tally[m]==int(k) for m,k in checked),'Constant list incomplete')
    ensure(all(tally[m]==int(k) for m,k in matched),'Replay and joint import disagree')
    known={r[2] for r in records}
    ensure((set(ax)|set(old))<=known,'Omitted names: '+str(sorted((set(ax)|set(old))-known)[:20]))
    ensure(set(public)<={r[2] for r in records if r[0] in extra and r[1]=='theorem'},'Missing public declarations')
    imported_theorems={(r[0],r[2]) for r in records if r[1]=='theorem'}
    ensure(set(theorem_sources)<=imported_theorems,'Wrong declaration kind or module: '+str(sorted(set(theorem_sources)-imported_theorems)[:20]))
    header=['module','kind','declaration','axioms','safety']
    writecsv(out/'all-constants.csv',header,sorted(records))
    writecsv(out/'supplement-constants.csv',header,sorted(r for r in records if r[0] in extra))
    summary={'modules':len(extra),'built':len(build),'cached':0,
             'replay_entries':count,'named_axiom_checks':checks,'distinct_named_checks':len(ax),
             'public_theorems':len(public),'joint_imports':len(checked),'joint_import_entries_in_extra':count,
             'joint_import_entries':len(records),'joint_import_distinct_names':len(known),
             'joint_import_entry_kinds':dict(collections.Counter(r[1] for r in records)),
             'joint_import_safety':dict(collections.Counter(r[4] for r in records)),
             'source_inventory_public_theorems_all':len(source_names),
             'root_only_primary_checks':ncore,'distinct_root_only_primary_checks':len(core),
             'all_primary_checks':nold,'distinct_all_primary_checks':len(old),
             'distinct_combined_named_checks':len(set(old)|set(ax)),
             'all_primary_and_supplementary_checks':checks+nold,
             'artifact_hashes':len(artifacts),'toolchain':version.strip()}
    put(out/'supplement.json',json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary),flush=True)
if __name__=='__main__':main()
