"""Replay the source-only archive in dependency order with bounded parallelism.

Run with `lake env python replay-lean-low-memory.py` after fetching mathlib's cache.
Only this script's own output tree is used as its resumable project cache.
"""

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
OUT = ROOT / '.replay' / 'lib' / 'lean'
TARGET = 'HTTrees.TreeHolroydTalbot'
IMPORT = re.compile(r'^\s*(?:(?:public|meta|private)\s+)*import(?:\s+all)?\s+([A-Za-z0-9_.]+)\s*(?:$|--)', re.M)


def build(target=TARGET, jobs=1):
    base = hashlib.sha256()
    for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
        base.update((ROOT / name).read_bytes())
    base.update(subprocess.check_output(['lean', '--version'], cwd=ROOT))
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(filter(None, (str(OUT), env.get('LEAN_PATH', ''))))
    keys = {}
    sources = {}
    graph = TopologicalSorter()

    def discover(module):
        if module in sources:
            return
        name = Path(*module.split('.'))
        source = ROOT / name.with_suffix('.lean')
        src = source.read_bytes()
        deps = tuple(dep for dep in IMPORT.findall(src.decode('utf-8'))
                     if dep == 'HTTrees' or dep.startswith('HTTrees.'))
        sources[module] = name, source, src, deps
        graph.add(module, *deps)
        for dep in deps:
            discover(dep)

    def replay(module, key, serial):
        name, source, _, _ = sources[module]
        result = OUT / name.with_suffix('.olean')
        stamp = result.with_suffix('.replay-sha256')
        # Always rebuild the final module so this run prints all axiom audits.
        if module == target or not (result.is_file() and result.stat().st_size
                and stamp.is_file() and stamp.read_text().strip() == key):
            print(f'[{serial}/{len(sources)}] {module}', flush=True)
            result.parent.mkdir(parents=True, exist_ok=True)
            stamp.unlink(missing_ok=True)
            subprocess.run(['lean', '-j', '1', '-o', str(result), str(source)],
                           cwd=ROOT, env=env, check=True)
            tmp = stamp.with_suffix('.tmp')
            tmp.write_text(key + '\n')
            tmp.replace(stamp)

    discover(target)
    graph.prepare()
    ready = deque(graph.get_ready())
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            while ready and len(running) < jobs:
                module = ready.popleft()
                _, _, src, deps = sources[module]
                h = base.copy()
                h.update(src)
                for dep in deps:
                    h.update(keys[dep].encode('ascii'))
                keys[module] = h.hexdigest()
                f = pool.submit(replay, module, keys[module], len(keys))
                running[f] = module
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in finished:
                f.result()
                graph.done(running.pop(f))
            ready.extend(graph.get_ready())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1, help='maximum concurrent Lean processes')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    if not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run this script under lake env, after fetching the mathlib cache.')
    build(jobs=args.jobs)
