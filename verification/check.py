"""Lightweight source, dependency, statement, inventory and evidence checks."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import tomllib
from lean_lex import spans, token_hash, tokens, self_test

if not __debug__:
    raise SystemExit('Run Python without optimization.')
ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def load(path):
    return json.loads((ROOT / path).read_text())

def files():
    result = []
    ignored = {'.lake', '.git', '__pycache__'}
    for parent, directories, names in os.walk(ROOT, followlinks=False):
        directories[:] = [d for d in directories if d not in ignored]
        names = [n for n in names if n not in ignored]
        for name in directories + names:
            p = Path(parent) / name
            assert not p.is_symlink(), p
        result.extend(Path(parent) / name for name in names if (Path(parent) / name).is_file())
    return result

def check():
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, rel = line.split('  ', 1)
        p = ROOT / rel
        assert p.resolve().is_relative_to(ROOT) and p.is_file() and not p.is_symlink(), rel
        assert hashlib.sha256(p.read_bytes()).hexdigest() == digest, rel
        expected[rel] = digest
    actual = {str(p.relative_to(ROOT)) for p in files()}
    assert actual == set(expected) | {'verification/files.sha256'}, actual ^ set(expected)
    assert not (ROOT / '.github').exists()
    lean = load('verification/lean-sources.json')
    assert set(lean) == {str(p.relative_to(ROOT)) for p in files() if p.suffix == '.lean'}
    holes = []
    for rel, info in lean.items():
        text = (ROOT / rel).read_text()
        assert token_hash(text) == info['executable_token_sha256'], rel
        for kind, word in spans(text):
            if kind == 'identifier' and word in {'sorry', 'admit', 'axiom'}:
                holes.append((rel, word))
    assert len(holes) == 18 and all(word == 'sorry' and
        rel in {'comparators/analysis/Challenge.lean', 'comparators/matrix/Challenge.lean'}
        for rel, word in holes), holes
    configs = {}
    for suite in ('analysis', 'matrix'):
        cfg = load(f'comparators/{suite}/comparator.json')
        assert set(cfg['permitted_axioms']) == ALLOWED
        assert not cfg.get('definition_names')
        assert cfg['challenge_module'] == 'Challenge' and cfg['solution_module'] == 'Solution'
        configs[suite] = cfg
        for module in ('Challenge', 'Solution'):
            content = (ROOT / f'comparators/{suite}/{module}.lean').read_text()
            names = re.findall(r'^theorem (\w+)', content, re.M)
            assert cfg['theorem_names'] == ['InverseWishartComparator.' + name for name in names]
    for s in load('verification/statements.json')['statements']:
        content = (ROOT / f"comparators/{s['suite']}/Challenge.lean").read_text()
        name = s['declaration'].rsplit('.', 1)[1]
        start = re.search(r'^theorem ' + name + r'\b', content, re.M).start()
        finish = content.index(':= by', start)
        assert token_hash(content[start:finish].rstrip()) == s['signature_token_sha256'], name
    manifests = ['lake-manifest.json', 'verification/native/lake-manifest.json',
                 'vendor/RandomEntire/lake-manifest.json']
    for manifest in manifests:
        for entry in load(manifest)['packages']:
            if entry['type'] == 'git':
                assert re.fullmatch('[0-9a-f]{40}', entry['rev'])
                assert entry['url'].split('/')[3] in {'leanprover', 'leanprover-community'}
            else:
                assert entry['type'] == 'path'
                path = (ROOT / manifest).parent / entry['dir']
                assert path.resolve().is_relative_to(ROOT) and path.is_dir(), entry
    # Resolve source imports in the actual local module search roots.
    bases = [ROOT, ROOT / 'verification/native', ROOT / 'vendor/RandomEntire',
             ROOT / 'vendor/OrbitalBeta', ROOT / 'vendor/DetStructures',
             ROOT / 'vendor/LaguerreIntertwinings', ROOT / 'vendor/MatrixBougerol']
    count = 0
    for rel in lean:
        source = (ROOT / rel).read_text()
        for match in re.finditer(r'(?m)^\s*(?:(?:public|private)\s+)?import\s+([\w.]+)', source):
            name = match[1]
            if name.startswith(('Mathlib', 'Lean', 'Std', 'Init', 'Batteries', 'Aesop', 'Qq', 'Plausible')):
                continue
            path = Path(*name.split('.')).with_suffix('.lean')
            assert any((base / path).is_file() for base in bases), (rel, name)
            count += 1
    for rel in ('lakefile.toml', 'verification/native/lakefile.toml', 'vendor/RandomEntire/lakefile.toml'):
        cfg = tomllib.loads((ROOT / rel).read_text())
        for req in cfg.get('require', []):
            if 'path' in req:
                path = (ROOT / rel).parent / req['path']
                assert path.resolve().is_relative_to(ROOT) and path.is_dir(), req
    for p in files():
        if p.suffix == '.md':
            for dest in re.findall(r'\]\(([^ )]+)\)', p.read_text()):
                if dest.startswith(('https:', 'http:')):
                    continue
                path = (p.parent / dest.split('#', 1)[0]).resolve()
                assert path.is_relative_to(ROOT) and path.exists(), (p, dest)
    for item in load('verification/evidence/archival-hashes.json'):
        assert hashlib.sha256((ROOT / item['public']).read_bytes()).hexdigest() == item['excerpt_sha256']
    # These historical verdicts are also checked textually against the included excerpts.
    assert (ROOT / 'verification/evidence/analysis-exit.txt').read_text().strip() == '0'
    assert (ROOT / 'verification/evidence/matrix-exit.txt').read_text().strip() == '0'
    for rel in ('analysis-verdict.txt', 'matrix-verdict.txt'):
        assert 'Your solution is okay!' in (ROOT / 'verification/evidence' / rel).read_text()
    print(f'Inventory verified: {len(expected)} payload files.')
    print(f'Lean source tokens verified: {len(lean)} sources, {count} local import edges resolved.')
    print('18 exact challenge contracts and designated placeholders verified.')
    print('Pinned public dependencies, bundled paths, documentation links and historical evidence verified.')
    print('No compilation, proof export or kernel replay was performed by this check.')

if __name__ == '__main__':
    check()
