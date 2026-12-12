"""Build the public homepage and a self-contained SchurLab using only Python 3."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
DEST = ROOT.parent / 'output' / 'schurlab-site'


def read(name):
    return (ROOT / name).read_text(encoding='utf-8')


def fixture(name, n, expected):
    text = read(name)
    if (not re.fullmatch(r'[1-6]{%d}\n' % n, text)
            or hashlib.sha256(text.encode()).hexdigest() != expected):
        raise ValueError(f'Unexpected {name}. Check the witness and tests.')
    return text.strip()


def build():
    data = {
        'base': fixture('mckenna538.word', 538,
                        '9e149c007b778655afd199685ebcc76260604a44f4c322d8aa9a1d96afb71d20'),
        'near': fixture('near539.word', 539,
                        '09f81e6116325f8177c85566f062f236ae69df94c8dd5f99bc86346394593ce3'),
        'lean': read('Lean/Schur.lean'),
        'distance': read('Lean/Distance.lean'),
        'stronger': read('Lean/Stronger.lean'),
        'exact': read('Lean/Exact.lean'),
        'nearProof': read('Lean/Near.lean'),
        'candidates': json.loads(read('candidates.json')),
        'worker': read('engine.js'),
    }
    template = read('index.html')
    blocks = {
        'STYLES': read('lab.css'),
        'DATA': json.dumps(data, ensure_ascii=False).replace('</', r'<\/'),
        'CORE': read('check.js') + '\n' + read('blockers.js'),
        'APP': read('research.js') + '\n' + read('app.js'),
    }
    for key, value in blocks.items():
        token = '/*' + key + '*/'
        if template.count(token) != 1 or '</script' in value.lower():
            raise ValueError(f'Invalid {key} block')
        template = template.replace(token, value)
    files = {'index.html': read('home.html'), 'schur.html': template}
    DEST.mkdir(parents=True, exist_ok=True)
    if any(f.name not in files or f.is_symlink() for f in DEST.iterdir()):
        raise ValueError('Unexpected deployment files. Inspect output/schurlab-site.')
    for name, content in files.items():
        buf = content.encode('utf-8')
        (DEST / name).write_bytes(buf)
        print(name, len(buf), hashlib.sha256(buf).hexdigest())


if __name__ == '__main__':
    build()
