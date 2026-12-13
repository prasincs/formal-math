"""Part 1 inventory: every line the brief's grep finds, with the kernel-side definition and the replacement.
inventory.py SRC_ROOT > inventory.tsv  (columns: file:line, attr, kernel reduces, runs instead)"""
import re, subprocess, sys
root = sys.argv[1]
g = subprocess.run(['grep', '-rn', r'@\[implemented_by\|@\[csimp\]', 'Init', 'Std'], cwd=root, capture_output=True, text=True).stdout
for line in g.splitlines():
    f, n, text = line.split(':', 2)
    src = open(f'{root}/{f}').read().splitlines()
    n = int(n)
    nxt = ' '.join(src[n - 1:n + 3])
    if re.match(r'\s*(--|/-|[^@]*`@\[)', text) or text.strip().startswith(('-', '`')) or ('@[' not in text.split('--')[0].split('`')[0]):
        print(f'{f}:{n}\tcomment\t-\t-'); continue
    m = re.search(r'implemented_by\s+([\w.\'?₂₃!]+)', text)
    if m:
        d = re.search(r'(?:def|opaque|theorem|abbrev)\s+([\w.\'?«»₂₃!]+)', nxt)
        print(f'{f}:{n}\timplemented_by\t{d.group(1) if d else "?"}\t{m.group(1)}'); continue
    c = re.search(r'theorem\s+[\w.\'?₂₃!]+\s*:\s*(?:Eq\s+)?@?([\w.\'?«»₂₃!]+)\s*=?\s*@?([\w.\'?«»₂₃!]+)', nxt.replace('\n', ' '))
    print(f'{f}:{n}\tcsimp\t{c.group(1) if c else "?"}\t{c.group(2) if c else "?"}')
