import re, html
from pathlib import Path

pdir = Path(r'E:\OpenProblems\Math22\papers')
out = Path(r'E:\OpenProblems\Math22\notes\extracted_conjectures.txt')

def html_to_text(s):
    s = re.sub(r'<script.*?</script>', '', s, flags=re.S|re.I)
    s = re.sub(r'<style.*?</style>', '', s, flags=re.S|re.I)
    s = re.sub(r'<math[^>]*alttext="([^"]+)"[^>]*>.*?</math>', lambda m: ' $' + html.unescape(m.group(1)) + '$ ', s, flags=re.S)
    s = re.sub(r'<[^>]+>', ' ', s)
    s = html.unescape(s)
    s = re.sub(r'[ \t]+', ' ', s)
    s = re.sub(r'\n\s*\n+', '\n\n', s)
    return s

with open(out, 'w', encoding='utf-8') as f:
    for p in sorted(pdir.glob('*.html')):
        if p.name.endswith('.abs.html'):
            continue
        txt = html_to_text(p.read_text(encoding='utf-8', errors='ignore'))
        (pdir / (p.stem + '.txt')).write_text(txt, encoding='utf-8')
        f.write('='*80 + '\n' + p.name + f' (len={len(txt)})\n' + '='*80 + '\n')
        for m in re.finditer(r'(Conjecture|Problem|Question|Open Problem)\s+[0-9A-Za-z.]+[^\n]{0,80}', txt):
            start = max(0, m.start() - 30)
            end = min(len(txt), m.end() + 750)
            snippet = txt[start:end].replace('\n', ' ')
            f.write(f'  @{m.start()}: {snippet[:700]}\n\n')

print('Done:', out)
