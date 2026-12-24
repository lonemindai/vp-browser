"""Extract the two RFC 8439 AEAD vectors (sec 2.8.2 and App. A.5) from rfc8439.txt by label.
Output: one 'name hex' line per field, vector blocks separated by 'vector <id>'. Usage: extract_rfc8439.py RFC OUT"""
import re, sys
L = open(sys.argv[1]).read().split('\n')
row = re.compile(r'^\s+(\d{3})\s+((?:[0-9a-f]{2} ){0,15}[0-9a-f]{2})(\s|$)')
def dump_after(label, start, end):
    i = next(k for k in range(start, end) if L[k].strip().rstrip(':') == label)
    out, k, expect = [], i + 1, 0
    while k < end:
        m = row.match(L[k])
        if m and int(m.group(1)) == expect:
            bs = m.group(2).split(); out += bs; expect += 16; 
            if len(bs) < 16: break
        elif out and not m and L[k].strip() and not L[k].startswith('RFC 8439') and not L[k].startswith('Nir & Langley'):
            break
        k += 1
    return ''.join(out)
def colon_after(label, start, end):
    i = next(k for k in range(start, end) if L[k].strip().rstrip(':') == label)
    return L[i + 1].strip().replace(':', '')
s = next(k for k, l in enumerate(L) if l.startswith('2.8.2.  Example'))
e = next(k for k, l in enumerate(L) if l.startswith('3.  Implementation Advice'))
iv = dump_after('IV', s, e); fixed = dump_after('32-bit fixed-common part', s, e)
v1 = dict(key=dump_after('Key', s, e), nonce=fixed + iv, aad=dump_after('AAD', s, e),
          pt=dump_after('Plaintext', s, e), ct=dump_after('Ciphertext', s, e), tag=colon_after('Tag', s, e))
s2 = next(k for k, l in enumerate(L) if l.startswith('A.5.  ChaCha20-Poly1305 AEAD Decryption'))
e2 = next(k for k, l in enumerate(L) if l.startswith('Appendix B') or l.startswith('Acknowledgements')) if any(l.startswith('Acknowledgements') or l.startswith('Appendix B') for l in L[s2:]) else len(L)
v2 = dict(key=dump_after('The ChaCha20 Key', s2, e2), nonce=dump_after('The nonce', s2, e2), aad=dump_after('The AAD', s2, e2),
          pt=dump_after('Plaintext', s2, e2), ct=dump_after('Ciphertext', s2, e2), tag=dump_after('Received Tag', s2, e2))
with open(sys.argv[2], 'w') as f:
    for name, v in (('rfc8439-2.8.2', v1), ('rfc8439-A.5', v2)):
        f.write(f'vector {name}\n')
        for k in ('key', 'nonce', 'aad', 'pt', 'ct', 'tag'):
            f.write(f'{k} {v[k]}\n'); print(name, k, len(v[k]) // 2, 'bytes')
    f.write('end\n')
