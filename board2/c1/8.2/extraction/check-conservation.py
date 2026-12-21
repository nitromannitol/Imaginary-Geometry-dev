"""Textual conservation of the four-file extraction: reinserting the moved blocks into the reduced
originals (and dropping the added import) reproduces the original sources byte for byte."""
import sys,hashlib
tree,E=sys.argv[1],sys.argv[2]
def L(p): return open(p).read().split('\n')
oq=L(f'{tree}/IGBlueprint/Lib/N15_6Q.lean'); op=L(f'{tree}/IGBlueprint/Lib/N6_6Pocket.lean')
cut=L(f'{E}/N15_6Cut.lean'); nq=L(f'{E}/N15_6Q.lean'); spec=L(f'{E}/N6_6PocketSpec.lean'); np_=L(f'{E}/N6_6Pocket.lean')
blk=cut[cut.index('/-! ### Dilations of the half-plane -/'):cut.index('end IGBlueprint.Lib.N15_6P')]
assert nq[1]=='import IGBlueprint.Lib.N15_6Cut'
nq2=nq[:1]+nq[2:]
i=nq2.index('/-! ### The normalized witness -/')
assert nq2[:i]+blk+nq2[i:]==oq, 'N15_6Q not conserved'
mv=spec[spec.index(next(l for l in spec if l.startswith('theorem sign_ne_zero'))):spec.index('end IGBlueprint.Lib.N6_6Pocket')]
j=np_.index('import IGBlueprint.Lib.N6_6PocketSpec'); np2=np_[:j]+np_[j+1:]
k=np2.index('/-! ### The end exchange -/')
assert np2[:k]+mv+np2[k:]==op, 'N6_6Pocket not conserved'
print('conserved: N15_6Q = reduced + block(%d lines); N6_6Pocket = reduced + moved(%d lines)'%(len(blk),len(mv)))
for f in ['N15_6Cut','N15_6Q','N6_6PocketSpec','N6_6Pocket']:
    print(hashlib.sha256(open(f'{E}/{f}.lean','rb').read()).hexdigest(),f'prospective IGBlueprint/Lib/{f}.lean')
for f in ['N15_6Q','N6_6Pocket']:
    print(hashlib.sha256(open(f'{tree}/IGBlueprint/Lib/{f}.lean','rb').read()).hexdigest(),f'original IGBlueprint/Lib/{f}.lean')
