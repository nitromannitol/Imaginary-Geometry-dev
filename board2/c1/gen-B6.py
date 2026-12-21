import re,sys
mods="CondPos CondLine PocketReady Corridor Transfer StripMiss FinishMiss AfterContact MergeTrace MergeAfter MissAfter PairedCoupling MeetEvent LandMerge PrefixTransfer LandCore LandSet PocketRecords CondCore CondAll BWord CoverSet PieceCoupling CoverAll Root".split()
mods=['N6_3'+m for m in mods]+['N4_5CompletedMean','N4_5CompletedField','N4_5CompletedCompact','N4_5CompletedClosing','N4_5Completed']
decl_re=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:protected\s+|noncomputable\s+)*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)',re.M)
out=['import IGBlueprint.S06','import IGBlueprint.S03']+['import IGBlueprint.Lib.'+m for m in mods]+['']
n=0
for m in mods:
    s=open(f'IGBlueprint/Lib/{m}.lean').read()
    ns=re.search(r'^namespace\s+(\S+)',s,re.M).group(1)
    for d in decl_re.finditer(s):
        out.append(f'#print axioms {ns}.{d.group(2)}'); n+=1
out.append(open(sys.argv[1]).read())
open(sys.argv[2],'w').write('\n'.join(out)+'\n')
print(n)
