# C1 request (8.2): narrow exact import extraction from IGBlueprint.Lib.N6_6Pocket (needs lead approval)

Need: an S08-free `exists_ispec` (incident pocket of a simple half chord at a real point off its trace), so that
N8_2Pocket can supply `ContinuousOn (incident M s.sign).chart (closure half)` for a middle arc M.
That is the hypothesis `hch` of N8_2Shield.shieldLimit_of_walks.

Problem: N6_6Pocket's closure contains S08 only through its import N15_6Q:
N6_6Pocket → N15_6Q → N15_6P → Arms → Bridges → StripFactor → Labels → CutRecords → S10End → Story → S10Last → S08.
S08's root cannot import it (cycle). The declarations needed use only N4_5H.all_pocket, N6_6Rec.rec_of_simple,
N9_8.*, N4_5.exists_calibrated, N61_1.dilation_realPt, N17_2Chart.mem_half and N1_1.mem_closure_half. The
closures of N6_6Rec, N4_5H and N9_8D are S08-free (checked).

Proposal (exact, no statement or name change):
- New module IGBlueprint/Lib/N6_6PocketSpec.lean. Its header is identical to N6_6Pocket's (same namespace
  IGBlueprint.Lib.N6_6Pocket, same opens) and it holds lines 36-195 verbatim:
  sign_ne_zero, sign_mul_self, ispec_of_chart, exists_base, exists_ispec.
  Its imports are N6_6Rec, N4_5H, N17_2Ends, N19_2Geo, N7_1Curve, N6_3Iso and Derivatives, i.e. N6_6Pocket's
  imports minus N15_6Q, then pruned to what compiles.
- N6_6Pocket: delete those lines and add `import IGBlueprint.Lib.N6_6PocketSpec`. All fully qualified names stay
  identical, so downstream is unaffected and there are no duplicates.
- Risk: lines 36-195 run under `open … IGBlueprint.Lib.N15_6P`. If any unqualified N15_6P name is used there,
  the split must qualify it or keep that lemma in place. This is to be confirmed by the extraction build.
Until approved, N8_2Pocket stays a board draft and `hch` stays an explicit hypothesis of N8_2Shield.
