#!/usr/bin/env python3
"""Text-level freeze check of a tree of the IG package against the commit as received.

Usage: check-frozen.py TREE [BASE]   (BASE: git revision of the frozen package; default: the root commit)

Rules checked:
  * lakefile.lean, lake-manifest.json, lean-toolchain, IGBlueprint.lean and the `ig` link are unchanged;
  * the set of top-level IGBlueprint/*.lean modules is unchanged;
  * in each frozen module, every byte outside the 367 `sorry` placeholders is unchanged, except added
    `import IGBlueprint.Lib.<...>` lines among the leading imports, the exact pairs in ALLOWED_IMPORTS, and imports of
    other statement files under the rule STATEMENT IMPORTS below (each one is printed);
  * S11Box.lean is the frozen file or exactly the corrected text of node 11.3 (CORRECTED_TEXT), nothing between;
  * the same for S81EndsData.lean and node 81.3;
  * the same for S77Support.lean and node 77.3b;
  * the same for S77SupportData.lean and node 77.3a;
  * the same for S77OrderedData.lean and node 77.2;
  * the same for S76Limit.lean and node 76.8;
  * the same for S75Winding.lean and node 75.0;
  * the same for S71SummaryData.lean and node 71.3;
  * the same for S64Cell.lean and node 64.2;
  * the same for S10Cuts.lean and node 10.10;
  * the same for S57RootedData.lean and node 51.4;
  * the same for S37TwoData.lean and node 37.2;
  * the same for S46Visits.lean and node 46.2;
  * the same for ConeVisits.lean and node 46.2;
  * the same for S47TipsData.lean and node 47.3;
  * the same for S49RootData.lean and node 49.2;
  * a placeholder is either still `sorry` or replaced by proof text whose lines after the first are blank or
    indented (no top-level command can be slipped into a frozen file); no `sorry`/`admit` inside a replacement;
  * new files only under IGBlueprint/Lib/ (no axiom/sorry/admit) and IGBlueprint/External/ (named sorry theorems for
    cited external results, Addendum 2: only theorems, each with a MATCHES verdict of a second reader in
    tools/external-reviewed.tsv).
Prints one line per proved placeholder (`proved IGBlueprint.nX_Y`) with --list, and a summary. Exit 1 on any breach.
"""
import os, re, subprocess, sys
from pathlib import Path

tree = Path(sys.argv[1]).resolve()
args = [a for a in sys.argv[2:] if not a.startswith('--')]
listing = '--list' in sys.argv
git = lambda *a: subprocess.run(['git', '-C', str(tree), *a], check=True, capture_output=True, text=True).stdout
base = args[0] if args else git('rev-list', '--max-parents=0', 'HEAD').split()[0]
# Decided statement repairs (teams/IG/CORRECTIONS.md) are committed on top of the root as tag `frozen-base`.
if not args and subprocess.run(['git', '-C', str(tree), 'rev-parse', '-q', '--verify', 'refs/tags/frozen-base'], capture_output=True).returncode == 0:
    base = 'frozen-base'
errors = []
show = lambda p: git('show', f'{base}:{p}')

HEADER = re.compile(r"^theorem (?:_root_\.IGBlueprint\.)?(n\d+_\d+)\b", re.M)
uncomment = lambda s: re.sub(r"/-.*?-/|--[^\n]*", lambda m: re.sub(r"[^\n]", " ", m[0]), s, flags=re.S)
IMPORT_LIB = re.compile(r"import IGBlueprint\.Lib\.[A-Za-z0-9_.]+")
# Exception written by the orchestrator (lean-orch) on 2026-12-22: exactly these four pairs (file, import line), no wider rule.
# The three imported statement files hold no notation, instance, macro or attribute; the audit of the compiled frozen
# constants (0 changed) stays required. Any further pair needs a new written decision.
ALLOWED_IMPORTS = {
    ('S28Graph.lean', 'import IGBlueprint.S27Arrival'),
    ('S43Landing.lean', 'import IGBlueprint.S27Arrival'),
    ('S43Landing.lean', 'import IGBlueprint.S28Graph'),
    ('S29Cones.lean', 'import IGBlueprint.S29Banks'),
    # Second decision of lean-orch, 2026-12-22 20:20Z (group L's commit d6409e93), with the two rules below.
    ('S43Landing.lean', 'import IGBlueprint.S25Interior'),
    # Decision of lean-orch, 2026-12-22 22:40Z (group L's commit 98c1c72b): the proof of 42.2 uses node 35.3 of S35Targets.
    ('S42First.lean', 'import IGBlueprint.S35Targets'),
    # Two definitions of S03 stand in S03Data (see MOVED_S03 below); S03 itself imports them from there.
    ('S03.lean', 'import IGBlueprint.S03Data'),
}
# STATEMENT IMPORTS, decision of lean-orch, 22 Dec 23:28 UTC (2026): a rule in place of further single pairs. A frozen file may
# import another module IGBlueprint.X if all of this holds, else it is a breach:
#   1. X.lean is a statement file of the frozen base (it holds at least one of the 367 nodes); no new file, no External, no
#      Mathlib or other line, no data file: those stay single decisions in ALLOWED_IMPORTS;
#   2. X.lean passes every rule of this script in the same tree;
#   3. X.lean, as it stands in the tree and without comments, holds none of the words in ACTIVE (nothing in it can change how
#      the text of the importing file is read);
#   4. everything else in the importing file stays under the rules of this script, word for word; ALLOWED_SWAPS and
#      CORRECTED_TEXT stay single entries;
#   5. outside this script: acyclic.py passes and the audit of the compiled constants says 0 changed (before the push for our
#      batches, directly after it on the short way);
#   6. every pair used is printed.
# Reason: a proof may use a node proved in another statement file. The rule says nothing about whether a node is strict, modulo
# or open; only the axiom check says that.
ACTIVE = re.compile(r'@\[|\b(?:notation3?|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules|'
                    r'instance|attribute|deriving|unif_hint|simproc|initialize|builtin_initialize|run_cmd|export)\b')
IMPORT_STATEMENT = re.compile(r'import IGBlueprint\.([A-Za-z0-9_]+)')
by_rule = []


def statement_import(m, line):
    """None if the rule allows `line` in the file m (points 1 and 3; point 2 is checked at the end), else the reason."""
    x = IMPORT_STATEMENT.fullmatch(line)
    if not x or f'{x[1]}.lean' not in base_mods or f'{x[1]}.lean' == m:
        return 'not a module of the frozen base'
    if not HEADER.search(uncomment(show(f'IGBlueprint/{x[1]}.lean'))):
        return 'no statement file, it holds no node'
    hit = ACTIVE.search(uncomment((tree / 'IGBlueprint' / f'{x[1]}.lean').read_text()))
    return f'the imported file holds `{hit[0]}`' if hit else None


# Same decision as for S43Landing <- S25Interior: in exactly these two files this import line may stand in place of the original one.
ALLOWED_SWAPS = {
    'S11Compare.lean': ('import IGBlueprint.Rectangles', 'import IGBlueprint.S11CompareData'),
    'S46DualData.lean': ('import IGBlueprint.S45Driver', 'import IGBlueprint.LogDriving'),
    # Two data files imported the root file of an open node (40.4 in S40Gaps, 46.1 in S46Strip). Each root file holds only its theorem
    # and imports exactly the file that takes its place here; without this the proofs of 40.4 and 46.1 would be import cycles.
    'S42OccupiedData.lean': ('import IGBlueprint.S40Gaps', 'import IGBlueprint.SectorGaps'),
    'S53DualData.lean': ('import IGBlueprint.S46Strip', 'import IGBlueprint.OccupiedStrip'),
    # Three data files need only the definitions of S03, not its theorems; without this the proof of 3.2 would be an import cycle.
    'S09Data.lean': ('import IGBlueprint.S03', 'import IGBlueprint.S03Data'),
    'S14Data.lean': ('import IGBlueprint.S03', 'import IGBlueprint.S03Data'),
    'S19Data.lean': ('import IGBlueprint.S03', 'import IGBlueprint.S03Data'),
}
# The definitions `backwards` and `AdjacentReversal` of S03 may stand in the new file S03Data instead, word for word, under the
# import and header of the frozen S03. Nothing else may be in that file, and then they may not stand in S03 as well.
MOVED_S03 = 'S03Data.lean'


def s03_block(text):
    return text.index('def backwards '), text.index('/-- 3.2. ')


# Same decision: `namespace Comparison ... end Comparison` of S11Compare may stand in the new file S11CompareData instead,
# word for word, under the same import and header. Nothing else may be in that file.
MOVED_FROM, MOVED_TO = 'S11Compare.lean', 'S11CompareData.lean'
# Proposal of 2026-12-23 (group L, commit 653a479c): the definitions of S53Readings.lean, from `namespace OuterView` to the end of
# `lowReadings`, stand word for word in the new file S53ReadingsData.lean, under the same import and header; S53Readings.lean imports
# that file instead and keeps only 53.2 and 53.3. Both files together or neither. Nothing else may be in the new file.
SPLIT_FROM, SPLIT_TO = 'S53Readings.lean', 'S53ReadingsData.lean'
SPLIT_WAS, SPLIT_NOW = 'import IGBlueprint.OuterArcs\n', 'import IGBlueprint.S53ReadingsData\n'
def split_parts(src):
    '''the frozen file as (text of the new data file, text that stays, with the new import)'''
    h = src.index('namespace IGBlueprint\n') + len('namespace IGBlueprint\n')
    a, z = src.index('namespace OuterView\n'), src.index('/-- 53.3. ')
    assert src.count(SPLIT_WAS) == 1 and h < a < z
    return src[:h] + src[a:z] + 'end IGBlueprint\n', (src[:a] + src[z:]).replace(SPLIT_WAS, SPLIT_NOW)
# Decision of lean-orch, 2026-12-22 22:39Z (node 11.3, agreed by both groups in issue 1; replaces the exception for BoxData.lean of
# 22:22Z, which is withdrawn): S11Box.lean may be the frozen file with exactly these three replacements, all of them together:
# the hypothesis hq, the import of the proof, the proof line. Reason: the departures half is false for a fixed launch on F.box.w.
# The compiled type of n11_3 is pinned too: its one line in audit-defeq.txt is the only new value the audit accepts.
CORRECTED_TEXT = {
    'S11Box.lean': (
        ('import IGBlueprint.BoxData\n', 'import IGBlueprint.BoxData\nimport IGBlueprint.Lib.N11_3Fin\n'),
        ('(F : BoxData) (hf : F.valid N H) :\n', '(F : BoxData) (hf : F.valid N H)\n    (hq : F.fixed.launch \u2209 F.box.w) :\n'),
        ('  sorry\n', '  exact Lib.N11_3Fin.n11_3_corrected k \u03b4 B H hk hd hB hH N r hr F hf hq\n')),
    # node 49.2, rooted: the definition Side.rootCut and the one conjunct on the resolved cuts at the root.
    # Reason: leobon12 and nitromannitol in issue 1, 2026-12-22 23:01Z, form approved 23:15Z and 23:18Z: without the clause rooted does not give the blocks of the chord.
    'S49RootData.lean': (
        ('/-- Intrinsicity includes changing the temporary close and the\n',
         'def Side.rootCut (s : Side) (K : \u211d) (u : \u2102) (\u03b5 : \u211d) (g : HField) : OneCut :=\n  let r := radialTarget K (s.rootWord K) u g\n  let i := s.select 3 1\n  \u27e8u, r, i, sInf {t : \u211d\u22650 | r.V i t - r.W t = s.select (fullTurn - \u03b5) \u03b5}\u27e9\n\n/-- Intrinsicity includes changing the temporary close and the\n'),
        ('  \u2200 x : \u211d, \u2200 a : \u211d, 0 < a \u2192 \u2200\u1d50 h \u2202P,\n',
         '  (\u2200 u \u2208 H, \u2200 \u03b5 \u2208 Ioo 0 fullTurn, \u2200\u1d50 h \u2202P,\n    let g := rootSigned K 0 h\n    (s.rootCut K u \u03b5 g).resolves K g ((G h).map exchange)) \u2227\n  \u2200 x : \u211d, \u2200 a : \u211d, 0 < a \u2192 \u2200\u1d50 h \u2202P,\n'),
    ),
    # node 47.3, HitProgram.retains: (Z.Nontrivial → Z.Simple) in place of Z.Simple.
    # Reason: a continuation can be a single point, which is not simple; with Z.Simple n47_3 is false for every K >= 8.
    'S47TipsData.lean': (
        ('  p.ended e \u2227 Z.Simple \u2227 pt 0 \u2209 Z.trace \u2227\n',
         '  p.ended e \u2227 (Z.Nontrivial \u2192 Z.Simple) \u2227 pt 0 \u2209 Z.trace \u2227\n'),
    ),
    # node 46.2, outerPatch: the patch of the exterior pin, not the last entry of the record.
    # Reason: the last entry of the record belongs to Z, so changing chosen alone has no effect; leobon12 in issue 1, 2026-12-22 23:18Z.
    'ConeVisits.lean': (
        ('  \u27e8B,(h.part B).rep\u27e9\n',
         '  \u27e8B,restrictField B (exteriorPin h B)\u27e9\n'),
    ),
    # node 46.2, freshDomain: the projection test for a measurable representative of the field.
    # Reason: h itself is only almost everywhere measurable, an inseparable null pair refutes the test for h; form of node 34.2.
    'S46Visits.lean': (
        ('  ProjectionTest Q (readSigma Q Z) h 0 A \u2227\n',
         '  (\u2203 X : \u03a9 \u2192 PlaneField, Measurable X \u2227 X =\u1d50[Q] h \u2227 ProjectionTest Q (readSigma Q Z) X 0 A) \u2227\n'),
    ),
    # node 37.2, ConeSample.past: nothing of the second ray is shown when it is stopped at the seed.
    # Reason: at the seed the frozen text still shows the exit index of the second ray, and n37_2 is false; corrected form proved by leobon12, issue 1, 2026-12-22.
    'S37TwoData.lean': (
        ('  (d.first x,(c.sample a).addIndex (-i))\n',
         '  (d.first x,if c = .seed then default else (c.sample a).addIndex (-i))\n'),
    ),
    # node 51.4, Fusion.targetGerm: one lift of the chart for both banks, the same physical ball on both sides, every pair that encloses the branch.
    # Reason: the frozen text cuts one side at a ball of the half-plane and the other at a ball of the cover, so the first exits differ and n51_4 is false for 16/3 < K < 8; form with encloses decided by lean-orch, agreed by leobon12, issue 1, 2026-12-22.
    'S57RootedData.lean': (
        ('def Fusion.targetGerm (d : Fusion) (C : OneCut) :=\n',
         "/-- The points of the cover of `u` whose image lies outside the physical ball. -/\ndef awayFrom (u : \u2102) (r : \u211d) : Region := {x \u2208 half | coverIn u x \u2209 pt '' Metric.ball u r}\n\n/-- A lift of the chart of the cut to the covers of the two targets. Two such lifts differ by one `coverShift`. One lift\nfor both banks is the common deck translation. -/\ndef OneCut.liftsTo (C : OneCut) (u : \u2102) (\u03a6 : SphereMap) :=\n  \u03a6 (pt 0) = pt 0 \u2227 ContinuousOn \u03a6 (closure half) \u2227\n    EqOn (coverIn u \u2218 \u03a6) (C.f \u2218 coverIn C.v) (closure half)\n\ndef Fusion.targetGerm (d : Fusion) (C : OneCut) :=\n"),
        ("    \u2203 r > 0, \u2203 j : \u2124,\n      \u2200 s, let B := (d.joined s).map (coverShift j)\n           (B.through (half \\ pt '' Metric.ball (0 : \u2102) r)).map (coverIn d.u) =\n           ((Z s).map F).through (half \\ pt '' Metric.ball d.u r)\n",
         '    \u2203 r > 0, \u2203 \u03a6 : SphereMap, C.liftsTo d.u \u03a6 \u2227\n      \u2200 W : BankPair, W.encloses (fullLift d.K d.w d.u d.g) \u2192\n        \u2200 s, (W s).through (awayFrom d.u r) = ((Z s).map \u03a6).through (awayFrom d.u r)\n'),
    ),
    # node 10.10, n10_10: four hypotheses more, p.valid, p.one = none, ordinary k and MeasurableSet T.accept.
    # Reason: T.accept need not be a Borel set, then the masks are not measurable and the frozen text is false; the corrected form is proved (Lib/N10_10Fin); leobon12 in issue 1, ig-max agrees, approved by lean-orch 2026-12-22 23:48Z.
    'S10Cuts.lean': (
        ('theorem n10_10 (T : BandTests) (p : Profile) (k : \u211d) (e : End) (L q : \u211d)\n    (hs :',
         'theorem n10_10 (T : BandTests) (p : Profile) (k : \u211d) (e : End) (L q : \u211d)\n    (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (hm : MeasurableSet T.accept)\n    (hs :'),
    ),
    # node 64.2, n64_2, first clause.
    # Reason: for a filling word at the target the only cell is the whole half-plane; leobon12 in issue 1, 23 Dec 00:28Z, negation proved in Lean.
    'S64Cell.lean': (
        ('    (\u2200 e \u2208 frontier half \\ {pt 0}, \u2200\u1d50 g \u2202w.field K,\n      (TargetFrame.mk K w e g).reduction u) \u2227\n',
         '    (\u2200 e \u2208 frontier half \\ {pt 0},\n      \xac (if e = pole then w else w.retarget K (value e).re).filling K \u2192\n      \u2200\u1d50 g \u2202w.field K, (TargetFrame.mk K w e g).reduction u) \u2227\n'),
    ),
    # node 71.3, oppositeBank: coverShift 1 on the right bank, not on the left bank.
    # Reason: coverShift 1 is + 2 pi i and Z .left lies above Z .right, so the opposite band lies between Z .left and Z .right + one turn; leobon12 in issue 1, ig-max agrees, approved by lean-orch 2026-12-22 23:48Z.
    'S71SummaryData.lean': (
        ('  fun s => if s = .left then Z .right else (Z .left).map (coverShift 1)\n',
         '  fun s => if s = .left then (Z .right).map (coverShift 1) else Z .left\n'),
    ),
    # node 75.0, n75_0, first clause: the process under P itself is a Brownian motion.
    # Reason: no probability measure on all functions with the product sigma-field has almost surely continuous paths; direct form chosen by leobon12, issue 1, 2026-12-22 23:45Z, ig-max agrees, approved by lean-orch 23:42Z.
    'S75Winding.lean': (
        ('    (\u2200 s : \u211d, \u2203 N : Measure (\u211d\u22650 \u2192 \u211d),\n      IsBrownianReal (fun t B => B t) N \u2227\n      HasLawOn N (fun B t => -2*(Real.sqrt q*B t+q*\u03bc*t)/(\u03c1+2))\n        (P.map (fun x t => x.reciprocalCenter \u03c1 (s+t)-x.reciprocalCenter \u03c1 s))) \u2227\n',
         '    (\u2200 s : \u211d, IsBrownianReal (fun (t : \u211d\u22650) (x : PlaneRay) =>\n      -((\u03c1+2)*(x.reciprocalCenter \u03c1 (s+t)-x.reciprocalCenter \u03c1 s)/2+q*\u03bc*t)/Real.sqrt q) P) \u2227\n'),
    ),
    # node 76.8, n76_8, third clause: the two pairs are compared after expPacked; n76_9, third clause: one force point in legal order.
    # Reason: in the log plane the sum of the two wall heights has a mean that changes sign under reversal; leobon12 in issue 1, ig-max agrees; 76.9: with several marks the clause is false (a mark of weight -2 at the driver is killed at time 0); leobon12 in issue 1.
    'S76Limit.lean': (
        ('    let T := fun x => (logReverse (B x).2,logReverse (B x).1)\n    (P.map T = P.map B) \u2227\n',
         '    let T := fun x => (logReverse (B x).2,logReverse (B x).1)\n    let pr := fun c : Curve \xd7 Curve => (c.1.map expPacked,c.2.map expPacked)\n    (P.map (pr \u2218 T) = P.map (pr \u2218 B)) \u2227\n'),
        ('      a.total = 2-p.q \u2192 0 < z \u2192\n',
         '      a.ordered \u2192 a.data.length = 1 \u2192 a.total = 2-p.q \u2192 0 < z \u2192\n'),
    ),
    # node 77.2, pairComponents, prefixProduct, heldLift, PlaneRay.capTime, coordinateRay.
    # Reason: turn + 2 pi gives a second lens, so exactly one is never true; the products are over all pairs of lenses with different domains; the other three read a point the path may visit twice; texts of leobon12, issue 1, 2026-12-22 23:27Z, ig-max agrees, approved by lean-orch 23:42Z.
    'S77OrderedData.lean': (
        ('\u2203! l \u2208 L, points l.dom = U',
         '\u2203 l \u2208 L, points l.dom = U'),
        ('    iIndepFun (fun l : L => part l.val) M \u2227\n',
         '    AcrossLenses M (fun l => l \u2208 L) part \u2227\n'),
        ('  iIndepFun (fun l : {l // i l} => fun B => l.val.traversal (b B).packedLine) M \u2227\n',
         '  AcrossLenses M i (fun l B => l.traversal (b B).packedLine) \u2227\n'),
        ('(unpack (a.packedLine.run (A.firstRadius 1))).im \u2208 Ico 0 fullTurn',
         '(a.pos (sInf {s | 0 \u2264 (a.pos s).re})).im \u2208 Ico 0 fullTurn'),
        ('  A.firstTime {pt (e.\u03b7 s)}\n',
         '  sInf {t \u2208 unitInterval | A.part 0 t = e.prefixTo s}\n'),
        ('  Classical.epsilon fun e : PlaneRay => e.generated \u2227 Tendsto e.\u03b7 atTop (Bornology.cobounded \u2102) \u2227 e.path = A\n',
         '  Classical.epsilon fun e : PlaneRay => e.generated \u2227 Tendsto e.\u03b7 atTop (Bornology.cobounded \u2102) \u2227 e.path = A \u2227\n    \u2200 s, A.times (pt (e.\u03b7 s)) = {e.capTime A s} \u2192 e.banksAt s\n'),
        # node 77.5, outerTime, retainedPair, singleEnds: the old text reads the time at the wrong place; both groups, issue 1, 23 Dec 2026, 03:52Z
        ('def retainedPair ',
         '/-- Time on `A` of the tip of the outer stub. -/\ndef outerTime (A : Curve) (t : \u211d) :=\n  A.firstTime {invert (pt ((coordinateRay (invertedReverse A)).\u03b7 t))}\n\ndef retainedPair '),
        ('(1-(coordinateRay B).capTime B t))',
         '(outerTime A t))'),
        ('  singleTip A s \u2227 singleTip (invertedReverse A) t \u2227\n    (coordinateRay A).capTime A s + (coordinateRay (invertedReverse A)).capTime (invertedReverse A) t < 1\n',
         '  singleTip A s \u2227 singleTip (invertedReverse A) t \u2227 (coordinateRay A).capTime A s < outerTime A t\n'),
    ),
    # node 77.3a, new definitions for n77_3.
    # Reason: a ribbon may be a cusp at both ends, and with an open landing set the third clause is empty; leobon12 in issue 1, 22 Dec 23:45Z; the wider third clause: leobon12 agrees in issue 1, 23 Dec 00:38Z, comment 7973676619; ig-max agrees.
    'S77SupportData.lean': (
        ('def twoRibbonSupport',
         'def tipFull (B : Ribbon) (R : Region) : Prop :=\n  IsOpen B.inner \u2227 B.endFlanks \u2286 R \u2227\n    \u2203 \u03b5 > 0, \u2200 v \u2208 ({B.entry, B.exit} : Set Sph), (sBall v \u03b5 \\ R) \u2229 half \u2286 B.inner\n\ndef endsFull (B : Ribbon) : Prop :=\n  IsOpen B.inner \u2227 (\u2200\u1da0 u in \U0001d4dd[half] (pt 0) \u2294 \U0001d4dd[half] pole, B.chart u \u2208 B.inner) \u2227\n    \u2203 c : Curve, c.Simple \u2227 IsChord half (pt 0) pole c \u2227 c.map B.chart = B.model\n\n/-- `z` is the place, in the chart `f` of a larger disk, of the boundary access which `B.chart` reads at `u`. -/\ndef Ribbon.access (B : Ribbon) (f : SphereMap) (u z : Sph) : Prop :=\n  Tendsto (InverseOn f half \u2218 B.chart) (\U0001d4dd[half] u) (\U0001d4dd z)\n\n/-- The disk `G` with chart `f` contains the disk of the ribbon and has the same two ends. Near the flanks nothing of\n`G` is missing in `B.outer`. -/\ndef Ribbon.sitsIn (B : Ribbon) (f : SphereMap) (G : Region) : Prop :=\n  ChordChart f G B.entry B.exit \u2227 B.outer \u2286 G \u2227\n    B.access f (pt 0) (pt 0) \u2227 B.access f pole pole \u2227\n    \u2200 u \u2208 closure half \\ half, \u2200 z, B.chart u \u2208 B.endFlanks \u2192 B.access f u z \u2192\n      \u2200\u1da0 x in \U0001d4dd[half] z, f x \u2208 B.outer\n\n/-- The chord of the word `w` in the chart `f` up to its first visit of `U`, confined to the ribbon, with end in `I`. -/\ndef Ribbon.stopped (B : Ribbon) (U I : Region) (f : SphereMap) (q : \u211d) (w : Word) : Measure Curve :=\n  ((inChart f (chordal q w)).map fun A => A.through U).restrict\n    {A | A.start = B.entry \u2227 A.openTrace \u2286 B.inner \u222a B.endFlanks \u2227 trueLanding U I A}\n\ndef twoRibbonSupport'),
    ),
    # node 77.3b, n77_3, second and third clause.
    # Reason: a ribbon may be a cusp at both ends, and with an open landing set the third clause is empty; leobon12 in issue 1, 22 Dec 23:45Z; the wider third clause: leobon12 agrees in issue 1, 23 Dec 00:38Z, comment 7973676619; ig-max agrees.
    'S77Support.lean': (
        ('        \u2200 B : Ribbon, B.valid \u2192 B.entry = z.1.finish',
         '        \u2200 B : Ribbon, B.valid \u2192 tipFull B (z.1.trace \u222a z.2.trace) \u2192 B.entry = z.1.finish'),
        ('    \u2200 (B : Ribbon) (U I : Region) (w v : Word),\n      B.valid \u2192 w.legal \u2192 v.legal \u2192 IsOpen I \u2192 trueLanding U I B.model \u2192\n      (\u2200 s t, B.chart (realPt t) \u2208 B.endFlanks \u2192\n        w.cum s |t| = v.cum s |t|) \u2192\n      let E := fun A => B.confined A \u2227 trueLanding U I A\n      let J := fun z => (inChart B.chart (chordal q z)).restrict {A | E A}\n      supportAt (J w) B.model \u2227 Equivalent (J w) (J v) := by\n',
         '    \u2200 (B : Ribbon) (G U I : Region) (f : SphereMap) (w v : Word),\n      B.valid \u2192 endsFull B \u2192 B.sitsIn f G \u2192 w.ready \u2192 v.ready \u2192\n      IsClosed U \u2192 Disjoint U G \u2192 (\u2203 O, IsOpen O \u2227 I = O \u2229 U \u2229 frontier G) \u2192 trueLanding U I B.model \u2192\n      (\u2200\u1da0 r : \u211d in atTop, \u2200 s : Side, B.chart (realPt (s.sign * r)) \u2208 U \u2228 -2 < w.cum s r) \u2192\n      (\u2200 (s : Side) (r t : \u211d), 0 \u2264 r \u2192 0 \u2264 t \u2192 B.chart (realPt (s.sign * r)) \u2208 B.endFlanks \u2192\n        B.access f (realPt (s.sign * r)) (realPt (s.sign * t)) \u2192 crit q < w.cum s r \u2227 w.cum s r = v.cum s t) \u2192\n      supportAt (B.stopped U I B.chart q w) B.model \u2227\n        Equivalent (B.stopped U I B.chart q w) (B.stopped U I f q v) := by\n'),
    ),
    # node 81.3, CircleBrownian: the law of a process with continuous paths.
    # Reason: the same fault as the first clause of 75.0: the frozen definition is empty.
    'S81EndsData.lean': (
        ('  IsProbabilityMeasure P \u2227 (\u2200\u1d50 X \u2202P, Continuous X) \u2227\n',
         '  IsProbabilityMeasure P \u2227\n    (\u2203 (N : Experiment) (X : N.space \u2192 \u211d \u2192 \u211d), (\u2200\u1d50 \u03c9 \u2202N.law, Continuous (X \u03c9)) \u2227 HasLawOn N.law X P) \u2227\n'),
    ),
}
# Files with two agreed corrections, one after the other: the number of leading pairs that were published first. A tree with none of
# the later texts is measured against the leading pairs alone; as soon as one later text stands in it, all pairs must hold.
EARLIER = {'S77OrderedData.lean': 6}


def pairs_of(m, new):
    pairs = CORRECTED_TEXT[m]
    k = EARLIER.get(m, len(pairs))
    return pairs if any(now in new for was, now in pairs[k:]) else pairs[:k]

# AGREED TEXTS, proposal of 23 Dec 2026: statement texts both groups agreed on, each with a row under "Changes of statements" in
# docs/WHO-DOES-WHAT.md. The whole text of each file, with `sorry` for every proof, lies beside this script in agreed/SET/ and is pinned
# here by its sha256. A set holds for a tree as a whole or not at all: SWITCH names the file and the words that turn it on; then every
# file of the set is measured against its agreed text, by the same rules as against the frozen text, else all are under the old rules.
AGREED = {
    'round2': {
        'S46VisitsData.lean': 'a09c81c60ecac178e51fd759d37324a31ef412a30d29b9c9d8da9fa0fa6a9d49',
        'S72CollisionData.lean': '213c252d04db28f306ab87140a25c37cb2e788cd9ebaf38a1dbcda68750d43de',
        'Rectangles.lean': '1603151b36c2d0a57e110306c47f1999ef1488018bff7ad0f9a8f604a423e587',
        'S46Visits.lean': '45489c2026500411bb534595135edb01556725ef2640059f55a15b1f1944bb4d',
        'S68Order.lean': '8b29ae4a6427d67627f96784c04882e565129b1b8d82e2ae2470e652c8af8dae',
        'S71SummaryData.lean': 'ad6446ea31b8f7c8ef5cd5191f31e96a337094769a53a02215163833072e7f4e',
        'S72Collision.lean': '3004424e5f43dbea2ec4eb672bb56b4c680f04e959a9c207f18e63e135c9712f',
        'S72Cone.lean': '07517be42aaf2428cadbf49bb3b3d10c33dfa1bff111acd1e31722569a949b94',
        'S72ConeData.lean': 'a0d559113f63a3f3934665cedcdf080f877118f733b317ac45be7dee78327fd6',
        'S72Threshold.lean': 'd32f364ccf472786bed6f265c041a50ae3678ce59b471167d56c66285839b2ff',
        'S72ThresholdData.lean': 'edf9f62ea63bdc1fa090292ab166c235a917b6c91d958a1dbbeef76b220cb9de',
        'S76Limit.lean': '26d867be672fccb6e80d89743a0f9c46150f46b1c0e4050df5ca1ae0bea4cdb9',
        'S76Quantum.lean': '092a50590f7e4d7e02eb8595630f816e6bb581809e1c8f5198fc461770469d6f',
        'S76QuantumData.lean': 'be71a01a4a2fc546b9cedb5de1596ced6583271213c568524471e7e3b62979c6',
    },
    'blockq': {
        'S77OrderedData.lean': '496be5e1bbeb4211b1d0715fb8a6a927a45e589d7381b4ed528c256b2ebeba3b',
        'S77Support.lean': '6cfb7328db01b8cb2d448563a1ee1efe2f68f518a6bcd5c26ae5d4168017e08d',
        'S78Annulus.lean': '9ec78c0ceb73a4f48a0022731fe42b96fcc3abc29d5acebfb50dbbe000b1c3da',
        'S78AnnulusData.lean': '30d36323045a7e705ba0577f06a5abbc72994e72e02f50fedbab93d18127a4df',
        'S79Gaussian.lean': '4b5389f8ec53d9f1b8621b31fd4c17d913ffb500585948ed78dfd633dcf62d48',
        'S79GaussianData.lean': '2bcf62a5c54cdc26e7f57936c141e9dafeaab768cef2ed2a69611f90d71be790',
        'S80Clock.lean': 'efdf5cc0f31f5a48f61f8590d9bb2bc642bb2dc2b6ad1053d176c79a98656592',
        'S80ClockData.lean': 'be2abbc01c669837a40520c9d1b7aed1ec81a7c0790f7143baa0adc4dbd6d244',
        'S80Entrance.lean': '3a9b8d54f0f020c1fef0d2b1921d0f5752b4daaf41f46c9a7b7ed94c2ef5c9d0',
        'S80EntranceData.lean': '6b2f2172f85f4b7b2686fd0a24cdf553d4ca87180747cbbea1101e89ca4d1ab9',
    },
    'boxvalid': {
        'BoxData.lean': 'f64065616da7c31988be7e8622da77e469ebe983f9f513e7399eb8d0da7079e2',
    },
}
SWITCH = {'round2': ('S72CollisionData.lean', ''), 'blockq': ('S77OrderedData.lean', 'def outerTime '),
          'boxvalid': ('BoxData.lean', '(∀ c ∈ F.K, c.Simple ∧ c.start ∈ F.box.v ∧ c.finish ∈ F.box.w ∧')}
import hashlib
agreed = {}
for _s, (_f, _words) in SWITCH.items():
    _p = tree / 'IGBlueprint' / _f
    if _p.exists() and _words in _p.read_text():
        for _m, _h in AGREED[_s].items():
            agreed[_m] = Path(__file__).with_name('agreed').joinpath(_s, _m).read_text()
            if hashlib.sha256(agreed[_m].encode()).hexdigest() != _h:
                sys.exit(f'FROZEN-BREACH agreed/{_s}/{_m} beside the guard is not the approved text')
corrected = []
allowed = []

# lakefile.lean: Ahmed's Addendum 2 added Leo's three library folders; the sanctioned version is tagged `lake-base`
lakebase = base
if subprocess.run(['git', '-C', str(tree), 'rev-parse', '-q', '--verify', 'refs/tags/lake-base'], capture_output=True).returncode == 0:
    lakebase = 'lake-base'
for f in ['lakefile.lean', 'lake-manifest.json', 'lean-toolchain', 'IGBlueprint.lean']:
    if (tree / f).read_text() != git('show', f'{lakebase if f == "lakefile.lean" else base}:{f}'):
        errors.append(f'{f} changed')
if os.readlink(tree / 'ig') != show('ig'):
    errors.append('ig link changed')

base_mods = sorted(l.split('/')[-1] for l in git('ls-tree', '--name-only', base, 'IGBlueprint/').split())
mods = sorted(p.name for p in (tree / 'IGBlueprint').glob('*.lean'))
agreed_new = set(agreed) - set(base_mods)  # new files of an agreed set
moved = MOVED_TO in mods and MOVED_TO not in base_mods
if moved:
    src = show(f'IGBlueprint/{MOVED_FROM}')
    a, z = src.index('namespace Comparison\n'), src.index('end Comparison\n') + len('end Comparison\n')
    if (tree / 'IGBlueprint' / MOVED_TO).read_text() != src[:z] + '\nend IGBlueprint\n':
        errors.append(f'{MOVED_TO}: not word for word the start of {MOVED_FROM}')
moved_s03 = MOVED_S03 in mods and MOVED_S03 not in base_mods
if moved_s03:
    src = show('IGBlueprint/S03.lean')
    a, z = s03_block(src)
    head = src[:src.index('namespace IGBlueprint\n') + len('namespace IGBlueprint\n')]
    if (tree / 'IGBlueprint' / MOVED_S03).read_text() != head + '\n' + src[a:z] + 'end IGBlueprint\n':
        errors.append(f'{MOVED_S03}: not word for word the two definitions of S03.lean')
split = SPLIT_TO in mods and SPLIT_TO not in base_mods
if split and (tree / 'IGBlueprint' / SPLIT_TO).read_text() != split_parts(show(f'IGBlueprint/{SPLIT_FROM}'))[0]:
    errors.append(f'{SPLIT_TO}: not word for word the definitions of {SPLIT_FROM}')
if base_mods != [m for m in mods if not (moved and m == MOVED_TO or moved_s03 and m == MOVED_S03) and not (split and m == SPLIT_TO) and m not in agreed_new]:
    errors.append(f'module set changed: {sorted(set(base_mods) ^ set(mods))}')

proved, total = [], 0
for m in sorted(set(base_mods) | agreed_new):
    old = agreed[m] if m in agreed else show(f'IGBlueprint/{m}')
    p = tree / 'IGBlueprint' / m
    if not p.exists():
        if m in agreed:
            errors.append(f'{m}: missing, though its agreed set is on')
        continue
    new = p.read_text()
    if split and m == SPLIT_FROM:
        old = split_parts(old)[1]
        allowed.append((m, SPLIT_NOW.strip()))
    if m not in agreed and m in ALLOWED_SWAPS and (moved or m != MOVED_FROM):
        was, now = ALLOWED_SWAPS[m]
        head = [l for l in new.split('\n') if l.startswith('import ')]
        if now in head and was not in head and old.split('\n').count(was) == 1:
            old = old.replace(was + '\n', now + '\n', 1)
            allowed.append((m, now))
            if m == MOVED_FROM:
                a, z = old.index('namespace Comparison\n'), old.index('end Comparison\n') + len('end Comparison\n')
                old = old[:a] + old[z:].lstrip('\n')
    if m == 'S03.lean' and moved_s03:
        a, z = s03_block(old)
        old = old[:a] + old[z:]
    if m not in agreed and m in CORRECTED_TEXT and new != old:
        want = old
        for was, now in pairs_of(m, new):
            assert want.count(was) == 1, (m, was)
            want = want.replace(was, now)
        said = [(was, now) for was, now in pairs_of(m, new) if not was.startswith('import ') and was != '  sorry\n']
        has = [new.count(now) == 1 for was, now in said]
        if new != want and not (re.search(r'\bsorry\b', uncomment(old)) and (all(has) or not any(has))):
            errors.append(f'{m}: neither the frozen text nor exactly the corrected text of CORRECTED_TEXT'); continue
        if all(has):  # the statement or definition; imports and proofs go through the general rules below
            for was, now in said:
                old = old.replace(was, now)
            corrected.append(m)
    unc = uncomment(old)
    sorrys = [x.start() for x in re.finditer(r'\bsorry\b', unc)]
    names = [h[1] for h in HEADER.finditer(unc)]
    assert len(sorrys) == len(names), m
    total += len(names)
    segs, prev = [], 0
    for s in sorrys:
        segs.append(old[prev:s]); prev = s + len('sorry')
    segs.append(old[prev:])
    # leading imports: allow extra Lib imports
    ol, nl = segs[0].split('\n'), new.split('\n')
    i = j = 0
    while j < len(nl) and nl[j].startswith('import '):
        if i < len(ol) and nl[j] == ol[i]:
            i += 1
        elif (m, nl[j]) in ALLOWED_IMPORTS and (m, nl[j]) not in allowed:
            allowed.append((m, nl[j]))
        elif not IMPORT_LIB.fullmatch(nl[j]):
            why = 'the line stands there twice' if (m, nl[j]) in by_rule + allowed else statement_import(m, nl[j])
            if why:
                errors.append(f'{m}: import line not allowed: {nl[j]} ({why})')
            else:
                by_rule.append((m, nl[j]))
        j += 1
    rest = '\n'.join(nl[j:])
    seg0 = '\n'.join(ol[i:])
    if not all(ol[k].startswith('import ') for k in range(i)) or any(l.startswith('import ') for l in ol[i:i+1]):
        errors.append(f'{m}: original imports missing or reordered'); continue
    if not rest.startswith(seg0):
        errors.append(f'{m}: text before the first placeholder changed'); continue
    if not names and rest != seg0:  # 23 Dec: until now only the beginning of a file without placeholders was compared
        errors.append(f'{m}: text added after the end: {rest[len(seg0):].strip()[:80]!r}'); continue
    pos = len(seg0)
    for k, name in enumerate(names):
        nxt = segs[k + 1]
        if k + 1 == len(names):
            if not rest.endswith(nxt):
                errors.append(f'{m}: tail after {name} changed'); break
            end = len(rest) - len(nxt)
        else:
            end = rest.find(nxt, pos)
            if end < 0:
                errors.append(f'{m}: text after {name} changed'); break
        proof = rest[pos:end]
        if proof != 'sorry':
            lines = proof.split('\n')
            bad = [l for l in lines[1:] if l.strip() and not l[0].isspace()]
            if bad:
                errors.append(f'{m}: {name}: unindented line in proof: {bad[0][:80]}')
            elif re.search(r'\b(sorry|sorryAx|admit)\b', uncomment(proof)):
                errors.append(f'{m}: {name}: sorry/admit in proof')
            else:
                proved.append(f'IGBlueprint.{name}')
        pos = end + len(nxt)

for m, line in by_rule:  # point 2 of STATEMENT IMPORTS: the imported file itself has no breach
    if any(e.startswith(f'{line[19:]}.lean') for e in errors):
        errors.append(f'{m}: import line not allowed: {line} (the imported file has a breach itself)')

tracked = set(git('ls-files').split()) | set(git('ls-files', '--others', '--exclude-standard').split())
base_files = set(git('ls-tree', '-r', '--name-only', base).split())
import csv
reviewed = {r['theorem']: r for r in csv.DictReader(open(Path(__file__).with_name('external-reviewed.tsv')), delimiter='\t')
            if r['verdict'].strip().upper().startswith('MATCHES')}
_closed = Path(__file__).with_name('external-closed.txt')  # one full name a line; absent = none closed yet
closed = set(_closed.read_text().split()) if _closed.exists() else set()
for f in sorted(tracked - base_files):
    if f.startswith('IGBlueprint/External/') and f.endswith('.lean'):
        # Ahmed, Addendum 2: cited external results as named sorry theorems, each checked by a second reader
        src = uncomment((tree / f).read_text())
        if re.search(r'\b(axiom|admit|opaque|native_decide|implemented_by|extern)\b', src):
            errors.append(f'{f}: axiom/admit/opaque/native_decide in an External file')
        # fewer gaps are right (23 Dec): a file without any `sorry` is proof text and obeys the rule of IGBlueprint/Lib/
        if not re.search(r'\bsorry(Ax)?\b', src):
            continue
        ns = re.search(r'^namespace (\S+)', src, re.M)
        for m in re.finditer(r'^theorem\s+(\S+)', src, re.M):
            full = (ns[1] + '.' if ns else '') + m[1]
            if full in closed and re.search(r'\bsorry(Ax)?\b', re.split(r'^(?:theorem|end)\b', src[m.end():], 1, re.M)[0]):
                errors.append(f'{f}: External theorem {full} is proved since an accepted commit and must not be a gap again')
            if full not in reviewed:
                errors.append(f'{f}: External theorem {full} has no MATCHES verdict in tools/external-reviewed.tsv')
        if re.search(r'^(def|abbrev|instance|attribute|notation|macro|syntax)\b', src, re.M):
            errors.append(f'{f}: only theorems (and their docstrings) belong in an External file')
        continue
    if not (f.startswith('IGBlueprint/Lib/') and f.endswith('.lean')):
        if f.startswith('IGBlueprint/') and not (moved and f == f'IGBlueprint/{MOVED_TO}'
                                                 or moved_s03 and f == f'IGBlueprint/{MOVED_S03}') and not (split and f == f'IGBlueprint/{SPLIT_TO}') and f[12:] not in agreed_new:
            errors.append(f'new file outside IGBlueprint/Lib/ and IGBlueprint/External/: {f}')
        continue
    if re.search(r'\b(axiom|sorry|sorryAx|admit)\b', uncomment((tree / f).read_text())):
        errors.append(f'{f}: axiom/sorry/admit')
# lc-coord2: paper copies (publishers' copyright) are never committed: refuse any .pdf/.txt/.html or papers/ path
for f in sorted(tracked - base_files):
    if f.lower().endswith(('.pdf', '.txt', '.html', '.htm')) or 'papers/' in f or f.startswith('.runner/'):
        errors.append(f'paper or reference copy must not be committed: {f}')
for f in sorted(base_files - set(git('ls-files').split())):
    errors.append(f'file removed or untracked: {f}')

if listing:
    print('\n'.join(proved))
for e in errors:
    print('FROZEN-BREACH', e)
print(f'{len(corrected)} corrected statements: ' + ('; '.join(corrected) or 'none'))
print(f'{len(agreed)} files measured against agreed texts: ' + ('; '.join(sorted(agreed)) or 'none'))
print(f'{len(allowed)} allowed imports: ' + ('; '.join(f'{a} <- {b[19:]}' for a, b in allowed) or 'none'))
print(f'{len(by_rule)} statement imports by the rule of 22 Dec 23:28 UTC: ' + ('; '.join(f'{a} <- {b[19:]}' for a, b in by_rule) or 'none'))
print(f'check-frozen: {len(errors)} breach(es); {len(proved)} of {total} placeholders replaced by proof text (base {base[:8]})')
sys.exit(1 if errors else 0)
