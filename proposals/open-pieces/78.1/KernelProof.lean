import IGBlueprint.S81Ends
import IGBlueprint.S78Annulus
import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.S80Entrance
import IGBlueprint.S77Ordered
import IGBlueprint.S77Support
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.RayFamilies
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.HalfRays
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N22_1FinCode
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N22_1FinExist
import IGBlueprint.Lib.N22_1FinRay
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N26_1FinMain
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N29_5FinLens
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_5FinDisk
import IGBlueprint.Lib.N29_5FinTurn
import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N74_1Ray
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N36_2FinWidDck
import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N29_8NameDefs
import IGBlueprint.Lib.N29_5Crosses
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N15_1Cover
import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N9_8D
import IGBlueprint.Lib.N6_6
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import IGBlueprint.Lib.N29_1RationalTransfer
import IGBlueprint.Lib.N29_1SideEvent
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N40_4FinPrt

section
/-! `experiments` of node 78.1 (lem:annobserver, IG.tex 35486-35720), parts E3-E6: the auxiliaries, the trial map, the open
statements and, without further gaps, `ExperimentsEndWell` (`Root81_2.lean, ebb5942ff60c). over BlockQ2
(`BlockQ2.lean, 9d92dccf5652).

Auxiliaries. Given both paths, the complement is a chain of lenses between neighbouring lines of the two colours. In the chart
`H` of a lens the residual field is the field with two constant boundary values, and the auxiliary of a colour is the flow ray
of that field from the seed, at the angle of its own colour (`RaySample`, `maximal`). Nothing is chosen path by path. They are
sampled independently given the paths, which is the law of two rays of the one residual field only because `Base` asks the two
lens types to differ (two distinct components). With both seeds in one lens the product would be false: the field on two
disjoint disks is correlated. E6 loses nothing, both lens types touch the region of 0.

Trial. `trialMap` is a definition: the observation joins each auxiliary to the tail of its path; the cut is at capacity
`u - cutLevel u D o`, a level read from the observation `o` alone (the stub of that capacity lies in a disk so small against
the region that the modulus exceeds `D`); a failed trial has modulus 0. The level must not look at the paths: "the first
level with a deep stub" would ask the longer stub to fail, which conditions the moving path beyond the stub of the cut and
makes the coupling clause false (IG.tex 35522: capacity cuts, or stopping cuts with the observation held). So the full law,
the success bit, deeper cuts and `EndsBeforePole` are consequences (proved below), not pieces.

E1 and E2. The assembly uses of them only the block Q words for a cut: `marked`, `separated`, `stubMark`, `crossing`,
`logCrossing` and the append identity (`cutProp`, `crossProp`). They are the tools for `Observed.cuts`. The crossing pieces
may touch the stub and each other (lem:singlestub: the CLOSED exterior; `AnnularCut.ordered` asks B in `closure I.strip`):
they do for small `d` (the second line bounces off the first) and for 8/3 < kappa < 4 (a line returns to its own stub). So no
statement here asks a crossing to avoid the stub or the other crossing.

Open pieces and suppliers.
* `geometry_ae`, `retained_measurable`: 77.2 (on main) and `OrderedResampling`. the author (`PairRoot).
* `ends_ae`: from `SingleTips`, `geometry_ae` and Lib/N78_Ends (proof of the author, `EndsAe.lean; not imported
  here: N78_Ends brings S77OrderedData, which repeats names of BlockQ2).
* H(u) = `SingleTips P u`: every piece takes it; the retained levels are `u + s`, `u + t`, the cuts are at `u - k`. Nothing
  here needs single tips at `u = 0`; that is supplied after 77.1, when `n78_1_at` at `u = 0` is `n78_1` by `zero_add`.
* `source_exists` (E3a): the flow rays exist and the lens data is measurable in the paths. 4.x, 22.x, 24.x.
  A member: the paths and two independent fields, each ray a measurable function of paths and field (24.x).
* `trial_measurable` (E3m): the trial is measurable in the source. The cut is unique: the map is normalised, the driver is
  the tip on the lift at which the first crossing lands in the lifted receiver (no normalisation to one turn: the offsets
  are read from the two lines, the winding of a crossing is not), the force is the last contact `O`. 43.5, 77.x.
* `observed_exists` (E4): the jumps, receivers and offsets as one measurable function of the outer paths; local observation
  for either held path; matched receivers. 26.2, 26.6, 29.5-29.8, 30.1, 37.3. A member of `δ`: the disk angles of the ends
  of the receiver arc on their lifts, the jumps of the outer datum read from the two lines, the offsets of the two lifts.
  `Observed.good` is `DecorGood`, which is what the cuts may use of `δ`; `Base` asks a free receiver arc so that it can hold.
  `Observed.cuts`: our E1 (Lib/N78_StubHull) gives the cut, our E2 (Lib/N78_CrossPath.crossing_of_lifts) the crossing from
  the two lifts; the lifts and their order are lem:singlestub and IG.tex 35760-35785.
* `rules` (E5): the two rules and the held-path kernels. 27.1, 27.3-27.5, 28.3, 4.1, 4.5, 4.6.
* `positive` (E6): positive success on every set of data. 27.1, 2.2, 2.3, 77.4, 77.5.

Ranges of kappa. kappa <= 2 and 2 < kappa <= 8/3: the lines are simple. 8/3 < kappa < 4: a whole line may touch itself; only
its lift in a lens or in the strip is simple. Nothing here asks a full path, a crossing piece in the plane or an observed path
to be simple; of the observed path only that the pole is met once (`Base`). A tip is visited twice with probability 0 at a
fixed capacity only: the cut asks `singleTip` at countably many.
Degenerate cases. No lens at a seed, no landing, no stub inside the region: the trial fails (modulus 0, `test = false`). Tip
on an old bank: excluded by `singleTip`. No lens: `auxLaw` is a Dirac mass, so the source still exists. Equal lens types: no
success. All open statements about samples are almost sure; `geometry_ae` too. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The list of experiments -/

/-- Seeds, spot radii, lens type, log branch and receiver arc, for the two colours. `false` is the colour of `x.1`. -/
abbrev Exp := (Bool → ℚ × ℚ) × (Bool → ℚ) × (Bool → Bool) × (Bool → ℤ) × (Bool → ℚ × ℚ)

namespace Exp

def seed (e : Exp) (j : Bool) : ℂ := ((e.1 j).1 : ℝ) + ((e.1 j).2 : ℝ) * Complex.I
def radius (e : Exp) (j : Bool) : ℝ := (e.2.1 j : ℝ)
/-- `true`: the lens between the first path and the second; `false`: between the second and the next copy of the first. -/
def side (e : Exp) (j : Bool) : Bool := e.2.2.1 j
def logSeed (e : Exp) (j : Bool) : ℂ := Complex.log (e.seed j) + (e.2.2.2.1 j : ℝ) * (fullTurn : ℝ) * Complex.I
def arc (e : Exp) (j : Bool) : Set ℝ := Ioo ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ)

end Exp

def pr (x : DirectedPair) (j : Bool) : Curve := if j then x.2 else x.1

/-! ### Auxiliaries -/

def liftA (x : DirectedPair) : Passage := heldLift x.1
def liftB (x : DirectedPair) : Passage := relativeLift (liftA x) x.2

/-- The lens between the two lines which holds the point of logarithm `e.logSeed j`, in the chart where that point has
height 1. So the seed of the ray has height 1 and its window is one window for all `x` (the exhauster of a window is a
choice, so a height which varies with `x` would not give a measurable law). -/
def lensProp (e : Exp) (x : DirectedPair) (j : Bool) (l : Lens) : Prop :=
  (if e.side j then l.incident (liftA x) (liftB x) else l.incident (liftB x) ((liftA x).translate 1)) ∧
    (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧ e.logSeed j ∈ points l.dom

def lensOf (e : Exp) (x : DirectedPair) (j : Bool) : Lens := Classical.epsilon (lensProp e x j)

/-- The seed in the chart of its lens. -/
def chartSeed (e : Exp) (x : DirectedPair) (j : Bool) : ℂ :=
  Classical.epsilon fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j

/-- Boundary values of the residual field in the chart, normalised to the angle of the second colour: `L` on the negative
half line, `R` on the positive one. -/
def bankL (p : PairParameters) (t : Bool) : ℝ := if t then lam p.q else lam p.q - p.r + p.d
def bankR (p : PairParameters) (t : Bool) : ℝ := if t then -lam p.q + p.d else -lam p.q

def lensMean (L R : ℝ) (u : ℂ) : ℝ := R + (L - R) * (u.arg / π)

/-- Angle of the colour `j` in that normalisation. -/
def rayAngle (p : PairParameters) (t j : Bool) : ℝ :=
  if j then 0 else if t then -p.d / chi p.q else (p.r - p.d) / chi p.q

/-- Law of the flow ray from the chart seed, as in the bounded case of `RaySample`. -/
def flowRayLaw (p : PairParameters) (e : Exp) (x : DirectedPair) (j : Bool) : Measure Ray :=
  let u := chartSeed e x j
  (maximal (Seed.flow p.q 0 0) (around hWin u)
    (fun w => lensMean (bankL p (e.side j)) (bankR p (e.side j)) (w + u) +
      rayAngle p (e.side j) j * (Seed.flow p.q 0 0).σ)).map Prod.fst

def auxLaw (p : PairParameters) (e : Exp) (x : DirectedPair) (j : Bool) : Measure Ray :=
  if (∃ l, lensProp e x j l) ∧ IsProbabilityMeasure (flowRayLaw p e x j) then flowRayLaw p e x j
  else Measure.dirac default

/-- Positive real half line of the chart for the lines `(first, side true)` and `(second, side false)`. -/
def landsAt (e : Exp) (x : DirectedPair) (j : Bool) (γ : Ray) (y : ℝ) : Prop :=
  (if e.side j ≠ j then 0 < y else y < 0) ∧ Ray.lands hWin (chartSeed e x j) γ (realPt y)

/-- The auxiliary in the sphere, from its seed to the point where it meets its line. -/
def auxPath (e : Exp) (x : DirectedPair) (j : Bool) (γ : Ray) : Curve :=
  (Ray.limitPath hWin (chartSeed e x j) γ).map (atInfinity (lensOf e x j).project)

def rayOf (γ : Ray × Ray) (j : Bool) : Ray := if j then γ.2 else γ.1

def aux (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Curve := auxPath e x j (rayOf γ j)

/-- Time on its path at which the auxiliary arrives. -/
def arrive (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : ℝ :=
  (pr x j).firstTime {(aux e x γ j).finish}

/-- The observed line: the auxiliary and then the tail of its path. -/
def line (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Curve :=
  (aux e x γ j).join ((pr x j).part (arrive e x γ j) 1)

/-! ### The simple end of an auxiliary -/

/-- `c` is simple from the time `σ` on and does not come back to its initial piece. -/
def simpleFrom (c : Curve) (σ : ℝ) : Prop :=
  σ ∈ Ioo (0 : ℝ) 1 ∧ InjOn c.run (Icc σ 1) ∧ Disjoint (c.run '' Ico 0 σ) (c.run '' Icc σ 1)

/-- What is asked of an auxiliary ray. For `8/3 < kappa < 4` a flow line from an interior point touches itself at every
scale at its start, so the whole path is not asked to be simple (IG.tex, after the initial exit: a slit or a Jordan loop
with attached simple arc). -/
def simpleEnd (c : Curve) : Prop := ∃ σ, simpleFrom c σ

lemma simpleFrom.mono {c : Curve} {σ τ : ℝ} (h : simpleFrom c σ) (hστ : σ ≤ τ) (hτ : τ < 1) : simpleFrom c τ := by
  obtain ⟨hσ, hinj, hd⟩ := h
  refine ⟨⟨hσ.1.trans_le hστ, hτ⟩, hinj.mono (Icc_subset_Icc_left hστ), Set.disjoint_left.2 ?_⟩
  rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
  have hs' : s ∈ Icc σ 1 := ⟨hστ.trans hs.1, hs.2⟩
  by_cases hts : σ ≤ t
  · have := hinj hs' ⟨hts, ht.2.le.trans hτ.le⟩ e
    exact absurd (this ▸ hs.1) (not_le.2 ht.2)
  · exact Set.disjoint_left.1 hd ⟨t, ⟨ht.1, not_le.1 hts⟩, rfl⟩ ⟨s, hs', e⟩

/-- The form in which `simpleFrom` is used: a time of the end is met by no other time. -/
lemma simpleFrom.inj {c : Curve} {σ : ℝ} (h : simpleFrom c σ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc σ 1, c.run t = c.run s → t = s := by
  intro t ht s hs e
  by_cases hts : σ ≤ t
  · exact h.2.1 ⟨hts, ht.2⟩ hs e
  · exact (Set.disjoint_left.1 h.2.2 ⟨t, ⟨ht.1, not_le.1 hts⟩, rfl⟩ ⟨s, hs, e.symm⟩).elim

/-- The time from which the trial takes its auxiliary: the first rational of a fixed enumeration from which the curve is
simple. A countable choice, so it is measurable in the curve. -/
def endTime (c : Curve) : ℝ :=
  if h : ∃ n : ℕ, simpleFrom c (Denumerable.ofNat ℚ n : ℚ) then ((Denumerable.ofNat ℚ (Nat.find h) : ℚ) : ℝ) else 1 / 2

lemma endTime_spec {c : Curve} (h : simpleEnd c) : simpleFrom c (endTime c) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hσ.1.2
  have hn : ∃ n : ℕ, simpleFrom c (Denumerable.ofNat ℚ n : ℚ) :=
    ⟨@Encodable.encode ℚ Denumerable.toEncodable q,
      by rw [Denumerable.ofNat_encode]; exact hσ.mono hq1.le hq2⟩
  unfold endTime
  rw [dif_pos hn]
  exact Nat.find_spec hn

lemma simple_of_injOn {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval) :
    (Curve.ofFun F).Simple := by
  obtain ⟨φ, -, -, -, -, -, h5, h6⟩ := Lib.N11_1FinFin.clock_exists hF
  intro t ht t' ht' e
  obtain ⟨s, hs, rfl⟩ := h5 t ht
  obtain ⟨s', hs', rfl⟩ := h5 t' ht'
  rw [h6 s hs, h6 s' hs'] at e
  rw [hi hs hs' e]

/-! ### The auxiliary of the trial

`OuterTrial.success` asks a simple curve from the seed of the observation to the receiver path. The ray need not be simple
near the seed, and the seed of the observation must not depend on the ray (`OuterTrial.gaussianAfter` conditions on the
observation). So the trial takes a curve made of segments with rational vertices from the seed, joined to the simple end
of the ray. -/

/-- The first time at which `c` is on the arc `F`. -/
def meetTime (c F : ℝ → Sph) : ℝ := sInf (unitInterval ∩ c ⁻¹' (F '' unitInterval))

/-- The parameter of `F` at that point. -/
def meetPar (c F : ℝ → Sph) : ℝ := Function.invFunOn F unitInterval (c (meetTime c F))

/-- `c` up to its first meeting with `F`, then `F` from that point on. -/
def splice (c F : ℝ → Sph) (s : ℝ) : Sph :=
  if s * (meetTime c F + (1 - meetPar c F)) ≤ meetTime c F then c (s * (meetTime c F + (1 - meetPar c F)))
  else F (meetPar c F + (s * (meetTime c F + (1 - meetPar c F)) - meetTime c F))

lemma splice_spec {c F : ℝ → Sph} (hc : ContinuousOn c unitInterval) (hci : InjOn c unitInterval)
    (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval)
    (hm : ∃ t ∈ unitInterval, c t ∈ F '' unitInterval) (hne : c 0 ≠ F 1) :
    ContinuousOn (splice c F) unitInterval ∧ InjOn (splice c F) unitInterval ∧ splice c F 0 = c 0 ∧
      splice c F 1 = F 1 ∧ ∀ s ∈ unitInterval, splice c F s ∈ c '' unitInterval ∨ splice c F s ∈ F '' unitInterval := by
  set a := meetTime c F with had
  set b := meetPar c F with hbd
  have hS : IsClosed (unitInterval ∩ c ⁻¹' (F '' unitInterval)) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn hF).isClosed
  have hbdd : BddBelow (unitInterval ∩ c ⁻¹' (F '' unitInterval)) := ⟨0, fun t ht => ht.1.1⟩
  have ha : a ∈ unitInterval ∩ c ⁻¹' (F '' unitInterval) := by
    obtain ⟨t, ht, h⟩ := hm
    exact hS.csInf_mem ⟨t, ht, h⟩ hbdd
  have hex : ∃ t ∈ unitInterval, F t = c a := ha.2
  have hbI : b ∈ unitInterval := Function.invFunOn_mem hex
  have hFb : F b = c a := Function.invFunOn_eq hex
  have hfirst : ∀ t ∈ unitInterval, t < a → c t ∉ F '' unitInterval :=
    fun t ht hlt h => not_le.2 hlt (csInf_le hbdd ⟨ht, h⟩)
  obtain ⟨⟨ha0, ha1⟩, -⟩ := ha
  obtain ⟨hb0, hb1⟩ := hbI
  set L := a + (1 - b) with hLd
  have hL : 0 < L := by
    refine lt_of_le_of_ne (by linarith) fun h => hne ?_
    have e1 : a = 0 := by linarith
    have e2 : b = 1 := by linarith
    rw [e2, e1] at hFb
    exact hFb.symm
  set G : ℝ → Sph := fun u => if u ≤ a then c u else F (b + (u - a)) with hGd
  have hsp : splice c F = fun s => G (s * L) := rfl
  have hshift : ∀ u, a ≤ u → u ≤ L → b + (u - a) ∈ unitInterval :=
    fun u h1 h2 => ⟨by linarith, by linarith⟩
  have hcI : ∀ u, 0 ≤ u → u ≤ a → u ∈ unitInterval := fun u h1 h2 => ⟨h1, h2.trans ha1⟩
  have haL : a ≤ L := by linarith
  have hG2 : ∀ u, a ≤ u → G u = F (b + (u - a)) := by
    intro u hu
    rcases hu.eq_or_lt with h | h
    · subst h
      simp only [hGd, le_refl, if_true, sub_self, add_zero]
      exact hFb.symm
    · exact if_neg (not_le.2 h)
  have hGc : ContinuousOn G (Icc 0 L) := by
    rw [← Icc_union_Icc_eq_Icc ha0 haL]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hc.mono (Icc_subset_Icc_right ha1)).congr fun u hu => if_pos hu.2
    · refine ContinuousOn.congr (hF.comp (by fun_prop) fun u hu => hshift u hu.1 hu.2) fun u hu => ?_
      exact hG2 u hu.1
  have hmix : ∀ u v, 0 ≤ u → u ≤ a → a < v → v ≤ L → G u ≠ G v := by
    intro u v hu0 hua hav hvL h
    rw [hG2 v hav.le, show G u = c u from if_pos hua] at h
    have hmem : c u ∈ F '' unitInterval := ⟨_, hshift v hav.le hvL, h.symm⟩
    have hua' : u = a := le_antisymm hua (not_lt.1 fun hlt => hfirst u (hcI u hu0 hua) hlt hmem)
    rw [hua', ← hFb] at h
    have := hFi ⟨hb0, hb1⟩ (hshift v hav.le hvL) h
    linarith
  have hGi : InjOn G (Icc 0 L) := by
    intro u hu v hv h
    rcases le_or_gt u a with h1 | h1 <;> rcases le_or_gt v a with h2 | h2
    · rw [show G u = c u from if_pos h1, show G v = c v from if_pos h2] at h
      exact hci (hcI u hu.1 h1) (hcI v hv.1 h2) h
    · exact absurd h (hmix u v hu.1 h1 h2 hv.2)
    · exact absurd h.symm (hmix v u hv.1 h2 h1 hu.2)
    · rw [hG2 u h1.le, hG2 v h2.le] at h
      have := hFi (hshift u h1.le hu.2) (hshift v h2.le hv.2) h
      linarith
  have hmaps : MapsTo (fun s : ℝ => s * L) unitInterval (Icc 0 L) :=
    fun s hs => ⟨mul_nonneg hs.1 hL.le, mul_le_of_le_one_left hL.le hs.2⟩
  rw [hsp]
  refine ⟨hGc.comp (by fun_prop) hmaps, ?_, ?_, ?_, ?_⟩
  · exact hGi.comp (fun s _ t _ h => mul_right_cancel₀ hL.ne' h) hmaps
  · show G (0 * L) = c 0
    rw [zero_mul]
    exact if_pos ha0
  · show G (1 * L) = F 1
    rw [one_mul, hG2 L haL]
    congr 1
    linarith
  · intro s hs
    have hu := hmaps hs
    rcases le_or_gt (s * L) a with h | h
    · exact Or.inl ⟨_, hcI _ hu.1 h, (if_pos h).symm⟩
    · exact Or.inr ⟨_, hshift _ h.le hu.2, (hG2 _ h.le).symm⟩

/-- The segment from `p` to `q`. -/
def seg (p q : ℂ) (t : ℝ) : Sph := pt (p + (t : ℂ) * (q - p))

lemma continuous_seg (p q : ℂ) : Continuous (seg p q) := by
  unfold seg
  exact (show Continuous pt from OnePoint.continuous_coe).comp (by fun_prop)

lemma injective_seg {p q : ℂ} (h : p ≠ q) : Function.Injective (seg p q) := by
  intro s t e
  have e' : p + (s : ℂ) * (q - p) = p + (t : ℂ) * (q - p) := OnePoint.coe_injective e
  exact_mod_cast mul_right_cancel₀ (sub_ne_zero.2 h.symm) (add_left_cancel e')

lemma seg_mem {p q : ℂ} {t : ℝ} (ht : t ∈ unitInterval) : seg p q t ∈ pt '' segment ℝ p q := by
  refine ⟨_, ?_, rfl⟩
  rw [segment_eq_image']
  exact ⟨t, ht, show p + t • (q - p) = p + (t : ℂ) * (q - p) by rw [Complex.real_smul]⟩

/-- The vertices: the seed `a`, the rational points of `l`, then `z`. -/
def vert (a z : ℂ) (l : List (ℚ × ℚ)) : ℕ → ℂ
  | 0 => a
  | i + 1 => (l[i]?).elim z fun q => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I

/-- The simple curve in the union of the first `n + 1` segments. -/
def chain (w : ℕ → ℂ) : ℕ → ℝ → Sph
  | 0 => seg (w 0) (w 1)
  | n + 1 => if w (n + 1) = w (n + 2) then chain w n else splice (chain w n) (seg (w (n + 1)) (w (n + 2)))

lemma chain_spec (w : ℕ → ℂ) (U : Set ℂ) (n : ℕ) (hne : ∀ i ≤ n, w (i + 1) ≠ w 0)
    (hU : ∀ i ≤ n, segment ℝ (w i) (w (i + 1)) ⊆ U) :
    ContinuousOn (chain w n) unitInterval ∧ InjOn (chain w n) unitInterval ∧ chain w n 0 = pt (w 0) ∧
      chain w n 1 = pt (w (n + 1)) ∧ ∀ s ∈ unitInterval, chain w n s ∈ pt '' U := by
  induction n with
  | zero =>
    refine ⟨(continuous_seg _ _).continuousOn, (injective_seg (hne 0 le_rfl).symm).injOn, ?_, ?_,
      fun s hs => image_mono (hU 0 le_rfl) (seg_mem hs)⟩
    · simp [chain, seg]
    · simp [chain, seg]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (fun i hi => hne i (hi.trans n.le_succ))
      (fun i hi => hU i (hi.trans n.le_succ))
    by_cases hw : w (n + 1) = w (n + 2)
    · have e : chain w (n + 1) = chain w n := if_pos hw
      rw [e]
      exact ⟨h1, h2, h3, h4.trans (by rw [hw]), h5⟩
    · have e : chain w (n + 1) = splice (chain w n) (seg (w (n + 1)) (w (n + 2))) := if_neg hw
      have hm : ∃ t ∈ unitInterval, chain w n t ∈ seg (w (n + 1)) (w (n + 2)) '' unitInterval :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [h4]; simp [seg]⟩
      have h0 : chain w n 0 ≠ seg (w (n + 1)) (w (n + 2)) 1 := by
        rw [h3]
        intro h
        exact hne (n + 1) le_rfl (by
          have h' : w 0 = w (n + 1) + ((1 : ℝ) : ℂ) * (w (n + 2) - w (n + 1)) := OnePoint.coe_injective h
          rw [h']; push_cast; ring)
      obtain ⟨a1, a2, a3, a4, a5⟩ := splice_spec h1 h2 (continuous_seg _ _).continuousOn
        (injective_seg hw).injOn hm h0
      rw [e]
      refine ⟨a1, a2, a3.trans h3, a4.trans (by simp [seg]), fun s hs => ?_⟩
      rcases a5 s hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
      · rw [← h]; exact h5 t ht
      · rw [← h]; exact image_mono (hU (n + 1) le_rfl) (seg_mem ht)

/-- Where the auxiliary of the trial may go: the window, off the two paths. -/
def auxRoom (e : Exp) (x : DirectedPair) (j : Bool) : Set ℂ :=
  Metric.ball (e.seed j) (e.radius j) ∩ pt ⁻¹' (x.1.trace ∪ x.2.trace)ᶜ

/-- The list `l` gives segments which stay in the room. -/
def admissible (e : Exp) (x : DirectedPair) (j : Bool) (z : ℂ) (l : List (ℚ × ℚ)) : Prop :=
  (∀ i ≤ l.length, vert (e.seed j) z l (i + 1) ≠ e.seed j) ∧
    ∀ i ≤ l.length, segment ℝ (vert (e.seed j) z l i) (vert (e.seed j) z l (i + 1)) ⊆ auxRoom e x j

/-- The simple end of the ray, from its point at `endTime`. -/
def endPath (r : Curve) (t : ℝ) : Sph := r.run (endTime r + (1 - endTime r) * t)

/-- The auxiliary of the trial: the first admissible list of rational vertices, then the simple end of the ray. -/
def auxTrial (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Curve :=
  let r := aux e x γ j
  let z := value (r.run (endTime r))
  if h : ∃ n : ℕ, admissible e x j z (Denumerable.ofNat (List (ℚ × ℚ)) n) then
    let l := Denumerable.ofNat (List (ℚ × ℚ)) (Nat.find h)
    Curve.ofFun (splice (chain (vert (e.seed j) z l) l.length) (endPath r))
  else r

lemma dense_gaussian : DenseRange fun q : ℚ × ℚ => ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I := by
  have h : DenseRange (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have h' := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h Complex.equivRealProdCLM.symm.continuous
  convert h' using 1
  funext q
  apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]

/-- A rational point near `p` which is not `a`. -/
lemma exists_gaussian_near (p a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℚ × ℚ, dist (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) p < δ ∧
      ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I ≠ a := by
  have hne : (Metric.ball p δ \ {a}).Nonempty := by
    by_cases h : a = p
    · refine ⟨p + (δ / 2 : ℝ), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [h, mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact (by linarith : δ / 2 ≠ 0)
    · exact ⟨p, Metric.mem_ball_self hδ, fun e => h e.symm⟩
  obtain ⟨q, hq⟩ := dense_gaussian.exists_mem_open (Metric.isOpen_ball.sdiff isClosed_singleton) hne
  exact ⟨q, hq.1, hq.2⟩

/-- A path in an open set, from `a`, is followed by segments with rational vertices inside the set. -/
lemma exists_vertices {U : Set ℂ} (hU : IsOpen U) {f : ℝ → ℂ} {σ : ℝ} (hσ : 0 < σ) (hf : ContinuousOn f (Icc 0 σ))
    (hfU : MapsTo f (Icc 0 σ) U) (hne : f σ ≠ f 0) :
    ∃ l : List (ℚ × ℚ), (∀ i ≤ l.length, vert (f 0) (f σ) l (i + 1) ≠ f 0) ∧
      ∀ i ≤ l.length, segment ℝ (vert (f 0) (f σ) l i) (vert (f 0) (f σ) l (i + 1)) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image_of_continuousOn hf).exists_thickening_subset_open hU hfU.image_subset
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hf)
    (δ / 4) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (σ / η)
  set t : ℕ → ℝ := fun i => σ * i / (n + 1 : ℕ) with ht
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast n.succ_pos
  have htI : ∀ i ≤ n + 1, t i ∈ Icc 0 σ := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    simp only [ht]
    rw [div_le_iff₀ hN]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hσ.le
  have hstep : ∀ i ≤ n, dist (f (t (i + 1))) (f (t i)) < δ / 4 := by
    intro i hi
    refine huc _ (htI _ (by omega)) _ (htI _ (by omega)) ?_
    have e : t (i + 1) - t i = σ / (n + 1 : ℕ) := by simp only [ht]; push_cast; ring
    rw [Real.dist_eq, e, abs_of_pos (div_pos hσ hN), div_lt_iff₀ hN]
    rw [div_lt_iff₀ hη] at hn
    push_cast
    nlinarith
  choose q hq hqa using fun i : ℕ => exists_gaussian_near (f (t (i + 1))) (f 0) (show 0 < δ / 4 by linarith)
  set l : List (ℚ × ℚ) := (List.range n).map q with hl
  have hlen : l.length = n := by simp [hl]
  have hmid : ∀ i < n, vert (f 0) (f σ) l (i + 1)
      = (((q i).1 : ℝ) : ℂ) + (((q i).2 : ℝ) : ℂ) * Complex.I := by
    intro i hi
    have : l[i]? = some (q i) := by simp [hl, hi]
    simp only [vert, this, Option.elim_some]
  have hlast : vert (f 0) (f σ) l (n + 1) = f σ := by
    have : l[n]? = none := by simp [hl]
    simp only [vert, this, Option.elim_none]
  have htlast : t (n + 1) = σ := by simp only [ht]; field_simp
  have ht0 : t 0 = 0 := by simp [ht]
  have hnear : ∀ i ≤ n + 1, dist (vert (f 0) (f σ) l i) (f (t i)) < δ / 2 := by
    intro i hi
    rcases i with - | i
    · rw [ht0]; show dist (f 0) (f 0) < δ / 2; rw [dist_self]; linarith
    · rcases (Nat.succ_le_succ_iff.1 hi).eq_or_lt with h | h
      · rw [h, hlast, htlast, dist_self]; linarith
      · rw [hmid i h]; exact (hq i).trans (by linarith)
  refine ⟨l, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hlen] at hi
    rcases hi.eq_or_lt with h | h
    · rw [h, hlast]; exact hne
    · rw [hmid i h]; exact hqa i
  · rw [hlen] at hi
    have h1 : vert (f 0) (f σ) l i ∈ Metric.ball (f (t i)) δ :=
      Metric.mem_ball.2 ((hnear i (by omega)).trans (by linarith))
    have h2 : vert (f 0) (f σ) l (i + 1) ∈ Metric.ball (f (t i)) δ := by
      refine Metric.mem_ball.2 ?_
      have a1 := hnear (i + 1) (by omega)
      have a2 := hstep i hi
      have a3 := dist_triangle (vert (f 0) (f σ) l (i + 1)) (f (t (i + 1))) (f (t i))
      linarith
    refine ((convex_ball _ _).segment_subset h1 h2).trans (Subset.trans (fun y hy => ?_) hsub)
    exact Metric.mem_thickening_iff.2 ⟨_, ⟨_, htI i (by omega), rfl⟩, hy⟩

lemma auxTrial_spec {e : Exp} {x : DirectedPair} {γ : Ray × Ray} {j : Bool} (h1 : simpleEnd (aux e x γ j))
    (h2 : (aux e x γ j).start = pt (e.seed j))
    (h3 : (aux e x γ j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))))
    (h6 : e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))))
    (h4 : (aux e x γ j).finish ∈ (pr x j).trace)
    (h5 : Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (x.1.trace ∪ x.2.trace)) :
    (auxTrial e x γ j).Simple ∧
      (auxTrial e x γ j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
      (auxTrial e x γ j).start = pt (e.seed j) ∧ (auxTrial e x γ j).finish ∈ (pr x j).trace ∧
      Disjoint ((auxTrial e x γ j).trace \ {(auxTrial e x γ j).finish}) (x.1.trace ∪ x.2.trace) := by
  obtain ⟨hσ, hinj, hd⟩ := endTime_spec h1
  set r := aux e x γ j with hr
  set σ := endTime r with hσd
  set z := value (r.run σ) with hzd
  have hwin : points (win (Metric.ball (e.seed j) (e.radius j))) = Metric.ball (e.seed j) (e.radius j) :=
    Metric.isOpen_ball.interior_eq
  unfold onSphere at h3 ⊢
  rw [hwin] at h3 h6 ⊢
  have hrc : Continuous r.run := Lib.N17_2Window.continuous_run r
  have hcl : IsClosed (x.1.trace ∪ x.2.trace) :=
    (isCompact_Icc.image (Lib.N17_2Window.continuous_run x.1)).isClosed.union
      (isCompact_Icc.image (Lib.N17_2Window.continuous_run x.2)).isClosed
  have hRo : IsOpen (auxRoom e x j) :=
    Metric.isOpen_ball.inter (hcl.isOpen_compl.preimage (show Continuous pt from OnePoint.continuous_coe))
  have h0σ : r.run 0 ≠ r.run σ := fun h =>
    Set.disjoint_left.1 hd ⟨0, ⟨le_rfl, hσ.1⟩, rfl⟩ ⟨σ, ⟨le_rfl, hσ.2.le⟩, h.symm⟩
  -- every time before 1 is in the room
  have hroom : ∀ u ∈ Ico (0 : ℝ) 1, r.run u ∈ pt '' auxRoom e x j := by
    intro u hu
    have hne : r.run u ≠ r.finish := by
      intro h
      by_cases huσ : σ ≤ u
      · exact hu.2.ne (hinj ⟨huσ, hu.2.le⟩ ⟨hσ.2.le, le_rfl⟩ h)
      · exact Set.disjoint_left.1 hd ⟨u, ⟨hu.1, not_le.1 huσ⟩, rfl⟩ ⟨1, ⟨hσ.2.le, le_rfl⟩, h.symm⟩
    have hoff : r.run u ∉ x.1.trace ∪ x.2.trace :=
      Set.disjoint_left.1 h5 ⟨⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩, hne⟩
    have hball : r.run u ∈ pt '' Metric.ball (e.seed j) (e.radius j) := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]; exact ⟨_, h6, h2.symm⟩
      · exact h3 ⟨u, ⟨h, hu.2⟩, rfl⟩
    obtain ⟨y, hy, hyu⟩ := hball
    exact ⟨y, ⟨hy, show pt y ∉ _ from hyu ▸ hoff⟩, hyu⟩
  have hval : ∀ u ∈ Ico (0 : ℝ) 1, pt (value (r.run u)) = r.run u ∧ value (r.run u) ∈ auxRoom e x j := by
    intro u hu
    obtain ⟨y, hy, h⟩ := hroom u hu
    rw [← h]
    exact ⟨rfl, hy⟩
  have h00 : value (r.run 0) = e.seed j := by
    rw [show r.run 0 = pt (e.seed j) from h2]
    rfl
  have hzpt : pt z = r.run σ := (hval σ ⟨hσ.1.le, hσ.2⟩).1
  have hex : ∃ n : ℕ, admissible e x j z (Denumerable.ofNat (List (ℚ × ℚ)) n) := by
    set f : ℝ → ℂ := fun u => value (r.run u) with hfd
    have hsub : Icc (0 : ℝ) σ ⊆ Ico 0 1 := fun u hu => ⟨hu.1, hu.2.trans_lt hσ.2⟩
    have hf : ContinuousOn f (Icc 0 σ) := by
      rw [(show Topology.IsOpenEmbedding (fun w : ℂ => pt w) from
        OnePoint.isOpenEmbedding_coe).isEmbedding.isInducing.continuousOn_iff]
      exact hrc.continuousOn.congr fun u hu => (hval u (hsub hu)).1
    have hfne : f σ ≠ f 0 := by
      intro h
      refine h0σ ?_
      rw [← (hval 0 ⟨le_rfl, one_pos⟩).1, ← hzpt]
      exact congrArg pt h.symm
    obtain ⟨l, hl1, hl2⟩ := exists_vertices hRo hσ.1 hf (fun u hu => (hval u (hsub hu)).2) hfne
    rw [show f 0 = e.seed j from h00] at hl1 hl2
    refine ⟨@Encodable.encode _ Denumerable.toEncodable l, ?_⟩
    rw [Denumerable.ofNat_encode]
    exact ⟨hl1, hl2⟩
  set l := Denumerable.ofNat (List (ℚ × ℚ)) (Nat.find hex) with hld
  have hT : auxTrial e x γ j = Curve.ofFun (splice (chain (vert (e.seed j) z l) l.length) (endPath r)) := by
    unfold auxTrial
    exact dif_pos hex
  obtain ⟨hl1, hl2⟩ : admissible e x j z l := Nat.find_spec hex
  obtain ⟨c1, c2, c3, c4, c5⟩ := chain_spec (vert (e.seed j) z l) (auxRoom e x j) l.length hl1 hl2
  have hlast : vert (e.seed j) z l (l.length + 1) = z := by
    simp [vert]
  rw [hlast] at c4
  have hmaps : MapsTo (fun t : ℝ => σ + (1 - σ) * t) unitInterval (Icc σ 1) := by
    intro t ht
    have a1 : 0 ≤ (1 - σ) * t := mul_nonneg (by linarith [hσ.2]) ht.1
    have a2 : (1 - σ) * t ≤ 1 - σ := mul_le_of_le_one_right (by linarith [hσ.2]) ht.2
    exact ⟨by linarith, by linarith⟩
  have hEc : ContinuousOn (endPath r) unitInterval :=
    (hrc.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hEi : InjOn (endPath r) unitInterval :=
    hinj.comp (fun a _ b _ h => mul_left_cancel₀ (by linarith [hσ.2] : (1 - σ) ≠ 0) (add_left_cancel h)) hmaps
  have hE0 : endPath r 0 = pt z := by
    rw [hzpt]
    exact congrArg r.run (show σ + (1 - σ) * 0 = σ by ring)
  have hE1 : endPath r 1 = r.finish := congrArg r.run (show σ + (1 - σ) * 1 = 1 by ring)
  have hmeet : ∃ t ∈ unitInterval, chain (vert (e.seed j) z l) l.length t ∈ endPath r '' unitInterval :=
    ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩, by rw [c4, hE0]⟩
  have hne : chain (vert (e.seed j) z l) l.length 0 ≠ endPath r 1 := by
    rw [c3, hE1]
    intro h
    exact Set.disjoint_left.1 hd ⟨0, ⟨le_rfl, hσ.1⟩, show r.run 0 = r.finish from h2.trans h⟩
      ⟨1, ⟨hσ.2.le, le_rfl⟩, rfl⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := splice_spec c1 c2 hEc hEi hmeet hne
  set G := splice (chain (vert (e.seed j) z l) l.length) (endPath r) with hGd
  have hGroom : ∀ s ∈ unitInterval, s ≠ 1 → G s ∈ pt '' auxRoom e x j := by
    intro s hs hs1
    rcases a5 s hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · rw [← h]; exact c5 t ht
    · have ht1 : t ≠ 1 := by
        intro h'
        refine hs1 (a2 hs ⟨zero_le_one, le_rfl⟩ ?_)
        rw [← h, h', a4]
      rw [← h]
      refine hroom _ ⟨le_trans hσ.1.le (hmaps ht).1, lt_of_le_of_ne (hmaps ht).2 fun h' => ht1 ?_⟩
      have : (1 - σ) * t = (1 - σ) * 1 := by linarith
      exact mul_left_cancel₀ (by linarith [hσ.2] : (1 - σ) ≠ 0) this
  obtain ⟨φ, -, -, -, p0, p1, p5, p6⟩ := Lib.N11_1FinFin.clock_exists a1
  have hstart : (Curve.ofFun G).start = pt (e.seed j) := by
    have := p6 0 ⟨le_rfl, zero_le_one⟩
    rw [p0] at this
    exact this.trans (a3.trans c3)
  have hfin : (Curve.ofFun G).finish = r.finish := by
    have := p6 1 ⟨zero_le_one, le_rfl⟩
    rw [p1] at this
    exact this.trans (a4.trans hE1)
  have hrun : ∀ t ∈ unitInterval, t ≠ 1 → (Curve.ofFun G).run t ∈ pt '' auxRoom e x j := by
    intro t ht ht1
    obtain ⟨s, hs, hst⟩ := p5 t ht
    rw [← hst, p6 s hs]
    refine hGroom s hs fun h => ht1 ?_
    rw [← hst, h, p1]
  rw [hT]
  refine ⟨simple_of_injOn a1 a2, ?_, hstart, hfin ▸ h4, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    exact image_mono (fun w hw => hw.1) (hrun t ⟨ht.1.le, ht.2.le⟩ ht.2.ne)
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨⟨t, ht, rfl⟩, hy⟩
    have ht1 : t ≠ 1 := fun h => hy (by rw [h]; rfl)
    obtain ⟨w, hw, h⟩ := hrun t ht ht1
    rw [← h]
    exact hw.2

/-! ### The observation -/

/-- What is not read off directly: receiver ends, jumps of the outer datum, offsets. -/
abbrev Dec := (Bool → ℝ × ℝ) × Marks × (Bool → ℤ)

abbrev Marking := Exp → Curve × Curve → Dec

/-- What E4 supplies. `dec`: the marks of the outer paths. `field`: a sampler of the regular disk field of the cut
region, from the cut, the two paths and one uniform number. It is read on success only. A member: the Borel
isomorphism turns the number into independent Gaussians, and the sampler is the Gaussian field in the complement of the
two paths in the region, with the boundary values of the flow lines (26.2, 26.6). -/
structure Decor where
  dec : Marking
  field : AnnularCut × DirectedPair × ℝ → PlaneField

instance : CoeFun Decor (fun _ => Marking) := ⟨Decor.dec⟩

def obs (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : OuterObservation :=
  let m := (line e x γ false, line e x γ true)
  ⟨m, (δ e m).1, (δ e m).2.1, (δ e m).2.2, e.seed, fun j => (e.seed j, e.radius j)⟩

/-- The success conditions which do not concern the cut and do not depend on `δ` (IG.tex 35393-35484). The region of the
observation depends on the two lines only. The order of the two observed lines is not asked apart: their tails are tails of
`x.1` and `x.2`, ordered by the third clause. An observed line starts at its seed, so it has no lift in the sense of
`Passage.lifts` (a line from 0 to infinity). -/
def Base (e : Exp) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  let U := connectedComponentIn (((line e x γ false).trace ∪ (line e x γ true).trace)ᶜ) (pt 0)
  x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧ orderedLifts (liftA x) (liftB x) x ∧
  e.side false ≠ e.side true ∧
  Disjoint (aux e x γ false).trace (aux e x γ true).trace ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool, (∃ l, lensProp e x j l) ∧ (∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j) ∧
    (∃ y, landsAt e x j (rayOf γ j) y ∧ (aux e x γ j).finish = pt ((lensOf e x j).project (y : ℂ))) ∧
    simpleEnd (aux e x γ j) ∧ (aux e x γ j).start = pt (e.seed j) ∧
    (aux e x γ j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
    e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    (aux e x γ j).finish ∈ (pr x j).trace ∧
    Disjoint ((aux e x γ j).trace \ {(aux e x γ j).finish}) (x.1.trace ∪ x.2.trace) ∧
    (line e x γ j).finish = pole ∧ (line e x γ j).times pole = {1} ∧
    (pr x j).run '' Ico 0 (arrive e x γ j) ⊆ U ∧
    (aux e x γ j).finish ∈ (line e x γ j).run '' e.arc j ∧
    (∀ τ ∈ unitInterval, (pr x j).run τ ∈ (line e x γ j).run '' e.arc j → ∀ i : Bool,
      ((pr x j).part τ 1).trace ∩ (aux e x γ i).trace ⊆ {(aux e x γ i).finish}) ∧
    -- the receiver arc is a free arc of the boundary of the region
    Icc ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ) ⊆ Ioo 0 1 ∧
    Disjoint ((line e x γ j).run '' e.arc j) (line e x γ (!j)).trace ∧
    (∀ τ ∈ e.arc j, (line e x γ j).times ((line e x γ j).run τ) = {τ}) ∧
    (line e x γ j).run '' e.arc j ⊆ frontier U ∧
    -- the whole initial portion of the line, up to the end of the arc, is in the disk of the seed (IG.tex, before
    -- lem:annobserver)
    (line e x γ j).run '' Icc 0 ((e.2.2.2.2 j).2 : ℝ) ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j)))

/-! ### The cut -/

def crossProp (I : AnnularCut) (x : DirectedPair) (B : DirectedPair) : Prop :=
  I.crossing B ∧ pole ∉ B.1.trace ∧ pole ∉ B.2.trace ∧ logCrossing I false x.1 B.1 ∧ logCrossing I true x.2 B.2 ∧
    (let A := B.1.map (I.logPoint ∘ value)
     let A' := B.2.map (I.logPoint ∘ value)
     let C := I.outer.append (A, A')
     C.1 = x.1.after (x.1.through {A.start}) ∧ C.2 = x.2.after (x.2.through {A'.start}))

instance : Nonempty AnnularCut :=
  ⟨⟨⟨(default, default), fun _ => (0, 0), [], fun _ => 0, fun _ => 0, fun _ => (0, 0)⟩, default, 0, 0, 0, 0⟩⟩

/-- What the cut at capacity `s` must be. The driver has no prescribed turn: the offsets of
the observation are given, and `crossing` (the first path lands in the lifted receiver) fixes the lift of the tip. -/
def cutProp (o : OuterObservation) (x : DirectedPair) (s : ℝ) (I : AnnularCut) : Prop :=
  I.outer = o ∧ I.stub = orderedPrefix x.1 s ∧ I.time = s ∧ I.marked ∧ I.separated ∧ I.stubMark ∧
    ∃ B, crossProp I x B

def cut (o : OuterObservation) (x : DirectedPair) (s : ℝ) : AnnularCut :=
  Classical.epsilon (cutProp o x s)

def stubHull (A : Curve) : Set Sph := (connectedComponentIn A.traceᶜ pole)ᶜ

def CutGood (o : OuterObservation) (x : DirectedPair) (s : ℝ) : Prop :=
  singleTip x.1 s ∧ (orderedPrefix x.1 s).finish ∉ x.2.trace ∧ (∃ I, cutProp o x s I) ∧
    x.1.run (x.1.firstTime (frontier o.region)) ∈ o.paths.1.trace ∧
    x.1.run (x.1.firstTime (frontier o.region)) ≠ pole

/-- A good cut with stub in the region and modulus above `D`. -/
def DeepCut (u D : ℝ) (o : OuterObservation) (x : DirectedPair) (k : ℕ) : Prop :=
  stubHull (orderedPrefix x.1 (u - (k : ℝ))) ⊆ o.region ∧ CutGood o x (u - (k : ℝ)) ∧
    D < (cut o x (u - (k : ℝ))).modulus

/-- The radius of the largest open disk about 0 inside the region of the observation and the unit disk. -/
def rootRadius (o : OuterObservation) : ℝ := Metric.infDist (0 : ℂ) (pt ⁻¹' o.region ∩ Metric.ball 0 1)ᶜ

/-- The level of the cut, read from the observation alone. At this level `4 e^(u-k)`, the radius of a disk which holds the
stub (Koebe), is at most `rootRadius o / 128` and at most `rootRadius o * e^(-2D) / 8192`. -/
def cutLevel (u D : ℝ) (o : OuterObservation) : ℕ :=
  ⌈u - Real.log (rootRadius o) + max (Real.log 128) (2 * D + Real.log 8192)⌉₊

/-! ### The trial -/

def goodTrial (e : Exp) (δ : Decor) (I : AnnularCut) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) :
    OuterTrial :=
  ⟨obs e δ x γ, I, (auxTrial e x γ false, auxTrial e x γ true), Classical.epsilon (crossProp I x), x,
    δ.field (I, x, v), true⟩

def badTrial (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : OuterTrial :=
  ⟨obs e δ x γ, ⟨obs e δ x γ, default, 0, 0, 0, 0⟩, (aux e x γ false, aux e x γ true), default, x,
    Classical.ofNonempty, false⟩

def Succeeds (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  Base e x γ ∧ DeepCut u D (obs e δ x γ) x (cutLevel u D (obs e δ x γ))

def trialMap (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) : OuterTrial :=
  if h : Succeeds e δ u D x γ then
    goodTrial e δ (cut (obs e δ x γ) x (u - (cutLevel u D (obs e δ x γ) : ℝ))) x γ v
  else badTrial e δ x γ

/-! ### The source of one experiment -/

structure Source (p : PairParameters) (J : Measure DirectedPair) (e : Exp) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  [sb : StandardBorelSpace Ω]
  [ne : Nonempty Ω]
  μ : Measure Ω
  [fin : IsFiniteMeasure μ]
  X : Ω → DirectedPair
  Γ : Ω → Ray × Ray
  hX : AEMeasurable X μ
  hΓ : AEMeasurable Γ μ
  law : μ.map X = J
  auxiliaries : ∀ (B : Set DirectedPair) (C : Set (Ray × Ray)), MeasurableSet B → MeasurableSet C →
    μ {ω | X ω ∈ B ∧ Γ ω ∈ C} = ∫⁻ x in B, ((auxLaw p e x false).prod (auxLaw p e x true)) C ∂ J
  /-- The number for the field: uniform, independent of the paths and the rays. -/
  U : Ω → ℝ
  hU : AEMeasurable U μ
  noise : μ.map (fun ω => ((X ω, Γ ω), U ω)) =
    (μ.map (fun ω => (X ω, Γ ω))).prod (volume.restrict (Ioo (0 : ℝ) 1))

attribute [instance] Source.ms Source.sb Source.ne Source.fin

variable {p : PairParameters} {J : Measure DirectedPair} {e : Exp}

def Source.trial (S : Source p J e) (δ : Decor) (u D : ℝ) (ω : S.Ω) : OuterTrial :=
  trialMap e δ u D (S.X ω) (S.Γ ω) (S.U ω)

/-- A member of `Source`: any sample `(X, Γ)` with the two laws, times the unit interval. -/
def Source.ofPairs {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : Ω → DirectedPair) (Γ : Ω → Ray × Ray) (hX : AEMeasurable X μ)
    (hΓ : AEMeasurable Γ μ) (law : μ.map X = J)
    (aux : ∀ (B : Set DirectedPair) (C : Set (Ray × Ray)), MeasurableSet B → MeasurableSet C →
      μ {ω | X ω ∈ B ∧ Γ ω ∈ C} = ∫⁻ x in B, ((auxLaw p e x false).prod (auxLaw p e x true)) C ∂ J) :
    Source p J e := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hfst : (μ.prod ν).map Prod.fst = μ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hXf : AEMeasurable (fun ω : Ω × ℝ => X ω.1) (μ.prod ν) := hX.comp_fst
  have hΓf : AEMeasurable (fun ω : Ω × ℝ => Γ ω.1) (μ.prod ν) := hΓ.comp_fst
  have hpair : AEMeasurable (fun ω => (X ω, Γ ω)) μ := hX.prodMk hΓ
  refine
    { Ω := Ω × ℝ
      μ := μ.prod ν
      X := fun ω => X ω.1
      Γ := fun ω => Γ ω.1
      hX := hXf
      hΓ := hΓf
      law := ?_
      auxiliaries := fun B C hB hC => ?_
      U := Prod.snd
      hU := measurable_snd.aemeasurable
      noise := ?_ }
  · have h : AEMeasurable X ((μ.prod ν).map Prod.fst) := by rw [hfst]; exact hX
    rw [show (fun ω : Ω × ℝ => X ω.1) = X ∘ Prod.fst from rfl,
      ← AEMeasurable.map_map_of_aemeasurable h measurable_fst.aemeasurable, hfst, law]
  · have h : {ω : Ω × ℝ | X ω.1 ∈ B ∧ Γ ω.1 ∈ C} = {ω | X ω ∈ B ∧ Γ ω ∈ C} ×ˢ univ := by
      ext ω; simp
    rw [h, Measure.prod_prod, measure_univ, mul_one, aux B C hB hC]
  · have h : AEMeasurable (fun ω => (X ω, Γ ω)) ((μ.prod ν).map Prod.fst) := by rw [hfst]; exact hpair
    have h1 : (μ.prod ν).map (fun ω : Ω × ℝ => (X ω.1, Γ ω.1)) = μ.map (fun ω => (X ω, Γ ω)) := by
      rw [show (fun ω : Ω × ℝ => (X ω.1, Γ ω.1)) = (fun ω => (X ω, Γ ω)) ∘ Prod.fst from rfl,
        ← AEMeasurable.map_map_of_aemeasurable h measurable_fst.aemeasurable, hfst]
    have hm := hpair.measurable_mk
    have e1 : (fun ω : Ω × ℝ => ((X ω.1, Γ ω.1), ω.2)) =ᵐ[μ.prod ν]
        Prod.map (hpair.mk _) id := by
      have := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp hpair.ae_eq_mk
      filter_upwards [this] with ω hω
      exact Prod.ext hω rfl
    rw [h1, Measure.map_congr e1, Measure.map_congr hpair.ae_eq_mk,
      ← Measure.map_prod_map μ ν hm measurable_id, Measure.map_id]

def Source.R (S : Source p J e) (δ : Decor) (u D : ℝ) : Measure OuterTrial :=
  S.μ.map (S.trial δ u D)

/-! ### The words of 81.2 (copied from `Root81_2.lean) -/

def onSuccess (R : Measure OuterTrial) : Measure OuterTrial := R.restrict {x | x.test = true}

def EndsBeforePole (R : Measure OuterTrial) : Prop :=
  ∀ᵐ x ∂onSuccess R,
    x.observation.paths.1.firstTime {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
      x.observation.paths.1.firstTime {pole}

/-- **H(u)**: almost surely both paths, the second read from its other end, have single tips at all levels `u + r`,
`r` rational. Every piece takes it; the retained levels are `u + s`, `u + t` and the cuts are at `u - k`. At `u = 0`
it is supplied only at the very end, after 77.1. -/
def SingleTips (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ᵐ x ∂ P, ∀ r : ℚ, singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r)

def ExperimentsEndWell : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair),
    p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
    ∃ N : ℕ,
      (∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 (u + s) (u + t)}) ∧
      ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t)
      let J := P.restrict {x | singleEnds x.1 (u + s) (u + t)}
      ∃ (R : ℕ → Measure OuterTrial) (L : ℕ → (Curve × Curve × ℤ) → Measure OuterTrial),
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n) ∧
          Given (R n) (fun x => F x.full) id (L n) ∧ (∀ D : ℝ, ∃ R', OuterTrial.deeper p (R n) R' D) ∧
          EndsBeforePole (R n)) ∧
        ∀ᵐ z ∂ J.map F, ∃ n, 0 < L n z {x | x.test = true}

/-! ### Open pieces -/

theorem geometry_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂ P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
  sorry

/-- For levels `u + s, u + t ≤ -2` the two retained stubs are in order and end in single tips, almost surely:
`singleTip` from `SingleTips` and `capTime (u + s) < outerTime (u + t)` by the Koebe bounds (the prefix is in
`|z| ≤ 4e^(u+s)`, the end in `|z| ≥ e^(-(u+t))/4`). So the restriction of `P` to `singleEnds` is `P`, and every piece
below takes `J = P`. For larger levels the event is a condition on the crossing and the pieces would be false. Writer:
the author. -/
theorem ends_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (s t : ℚ) (hs : u + s ≤ -2) (ht : u + t ≤ -2) :
    ∀ᵐ x ∂ P, singleEnds x.1 (u + s) (u + t) := by
  sorry

theorem retained_measurable (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (s t : ℚ) :
    NullMeasurableSet {x : DirectedPair | singleEnds x.1 (u + s) (u + t)} P ∧
      AEMeasurable (fun x : DirectedPair => retainedPair x.1 (u + s) (u + t))
        (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) := by
  sorry

/-- E3a. The experiment can be sampled. A member: the paths and one uniform variable, the two rays a measurable
function of them with the laws `auxLaw` (the flow rays of 24.x in the two lens charts, independent). -/
theorem source_exists (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) : Nonempty (Source p J e) := by
  sorry

/-- E3m. Measurability of the trial. -/
theorem trial_measurable (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ) :
    AEMeasurable (S.trial δ u D) S.μ := by
  sorry

/-! ### The coupling clause of the two crossings (lem:annobserver (2)) -/

/-- The tests of the moving path: first match in a chamber, and crossing together with the held path. -/
def Tests (I : AnnularCut) (A : Curve) (second : Bool) : Set Curve :=
  {B | (∃ D ∈ I.disks A second, I.firstMatch D second B) ∧ I.crossing (if second then (A,B) else (B,A))}

/-- The chamber clauses with the moving pieces given as flow lines of fields: in each chamber `D` which does not reach
the other edge, a field `G D` with the law of the word of `D` (the banks are those of the held path, the stub and the
outer observation), and the piece of the moving path in the chart of `D` is its flow line `graphPath`. The other four
clauses are those of `ChamberPart`. -/
def FlowPart (I : AnnularCut) (p : PairParameters) (A : Curve) (second : Bool) (ν : Measure Curve) : Prop :=
  let L := I.disks A second
  let S := {D ∈ L | Disjoint (closure D.U) I.oneEdge}
  (∃ G : Chamber → Curve → HField,
    (∀ D ∈ S, (I.word p second A D).ordered ∧
      HasLawOn ν (G D) ((I.word p second A D).field p.q) ∧
      ∀ᵐ B ∂ν, (D.piece B).map (InverseOn D.chart (closure half)) =
        graphPath p.q (I.word p second A D) (G D B)) ∧
    iIndepFun (fun D : S => fun B => (D.val.piece B,G D.val B)) ν) ∧
  (∃ D ∈ L, (closure D.U ∩ I.oneEdge).Nonempty ∧
    ∃ w : Word, I.terminalWord p second A D w ∧
      let F := (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
      Given ν (fun B => B.through {D.enter}) (fun B => B.after (B.through {D.enter}))
        (fun _ => F)) ∧
  (∀ᵐ B ∂ν, ∀ D ∈ S, ∀ C ∈ S, D ≠ C → D.prior C B ∨ C.prior D B) ∧
  (∀ᵐ B ∂ν, I.ordered (if second then (A,B) else (B,A)))

/-- THE CLAUSE proposed for `Observed.local_obs`, on the same `Q`; `j` is the held path. The success part of `Q` is a
law `ρ` of (cut data, held crossing), then the moving crossing drawn by `κ` from the fields left by the held path, with
the tests imposed. -/
def FlowClause (p : PairParameters) (Q : Measure OuterTrial) (j : Bool) : Prop :=
  ∃ (ρ : Measure (AnnularCut × Curve)) (κ : AnnularCut × Curve → Measure Curve),
    (∀ z, IsProbabilityMeasure (κ z)) ∧
    AEMeasurable (fun z => (κ z).restrict (Tests z.1 z.2 (!j))) ρ ∧
    (∀ (A : Set (AnnularCut × Curve)) (B : Set Curve), MeasurableSet A → MeasurableSet B →
      Q {x | ((x.data, pr x.crossing j) ∈ A ∧ pr x.crossing (!j) ∈ B) ∧ x.test = true} =
        ∫⁻ z in A, κ z (B ∩ Tests z.1 z.2 (!j)) ∂ρ) ∧
    ∀ᵐ z ∂ρ, 0 < κ z (Tests z.1 z.2 (!j)) → FlowPart z.1 p z.2 (!j) (κ z)

/-- What the cuts may use of `δ` on `Base`: a good observation, matched receivers (so the offsets order them), and each
path, read in the disk chart, arrives at its receiver. -/
def DecorGood (p : PairParameters) (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  let M := obs e δ x γ
  M.good ∧ M.matched p ∧ ∀ j : Bool, ∃ θ ∈ M.receivers j,
    Tendsto (fun t => InverseOn M.diskChart disc ((pr x j).run t)) (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ)))

/-- What E4 gives about the decoration `δ`. -/
structure Observed (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) (δ : Decor) : Prop where
  measurable : ∀ e, Measurable (δ e)
  field_measurable : Measurable δ.field
  /-- `DecorGood`. -/
  good : ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω)
  /-- The cuts. On `Base` every stub inside the region gives a good cut (E1, E2, lem:singlestub and the receivers), and at
  the level `cutLevel u D` of the observation the stub lies in the region and the cut is deeper than `D`. -/
  cuts : ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) →
      (∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
        CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))) ∧
      ∀ D : ℝ, stubHull (orderedPrefix (S.X ω).1 (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))) ⊆
          (obs e δ (S.X ω) (S.Γ ω)).region ∧
        D < (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (cutLevel u D (obs e δ (S.X ω) (S.Γ ω)) : ℝ))).modulus
  /-- For either held path the success law comes from a local observation, and the receivers are compatible. -/
  local_obs : ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e) (D : ℝ),
    (∀ s, ∃ Q : Measure OuterTrial, OuterTrial.gaussianAfter Q p s ∧ OuterTrial.tested Q ∧
      Q.restrict {x | x.test = true} = onSuccess (S.R δ u D) ∧ FlowClause p Q s) ∧
    ∀ᵐ x ∂onSuccess (S.R δ u D), x.observation.matched p

/-- The two events read on the law of the trial are null measurable. Proved from `trial_measurable` in
`EndsBeforePole.lean` 71fe5d48d2c2 (`success_nullMeasurable`, `ends_nullMeasurable`), to be joined over the
real modules. -/
theorem trial_events (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : Observed p P u δ) (D : ℝ) :
    NullMeasurableSet {x : OuterTrial | x.success} (S.R δ u D) ∧
      NullMeasurableSet {x : OuterTrial | x.observation.paths.1.firstTime
          {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
        x.observation.paths.1.firstTime {pole}} (onSuccess (S.R δ u D)) := by
  sorry

/-- E4. -/
theorem observed_exists (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) : ∃ δ, Observed p P u δ := by
  sorry

/-- E5. -/
theorem rules (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor) (hδ : Observed p P u δ)
    (e : Exp) (S : Source p J e) (D : ℝ) :
    let M := normalize (onSuccess (S.R δ u D))
    Conditional M (fun x => x.data) OuterTrial.crossing (fun I => I.twoRules p) ∧
    Conditional M (fun x => (x.data, x.full.1)) (fun x => x.crossing.2)
      (fun z N => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true N) ∧
    Conditional M (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z N => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false N) := by
  sorry

/-- E6. Every set of retained data of positive mass is reached with success by some experiment. -/
theorem positive (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        ∃ e : Exp, ∀ S : Source p (P.restrict {x | singleEnds x.1 (u + s) (u + t)}) e,
          0 < S.μ {ω | Base e (S.X ω) (S.Γ ω) ∧ retainedPair (S.X ω).1 (u + s) (u + t) ∈ B} := by
  sorry

/-! ### Glue (proved) -/

theorem given_of_standardBorel {Ω Z X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] [MeasurableSpace Z] [MeasurableSpace X] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Ω → X) (hT : Measurable T) (G : X → Z) (hG : AEMeasurable G (μ.map T)) :
    ∃ L : Z → Measure X, Given (μ.map T) G id L := by
  set G' := hG.mk G with hG'
  have hm : Measurable G' := hG.measurable_mk
  have hae : G =ᵐ[μ.map T] G' := hG.ae_eq_mk
  set κ := condDistrib (id : Ω → Ω) (G' ∘ T) μ with hκ
  have hmap : (μ.map T).map G = μ.map (G' ∘ T) := by
    rw [Measure.map_congr hae, Measure.map_map hm hT]
  have hL : Measurable fun z => (κ z).map T :=
    (Measure.measurable_map T hT).comp κ.measurable
  refine ⟨fun z => (κ z).map T, hG, aemeasurable_id, hL.aemeasurable,
    Eventually.of_forall fun z => (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance, ?_⟩
  intro A B hA hB
  set A' := G' ⁻¹' A with hA'
  have hA'm : MeasurableSet A' := hm hA
  have e1 : (G ⁻¹' A : Set X) =ᵐ[μ.map T] (A' : Set X) := by
    filter_upwards [hae] with x hx
    show (G x ∈ A) = (G' x ∈ A)
    rw [hx]
  have e2 : (μ.map T) {ω | G ω ∈ A ∧ id ω ∈ B} = (μ.map T) (A' ∩ B) :=
    measure_congr (e1.inter (ae_eq_refl B))
  have hk : Measurable fun x => (κ (G' x)).map T B :=
    (Measure.measurable_coe hB).comp (hL.comp hm)
  have e3 : ∫⁻ ω in G ⁻¹' A, (κ (G ω)).map T B ∂(μ.map T)
      = ∫⁻ ω in A', (κ (G' ω)).map T B ∂(μ.map T) := by
    rw [Measure.restrict_congr_set e1]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hae] with x hx
    rw [hx]
  rw [e2, e3, setLIntegral_map hA'm hk hT, Measure.map_apply hT (hA'm.inter hB)]
  have hd : (μ.map (G' ∘ T)) ⊗ₘ κ = μ.map (fun a => ((G' ∘ T) a, a)) :=
    compProd_map_condDistrib (hm.comp hT).aemeasurable aemeasurable_id
  have h1 := congrArg (fun m : Measure (Z × Ω) => m (A ×ˢ (T ⁻¹' B))) hd
  rw [Measure.compProd_apply_prod hA (hT hB), setLIntegral_map hA
    (Kernel.measurable_coe _ (hT hB)) (hm.comp hT)] at h1
  have h2 : (μ.map (fun a => ((G' ∘ T) a, a))) (A ×ˢ (T ⁻¹' B))
      = μ ((G' ∘ T) ⁻¹' A ∩ T ⁻¹' B) :=
    Measure.map_apply ((hm.comp hT).prodMk measurable_id) (hA.prod (hT hB))
  refine (show μ ((G' ∘ T) ⁻¹' A ∩ T ⁻¹' B) = _ from (h1.trans h2).symm).trans ?_
  refine lintegral_congr fun ω => ?_
  exact (Measure.map_apply hT hB).symm

theorem ae_exists_pos {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    (R : ℕ → Measure X) (G : X → Z) (L : ℕ → Z → Measure X) (ν : Measure Z)
    (hL : ∀ n, Given (R n) G id (L n)) (hν : ∀ n, (R n).map G = ν) (C : Set X)
    (hC : MeasurableSet C)
    (hpos : ∀ B : Set Z, MeasurableSet B → 0 < ν B → ∃ n, 0 < R n {x | x ∈ C ∧ G x ∈ B}) :
    ∀ᵐ z ∂ν, ∃ n, 0 < L n z C := by
  have hk (n : ℕ) : AEMeasurable (fun z => L n z C) ν := by
    have h := (hL n).2.2.1
    rw [hν n] at h
    exact (Measure.measurable_coe hC).comp_aemeasurable h
  set f := fun n => (hk n).mk _ with hf
  have hfm (n : ℕ) : Measurable (f n) := (hk n).measurable_mk
  have hfe : ∀ᵐ z ∂ν, ∀ n, L n z C = f n z := ae_all_iff.2 fun n => (hk n).ae_eq_mk
  set B := ⋂ n, f n ⁻¹' {0} with hB
  have hBm : MeasurableSet B :=
    MeasurableSet.iInter fun n => hfm n (measurableSet_singleton 0)
  have hB0 : ν B = 0 := by
    by_contra h
    obtain ⟨n, hn⟩ := hpos B hBm (pos_iff_ne_zero.2 h)
    have h1 := (hL n).2.2.2.2 B C hBm hC
    have e : {x | x ∈ C ∧ G x ∈ B} = {ω | G ω ∈ B ∧ id ω ∈ C} := by
      ext x
      exact and_comm
    have hG : AEMeasurable G (R n) := (hL n).1
    have h2 : ∫⁻ ω in G ⁻¹' B, L n (G ω) C ∂(R n) = 0 := by
      have hz : ∀ᵐ z ∂(R n).map G, z ∈ B → L n z C = 0 := by
        rw [hν n]
        filter_upwards [hfe] with z hz hzB
        rw [hz n]
        exact mem_iInter.1 hzB n
      have h3 := ae_of_ae_map hG hz
      have h4 : NullMeasurableSet (G ⁻¹' B) (R n) := hG.nullMeasurableSet_preimage hBm
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      refine (ae_restrict_iff'₀ h4).2 ?_
      filter_upwards [h3] with x hx hxB
      exact hx hxB
    rw [e, h1, h2] at hn
    exact lt_irrefl _ hn
  have hBae : ∀ᵐ z ∂ν, z ∉ B := measure_eq_zero_iff_ae_notMem.1 hB0
  filter_upwards [hBae, hfe] with z hz he
  by_contra! h
  refine hz (mem_iInter.2 fun n => ?_)
  show f n z = 0
  rw [← he n]
  exact nonpos_iff_eq_zero.1 (h n)

theorem ends_positive (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (N : ℕ) :
    ∃ s t : ℚ, s ≤ -(N : ℚ) ∧ t ≤ -(N : ℚ) ∧ 0 < P {x | singleEnds x.1 (u + s) (u + t)} := by
  have : IsProbabilityMeasure P := hP.1
  set M := max N ⌈u + 2⌉₊ with hM
  have hq : (-(M : ℚ)) ≤ -(N : ℚ) := neg_le_neg (by exact_mod_cast le_max_left N ⌈u + 2⌉₊)
  have hq2 : u + ((-(M : ℚ) : ℚ) : ℝ) ≤ -2 := by
    have h : u + 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈u + 2⌉₊)
    push_cast
    linarith
  have h : P.restrict {x | singleEnds x.1 (u + ((-(M : ℚ) : ℚ) : ℝ)) (u + ((-(M : ℚ) : ℚ) : ℝ))} = P :=
    Measure.restrict_eq_self_of_ae_mem (ends_ae p P hp hP u hu _ _ hq2 hq2)
  refine ⟨-(M : ℚ), -(M : ℚ), hq, hq, ?_⟩
  rw [← Measure.restrict_apply_univ, h]
  simp

/-! ### The trial map (proved) -/

section TrialFacts
variable (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray)

theorem trial_full (v : ℝ) : (trialMap e δ u D x γ v).full = x := by
  unfold trialMap; split_ifs <;> rfl

theorem trial_observation (v : ℝ) : (trialMap e δ u D x γ v).observation = obs e δ x γ := by
  unfold trialMap; split_ifs <;> rfl

theorem trial_test (v : ℝ) : (trialMap e δ u D x γ v).test = true ↔ Succeeds e δ u D x γ := by
  unfold trialMap; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false Bool.false_ne_true h

/-- What a successful trial is, given a good observation. -/
theorem trial_success_spec (v : ℝ) (hM : (obs e δ x γ).good) (h : Succeeds e δ u D x γ) :
    (trialMap e δ u D x γ v).success ∧ D < (trialMap e δ u D x γ v).data.modulus ∧
      (trialMap e δ u D x γ v).observation.paths.1.firstTime
          {((trialMap e δ u D x γ v).crossing.1.map
            ((trialMap e δ u D x γ v).data.logPoint ∘ value)).finish} <
        (trialMap e δ u D x γ v).observation.paths.1.firstTime {pole} := by
  set k := cutLevel u D (obs e δ x γ) with hk
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos h]
  have hdeep : DeepCut u D (obs e δ x γ) x k := h.2
  obtain ⟨-, ⟨hs, hfin, hex, hon, hne⟩, hD⟩ := hdeep
  set I := cut (obs e δ x γ) x (u - (k : ℝ)) with hI
  obtain ⟨hIo, hIs, hIt, hmk, hsep, hstub, hB₀⟩ : cutProp (obs e δ x γ) x (u - (k : ℝ)) I :=
    Classical.epsilon_spec hex
  have hB : crossProp I x (Classical.epsilon (crossProp I x)) := Classical.epsilon_spec hB₀
  obtain ⟨hc, -, -, hl1, hl2, happ⟩ := hB
  have hbase := h.1
  obtain ⟨-, -, -, -, -, -, hj⟩ := hbase
  rw [hT]
  refine ⟨?_, hD, ?_⟩
  · refine ⟨hIo.symm, hmk, hsep, hstub, ?_, ?_, hc, hl1, hl2, ?_, ?_⟩
    · show I.stub = orderedPrefix x.1 I.time ∧ singleTip x.1 I.time
      rw [hIt]; exact ⟨hIs, hs⟩
    · show I.stub.finish ∉ x.2.trace
      rw [hIs]; exact hfin
    · intro j
      obtain ⟨-, -, -, h1, h2, h3, h6, h4, h5, -⟩ := hj j
      have key := auxTrial_spec h1 h2 h3 h6 h4 h5
      cases j <;> exact key
    · rw [hIo] at happ
      exact happ
  · show (line e x γ false).firstTime
        {((Classical.epsilon (crossProp I x)).1.map (I.logPoint ∘ value)).finish} <
      (line e x γ false).firstTime {pole}
    have hfinish : ((Classical.epsilon (crossProp I x)).1.map (I.logPoint ∘ value)).finish =
        x.1.run (x.1.firstTime (frontier (obs e δ x γ).region)) := by
      rw [hl1.1, hIo]
      exact IGBlueprint.Lib.N1_1J.part_finish _ _ _
    rw [hfinish]
    obtain ⟨-, -, -, -, -, -, -, -, -, hfinL, hpole, -⟩ := hj false
    obtain ⟨u, hu, hue⟩ := hon
    have hu1 : u < 1 := by
      refine lt_of_le_of_ne hu.2 fun h1 => hne ?_
      rw [← hue, h1]
      exact hfinL
    have hfirst : (line e x γ false).firstTime {pole} = 1 := by
      have hset : {t ∈ unitInterval | (line e x γ false).run t ∈ ({pole} : Set Sph)} = {1} := hpole
      unfold Curve.firstTime
      rw [hset, insert_eq_of_mem (mem_singleton _), csInf_singleton]
    rw [hfirst]
    refine lt_of_le_of_lt (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hu, hue⟩)) hu1
    rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1

end TrialFacts

/-! ### The node -/

theorem experimentsEndWell_of_pieces : ExperimentsEndWell := by
  intro p P hp hP u hu
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨δ, hδ⟩ := observed_exists p P hp hP u hu
  obtain ⟨N, hN⟩ := positive p P hp hP u hu
  obtain ⟨en, hen⟩ := exists_surjective_nat Exp
  set M := max N ⌈u + 2⌉₊ with hM
  have hN1 : (N : ℚ) ≤ (M : ℚ) := by exact_mod_cast le_max_left N ⌈u + 2⌉₊
  have hN2 (q : ℚ) (hq : q ≤ -(M : ℚ)) : u + (q : ℝ) ≤ -2 := by
    have h1 : (q : ℝ) ≤ -(M : ℝ) := by exact_mod_cast hq
    have h2 : u + 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈u + 2⌉₊)
    linarith
  refine ⟨M, ends_positive p P hp hP u hu M, fun s t hs' ht' => ?_⟩
  have hs : s ≤ -(N : ℚ) := hs'.trans (neg_le_neg hN1)
  have ht : t ≤ -(N : ℚ) := ht'.trans (neg_le_neg hN1)
  intro F J
  have hJ : J = P := Measure.restrict_eq_self_of_ae_mem
    (ends_ae p P hp hP u hu s t (hN2 s hs') (hN2 t ht'))
  have S := fun n => Classical.choice (source_exists p P J hp hP u hu hJ (en n))
  have hFJ : AEMeasurable F J := (retained_measurable p P hp hP u hu s t).2
  have hfull : Measurable OuterTrial.full := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.snd.snd.snd.snd.fst
  have hobsm : Measurable OuterTrial.observation := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.fst
  have htest : MeasurableSet {x : OuterTrial | x.test = true} := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.snd.snd.snd.snd.snd.snd (measurableSet_singleton true)
  have hmod : Measurable fun x : OuterTrial => x.data.modulus := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    have h' : Measurable fun I : AnnularCut => (I.outer,I.stub,I.time,I.modulus,I.driver,I.force) :=
      comap_measurable _
    exact h'.snd.snd.snd.fst.comp h.snd.fst
  have hTm (n : ℕ) (D : ℝ) : AEMeasurable ((S n).trial δ u D) (S n).μ :=
    trial_measurable p P J hp hP u hu hJ _ (S n) δ hδ.measurable hδ.field_measurable D
  -- on the source: success of the trial, the bit and `Base` agree
  have hsrc (n : ℕ) (D : ℝ) : ∀ᵐ ω ∂(S n).μ,
      (((S n).trial δ u D ω).test = true ↔ Base (en n) ((S n).X ω) ((S n).Γ ω)) ∧
      (((S n).trial δ u D ω).test = true ↔ ((S n).trial δ u D ω).success) ∧
      (((S n).trial δ u D ω).test = true → D < ((S n).trial δ u D ω).data.modulus ∧
        ((S n).trial δ u D ω).observation.paths.1.firstTime
            {(((S n).trial δ u D ω).crossing.1.map
              (((S n).trial δ u D ω).data.logPoint ∘ value)).finish} <
          ((S n).trial δ u D ω).observation.paths.1.firstTime {pole}) := by
    filter_upwards [hδ.good J hJ _ (S n), hδ.cuts J hJ _ (S n)] with ω hgood hcut
    have ht : ((S n).trial δ u D ω).test = true ↔ Succeeds (en n) δ u D ((S n).X ω) ((S n).Γ ω) :=
      trial_test _ _ _ _ _ _
    have hsp := fun h : Succeeds (en n) δ u D ((S n).X ω) ((S n).Γ ω) =>
      trial_success_spec δ u D _ _ ((S n).U ω) (hgood h.1).1 h
    have hdeepcut : Base (en n) ((S n).X ω) ((S n).Γ ω) →
        DeepCut u D (obs (en n) δ ((S n).X ω) ((S n).Γ ω)) ((S n).X ω)
          (cutLevel u D (obs (en n) δ ((S n).X ω) ((S n).Γ ω))) := by
      intro hbase
      obtain ⟨hall, hdep⟩ := hcut hbase
      obtain ⟨hk, hkD⟩ := hdep D
      exact ⟨hk, hall _ hk, hkD⟩
    refine ⟨ht.trans ⟨fun h => h.1, fun h => ⟨h, hdeepcut h⟩⟩, ⟨fun h => (hsp (ht.1 h)).1, fun h => ?_⟩,
      fun h => (hsp (ht.1 h)).2⟩
    rw [ht]
    by_contra hn
    have hbad : (S n).trial δ u D ω = badTrial (en n) δ ((S n).X ω) ((S n).Γ ω) := by
      unfold Source.trial trialMap; rw [dif_neg hn]
    rw [hbad] at h
    exact lt_irrefl (0 : ℝ) h.2.1.2.2.2.1
  have hfullmap (n : ℕ) (D : ℝ) : ((S n).R δ u D).map OuterTrial.full = J := by
    unfold Source.R
    rw [AEMeasurable.map_map_of_aemeasurable hfull.aemeasurable (hTm n D)]
    have e : OuterTrial.full ∘ (S n).trial δ u D = (S n).X := by
      funext ω
      exact trial_full _ _ _ _ _ _
    rw [e, (S n).law]
  have hfin (n : ℕ) (D : ℝ) : IsFiniteMeasure ((S n).R δ u D) := by
    unfold Source.R; infer_instance
  have hkernel (n : ℕ) (D : ℝ) : OuterTrial.observationKernel p ((S n).R δ u D) := by
    obtain ⟨hQ, hm⟩ := hδ.local_obs J hJ _ (S n) D
    obtain ⟨h1, h2, h3⟩ := rules p P J hp hP u hu hJ δ hδ _ (S n) D
    refine ⟨fun s => (hQ s).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩, ?_, hm, h1, h2, h3⟩
    have hsm := (trial_events p P J hp hP u hu hJ _ (S n) δ hδ D).1
    have hbad : (S n).R δ u D {x | ¬(x.test = true ↔ x.success)} = 0 := by
      have hn : NullMeasurableSet {x : OuterTrial | ¬(x.test = true ↔ x.success)}
          ((S n).R δ u D) := by
        have : {x : OuterTrial | ¬(x.test = true ↔ x.success)} =
            (({x | x.test = true} ∩ {x | x.success}) ∪ ({x | x.test = true}ᶜ ∩ {x | x.success}ᶜ))ᶜ := by
          ext x
          simp only [mem_setOf_eq, mem_compl_iff, mem_union, mem_inter_iff]
          tauto
        rw [this]
        exact ((htest.nullMeasurableSet.inter hsm).union
          (htest.nullMeasurableSet.compl.inter hsm.compl)).compl
      unfold Source.R at hn ⊢
      rw [Measure.map_apply₀ (hTm n D) hn]
      exact ae_iff.1 ((hsrc n D).mono fun ω h => h.2.1)
    exact ae_iff.2 hbad
  have hdeep (n : ℕ) (D : ℝ) :
      OuterTrial.deeper p ((S n).R δ u 0) ((S n).R δ u D) D := by
    refine ⟨hfin n D, hkernel n D, ?_, ?_⟩
    · have hm : MeasurableSet {x : OuterTrial | x.test = true → D < x.data.modulus} := by
        have : {x : OuterTrial | x.test = true → D < x.data.modulus} =
            {x | x.test = true}ᶜ ∪ {x | D < x.data.modulus} := by
          ext x
          simp only [mem_setOf_eq, mem_union, mem_compl_iff]
          tauto
        rw [this]
        exact htest.compl.union (measurableSet_lt measurable_const hmod)
      exact (ae_map_iff (hTm n D) hm).2 ((hsrc n D).mono fun ω h ht => (h.2.2 ht).1)
    · have hg : Measurable fun x : OuterTrial => (x.observation, x.full) := hobsm.prodMk hfull
      have key (D' : ℝ) : (((S n).R δ u D').restrict {x | x.test = true}).map
            (fun x => (x.observation, x.full)) =
          ((S n).μ.restrict {ω | Base (en n) ((S n).X ω) ((S n).Γ ω)}).map
            (fun ω => (obs (en n) δ ((S n).X ω) ((S n).Γ ω), (S n).X ω)) := by
        unfold Source.R
        rw [Measure.restrict_map_of_aemeasurable (hTm n D') htest,
          AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hTm n D').restrict]
        have e : (fun x : OuterTrial => (x.observation, x.full)) ∘ (S n).trial δ u D' =
            fun ω => (obs (en n) δ ((S n).X ω) ((S n).Γ ω), (S n).X ω) := by
          funext ω
          exact Prod.ext (trial_observation _ _ _ _ _ _) (trial_full _ _ _ _ _ _)
        rw [e]
        congr 1
        refine Measure.restrict_congr_set ?_
        filter_upwards [hsrc n D'] with ω h
        exact propext h.1
      rw [key D, key 0]
  have hEnds (n : ℕ) : EndsBeforePole ((S n).R δ u 0) := by
    have hn := (trial_events p P J hp hP u hu hJ _ (S n) δ hδ 0).2
    unfold EndsBeforePole onSuccess
    unfold onSuccess at hn
    refine ae_iff.2 ?_
    rw [← compl_setOf, Measure.restrict_apply₀ hn.compl]
    have hn' := hn.compl.inter htest.nullMeasurableSet
    have hn'' : NullMeasurableSet ({x : OuterTrial | x.observation.paths.1.firstTime
          {(x.crossing.1.map (x.data.logPoint ∘ value)).finish} <
        x.observation.paths.1.firstTime {pole}}ᶜ ∩ {x | x.test = true}) ((S n).R δ u 0) := by
      obtain ⟨t, hts, htm, hte⟩ := hn.compl.exists_measurable_superset_ae_eq
      refine (htm.inter htest).nullMeasurableSet.congr ?_
      exact (ae_restrict_iff'₀ htest.nullMeasurableSet).1 hte |>.mono fun x hx =>
        propext ⟨fun h => ⟨(hx h.2).mp h.1, h.2⟩, fun h => ⟨(hx h.2).mpr h.1, h.2⟩⟩
    unfold Source.R at hn'' ⊢
    rw [Measure.map_apply₀ (hTm n 0) hn'']
    refine measure_eq_zero_iff_ae_notMem.2 ((hsrc n 0).mono fun ω h hmem => ?_)
    exact hmem.1 (h.2.2 hmem.2).2
  have hGm (n : ℕ) : AEMeasurable (fun x : OuterTrial => F x.full) ((S n).R δ u 0) := by
    have h2 : AEMeasurable F (((S n).R δ u 0).map OuterTrial.full) := by
      rw [hfullmap]; exact hFJ
    exact h2.comp_measurable hfull
  have hmap (n : ℕ) : ((S n).R δ u 0).map (fun x => F x.full) = J.map F := by
    have h2 : AEMeasurable F (((S n).R δ u 0).map OuterTrial.full) := by
      rw [hfullmap]; exact hFJ
    rw [show (fun x : OuterTrial => F x.full) = F ∘ OuterTrial.full from rfl,
      ← AEMeasurable.map_map_of_aemeasurable h2 hfull.aemeasurable, hfullmap]
  have hL (n : ℕ) : ∃ L, Given ((S n).R δ u 0) (fun x => F x.full) id L := by
    have hR : (S n).R δ u 0 = (S n).μ.map ((hTm n 0).mk _) := Measure.map_congr (hTm n 0).ae_eq_mk
    have hG := hGm n
    rw [hR] at hG ⊢
    exact given_of_standardBorel (S n).μ _ (hTm n 0).measurable_mk _ hG
  choose L hL using hL
  refine ⟨fun n => (S n).R δ u 0, L, fun n => ⟨hfullmap n 0, hkernel n 0, hL n,
    fun D => ⟨_, hdeep n D⟩, hEnds n⟩, ?_⟩
  refine ae_exists_pos _ _ L (J.map F) hL hmap _ htest fun B hB hpos => ?_
  obtain ⟨e, he⟩ := hN s t hs ht B hB hpos
  obtain ⟨n, rfl⟩ := hen e
  refine ⟨n, lt_of_lt_of_le (he (S n)) ?_⟩
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply (hTm n 0) _)
  filter_upwards [hsrc n 0] with ω h hω
  refine ⟨h.1.2 hω.1, ?_⟩
  show F ((S n).trial δ u 0 ω).full ∈ B
  rw [show ((S n).trial δ u 0 ω).full = (S n).X ω from trial_full _ _ _ _ _ _]
  exact hω.2

/-- The node in the words of `n78_1` with the retained levels `u + s`, `u + t`: at `u = 0` it is the frozen text by
`zero_add`. -/
theorem n78_1_at (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let F := fun x : DirectedPair => retainedPair x.1 (u + s) (u + t)
      let J := P.restrict {x | singleEnds x.1 (u + s) (u + t)}
      ∃ R : ℕ → Measure OuterTrial,
        (∀ n, (R n).map OuterTrial.full = J ∧ OuterTrial.observationKernel p (R n)) ∧
        ∀ᵐ z ∂ J.map F, ∃ n, ∃ L : (Curve × Curve × ℤ) → Measure OuterTrial,
          Given (R n) (fun x => F x.full) id L ∧ 0 < L z {x | x.success} := by
  obtain ⟨N, -, h⟩ := experimentsEndWell_of_pieces p P hp hP u hu
  refine ⟨N, fun s t hs ht => ?_⟩
  intro F J
  obtain ⟨R, L, hR, hpos⟩ := h s t hs ht
  refine ⟨R, fun n => ⟨(hR n).1, (hR n).2.1⟩, ?_⟩
  have hFJ : AEMeasurable F J := (retained_measurable p P hp hP u hu s t).2
  have hfull : Measurable OuterTrial.full := by
    have h : Measurable fun T : OuterTrial =>
        (T.observation,T.data,T.auxiliary,T.crossing,T.full,T.field,T.test) := comap_measurable _
    exact h.snd.snd.snd.snd.fst
  have key : ∀ n, ∀ᵐ z ∂ J.map F, L n z {x | x.test = true} ≤ L n z {x | x.success} := by
    intro n
    obtain ⟨hmapfull, hK, hL, -⟩ := hR n
    have h2 : AEMeasurable F ((R n).map OuterTrial.full) := by rw [hmapfull]; exact hFJ
    have hmap : (R n).map (fun x => F x.full) = J.map F := by
      rw [show (fun x : OuterTrial => F x.full) = F ∘ OuterTrial.full from rfl,
        ← AEMeasurable.map_map_of_aemeasurable h2 hfull.aemeasurable, hmapfull]
    obtain ⟨C, hsub, hCm, hC0⟩ := exists_measurable_superset_of_null
      (show R n {x | ¬(x.test = true ↔ x.success)} = 0 from ae_iff.1 hK.2.1)
    have h1 := hL.2.2.2.2 univ C MeasurableSet.univ hCm
    have e : {ω : OuterTrial | F ω.full ∈ (univ : Set (Curve × Curve × ℤ)) ∧ id ω ∈ C} = C := by
      ext; simp
    rw [preimage_univ, Measure.restrict_univ, e, hC0] at h1
    have hk : AEMeasurable (fun z => L n z C) ((R n).map fun x => F x.full) :=
      (Measure.measurable_coe hCm).comp_aemeasurable hL.2.2.1
    have h3 : ∫⁻ z, L n z C ∂((R n).map fun x => F x.full) = 0 := by
      rw [lintegral_map' hk hL.1]; exact h1.symm
    rw [hmap] at hk h3
    filter_upwards [(lintegral_eq_zero_iff' hk).1 h3] with z hz
    have hsubset : {x : OuterTrial | x.test = true} ⊆ {x | x.success} ∪ C := by
      intro x hx
      by_cases hc : x ∈ C
      · exact Or.inr hc
      · exact Or.inl ((not_not.1 fun hn => hc (hsub hn) : x.test = true ↔ x.success).1 hx)
    refine (measure_mono hsubset).trans ((measure_union_le _ _).trans ?_)
    rw [show L n z C = 0 from hz, add_zero]
  filter_upwards [hpos, ae_all_iff.2 key] with z hz hk
  obtain ⟨n, hn⟩ := hz
  exact ⟨n, L n, (hR n).2.2.1, lt_of_lt_of_le hn (hk n)⟩

end IGBlueprint.E3
end

section
/-! `source_exists` (E3a) and `aux_kernel` (E6a) of node 78.1 from two named parts.

The auxiliary of a colour is a flow ray from the chart seed of its lens. So the whole matter is (A) the chart seed is a
measurable function of the two paths, and (B) the flow ray from a seed `u` of the upper half plane is a measurable function
of `u` and one uniform number. From these two, one jointly measurable sampler of the auxiliary is written down, and both
statements follow from it. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The uniform number. -/
def unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- Law of the flow ray from the chart seed `u`, lens type `t`, colour `j`. -/
def rayLawAt (t j : Bool) (u : ℂ) : Measure Ray :=
  (maximal (Seed.flow p.q 0 0) (around hWin u)
    (fun w => lensMean (bankL p t) (bankR p t) (w + u) +
      rayAngle p t j * (Seed.flow p.q 0 0).σ)).map Prod.fst

theorem flowRayLaw_eq (e : Exp) (x : DirectedPair) (j : Bool) :
    flowRayLaw p e x j = rayLawAt p (e.side j) j (chartSeed e x j) := rfl

/-- PART A. The lens of the seed exists on a set which is measurable up to a null set, and there the seed in its chart is a
point of the upper half plane which depends measurably on the paths. (The lens is the component of the seed; its chart is
fixed up to a dilation by its two ends and the dilation by `Lens.scaled`.) -/
def SeedMeasurable (e : Exp) (j : Bool) : Prop :=
  NullMeasurableSet {x : DirectedPair | ∃ l, lensProp e x j l} P ∧
  AEMeasurable (fun x => chartSeed e x j) (P.restrict {x | ∃ l, lensProp e x j l}) ∧
  ∀ᵐ x ∂ P, (∃ l, lensProp e x j l) → chartSeed e x j ∈ H

/-- The seed of an existing lens is a point of the upper half plane at height one. -/
theorem chartSeed_height (e : Exp) (x : DirectedPair) (j : Bool) (h : ∃ l, lensProp e x j l) :
    chartSeed e x j ∈ H ∧ (chartSeed e x j).im = 1 := by
  have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
  obtain ⟨hinc, ⟨u, hu, h1, he⟩, -⟩ := hl
  have hv : (lensOf e x j).valid := by split at hinc <;> exact hinc.1
  have hs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) ⟨u, hu, he⟩
  obtain ⟨⟨-, -, hb, -, -⟩, -⟩ := hv
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have heq : (pt ∘ unpack ∘ (lensOf e x j).chart) (pt (chartSeed e x j)) =
      (pt ∘ unpack ∘ (lensOf e x j).chart) (pt u) := congrArg pt (hs.2.trans he.symm)
  have hcu : chartSeed e x j = u := OnePoint.coe_injective (hb.injOn (hm _ hs.1) (hm u hu) heq)
  exact ⟨hs.1, by rw [hcu]; exact h1⟩

/-- PART B. A measurable sampler of the flow rays in the seeds at height one. -/
def RaySampler (t j : Bool) : Prop :=
  ∃ (G : Set ℂ) (F : ℂ × ℝ → Ray), MeasurableSet G ∧ Measurable F ∧
    ∀ u ∈ H, u.im = 1 → (u ∈ G ↔ IsProbabilityMeasure (rayLawAt p t j u)) ∧
      (u ∈ G → unif.map (fun r => F (u, r)) = rayLawAt p t j u)

/-- One measurable sampler of the auxiliary of a colour, in the paths and the number. -/
theorem aux_sampler (e : Exp) (j : Bool) (hA : SeedMeasurable P e j) (hB : RaySampler p (e.side j) j) :
    ∃ g : DirectedPair × ℝ → Ray, Measurable g ∧ ∀ᵐ x ∂ P, unif.map (fun r => g (x, r)) = auxLaw p e x j := by
  obtain ⟨hL, hs, -⟩ := hA
  obtain ⟨G, F, hG, hF, hFG⟩ := hB
  set Ls : Set DirectedPair := {x | ∃ l, lensProp e x j l} with hLs
  obtain ⟨L, -, hLm, hLe⟩ : ∃ L ⊇ Ls, MeasurableSet L ∧ L =ᵐ[P] Ls := hL.exists_measurable_superset_ae_eq
  set s := hs.mk _ with hsdef
  have hsm : Measurable s := hs.measurable_mk
  have hse : ∀ᵐ x ∂ P, x ∈ Ls → chartSeed e x j = s x := (ae_restrict_iff'₀ hL).1 hs.ae_eq_mk
  set D : Set DirectedPair := L ∩ s ⁻¹' G with hD
  have hDm : MeasurableSet D := hLm.inter (hsm hG)
  set g : DirectedPair × ℝ → Ray := fun z => if z.1 ∈ D then F (s z.1, z.2) else default with hg
  have hgm : Measurable g :=
    Measurable.ite (measurable_fst hDm) (hF.comp ((hsm.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  refine ⟨g, hgm, ?_⟩
  filter_upwards [hse, hLe.mem_iff] with x h1 h3
  have hD' : x ∈ D ↔ (∃ l, lensProp e x j l) ∧ IsProbabilityMeasure (flowRayLaw p e x j) := by
    show x ∈ L ∧ s x ∈ G ↔ x ∈ Ls ∧ _
    rw [h3]
    refine and_congr_right fun hxs => ?_
    have hu : s x ∈ H ∧ (s x).im = 1 := h1 hxs ▸ chartSeed_height e x j hxs
    rw [flowRayLaw_eq, h1 hxs]
    exact (hFG _ hu.1 hu.2).1
  unfold auxLaw
  by_cases hx : x ∈ D
  · rw [if_pos (hD'.1 hx)]
    have hxs : x ∈ Ls := (hD'.1 hx).1
    have hu : s x ∈ H ∧ (s x).im = 1 := h1 hxs ▸ chartSeed_height e x j hxs
    have : (fun r => g (x, r)) = fun r => F (s x, r) := funext fun r => if_pos hx
    rw [this, (hFG _ hu.1 hu.2).2 hx.2, flowRayLaw_eq, h1 hxs]
  · rw [if_neg (fun h => hx (hD'.2 h))]
    have : (fun r => g (x, r)) = fun _ => default := funext fun r => if_neg hx
    rw [this, Measure.map_const, measure_univ, one_smul]

/-- The kernel of a sampler. -/
def samplerKernel (g : DirectedPair × ℝ → Ray) (hg : Measurable g) : Kernel DirectedPair Ray :=
  (Kernel.id ×ₖ Kernel.const DirectedPair unif).map g

theorem samplerKernel_apply (g : DirectedPair × ℝ → Ray) (hg : Measurable g) (x : DirectedPair) :
    samplerKernel g hg x = unif.map (fun r => g (x, r)) := by
  rw [samplerKernel, Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hg measurable_prodMk_left]
  rfl

instance (g : DirectedPair × ℝ → Ray) (hg : Measurable g) : IsSFiniteKernel (samplerKernel g hg) := by
  unfold samplerKernel; infer_instance

theorem samplerKernel_markov (g : DirectedPair × ℝ → Ray) (hg : Measurable g) : IsMarkovKernel (samplerKernel g hg) :=
  Kernel.IsMarkovKernel.map _ hg

/-- E6a from the parts. -/
theorem aux_kernel_of_parts (e : Exp) (hA : ∀ j, SeedMeasurable P e j) (hB : ∀ t j, RaySampler p t j) :
    ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true) := by
  obtain ⟨g0, hg0, h0⟩ := aux_sampler p P e false (hA _) (hB _ _)
  obtain ⟨g1, hg1, h1⟩ := aux_sampler p P e true (hA _) (hB _ _)
  have := samplerKernel_markov g0 hg0
  have := samplerKernel_markov g1 hg1
  refine ⟨samplerKernel g0 hg0 ×ₖ samplerKernel g1 hg1, inferInstance, ?_⟩
  filter_upwards [h0, h1] with x e0 e1
  rw [Kernel.prod_apply, samplerKernel_apply, samplerKernel_apply, e0, e1]

/-- E3a from the parts: the statement of `source_exists`. -/
theorem source_exists_of_parts (J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (hJ : J = P) (e : Exp) (hA : ∀ j, SeedMeasurable P e j) (hB : ∀ t j, RaySampler p t j) :
    Nonempty (Source p J e) := by
  have : IsProbabilityMeasure P := hP.1
  have : IsFiniteMeasure J := hJ ▸ inferInstance
  have hJP : J ≪ P := hJ ▸ Measure.AbsolutelyContinuous.rfl
  obtain ⟨g0, hg0, h0⟩ := aux_sampler p P e false (hA _) (hB _ _)
  obtain ⟨g1, hg1, h1⟩ := aux_sampler p P e true (hA _) (hB _ _)
  set Γ : DirectedPair × (ℝ × ℝ) → Ray × Ray := fun ω => (g0 (ω.1, ω.2.1), g1 (ω.1, ω.2.2)) with hΓ
  have hΓm : Measurable Γ :=
    (hg0.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hg1.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨Source.ofPairs (J.prod (unif.prod unif)) Prod.fst Γ measurable_fst.aemeasurable hΓm.aemeasurable
    (by rw [Measure.map_fst_prod, measure_univ, one_smul]) fun B C hB' hC => ?_⟩
  have hS : MeasurableSet {ω : DirectedPair × (ℝ × ℝ) | ω.1 ∈ B ∧ Γ ω ∈ C} :=
    (measurable_fst hB').inter (hΓm hC)
  rw [Measure.prod_apply hS, ← lintegral_indicator hB']
  refine lintegral_congr_ae ?_
  filter_upwards [hJP.ae_le h0, hJP.ae_le h1] with x e0 e1
  by_cases hx : x ∈ B
  · have m0 : Measurable fun r => g0 (x, r) := hg0.comp measurable_prodMk_left
    have m1 : Measurable fun r => g1 (x, r) := hg1.comp measurable_prodMk_left
    rw [indicator_of_mem hx, ← e0, ← e1, Measure.map_prod_map unif unif m0 m1, Measure.map_apply (m0.prodMap m1) hC]
    congr 1
    ext r
    simp [hx, hΓ, Prod.map]
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' {ω : DirectedPair × (ℝ × ℝ) | ω.1 ∈ B ∧ Γ ω ∈ C} = ∅ := by
      ext r
      simp [hx]
    rw [this, measure_empty]

end IGBlueprint.E3
end

section
/-! `RaySampler` of 78.1 from two facts on the half plane.

The auxiliary seen from its seed `u` is a flow ray in the window `H - u`, and by `RaySample` its law is the law of the flow
ray from `u` in the half plane with two boundary values. The first named part is the existence of that ray as a function of
the field (in the library); the second, measurability of its law in the seed, is the only new statement. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.E3

open IGBlueprint.Lib.N28_2Fin (RayStd decR encR)

variable (p : PairParameters)

/-- Boundary value `L` on the negative half line and `R` on the positive one. -/
def twoSteps (L R : ℝ) : Steps := ⟨fun x => if x < 0 then L else R, {0}⟩

def seedSteps (t : Bool) : Steps := twoSteps (bankL p t) (bankR p t)

/-- PART H (in the library). The flow ray from `u` is a measurable function of the field, and its levels are continuous. -/
def HalfSupply (t j : Bool) : Prop :=
  IsProbabilityMeasure (seedSteps p t).law ∧ ∀ u ∈ H, u.im = 1 → HalfVersion p.q (rayAngle p t j) (seedSteps p t) u (halfRay p.q (rayAngle p t j) (seedSteps p t) u) ∧
    ∀ᵐ h ∂(seedSteps p t).law, ∀ n, halfRay p.q (rayAngle p t j) (seedSteps p t) u h n ∈ IGBlueprint.Lib.N22_1Fin.Good

/-- The law of the half plane flow ray from `u`. -/
def halfLaw (t j : Bool) (u : ℂ) : Measure Ray :=
  (seedSteps p t).law.map (halfRay p.q (rayAngle p t j) (seedSteps p t) u)

/-- PART M (new). The law of the flow ray is measurable in its seed. -/
def HalfLawMeasurable (t j : Bool) : Prop :=
  ∃ μ : ℂ → Measure Ray, Measurable μ ∧ ∀ u ∈ H, u.im = 1 → μ u = halfLaw p t j u

theorem twoSteps_valid (L R : ℝ) : (twoSteps L R).valid := fun y hy => by
  have hy0 : y ≠ 0 := fun h => hy (by simp [twoSteps, h])
  rcases lt_or_gt_of_ne hy0 with h | h
  · filter_upwards [Iio_mem_nhds h] with u hu
    show (if u < 0 then L else R) = (if y < 0 then L else R)
    rw [if_pos (show u < 0 from hu), if_pos h]
  · filter_upwards [Ioi_mem_nhds h] with u hu
    show (if u < 0 then L else R) = (if y < 0 then L else R)
    rw [if_neg (not_lt.2 (le_of_lt (show 0 < u from hu))), if_neg (not_lt.2 h.le)]

theorem twoSteps_mean (L R : ℝ) : EqOn (twoSteps L R).mean (lensMean L R) H := by
  have h := IGBlueprint.Lib.N25_6Fin.mean_spec (twoSteps_valid L R)
  intro z hz
  have h2 := IGBlueprint.Lib.N9_5Fin.two_mean (S := ((twoSteps L R).changes : Set ℝ)) (Finset.finite_toSet _) h
    (A := R) (B := L) (fun x hx => if_neg (not_lt.2 hx.le)) (fun x hx => if_pos hx) hz
  rw [h2]; rfl

theorem maximal_eqOn {s : Seed} {U : Window} {m m' : ℂ → ℝ} (h : ∀ z ∈ points U, m z = m' z) :
    maximal s U m = maximal s U m' := by
  have hP : ∀ V, ExitPrescription (U := U) s m V = ExitPrescription s m' V := fun V => by
    have h1 : ∀ φ : Test U, ∫ z, m z * φ z = ∫ z, m' z * φ z := fun φ => by
      congr 1; funext z
      by_cases hz : z ∈ points U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm), mul_zero, mul_zero]
    have h2 : ∀ (e : PlaneRay) (t : ℝ) (ψ : ℂ → ℝ), tsupport ψ ⊆ points U →
        ψ * (e.mean s t - m) = ψ * (e.mean s t - m') := fun e t ψ hψ => by
      funext z
      show ψ z * (e.mean s t z - m z) = ψ z * (e.mean s t z - m' z)
      by_cases hz : z ∈ points U
      · rw [h z hz]
      · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (hψ hm), zero_mul, zero_mul]
    have h3 : ∀ (e : PlaneRay) (t : ℝ) (M : Fld U), e.grounded s m t M ↔ e.grounded s m' t M := fun e t M => by
      unfold PlaneRay.grounded
      refine and_congr Iff.rfl (forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun φ =>
        forall_congr' fun _ => ?_)
      have e1 : e.sourceTerm s t m ψ = e.sourceTerm s t m' ψ := by unfold PlaneRay.sourceTerm; rw [h2 e t ψ hψ.2.2.1]
      have e2 : against (m + ψ * (e.mean s t - m)) φ = against (m' + ψ * (e.mean s t - m')) φ := by
        unfold against
        rw [h2 e t ψ hψ.2.2.1]
        congr 1; funext z
        show (m z + _) * φ z = (m' z + _) * φ z
        by_cases hz : z ∈ points U
        · rw [h z hz]
        · rw [image_eq_zero_of_notMem_tsupport fun hm => hz (φ.tsupport_subset hm), mul_zero, mul_zero]
      rw [e1, e2]
    funext J
    unfold ExitPrescription GFF
    simp only [h1, h3]
  have h1 : ∀ V, exitJoint s m V U = exitJoint s m' V U := fun V => by
    unfold exitJoint; rw [hP]
  have h2 : Maximal s U m (exhauster U) = Maximal s U m' (exhauster U) := by
    funext J; unfold Maximal; simp only [h1]
  unfold maximal; rw [h2]

theorem isOpen_upper : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

theorem hWin_ne_top : hWin ≠ ⊤ := fun h => by
  have h0 : (0 : ℂ) ∈ points hWin := by rw [h]; exact mem_univ _
  exact lt_irrefl (0 : ℝ) h0

theorem mem_H_of_mem_around {u w : ℂ} (hw : w ∈ points (around hWin u)) : w + u ∈ H := by
  have hT : hWin ≠ ⊤ := hWin_ne_top
  have ho : IsOpen {w : ℂ | w + u ∈ points hWin} := by
    refine IsOpen.preimage (continuous_id.add continuous_const) ?_
    exact hWin.isOpen
  have e : points (around hWin u) = {w : ℂ | w + u ∈ points hWin} := by
    unfold around
    rw [ite_eq_right hT]
    exact ho.interior_eq
  rw [e] at hw
  exact hw

/-- The law of the auxiliary seen from its seed is the law of the half plane ray. -/
theorem rayLawAt_eq (t j : Bool) (hH : HalfSupply p t j) {u : ℂ} (hu : u ∈ H) (h1 : u.im = 1) :
    rayLawAt p t j u = halfLaw p t j u := by
  obtain ⟨⟨hF, hR⟩, -⟩ := hH.2 u hu h1
  obtain ⟨-, -, hlaw⟩ := hR
  have hT : (Background.proper hWin (seedSteps p t).mean).U ≠ ⊤ := hWin_ne_top
  rw [ite_eq_right hT] at hlaw
  have e : maximal (Seed.flow p.q 0 0) (around hWin u)
      (fun w => lensMean (bankL p t) (bankR p t) (w + u) + rayAngle p t j * (Seed.flow p.q 0 0).σ) =
      maximal (Seed.flow p.q 0 0) (around hWin u)
        (fun w => (seedSteps p t).mean (w + u) + rayAngle p t j * (Seed.flow p.q 0 0).σ) :=
    maximal_eqOn fun w hw => by
      have := twoSteps_mean (bankL p t) (bankR p t) (mem_H_of_mem_around hw)
      show _ = (twoSteps (bankL p t) (bankR p t)).mean (w + u) + _
      rw [this]
  unfold rayLawAt halfLaw
  rw [e]
  have h2 : maximal (Seed.flow p.q 0 0) (around hWin u)
      (fun w => (seedSteps p t).mean (w + u) + rayAngle p t j * (Seed.flow p.q 0 0).σ) =
      (seedSteps p t).law.map (fun x => (halfRay p.q (rayAngle p t j) (seedSteps p t) u x,
        moveField (around hWin u) u (rayAngle p t j * (Seed.flow p.q 0 0).σ) x)) := hlaw.2.symm
  rw [h2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (by exact hlaw.1)]
  rfl

/-- **The sampler of 78.1**, from the two parts. -/
theorem raySampler_of_half (t j : Bool) (hH : HalfSupply p t j) (hM : HalfLawMeasurable p t j) : RaySampler p t j := by
  obtain ⟨μ, hμ, hμe⟩ := hM
  have henc : Measurable encR := IGBlueprint.Lib.N28_2Fin.measurable_encR
  set W : Set ℂ := {u | u ∈ H ∧ u.im = 1} with hW
  have hHm : MeasurableSet W :=
    isOpen_upper.measurableSet.inter (measurableSet_eq_fun Complex.measurable_im measurable_const)
  have hmap : Measurable fun u => (μ u).map encR := (Measure.measurable_map encR henc).comp hμ
  let κ : Kernel ℂ RayStd :=
    ⟨fun u => if u ∈ W then (μ u).map encR else Measure.dirac (encR default),
      Measurable.ite hHm hmap measurable_const⟩
  have hlawP : ∀ u ∈ W, IsProbabilityMeasure (seedSteps p t).law ∧
      Measurable (halfRay p.q (rayAngle p t j) (seedSteps p t) u) := fun u hu =>
    ⟨hH.1, (hH.2 u hu.1 hu.2).1.1⟩
  have hprob : ∀ u ∈ W, IsProbabilityMeasure (halfLaw p t j u) := fun u hu => by
    obtain ⟨h1, h2⟩ := hlawP u hu
    exact (Measure.isProbabilityMeasure_map_iff h2.aemeasurable).2 h1
  have : IsMarkovKernel κ := ⟨fun u => by
    show IsProbabilityMeasure (if u ∈ W then (μ u).map encR else Measure.dirac (encR default))
    split_ifs with hu
    · rw [hμe u hu.1 hu.2]
      have := hprob u hu
      exact (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 this
    · infer_instance⟩
  have : Nonempty RayStd := ⟨encR default⟩
  obtain ⟨f, hf, hfm⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  have hproj : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  refine ⟨W, fun z => decR (f z.1 (Set.projIcc 0 1 zero_le_one z.2)), hHm, ?_, fun u huH h1 => ?_⟩
  · exact IGBlueprint.Lib.N28_2Fin.measurable_decR.comp
      (hf.comp (measurable_fst.prodMk (hproj.comp measurable_snd)))
  have hu : u ∈ W := ⟨huH, h1⟩
  have hlaw := rayLawAt_eq p t j hH huH h1
  refine ⟨iff_of_true hu (hlaw ▸ hprob u hu), fun _ => ?_⟩
  have hfu : Measurable (f u) := hf.comp measurable_prodMk_left
  have hdec : Measurable decR := IGBlueprint.Lib.N28_2Fin.measurable_decR
  have e1 : unif = (volume : Measure I).map ((↑) : I → ℝ) := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact restrict_Ioo_eq_restrict_Icc
  have hm : Measurable fun r : ℝ => decR (f u (Set.projIcc 0 1 zero_le_one r)) :=
    hdec.comp (hfu.comp hproj)
  have e2 : ((fun r : ℝ => decR (f u (Set.projIcc 0 1 zero_le_one r))) ∘ ((↑) : I → ℝ)) = decR ∘ f u := by
    funext s
    simp only [Function.comp_apply, Set.projIcc_val]
  rw [e1, Measure.map_map hm measurable_subtype_coe, e2, ← Measure.map_map hdec hfu, hfm u, hlaw]
  show (if u ∈ W then (μ u).map encR else Measure.dirac (encR default)).map decR = halfLaw p t j u
  rw [if_pos hu, hμe u huH h1]
  obtain ⟨-, hF⟩ := hlawP u hu
  unfold halfLaw
  rw [Measure.map_map henc hF, Measure.map_map hdec (henc.comp hF)]
  refine Measure.map_congr ((hH.2 u huH h1).2.mono fun h hh => ?_)
  show decR (encR (halfRay p.q (rayAngle p t j) (seedSteps p t) u h)) = halfRay p.q (rayAngle p t j) (seedSteps p t) u h
  funext n
  exact IGBlueprint.Lib.N22_1Fin.rayDecode_rayCode (hh n)

end IGBlueprint.E3
end

section
/-! `RaySampler` of 78.1 for seeds at height one, with no further assumption.

For `u.im = 1` the window `H - u` is the fixed half plane `{Im w > -1}`, and only the jump of the boundary values moves with
`u.re`. The level laws are the constructed exit laws of node 22.1 (`Setup.law`): a fixed map of the pasted law of the plane
law and of the free field with the given mean. The mean enters the pasted law only through the free field, which is a
translate of the zero boundary field. So all level laws, hence the law of the ray, are measurable in `u.re`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.E3

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N28_2Fin (RayStd decR encR)

/-! ### The pasted law on rectangles, and its dependence on the second law -/

section Glue

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace Z] [Nonempty Z] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → Y} {g : Z → Y}

theorem glue_prod {P : Measure Z} [IsProbabilityMeasure P] (hf : Measurable f) (hg : Measurable g)
    (hac : P.map g ≪ ν.map f) {A : Set X} {B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    glue ν P f g hf (A ×ˢ B) = ∫⁻ z in B, ((ν.restrict A).map f).rnDeriv (ν.map f) (g z) ∂ P := by
  have hw := isProb_weight (P := P) hf hg hac
  have hd : Measurable ((P.map g).rnDeriv (ν.map f)) := Measure.measurable_rnDeriv _ _
  have hq : Measurable (((ν.restrict A).map f).rnDeriv (ν.map f)) := Measure.measurable_rnDeriv _ _
  have hκ : Measurable fun y => condDistrib id g P y B := Kernel.measurable_coe _ hB
  have h1 : glue ν P f g hf (A ×ˢ B) = ∫⁻ y, (P.map g).rnDeriv (ν.map f) y * condDistrib id g P y B
      ∂((ν.restrict A).map f) := by
    unfold glue
    rw [Measure.compProd_apply_prod hA hB]
    have e : ∀ x, (condDistrib id g P).comap f hf x B = condDistrib id g P (f x) B := fun x => rfl
    simp only [e]
    have hdf : Measurable fun x => (P.map g).rnDeriv (ν.map f) (f x) := hd.comp hf
    have hκf : Measurable fun x => condDistrib id g P (f x) B := hκ.comp hf
    rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hdf hκf hA]
    exact (lintegral_map (μ := ν.restrict A)
      (f := fun y => (P.map g).rnDeriv (ν.map f) y * condDistrib id g P y B) (hd.mul hκ) hf).symm
  have hle : (ν.restrict A).map f ≪ ν.map f :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map hf
  have h2 : ∫⁻ y, (P.map g).rnDeriv (ν.map f) y * condDistrib id g P y B ∂((ν.restrict A).map f) =
      ∫⁻ y, ((ν.restrict A).map f).rnDeriv (ν.map f) y * condDistrib id g P y B ∂(P.map g) := by
    refine (lintegral_rnDeriv_mul hle (hd.mul hκ).aemeasurable).symm.trans
      (Eq.trans ?_ (lintegral_rnDeriv_mul hac (hq.mul hκ).aemeasurable))
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    ring
  have h3 : ∫⁻ y, ((ν.restrict A).map f).rnDeriv (ν.map f) y * condDistrib id g P y B ∂(P.map g) =
      ∫⁻ z in B, ((ν.restrict A).map f).rnDeriv (ν.map f) (g z) ∂ P := by
    have hF : Measurable fun w : Y × Z =>
        ((ν.restrict A).map f).rnDeriv (ν.map f) w.1 * B.indicator (fun _ => (1 : ℝ≥0∞)) w.2 :=
      (hq.comp measurable_fst).mul ((measurable_const.indicator hB).comp measurable_snd)
    have hc := compProd_map_condDistrib (μ := P) (X := g) (Y := id) hg.aemeasurable aemeasurable_id
    have h4 := lintegral_map (μ := P) (g := fun z => (g z, id z)) hF (hg.prodMk measurable_id)
    rw [← hc, Measure.lintegral_compProd hF] at h4
    have h5 : ∀ y, ∫⁻ z, ((ν.restrict A).map f).rnDeriv (ν.map f) y * B.indicator (fun _ => (1 : ℝ≥0∞)) z
        ∂(condDistrib id g P y) = ((ν.restrict A).map f).rnDeriv (ν.map f) y * condDistrib id g P y B := fun y => by
      rw [lintegral_const_mul _ (measurable_const.indicator hB), lintegral_indicator_const hB, one_mul]
    simp only [h5] at h4
    rw [h4, ← lintegral_indicator hB]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ B
    · simp [hz]
    · simp [hz]
  rw [h1, h2, h3]

theorem measurable_glue {ι : Type} [MeasurableSpace ι] {P : ι → Measure Z} [∀ a, IsProbabilityMeasure (P a)]
    (hP : Measurable P) (hf : Measurable f) (hg : Measurable g) (hac : ∀ a, (P a).map g ≪ ν.map f) :
    Measurable fun a => glue ν (P a) f g hf := by
  have : ∀ a, IsProbabilityMeasure (glue ν (P a) f g hf) := fun a => by
    have := isProb_weight (P := P a) hf hg (hac a)
    unfold glue
    infer_instance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm isPiSystem_prod ?_
  rintro s ⟨A, hA, B, hB, rfl⟩
  have e : ∀ a, glue ν (P a) f g hf (A ×ˢ B) =
      ∫⁻ z, B.indicator (fun z => ((ν.restrict A).map f).rnDeriv (ν.map f) (g z)) z ∂(P a) := fun a => by
    rw [glue_prod hf hg (hac a) hA hB, lintegral_indicator hB]
  simp only [e]
  exact (Measure.measurable_lintegral ((Measure.measurable_rnDeriv _ _ |>.comp hg).indicator hB)).comp hP

end Glue

/-! ### The means and the free fields -/

variable (p : PairParameters) (t j : Bool)

/-- The fixed window of all seeds at height one. -/
abbrev hW1 : Window := around hWin Complex.I

/-- The mean of the field seen from the seed `a + i`. -/
def mA (a : ℝ) : ℂ → ℝ := fun w =>
  lensMean (bankL p t) (bankR p t) (w + ((a : ℂ) + Complex.I)) + rayAngle p t j * (Seed.flow p.q 0 0).σ

theorem proper_mA (a : ℝ) : properData hW1 (mA p t j a) := by
  have h := IGBlueprint.Lib.N27_1.properData_aroundI 0
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun w hw => ?_⟩
  have hw' : -1 < w.im := IGBlueprint.Lib.N27_1.mem_aroundI.1 hw
  have hs : w + ((a : ℂ) + Complex.I) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
    simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im]
    linarith
  have hf : AnalyticAt ℂ (fun z => (((bankL p t - bankR p t) / π : ℝ) : ℂ) * Complex.log (z + ((a : ℂ) + Complex.I)) +
      ((bankR p t + rayAngle p t j * (Seed.flow p.q 0 0).σ : ℝ) : ℂ) * Complex.I) w :=
    (analyticAt_const.mul (AnalyticAt.clog (f := fun z => z + ((a : ℂ) + Complex.I))
      (analyticAt_id.add analyticAt_const) hs)).add analyticAt_const
  have e : mA p t j a = fun z => ((((bankL p t - bankR p t) / π : ℝ) : ℂ) * Complex.log (z + ((a : ℂ) + Complex.I)) +
      ((bankR p t + rayAngle p t j * (Seed.flow p.q 0 0).σ : ℝ) : ℂ) * Complex.I).im := by
    funext z
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.log_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, add_zero, mul_one]
    unfold mA lensMean
    ring
  rw [e]
  exact hf.harmonicAt_im

/-- The free field with mean `mA a` is the zero boundary field plus `mA a`, so its law is measurable in `a`. -/
theorem measurable_gff_mA : Measurable fun a => gffLaw hW1 (mA p t j a) := by
  have hZ : ZBAdmissible hW1 := (proper_mA p t j 0).1.2
  have hloc : ∀ a, LocallyIntegrableOn (mA p t j a) (points hW1) := fun a =>
    locallyIntegrableOn_of_proper (proper_mA p t j a)
  set P0 : Measure (Fld hW1) := gffLaw hW1 (fun _ => 0)
  have hP0 : IsProbabilityMeasure P0 := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hZ locallyIntegrableOn_zero
  have e : ∀ a, gffLaw hW1 (mA p t j a) = P0.map fun T => T + regular hW1 (mA p t j a) := fun a => by
    refine (gff_map_eq (proper_mA p t j a) (P := P0) (h := fun T => T + regular hW1 (mA p t j a)) ?_).symm
    refine (IGBlueprint.Lib.N25_2.gff_iff (hloc a)).2 ⟨hP0, IGBlueprint.Lib.N25_2.measurable_add_fld _, ?_⟩
    simp only [add_sub_cancel_right]
    exact IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero hZ
  have hm : Measurable (Function.uncurry fun (a : ℝ) (z : ℂ) => mA p t j a z) := by
    unfold mA lensMean Function.uncurry
    exact ((measurable_const.add (measurable_const.mul
      ((Complex.measurable_arg.comp (measurable_snd.add ((Complex.measurable_ofReal.comp measurable_fst).add
        measurable_const))).div_const _))).add measurable_const)
  have hreg : Measurable fun a => regular hW1 (mA p t j a) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    have h1 : (fun a => regular hW1 (mA p t j a) φ) = fun a => ∫ z, mA p t j a z * φ z := by
      funext a
      exact IGBlueprint.Lib.N25_2.regular_apply (hloc a) φ
    rw [h1]
    have h2 : Measurable (Function.uncurry fun (a : ℝ) (z : ℂ) => mA p t j a z * φ z) :=
      hm.mul (φ.continuous.measurable.comp measurable_snd)
    exact (h2.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have hadd : Measurable fun x : ℝ × Fld hW1 => x.2 + regular hW1 (mA p t j x.1) :=
    measurable_distOn_iff.2 fun φ => ((measurable_distOn_apply φ).comp measurable_snd).add
      ((measurable_distOn_apply φ).comp (hreg.comp measurable_fst))
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h3 : ∀ a, gffLaw hW1 (mA p t j a) s =
      P0 (Prod.mk a ⁻¹' ((fun x : ℝ × Fld hW1 => x.2 + regular hW1 (mA p t j x.1)) ⁻¹' s)) := fun a => by
    rw [e a, Measure.map_apply (IGBlueprint.Lib.N25_2.measurable_add_fld _) hs]
    rfl
  simp only [h3]
  exact measurable_measure_prodMk_left (hadd hs)

/-! ### The level laws -/

theorem level (hp : p.good) {V : Window} (hV : exitWindow V hW1) :
    Measurable (fun a => (exitJoint (Seed.flow p.q 0 0) (mA p t j a) V hW1).map Prod.fst) ∧
      ∀ a, IsProbabilityMeasure ((exitJoint (Seed.flow p.q 0 0) (mA p t j a) V hW1).map Prod.fst) ∧
        ∀ᵐ γ ∂((exitJoint (Seed.flow p.q 0 0) (mA p t j a) V hW1).map Prod.fst), γ ∈ Good := by
  set s := Seed.flow p.q 0 0 with hsdef
  have hs : s.good := IGBlueprint.Lib.N26_1Fin.flow_good p.q hp.1
  obtain ⟨O, hO, hVO⟩ := exists_outer (proper_mA p t j 0) hV
  obtain ⟨T, M₀, S0⟩ := exists_setup hs (proper_mA p t j 0) hV.1 hO.2.2 hVO
  have S : ∀ a, Setup s (entrance s) (mA p t j a) V O hW1 T M₀ := fun a =>
    ⟨S0.hp, S0.hJ, S0.hsnd, S0.hcan, proper_mA p t j a, S0.hOU, S0.h0, S0.hVO, S0.h0V, S0.hT0, S0.hleave, S0.base⟩
  have := S0.hJ.1
  have hJ : ∀ a, exitJoint s (mA p t j a) V hW1 = (S a).law := fun a =>
    (eq_exitJoint (uniqueExit s hs hW1 _ (proper_mA p t j a) V hV) (S a).prescription).symm
  -- the integer, measurably and without the mean
  have h1 : ∀ k, AEMeasurable (fun x => M₀ x (nearTest k)) (entrance s) := fun k =>
    ((mean_aesm (F := hist fun _ => T) S0.base.green _).mono (fst_le (ν := entrance s) fun _ => T)).aemeasurable
  let lv : PlanePair s × Fld hW1 → ℤ := fun x =>
    nIdx s.r (fun k => x.2 (toW hW1 (nearTest k)) - (h1 k).mk _ x.1) + (0 - turn (x.1.1.U T))
  have hlv : Measurable lv := by
    have h2 : Measurable fun x : PlanePair s × Fld hW1 =>
        nIdx s.r (fun k => x.2 (toW hW1 (nearTest k)) - (h1 k).mk _ x.1) :=
      (measurable_nIdx s.r).comp (measurable_pi_iff.2 fun k =>
        ((measurable_distOn_apply _).comp measurable_snd).sub ((h1 k).measurable_mk.comp measurable_fst))
    have h3 : Measurable fun x : PlanePair s × Fld hW1 => 0 - turn (x.1.1.U T) :=
      (measurable_of_countable fun n : ℤ => 0 - n).comp ((measurable_turnAt T).comp measurable_fst.fst)
    exact (measurable_of_countable fun y : ℤ × ℤ => y.1 + y.2).comp (h2.prodMk h3)
  let Ψ : PlanePair s × Fld hW1 → PlaneRay := fun x => onGood (fun e => e.exitRay V) (x.1.1.addIndex (lv x))
  have hΨ : Measurable Ψ := (measurable_onGood (measurable_exitRay V)).comp
    (measurable_addIndexP.comp (hlv.prodMk measurable_fst.fst))
  have hlaw : ∀ a, (exitJoint s (mA p t j a) V hW1).map Prod.fst = (S a).Q.map Ψ := fun a => by
    rw [hJ a]
    unfold Setup.law
    rw [Measure.map_map measurable_fst (S a).measurable_pairMap]
    refine Measure.map_congr ?_
    have h4 : ∀ᵐ x ∂(entrance s), ∀ k, M₀ x (nearTest k) = (h1 k).mk _ x :=
      ae_all_iff.2 fun k => (h1 k).ae_eq_mk
    filter_upwards [(S a).pairMap_eq, (S a).ae_of_plane h4, (S a).ae_of_plane (S a).ae_good_plane] with x e1 e2 e3
    have e4 : lv x = lvl T M₀ x := by
      show nIdx s.r _ + _ = nIdx s.r _ + _
      congr 2
      funext k
      rw [e2 k]
    show ((S a).pairMap x).1 = Ψ x
    rw [e1]
    show (x.1.1.addIndex (lvl T M₀ x)).exitRay V = onGood (fun e => e.exitRay V) (x.1.1.addIndex (lv x))
    rw [e4, onGood_eq (IGBlueprint.Lib.N26_1Fin.good_addIndex e3 _)]
  have hQ : Measurable fun a => (S a).Q := by
    have : StandardBorelSpace (Fld hW1) := LQGMetric.standardBorelSpace_distOn hW1
    have : Nonempty (Fld hW1) := ⟨0⟩
    have hle : O ≤ hW1 := subset_closure.trans hO.2.2.2
    have hP : ∀ a, IsProbabilityMeasure (gffLaw hW1 (mA p t j a)) := fun a =>
      IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (proper_mA p t j a).1.2
        (locallyIntegrableOn_of_proper (proper_mA p t j a))
    exact measurable_glue (ν := entrance s) (measurable_gff_mA p t j) (measurable_pr (p := s) (O := O) S0.hp)
      (measurable_rd hle) fun a => (paste_equiv S0.hp S0.hsnd (proper_mA p t j a) S0.hOU ⟨0, S0.h0⟩).1
  refine ⟨?_, fun a => ⟨?_, ?_⟩⟩
  · simp only [hlaw]
    exact (Measure.measurable_map Ψ hΨ).comp hQ
  · have := (S a).prob_law
    rw [hJ a]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  · rw [hJ a]
    exact (ae_map_iff measurable_fst.aemeasurable IGBlueprint.Lib.N22_1Fin.measurableSet_good).2
      (ae_good (S a).prescription)

/-! ### The law of the ray -/

/-- The law of the flow ray seen from `a + i`. -/
def rayA (a : ℝ) : Measure Ray := (maximal (Seed.flow p.q 0 0) hW1 (mA p t j a)).map Prod.fst

/-- The ray of level `i` from the ray of level `i + k`. -/
def down (V : ℕ → Window) : ℕ → ℕ → PlaneRay → PlaneRay
  | 0, _ => id
  | k + 1, i => onGood (fun e => e.exitRay (V i)) ∘ down V k (i + 1)

theorem measurable_down (V : ℕ → Window) : ∀ k i, Measurable (down V k i)
  | 0, _ => measurable_id
  | k + 1, i => (measurable_onGood (measurable_exitRay (V i))).comp (measurable_down V k (i + 1))

theorem eq_down {V : ℕ → Window} {γ : Ray} (h : ∀ i, onGood (fun e => e.exitRay (V i)) (γ (i + 1)) = γ i) :
    ∀ k i, γ i = down V k i (γ (i + k))
  | 0, _ => rfl
  | k + 1, i => by
    have h1 := eq_down h k (i + 1)
    rw [show i + 1 + k = i + (k + 1) by omega] at h1
    show γ i = onGood (fun e => e.exitRay (V i)) (down V k (i + 1) (γ (i + (k + 1))))
    rw [← h1, h i]

theorem ray_family (hp : p.good) : (Measurable fun a => rayA p t j a) ∧
    ∀ a, IsProbabilityMeasure (rayA p t j a) ∧ ∀ᵐ γ ∂(rayA p t j a), ∀ n, γ n ∈ Good := by
  set s := Seed.flow p.q 0 0 with hsdef
  have hs : s.good := IGBlueprint.Lib.N26_1Fin.flow_good p.q hp.1
  set V := exhauster hW1 with hVdef
  have hW : Exhausts hW1 V := Classical.epsilon_spec (exists_exhausts_of_proper (proper_mA p t j 0))
  have hM : ∀ a, Maximal s hW1 (mA p t j a) V (maximal s hW1 (mA p t j a)) := fun a => by
    have hE : ∀ V', exitWindow V' hW1 → ∃ J : Measure (ExitPair hW1), ExitPrescription s (mA p t j a) V' J :=
      fun V' hV' => by
        obtain ⟨O, hO, hVO⟩ := exists_outer (proper_mA p t j a) hV'
        obtain ⟨T, M₀, S⟩ := exists_setup hs (proper_mA p t j a) hV'.1 hO.2.2 hVO
        exact ⟨_, S.prescription⟩
    exact Classical.epsilon_spec (maximal_spec (proper_mA p t j a) hE
      (fun V' hV' => uniqueExit s hs hW1 _ (proper_mA p t j a) V' hV') hW).exists
  have hlev := fun i => level p t j hp (V := V i) (hW.1 i).1
  have hco : ∀ a i, AEMeasurable (fun x : MaxPair hW1 => x.1 i) (maximal s hW1 (mA p t j a)) ∧
      (maximal s hW1 (mA p t j a)).map (fun x => x.1 i) = (exitJoint s (mA p t j a) (V i) hW1).map Prod.fst :=
    fun a i => by
      have h := (hM a).2.2 i
      have hm : Measurable fun x : MaxPair hW1 => x.1 i := (measurable_pi_apply i).comp measurable_fst
      refine ⟨hm.aemeasurable, ?_⟩
      rw [← h.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h.1]
      rfl
  have hgood : ∀ a, ∀ᵐ x ∂(maximal s hW1 (mA p t j a)), ∀ i, x.1 i ∈ Good := fun a => by
    refine ae_all_iff.2 fun i => ?_
    have h := ((hlev i).2 a).2
    rw [← (hco a i).2] at h
    exact ae_of_ae_map (hco a i).1 h
  have hcons : ∀ a, ∀ᵐ x ∂(maximal s hW1 (mA p t j a)), ∀ i,
      onGood (fun e => e.exitRay (V i)) (x.1 (i + 1)) = x.1 i := fun a => by
    filter_upwards [(hM a).2.1, hgood a] with x h1 h2 i
    rw [onGood_eq (h2 (i + 1))]
    exact (h1 i).2
  have hprob : ∀ a, IsProbabilityMeasure (rayA p t j a) := fun a => by
    have := (hM a).1
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 this
  refine ⟨?_, fun a => ⟨hprob a, ?_⟩⟩
  · have := hprob
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_squareCylinders (ι := ℕ) (α := fun _ => PlaneRay)).symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        (fun _ => Set.mem_setOf.2 MeasurableSet.univ)) ?_
    rintro S ⟨F, B, hB, rfl⟩
    have hBm : ∀ i, MeasurableSet (B i) := fun i => hB i (mem_univ _)
    set n := F.sup id with hn
    set C : Set PlaneRay := ⋂ i ∈ F, down V (n - i) i ⁻¹' B i with hC
    have hCm : MeasurableSet C :=
      Finset.measurableSet_biInter _ fun i _ => measurable_down V _ _ (hBm i)
    have hSm : MeasurableSet ((F : Set ℕ).pi B) := MeasurableSet.pi F.countable_toSet fun i _ => hBm i
    have e : ∀ a, rayA p t j a ((F : Set ℕ).pi B) =
        (exitJoint s (mA p t j a) (V n) hW1).map Prod.fst C := fun a => by
      rw [← (hco a n).2, Measure.map_apply₀ (hco a n).1 hCm.nullMeasurableSet]
      unfold rayA
      rw [Measure.map_apply measurable_fst hSm]
      refine measure_congr ?_
      filter_upwards [hcons a] with x hx
      refine propext ?_
      show x.1 ∈ (F : Set ℕ).pi B ↔ x.1 n ∈ C
      rw [hC, mem_iInter₂]
      refine forall₂_congr fun i hi => ?_
      have hin : i ≤ n := Finset.le_sup (f := id) (Finset.mem_coe.1 hi)
      have h1 := eq_down hx (n - i) i
      rw [show i + (n - i) = n by omega] at h1
      show x.1 i ∈ B i ↔ down V (n - i) i (x.1 n) ∈ B i
      rw [← h1]
    simp only [e]
    exact (Measure.measurable_coe hCm).comp (hlev n).1
  · exact (ae_map_iff measurable_fst.aemeasurable (by
      rw [show {γ : Ray | ∀ n, γ n ∈ Good} = ⋂ n, (fun γ : Ray => γ n) ⁻¹' Good by
        ext; simp]
      exact MeasurableSet.iInter fun n => measurable_pi_apply n IGBlueprint.Lib.N22_1Fin.measurableSet_good)).2
      (hgood a)

/-! ### The sampler -/

theorem rayLawAt_height_one {u : ℂ} (hu : u.im = 1) : rayLawAt p t j u = rayA p t j u.re := by
  have hU : around hWin u = hW1 := by
    have e : {w : ℂ | w + u ∈ points hWin} = {w : ℂ | w + Complex.I ∈ points hWin} := by
      ext w
      show 0 < (w + u).im ↔ 0 < (w + Complex.I).im
      rw [Complex.add_im, Complex.add_im, hu, Complex.I_im]
    unfold hW1 around
    rw [e]
  have hm : (fun w => lensMean (bankL p t) (bankR p t) (w + u) + rayAngle p t j * (Seed.flow p.q 0 0).σ) =
      mA p t j u.re := by
    have e : ((u.re : ℂ) + Complex.I) = u := Complex.ext (by simp) (by simp [hu])
    funext w
    unfold mA
    rw [e]
  unfold rayLawAt rayA
  rw [hm]
  exact congrArg (fun U => (maximal (Seed.flow p.q 0 0) U (mA p t j u.re)).map Prod.fst) hU

/-- The law of the flow ray from a seed at height one is measurable in the seed, and it is a probability. -/
theorem rayLaw_measurable_height_one (hp : p.good) :
    ∃ μ : ℂ → Measure Ray, Measurable μ ∧
      ∀ u : ℂ, u.im = 1 → rayLawAt p t j u = μ u ∧ IsProbabilityMeasure (rayLawAt p t j u) := by
  have h := ray_family p t j hp
  refine ⟨fun u => rayA p t j u.re, h.1.comp Complex.measurable_re, fun u hu => ?_⟩
  have e := rayLawAt_height_one p t j hu
  exact ⟨e, e ▸ (h.2 u.re).1⟩

/-- **The sampler of 78.1 for seeds at height one.** -/
theorem raySampler_height_one (hp : p.good) :
    ∃ (G : Set ℂ) (F : ℂ × ℝ → Ray), MeasurableSet G ∧ Measurable F ∧
      ∀ u ∈ H, u.im = 1 → (u ∈ G ↔ IsProbabilityMeasure (rayLawAt p t j u)) ∧
        (u ∈ G → unif.map (fun r => F (u, r)) = rayLawAt p t j u) := by
  have h := ray_family p t j hp
  have henc : Measurable encR := IGBlueprint.Lib.N28_2Fin.measurable_encR
  have hdec : Measurable decR := IGBlueprint.Lib.N28_2Fin.measurable_decR
  let κ : Kernel ℝ RayStd := ⟨fun a => (rayA p t j a).map encR, (Measure.measurable_map encR henc).comp h.1⟩
  have : IsMarkovKernel κ := ⟨fun a => by
    have := (h.2 a).1
    exact (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 this⟩
  have : Nonempty RayStd := ⟨encR default⟩
  obtain ⟨f, hf, hfm⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  have hproj : Measurable (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc.measurable
  refine ⟨univ, fun z => decR (f z.1.re (Set.projIcc 0 1 zero_le_one z.2)), MeasurableSet.univ, ?_,
    fun u _ hu => ?_⟩
  · exact hdec.comp (hf.comp ((Complex.measurable_re.comp measurable_fst).prodMk (hproj.comp measurable_snd)))
  have hlaw := rayLawAt_height_one p t j hu
  refine ⟨iff_of_true (mem_univ _) (hlaw ▸ (h.2 u.re).1), fun _ => ?_⟩
  have hfu : Measurable (f u.re) := hf.comp measurable_prodMk_left
  have e1 : unif = (volume : Measure I).map ((↑) : I → ℝ) := by
    rw [unitInterval.measurePreserving_coe.map_eq]
    exact restrict_Ioo_eq_restrict_Icc
  have hm : Measurable fun r : ℝ => decR (f u.re (Set.projIcc 0 1 zero_le_one r)) := hdec.comp (hfu.comp hproj)
  have e2 : ((fun r : ℝ => decR (f u.re (Set.projIcc 0 1 zero_le_one r))) ∘ ((↑) : I → ℝ)) = decR ∘ f u.re := by
    funext s
    simp only [Function.comp_apply, Set.projIcc_val]
  show unif.map (fun r : ℝ => decR (f u.re (Set.projIcc 0 1 zero_le_one r))) = rayLawAt p t j u
  rw [e1, Measure.map_map hm measurable_subtype_coe, e2, ← Measure.map_map hdec hfu, hfm u.re, hlaw]
  show ((rayA p t j u.re).map encR).map decR = rayA p t j u.re
  rw [Measure.map_map hdec henc]
  conv_rhs => rw [← Measure.map_id (μ := rayA p t j u.re)]
  refine Measure.map_congr ((h.2 u.re).2.mono fun γ hγ => ?_)
  funext n
  exact IGBlueprint.Lib.N22_1Fin.rayDecode_rayCode (hγ n)

/-- PART B of the root, with no further assumption. -/
theorem raySampler (hp : p.good) (t j : Bool) : RaySampler p t j :=
  raySampler_height_one p t j hp

/-- E6a from the measurability of the chart seed alone. -/
theorem aux_kernel_of_seed (P : Measure DirectedPair) (hp : p.good) (e : Exp) (hA : ∀ j, SeedMeasurable P e j) :
    ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true) :=
  aux_kernel_of_parts p P e hA (raySampler p hp)

/-- E3a from the measurability of the chart seed alone. -/
theorem source_exists_of_seed (P J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (hJ : J = P) (e : Exp) (hA : ∀ j, SeedMeasurable P e j) : Nonempty (Source p J e) :=
  source_exists_of_parts p P J hp hP hJ e hA (raySampler p hp)

end IGBlueprint.E3
end

section
/-! Copies of library lemmas on lifts, their order and lens charts, restated over the definitions of
`P781.BlockQ2` (the library modules that hold them cannot be imported next to it). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N74_1Ray

local notation "I" => unitInterval
/-- An injective continuous time correspondence on `[0,1]` is an increasing change of time after rescaling. -/
theorem exists_clock {R : ℝ → ℝ} (hc : ContinuousOn R unitInterval) (hi : InjOn R unitInterval) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u : unitInterval, R u = R 0 + (R 1 - R 0) * (e u : ℝ) := by
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hne : R 1 - R 0 ≠ 0 := sub_ne_zero.2 (fun h => one_ne_zero (hi h1 h0 h))
  let f := fun u : ℝ => (R u - R 0) / (R 1 - R 0)
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := div_self hne
  have hfc : ContinuousOn f unitInterval := (hc.sub continuousOn_const).div_const _
  have hfi : InjOn f unitInterval := by
    intro a ha b hb he
    apply hi ha hb
    have hh : R a - R 0 = R b - R 0 := (div_left_inj' hne).1 he
    linarith
  have hfm : StrictMonoOn f unitInterval := by
    apply ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one _ hfc hfi
    rw [hf0, hf1]
    exact zero_le_one
  let g (u : unitInterval) : unitInterval := ⟨f u, by
    refine ⟨?_, ?_⟩
    · rw [← hf0]; exact hfm.monotoneOn h0 u.2 u.2.1
    · rw [← hf1]; exact hfm.monotoneOn u.2 h1 u.2.2⟩
  have hgm : StrictMono g := fun u v huv => hfm u.2 v.2 huv
  have hgs : Surjective g := by
    intro u
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hfc
      (show (u : ℝ) ∈ Icc (f 0) (f 1) by rw [hf0, hf1]; exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  refine ⟨hgm.orderIsoOfSurjective g hgs, fun u => ?_⟩
  change R u = R 0 + (R 1 - R 0) * f u
  dsimp only [f]
  field_simp
  ring

/-- An arc of one line inside the other line is a common piece. -/
theorem shared_of_sub {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hIa : a.I = univ)
    (hIb : b.I = univ) {s t : ℝ} (hst : s < t) (hsub : a.pos '' Icc s t ⊆ range b.pos) : a.sharedAny b := by
  let ATime := fun u : ℝ => s + (t-s)*u
  have hAc : Continuous ATime := continuous_const.add (continuous_const.mul continuous_id)
  have hAi : Injective ATime := fun u v he => mul_left_cancel₀ (sub_ne_zero.2 hst.ne') (add_left_cancel he)
  have hMap : MapsTo ATime unitInterval (Icc s t) := by
    intro u hu
    have h1 : 0 ≤ (t-s)*u := mul_nonneg (sub_nonneg.2 hst.le) hu.1
    have h2 : (t-s)*u ≤ t-s := mul_le_of_le_one_right (sub_nonneg.2 hst.le) hu.2
    change s ≤ s+(t-s)*u ∧ s+(t-s)*u ≤ t
    exact ⟨by linarith, by linarith⟩
  let R := invFun b.pos ∘ a.pos ∘ ATime
  have hR (u : ℝ) (hu : u ∈ unitInterval) : b.pos (R u) = a.pos (ATime u) :=
    invFun_eq (hsub (mem_image_of_mem _ (hMap hu)))
  have hRc : ContinuousOn R unitInterval :=
    (continuousOn_time hb).comp (ha.cont.comp hAc).continuousOn fun u hu => hsub (mem_image_of_mem _ (hMap hu))
  have hRi : InjOn R unitInterval := by
    intro u hu v hv he
    exact hAi (ha.inj (by rw [← hR u hu, ← hR v hv, he]))
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he⟩ := exists_clock hRc hRi
  have hpt : Continuous pt := OnePoint.continuous_coe
  let A : RawCurve := ⟨fun u => pt (a.pos (ATime u)), hpt.comp (ha.cont.comp (hAc.comp continuous_subtype_val))⟩
  let B : RawCurve := ⟨fun u => pt (b.pos (R 0 + (R 1 - R 0) * u)),
    hpt.comp (hb.cont.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))⟩
  have hcost : matchCost A B = 0 := N1_2.matchCost_eq_zero_of e fun u => by
    change pt (a.pos (ATime u)) = pt (b.pos (R 0 + (R 1 - R 0) * (e u : ℝ)))
    rw [← he u, hR u u.2]
  refine ⟨s, by rw [hIa]; trivial, t, by rw [hIa]; trivial, R 0, by rw [hIb]; trivial, R 1, by rw [hIb]; trivial, hst,
    fun h => zero_ne_one (hRi h0 h1 h), ?_⟩
  have haeq : a.piece s t = Curve.ofRaw A := N17_2Chart.ofFun_eq fun u => rfl
  have hbeq : b.piece (R 0) (R 1) = Curve.ofRaw B := N17_2Chart.ofFun_eq fun u => rfl
  rw [haeq, hbeq]
  exact Quot.sound hcost

theorem proper_of_line {a : Passage} (h : a.line) : ProperLine a.pos ∧ a.I = univ :=
  ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.1⟩

theorem deck_comp (m n : ℤ) (f : ℝ → ℂ) : deck m ∘ deck n ∘ f = deck (m + n) ∘ f := by
  funext t; exact deck_add _ _ _

theorem proper_deck {f : ℝ → ℂ} (hf : N29_1.ProperLine f) (i : ℤ) :
    N29_1.ProperLine (deck i ∘ f) := by
  have hre : Complex.re ∘ (deck i ∘ f) = Complex.re ∘ f := by
    funext t
    simp [deck, Complex.mul_re, Complex.mul_im]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Continuous.comp (g := deck i) (by unfold deck; fun_prop) hf.cont
  · intro x y h
    exact hf.inj (add_right_cancel (b := (fullTurn * i * Complex.I : ℂ)) h)
  · rw [hre]; exact hf.lo
  · rw [hre]; exact hf.hi

structure Core (f g : ℝ → ℂ) : Prop where
  lf : ProperLine f
  lg : ProperLine g
  lo : Below f g
  hi : Below g (deck 1 ∘ f)
  n1 : ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g
  n2 : ∀ s t : ℝ, s < t → ¬ g '' Icc s t ⊆ range (deck 1 ∘ f)

theorem core_of_ordered {a b : Passage} {x : DirectedPair} (h : orderedLifts a b x) : Core a.pos b.pos := by
  obtain ⟨⟨ha, -⟩, ⟨hb, -⟩, H⟩ := h
  obtain ⟨fa, ia⟩ := proper_of_line ha
  obtain ⟨fb, ib⟩ := proper_of_line hb
  obtain ⟨l1, l2, n1, n2, -⟩ := H 0
  have ea : (a.translate 0).pos = a.pos := deck_zero_comp _
  have eb : (b.translate 0).pos = b.pos := deck_zero_comp _
  refine ⟨fa,fb,?_,?_,fun s t hst hs => ?_,fun s t hst hs => ?_⟩
  · have : Below (a.translate 0).pos (b.translate 0).pos := ⟨l1.1, l1.2.1⟩
    rwa [ea, eb] at this
  · have : Below (b.translate 0).pos (deck 1 ∘ a.pos) := ⟨l2.1, l2.2.1⟩
    rwa [eb] at this
  · exact n1 (shared_of_sub (by rw [ea]; exact fa) (by rw [eb]; exact fb) ia ib hst (by rw [ea, eb]; exact hs))
  · exact n2 (shared_of_sub (by rw [eb]; exact fb) (proper_deck fa 1) ib ia hst (by rw [eb]; exact hs))

variable {f g : ℝ → ℂ}

/-- Translation of two ordered lines. -/
theorem below_trans (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (n : ℤ) : Below (deck n ∘ f) (deck n ∘ g) := by
  have key (z : ℂ) : deck n (deck (-n) z) = z := by simp only [deck]; push_cast; ring
  have a (z : ℂ) := side_deck hf 0 n (deck (-n) z)
  have b (z : ℂ) := side_deck hg 0 n (deck (-n) z)
  simp only [key,zero_add,deck_zero_comp] at a b
  exact ⟨fun z hz => (b z).2.2 (h.1 ((a z).2.1 hz)),fun z hz => (a z).1.2 (h.2 ((b z).1.1 hz))⟩

theorem sub_trans {S : Set ℝ} (n : ℤ) : (deck n ∘ f) '' S ⊆ range (deck n ∘ g) ↔ f '' S ⊆ range g := by
  have hi : Injective (deck n) := fun x y h => add_right_cancel h
  rw [image_comp,range_comp,image_subset_image_iff hi]

theorem Core.trans (h : Core f g) (n : ℤ) : Core (deck n ∘ f) (deck n ∘ g) := by
  have e : deck 1 ∘ deck n ∘ f = deck n ∘ deck 1 ∘ f := by rw [deck_comp,deck_comp,add_comm]
  refine ⟨proper_deck h.lf n,proper_deck h.lg n,below_trans h.lf h.lg h.lo n,?_,fun s t hst => ?_,fun s t hst => ?_⟩
  · rw [e]; exact below_trans h.lg (proper_deck h.lf 1) h.hi n
  · rw [sub_trans]; exact h.n1 s t hst
  · rw [e,sub_trans]; exact h.n2 s t hst

theorem proper_time (h : ProperLine f) (o : ℝ ≃o ℝ) : ProperLine (f ∘ o) :=
  ⟨h.cont.comp o.continuous,h.inj.comp o.injective,h.lo.comp o.tendsto_atBot,h.hi.comp o.tendsto_atTop⟩

theorem range_time (f : ℝ → ℂ) (o : ℝ ≃o ℝ) : range (f ∘ o) = range f := o.surjective.range_comp f

theorem up_congr (h : range f = range g) : upSet f = upSet g := by unfold upSet; rw [h]

theorem down_congr (h : range f = range g) : downSet f = downSet g := by unfold downSet; rw [h]

theorem below_congr {f' g' : ℝ → ℂ} (hf : range f = range f') (hg : range g = range g') (h : Below f g) : Below f' g' := by
  unfold Below at h ⊢
  rwa [up_congr hf,up_congr hg,down_congr hf,down_congr hg] at h

theorem arc_time (o : ℝ ≃o ℝ) (s t : ℝ) : (f ∘ o) '' Icc s t = f '' Icc (o s) (o t) := by
  rw [image_comp,o.image_Icc]

theorem Core.time (h : Core f g) (o o' : ℝ ≃o ℝ) : Core (f ∘ o) (g ∘ o') := by
  have e : range (deck 1 ∘ f) = range (deck 1 ∘ f ∘ o) := by
    rw [←Function.comp_assoc,range_time]
  refine ⟨proper_time h.lf o,proper_time h.lg o',below_congr (range_time f o).symm (range_time g o').symm h.lo,
    below_congr (range_time g o').symm e h.hi,fun s t hst => ?_,fun s t hst => ?_⟩
  · rw [arc_time,range_time]; exact h.n1 _ _ (o.strictMono hst)
  · rw [arc_time,←e]; exact h.n2 _ _ (o'.strictMono hst)

theorem range_sub (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (h' : Below g f) : range f ⊆ range g := by
  rintro _ ⟨t,rfl⟩
  exact mem_range_of_notMem hg (h.down hf t) (h'.up hf t)

theorem Core.sheet (h : Core f g) {n : ℤ} (h' : Core f (deck n ∘ g)) : n = 0 := by
  have hb := h.lo.trans h.hi
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · have h1 := below_trans h.lg (proper_deck h.lf 1) h.hi n
    rw [deck_comp] at h1
    have h2 := h1.trans (below_deck h.lf hb (by omega : n+1 ≤ 0))
    rw [deck_zero_comp] at h2
    exact h'.n1 0 1 zero_lt_one ((image_subset_range _ _).trans (range_sub h.lf h'.lg h'.lo h2))
  · have h1 := (below_deck h.lf hb (by omega : 1 ≤ n)).trans (below_trans h.lf h.lg h.lo n)
    exact h'.n2 0 1 zero_lt_one ((image_subset_range _ _).trans (range_sub h'.lg (proper_deck h.lf 1) h'.hi h1))

theorem sides_closure (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) :
    range f ⊆ closure (downSet g) ∧ range g ⊆ closure (upSet f) := by
  constructor
  · rintro _ ⟨t,rfl⟩; exact (mem_closure_downSet hg).2 (h.down hf t)
  · rintro _ ⟨t,rfl⟩; exact (mem_closure_upSet hf).2 (h.up hg t)

theorem not_shared {a b : Passage} (ha : Continuous a.pos) (hb : Continuous b.pos)
    (h : ∀ s t : ℝ, s < t → ¬ a.pos '' Icc s t ⊆ range b.pos) : ¬ a.sharedAny b := by
  rintro ⟨s,-,u,-,t,-,v,-,hsu,-,he⟩
  have tr (c : Passage) (hc : Continuous c.pos) (s u : ℝ) : (c.piece s u).trace = pt '' ((fun x => c.pos (s+(u-s)*x)) '' unitInterval) := by
    have h1 : Continuous fun x : ℝ => pt (c.pos (s+(u-s)*x)) :=
      OnePoint.continuous_coe.comp (hc.comp (continuous_const.add (continuous_const.mul continuous_id)))
    unfold Passage.piece
    rw [N5_2.trace_ofFun h1.continuousOn,image_image]
  have h1 := tr a ha s u
  rw [he,tr b hb t v] at h1
  have h2 := (image_injective.2 (fun x y e => OnePoint.coe_injective e : Injective pt)) h1
  refine h s u hsu ?_
  rintro _ ⟨x,hx,rfl⟩
  have hx' : a.pos x ∈ (fun x => a.pos (s+(u-s)*x)) '' unitInterval := by
    refine ⟨(x-s)/(u-s),⟨div_nonneg (by linarith [hx.1]) (by linarith),(div_le_one (by linarith)).2 (by linarith [hx.2])⟩,?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ (sub_pos.2 hsu).ne',add_sub_cancel]
  rw [←h2] at hx'
  obtain ⟨y,-,hy⟩ := hx'
  exact ⟨_,hy⟩

theorem noShare_of (h : ∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g) : NoShare f g := fun x y _ _ hxy _ he =>
  h x y hxy (he ▸ image_subset_range _ _)

/-- **The primitive form gives the ordered lifts.** -/
theorem ordered_of_core {a b : Passage} {A B : Curve} (ha : a.lifts A) (hb : b.lifts B) (h : Core a.pos b.pos) :
    orderedLifts a b (A,B) := by
  refine ⟨ha,hb,fun i => ?_⟩
  have hi := h.trans i
  have e : (a.translate (i+1)).pos = deck 1 ∘ (a.translate i).pos := by
    show deck (i+1) ∘ a.pos = deck 1 ∘ deck i ∘ a.pos
    rw [deck_comp,add_comm]
  have pc := proper_deck hi.lf 1
  have hH : Below (b.translate i).pos (a.translate (i+1)).pos := by rw [e]; exact hi.hi
  have pc' : ProperLine (a.translate (i+1)).pos := by rw [e]; exact pc
  have n2' : ∀ s t : ℝ, s < t → ¬ (b.translate i).pos '' Icc s t ⊆ range (a.translate (i+1)).pos := by rw [e]; exact hi.n2
  obtain ⟨c1,c2⟩ := sides_closure hi.lf hi.lg hi.lo
  obtain ⟨c3,c4⟩ := sides_closure hi.lg pc' hH
  refine ⟨⟨hi.lo.1,hi.lo.2,c1,c2⟩,⟨hH.1,hH.2,c3,c4⟩,not_shared hi.lf.cont hi.lg.cont hi.n1,not_shared hi.lg.cont pc'.cont n2',?_⟩
  exact logPartition_of hi.lf hi.lg e hi.lo hH (noShare_of hi.n1) fun x y x' y' hxy hxy' he =>
    n2' x' y' hxy' (he ▸ image_subset_range _ _)

theorem sig_onto {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ∃ t, sig t = x := by
  refine ⟨Real.log (x/(1-x)),?_⟩
  have h1 : 0 < 1-x := sub_pos.2 hx.2
  unfold sig
  rw [Real.exp_log (div_pos hx.1 h1)]
  field_simp
  ring

/-- A strictly increasing function of the points between the ends, extended to the ends. -/
theorem exists_iso {g : ℝ → ℝ} (hg : StrictMono g) (hm : ∀ t, g t ∈ Ioo (0 : ℝ) 1) (hs : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ t, g t = x) :
    ∃ E : I ≃o I, E 0 = 0 ∧ E 1 = 1 ∧ ∀ t, (E ⟨sig t,sig_mem t⟩ : ℝ) = g t := by
  classical
  have hmid (u : I) (h0 : u ≠ 0) (h1 : u ≠ 1) : ∃ t, sig t = u := sig_onto
    ⟨lt_of_le_of_ne u.2.1 fun h => h0 (Subtype.ext h.symm),lt_of_le_of_ne u.2.2 fun h => h1 (Subtype.ext h)⟩
  have h01 : (1 : I) ≠ 0 := one_ne_zero
  let F : I → I := fun u => if u = 0 then 0 else if u = 1 then 1 else
    ⟨g (Real.log ((u : ℝ)/(1-u))),(hm _).1.le,(hm _).2.le⟩
  have F0 : F 0 = 0 := by simp [F]
  have F1 : F 1 = 1 := by simp [F]
  have Fs (t : ℝ) : F ⟨sig t,sig_mem t⟩ = ⟨g t,(hm t).1.le,(hm t).2.le⟩ := by
    have a0 : (⟨sig t,sig_mem t⟩ : I) ≠ 0 := fun h => (sig_pos t).ne' (congrArg Subtype.val h)
    have a1 : (⟨sig t,sig_mem t⟩ : I) ≠ 1 := fun h => (sig_lt_one t).ne (congrArg Subtype.val h)
    simp only [F,a0,a1,ite_false,log_sig]
  have hF : StrictMono F := by
    intro u v huv
    have hv0 : v ≠ 0 := fun h => by rw [h] at huv; exact not_lt_of_ge u.2.1 huv
    have hu1 : u ≠ 1 := fun h => by rw [h] at huv; exact not_lt_of_ge v.2.2 huv
    by_cases hu : u = 0
    · rw [hu,F0]
      by_cases hv : v = 1
      · rw [hv,F1]; exact zero_lt_one
      · obtain ⟨t,ht⟩ := hmid v hv0 hv
        rw [show v = ⟨sig t,sig_mem t⟩ from Subtype.ext ht.symm,Fs]; exact (hm t).1
    · obtain ⟨s,hs'⟩ := hmid u hu hu1
      rw [show u = ⟨sig s,sig_mem s⟩ from Subtype.ext hs'.symm,Fs]
      by_cases hv : v = 1
      · rw [hv,F1]; exact (hm s).2
      · obtain ⟨t,ht⟩ := hmid v hv0 hv
        rw [show v = ⟨sig t,sig_mem t⟩ from Subtype.ext ht.symm,Fs]
        refine hg (sig_strictMono.lt_iff_lt.1 ?_)
        rw [hs',ht]; exact huv
  have hFs : Function.Surjective F := by
    intro v
    by_cases hv0 : v = 0
    · exact ⟨0,hv0 ▸ F0⟩
    by_cases hv1 : v = 1
    · exact ⟨1,hv1 ▸ F1⟩
    obtain ⟨t,ht⟩ := hs v ⟨lt_of_le_of_ne v.2.1 fun h => hv0 (Subtype.ext h.symm),lt_of_le_of_ne v.2.2 fun h => hv1 (Subtype.ext h)⟩
    exact ⟨⟨sig t,sig_mem t⟩,by rw [Fs]; exact Subtype.ext ht⟩
  exact ⟨hF.orderIsoOfSurjective F hFs,F0,F1,fun t => congrArg Subtype.val (Fs t)⟩

theorem arc_cont {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (fun t => pt (lineArc f t)) I :=
  OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hf)

theorem exp_pk (w : ℂ) : expPacked (pt (pk w)) = pt (Complex.exp w) := by
  rw [← N29_5Fin.packed_eq]; exact N34_3.expPacked_packed_gap w

/-- `expPacked` is continuous along a packed line with its ends. -/
theorem exp_arc_cont {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (fun t => expPacked (pt (lineArc f t))) I := by
  refine (N34_3.continuousOn_expPacked_gap univ).comp
    (OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn hf)) fun t ht => ?_
  rcases Icc_cases ht with rfl | rfl | h
  · rw [lineArc_zero]; exact Or.inl (Or.inl rfl)
  · rw [lineArc_one]; exact Or.inl (Or.inr rfl)
  · refine Or.inr ⟨f (N29_5Fin.lt t),mem_univ _,?_⟩
    rw [lineArc_mid h]; exact N29_5Fin.packed_eq _

theorem packed_fun (a : Passage) : a.packedLine = Curve.ofFun fun t => pt (lineArc a.pos t) :=
  N1_2.ofFun_congr fun u _ => by
    unfold lineArc
    split_ifs <;> rfl

theorem exp_fun {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.map expPacked = Curve.ofFun fun t => expPacked (pt (lineArc a.pos t)) := by
  rw [packed_fun,N62_7Fin.map_ofFun (arc_cont ha) (exp_arc_cont ha)]

/-- The clock of a curve along a lift. -/
theorem exp_arc {f : ℝ → ℂ} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    expPacked (pt (lineArc f u)) = pt (Complex.exp (f (N29_5Fin.lt u))) := by rw [lineArc_mid hu, exp_pk]

theorem line_clock {a : Passage} (ha : ProperLine a.pos) : ∃ E : I ≃ₜ I, StrictMono E ∧ StrictMono E.symm ∧ E 0 = 0 ∧ E 1 = 1 ∧
    ∀ t, (a.packedLine.map expPacked).run (E t) = expPacked (pt (lineArc a.pos t)) := by
  let p : RawCurve := ⟨fun u => expPacked (pt (lineArc a.pos u)),(exp_arc_cont ha).domRestrict⟩
  have e : a.packedLine.map expPacked = Curve.ofRaw p := by
    rw [exp_fun ha,N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  rw [e]
  refine N30_1RawClock.exists_raw_clock fun x y hxy => ?_
  by_contra! hn
  have hxy' : (x : ℝ) < y := hxy
  obtain ⟨x',h1,h2⟩ := exists_between hxy'
  obtain ⟨y',h3,h4⟩ := exists_between h2
  have mx : x' ∈ Ioo (0 : ℝ) 1 := ⟨x.2.1.trans_lt h1,h2.trans_le y.2.2⟩
  have my : y' ∈ Ioo (0 : ℝ) 1 := ⟨mx.1.trans h3,h4.trans_le y.2.2⟩
  have hl : N29_5Fin.lt x' < N29_5Fin.lt y' := lt_strictMono mx my h3
  have key (s : ℝ) (hs : s ∈ Icc (N29_5Fin.lt x') (N29_5Fin.lt y')) : Complex.exp (a.pos s) = Complex.exp (a.pos (N29_5Fin.lt x')) := by
    have h5 (u : ℝ) (hu : u ∈ Icc x' y') : pt (Complex.exp (a.pos (N29_5Fin.lt u))) = p x := by
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨mx.1.trans_le hu.1,hu.2.trans_lt my.2⟩
      rw [←exp_arc hu']
      exact hn ⟨u,Ioo_subset_Icc_self hu'⟩ ⟨(h1.trans_le hu.1).le,(hu.2.trans_lt h4).le⟩
    rw [←lt_image_Icc mx my h3.le] at hs
    obtain ⟨u,hu,rfl⟩ := hs
    exact OnePoint.coe_injective ((h5 u hu).trans (h5 x' ⟨le_rfl,h3.le⟩).symm)
  have hc := const_of_exp_one (S := Icc (N29_5Fin.lt x') (N29_5Fin.lt y')) (d := fun s => a.pos s - a.pos (N29_5Fin.lt x'))
    isPreconnected_Icc (ha.cont.sub continuous_const).continuousOn
    (fun s hs => by rw [Complex.exp_sub,key s hs,div_self (Complex.exp_ne_zero _)]) ⟨le_rfl,hl.le⟩ ⟨hl.le,le_rfl⟩
  exact hl.ne (ha.inj (sub_left_injective hc))

/-- **Two lifts of one curve** differ by a sheet and a change of time. -/
theorem lift_unique {a b : Passage} {A : Curve} (ha : a.lifts A) (hb : b.lifts A) :
    ∃ (n : ℤ) (o : ℝ ≃o ℝ), b.pos = deck n ∘ a.pos ∘ o := by
  have pa := (proper_of_line ha.1).1
  have pb := (proper_of_line hb.1).1
  obtain ⟨E,h1,h2,h3,h4,h5⟩ := line_clock pa
  obtain ⟨F,g1,g2,g3,g4,g5⟩ := line_clock pb
  rw [ha.2] at h5
  rw [hb.2] at g5
  let G : I ≃o I := (StrictMono.orderIsoOfSurjective (fun u => E.symm (F u)) (h2.comp g1) (E.symm.surjective.comp F.surjective))
  have hG (u : I) : G u = E.symm (F u) := rfl
  have G0 : G 0 = 0 := by rw [hG,g3]; exact E.toEquiv.symm_apply_eq.2 h3.symm
  have G1 : G 1 = 1 := by rw [hG,g4]; exact E.toEquiv.symm_apply_eq.2 h4.symm
  have key (u : I) : expPacked (pt (lineArc b.pos u)) = expPacked (pt (lineArc a.pos (G u))) := by
    rw [←g5,←h5,hG,E.apply_symm_apply]
  have mid (t : ℝ) : (G ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · have := G.strictMono (show (0 : I) < ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ from N74_1Ray.sig_pos t)
      rwa [G0] at this
    · have := G.strictMono (show (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : I) < 1 from N74_1Ray.sig_lt_one t)
      rwa [G1] at this
  let o' : ℝ → ℝ := fun t => N29_5Fin.lt (G ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩)
  have hm : StrictMono o' := fun s t hst => lt_strictMono (mid s) (mid t) (G.strictMono (N74_1Ray.sig_strictMono hst))
  have hs : Surjective o' := fun y => by
    obtain ⟨u,hu,rfl⟩ := N29_5Fin.exists_lt y
    let v : I := G.symm ⟨u,Ioo_subset_Icc_self hu⟩
    have hv : G v = ⟨u,Ioo_subset_Icc_self hu⟩ := G.apply_symm_apply _
    have hv' : (v : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · refine lt_of_le_of_ne v.2.1 fun h => ?_
        have : v = 0 := Subtype.ext h.symm
        rw [this,G0] at hv
        exact hu.1.ne (congrArg Subtype.val hv)
      · refine lt_of_le_of_ne v.2.2 fun h => ?_
        have : v = 1 := Subtype.ext h
        rw [this,G1] at hv
        exact hu.2.ne' (congrArg Subtype.val hv)
    obtain ⟨t,ht⟩ := sig_onto hv'
    refine ⟨t,?_⟩
    have : (⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ : I) = v := Subtype.ext ht
    simp only [o',this,hv]
  let o : ℝ ≃o ℝ := hm.orderIsoOfSurjective o' hs
  have hexp (t : ℝ) : Complex.exp (b.pos t) = Complex.exp (a.pos (o t)) := by
    have h6 := key ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩
    rw [exp_arc ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,exp_arc (mid t),
      show N29_5Fin.lt (N74_1Ray.sig t) = t from N74_1Ray.log_sig t] at h6
    exact OnePoint.coe_injective h6
  obtain ⟨n,hn⟩ := exp_eq_deck (hexp 0)
  refine ⟨n,o,funext fun t => ?_⟩
  have hc := const_of_exp_one (S := univ) (d := fun s => b.pos s - a.pos (o s)) isPreconnected_univ
    (pb.cont.sub (pa.cont.comp o.continuous)).continuousOn
    (fun s _ => by rw [Complex.exp_sub,hexp,div_self (Complex.exp_ne_zero _)]) (mem_univ t) (mem_univ 0)
  rw [hn,sub_eq_iff_eq_add] at hc
  rw [hc]
  simp only [comp_apply,deck]; ring

/-- The packed line does not see a change of time. -/
theorem packed_time {a b : Passage} (ha : ProperLine a.pos) (o : ℝ ≃o ℝ) (h : b.pos = a.pos ∘ o) : b.packedLine = a.packedLine := by
  obtain ⟨E,E0,E1,Es⟩ := exists_iso (g := fun t => N74_1Ray.sig (o t)) (fun s t hst => N74_1Ray.sig_strictMono (o.strictMono hst))
    (fun t => ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩) fun x hx => by
      obtain ⟨t,rfl⟩ := sig_onto hx
      exact ⟨o.symm t,by simp⟩
  have hb : ProperLine b.pos := h ▸ proper_time ha o
  let p : RawCurve := ⟨fun u => pt (lineArc a.pos u),(arc_cont ha).domRestrict⟩
  let q : RawCurve := ⟨fun u => pt (lineArc b.pos u),(arc_cont hb).domRestrict⟩
  rw [packed_fun a,packed_fun b,N1_2.ofFun_eq_ofRaw (q := q) fun _ => rfl,N1_2.ofFun_eq_ofRaw (q := p) fun _ => rfl]
  refine Quot.sound (N1_2.matchCost_eq_zero_of E fun u => ?_)
  show pt (lineArc b.pos u) = pt (lineArc a.pos (E u))
  rcases Icc_cases u.2 with h0 | h0 | h0
  · have : u = 0 := Subtype.ext h0
    rw [this,E0]; exact congrArg pt (lineArc_zero.trans lineArc_zero.symm)
  · have : u = 1 := Subtype.ext h0
    rw [this,E1]; exact congrArg pt (lineArc_one.trans lineArc_one.symm)
  · obtain ⟨t,ht⟩ := sig_onto h0
    obtain rfl : u = ⟨N74_1Ray.sig t,N74_1Ray.sig_mem t⟩ := Subtype.ext ht.symm
    rw [Es]
    have hl (s : ℝ) : N29_5Fin.lt (N74_1Ray.sig s) = s := N74_1Ray.log_sig s
    rw [lineArc_mid h0,lineArc_mid ⟨N74_1Ray.sig_pos _,N74_1Ray.sig_lt_one _⟩,hl,hl,h]
    rfl

end IGBlueprint.SeedM

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N29_8

lemma chart_image_half {l : Lens} (hl : l.valid) : l.chart '' half = l.room := by
  obtain ⟨hunif, hmaps, -, -, -⟩ := hl
  apply Subset.antisymm hmaps.image_subset
  rintro q ⟨w, hw, rfl⟩
  obtain ⟨z, hz, h⟩ := hunif.2.2.1.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
  refine ⟨z, hz, ?_⟩
  obtain ⟨w', hw', h'⟩ := hmaps hz
  have h2 : unpack (l.chart z) = w := OnePoint.coe_injective h
  rw [← h', unpack_packed] at h2
  rw [← h', h2]

lemma pt_zero_closure_half : pt 0 ∈ closure half := by
  simpa [realPt] using N9_8.realPt_mem_closure_half 0

lemma pole_closure_half : pole ∈ closure half := by
  have h1 : Tendsto (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have : (fun n : ℕ => ‖(((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I‖) = fun n : ℕ => (n : ℝ) + 1 := by
      funext n
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rwa [coclosedCompact_eq_cocompact]
  refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => mem_image_of_mem _ ?_)
  show 0 < ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I).im
  simp
  positivity

lemma pole_not_half : pole ∉ half := OnePoint.infty_notMem_image_coe

lemma liftMap_diff {l : Lens} (hl : l.valid) :
    DifferentiableOn ℂ l.liftMap H ∧ InjOn l.liftMap H ∧ MapsTo l.liftMap H (points l.dom) ∧
      SurjOn l.liftMap H (points l.dom) := by
  obtain ⟨⟨-, -, hb, -, hdf⟩, -, -, -, -⟩ := hl
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  refine ⟨fun z hz => ?_, ?_, ?_, ?_⟩
  · exact (hdf z (hm z hz) (OnePoint.coe_ne_infty _)).differentiableWithinAt
  · intro z hz w hw h
    have : (pt ∘ unpack ∘ l.chart) (pt z) = (pt ∘ unpack ∘ l.chart) (pt w) := congrArg pt h
    exact OnePoint.coe_injective (hb.injOn (hm z hz) (hm w hw) this)
  · intro z hz
    obtain ⟨u, hu, e⟩ := hb.mapsTo (hm z hz)
    exact (OnePoint.coe_injective e : u = l.liftMap z) ▸ hu
  · intro w hw
    obtain ⟨q, ⟨z, hz, rfl⟩, e⟩ := hb.surjOn (show pt w ∈ onSphere l.dom from mem_image_of_mem _ hw)
    exact ⟨z, hz, OnePoint.coe_injective e⟩

lemma chart_eq {l j : Lens} (hl : l.valid) (hj : j.valid)
    (hdom : points l.dom = points j.dom) (h0 : l.entry = j.entry) (h1 : l.exit = j.exit)
    (hR : bank l.chart .right = bank j.chart .right)
    (hL : bank l.chart .left = bank j.chart .left)
    {wl wj : ℂ} (hwl : wl ∈ H) (hwj : wj ∈ H) (hnl : ‖wl‖ = 1) (hnj : ‖wj‖ = 1)
    (hw : l.liftMap wl = j.liftMap wj) : EqOn l.chart j.chart (closure half) := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hlb := hl.2.2.2.1
  have hjb := hj.2.2.2.1
  have hlc := hl.2.2.1
  have hjc := hj.2.2.1
  set G : SphereMap := InverseOn j.chart (closure half) ∘ l.chart with hG
  have hGs : ∀ q ∈ closure half, G q ∈ closure half ∧ j.chart (G q) = l.chart q := by
    intro q hq
    have h : l.chart q ∈ j.chart '' closure half := by
      rw [hjb.image_eq, ← hroom]
      exact hlb.mapsTo hq
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = l.chart q) h
  have hGu : ∀ q ∈ closure half, ∀ t ∈ closure half, j.chart t = l.chart q → G q = t :=
    fun q hq t ht e => hjb.injOn (hGs q hq).1 ht ((hGs q hq).2.trans e.symm)
  have hGh : ∀ q ∈ half, G q ∈ half := by
    intro q hq
    have h : l.chart q ∈ j.chart '' half := by
      rw [chart_image_half hj, ← hroom, ← chart_image_half hl]
      exact mem_image_of_mem _ hq
    obtain ⟨t, ht, e⟩ := h
    rw [hGu q (subset_closure hq) t (subset_closure ht) e]
    exact ht
  have hGbij : BijOn G half half := by
    refine ⟨hGh, fun q hq t ht e => ?_, fun t ht => ?_⟩
    · have h : l.chart q = l.chart t := by
        rw [← (hGs q (subset_closure hq)).2, ← (hGs t (subset_closure ht)).2, e]
      exact hlb.injOn (subset_closure hq) (subset_closure ht) h
    · have h : j.chart t ∈ l.chart '' half := by
        rw [chart_image_half hl, hroom, ← chart_image_half hj]
        exact mem_image_of_mem _ ht
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq, hGu q (subset_closure hq) t (subset_closure ht) e.symm⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn j.chart (closure half)) (j.chart '' closure half) := by
    have hu : ∀ y ∈ j.chart '' closure half,
        InverseOn j.chart (closure half) y ∈ closure half ∧
          j.chart (InverseOn j.chart (closure half) y) = y := fun y hy =>
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = y) hy
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨j.chart '' (t ∩ closure half),
      ((hK.inter_left ht).image_of_continuousOn (hjc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨_, ⟨hy1, (hu y hy2).1⟩, (hu y hy2).2⟩, hy2⟩
    · rintro ⟨⟨q, ⟨hqt, hq⟩, rfl⟩, hy2⟩
      refine ⟨?_, hy2⟩
      have e : InverseOn j.chart (closure half) (j.chart q) = q :=
        hjb.injOn (hu _ hy2).1 hq (hu _ hy2).2
      show InverseOn j.chart (closure half) (j.chart q) ∈ t
      rw [e]
      exact hqt
  have hGc : ContinuousOn G (closure half) := by
    refine hinv.comp hlc fun q hq => ?_
    rw [hjb.image_eq, ← hroom]
    exact hlb.mapsTo hq
  -- the map of the upper half plane
  set g : ℂ → ℂ := value ∘ G ∘ pt with hg
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hgH : ∀ z ∈ H, g z ∈ H ∧ G (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨u, hu, e⟩ := hGh _ (hm z hz)
    have : g z = u := by
      change value (G (pt z)) = u
      rw [← e]
      rfl
    exact ⟨this ▸ hu, this ▸ e.symm⟩
  have hjg : ∀ z ∈ H, j.liftMap (g z) = l.liftMap z := by
    intro z hz
    change unpack (j.chart (pt (g z))) = unpack (l.chart (pt z))
    rw [← (hgH z hz).2, (hGs _ (subset_closure (hm z hz))).2]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgc : ContinuousOn g H := by
    intro z hz
    have h1 : ContinuousAt G (pt z) := by
      have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
      exact (hGc.mono subset_closure).continuousAt (ho.mem_nhds (hm z hz))
    have h2 : ContinuousAt (fun w => G (pt w)) z :=
      h1.comp (f := pt) OnePoint.continuous_coe.continuousAt
    have h3 : ContinuousAt value (G (pt z)) := by
      rw [(hgH z hz).2]
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      exact continuousAt_id
    exact (h3.comp (f := fun w => G (pt w)) h2).continuousWithinAt
  obtain ⟨hld, -, hlm, -⟩ := liftMap_diff hl
  obtain ⟨hjd, hji, -, -⟩ := liftMap_diff hj
  have hgd : ∀ z ∈ H, DifferentiableAt ℂ g z := by
    intro z hz
    have hgz := (hgH z hz).1
    have hder : deriv j.liftMap (g z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hjd hji hgz
    have hjs : HasStrictDerivAt j.liftMap (deriv j.liftMap (g z)) (g z) :=
      (hjd.analyticAt (hHo.mem_nhds hgz)).hasStrictDerivAt
    set k := hjs.localInverse j.liftMap _ (g z) hder with hk
    have hka : ∀ᶠ w in 𝓝 (g z), k (j.liftMap w) = w :=
      (hjs.hasStrictFDerivAt_equiv hder).eventually_left_inverse
    have hkd : HasStrictDerivAt k (deriv j.liftMap (g z))⁻¹ (j.liftMap (g z)) :=
      hjs.to_localInverse hder
    have hev : g =ᶠ[𝓝 z] k ∘ l.liftMap := by
      have hc : ContinuousAt g z := hgc.continuousAt (hHo.mem_nhds hz)
      filter_upwards [hc.eventually hka, hHo.mem_nhds hz] with w hw hwH
      change g w = k (l.liftMap w)
      rw [← hjg w hwH, hw]
    have hlz : DifferentiableAt ℂ l.liftMap z := hld.differentiableAt (hHo.mem_nhds hz)
    have hkz : DifferentiableAt ℂ k (l.liftMap z) := hjg z hz ▸ hkd.hasDerivAt.differentiableAt
    exact (hkz.comp z hlz).congr_of_eventuallyEq hev
  -- the marked points
  have hG1pos : ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .right := by
      rw [← hR]
      exact ⟨_, ⟨t, show 0 < 1 * t by simpa using ht, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < 1 * s := hs
    exact ⟨s, by simpa using hs',
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hG1neg : ∀ t : ℝ, t < 0 → ∃ s : ℝ, s < 0 ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .left := by
      rw [← hL]
      exact ⟨_, ⟨t, show 0 < -1 * t by linarith, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < -1 * s := hs
    exact ⟨s, by linarith,
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hGzero : G (pt 0) = pt 0 :=
    hGu _ pt_zero_closure_half _ pt_zero_closure_half h0.symm
  have hGpole : G pole = pole := hGu _ pole_closure_half _ pole_closure_half h1.symm
  obtain ⟨a, ha, hGa⟩ := hG1pos 1 one_pos
  -- compare with the dilation
  have hdil : Extended (dilation a) half half := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hc : Continuous (dilation a) := by
      have : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
        funext q
        induction q using OnePoint.rec <;> rfl
      rw [this]
      exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.continuous
    have hmap : ∀ {b : ℝ}, 0 < b → MapsTo (dilation b) half half := by
      rintro b hb _ ⟨z, hz, rfl⟩
      refine ⟨(b : ℂ) * z, ?_, rfl⟩
      show 0 < ((b : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hb hz
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hconn : IsConnected half :=
      (show IsConnected H from
        ⟨⟨Complex.I, show 0 < Complex.I.im by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).image pt
        OnePoint.continuous_coe.continuousOn
    have hreg : IsRegion half := ⟨hho, hconn⟩
    have hbij : BijOn (dilation a) half half := by
      refine ⟨hmap ha, ?_, ?_⟩
      · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
        have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
        rw [mul_left_cancel₀ haC h']
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨pt ((a⁻¹ : ℝ) * z), ?_, ?_⟩
        · exact hmap (inv_pos.2 ha) (mem_image_of_mem _ hz)
        · show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
          rw [Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
    refine ⟨⟨hreg, hreg, hbij, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩
    have : localCoord (dilation a) = fun w => (a : ℂ) * w := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  have hGext : Extended G half half := by
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hreg : IsRegion half := hdil.1.1
    refine ⟨⟨hreg, hreg, hGbij, hGc.mono subset_closure, fun z hz _ => ?_⟩, hGc⟩
    have hzH : z ∈ H := by
      obtain ⟨u, hu, e⟩ := hz
      exact (OnePoint.coe_injective e : u = z) ▸ hu
    exact hgd z hzH
  have hdi : InjOn (dilation a) (closure half) := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    intro q _ t _ h
    induction q using OnePoint.rec <;> induction t using OnePoint.rec
    · rfl
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h' := OnePoint.coe_injective h
      rw [mul_left_cancel₀ haC h']
  have hGdil : EqOn G (dilation a) (closure half) := by
    have hdr : ∀ t : ℝ, dilation a (realPt t) = realPt (a * t) := by
      intro t
      show pt ((a : ℂ) * (t : ℂ)) = pt ((a * t : ℝ) : ℂ)
      push_cast
      rfl
    refine N6_6.eqOn_of_signs (σ := 1) (T := pt '' ((fun t : ℝ => (t : ℂ)) '' Iic 0)) (by norm_num)
      hGext hdil hdi (fun u hu hp => pole_not_half (hp ▸ hu)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1pos t (by simpa using ht)
      rw [e]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = (s : ℂ) := OnePoint.coe_injective h
      have : u = s := by exact_mod_cast h'
      exact absurd (show u ≤ 0 from hu) (not_le.2 (this ▸ hs))
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1neg t (by simpa using ht)
      rw [e]
      exact ⟨_, ⟨s, hs.le, rfl⟩, rfl⟩
    · intro t ht
      rw [hdr]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = ((a * t : ℝ) : ℂ) := OnePoint.coe_injective h
      have e : u = a * t := by exact_mod_cast h'
      have : 0 < a * t := mul_pos ha (by simpa using ht)
      exact absurd (show u ≤ 0 from hu) (not_le.2 (e ▸ this))
    · intro t ht
      rw [hdr]
      have : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      exact ⟨_, ⟨a * t, this, rfl⟩, rfl⟩
    · refine ⟨_, ⟨0, le_refl (0 : ℝ), rfl⟩, ?_⟩
      show pt ((0 : ℝ) : ℂ) = pt ((a : ℂ) * 0)
      simp
    · rw [hGa, hdr, mul_one]
  have ha1 : a = 1 := by
    have hz : g wl = wj := by
      apply hji (hgH wl hwl).1 hwj
      rw [hjg wl hwl, hw]
    have h : G (pt wl) = dilation a (pt wl) := hGdil (subset_closure (hm wl hwl))
    have h' : pt (g wl) = pt ((a : ℂ) * wl) := (hgH wl hwl).2.symm.trans h
    have h'' : wj = (a : ℂ) * wl := hz ▸ OnePoint.coe_injective h'
    have := congrArg (fun z : ℂ => ‖z‖) h''
    simp only [norm_mul, hnl, hnj, Complex.norm_real, mul_one] at this
    rw [Real.norm_of_nonneg ha.le] at this
    exact this.symm
  intro q hq
  have h := hGdil hq
  have e : dilation a q = q := by
    rw [ha1]
    induction q using OnePoint.rec
    · rfl
    · show pt (((1 : ℝ) : ℂ) * _) = pt _
      simp
  rw [← (hGs q hq).2, h, e]

/-- The same with the two points at height one. -/
lemma chart_eq_im {l j : Lens} (hl : l.valid) (hj : j.valid)
    (hdom : points l.dom = points j.dom) (h0 : l.entry = j.entry) (h1 : l.exit = j.exit)
    (hR : bank l.chart .right = bank j.chart .right)
    (hL : bank l.chart .left = bank j.chart .left)
    {wl wj : ℂ} (hwl : wl ∈ H) (hwj : wj ∈ H) (hnl : wl.im = 1) (hnj : wj.im = 1)
    (hw : l.liftMap wl = j.liftMap wj) : EqOn l.chart j.chart (closure half) := by
  have hroom : l.room = j.room := by
    change packed '' points l.dom = packed '' points j.dom
    rw [hdom]
  have hlb := hl.2.2.2.1
  have hjb := hj.2.2.2.1
  have hlc := hl.2.2.1
  have hjc := hj.2.2.1
  set G : SphereMap := InverseOn j.chart (closure half) ∘ l.chart with hG
  have hGs : ∀ q ∈ closure half, G q ∈ closure half ∧ j.chart (G q) = l.chart q := by
    intro q hq
    have h : l.chart q ∈ j.chart '' closure half := by
      rw [hjb.image_eq, ← hroom]
      exact hlb.mapsTo hq
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = l.chart q) h
  have hGu : ∀ q ∈ closure half, ∀ t ∈ closure half, j.chart t = l.chart q → G q = t :=
    fun q hq t ht e => hjb.injOn (hGs q hq).1 ht ((hGs q hq).2.trans e.symm)
  have hGh : ∀ q ∈ half, G q ∈ half := by
    intro q hq
    have h : l.chart q ∈ j.chart '' half := by
      rw [chart_image_half hj, ← hroom, ← chart_image_half hl]
      exact mem_image_of_mem _ hq
    obtain ⟨t, ht, e⟩ := h
    rw [hGu q (subset_closure hq) t (subset_closure ht) e]
    exact ht
  have hGbij : BijOn G half half := by
    refine ⟨hGh, fun q hq t ht e => ?_, fun t ht => ?_⟩
    · have h : l.chart q = l.chart t := by
        rw [← (hGs q (subset_closure hq)).2, ← (hGs t (subset_closure ht)).2, e]
      exact hlb.injOn (subset_closure hq) (subset_closure ht) h
    · have h : j.chart t ∈ l.chart '' half := by
        rw [chart_image_half hl, hroom, ← chart_image_half hj]
        exact mem_image_of_mem _ ht
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, hq, hGu q (subset_closure hq) t (subset_closure ht) e.symm⟩
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hinv : ContinuousOn (InverseOn j.chart (closure half)) (j.chart '' closure half) := by
    have hu : ∀ y ∈ j.chart '' closure half,
        InverseOn j.chart (closure half) y ∈ closure half ∧
          j.chart (InverseOn j.chart (closure half) y) = y := fun y hy =>
      Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ j.chart x = y) hy
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨j.chart '' (t ∩ closure half),
      ((hK.inter_left ht).image_of_continuousOn (hjc.mono inter_subset_right)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨_, ⟨hy1, (hu y hy2).1⟩, (hu y hy2).2⟩, hy2⟩
    · rintro ⟨⟨q, ⟨hqt, hq⟩, rfl⟩, hy2⟩
      refine ⟨?_, hy2⟩
      have e : InverseOn j.chart (closure half) (j.chart q) = q :=
        hjb.injOn (hu _ hy2).1 hq (hu _ hy2).2
      show InverseOn j.chart (closure half) (j.chart q) ∈ t
      rw [e]
      exact hqt
  have hGc : ContinuousOn G (closure half) := by
    refine hinv.comp hlc fun q hq => ?_
    rw [hjb.image_eq, ← hroom]
    exact hlb.mapsTo hq
  -- the map of the upper half plane
  set g : ℂ → ℂ := value ∘ G ∘ pt with hg
  have hm : ∀ z ∈ H, pt z ∈ half := fun z hz => mem_image_of_mem _ hz
  have hgH : ∀ z ∈ H, g z ∈ H ∧ G (pt z) = pt (g z) := by
    intro z hz
    obtain ⟨u, hu, e⟩ := hGh _ (hm z hz)
    have : g z = u := by
      change value (G (pt z)) = u
      rw [← e]
      rfl
    exact ⟨this ▸ hu, this ▸ e.symm⟩
  have hjg : ∀ z ∈ H, j.liftMap (g z) = l.liftMap z := by
    intro z hz
    change unpack (j.chart (pt (g z))) = unpack (l.chart (pt z))
    rw [← (hgH z hz).2, (hGs _ (subset_closure (hm z hz))).2]
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgc : ContinuousOn g H := by
    intro z hz
    have h1 : ContinuousAt G (pt z) := by
      have ho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
      exact (hGc.mono subset_closure).continuousAt (ho.mem_nhds (hm z hz))
    have h2 : ContinuousAt (fun w => G (pt w)) z :=
      h1.comp (f := pt) OnePoint.continuous_coe.continuousAt
    have h3 : ContinuousAt value (G (pt z)) := by
      rw [(hgH z hz).2]
      refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
      exact continuousAt_id
    exact (h3.comp (f := fun w => G (pt w)) h2).continuousWithinAt
  obtain ⟨hld, -, hlm, -⟩ := liftMap_diff hl
  obtain ⟨hjd, hji, -, -⟩ := liftMap_diff hj
  have hgd : ∀ z ∈ H, DifferentiableAt ℂ g z := by
    intro z hz
    have hgz := (hgH z hz).1
    have hder : deriv j.liftMap (g z) ≠ 0 :=
      QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hjd hji hgz
    have hjs : HasStrictDerivAt j.liftMap (deriv j.liftMap (g z)) (g z) :=
      (hjd.analyticAt (hHo.mem_nhds hgz)).hasStrictDerivAt
    set k := hjs.localInverse j.liftMap _ (g z) hder with hk
    have hka : ∀ᶠ w in 𝓝 (g z), k (j.liftMap w) = w :=
      (hjs.hasStrictFDerivAt_equiv hder).eventually_left_inverse
    have hkd : HasStrictDerivAt k (deriv j.liftMap (g z))⁻¹ (j.liftMap (g z)) :=
      hjs.to_localInverse hder
    have hev : g =ᶠ[𝓝 z] k ∘ l.liftMap := by
      have hc : ContinuousAt g z := hgc.continuousAt (hHo.mem_nhds hz)
      filter_upwards [hc.eventually hka, hHo.mem_nhds hz] with w hw hwH
      change g w = k (l.liftMap w)
      rw [← hjg w hwH, hw]
    have hlz : DifferentiableAt ℂ l.liftMap z := hld.differentiableAt (hHo.mem_nhds hz)
    have hkz : DifferentiableAt ℂ k (l.liftMap z) := hjg z hz ▸ hkd.hasDerivAt.differentiableAt
    exact (hkz.comp z hlz).congr_of_eventuallyEq hev
  -- the marked points
  have hG1pos : ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .right := by
      rw [← hR]
      exact ⟨_, ⟨t, show 0 < 1 * t by simpa using ht, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < 1 * s := hs
    exact ⟨s, by simpa using hs',
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hG1neg : ∀ t : ℝ, t < 0 → ∃ s : ℝ, s < 0 ∧ G (realPt t) = realPt s := by
    intro t ht
    have h : l.chart (realPt t) ∈ bank j.chart .left := by
      rw [← hL]
      exact ⟨_, ⟨t, show 0 < -1 * t by linarith, rfl⟩, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := h
    have hs' : 0 < -1 * s := hs
    exact ⟨s, by linarith,
      hGu _ (N9_8.realPt_mem_closure_half t) _ (N9_8.realPt_mem_closure_half s) e⟩
  have hGzero : G (pt 0) = pt 0 :=
    hGu _ pt_zero_closure_half _ pt_zero_closure_half h0.symm
  have hGpole : G pole = pole := hGu _ pole_closure_half _ pole_closure_half h1.symm
  obtain ⟨a, ha, hGa⟩ := hG1pos 1 one_pos
  -- compare with the dilation
  have hdil : Extended (dilation a) half half := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hc : Continuous (dilation a) := by
      have : dilation a = (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr := by
        funext q
        induction q using OnePoint.rec <;> rfl
      rw [this]
      exact (Homeomorph.mulLeft₀ (a : ℂ) haC).onePointCongr.continuous
    have hmap : ∀ {b : ℝ}, 0 < b → MapsTo (dilation b) half half := by
      rintro b hb _ ⟨z, hz, rfl⟩
      refine ⟨(b : ℂ) * z, ?_, rfl⟩
      show 0 < ((b : ℂ) * z).im
      rw [Complex.im_ofReal_mul]
      exact mul_pos hb hz
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hconn : IsConnected half :=
      (show IsConnected H from
        ⟨⟨Complex.I, show 0 < Complex.I.im by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩).image pt
        OnePoint.continuous_coe.continuousOn
    have hreg : IsRegion half := ⟨hho, hconn⟩
    have hbij : BijOn (dilation a) half half := by
      refine ⟨hmap ha, ?_, ?_⟩
      · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
        have h' : (a : ℂ) * z = (a : ℂ) * w := OnePoint.coe_injective h
        rw [mul_left_cancel₀ haC h']
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨pt ((a⁻¹ : ℝ) * z), ?_, ?_⟩
        · exact hmap (inv_pos.2 ha) (mem_image_of_mem _ hz)
        · show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
          rw [Complex.ofReal_inv, mul_inv_cancel_left₀ haC]
    refine ⟨⟨hreg, hreg, hbij, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩
    have : localCoord (dilation a) = fun w => (a : ℂ) * w := rfl
    rw [this]
    exact differentiableAt_id.const_mul _
  have hGext : Extended G half half := by
    have hho : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ hHo
    have hreg : IsRegion half := hdil.1.1
    refine ⟨⟨hreg, hreg, hGbij, hGc.mono subset_closure, fun z hz _ => ?_⟩, hGc⟩
    have hzH : z ∈ H := by
      obtain ⟨u, hu, e⟩ := hz
      exact (OnePoint.coe_injective e : u = z) ▸ hu
    exact hgd z hzH
  have hdi : InjOn (dilation a) (closure half) := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    intro q _ t _ h
    induction q using OnePoint.rec <;> induction t using OnePoint.rec
    · rfl
    · exact absurd h.symm (OnePoint.coe_ne_infty _)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have h' := OnePoint.coe_injective h
      rw [mul_left_cancel₀ haC h']
  have hGdil : EqOn G (dilation a) (closure half) := by
    have hdr : ∀ t : ℝ, dilation a (realPt t) = realPt (a * t) := by
      intro t
      show pt ((a : ℂ) * (t : ℂ)) = pt ((a * t : ℝ) : ℂ)
      push_cast
      rfl
    refine N6_6.eqOn_of_signs (σ := 1) (T := pt '' ((fun t : ℝ => (t : ℂ)) '' Iic 0)) (by norm_num)
      hGext hdil hdi (fun u hu hp => pole_not_half (hp ▸ hu)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1pos t (by simpa using ht)
      rw [e]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = (s : ℂ) := OnePoint.coe_injective h
      have : u = s := by exact_mod_cast h'
      exact absurd (show u ≤ 0 from hu) (not_le.2 (this ▸ hs))
    · intro t ht
      obtain ⟨s, hs, e⟩ := hG1neg t (by simpa using ht)
      rw [e]
      exact ⟨_, ⟨s, hs.le, rfl⟩, rfl⟩
    · intro t ht
      rw [hdr]
      rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
      have h' : (u : ℂ) = ((a * t : ℝ) : ℂ) := OnePoint.coe_injective h
      have e : u = a * t := by exact_mod_cast h'
      have : 0 < a * t := mul_pos ha (by simpa using ht)
      exact absurd (show u ≤ 0 from hu) (not_le.2 (e ▸ this))
    · intro t ht
      rw [hdr]
      have : a * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      exact ⟨_, ⟨a * t, this, rfl⟩, rfl⟩
    · refine ⟨_, ⟨0, le_refl (0 : ℝ), rfl⟩, ?_⟩
      show pt ((0 : ℝ) : ℂ) = pt ((a : ℂ) * 0)
      simp
    · rw [hGa, hdr, mul_one]
  have ha1 : a = 1 := by
    have hz : g wl = wj := by
      apply hji (hgH wl hwl).1 hwj
      rw [hjg wl hwl, hw]
    have h : G (pt wl) = dilation a (pt wl) := hGdil (subset_closure (hm wl hwl))
    have h' : pt (g wl) = pt ((a : ℂ) * wl) := (hgH wl hwl).2.symm.trans h
    have h'' : wj = (a : ℂ) * wl := hz ▸ OnePoint.coe_injective h'
    have := congrArg Complex.im h''
    rw [hnj, Complex.im_ofReal_mul, hnl, mul_one] at this
    exact this.symm
  intro q hq
  have h := hGdil hq
  have e : dilation a q = q := by
    rw [ha1]
    induction q using OnePoint.rec
    · rfl
    · show pt (((1 : ℝ) : ℂ) * _) = pt _
      simp
  rw [← (hGs q hq).2, h, e]

end IGBlueprint.SeedM
end

section

end

section
/-! The good set of pairs for node 78.1: both chosen lifts are ordered. It is analytic, described
by Borel conditions on witnesses, and it has full measure under the resampling hypothesis. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N74_1Ray

local notation "I" => unitInterval

instance instBorelSph : BorelSpace Sph := ⟨rfl⟩

instance instSecondSph : SecondCountableTopology Sph := CurveBorel.sph_secondCountable

instance instPolishSph : PolishSpace Sph := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact inferInstance

instance instPolishRaw : PolishSpace RawCurve := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact inferInstance

instance instPolishPath : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _

/-! ### Borel conditions on a line -/

/-- The projection of a closed set along a σ-compact space is Borel. -/
theorem meas_ex {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace Y] {S : Set (X × Y)} (hS : IsClosed S) : Measurable fun x => ∃ y, (x, y) ∈ S := by
  refine measurableSet_setOfPred.1 ?_
  have e : {x | ∃ y, (x, y) ∈ S} = ⋃ n, Prod.fst ''
      ((fun q : X × compactCovering Y n => (q.1, (q.2 : Y))) ⁻¹' S) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering y
      exact ⟨n, (x, ⟨y, hn⟩), hy, rfl⟩
    · rintro ⟨n, ⟨x', y⟩, hy, rfl⟩; exact ⟨y, hy⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  have : CompactSpace (compactCovering Y n) := isCompact_iff_compactSpace.1 (isCompact_compactCovering Y n)
  exact isClosedMap_fst_of_compactSpace _ (hS.preimage (by fun_prop))

/-- A dense sequence of points of a proper line is enough for a closed bound. -/
theorem le_of_rat {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ q : ℚ, (q : ℝ) ≤ a → f q ≤ b)
    {s : ℝ} (hs : s ≤ a) : f s ≤ b := by
  have h1 : Iio a ⊆ f ⁻¹' Iic b := by
    have h2 : Iio a ∩ range (Rat.cast : ℚ → ℝ) ⊆ f ⁻¹' Iic b := by
      rintro _ ⟨hq, q, rfl⟩
      exact h q (le_of_lt hq)
    exact (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio).trans
      (closure_minimal h2 (isClosed_Iic.preimage hf))
  have h3 := closure_minimal h1 (isClosed_Iic.preimage hf)
  rw [closure_Iio] at h3
  exact h3 hs

theorem tendsto_bot_iff {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f atBot atBot ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -(m : ℝ) → f q ≤ -(n : ℝ) := by
  constructor
  · intro h n
    obtain ⟨a, ha⟩ := eventually_atBot.1 (tendsto_atBot.1 h (-(n : ℝ)))
    obtain ⟨m, hm⟩ := exists_nat_ge (-a)
    exact ⟨m, fun q hq => ha q (by linarith)⟩
  · intro h
    refine tendsto_atBot.2 fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-b)
    obtain ⟨m, hm⟩ := h n
    refine eventually_atBot.2 ⟨-(m : ℝ), fun s hs => ?_⟩
    exact (le_of_rat hf hm hs).trans (by linarith)

theorem tendsto_top_iff {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f atTop atTop ↔ ∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (m : ℝ) ≤ q → (n : ℝ) ≤ f q := by
  have e : Tendsto f atTop atTop ↔ Tendsto (fun s => -f (-s)) atBot atBot := by
    constructor
    · intro h
      exact tendsto_neg_atTop_atBot.comp (h.comp tendsto_neg_atBot_atTop)
    · intro h
      have := tendsto_neg_atBot_atTop.comp (h.comp tendsto_neg_atTop_atBot)
      simpa [Function.comp_def] using this
  rw [e, tendsto_bot_iff (by fun_prop)]
  refine forall_congr' fun n => exists_congr fun m => ?_
  constructor
  · intro h q hq
    have := h (-q) (by push_cast; linarith)
    simp only [Rat.cast_neg, neg_neg] at this
    linarith
  · intro h q hq
    have := h (-q) (by push_cast; linarith)
    simp only [Rat.cast_neg] at this
    linarith

theorem meas_ev {Ω : Type} [MeasurableSpace Ω] {F : Ω → C(ℝ, ℂ)} (hF : Measurable F) (s : ℝ) :
    Measurable fun ω => F ω s :=
  (continuous_eval_const s).measurable.comp hF

theorem meas_proper : MeasurableSet {f : C(ℝ, ℂ) | ProperLine f} := by
  have e : {f : C(ℝ, ℂ) | ProperLine f} = {f | (¬ ∃ q : {q : ℝ × ℝ // q.1 < q.2}, f q.1.1 = f q.1.2) ∧
      (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (q : ℝ) ≤ -(m : ℝ) → (f q).re ≤ -(n : ℝ)) ∧
      (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (m : ℝ) ≤ q → (n : ℝ) ≤ (f q).re)} := by
    ext f
    have hc : Continuous fun s => (f s).re := Complex.continuous_re.comp f.continuous
    simp only [mem_ofPred_eq]
    rw [← tendsto_bot_iff hc, ← tendsto_top_iff hc]
    constructor
    · intro h
      exact ⟨fun ⟨q, hq⟩ => q.2.ne (h.inj hq), h.lo, h.hi⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨f.continuous, fun s t hst => ?_, h2, h3⟩
      rcases lt_trichotomy s t with h | h | h
      · exact absurd ⟨⟨(s, t), h⟩, hst⟩ h1
      · exact h
      · exact absurd ⟨⟨(t, s), h⟩, hst.symm⟩ h1
  rw [e]
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
  · refine Measurable.not ?_
    have : LocallyCompactSpace {q : ℝ × ℝ // q.1 < q.2} :=
      (isOpen_lt continuous_fst continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace
    have hS : IsClosed {z : C(ℝ, ℂ) × {q : ℝ × ℝ // q.1 < q.2} | z.1 z.2.1.1 = z.1 z.2.1.2} :=
      isClosed_eq (continuous_eval.comp (continuous_fst.prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
        (continuous_eval.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    exact meas_ex hS
  · refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun q => ?_
    refine Measurable.imp measurable_const (measurableSet_setOfPred.1 ?_)
    exact measurableSet_le (Complex.measurable_re.comp (meas_ev measurable_id q)) measurable_const
  · refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun q => ?_
    refine Measurable.imp measurable_const (measurableSet_setOfPred.1 ?_)
    exact measurableSet_le measurable_const (Complex.measurable_re.comp (meas_ev measurable_id q))

theorem meas_down {Ω : Type} [MeasurableSpace Ω] {F : Ω → C(ℝ, ℂ)} (hF : Measurable F) {z : Ω → ℂ}
    (hz : Measurable z) : MeasurableSet {ω | ProperLine (F ω) ∧ z ω ∈ downSet (F ω)} := by
  obtain ⟨E, hE, he⟩ := exists_measurableSet_mem_downSet (f := fun ω => ⇑(F ω)) (fun q => meas_ev hF q) hz
  have e : {ω | ProperLine (F ω) ∧ z ω ∈ downSet (F ω)} = F ⁻¹' {f | ProperLine f} ∩ E := by
    ext ω
    exact and_congr_right fun h => (he ω h).symm
  rw [e]
  exact (hF meas_proper).inter hE

theorem meas_up {Ω : Type} [MeasurableSpace Ω] {F : Ω → C(ℝ, ℂ)} (hF : Measurable F) {z : Ω → ℂ}
    (hz : Measurable z) : MeasurableSet {ω | ProperLine (F ω) ∧ z ω ∈ upSet (F ω)} := by
  obtain ⟨E, hE, he⟩ := exists_measurableSet_mem_upSet' (f := fun ω => ⇑(F ω)) (fun q => meas_ev hF q) hz
  have e : {ω | ProperLine (F ω) ∧ z ω ∈ upSet (F ω)} = F ⁻¹' {f | ProperLine f} ∩ E := by
    ext ω
    exact and_congr_right fun h => (he ω h).symm
  rw [e]
  exact (hF meas_proper).inter hE

/-- Inclusion of one side of a line in the same side of another, tested on countably many points. -/
theorem side_sub {S S' T R : Set ℂ} (hS : IsOpen S) (hT : IsOpen T) (hT' : IsOpen S')
    (hd : Disjoint T S') (hcov : T ∪ S' = Rᶜ) (hR : ∀ w ∈ S, w ∉ R)
    (hD : ∀ i, denseSeq ℂ i ∈ S → denseSeq ℂ i ∈ T) : S ⊆ T := by
  intro z hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hS z hz
  obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_mem_open Metric.isOpen_ball ⟨z, Metric.mem_ball_self hε⟩
  have hsub : Metric.ball z ε ⊆ T ∪ S' := fun w hw => hcov ▸ hR w (hb hw)
  exact (convex_ball z ε).isPreconnected.subset_left_of_subset_union hT hT' hd hsub
    ⟨_, hi, hD i (hb hi)⟩ (Metric.mem_ball_self hε)

theorem not_mem_range_of_open {g : ℝ → ℂ} (hg : Continuous g) {S : Set ℂ} (hS : IsOpen S)
    (h : ∀ q : ℚ, g q ∉ S) : ∀ w ∈ S, w ∉ range g := by
  rintro _ hw ⟨t, rfl⟩
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (hS.preimage hg) ⟨t, hw⟩
  exact h q hq

theorem below_iff {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) :
    Below f g ↔ (∀ i, denseSeq ℂ i ∈ downSet f → denseSeq ℂ i ∈ downSet g) ∧
      (∀ i, denseSeq ℂ i ∈ upSet g → denseSeq ℂ i ∈ upSet f) ∧
      (∀ q : ℚ, g q ∉ downSet f) ∧ (∀ q : ℚ, f q ∉ upSet g) := by
  obtain ⟨fu, fd, fdis, fcov, -, -, -, -⟩ := hf.sides
  obtain ⟨gu, gd, gdis, gcov, -, -, -, -⟩ := hg.sides
  constructor
  · intro h
    refine ⟨fun i hi => h.1 hi, fun i hi => h.2 hi, fun q hq => ?_, fun q hq => ?_⟩
    · have : g q ∈ (range g)ᶜ := gcov ▸ Or.inr (h.1 hq)
      exact this (mem_range_self _)
    · have : f q ∈ (range f)ᶜ := fcov ▸ Or.inl (h.2 hq)
      exact this (mem_range_self _)
  · rintro ⟨h1, h2, h3, h4⟩
    constructor
    · exact side_sub fd gd gu gdis.symm (by rw [union_comm]; exact gcov)
        (not_mem_range_of_open hg.cont fd h3) h1
    · exact side_sub gu fu fd fdis fcov (not_mem_range_of_open hf.cont gu h4) h2

theorem meas_below {Ω : Type} [MeasurableSpace Ω] {F G : Ω → C(ℝ, ℂ)} (hF : Measurable F) (hG : Measurable G) :
    MeasurableSet {ω | ProperLine (F ω) ∧ ProperLine (G ω) ∧ Below (F ω) (G ω)} := by
  have e : {ω | ProperLine (F ω) ∧ ProperLine (G ω) ∧ Below (F ω) (G ω)} =
      {ω | ProperLine (F ω) ∧ ProperLine (G ω) ∧
        (∀ i, (ProperLine (F ω) ∧ denseSeq ℂ i ∈ downSet (F ω)) →
          (ProperLine (G ω) ∧ denseSeq ℂ i ∈ downSet (G ω))) ∧
        (∀ i, (ProperLine (G ω) ∧ denseSeq ℂ i ∈ upSet (G ω)) →
          (ProperLine (F ω) ∧ denseSeq ℂ i ∈ upSet (F ω))) ∧
        (∀ q : ℚ, ¬ (ProperLine (F ω) ∧ G ω q ∈ downSet (F ω))) ∧
        (∀ q : ℚ, ¬ (ProperLine (G ω) ∧ F ω q ∈ upSet (G ω)))} := by
    ext ω
    refine and_congr_right fun hf => and_congr_right fun hg => ?_
    rw [below_iff hf hg]
    simp only [hf, hg, true_and]
  rw [e]
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ (Measurable.and ?_ ?_)))))
  · exact measurableSet_setOfPred.1 (hF meas_proper)
  · exact measurableSet_setOfPred.1 (hG meas_proper)
  · exact Measurable.forall fun i => Measurable.imp (measurableSet_setOfPred.1 (meas_down hF measurable_const))
      (measurableSet_setOfPred.1 (meas_down hG measurable_const))
  · exact Measurable.forall fun i => Measurable.imp (measurableSet_setOfPred.1 (meas_up hG measurable_const))
      (measurableSet_setOfPred.1 (meas_up hF measurable_const))
  · exact Measurable.forall fun q => (measurableSet_setOfPred.1 (meas_down hF (meas_ev hG q))).not
  · exact Measurable.forall fun q => (measurableSet_setOfPred.1 (meas_up hG (meas_ev hF q))).not

/-- A line has no arc inside another, tested at rational times. -/
def Cut (f g : ℝ → ℂ) : Prop :=
  ∀ a b : ℚ, a < b → ∃ c : ℚ, a < c ∧ c < b ∧ ¬ ∀ n : ℕ, ∃ s : ℚ, ‖g s - f c‖ < 1 / ((n : ℝ) + 1)

theorem mem_range_iff_rat {g : ℝ → ℂ} (hg : ProperLine g) (w : ℂ) :
    w ∈ range g ↔ ∀ n : ℕ, ∃ s : ℚ, ‖g s - w‖ < 1 / ((n : ℝ) + 1) := by
  have hcl : IsClosed (range g) := by
    have h : range g = (upSet g ∪ downSet g)ᶜ := by
      obtain ⟨-, -, -, hcov, -⟩ := hg.sides
      rw [hcov, compl_compl]
    rw [h]
    exact (hg.sides.1.union hg.sides.2.1).isClosed_compl
  constructor
  · rintro ⟨t, rfl⟩ n
    have ho : IsOpen {s | ‖g s - g t‖ < 1 / ((n : ℝ) + 1)} :=
      isOpen_lt (hg.cont.sub continuous_const).norm continuous_const
    exact Rat.denseRange_cast.exists_mem_open ho ⟨t, show ‖g t - g t‖ < _ by
      rw [sub_self, norm_zero]; positivity⟩
  · intro h
    rw [← hcl.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨s, hs⟩ := h n
    refine ⟨g s, mem_range_self _, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hs.trans hn

theorem cut_iff {f g : ℝ → ℂ} (hf : Continuous f) (hg : ProperLine g) :
    (∀ s t : ℝ, s < t → ¬ f '' Icc s t ⊆ range g) ↔ Cut f g := by
  have hcl : IsOpen (range g)ᶜ := by
    obtain ⟨hu, hd, -, hcov, -⟩ := hg.sides
    rw [← hcov]; exact hu.union hd
  constructor
  · intro h a b hab
    obtain ⟨_, ⟨u, hu, rfl⟩, hn⟩ := not_subset.1 (h a b (Rat.cast_lt.2 hab))
    have ho : IsOpen (f ⁻¹' (range g)ᶜ) := hcl.preimage hf
    have hu' : u ∈ closure (Ioo (a : ℝ) b) := by
      rw [closure_Ioo (Rat.cast_lt.2 hab).ne]; exact hu
    obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hu' _ ho hn
    obtain ⟨c, hc⟩ := Rat.denseRange_cast.exists_mem_open (ho.inter isOpen_Ioo) ⟨v, hv1, hv2⟩
    exact ⟨c, Rat.cast_lt.1 hc.2.1, Rat.cast_lt.1 hc.2.2, fun h => hc.1 ((mem_range_iff_rat hg _).2 h)⟩
  · intro h s t hst hs
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hst
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    obtain ⟨c, hc1, hc2, hc⟩ := h a b (Rat.cast_lt.1 hb1)
    refine hc ((mem_range_iff_rat hg _).1 (hs (mem_image_of_mem _ ⟨?_, ?_⟩)))
    · exact ha1.le.trans (Rat.cast_le.2 hc1.le)
    · exact (Rat.cast_le.2 hc2.le).trans hb2.le

theorem meas_cut {Ω : Type} [MeasurableSpace Ω] {F G : Ω → C(ℝ, ℂ)} (hF : Measurable F) (hG : Measurable G) :
    MeasurableSet {ω | Cut (F ω) (G ω)} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun a => Measurable.forall fun b =>
    Measurable.imp measurable_const (Measurable.exists fun c => Measurable.and measurable_const
      (Measurable.and measurable_const (Measurable.not (Measurable.forall fun n => Measurable.exists fun s => ?_)))))
  exact measurableSet_setOfPred.1 (measurableSet_lt ((meas_ev hG s).sub (meas_ev hF c)).norm measurable_const)

/-- `deck 1` of a path. -/
def dk1 (f : C(ℝ, ℂ)) : C(ℝ, ℂ) := ⟨deck 1 ∘ f, by
  have h : Continuous (deck 1) := by unfold deck; fun_prop
  exact h.comp f.continuous⟩

@[simp] theorem coe_dk1 (f : C(ℝ, ℂ)) : (dk1 f : ℝ → ℂ) = deck 1 ∘ f := rfl

theorem meas_dk1 : Measurable dk1 := by
  have h : Continuous (deck 1) := by unfold deck; fun_prop
  have h2 : Continuous fun f : C(ℝ, ℂ) => (⟨deck 1, h⟩ : C(ℂ, ℂ)).comp f := ContinuousMap.continuous_postcomp _
  exact h2.measurable

theorem meas_core {Ω : Type} [MeasurableSpace Ω] {F G : Ω → C(ℝ, ℂ)} (hF : Measurable F) (hG : Measurable G) :
    MeasurableSet {ω | Core (F ω) (G ω)} := by
  have hF1 : Measurable fun ω => dk1 (F ω) := meas_dk1.comp hF
  have e : {ω | Core (F ω) (G ω)} = {ω | ProperLine (F ω) ∧ ProperLine (G ω) ∧ Below (F ω) (G ω)} ∩
      {ω | ProperLine (G ω) ∧ ProperLine (dk1 (F ω)) ∧ Below (G ω) (dk1 (F ω))} ∩
      {ω | Cut (F ω) (G ω)} ∩ {ω | Cut (G ω) (dk1 (F ω))} := by
    ext ω
    constructor
    · intro h
      have h1 : ProperLine (dk1 (F ω)) := proper_deck h.lf 1
      exact ⟨⟨⟨⟨h.lf, h.lg, h.lo⟩, h.lg, h1, h.hi⟩, (cut_iff (F ω).continuous h.lg).1 h.n1⟩,
        (cut_iff (G ω).continuous h1).1 h.n2⟩
    · rintro ⟨⟨⟨⟨lf, lg, lo⟩, -, h1, hi⟩, c1⟩, c2⟩
      exact ⟨lf, lg, lo, hi, (cut_iff (F ω).continuous lg).2 c1, (cut_iff (G ω).continuous h1).2 c2⟩
  rw [e]
  exact (((meas_below hF hG).inter (meas_below hG hF1)).inter (meas_cut hF hG)).inter (meas_cut hG hF1)

/-! ### Lifts from witnesses -/

/-- The packed path of a lift, with its ends. -/
def arcF (f : ℝ → ℂ) (t : ℝ) : Sph := expPacked (pt (lineArc f t))

/-- The passage along a whole line. -/
def pas (f : ℝ → ℂ) : Passage := ⟨univ, f, 0, 0⟩

theorem line_pas {f : ℝ → ℂ} (h : ProperLine f) : (pas f).line := ⟨rfl, h.cont, h.inj, h.lo, h.hi⟩

/-- A lift of `A` with its raw path. -/
structure Lifted (A : Curve) (L : C(ℝ, ℂ)) (r : RawCurve) : Prop where
  proper : ProperLine L
  code : Curve.ofRaw r = A
  vals : ∀ n, r (denseSeq I n) = arcF L (denseSeq I n)

theorem Lifted.all {A : Curve} {L : C(ℝ, ℂ)} {r : RawCurve} (h : Lifted A L r) (u : I) : r u = arcF L u := by
  have hc : Continuous fun u : I => arcF L u := (exp_arc_cont h.proper).domRestrict
  exact congrFun (Continuous.ext_on (denseRange_denseSeq I) r.continuous hc (by
    rintro _ ⟨n, rfl⟩; exact h.vals n)) u

theorem Lifted.lifts {A : Curve} {L : C(ℝ, ℂ)} {r : RawCurve} (h : Lifted A L r) : (pas L).lifts A := by
  refine ⟨line_pas h.proper, ?_⟩
  rw [exp_fun (a := pas L) h.proper, ← h.code]
  exact N1_2.ofFun_eq_ofRaw h.all

theorem lifted_of_lifts {a : Passage} {A : Curve} (h : a.lifts A) :
    ∃ (L : C(ℝ, ℂ)) (r : RawCurve), (L : ℝ → ℂ) = a.pos ∧ Lifted A L r := by
  have pa := (proper_of_line h.1).1
  let r : RawCurve := ⟨fun u => arcF a.pos u, (exp_arc_cont pa).domRestrict⟩
  refine ⟨⟨a.pos, pa.cont⟩, r, rfl, pa, ?_, fun n => rfl⟩
  rw [← h.2, exp_fun pa]
  exact (N1_2.ofFun_eq_ofRaw (q := r) fun _ => rfl).symm

theorem cont_squeeze : Continuous squeeze := by
  unfold squeeze
  exact (continuous_const.mul Real.continuous_arctan).div_const _

theorem cont_packed : Continuous packed := by
  unfold packed
  refine OnePoint.continuous_coe.comp ?_
  have h1 : Continuous fun z : ℂ => squeeze z.re := cont_squeeze.comp Complex.continuous_re
  have h2 : Continuous fun z : ℂ => squeeze z.im := cont_squeeze.comp Complex.continuous_im
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp ((continuous_const.sub h1.abs).mul h2)).mul continuous_const)

theorem meas_unpack : Measurable unpack := by
  have hinj : Function.Injective packed := Function.LeftInverse.injective (g := unpack) IGBlueprint.Lib.N29_5.unpack_packed
  have he : MeasurableEmbedding packed := cont_packed.measurableEmbedding hinj
  have h : unpack = Function.extend packed id (fun _ => Classical.epsilon fun _ : ℂ => False) := by
    funext x
    by_cases hx : ∃ z, packed z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [hinj.extend_apply, IGBlueprint.Lib.N29_5.unpack_packed]
      rfl
    · rw [Function.extend_apply' _ _ _ hx]
      unfold unpack
      congr 1
      funext z
      exact propext ⟨fun h => hx ⟨z, h⟩, False.elim⟩
  rw [h]
  exact he.measurable_extend measurable_id measurable_const

theorem meas_arc (u : ℝ) : Measurable fun L : C(ℝ, ℂ) => arcF L u := by
  have hp : Measurable expPacked := by
    unfold expPacked
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
    exact OnePoint.continuous_coe.measurable.comp (Complex.measurable_exp.comp meas_unpack)
  refine hp.comp (OnePoint.continuous_coe.measurable.comp ?_)
  unfold lineArc
  by_cases h0 : u ≤ 0
  · simp only [if_pos h0]; exact measurable_const
  by_cases h1 : 1 ≤ u
  · simp only [if_neg h0, if_pos h1]; exact measurable_const
  · simp only [if_neg h0, if_neg h1]
    exact (continuous_pk.comp (continuous_eval_const _)).measurable

theorem meas_lifted {Ω : Type} [MeasurableSpace Ω] {A : Ω → Curve} {L : Ω → C(ℝ, ℂ)} {r : Ω → RawCurve}
    (hA : Measurable A) (hL : Measurable L) (hr : Measurable r) : MeasurableSet {ω | Lifted (A ω) (L ω) (r ω)} := by
  have e : {ω | Lifted (A ω) (L ω) (r ω)} = {ω | ProperLine (L ω) ∧ Curve.ofRaw (r ω) = A ω ∧
      ∀ n, r ω (denseSeq I n) = arcF (L ω) (denseSeq I n)} := by
    ext ω
    exact ⟨fun h => ⟨h.proper, h.code, h.vals⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  have h1 : Measurable fun ω => Curve.ofRaw (r ω) := CurveBorel.continuous_ofRaw.measurable.comp hr
  refine measurableSet_setOfPred.2 (Measurable.and (measurableSet_setOfPred.1 (hL meas_proper))
    (Measurable.and (measurableSet_setOfPred.1 (measurableSet_eq_fun h1 hA)) (Measurable.forall fun n => ?_)))
  exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((continuous_eval_const _).measurable.comp hr)
    ((meas_arc _).comp hL))

/-! ### The normalisation of the held lift -/

/-- `τ` is the first time at which the real part of `L` is not negative, and the height there is normalised. -/
def Norm (L : C(ℝ, ℂ)) (τ : ℝ) : Prop :=
  0 ≤ (L τ).re ∧ (∀ n : ℕ, ∃ m : ℕ, ∀ q : ℚ, (q : ℝ) ≤ τ - 1 / ((n : ℝ) + 1) → (L q).re ≤ -(1 / ((m : ℝ) + 1))) ∧
    (L τ).im ∈ Ico 0 fullTurn

theorem Norm.least {L : C(ℝ, ℂ)} {τ : ℝ} (h : Norm L τ) : IsLeast {s | 0 ≤ (L s).re} τ := by
  refine ⟨h.1, fun s hs => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  obtain ⟨m, hm⟩ := h.2.1 n
  have := le_of_rat (f := fun s => (L s).re) (Complex.continuous_re.comp L.continuous) hm
    (s := s) (by linarith)
  have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  change 0 ≤ (L s).re at hs
  linarith

theorem norm_of {L : C(ℝ, ℂ)} (hL : ProperLine L)
    (h : (L (sInf {s | 0 ≤ (L s).re})).im ∈ Ico 0 fullTurn) : Norm L (sInf {s | 0 ≤ (L s).re}) := by
  set τ := sInf {s | 0 ≤ (L s).re} with hτ
  have hc : Continuous fun s => (L s).re := Complex.continuous_re.comp L.continuous
  have hne : {s | 0 ≤ (L s).re}.Nonempty :=
    (tendsto_atTop.1 hL.hi 0).exists
  obtain ⟨b, hb⟩ := eventually_atBot.1 (tendsto_atBot.1 hL.lo (-1))
  have hbd : BddBelow {s | 0 ≤ (L s).re} := by
    refine ⟨b, fun s hs => ?_⟩
    by_contra hlt
    have := hb s (le_of_not_ge hlt)
    change (L s).re ≤ -1 at this
    change 0 ≤ (L s).re at hs
    linarith
  have hmem : τ ∈ {s | 0 ≤ (L s).re} := (isClosed_le continuous_const hc).csInf_mem hne hbd
  have hneg : ∀ s < τ, (L s).re < 0 := fun s hs => by
    by_contra h0
    exact absurd (csInf_le hbd (show s ∈ {s | 0 ≤ (L s).re} from not_lt.1 h0)) (not_le.2 hs)
  refine ⟨hmem, fun n => ?_, h⟩
  set c := τ - 1 / ((n : ℝ) + 1) with hcdef
  have hcτ : c < τ := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨δ, hδ, hbound⟩ : ∃ δ > 0, ∀ s ≤ c, (L s).re ≤ -δ := by
    obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := min b c) (b := c)).exists_isMaxOn
      (nonempty_Icc.2 (min_le_right _ _)) hc.continuousOn
    have hxneg := hneg x (hx.2.trans_lt hcτ)
    refine ⟨min 1 (-(L x).re), lt_min one_pos (neg_pos.2 hxneg), fun s hs => ?_⟩
    rcases le_or_gt (min b c) s with h1 | h1
    · have := hmax ⟨h1, hs⟩
      change (L s).re ≤ (L x).re at this
      have := min_le_right (1 : ℝ) (-(L x).re)
      linarith
    · have h2 : s ≤ b := h1.le.trans (min_le_left _ _)
      have := hb s h2
      change (L s).re ≤ -1 at this
      have := min_le_left (1 : ℝ) (-(L x).re)
      linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  exact ⟨m, fun q hq => (hbound q hq).trans (neg_le_neg hm.le)⟩

theorem meas_norm {Ω : Type} [MeasurableSpace Ω] {L : Ω → C(ℝ, ℂ)} {τ : Ω → ℝ} (hL : Measurable L)
    (hτ : Measurable τ) : MeasurableSet {ω | Norm (L ω) (τ ω)} := by
  have he : Measurable fun ω => L ω (τ ω) := continuous_eval.measurable.comp (hL.prodMk hτ)
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (Complex.measurable_re.comp he))
  · refine Measurable.forall fun n => Measurable.exists fun m => Measurable.forall fun q =>
      Measurable.imp ?_ ?_
    · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (hτ.sub_const _))
    · exact measurableSet_setOfPred.1 (measurableSet_le (Complex.measurable_re.comp (meas_ev hL q)) measurable_const)
  · exact measurableSet_setOfPred.1 ((Complex.measurable_im.comp he) measurableSet_Ico)

/-- The held lift is normalised. -/
theorem held_norm {a : Passage} {A : Curve} (ha : a.lifts A) :
    (heldLift A).lifts A ∧ ((heldLift A).pos (sInf {s | 0 ≤ ((heldLift A).pos s).re})).im ∈ Ico 0 fullTurn := by
  have pa := (proper_of_line ha.1).1
  refine Classical.epsilon_spec (p := fun a : Passage => a.lifts A ∧ (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn) ?_
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hT (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im 0
  have hpn := proper_deck pa n
  refine ⟨pas (deck n ∘ a.pos), ⟨line_pas hpn, ?_⟩, ?_⟩
  · rw [exp_fun (a := pas (deck n ∘ a.pos)) hpn, ← ha.2, exp_fun pa]
    refine N1_2.ofFun_congr fun t _ => ?_
    change expPacked (pt (lineArc (deck n ∘ a.pos) t)) = expPacked (pt (lineArc a.pos t))
    rw [N36_2Fin.arc_deck (j := n) (f := a.pos) (g := deck n ∘ a.pos) rfl, N36_2Fin.expPacked_dk]
  · have e (s : ℝ) : ((pas (deck n ∘ a.pos)).pos s).re = (a.pos s).re := by
      show (deck n (a.pos s)).re = _; simp [deck]
    simp only [e]
    have e2 (s : ℝ) : ((pas (deck n ∘ a.pos)).pos s).im = (a.pos s).im + n • fullTurn := by
      show (deck n (a.pos s)).im = _; simp [deck]; ring
    rw [e2]
    simpa using hn

/-! ### The good set -/

/-- The witnesses: two lines, two raw paths, the first time of the first line. -/
abbrev Wt := (C(ℝ, ℂ) × C(ℝ, ℂ)) × (RawCurve × RawCurve) × ℝ

def Wit (x : DirectedPair) (w : Wt) : Prop :=
  Lifted x.1 w.1.1 w.2.1.1 ∧ Lifted x.2 w.1.2 w.2.1.2 ∧ Norm w.1.1 w.2.2 ∧ Core w.1.1 w.1.2

/-- The two chosen lifts are ordered. -/
def Good (x : DirectedPair) : Prop := orderedLifts (liftA x) (liftB x) x

theorem wit_of_good {x : DirectedPair} (h : Good x) :
    ∃ w : Wt, Wit x w ∧ (liftA x).pos = w.1.1 ∧ (liftB x).pos = w.1.2 := by
  have h' : orderedLifts (liftA x) (liftB x) x := h
  have ha : (liftA x).lifts x.1 := h'.1
  have hb : (liftB x).lifts x.2 := h'.2.1
  obtain ⟨L, r1, hL, l1⟩ := lifted_of_lifts ha
  obtain ⟨M, r2, hM, l2⟩ := lifted_of_lifts hb
  have hn := (held_norm ha).2
  change ((liftA x).pos (sInf {s | 0 ≤ ((liftA x).pos s).re})).im ∈ Ico 0 fullTurn at hn
  rw [← hL] at hn
  have hc := core_of_ordered h'
  rw [← hL, ← hM] at hc
  exact ⟨((L, M), (r1, r2), sInf {s | 0 ≤ (L s).re}), ⟨l1, l2, norm_of l1.proper hn, hc⟩, hL.symm, hM.symm⟩

theorem good_of_wit {x : DirectedPair} {w : Wt} (h : Wit x w) :
    Good x ∧ ∃ o o' : ℝ ≃o ℝ, (liftA x).pos = w.1.1 ∘ o ∧ (liftB x).pos = w.1.2 ∘ o' := by
  obtain ⟨⟨L, M⟩, ⟨r1, r2⟩, τ⟩ := w
  obtain ⟨l1, l2, hN, hc⟩ := h
  dsimp only at l1 l2 hN hc ⊢
  set a := liftA x with hadef
  have hha := held_norm l1.lifts
  have ha : a.lifts x.1 := hha.1
  obtain ⟨n, o, ho⟩ := lift_unique l1.lifts ha
  change a.pos = deck n ∘ L ∘ o at ho
  have hn0 : n = 0 := by
    have hre (s : ℝ) : (a.pos s).re = (L (o s)).re := by
      rw [ho]; simp [deck]
    have hleast : IsLeast {s | 0 ≤ (a.pos s).re} (o.symm τ) := by
      refine ⟨?_, fun s hs => ?_⟩
      · change 0 ≤ (a.pos (o.symm τ)).re
        rw [hre, o.apply_symm_apply]
        exact hN.1
      · have h1 : τ ≤ o s := hN.least.2 (show o s ∈ {s | 0 ≤ (L s).re} by
          change 0 ≤ (L (o s)).re
          rw [← hre]; exact hs)
        simpa using o.symm.monotone h1
    have h2 : (a.pos (sInf {s | 0 ≤ (a.pos s).re})).im ∈ Ico 0 fullTurn := hha.2
    rw [hleast.csInf_eq] at h2
    have h3 : (a.pos (o.symm τ)).im = (L τ).im + n * fullTurn := by
      rw [ho]; simp [deck]; try ring
    rw [h3] at h2
    have hT : 0 < fullTurn := by unfold fullTurn; positivity
    obtain ⟨m, -, huniq⟩ := existsUnique_add_zsmul_mem_Ico hT (L τ).im 0
    have e1 := huniq n (by simpa using h2)
    have e2 := huniq 0 (by simpa using hN.2.2)
    rw [e1, e2]
  rw [hn0, deck_zero_comp] at ho
  -- a lift of the second curve in order with the held lift
  have pM : ProperLine (M ∘ o) := proper_time hc.lg o
  have hb0 : (pas (M ∘ o)).lifts x.2 := by
    refine ⟨line_pas pM, ?_⟩
    rw [packed_time (a := pas M) (b := pas (M ∘ o)) hc.lg o rfl]
    exact l2.lifts.2
  have hc0 : Core a.pos (pas (M ∘ o)).pos := by
    rw [ho]; exact hc.time o o
  have hord : orderedLifts a (pas (M ∘ o)) (x.1, x.2) := ordered_of_core ha hb0 hc0
  have hspec : (relativeLift a x.2).lifts x.2 ∧ orderedLifts a (relativeLift a x.2) (a.packedLine.map expPacked, x.2) :=
    Classical.epsilon_spec (p := fun b : Passage => b.lifts x.2 ∧ orderedLifts a b (a.packedLine.map expPacked, x.2))
      ⟨pas (M ∘ o), hb0, by rw [ha.2]; exact hord⟩
  rw [ha.2] at hspec
  have hgood : Good x := hspec.2
  refine ⟨hgood, o, ?_⟩
  obtain ⟨m, o', ho'⟩ := lift_unique l2.lifts hspec.1
  change (liftB x).pos = deck m ∘ M ∘ o' at ho'
  have hm0 : m = 0 := by
    have c1 : Core a.pos (liftB x).pos := core_of_ordered (show orderedLifts a (liftB x) x from hgood)
    rw [ho, ho'] at c1
    have c2 := c1.time (OrderIso.refl ℝ) (o.trans o'.symm)
    have e : (deck m ∘ M ∘ o') ∘ (o.trans o'.symm) = deck m ∘ (M ∘ o) := by
      funext t; simp
    rw [e] at c2
    have e' : (L ∘ o) ∘ (OrderIso.refl ℝ) = L ∘ o := rfl
    rw [e'] at c2
    exact (hc.time o o).sheet c2
  rw [hm0, deck_zero_comp] at ho'
  exact ⟨o', ho, ho'⟩

theorem meas_wit {Ω : Type} [MeasurableSpace Ω] {x : Ω → DirectedPair} {w : Ω → Wt} (hx : Measurable x)
    (hw : Measurable w) : MeasurableSet {ω | Wit (x ω) (w ω)} := by
  have hL : Measurable fun ω => (w ω).1.1 := hw.fst.fst
  have hM : Measurable fun ω => (w ω).1.2 := hw.fst.snd
  exact (meas_lifted hx.fst hL hw.snd.fst.fst).inter ((meas_lifted hx.snd hM hw.snd.fst.snd).inter
    ((meas_norm hL hw.snd.snd).inter (meas_core hL hM)))

theorem analytic_good : AnalyticSet {x : DirectedPair | Good x} := by
  have e : {x : DirectedPair | Good x} = Prod.fst '' {z : DirectedPair × Wt | Wit z.1 z.2} := by
    ext x
    constructor
    · intro h
      obtain ⟨w, hw, -⟩ := wit_of_good h
      exact ⟨(x, w), hw, rfl⟩
    · rintro ⟨⟨y, w⟩, hw, rfl⟩
      exact (good_of_wit hw).1
  rw [e]
  exact (meas_wit measurable_fst measurable_snd).analyticSet_image measurable_fst

/-- Under resampling almost every pair is good. -/
theorem ae_good (p : PairParameters) (P : Measure DirectedPair) (h : OrderedResampling p P) :
    ∀ᵐ x ∂ P, Good x := by
  have : IsProbabilityMeasure P := h.1
  obtain ⟨K, hG, hR⟩ := h.2.2.1
  have hQ : NullMeasurableSet {x : DirectedPair | Good x} P :=
    InteractingSLE.analyticSet_nullMeasurableSet analytic_good P
  obtain ⟨E, hE, hEm, hEe⟩ := hQ.compl.exists_measurable_subset_ae_eq
  have h1 : ∀ᵐ ω ∂ P, (ω.1, ω.2) ∈ Eᶜ := by
    refine N1_1.ae_of_given hG hEm.compl ?_
    filter_upwards [hR] with A hA
    filter_upwards [hA.2.2.2] with B hB
    exact fun hmem => hE hmem hB.1
  have h2 : P E = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h1] with ω hω using hω
  have h3 : P {x : DirectedPair | Good x}ᶜ = 0 := by rw [← measure_congr hEe]; exact h2
  exact h3

end IGBlueprint.SeedM
end

section
/-! `SeedMeasurable` of node 78.1: the set on which the lens of the seed exists is null measurable, and the seed in its chart
depends measurably on the paths. The lens is described by Borel data (its lifted map, its chart and the parameters of its two
walls), and the data give the lens back. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Function Bornology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.SeedM
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-! ### The data of a lens -/

abbrev Hs := {z : ℂ // z ∈ H}

theorem isOpen_Hs : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

instance : LocallyCompactSpace Hs := isOpen_Hs.isOpenEmbedding_subtypeVal.locallyCompactSpace

instance : PolishSpace Hs := isOpen_Hs.polishSpace

instance : Nonempty Hs := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩

abbrev Kh := {q : Sph // q ∈ closure half}

instance : CompactSpace Kh := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

def kh (w : Hs) : Kh := ⟨pt w.1, subset_closure ⟨w.1, w.2, rfl⟩⟩
def kr (x : ℝ) : Kh := ⟨pt (x : ℂ), N4_5.pt_mem_closure_half (by simp)⟩
def kp : Kh := ⟨pole, N4_5.pole_mem_closure_half⟩

theorem continuous_kr : Continuous kr :=
  (OnePoint.continuous_coe.comp Complex.continuous_ofReal).subtype_mk _

instance instPolishHC : PolishSpace C(Hs, ℂ) := LQGMetric.polishSpace_continuousMap _ _

instance instPolishKS : PolishSpace C(Kh, Sph) := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact inferInstance

/-- Lifted map, chart, parameters of the walls, wall times at the rational points, and the seed. -/
abbrev Dt := (C(Hs, ℂ) × C(Kh, Sph)) × (ℝ × ℝ × ℝ × ℝ) × ((ℚ → ℝ) × (ℚ → ℝ)) × Hs

def Dt.F (d : Dt) : C(Hs, ℂ) := d.1.1
def Dt.c (d : Dt) : C(Kh, Sph) := d.1.2
def Dt.s0 (d : Dt) : ℝ := d.2.1.1
def Dt.s1 (d : Dt) : ℝ := d.2.1.2.1
def Dt.t0 (d : Dt) : ℝ := d.2.1.2.2.1
def Dt.t1 (d : Dt) : ℝ := d.2.1.2.2.2
def Dt.τ (d : Dt) : ℚ → ℝ := d.2.2.1.1
def Dt.σ (d : Dt) : ℚ → ℝ := d.2.2.1.2
def Dt.u (d : Dt) : Hs := d.2.2.2

def ext0 (F : Hs → ℂ) (z : ℂ) : ℂ := if h : z ∈ H then F ⟨z, h⟩ else 0

theorem ext0_eq (F : Hs → ℂ) {z : ℂ} (h : z ∈ H) : ext0 F z = F ⟨z, h⟩ := dite_eq_left h

theorem isClosed_diff : IsClosed {F : C(Hs, ℂ) | DifferentiableOn ℂ (ext0 F) H} := by
  refine IsSeqClosed.isClosed fun u F hu hF => ?_
  have h1 := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hF
  have h2 : TendstoLocallyUniformlyOn (fun n => ext0 (u n)) (ext0 F) atTop H := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have e : ∀ f : C(Hs, ℂ), (fun x : Hs => ext0 f x) = f := fun f => funext fun x => ext0_eq f x.2
    have e1 : (fun (n : ℕ) (x : H) => ext0 (u n) x) = fun n => (u n : Hs → ℂ) := funext fun n => e (u n)
    have e2 : (ext0 F ∘ Subtype.val : H → ℂ) = F := e F
    rw [e1, e2]; exact h1
  exact h2.differentiableOn (Eventually.of_forall hu) isOpen_Hs

structure Data (f g : ℝ → ℂ) (z : ℂ) (d : Dt) : Prop where
  diff : DifferentiableOn ℂ (ext0 d.F) H
  chart : ∀ w : Hs, d.c (kh w) = packed (d.F w)
  inj : Injective d.c
  off : ∀ w : Hs, ∀ t : ℝ, d.F w ≠ f t ∧ d.F w ≠ g t
  s : 0 ≤ d.s0 ∧ d.s0 < d.s1 ∧ d.s1 ≤ 1
  t : 0 ≤ d.t0 ∧ d.t0 < d.t1 ∧ d.t1 ≤ 1
  e0 : d.c (kr 0) = pt (lineArc f d.s0) ∧ d.c (kr 0) = pt (lineArc g d.t0)
  e1 : d.c kp = pt (lineArc f d.s1) ∧ d.c kp = pt (lineArc g d.t1)
  right : ∀ q : ℚ, 0 < q → d.τ q ∈ Icc d.s0 d.s1 ∧ d.c (kr q) = pt (lineArc f (d.τ q))
  left : ∀ q : ℚ, q < 0 → d.σ q ∈ Icc d.t0 d.t1 ∧ d.c (kr q) = pt (lineArc g (d.σ q))
  seed : d.u.1.im = 1 ∧ d.F d.u = z
  up : z ∈ upSet f
  down : z ∈ downSet g

/-! ### The walls -/

theorem packed_eq (w : ℂ) : packed w = pt (pk w) := rfl

theorem packed_inj : Injective packed := LeftInverse.injective (g := unpack) IGBlueprint.Lib.N29_5.unpack_packed

theorem pt_inj : Injective pt := fun _ _ h => OnePoint.coe_injective h

/-- A chart value on a half line lies on the arc if it does so at the rational points. -/
theorem mem_arc_of_rat {f : ℝ → ℂ} (hf : ProperLine f) {s0 s1 : ℝ} (h0 : 0 ≤ s0) (h1 : s1 ≤ 1) (c : C(Kh, Sph))
    (U : Set ℝ) (hU : IsOpen U) (h : ∀ q : ℚ, (q : ℝ) ∈ U → c (kr q) ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1)
    {x : ℝ} (hx : x ∈ U) : c (kr x) ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1 := by
  have hcl : IsClosed ((fun s => pt (lineArc f s)) '' Icc s0 s1) :=
    (isCompact_Icc.image_of_continuousOn
      (OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hf).mono (Icc_subset_Icc h0 h1)))).isClosed
  have hcont : Continuous fun y : ℝ => c (kr y) := c.continuous.comp continuous_kr
  have hsub : U ∩ range ((↑) : ℚ → ℝ) ⊆ (fun y : ℝ => c (kr y)) ⁻¹' ((fun s => pt (lineArc f s)) '' Icc s0 s1) := by
    rintro y ⟨hy, q, rfl⟩
    exact h q hy
  exact closure_minimal hsub (hcl.preimage hcont) (Rat.denseRange_cast.open_subset_closure_inter hU hx)

/-- The closure of the image of a half line runs through the whole arc. -/
theorem arc_covered {f : ℝ → ℂ} (hf : ProperLine f) {s0 s1 : ℝ} (h0 : 0 ≤ s0) (hs : s0 < s1) (h1 : s1 ≤ 1)
    (c : C(Kh, Sph)) (P : Set Kh) (hP : IsPreconnected P)
    (hsub : ∀ p ∈ P, c p ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1)
    (hz : ∃ p ∈ P, c p = pt (lineArc f s0)) (ho : ∃ p ∈ P, c p = pt (lineArc f s1))
    {s : ℝ} (hsI : s ∈ Icc s0 s1) : ∃ p ∈ P, c p = pt (lineArc f s) := by
  have hI : Icc s0 s1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
  set e : Icc s0 s1 → Sph := fun s => pt (lineArc f s.1) with he
  have hec : Continuous e :=
    OnePoint.continuous_coe.comp ((lineArc_continuousOn hf).mono hI).restrict
  have hei : Injective e := fun a b hab =>
    Subtype.ext (lineArc_injOn hf (hI a.2) (hI b.2) (pt_inj hab))
  have hemb : IsEmbedding e := (hec.isClosedEmbedding hei).isEmbedding
  have hr : c '' P ⊆ range e := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, hye⟩ := hsub p hp
    exact ⟨⟨y, hy⟩, hye⟩
  have ht : IsPreconnected (e ⁻¹' (c '' P)) := by
    refine hemb.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset hr]
    exact hP.image c c.continuous.continuousOn
  have hord : OrdConnected (Subtype.val '' (e ⁻¹' (c '' P))) :=
    (ht.image _ continuous_subtype_val.continuousOn).ordConnected
  have m0 : s0 ∈ Subtype.val '' (e ⁻¹' (c '' P)) := by
    obtain ⟨p, hp, hpe⟩ := hz
    exact ⟨⟨s0, left_mem_Icc.2 hs.le⟩, ⟨p, hp, hpe⟩, rfl⟩
  have m1 : s1 ∈ Subtype.val '' (e ⁻¹' (c '' P)) := by
    obtain ⟨p, hp, hpe⟩ := ho
    exact ⟨⟨s1, right_mem_Icc.2 hs.le⟩, ⟨p, hp, hpe⟩, rfl⟩
  obtain ⟨a, ⟨p, hp, hpe⟩, ha⟩ := hord.out m0 m1 hsI
  exact ⟨p, hp, hpe.trans (by rw [← ha])⟩

/-- A wall: the chart on a half line is the open arc between its values at the two ends. -/
theorem wall {f : ℝ → ℂ} (hf : ProperLine f) {s0 s1 : ℝ} (h0 : 0 ≤ s0) (hs : s0 < s1) (h1 : s1 ≤ 1)
    (c : C(Kh, Sph)) (hci : Injective c) (e0 : c (kr 0) = pt (lineArc f s0)) (e1 : c kp = pt (lineArc f s1))
    (U : Set ℝ) (hU : IsOpen U) (hUc : IsPreconnected U) (hU0 : (0 : ℝ) ∉ U) (hcl0 : (0 : ℝ) ∈ closure U)
    (l : Filter ℝ) [l.NeBot] (hl : ∀ᶠ x in l, x ∈ U) (htop : Tendsto (fun x : ℝ => pt (x : ℂ)) l (𝓝 pole))
    (hclosed : ∀ x, x ∈ closure U → x = 0 ∨ x ∈ U)
    (hfar : IsClosed (insert pole ((fun x : ℝ => pt (x : ℂ)) '' closure U)))
    (h : ∀ q : ℚ, (q : ℝ) ∈ U → c (kr q) ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1) :
    (∀ x ∈ U, ∃ s ∈ Ioo s0 s1, c (kr x) = pt (lineArc f s)) ∧
      (∀ s ∈ Ioo s0 s1, ∃ x ∈ U, c (kr x) = pt (lineArc f s)) := by
  have hI : Icc s0 s1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
  have harc := fun x (hx : x ∈ U) => mem_arc_of_rat hf h0 h1 c U hU h hx
  have hkr : ∀ x y : ℝ, kr x = kr y → x = y := fun x y he =>
    Complex.ofReal_injective (pt_inj (congrArg Subtype.val he))
  have hkp : ∀ x : ℝ, kr x ≠ kp := fun x he => OnePoint.coe_ne_infty (x : ℂ) (congrArg Subtype.val he)
  constructor
  · intro x hx
    obtain ⟨s, hsI, hse⟩ := harc x hx
    refine ⟨s, ⟨lt_of_le_of_ne hsI.1 fun hc => ?_, lt_of_le_of_ne hsI.2 fun hc => ?_⟩, hse.symm⟩
    · have : c (kr x) = c (kr 0) := by rw [← hse, e0, hc]
      exact hU0 (hkr _ _ (hci this) ▸ hx)
    · have : c (kr x) = c kp := by rw [← hse, e1, hc]
      exact hkp x (hci this)
  · intro s hsI
    set P : Set Kh := closure (kr '' U) with hPd
    have hP : IsPreconnected P := (hUc.image kr continuous_kr.continuousOn).closure
    have hk0 : kr 0 ∈ P := image_closure_subset_closure_image continuous_kr ⟨0, hcl0, rfl⟩
    have hkP : kp ∈ P := by
      have ht : Tendsto kr l (𝓝 kp) := tendsto_subtype_rng.2 htop
      exact mem_closure_of_tendsto ht (hl.mono fun x hx => mem_image_of_mem _ hx)
    have hAcl : IsClosed (c ⁻¹' ((fun s => pt (lineArc f s)) '' Icc s0 s1)) :=
      ((isCompact_Icc.image_of_continuousOn
        (OnePoint.continuous_coe.comp_continuousOn ((lineArc_continuousOn hf).mono hI))).isClosed).preimage c.continuous
    have hsub : ∀ p ∈ P, c p ∈ (fun s => pt (lineArc f s)) '' Icc s0 s1 := fun p hp =>
      closure_minimal (s := kr '' U) (by rintro _ ⟨x, hx, rfl⟩; exact harc x hx) hAcl hp
    obtain ⟨p, hp, hpe⟩ := arc_covered hf h0 hs h1 c P hP hsub ⟨_, hk0, e0⟩ ⟨_, hkP, e1⟩ (Ioo_subset_Icc_self hsI)
    have hpv : p.1 ∈ insert pole ((fun x : ℝ => pt (x : ℂ)) '' closure U) := by
      have : P ⊆ Subtype.val ⁻¹' insert pole ((fun x : ℝ => pt (x : ℂ)) '' closure U) := by
        refine closure_minimal ?_ (hfar.preimage continuous_subtype_val)
        rintro _ ⟨x, hx, rfl⟩
        exact Or.inr ⟨x, subset_closure hx, rfl⟩
      exact this hp
    rcases hpv with hpv | ⟨x, hx, hxe⟩
    · have : p = kp := Subtype.ext hpv
      rw [this, e1] at hpe
      exact absurd (lineArc_injOn hf (hI (right_mem_Icc.2 hs.le)) (hI (Ioo_subset_Icc_self hsI)) (pt_inj hpe))
        hsI.2.ne'
    · have hpx : p = kr x := Subtype.ext hxe.symm
      rcases hclosed x hx with rfl | hxU
      · rw [hpx, e0] at hpe
        exact absurd (lineArc_injOn hf (hI (left_mem_Icc.2 hs.le)) (hI (Ioo_subset_Icc_self hsI)) (pt_inj hpe))
          hsI.1.ne
      · exact ⟨x, hxU, hpx ▸ hpe⟩

theorem tendsto_pt_cobounded {l : Filter ℝ} (h : Tendsto (fun x : ℝ => (x : ℂ)) l (cobounded ℂ)) :
    Tendsto (fun x : ℝ => pt (x : ℂ)) l (𝓝 pole) := by
  have h2 : Tendsto ((↑) : ℂ → OnePoint ℂ) (coclosedCompact ℂ) (𝓝 (OnePoint.infty)) := OnePoint.tendsto_coe_infty
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h2
  exact h2.comp h

theorem isClosed_insert_pole {S : Set ℝ} (hS : IsClosed S) :
    IsClosed (insert pole ((fun x : ℝ => pt (x : ℂ)) '' S)) := by
  have hinf : (OnePoint.infty : Sph) ∈ insert pole ((fun x : ℝ => pt (x : ℂ)) '' S) := mem_insert _ _
  refine (OnePoint.isClosed_iff_of_mem hinf).2 ?_
  have e : ((↑) : ℂ → OnePoint ℂ) ⁻¹' insert pole ((fun x : ℝ => pt (x : ℂ)) '' S) = ((↑) : ℝ → ℂ) '' S := by
    ext z
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact absurd h (OnePoint.coe_ne_infty z)
      · exact ⟨x, hx, OnePoint.coe_injective h⟩
    · rintro ⟨x, hx, rfl⟩
      exact Or.inr ⟨x, hx, rfl⟩
  rw [e]
  exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap S hS

/-- Both walls of the data. -/
theorem walls_of_data {f g : ℝ → ℂ} (h : Core f g) {z : ℂ} {d : Dt} (hd : Data f g z d) :
    ((∀ x : ℝ, 0 < x → ∃ s ∈ Ioo d.s0 d.s1, d.c (kr x) = pt (lineArc f s)) ∧
      (∀ s ∈ Ioo d.s0 d.s1, ∃ x : ℝ, 0 < x ∧ d.c (kr x) = pt (lineArc f s))) ∧
    ((∀ x : ℝ, x < 0 → ∃ s ∈ Ioo d.t0 d.t1, d.c (kr x) = pt (lineArc g s)) ∧
      (∀ s ∈ Ioo d.t0 d.t1, ∃ x : ℝ, x < 0 ∧ d.c (kr x) = pt (lineArc g s))) := by
  constructor
  · refine wall h.lf hd.s.1 hd.s.2.1 hd.s.2.2 d.c hd.inj hd.e0.1 hd.e1.1 (Ioi 0) isOpen_Ioi isPreconnected_Ioi
      (lt_irrefl (0 : ℝ)) (by rw [closure_Ioi]; exact self_mem_Ici) atTop (Ioi_mem_atTop 0)
      (tendsto_pt_cobounded ?_) (fun x hx => ?_) (isClosed_insert_pole isClosed_closure) fun q hq => ?_
    · exact tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atTop_atTop (G := ℝ))
    · rw [closure_Ioi] at hx
      exact (eq_or_lt_of_le (mem_Ici.1 hx)).imp Eq.symm id
    · have hq' : 0 < q := by exact_mod_cast (show (0 : ℝ) < q from hq)
      exact ⟨_, (hd.right q hq').1, (hd.right q hq').2.symm⟩
  · refine wall h.lg hd.t.1 hd.t.2.1 hd.t.2.2 d.c hd.inj hd.e0.2 hd.e1.2 (Iio 0) isOpen_Iio isPreconnected_Iio
      (lt_irrefl (0 : ℝ)) (by rw [closure_Iio]; exact self_mem_Iic) atBot (Iio_mem_atBot 0)
      (tendsto_pt_cobounded ?_) (fun x hx => ?_) (isClosed_insert_pole isClosed_closure) fun q hq => ?_
    · exact tendsto_norm_atTop_iff_cobounded.1 (by simpa using tendsto_abs_atBot_atTop (G := ℝ))
    · rw [closure_Iio] at hx
      exact (eq_or_lt_of_le (mem_Iic.1 hx)).imp id id
    · have hq' : q < 0 := by exact_mod_cast (show (q : ℝ) < 0 from hq)
      exact ⟨_, (hd.left q hq').1, (hd.left q hq').2.symm⟩

theorem notMem_of_up {f : ℝ → ℂ} {y : ℂ} (h : y ∈ upSet f) : y ∉ range f := by
  obtain ⟨t, ht⟩ := (show ∀ᶠ t : ℝ in atTop, y ∈ connectedComponentIn (range f)ᶜ (t * Complex.I) from h).exists
  exact connectedComponentIn_subset _ _ ht

theorem notMem_of_down {f : ℝ → ℂ} {y : ℂ} (h : y ∈ downSet f) : y ∉ range f := by
  obtain ⟨t, ht⟩ := (show ∀ᶠ t : ℝ in atBot, y ∈ connectedComponentIn (range f)ᶜ (t * Complex.I) from h).exists
  exact connectedComponentIn_subset _ _ ht

/-! ### The data give a lens -/

theorem lens_of_data {f g : ℝ → ℂ} (h : Core f g) {z : ℂ} {d : Dt} (hd : Data f g z d) :
    ∃ l : Lens, l.incident (pas f) (pas g) ∧ (∀ w : Hs, l.liftMap w = d.F w) ∧ z ∈ points l.dom := by
  obtain ⟨⟨hR1, hR2⟩, ⟨hL1, hL2⟩⟩ := walls_of_data h hd
  have hs0 : d.s0 ∈ Icc (0 : ℝ) 1 := ⟨hd.s.1, hd.s.2.1.le.trans hd.s.2.2⟩
  have hs1 : d.s1 ∈ Icc (0 : ℝ) 1 := ⟨hd.s.1.trans hd.s.2.1.le, hd.s.2.2⟩
  have ht0 : d.t0 ∈ Icc (0 : ℝ) 1 := ⟨hd.t.1, hd.t.2.1.le.trans hd.t.2.2⟩
  have ht1 : d.t1 ∈ Icc (0 : ℝ) 1 := ⟨hd.t.1.trans hd.t.2.1.le, hd.t.2.2⟩
  set c : SphereMap := fun q => if hq : q ∈ closure half then d.c ⟨q, hq⟩ else q with hcdef
  have hck : ∀ p : Kh, c p.1 = d.c p := fun p => by rw [hcdef]; exact dite_eq_left p.2
  have hcw : ∀ w : Hs, c (pt w.1) = packed (d.F w) := fun w => (hck (kh w)).trans (hd.chart w)
  have hcc : ContinuousOn c (closure half) := by
    rw [continuousOn_iff_continuous_restrict]
    have e : (closure half).domRestrict c = d.c := funext hck
    rw [e]; exact d.c.continuous
  have hci : InjOn c (closure half) := fun p hp q hq he =>
    congrArg Subtype.val (hd.inj (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩)
      ((hck ⟨p, hp⟩).symm.trans (he.trans (hck ⟨q, hq⟩))))
  have hFi : Injective d.F := fun a b hab => by
    have h1 : d.c (kh a) = d.c (kh b) := by rw [hd.chart, hd.chart, hab]
    have h2 := congrArg Subtype.val (hd.inj h1)
    exact Subtype.ext (pt_inj h2)
  set V : Set ℂ := range d.F with hVd
  have hVimg : V = ext0 d.F '' H := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.1, w.2, ext0_eq _ w.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (ext0_eq _ hx).symm⟩
  have hextinj : InjOn (ext0 d.F) H := fun a ha b hb he => by
    rw [ext0_eq _ ha, ext0_eq _ hb] at he
    exact congrArg Subtype.val (hFi he)
  have hVo : IsOpen V := by
    rw [hVimg]
    exact QuantumZipper.CA.isOpen_image_of_injOn' isOpen_Hs hd.diff hextinj
  have : ConnectedSpace Hs := by
    have hH : IsConnected H :=
      ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩)
    exact isConnected_iff_connectedSpace.1 hH
  have hVc : IsConnected V := isConnected_range d.F.continuous
  set G : ℂ → ℂ := unpack ∘ c ∘ pt with hG
  have hGF : ∀ w : Hs, G w.1 = d.F w := fun w => by
    show unpack (c (pt w.1)) = _
    rw [hcw, IGBlueprint.Lib.N29_5.unpack_packed]
  have hGext : EqOn G (ext0 d.F) H := fun x hx => by
    rw [ext0_eq _ hx]; exact hGF ⟨x, hx⟩
  have hGd : DifferentiableOn ℂ G H := hd.diff.congr hGext
  -- values on the boundary
  have hbdry : ∀ x : ℝ, x ≠ 0 → ∃ w ∈ Diam, c (pt (x : ℂ)) = pt w := by
    intro x hx
    have hcx : c (pt (x : ℂ)) = d.c (kr x) := hck (kr x)
    rcases lt_or_gt_of_ne hx with hx | hx
    · obtain ⟨s, hs, he⟩ := hL1 x hx
      exact ⟨_, lineArc_mem ⟨ht0.1.trans_lt hs.1, hs.2.trans_le ht1.2⟩, hcx.trans he⟩
    · obtain ⟨s, hs, he⟩ := hR1 x hx
      exact ⟨_, lineArc_mem ⟨hs0.1.trans_lt hs.1, hs.2.trans_le hs1.2⟩, hcx.trans he⟩
  have hHbar : ∀ x ∈ closure H, 0 ≤ x.im := fun x hx =>
    closure_minimal (s := H) (t := {y : ℂ | 0 ≤ y.im}) (fun y (hy : 0 < y.im) => hy.le)
      (isClosed_le continuous_const Complex.continuous_im) hx
  set T : Set ℂ := closure H \ {0} with hTd
  have hmemT : ∀ x ∈ T, pt x ∈ closure half := fun x hx => N4_5.pt_mem_closure_half (hHbar x hx.1)
  have hval : ∀ x ∈ T, ∃ w ∈ Diam, c (pt x) = pt w := by
    intro x hx
    rcases (hHbar x hx.1).lt_or_eq with him | him
    · exact ⟨_, pk_mem _, hcw ⟨x, him⟩⟩
    · have hxr : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [← him])
      have hx0 : x.re ≠ 0 := fun h0 => hx.2 (show x = 0 by rw [hxr, h0]; simp)
      obtain ⟨w, hw, he⟩ := hbdry x.re hx0
      exact ⟨w, hw, hxr ▸ he⟩
  set v : ℂ → ℂ := fun x => value (c (pt x)) with hv
  have hvc : ∀ x ∈ T, c (pt x) = pt (v x) := fun x hx => by
    obtain ⟨w, -, he⟩ := hval x hx
    have : v x = w := by rw [hv]; show value (c (pt x)) = w; rw [he]; rfl
    rw [this, he]
  have hvD : ∀ x ∈ T, v x ∈ Diam := fun x hx => by
    obtain ⟨w, hw, he⟩ := hval x hx
    have : w = v x := pt_inj (he.symm.trans (hvc x hx))
    exact this ▸ hw
  have hGv : ∀ x ∈ T, G x = unpk (v x) := fun x hx => by
    show unpack (c (pt x)) = _
    rw [hvc x hx, unpack_eq (hvD x hx)]
  have hGc : ContinuousOn G T := by
    have h1 : ContinuousOn (fun x : ℂ => c (pt x)) T :=
      hcc.comp OnePoint.continuous_coe.continuousOn hmemT
    have h2 : ContinuousOn v T := by
      have : ContinuousOn (((↑) : ℂ → OnePoint ℂ) ∘ v) T := h1.congr fun x hx => (hvc x hx).symm
      exact (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 this
    exact (continuousOn_unpk.comp (t := Diam) h2 hvD).congr hGv
  have hGi : InjOn G T := by
    intro a ha b hb he
    rw [hGv a ha, hGv b hb] at he
    have h1 := congrArg pk he
    rw [pk_unpk (hvD a ha), pk_unpk (hvD b hb)] at h1
    exact pt_inj (hci (hmemT a ha) (hmemT b hb) ((hvc a ha).trans ((congrArg pt h1).trans (hvc b hb).symm)))
  have hHT : H ⊆ T := fun x hx => ⟨subset_closure hx, fun h0 => by
    have h1 : 0 < x.im := hx
    rw [show x = 0 from h0] at h1; simp at h1⟩
  obtain ⟨L, hL⟩ := exists_pairLift (g := G) (convex_halfSpace_im_gt 0) isOpen_Hs
    ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩ hHT sdiff_subset hGd hGc hGi
  set l : Lens := ⟨⟨V, hVo⟩, c, L⟩ with hld
  have hdom : points l.dom = V := rfl
  have hroom : l.room = packed '' V := rfl
  have hchalf : c '' half = packed '' V := by
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, (hcw ⟨x, hx⟩).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨pt w.1, ⟨w.1, w.2, rfl⟩, hcw w⟩
  have hcclos : c '' closure half = closure (packed '' V) := by
    rw [← hchalf]
    refine Subset.antisymm hcc.image_closure ?_
    exact closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hcc).isClosed
  have hvalid : l.valid := by
    refine ⟨⟨N1_2.isRegion_half, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, hcc, ?_, ?_⟩
    · exact ⟨OnePoint.isOpenMap_coe _ hVo, hVc.image _ OnePoint.continuous_coe.continuousOn⟩
    · rintro _ ⟨x, hx, rfl⟩
      show pt (G x) ∈ pt '' V
      rw [hGF ⟨x, hx⟩]
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
      have he : G x = G y := pt_inj he
      rw [hGF ⟨x, hx⟩, hGF ⟨y, hy⟩] at he
      exact congrArg pt (congrArg Subtype.val (hFi he))
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨pt w.1, ⟨w.1, w.2, rfl⟩, ?_⟩
      show pt (G w.1) = _
      rw [hGF]
    · rintro _ ⟨x, hx, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt G x := (hGd.differentiableAt (isOpen_Hs.mem_nhds hx)).continuousAt
      show ContinuousAt ((pt ∘ unpack ∘ c) : Sph → Sph) ((x : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe]
      exact OnePoint.continuous_coe.continuousAt.comp h1
    · intro x hx _
      have hx : x ∈ H := by
        obtain ⟨y, hy, he⟩ := hx
        exact OnePoint.coe_injective he ▸ hy
      exact hGd.differentiableAt (isOpen_Hs.mem_nhds hx)
    · rintro _ ⟨x, hx, rfl⟩
      show c (pt x) ∈ packed '' V
      rw [hcw ⟨x, hx⟩]
      exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    · rw [hroom, ← hcclos]
      exact hci.bijOn_image
    · exact hL
  -- the component
  have hzV : z ∈ V := ⟨d.u, hd.seed.2⟩
  have hzG : z ∈ Gap f g := ⟨hd.up, hd.down⟩
  have hoff : ∀ y ∈ V, y ∈ (range f)ᶜ ∧ y ∈ (range g)ᶜ := by
    rintro _ ⟨w, rfl⟩
    exact ⟨fun ⟨t, ht⟩ => (hd.off w t).1 ht.symm, fun ⟨t, ht⟩ => (hd.off w t).2 ht.symm⟩
  have hVG : V ⊆ Gap f g := by
    intro y hy
    have c1 : y ∈ connectedComponentIn (range f)ᶜ z :=
      hVc.isPreconnected.subset_connectedComponentIn hzV (fun a ha => (hoff a ha).1) hy
    have c2 : y ∈ connectedComponentIn (range g)ᶜ z :=
      hVc.isPreconnected.subset_connectedComponentIn hzV (fun a ha => (hoff a ha).2) hy
    refine ⟨?_, ?_⟩
    · filter_upwards [hd.up] with t ht
      rw [connectedComponentIn_eq ht]; exact c1
    · filter_upwards [hd.down] with t ht
      rw [connectedComponentIn_eq ht]; exact c2
  have hclV : closure V ∩ Gap f g ⊆ V := by
    rintro y ⟨hy, hyG⟩
    have h1 : packed y ∈ closure (packed '' V) := by
      have hpc : Continuous packed := by
        have : (packed : ℂ → Sph) = pt ∘ pk := rfl
        rw [this]; exact OnePoint.continuous_coe.comp continuous_pk
      exact image_closure_subset_closure_image hpc ⟨y, hy, rfl⟩
    rw [← hcclos] at h1
    obtain ⟨q, hq, he⟩ := h1
    have hyf : y ∉ range f := notMem_of_up hyG.1
    have hyg : y ∉ range g := notMem_of_down hyG.2
    have harc : ∀ (k : ℝ → ℂ), y ∉ range k → ∀ s ∈ Icc (0 : ℝ) 1, pt (lineArc k s) ≠ packed y := by
      intro k hk s hs he'
      have e1 : lineArc k s = pk y := pt_inj he'
      have h2 := mem_Ioo_of_Diam (f := k) hs (e1 ▸ pk_mem y)
      rw [lineArc_mid h2] at e1
      exact hk ⟨_, pk_injective e1⟩
    have hsI : Icc d.s0 d.s1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs0.1 hs1.2
    have htI : Icc d.t0 d.t1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht0.1 ht1.2
    obtain ⟨x, hx, rfl⟩ | hqb : q ∈ half ∨ q ∉ half := by
      by_cases hh : q ∈ half
      · exact Or.inl hh
      · exact Or.inr hh
    · rw [hcw ⟨x, hx⟩] at he
      exact ⟨_, packed_inj he⟩
    · exfalso
      have hqv : q ∈ insert pole ((fun x : ℝ => pt (x : ℂ)) '' univ) := by
        induction q using OnePoint.rec with
        | infty => exact Or.inl rfl
        | coe w =>
          have hw : w ∈ closure H := by
            have := (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image H).symm
            exact this ▸ hq
          rcases (hHbar w hw).lt_or_eq with him | him
          · exact absurd ⟨w, him, rfl⟩ hqb
          · exact Or.inr ⟨w.re, mem_univ _, congrArg pt (Complex.ext (by simp) (by simp [← him]))⟩
      rcases hqv with rfl | ⟨x, -, rfl⟩
      · have h2 : c pole = d.c kp := hck kp
        rw [h2, hd.e1.1] at he
        exact harc f hyf _ hs1 he
      · have h2 : c (pt (x : ℂ)) = d.c (kr x) := hck (kr x)
        change c (pt (x : ℂ)) = packed y at he
        rw [h2] at he
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · obtain ⟨s, hs, e⟩ := hL1 x hx
          exact harc g hyg s (htI (Ioo_subset_Icc_self hs)) (e.symm.trans he)
        · rw [hd.e0.1] at he
          exact harc f hyf _ hs0 he
        · obtain ⟨s, hs, e⟩ := hR1 x hx
          exact harc f hyf s (hsI (Ioo_subset_Icc_self hs)) (e.symm.trans he)
  have hcomp : V = connectedComponentIn (Gap f g) z := by
    refine Subset.antisymm (hVc.isPreconnected.subset_connectedComponentIn hzV hVG) ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
      ⟨z, mem_connectedComponentIn hzG, hzV⟩ fun y hy => ?_
    exact hclV ⟨hy.1, connectedComponentIn_subset _ _ hy.2⟩
  refine ⟨l, ⟨hvalid, ⟨z, hzG, hcomp⟩, ?_⟩, hGF, hzV⟩
  -- the walls
  have hen : l.entry = pt (lineArc f d.s0) := (hck (kr 0)).trans hd.e0.1
  have hen' : l.entry = pt (lineArc g d.t0) := (hck (kr 0)).trans hd.e0.2
  have hex : l.exit = pt (lineArc f d.s1) := (hck kp).trans hd.e1.1
  have hex' : l.exit = pt (lineArc g d.t1) := (hck kp).trans hd.e1.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hen, hex]; exact (precedes_iff (a := pas f) h.lf hs0 hs1).2 hd.s.2.1.le
  · rw [hen', hex']; exact (precedes_iff (a := pas g) h.lg ht0 ht1).2 hd.t.2.1.le
  · rw [hen, hex]
    refine ((between_eq (a := pas f) h.lf hs0 hs1 hd.s.2.1).2).trans ?_
    show pt '' (lineArc f '' Ioo d.s0 d.s1) = c '' Side.right.physicalRay
    rw [right_ray]
    ext p
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := hR2 s hs
      exact ⟨_, ⟨x, hx, rfl⟩, (hck (kr x)).trans e⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := hR1 x hx
      exact ⟨_, ⟨s, hs, rfl⟩, ((hck (kr x)).trans e).symm⟩
  · rw [hen', hex']
    refine ((between_eq (a := pas g) h.lg ht0 ht1 hd.t.2.1).2).trans ?_
    show pt '' (lineArc g '' Ioo d.t0 d.t1) = c '' Side.left.physicalRay
    rw [left_ray]
    ext p
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨x, hx, e⟩ := hL2 s hs
      exact ⟨_, ⟨x, hx, rfl⟩, (hck (kr x)).trans e⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨s, hs, e⟩ := hL1 x hx
      exact ⟨_, ⟨s, hs, rfl⟩, ((hck (kr x)).trans e).symm⟩

/-! ### A lens gives data -/

theorem data_of_lens {f g : ℝ → ℂ} (h : Core f g) {z : ℂ} {l : Lens} (hl : l.incident (pas f) (pas g))
    {u : ℂ} (hu : u ∈ H) (h1 : u.im = 1) (hz : l.liftMap u = z) (hzd : z ∈ points l.dom) :
    ∃ d : Dt, Data f g z d := by
  have hv := hl.1
  obtain ⟨z0, -, hU⟩ := hl.2.1
  have hsub : points l.dom ⊆ Gap f g := by
    rw [hU]; exact connectedComponentIn_subset _ _
  obtain ⟨s0, s1, t0, t1, hc, hen, hex, -⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl
  have hen1 : l.entry = pt (lineArc f s0) := hen
  have hex1 : l.exit = pt (lineArc f s1) := hex
  have hop : lineArc f s0 = lineArc g t0 := hc.opening
  have hcl : lineArc f s1 = lineArc g t1 := hc.closing
  have hen2 : l.entry = pt (lineArc g t0) := hen1.trans (congrArg pt hop)
  have hex2 : l.exit = pt (lineArc g t1) := hex1.trans (congrArg pt hcl)
  have hR := hl.2.2.2.2.1
  have hL := hl.2.2.2.2.2
  rw [hen1, hex1] at hR
  rw [hen2, hex2] at hL
  have hR' : pt '' (lineArc f '' Ioo s0 s1) = bank l.chart .right :=
    ((between_eq (a := pas f) h.lf hc.s0I hc.s1I hc.slt).2).symm.trans hR
  have hL' : pt '' (lineArc g '' Ioo t0 t1) = bank l.chart .left :=
    ((between_eq (a := pas g) h.lg hc.t0I hc.t1I hc.tlt).2).symm.trans hL
  have hright : ∀ x : ℝ, 0 < x → ∃ s ∈ Ioo s0 s1, l.chart (pt (x : ℂ)) = pt (lineArc f s) := by
    intro x hx
    have : l.chart (pt (x : ℂ)) ∈ bank l.chart .right :=
      ⟨pt (x : ℂ), by rw [right_ray]; exact ⟨x, hx, rfl⟩, rfl⟩
    rw [← hR'] at this
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := this
    exact ⟨s, hs, he.symm⟩
  have hleft : ∀ x : ℝ, x < 0 → ∃ s ∈ Ioo t0 t1, l.chart (pt (x : ℂ)) = pt (lineArc g s) := by
    intro x hx
    have : l.chart (pt (x : ℂ)) ∈ bank l.chart .left :=
      ⟨pt (x : ℂ), by rw [left_ray]; exact ⟨x, hx, rfl⟩, rfl⟩
    rw [← hL'] at this
    obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := this
    exact ⟨s, hs, he.symm⟩
  have hdiff := (liftMap_diff hv).1
  let F : C(Hs, ℂ) := ⟨fun w => l.liftMap w.1, hdiff.continuousOn.domRestrict⟩
  let c : C(Kh, Sph) := ⟨fun q => l.chart q.1, hv.2.2.1.domRestrict⟩
  let τ : ℚ → ℝ := fun q => if hq : (0 : ℝ) < q then Classical.choose (hright q hq) else 0
  let σ : ℚ → ℝ := fun q => if hq : (q : ℝ) < 0 then Classical.choose (hleft q hq) else 0
  have hchart : ∀ w : Hs, l.chart (pt w.1) = packed (l.liftMap w.1) := by
    intro w
    obtain ⟨y, -, he⟩ := hv.2.1 (show pt w.1 ∈ half from ⟨w.1, w.2, rfl⟩)
    show l.chart (pt w.1) = packed (unpack (l.chart (pt w.1)))
    rw [← he, IGBlueprint.Lib.N29_5.unpack_packed]
  have hF : ∀ w : Hs, F w ∈ Gap f g := fun w => hsub ((liftMap_diff hv).2.2.1 w.2)
  refine ⟨((F, c), (s0, s1, t0, t1), (τ, σ), ⟨u, hu⟩), ?_⟩
  refine ⟨?_, hchart, ?_, ?_, ⟨hc.s0I.1, hc.slt, hc.s1I.2⟩, ⟨hc.t0I.1, hc.tlt, hc.t1I.2⟩, ⟨hen1, hen2⟩,
    ⟨hex1, hex2⟩, ?_, ?_, ⟨h1, hz⟩, (hsub hzd).1, (hsub hzd).2⟩
  · refine hdiff.congr fun x hx => ?_
    exact ext0_eq _ hx
  · intro a b hab
    exact Subtype.ext (hv.2.2.2.1.injOn a.2 b.2 hab)
  · intro w t
    constructor
    · intro he
      exact notMem_of_up (hF w).1 ⟨t, he.symm⟩
    · intro he
      exact notMem_of_down (hF w).2 ⟨t, he.symm⟩
  · intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have e : τ q = Classical.choose (hright q hq') := dite_eq_left hq'
    have hs := Classical.choose_spec (hright q hq')
    show τ q ∈ Icc s0 s1 ∧ l.chart (pt (((q : ℝ)) : ℂ)) = pt (lineArc f (τ q))
    rw [e]
    exact ⟨Ioo_subset_Icc_self hs.1, hs.2⟩
  · intro q hq
    have hq' : (q : ℝ) < 0 := by exact_mod_cast hq
    have e : σ q = Classical.choose (hleft q hq') := dite_eq_left hq'
    have hs := Classical.choose_spec (hleft q hq')
    show σ q ∈ Icc t0 t1 ∧ l.chart (pt (((q : ℝ)) : ℂ)) = pt (lineArc g (σ q))
    rw [e]
    exact ⟨Ioo_subset_Icc_self hs.1, hs.2⟩

/-! ### Uniqueness at height one -/

theorem lens_eq {f g : ℝ → ℂ} (h : Core f g) {z : ℂ} {l l' : Lens} (hl : l.incident (pas f) (pas g))
    (hl' : l'.incident (pas f) (pas g)) (hz : z ∈ points l.dom) (hz' : z ∈ points l'.dom) {u u' : ℂ}
    (hu : u ∈ H) (hu' : u' ∈ H) (h1 : u.im = 1) (h1' : u'.im = 1) (e : l.liftMap u = z) (e' : l'.liftMap u' = z) :
    EqOn l.chart l'.chart (closure half) := by
  have comp : ∀ m : Lens, m.incident (pas f) (pas g) → z ∈ points m.dom →
      points m.dom = connectedComponentIn (Gap f g) z := by
    intro m hm hzm
    obtain ⟨z0, -, hU⟩ := hm.2.1
    rw [hU] at hzm ⊢
    exact connectedComponentIn_eq hzm
  have hdom : points l.dom = points l'.dom := (comp l hl hz).trans (comp l' hl' hz').symm
  obtain ⟨s0, s1, t0, t1, hc, hen, hex, hroom⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl
  obtain ⟨s0', s1', t0', t1', hc', hen', hex', hroom'⟩ :=
    IGBlueprint.Lib.N40_4Fin.cell_of_incident (a := pas f) (c := pas g) h.lf h.lg h.lo hl'
  have hr : l.room = pt '' InteractingSLE.WangWu.jordanIn (loop f g s0 s1 t0 t1) := hroom
  have hr' : l'.room = pt '' InteractingSLE.WangWu.jordanIn (loop f g s0' s1' t0' t1') := hroom'
  have hrr : l.room = l'.room := by
    show packed '' points l.dom = packed '' points l'.dom
    rw [hdom]
  have hj : InteractingSLE.WangWu.jordanIn (loop f g s0 s1 t0 t1) =
      InteractingSLE.WangWu.jordanIn (loop f g s0' s1' t0' t1') :=
    (image_injective.2 pt_inj) (hr.symm.trans (hrr.trans hr'))
  have m0 : s0 ∈ Icc s0' s1' :=
    hc'.mem_times h.lf h.lf h.lg (Below.refl _) h.lo hc'.s0I hc'.s1I hc'.slt rfl rfl hc.s0I
      (hj ▸ hc.loop_closure h.lf h.lg hc.open_mem)
  have m1 : s1 ∈ Icc s0' s1' :=
    hc'.mem_times h.lf h.lf h.lg (Below.refl _) h.lo hc'.s0I hc'.s1I hc'.slt rfl rfl hc.s1I
      (hj ▸ hc.loop_closure h.lf h.lg hc.close_mem)
  obtain ⟨e0, e1, e2, e3⟩ := hc.eq_of_overlap h.lg hc' (m0.1.trans_lt hc.slt) (hc.slt.trans_le m1.2)
  have h0 : l.entry = l'.entry := by
    have a1 : l.entry = pt (lineArc f s0) := hen
    have a2 : l'.entry = pt (lineArc f s0') := hen'
    rw [a1, a2, e0]
  have h01 : l.exit = l'.exit := by
    have a1 : l.exit = pt (lineArc f s1) := hex
    have a2 : l'.exit = pt (lineArc f s1') := hex'
    rw [a1, a2, e1]
  have hR : bank l.chart .right = bank l'.chart .right :=
    hl.2.2.2.2.1.symm.trans (by rw [h0, h01]; exact hl'.2.2.2.2.1)
  have hL : bank l.chart .left = bank l'.chart .left :=
    hl.2.2.2.2.2.symm.trans (by rw [h0, h01]; exact hl'.2.2.2.2.2)
  exact chart_eq_im hl.1 hl'.1 hdom h0 h01 hR hL hu hu' h1 h1' (e.trans e'.symm)

/-! ### From the passages of the pair to the lines of a witness -/

def lineF (e : Exp) (j : Bool) (w : Wt) : C(ℝ, ℂ) := if e.side j then w.1.1 else w.1.2
def lineG (e : Exp) (j : Bool) (w : Wt) : C(ℝ, ℂ) := if e.side j then w.1.2 else dk1 w.1.1

theorem core_line {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Exp) (j : Bool) :
    Core (lineF e j w) (lineG e j w) := by
  have h : Core w.1.1 w.1.2 := hw.2.2.2
  cases hs : e.side j
  · have a : lineF e j w = w.1.2 := by simp [lineF, hs]
    have b : lineG e j w = dk1 w.1.1 := by simp [lineG, hs]
    rw [a, b, coe_dk1]
    exact ⟨h.lg, proper_deck h.lf 1, h.hi, below_trans h.lf h.lg h.lo 1, h.n2,
      fun s t hst hsub => h.n1 s t hst ((sub_trans 1).1 hsub)⟩
  · have a : lineF e j w = w.1.1 := by simp [lineF, hs]
    have b : lineG e j w = w.1.2 := by simp [lineG, hs]
    rw [a, b]; exact h

theorem incident_congr {a c a' c' : Passage} (ha : ProperLine a'.pos) (hc : ProperLine c'.pos) (o o' : ℝ ≃o ℝ)
    (h : a.pos = a'.pos ∘ o) (h' : c.pos = c'.pos ∘ o') (l : Lens) : l.incident a c ↔ l.incident a' c' := by
  have e1 : a.gapRegion c = a'.gapRegion c' := by
    show upSet a.pos ∩ downSet c.pos = upSet a'.pos ∩ downSet c'.pos
    rw [h, h', up_congr (range_time a'.pos o), down_congr (range_time c'.pos o')]
  unfold Lens.incident
  rw [e1, packed_time (a := a') (b := a) ha o h, packed_time (a := c') (b := c) hc o' h']

theorem lensProp_iff {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Exp) (j : Bool) (l : Lens) :
    lensProp e x j l ↔ l.incident (pas (lineF e j w)) (pas (lineG e j w)) ∧
      (∃ u ∈ H, u.im = 1 ∧ l.liftMap u = e.logSeed j) ∧ e.logSeed j ∈ points l.dom := by
  obtain ⟨-, o, o', ha, hb⟩ := good_of_wit hw
  have hc := core_line hw e j
  unfold lensProp
  refine and_congr_left' ?_
  cases hs : e.side j
  · have a : lineF e j w = w.1.2 := by simp [lineF, hs]
    have b : lineG e j w = dk1 w.1.1 := by simp [lineG, hs]
    rw [a, b] at hc ⊢
    simp only [Bool.false_eq_true, if_false]
    refine incident_congr (a' := pas w.1.2) (c' := pas (dk1 w.1.1)) hc.lf hc.lg o' o hb ?_ l
    show deck 1 ∘ (liftA x).pos = (deck 1 ∘ w.1.1) ∘ o
    rw [ha]; rfl
  · have a : lineF e j w = w.1.1 := by simp [lineF, hs]
    have b : lineG e j w = w.1.2 := by simp [lineG, hs]
    rw [a, b] at hc ⊢
    simp only [if_true]
    exact incident_congr (a' := pas w.1.1) (c' := pas w.1.2) hc.lf hc.lg o o' ha hb l

theorem exists_lens_iff {x : DirectedPair} {w : Wt} (hw : Wit x w) (e : Exp) (j : Bool) :
    (∃ l, lensProp e x j l) ↔ ∃ d : Dt, Data (lineF e j w) (lineG e j w) (e.logSeed j) d := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨hi, ⟨u, hu, h1, hz⟩, hzd⟩ := (lensProp_iff hw e j l).1 hl
    exact data_of_lens (core_line hw e j) hi hu h1 hz hzd
  · rintro ⟨d, hd⟩
    obtain ⟨l, hi, hlift, hzd⟩ := lens_of_data (core_line hw e j) hd
    exact ⟨l, (lensProp_iff hw e j l).2 ⟨hi, ⟨d.u.1, d.u.2, hd.seed.1, (hlift d.u).trans hd.seed.2⟩, hzd⟩⟩

theorem chartSeed_eq {x : DirectedPair} {w : Wt} (hw : Wit x w) {e : Exp} {j : Bool} {d : Dt}
    (hd : Data (lineF e j w) (lineG e j w) (e.logSeed j) d) : chartSeed e x j = d.u.1 := by
  obtain ⟨l', hi', hlift, hz'⟩ := lens_of_data (core_line hw e j) hd
  have hex : ∃ l, lensProp e x j l := (exists_lens_iff hw e j).2 ⟨d, hd⟩
  have hL : lensProp e x j (lensOf e x j) := Classical.epsilon_spec hex
  obtain ⟨hi, ⟨u, hu, h1, hz⟩, hzd⟩ := (lensProp_iff hw e j _).1 hL
  have heq := lens_eq (core_line hw e j) hi hi' hzd hz' hu d.u.2 h1 hd.seed.1 hz
    ((hlift d.u).trans hd.seed.2)
  have hlm : (lensOf e x j).liftMap d.u.1 = e.logSeed j := by
    have : (lensOf e x j).liftMap d.u.1 = l'.liftMap d.u.1 := by
      show unpack ((lensOf e x j).chart (pt d.u.1)) = unpack (l'.chart (pt d.u.1))
      rw [heq (subset_closure ⟨_, d.u.2, rfl⟩)]
    rw [this, hlift, hd.seed.2]
  have hcs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = e.logSeed j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) ⟨d.u.1, d.u.2, hlm⟩
  exact (liftMap_diff hi.1).2.1 hcs.1 d.u.2 (hcs.2.trans hlm.symm)

/-! ### The graph of the data is measurable -/

theorem meas_lineF (e : Exp) (j : Bool) : Measurable (lineF e j) := by
  cases hs : e.side j
  · have a : lineF e j = fun w => w.1.2 := by funext w; simp [lineF, hs]
    rw [a]; exact measurable_fst.snd
  · have a : lineF e j = fun w => w.1.1 := by funext w; simp [lineF, hs]
    rw [a]; exact measurable_fst.fst

theorem meas_lineG (e : Exp) (j : Bool) : Measurable (lineG e j) := by
  cases hs : e.side j
  · have a : lineG e j = fun w => dk1 w.1.1 := by funext w; simp [lineG, hs]
    rw [a]; exact meas_dk1.comp measurable_fst.fst
  · have a : lineG e j = fun w => w.1.2 := by funext w; simp [lineG, hs]
    rw [a]; exact measurable_fst.snd

theorem meas_lineArc {Ω : Type} [MeasurableSpace Ω] {F : Ω → C(ℝ, ℂ)} (hF : Measurable F) {s : Ω → ℝ}
    (hs : Measurable s) : Measurable fun ω => lineArc (F ω) (s ω) := by
  have hlt : Measurable fun ω => lt (s ω) := by
    unfold lt; exact Real.measurable_log.comp (hs.div (measurable_const.sub hs))
  have hev : Measurable fun ω => F ω (lt (s ω)) :=
    (continuous_eval.measurable : Measurable fun q : C(ℝ, ℂ) × ℝ => q.1 q.2).comp (hF.prodMk hlt)
  unfold lineArc
  exact Measurable.ite (measurableSet_le hs measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const hs) measurable_const (continuous_pk.measurable.comp hev))

theorem meas_eqS {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Sph} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {ω | a ω = b ω} :=
  (ha.prodMk hb) (isClosed_diagonal (X := Sph)).measurableSet

theorem isClosed_chart : IsClosed {d : C(Hs, ℂ) × C(Kh, Sph) | ∀ w : Hs, d.2 (kh w) = packed (d.1 w)} := by
  have hp : Continuous packed := by
    have : (packed : ℂ → Sph) = pt ∘ pk := rfl
    rw [this]; exact OnePoint.continuous_coe.comp continuous_pk
  rw [setOf_forall]
  exact isClosed_iInter fun w => isClosed_eq ((continuous_eval_const (kh w)).comp continuous_snd)
    (hp.comp ((continuous_eval_const w).comp continuous_fst))

theorem meas_injective : MeasurableSet {c : C(Kh, Sph) | Injective c} := by
  let Y := {q : Kh × Kh // q.1 ≠ q.2}
  have : LocallyCompactSpace Y :=
    (isOpen_ne_fun continuous_fst continuous_snd).isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology Y := by
    have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
    have k : SecondCountableTopology Kh := TopologicalSpace.Subtype.secondCountableTopology _
    have k2 : SecondCountableTopology (Kh × Kh) := TopologicalSpace.instSecondCountableTopologyProd
    exact TopologicalSpace.Subtype.secondCountableTopology _
  have hS : IsClosed {q : C(Kh, Sph) × Y | q.1 q.2.1.1 = q.1 q.2.1.2} :=
    isClosed_eq (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp
        continuous_snd))))
      (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp
        continuous_snd))))
  have e : {c : C(Kh, Sph) | Injective c} = {c | ∃ y : Y, (c, y) ∈ {q : C(Kh, Sph) × Y | q.1 q.2.1.1 = q.1 q.2.1.2}}ᶜ := by
    ext c
    constructor
    · rintro h ⟨⟨⟨a, b⟩, hab⟩, he⟩
      exact hab (h he)
    · intro h a b he
      by_contra hab
      exact h ⟨⟨(a, b), hab⟩, he⟩
  rw [e]
  exact (measurableSet_setOfPred.2 (meas_ex hS)).compl

theorem meas_off : MeasurableSet {q : C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ) |
    ∀ w : Hs, ∀ t : ℝ, q.1 w ≠ q.2.1 t ∧ q.1 w ≠ q.2.2 t} := by
  have h1 : Continuous fun q : (C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ)) × (Hs × ℝ) => q.1.1 q.2.1 :=
    continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst)
  have h2 : Continuous fun q : (C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ)) × (Hs × ℝ) => q.1.2.1 q.2.2 :=
    continuous_eval.comp (continuous_fst.snd.fst.prodMk continuous_snd.snd)
  have h3 : Continuous fun q : (C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ)) × (Hs × ℝ) => q.1.2.2 q.2.2 :=
    continuous_eval.comp (continuous_fst.snd.snd.prodMk continuous_snd.snd)
  have hS := (isClosed_eq h1 h2).union (isClosed_eq h1 h3)
  have e : {q : C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ) | ∀ w : Hs, ∀ t : ℝ, q.1 w ≠ q.2.1 t ∧ q.1 w ≠ q.2.2 t} =
      {q | ∃ y : Hs × ℝ, (q, y) ∈ {q : (C(Hs, ℂ) × C(ℝ, ℂ) × C(ℝ, ℂ)) × (Hs × ℝ) | q.1.1 q.2.1 = q.1.2.1 q.2.2} ∪
        {q | q.1.1 q.2.1 = q.1.2.2 q.2.2}}ᶜ := by
    ext q
    constructor
    · rintro h ⟨⟨w, t⟩, he | he⟩
      · exact (h w t).1 he
      · exact (h w t).2 he
    · intro h w t
      exact ⟨fun he => h ⟨(w, t), Or.inl he⟩, fun he => h ⟨(w, t), Or.inr he⟩⟩
  rw [e]
  exact (measurableSet_setOfPred.2 (meas_ex hS)).compl

def Graph (e : Exp) (j : Bool) : Set (DirectedPair × Wt × Dt) :=
  {p | Wit p.1 p.2.1 ∧ Data (lineF e j p.2.1) (lineG e j p.2.1) (e.logSeed j) p.2.2}

theorem meas_graph (e : Exp) (j : Bool) : MeasurableSet (Graph e j) := by
  set z := e.logSeed j with hzd
  have hw : Measurable fun p : DirectedPair × Wt × Dt => p.2.1 := measurable_snd.fst
  have hd : Measurable fun p : DirectedPair × Wt × Dt => p.2.2 := measurable_snd.snd
  have hf : Measurable fun p : DirectedPair × Wt × Dt => lineF e j p.2.1 := (meas_lineF e j).comp hw
  have hg : Measurable fun p : DirectedPair × Wt × Dt => lineG e j p.2.1 := (meas_lineG e j).comp hw
  have hF : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.F := hd.fst.fst
  have hc : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c := hd.fst.snd
  have hs0 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.s0 := hd.snd.fst.fst
  have hs1 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.s1 := hd.snd.fst.snd.fst
  have ht0 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.t0 := hd.snd.fst.snd.snd.fst
  have ht1 : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.t1 := hd.snd.fst.snd.snd.snd
  have hτ : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.τ := hd.snd.snd.fst.fst
  have hσ : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.σ := hd.snd.snd.fst.snd
  have hu : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.u := hd.snd.snd.snd
  have hck : ∀ x : ℝ, Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c (kr x) := fun x =>
    (continuous_eval_const (F := C(Kh, Sph)) (kr x)).measurable.comp hc
  have hckp : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.c kp :=
    (continuous_eval_const (F := C(Kh, Sph)) kp).measurable.comp hc
  have hpt : Measurable pt := OnePoint.continuous_coe.measurable
  have hFu : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.F p.2.2.u :=
    (continuous_eval.measurable : Measurable fun q : C(Hs, ℂ) × Hs => q.1 q.2).comp (hF.prodMk hu)
  have m1 : MeasurableSet {p : DirectedPair × Wt × Dt | Wit p.1 p.2.1} := meas_wit measurable_fst hw
  have m2 := meas_up hf (z := fun _ => z) measurable_const
  have m3 := meas_down hg (z := fun _ => z) measurable_const
  have m4 : MeasurableSet {p : DirectedPair × Wt × Dt | DifferentiableOn ℂ (ext0 p.2.2.F) H} :=
    hF isClosed_diff.measurableSet
  have m5 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ w : Hs, p.2.2.c (kh w) = packed (p.2.2.F w)} :=
    (hF.prodMk hc) isClosed_chart.measurableSet
  have m6 : MeasurableSet {p : DirectedPair × Wt × Dt | Injective p.2.2.c} := hc meas_injective
  have m7 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ w : Hs, ∀ t : ℝ,
      p.2.2.F w ≠ lineF e j p.2.1 t ∧ p.2.2.F w ≠ lineG e j p.2.1 t} :=
    (hF.prodMk (hf.prodMk hg)) meas_off
  have m8 : MeasurableSet {p : DirectedPair × Wt × Dt | 0 ≤ p.2.2.s0 ∧ p.2.2.s0 < p.2.2.s1 ∧ p.2.2.s1 ≤ 1} :=
    (measurableSet_le measurable_const hs0).inter ((measurableSet_lt hs0 hs1).inter
      (measurableSet_le hs1 measurable_const))
  have m9 : MeasurableSet {p : DirectedPair × Wt × Dt | 0 ≤ p.2.2.t0 ∧ p.2.2.t0 < p.2.2.t1 ∧ p.2.2.t1 ≤ 1} :=
    (measurableSet_le measurable_const ht0).inter ((measurableSet_lt ht0 ht1).inter
      (measurableSet_le ht1 measurable_const))
  have m10 : MeasurableSet {p : DirectedPair × Wt × Dt |
      p.2.2.c (kr 0) = pt (lineArc (lineF e j p.2.1) p.2.2.s0) ∧
      p.2.2.c (kr 0) = pt (lineArc (lineG e j p.2.1) p.2.2.t0)} :=
    (meas_eqS (hck 0) (hpt.comp (meas_lineArc hf hs0))).inter (meas_eqS (hck 0) (hpt.comp (meas_lineArc hg ht0)))
  have m11 : MeasurableSet {p : DirectedPair × Wt × Dt |
      p.2.2.c kp = pt (lineArc (lineF e j p.2.1) p.2.2.s1) ∧
      p.2.2.c kp = pt (lineArc (lineG e j p.2.1) p.2.2.t1)} :=
    (meas_eqS hckp (hpt.comp (meas_lineArc hf hs1))).inter (meas_eqS hckp (hpt.comp (meas_lineArc hg ht1)))
  have m12 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ q : ℚ, 0 < q →
      p.2.2.τ q ∈ Icc p.2.2.s0 p.2.2.s1 ∧ p.2.2.c (kr q) = pt (lineArc (lineF e j p.2.1) (p.2.2.τ q))} := by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : 0 < q
    · simp only [hq, forall_const]
      have hτq : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.τ q := (measurable_pi_apply q).comp hτ
      exact ((measurableSet_le hs0 hτq).inter (measurableSet_le hτq hs1)).inter
        (meas_eqS (hck q) (hpt.comp (meas_lineArc hf hτq)))
    · simp [hq]
  have m13 : MeasurableSet {p : DirectedPair × Wt × Dt | ∀ q : ℚ, q < 0 →
      p.2.2.σ q ∈ Icc p.2.2.t0 p.2.2.t1 ∧ p.2.2.c (kr q) = pt (lineArc (lineG e j p.2.1) (p.2.2.σ q))} := by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq : q < 0
    · simp only [hq, forall_const]
      have hσq : Measurable fun p : DirectedPair × Wt × Dt => p.2.2.σ q := (measurable_pi_apply q).comp hσ
      exact ((measurableSet_le ht0 hσq).inter (measurableSet_le hσq ht1)).inter
        (meas_eqS (hck q) (hpt.comp (meas_lineArc hg hσq)))
    · simp [hq]
  have m14 : MeasurableSet {p : DirectedPair × Wt × Dt | p.2.2.u.1.im = 1 ∧ p.2.2.F p.2.2.u = z} :=
    (measurableSet_eq_fun (Complex.measurable_im.comp (measurable_subtype_coe.comp hu)) measurable_const).inter
      (measurableSet_eq_fun hFu measurable_const)
  have key : Graph e j = {p : DirectedPair × Wt × Dt | Wit p.1 p.2.1} ∩
      ({p | ProperLine (lineF e j p.2.1) ∧ z ∈ upSet (lineF e j p.2.1)} ∩
      ({p | ProperLine (lineG e j p.2.1) ∧ z ∈ downSet (lineG e j p.2.1)} ∩
      ({p | DifferentiableOn ℂ (ext0 p.2.2.F) H} ∩
      ({p | ∀ w : Hs, p.2.2.c (kh w) = packed (p.2.2.F w)} ∩
      ({p | Injective p.2.2.c} ∩
      ({p | ∀ w : Hs, ∀ t : ℝ, p.2.2.F w ≠ lineF e j p.2.1 t ∧ p.2.2.F w ≠ lineG e j p.2.1 t} ∩
      ({p | 0 ≤ p.2.2.s0 ∧ p.2.2.s0 < p.2.2.s1 ∧ p.2.2.s1 ≤ 1} ∩
      ({p | 0 ≤ p.2.2.t0 ∧ p.2.2.t0 < p.2.2.t1 ∧ p.2.2.t1 ≤ 1} ∩
      ({p | p.2.2.c (kr 0) = pt (lineArc (lineF e j p.2.1) p.2.2.s0) ∧
          p.2.2.c (kr 0) = pt (lineArc (lineG e j p.2.1) p.2.2.t0)} ∩
      ({p | p.2.2.c kp = pt (lineArc (lineF e j p.2.1) p.2.2.s1) ∧
          p.2.2.c kp = pt (lineArc (lineG e j p.2.1) p.2.2.t1)} ∩
      ({p | ∀ q : ℚ, 0 < q → p.2.2.τ q ∈ Icc p.2.2.s0 p.2.2.s1 ∧
          p.2.2.c (kr q) = pt (lineArc (lineF e j p.2.1) (p.2.2.τ q))} ∩
      ({p | ∀ q : ℚ, q < 0 → p.2.2.σ q ∈ Icc p.2.2.t0 p.2.2.t1 ∧
          p.2.2.c (kr q) = pt (lineArc (lineG e j p.2.1) (p.2.2.σ q))} ∩
      {p | p.2.2.u.1.im = 1 ∧ p.2.2.F p.2.2.u = z})))))))))))) := by
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have hcl := core_line h1 e j
      exact ⟨h1, ⟨hcl.lf, h2.up⟩, ⟨hcl.lg, h2.down⟩, h2.diff, h2.chart, h2.inj, h2.off, h2.s, h2.t, h2.e0,
        h2.e1, h2.right, h2.left, h2.seed⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      exact ⟨h1, ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h2.2, h3.2⟩⟩
  rw [key]
  exact m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter (m7.inter (m8.inter (m9.inter
    (m10.inter (m11.inter (m12.inter (m13.inter m14))))))))))))

/-! ### The theorem -/

/-- **Node 78.1, the seed part.** -/
theorem seedMeasurable (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (e : Exp)
    (j : Bool) : SeedMeasurable P e j := by
  have : IsProbabilityMeasure P := hP.1
  set S : Set DirectedPair := {x | ∃ l, lensProp e x j l} with hS
  have key : S =ᵐ[P] Prod.fst '' Graph e j := by
    filter_upwards [ae_good p P hP] with x hx
    obtain ⟨w, hw, -⟩ := wit_of_good hx
    apply propext
    constructor
    · intro h
      obtain ⟨d, hd⟩ := (exists_lens_iff hw e j).1 h
      exact ⟨(x, w, d), ⟨hw, hd⟩, rfl⟩
    · rintro ⟨⟨y, w', d⟩, ⟨hw', hd⟩, rfl⟩
      exact (exists_lens_iff hw' e j).2 ⟨d, hd⟩
  have h1 : NullMeasurableSet S P :=
    (InteractingSLE.analyticSet_nullMeasurableSet
      ((meas_graph e j).analyticSet_image measurable_fst) P).congr key.symm
  refine ⟨h1, ?_, Eventually.of_forall fun x h => ?_⟩
  · refine NullMeasurable.aemeasurable fun U hU => ?_
    have hu : Measurable fun q : DirectedPair × Wt × Dt => q.2.2.u.1 :=
      measurable_subtype_coe.comp measurable_snd.snd.snd.snd.snd
    have hB := ((meas_graph e j).inter (hu hU)).analyticSet_image (measurable_fst (α := DirectedPair) (β := Wt × Dt))
    have e2 : ((fun x => chartSeed e x j) ⁻¹' U ∩ S : Set DirectedPair) =ᵐ[P]
        Prod.fst '' (Graph e j ∩ (fun q : DirectedPair × Wt × Dt => q.2.2.u.1) ⁻¹' U) := by
      filter_upwards [ae_good p P hP] with x hx
      obtain ⟨w, hw, -⟩ := wit_of_good hx
      apply propext
      constructor
      · rintro ⟨hU', h⟩
        obtain ⟨d, hd⟩ := (exists_lens_iff hw e j).1 h
        refine ⟨(x, w, d), ⟨⟨hw, hd⟩, ?_⟩, rfl⟩
        show d.u.1 ∈ U
        rw [← chartSeed_eq hw hd]; exact hU'
      · rintro ⟨⟨y, w', d⟩, ⟨⟨hw', hd⟩, hmem⟩, rfl⟩
        refine ⟨?_, (exists_lens_iff hw' e j).2 ⟨d, hd⟩⟩
        show chartSeed e y j ∈ U
        rw [chartSeed_eq hw' hd]; exact hmem
    have h3 : NullMeasurableSet ((fun x => chartSeed e x j) ⁻¹' U ∩ S) P :=
      (InteractingSLE.analyticSet_nullMeasurableSet hB P).congr e2.symm
    obtain ⟨T, -, hTm, hTe⟩ := h3.exists_measurable_superset_ae_eq
    refine hTm.nullMeasurableSet.congr ?_
    refine (ae_restrict_iff'₀ h1).2 ?_
    filter_upwards [hTe] with x hx hxS
    have h4 : (x ∈ T) = (x ∈ (fun x => chartSeed e x j) ⁻¹' U ∩ S) := hx
    apply propext
    show x ∈ T ↔ x ∈ (fun x => chartSeed e x j) ⁻¹' U
    rw [h4]
    exact and_iff_left hxS
  · have hL : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
    obtain ⟨-, ⟨u, hu, -, hz⟩, -⟩ := hL
    exact (Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = e.logSeed j) ⟨u, hu, hz⟩).1

end IGBlueprint.SeedM
end

section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace IGBlueprint.E3

/-- `LensMeas`. -/
theorem lens_meas (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (e : Exp) (j : Bool) :
    NullMeasurableSet {x : DirectedPair | ∃ l, lensProp e x j l} P :=
  (IGBlueprint.SeedM.seedMeasurable p P hP e j).1

/-- `KernelExists`, that is `aux_kernel`. -/
theorem kernel_exists (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P) (e : Exp) :
    ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
      ∀ᵐ x ∂ P, κ x = (auxLaw p e x false).prod (auxLaw p e x true) :=
  aux_kernel_of_seed p P hp e fun j => IGBlueprint.SeedM.seedMeasurable p P hP e j

/-- `source_exists`. -/
theorem source_exists_all (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (hJ : J = P) (e : Exp) : Nonempty (Source p J e) :=
  source_exists_of_seed p P J hp hP hJ e fun j => IGBlueprint.SeedM.seedMeasurable p P hP e j

end IGBlueprint.E3
end


#print axioms IGBlueprint.E3.lens_meas
#print axioms IGBlueprint.E3.kernel_exists
#print axioms IGBlueprint.E3.source_exists_all
