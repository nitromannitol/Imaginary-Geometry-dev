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
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.SphereTopology
import Mathlib.Geometry.Manifold.Instances.Sphere
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N23_1Capacity
import IGBlueprint.Lib.N27_5ExitIdent
import IGBlueprint.Lib.N79_GrownArms
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N26_1FinPast
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N27_4_DiskAtlas

section
/-! `experiments` of node 78.1 (lem:annobserver, IG.tex 35486-35720), parts E3-E6: the auxiliaries, the trial map, the open
statements and, without further gaps, `ExperimentsEndWell` (`Root81_2.lean`, ebb5942ff60c). us over BlockQ2
(`BlockQ2.lean`, 9d92dccf5652).

Auxiliaries. Given both paths, the complement is a chain of lenses between neighbouring lines of the two colours. In the chart
`H` of a lens the residual field is the field with two constant boundary values, and the auxiliary of a colour is the flow ray
of that field from the seed, at the angle of its own colour (`RaySample`, `maximal`). Nothing is chosen path by path. They are
sampled independently given the paths, which is the law of two rays of the one residual field only because `Base` asks the two
lens types to differ (two distinct components). With both seeds in one lens the product would be false: the field on two
disjoint disks is correlated. E6 loses nothing, both lens types touch the region of 0.

Trial. `trialMap` is a definition: the observation joins each auxiliary to the tail of its path; the cut is at the first
capacity `-k` whose stub lies in the region and whose modulus exceeds `D`; a failed trial has modulus 0. E4 says that every
such stub inside the region is good, so the capacity chosen is read from the stub and the observation alone (a stopping cut of
the prefix with the observation held, IG.tex 35522; no look into the future of the paths). So the full law, the success bit,
deeper cuts and `EndsBeforePole` are consequences (proved below), not pieces.

E1 and E2. The assembly uses of them only the block Q words for a cut: `marked`, `separated`, `stubMark`, `crossing`,
`logCrossing` and the append identity (`cutProp`, `crossProp`). They are the tools for `Observed.cuts`. The crossing pieces
may touch the stub and each other (lem:singlestub: the CLOSED exterior; `AnnularCut.ordered` asks B in `closure I.strip`):
they do for small `d` (the second line bounces off the first) and for 8/3 < kappa < 4 (a line returns to its own stub). So no
statement here asks a crossing to avoid the stub or the other crossing.

Open pieces and suppliers.
* `geometry_ae`, `retained_measurable`: 77.2 (on main) and `OrderedResampling`. us (`PairRoot).
* `ends_ae`: from `SingleTips`, `geometry_ae` and Lib/N78_Ends (proof of us, `EndsAe-s1.lean; not imported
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
  `Observed.cuts`: us E1 (Lib/N78_StubHull) gives the cut, us E2 (Lib/N78_CrossPath.crossing_of_lifts) the crossing from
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
    (line e x γ j).run '' e.arc j ⊆ frontier U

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

/-! ### The trial -/

def goodTrial (e : Exp) (δ : Decor) (I : AnnularCut) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) :
    OuterTrial :=
  ⟨obs e δ x γ, I, (auxTrial e x γ false, auxTrial e x γ true), Classical.epsilon (crossProp I x), x,
    δ.field (I, x, v), true⟩

def badTrial (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) : OuterTrial :=
  ⟨obs e δ x γ, ⟨obs e δ x γ, default, 0, 0, 0, 0⟩, (aux e x γ false, aux e x γ true), default, x,
    Classical.ofNonempty, false⟩

def Succeeds (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) : Prop :=
  Base e x γ ∧ ∃ k, DeepCut u D (obs e δ x γ) x k

def trialMap (e : Exp) (δ : Decor) (u D : ℝ) (x : DirectedPair) (γ : Ray × Ray) (v : ℝ) : OuterTrial :=
  if h : Succeeds e δ u D x γ then
    goodTrial e δ (cut (obs e δ x γ) x (u - ((Nat.find h.2 : ℕ) : ℝ))) x γ v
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
    μ {ω | X ω ∈ B ∧ Γ ω ∈ C} = ∫⁻ x in B, ((auxLaw p e x false).prod (auxLaw p e x true)) C ∂J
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
      μ {ω | X ω ∈ B ∧ Γ ω ∈ C} = ∫⁻ x in B, ((auxLaw p e x false).prod (auxLaw p e x true)) C ∂J) :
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
  ∀ᵐ x ∂P, ∀ r : ℚ, singleTip x.1 (u + r) ∧ singleTip (invertedReverse x.1) (u + r)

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
        ∀ᵐ z ∂J.map F, ∃ n, 0 < L n z {x | x.test = true}

/-! ### Open pieces -/

theorem geometry_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1) := by
  sorry

/-- For levels `u + s, u + t ≤ -2` the two retained stubs are in order and end in single tips, almost surely:
`singleTip` from `SingleTips` and `capTime (u + s) < outerTime (u + t)` by the Koebe bounds (the prefix is in
`|z| ≤ 4e^(u+s)`, the end in `|z| ≥ e^(-(u+t))/4`). So the restriction of `P` to `singleEnds` is `P`, and every piece
below takes `J = P`. For larger levels the event is a condition on the crossing and the pieces would be false. Writer:
us. -/
theorem ends_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good) (hP : OrderedResampling p P)
    (u : ℝ) (hu : SingleTips P u) (s t : ℚ) (hs : u + s ≤ -2) (ht : u + t ≤ -2) :
    ∀ᵐ x ∂P, singleEnds x.1 (u + s) (u + t) := by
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
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω)
  /-- The cuts. On `Base` every stub inside the region gives a good cut (E1, E2, lem:singlestub and the receivers), and
  there are such cuts of every depth. -/
  cuts : ∀ (J : Measure DirectedPair), (J = P) → ∀ (e : Exp) (S : Source p J e),
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) →
      (∀ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region →
        CutGood (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))) ∧
      ∀ D : ℝ, ∃ k : ℕ, stubHull (orderedPrefix (S.X ω).1 (u - (k : ℝ))) ⊆ (obs e δ (S.X ω) (S.Γ ω)).region ∧
        D < (cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) (u - (k : ℝ))).modulus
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
  set k := Nat.find h.2 with hk
  have hT : trialMap e δ u D x γ v = goodTrial e δ (cut (obs e δ x γ) x (u - (k : ℝ))) x γ v := by
    unfold trialMap; rw [dif_pos h]
  obtain ⟨-, ⟨hs, hfin, hex, hon, hne⟩, hD⟩ := Nat.find_spec h.2
  rw [← hk] at *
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
        ∃ k, DeepCut u D (obs (en n) δ ((S n).X ω) ((S n).Γ ω)) ((S n).X ω) k := by
      intro hbase
      obtain ⟨hall, hdep⟩ := hcut hbase
      obtain ⟨k, hk, hkD⟩ := hdep D
      exact ⟨k, hk, hall k hk, hkD⟩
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
        ∀ᵐ z ∂J.map F, ∃ n, ∃ L : (Curve × Curve × ℤ) → Measure OuterTrial,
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
  have key : ∀ n, ∀ᵐ z ∂J.map F, L n z {x | x.test = true} ≤ L n z {x | x.success} := by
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
/-! `base_measurable` of node 78.1 (E6b) from five named parts.

`Base` uses the lens charts, the chart seeds and the two flow rays only through (i) the two auxiliary curves
`aux e x γ j`, and (ii) three statements about the choices: the lifts are ordered (`OrderedMeas`), the lens and the chart
seed exist (`ChartsMeas`), the ray lands on its line (`LandingMeas`). Everything else is a statement `Geo` about the two
paths and two curves, with no probability and no choice of a lens (`GeoUniversal`). The fifth part is that the auxiliary
curves are a.e. measurable (`AuxMeas`). Nothing of the five parts is proved here.

`W78b.E3Words` is the text of PiecesE3 7f04c8bb7167 (only the import line differs).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### `Base` with the two auxiliaries as free curves -/

def arriveG (x : DirectedPair) (c : Bool → Curve) (j : Bool) : ℝ := (pr x j).firstTime {(c j).finish}

def lineG (x : DirectedPair) (c : Bool → Curve) (j : Bool) : Curve :=
  (c j).join ((pr x j).part (arriveG x c j) 1)

/-- The clauses of `Base` which concern only the two paths and the two auxiliary curves. -/
def Geo (e : Exp) (x : DirectedPair) (c : Bool → Curve) : Prop :=
  let U := connectedComponentIn (((lineG x c false).trace ∪ (lineG x c true).trace)ᶜ) (pt 0)
  x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧
  e.side false ≠ e.side true ∧
  Disjoint (c false).trace (c true).trace ∧
  Disjoint (points (win (Metric.ball (e.seed false) (e.radius false))))
    (points (win (Metric.ball (e.seed true) (e.radius true)))) ∧
  ∀ j : Bool,
    simpleEnd (c j) ∧ (c j).start = pt (e.seed j) ∧
    (c j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j))) ∧
    e.seed j ∈ points (win (Metric.ball (e.seed j) (e.radius j))) ∧
    (c j).finish ∈ (pr x j).trace ∧
    Disjoint ((c j).trace \ {(c j).finish}) (x.1.trace ∪ x.2.trace) ∧
    (lineG x c j).finish = pole ∧ (lineG x c j).times pole = {1} ∧
    (pr x j).run '' Ico 0 (arriveG x c j) ⊆ U ∧
    (c j).finish ∈ (lineG x c j).run '' e.arc j ∧
    (∀ τ ∈ unitInterval, (pr x j).run τ ∈ (lineG x c j).run '' e.arc j → ∀ i : Bool,
      ((pr x j).part τ 1).trace ∩ (c i).trace ⊆ {(c i).finish}) ∧
    Icc ((e.2.2.2.2 j).1 : ℝ) ((e.2.2.2.2 j).2 : ℝ) ⊆ Ioo 0 1 ∧
    Disjoint ((lineG x c j).run '' e.arc j) (lineG x c (!j)).trace ∧
    (∀ τ ∈ e.arc j, (lineG x c j).times ((lineG x c j).run τ) = {τ}) ∧
    (lineG x c j).run '' e.arc j ⊆ frontier U

def ChartOK (e : Exp) (x : DirectedPair) (j : Bool) : Prop :=
  (∃ l, lensProp e x j l) ∧ ∃ u ∈ H, (lensOf e x j).liftMap u = e.logSeed j

def Landed (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool) : Prop :=
  ∃ y, landsAt e x j (rayOf γ j) y ∧ (aux e x γ j).finish = pt ((lensOf e x j).project (y : ℂ))

theorem base_iff (e : Exp) (x : DirectedPair) (γ : Ray × Ray) :
    Base e x γ ↔ orderedLifts (liftA x) (liftB x) x ∧ (∀ j, ChartOK e x j) ∧ (∀ j, Landed e x γ j) ∧
      Geo e x (aux e x γ) := by
  constructor
  · rintro ⟨h1, h2, ho, h3, h4, h5, h⟩
    refine ⟨ho, fun j => ⟨(h j).1, (h j).2.1⟩, fun j => (h j).2.2.1, h1, h2, h3, h4, h5, fun j => ?_⟩
    exact (h j).2.2.2
  · rintro ⟨ho, hc, hl, h1, h2, h3, h4, h5, h⟩
    exact ⟨h1, h2, ho, h3, h4, h5, fun j => ⟨(hc j).1, (hc j).2, hl j, h j⟩⟩

/-! ### The five parts

Each is stated under the hypotheses of `base_measurable`. -/

/-- The hypotheses of `base_measurable`, for one experiment and one kernel. -/
structure Setting (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)) : Prop where
  good : p.good
  resampling : OrderedResampling p P
  markov : IsMarkovKernel κ
  law : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)

/-- The chosen lifts of the two paths are ordered on a null-measurable set. (They are ordered a.s.) -/
def OrderedMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ →
  NullMeasurableSet {x : DirectedPair | orderedLifts (liftA x) (liftB x) x} P

/-- The lens at the seed and the chart seed exist on a null-measurable set. -/
def ChartsMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  NullMeasurableSet {x : DirectedPair | ChartOK e x j} P

/-- The auxiliary curve is a measurable function of the paths and the two rays, a.e. -/
def AuxMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2 j) (P ⊗ₘ κ)

/-- The ray lands on its line, at the end of the auxiliary, on a null-measurable set. -/
def LandingMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Landed e q.1 q.2 j} (P ⊗ₘ κ)

/-- The geometric clauses define a universally measurable set of two paths and two curves. -/
def GeoUniversal : Prop := ∀ (e : Exp) (ν : Measure (DirectedPair × (Bool → Curve))) [IsFiniteMeasure ν],
  NullMeasurableSet {w : DirectedPair × (Bool → Curve) | Geo e w.1 w.2} ν

/-! ### The root -/

theorem base_measurable_of_parts (hO : OrderedMeas) (hC : ChartsMeas) (hA : AuxMeas) (hL : LandingMeas)
    (hG : GeoUniversal) (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (κ : Kernel DirectedPair (Ray × Ray))
    [IsMarkovKernel κ] (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (P ⊗ₘ κ) := by
  have s : Setting p P e κ := ⟨hp, hP, inferInstance, hκ⟩
  have : IsProbabilityMeasure P := hP.1
  have hfst : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair)
      (P ⊗ₘ κ) P :=
    ⟨measurable_fst, by
      show ((P ⊗ₘ κ).fst).AbsolutelyContinuous P
      rw [Measure.fst_compProd]⟩
  have h1 := (hO p P e κ s).preimage hfst
  have h2 : NullMeasurableSet (⋂ j : Bool, {q : DirectedPair × (Ray × Ray) | ChartOK e q.1 j}) (P ⊗ₘ κ) :=
    NullMeasurableSet.iInter fun j => (hC p P e κ s j).preimage hfst
  have h3 : NullMeasurableSet (⋂ j : Bool, {q : DirectedPair × (Ray × Ray) | Landed e q.1 q.2 j}) (P ⊗ₘ κ) :=
    NullMeasurableSet.iInter fun j => hL p P e κ s j
  have h4 : NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Geo e q.1 (aux e q.1 q.2)} (P ⊗ₘ κ) := by
    set Φ : DirectedPair × (Ray × Ray) → DirectedPair × (Bool → Curve) :=
      fun q => (q.1, aux e q.1 q.2) with hΦdef
    have hΦ : AEMeasurable Φ (P ⊗ₘ κ) :=
      measurable_fst.aemeasurable.prodMk (aemeasurable_pi_iff.2 (hA p P e κ s))
    have hq : Measure.QuasiMeasurePreserving (hΦ.mk Φ) (P ⊗ₘ κ) ((P ⊗ₘ κ).map Φ) :=
      ⟨hΦ.measurable_mk, by rw [← Measure.map_congr hΦ.ae_eq_mk]⟩
    have h := (hG e ((P ⊗ₘ κ).map Φ)).preimage hq
    refine h.congr ?_
    filter_upwards [hΦ.ae_eq_mk] with q hq'
    show (Geo e (hΦ.mk Φ q).1 (hΦ.mk Φ q).2) = (Geo e q.1 (aux e q.1 q.2))
    rw [← hq']
  have e1 : {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} =
      Prod.fst ⁻¹' {x : DirectedPair | orderedLifts (liftA x) (liftB x) x} ∩
      ((⋂ j : Bool, {q : DirectedPair × (Ray × Ray) | ChartOK e q.1 j}) ∩
      ((⋂ j : Bool, {q : DirectedPair × (Ray × Ray) | Landed e q.1 q.2 j}) ∩
      {q : DirectedPair × (Ray × Ray) | Geo e q.1 (aux e q.1 q.2)})) := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    exact base_iff e q.1 q.2
  rw [e1]
  exact h1.inter (h2.inter (h3.inter h4))

/-! ### Two of the parts from their suppliers -/

/-- The held lifts are ordered, almost surely under the joint law (`ordered_ae`, proved over the data modules). -/
def OrderedAe : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ᵐ x ∂P, orderedLifts (liftA x) (liftB x) x

/-- The first clause of `SeedMeasurable`: the set where the lens of the seed exists is null measurable. -/
def LensMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ (e : Exp) (j : Bool), NullMeasurableSet {x : DirectedPair | ∃ l, lensProp e x j l} P

theorem orderedMeas_of (h : OrderedAe) : OrderedMeas := by
  intro p P e κ s
  refine MeasurableSet.univ.nullMeasurableSet.congr ?_
  filter_upwards [h p P s.good s.resampling] with x hx
  exact propext ⟨fun _ => hx, fun _ => mem_univ _⟩

theorem chartOK_iff (e : Exp) (x : DirectedPair) (j : Bool) : ChartOK e x j ↔ ∃ l, lensProp e x j l := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
  obtain ⟨-, ⟨u, hu, -, he⟩, -⟩ := hl
  exact ⟨u, hu, he⟩

theorem chartsMeas_of (h : LensMeas) : ChartsMeas := by
  intro p P e κ s j
  have e1 : {x : DirectedPair | ChartOK e x j} = {x | ∃ l, lensProp e x j l} :=
    Set.ext fun x => chartOK_iff e x j
  rw [e1]
  exact h p P s.good s.resampling e j


end IGBlueprint.E3
end

section
/-! The fifth part of the root of `base_measurable`: the geometric clauses of `Base` define a universally
measurable set of two paths and two curves (`geoUniversal`). One lemma for each clause. Each clause is a countable
combination of Borel sets, projections of Borel sets and complements of those. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib

namespace IGBlueprint.E3

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

local instance sphBorel_base : BorelSpace Sph := ⟨rfl⟩

local instance sphLocPath_base : LocallyPathConnectedSpace Sph := by
  have hfin : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    simp [Complex.finrank_real_complex]
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq hfin
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact e.isOpenEmbedding.locallyPathConnectedSpace

/-! ### Universally measurable sets -/

def UM {α : Type} [MeasurableSpace α] (S : Set α) : Prop :=
  ∀ (ν : Measure α) [IsFiniteMeasure ν], NullMeasurableSet S ν

section UMLemmas

variable {α : Type} [MeasurableSpace α] {S T : Set α}

theorem UM.of (h : MeasurableSet S) : UM S := fun _ _ => h.nullMeasurableSet
theorem UM.compl (h : UM S) : UM Sᶜ := fun ν _ => (h ν).compl
theorem UM.inter (h : UM S) (h' : UM T) : UM (S ∩ T) := fun ν _ => (h ν).inter (h' ν)
theorem UM.union (h : UM S) (h' : UM T) : UM (S ∪ T) := fun ν _ => (h ν).union (h' ν)
theorem UM.iInter {ι : Type} [Countable ι] {S : ι → Set α} (h : ∀ i, UM (S i)) : UM (⋂ i, S i) :=
  fun ν _ => NullMeasurableSet.iInter fun i => h i ν

theorem UM.and {P Q : α → Prop} (h : UM {a | P a}) (h' : UM {a | Q a}) : UM {a | P a ∧ Q a} := h.inter h'
theorem UM.or {P Q : α → Prop} (h : UM {a | P a}) (h' : UM {a | Q a}) : UM {a | P a ∨ Q a} := h.union h'
theorem UM.all {ι : Type} [Countable ι] {P : ι → α → Prop} (h : ∀ i, UM {a | P i a}) : UM {a | ∀ i, P i a} := by
  rw [ofPred_forall]; exact UM.iInter h
theorem UM.const (P : Prop) : UM {_a : α | P} := UM.of (MeasurableSet.const P)
theorem UM.congr {P Q : α → Prop} (h : UM {a | P a}) (e : ∀ a, Q a ↔ P a) : UM {a | Q a} := by
  rwa [show {a | Q a} = {a | P a} from Set.ext e]

/-- A projection of a Borel set. -/
theorem um_ex [StandardBorelSpace α] {β : Type} [MeasurableSpace β] [StandardBorelSpace β] {B : α → β → Prop}
    (hB : MeasurableSet {q : α × β | B q.1 q.2}) : UM {a | ∃ b, B a b} := by
  letI := upgradeStandardBorel α
  letI := upgradeStandardBorel β
  intro ν _
  have e : {a | ∃ b, B a b} = Prod.fst '' {q : α × β | B q.1 q.2} := by
    ext a
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨(a, b), hb, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
  rw [e]
  exact N36_3.nullMeasurableSet_of_analytic ν (hB.analyticSet.image_of_continuous continuous_fst)

theorem um_nex [StandardBorelSpace α] {β : Type} [MeasurableSpace β] [StandardBorelSpace β] {B : α → β → Prop}
    (hB : MeasurableSet {q : α × β | B q.1 q.2}) : UM {a | ¬∃ b, B a b} :=
  (um_ex hB).compl

end UMLemmas

/-! ### Measurable readings -/

theorem meas_run : Measurable fun q : Curve × ℝ => q.1.run q.2 := by
  have h : StronglyMeasurable (Function.uncurry fun (t : ℝ) (c : Curve) => c.run t) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun c => N17_2Window.continuous_run c) (fun t => (N1_1.measurable_run t).stronglyMeasurable)
  exact h.measurable.comp measurable_swap

abbrev Pairs := DirectedPair × (Bool → Curve)

section Readings

variable {α : Type} [MeasurableSpace α] {w : α → Pairs} {t s : α → ℝ}

theorem m_run {c : α → Curve} (hc : Measurable c) (ht : Measurable t) : Measurable fun a => (c a).run (t a) :=
  meas_run.comp (hc.prodMk ht)

theorem m_pr (hw : Measurable w) (j : Bool) : Measurable fun a => pr (w a).1 j := by
  unfold pr
  cases j
  · exact (measurable_fst.comp (measurable_fst.comp hw))
  · exact (measurable_snd.comp (measurable_fst.comp hw))

theorem m_aux (hw : Measurable w) (j : Bool) : Measurable fun a => (w a).2 j :=
  (measurable_pi_apply j).comp (measurable_snd.comp hw)

theorem m_arr (hw : Measurable w) (j : Bool) : Measurable fun a => arriveG (w a).1 (w a).2 j := by
  have h1 : Measurable fun a => ((w a).2 j).run (1 : ℝ) :=
    m_run (t := fun _ => (1 : ℝ)) (m_aux hw j) measurable_const
  have h2 : Measurable fun a => ((w a).2 j).finish := by
    unfold Curve.finish
    exact h1
  have h3 : Measurable fun a => (pr (w a).1 j, ((w a).2 j).finish) := (m_pr hw j).prodMk h2
  exact Measurable.comp (g := fun z : Curve × Sph => z.1.firstTime {z.2})
    (f := fun a => (pr (w a).1 j, ((w a).2 j).finish)) N14_1.measurable_firstTime_point h3

theorem m_line (hw : Measurable w) (j : Bool) : Measurable fun a => lineG (w a).1 (w a).2 j :=
  CurveMeas.measurable_join.comp ((m_aux hw j).prodMk
    (CurveMeas.measurable_part.comp ((m_pr hw j).prodMk ((m_arr hw j).prodMk measurable_const))))

theorem m_R (hw : Measurable w) (j : Bool) (ht : Measurable t) :
    Measurable fun a => (pr (w a).1 j).run (t a) := m_run (m_pr hw j) ht
theorem m_C (hw : Measurable w) (j : Bool) (ht : Measurable t) :
    Measurable fun a => ((w a).2 j).run (t a) := m_run (m_aux hw j) ht
theorem m_L (hw : Measurable w) (j : Bool) (ht : Measurable t) :
    Measurable fun a => (lineG (w a).1 (w a).2 j).run (t a) := m_run (m_line hw j) ht
theorem m_part (hw : Measurable w) (j : Bool) (ht : Measurable t) (hs : Measurable s) :
    Measurable fun a => ((pr (w a).1 j).part (t a) 1).run (s a) :=
  m_run (CurveMeas.measurable_part.comp ((m_pr hw j).prodMk (ht.prodMk measurable_const))) hs

end Readings

/-! ### Paths which avoid the two lines -/

/-- Two compact curves which depend measurably on a parameter are disjoint on a Borel set. -/
theorem meas_apart {X Y : Type} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (f g : X → unitInterval → Y)
    (hf : ∀ s, Measurable fun x => f x s) (hg : ∀ s, Measurable fun x => g x s)
    (hfc : ∀ x, Continuous (f x)) (hgc : ∀ x, Continuous (g x)) :
    MeasurableSet {x | ∀ s t, f x s ≠ g x t} := by
  set d := TopologicalSpace.denseSeq unitInterval with hd
  have e : {x | ∀ s t, f x s ≠ g x t} =
      ⋃ n : ℕ, ⋂ a : ℕ, ⋂ b : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ dist (f x (d a)) (g x (d b))} := by
    ext x
    have hc : Continuous fun q : unitInterval × unitInterval => dist (f x q.1) (g x q.2) :=
      ((hfc x).comp continuous_fst).dist ((hgc x).comp continuous_snd)
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set (unitInterval × unitInterval)))
        univ_nonempty hc.continuousOn
      have hpos : 0 < dist (f x q.1) (g x q.2) := dist_pos.2 (h _ _)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, fun a b => hn.le.trans (hq (mem_univ (d a, d b)))⟩
    · rintro ⟨n, hn⟩ s t hst
      have hdense : DenseRange (Prod.map d d) :=
        (TopologicalSpace.denseRange_denseSeq unitInterval).prodMap
          (TopologicalSpace.denseRange_denseSeq unitInterval)
      have hcl : IsClosed {q : unitInterval × unitInterval | 1 / ((n : ℝ) + 1) ≤ dist (f x q.1) (g x q.2)} :=
        isClosed_le continuous_const hc
      have hall : (s, t) ∈ {q : unitInterval × unitInterval | 1 / ((n : ℝ) + 1) ≤ dist (f x q.1) (g x q.2)} := by
        refine hcl.closure_subset_iff.2 ?_ (hdense (s, t))
        rintro _ ⟨⟨a, b⟩, rfl⟩
        exact hn a b
      have : 1 / ((n : ℝ) + 1) ≤ dist (f x s) (g x t) := hall
      rw [hst, dist_self] at this
      exact absurd this (not_le.2 Nat.one_div_pos_of_nat)
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  exact measurableSet_le measurable_const ((hf _).dist (hg _))

/-- `γ` misses the traces of both lines. -/
def Misses (w : Pairs) (γ : RawCurve) : Prop :=
  ∀ i : Bool, ∀ s t : unitInterval, γ s ≠ (lineG w.1 w.2 i).run t

theorem m_misses {α : Type} [MeasurableSpace α] {w : α → Pairs} {γ : α → RawCurve} (hw : Measurable w)
    (hγ : Measurable γ) : MeasurableSet {a | Misses (w a) (γ a)} := by
  have e : {a | Misses (w a) (γ a)} =
      ⋂ i : Bool, {a | ∀ s t : unitInterval, γ a s ≠ (lineG (w a).1 (w a).2 i).run t} := by
    ext a; simp [Misses]
  rw [e]
  refine MeasurableSet.iInter fun i => ?_
  refine meas_apart _ _ (fun s => ?_) (fun t => ?_) (fun a => (γ a).continuous) (fun a => ?_)
  · exact (continuous_eval_const s).measurable.comp hγ
  · exact m_L hw i measurable_const
  · exact (N17_2Window.continuous_run _).comp continuous_subtype_val

theorem m_eval {α : Type} [MeasurableSpace α] {γ : α → RawCurve} (hγ : Measurable γ) (u : unitInterval) :
    Measurable fun a => γ a u := (continuous_eval_const u).measurable.comp hγ

def lines (w : Pairs) : Set Sph := (lineG w.1 w.2 false).trace ∪ (lineG w.1 w.2 true).trace
def room (w : Pairs) : Set Sph := connectedComponentIn (lines w)ᶜ (pt 0)

theorem isOpen_compl_lines (w : Pairs) : IsOpen (lines w)ᶜ :=
  ((N19_2Geo_isCompact _).union (N19_2Geo_isCompact _)).isClosed.isOpen_compl
where N19_2Geo_isCompact (c : Curve) : IsCompact c.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run c)

theorem mem_compl_lines (w : Pairs) (y : Sph) :
    y ∈ (lines w)ᶜ ↔ ∀ i : Bool, ∀ t : unitInterval, y ≠ (lineG w.1 w.2 i).run t := by
  constructor
  · intro h i t e
    apply h
    have : y ∈ (lineG w.1 w.2 i).trace := ⟨t, t.2, e.symm⟩
    cases i
    · exact Or.inl this
    · exact Or.inr this
  · rintro h (⟨t, ht, e⟩ | ⟨t, ht, e⟩)
    · exact h false ⟨t, ht⟩ e.symm
    · exact h true ⟨t, ht⟩ e.symm

theorem mem_room (w : Pairs) (z : Sph) :
    z ∈ room w ↔ ∃ γ : RawCurve, γ 0 = pt 0 ∧ γ 1 = z ∧ Misses w γ := by
  have hm : ∀ γ : RawCurve, Misses w γ ↔ ∀ s, γ s ∈ (lines w)ᶜ := fun γ =>
    ⟨fun h s => (mem_compl_lines w _).2 fun i t => h i s t,
      fun h i s t => (mem_compl_lines w _).1 (h s) i t⟩
  constructor
  · intro hz
    have h0 : pt 0 ∈ (lines w)ᶜ := by
      by_contra h
      rw [room, connectedComponentIn_eq_empty h] at hz
      exact hz
    have hpc : IsPathConnected (room w) :=
      ((isOpen_compl_lines w).connectedComponentIn.isConnected_iff_isPathConnected).1
        (isConnected_connectedComponentIn_iff.2 h0)
    have hj := hpc.joinedIn (pt 0) (mem_connectedComponentIn h0) z hz
    refine ⟨hj.somePath.toContinuousMap, hj.somePath.source, hj.somePath.target, (hm _).2 fun s => ?_⟩
    exact connectedComponentIn_subset _ _ (hj.somePath_mem s)
  · rintro ⟨γ, h0, h1, h⟩
    have hsub : range γ ⊆ room w :=
      (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, h0⟩
        (range_subset_iff.2 ((hm _).1 h))
    exact hsub ⟨1, h1⟩

/-! ### The clauses -/

section Clauses

variable (e : Exp) (j : Bool)

theorem um_proper (f : Pairs → Curve) (hf : Measurable f) : UM {w : Pairs | f w ∈ properCurves} := by
  have h : UM {w : Pairs | ((f w).run 0 = pt 0 ∧ (f w).run 1 = pole) ∧
      ¬∃ t : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ ((f w).run t = pt 0 ∨ (f w).run t = pole)} := by
    refine UM.and (UM.of ?_) (um_nex ?_)
    · exact (measurableSet_eq_fun (m_run hf measurable_const) measurable_const).inter
        (measurableSet_eq_fun (m_run hf measurable_const) measurable_const)
    · exact (measurable_snd measurableSet_Ioo).inter
        ((measurableSet_eq_fun (m_run (hf.comp measurable_fst) measurable_snd) measurable_const).union
        (measurableSet_eq_fun (m_run (hf.comp measurable_fst) measurable_snd) measurable_const))
  refine h.congr fun w => ?_
  simp only [properCurves, mem_ofPred_eq, Curve.start, Curve.finish, Curve.openTrace, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Set.disjoint_left]
  constructor
  · rintro hd ⟨t, ht, h⟩
    exact hd ⟨t, ht, rfl⟩ h
  · rintro hn _ ⟨t, ht, rfl⟩ h
    exact hn ⟨t, ht, h⟩

theorem um_disjoint_aux : UM {w : Pairs | Disjoint (w.2 false).trace (w.2 true).trace} := by
  have h : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ unitInterval ∧ q.2 ∈ unitInterval ∧
      (w.2 false).run q.1 = (w.2 true).run q.2} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (measurableSet_eq_fun (m_C measurable_fst false (measurable_fst.comp measurable_snd))
        (m_C measurable_fst true (measurable_snd.comp measurable_snd))))
  refine h.congr fun w => ?_
  rw [Set.disjoint_left]
  constructor
  · rintro hd ⟨⟨s, t⟩, hs, ht, h⟩
    exact hd ⟨s, hs, rfl⟩ ⟨t, ht, h.symm⟩
  · rintro hn _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    exact hn ⟨(s, t), hs, ht, h.symm⟩

theorem um_simpleFrom (σ : ℝ) : UM {w : Pairs | simpleFrom (w.2 j) σ} := by
  have hinj : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ Icc σ 1 ∧ q.2 ∈ Icc σ 1 ∧
      (w.2 j).run q.1 = (w.2 j).run q.2 ∧ q.1 ≠ q.2} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd) (measurableSet_Icc (a := σ) (b := 1))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := σ) (b := 1))).inter
      ((measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_C measurable_fst j (measurable_snd.comp measurable_snd))).inter
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).compl))
  have hdis : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ Ico 0 σ ∧ q.2 ∈ Icc σ 1 ∧
      (w.2 j).run q.1 = (w.2 j).run q.2} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd) (measurableSet_Ico (a := (0:ℝ)) (b := σ))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := σ) (b := 1))).inter
      (measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_C measurable_fst j (measurable_snd.comp measurable_snd))))
  refine (UM.and (UM.const (σ ∈ Ioo (0:ℝ) 1)) (UM.and hinj hdis)).congr fun w => ?_
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · rintro hs ⟨⟨s, t⟩, h1, h2, h, hne⟩
      exact hne (hs h1 h2 h)
    · intro hn s hs t ht h
      by_contra hne
      exact hn ⟨(s, t), hs, ht, h, hne⟩
  · constructor
    · rintro hd ⟨⟨s, t⟩, h1, h2, h⟩
      exact Set.disjoint_left.1 hd ⟨s, h1, rfl⟩ ⟨t, h2, h.symm⟩
    · intro hn
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
      exact hn ⟨(s, t), hs, ht, h.symm⟩

/-- A simple end can be taken to start at a rational time, so this is a countable union. -/
theorem um_simpleEnd : UM {w : Pairs | simpleEnd (w.2 j)} := by
  have h : UM (⋃ q : ℚ, {w : Pairs | simpleFrom (w.2 j) (q : ℝ)}) := fun ν _ =>
    NullMeasurableSet.iUnion fun q => um_simpleFrom j (q : ℝ) ν
  have e : {w : Pairs | simpleEnd (w.2 j)} = ⋃ q : ℚ, {w : Pairs | simpleFrom (w.2 j) (q : ℝ)} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hσ.1.2
      exact ⟨q, hσ.mono hq1.le hq2⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, hq⟩
  rw [e]
  exact h

theorem um_start : UM {w : Pairs | (w.2 j).start = pt (e.seed j)} :=
  UM.of (measurableSet_eq_fun (m_C measurable_id j measurable_const) measurable_const)

theorem um_openTrace : UM {w : Pairs |
    (w.2 j).openTrace ⊆ onSphere (win (Metric.ball (e.seed j) (e.radius j)))} := by
  have hO : MeasurableSet (onSphere (win (Metric.ball (e.seed j) (e.radius j)))) := by
    refine (OnePoint.isOpenMap_coe _ ?_).measurableSet
    exact (win (Metric.ball (e.seed j) (e.radius j))).isOpen
  have h : UM {w : Pairs | ¬∃ t : ℝ, t ∈ Ioo (0:ℝ) 1 ∧
      (w.2 j).run t ∉ onSphere (win (Metric.ball (e.seed j) (e.radius j)))} :=
    um_nex ((measurable_snd measurableSet_Ioo).inter
      ((m_C measurable_fst j measurable_snd) hO).compl)
  refine h.congr fun w => ?_
  constructor
  · rintro hs ⟨t, ht, h⟩
    exact h (hs ⟨t, ht, rfl⟩)
  · rintro hn _ ⟨t, ht, rfl⟩
    by_contra h
    exact hn ⟨t, ht, h⟩

theorem um_finish : UM {w : Pairs | (w.2 j).finish ∈ (pr w.1 j).trace} := by
  have h : UM {w : Pairs | ∃ t : ℝ, t ∈ unitInterval ∧ (pr w.1 j).run t = (w.2 j).run 1} :=
    um_ex ((measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (measurableSet_eq_fun (m_R measurable_fst j measurable_snd) (m_C measurable_fst j measurable_const)))
  exact h

theorem um_disjoint_paths : UM {w : Pairs |
    Disjoint ((w.2 j).trace \ {(w.2 j).finish}) (w.1.1.trace ∪ w.1.2.trace)} := by
  have m1 : Measurable fun w : Pairs => w.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun w : Pairs => w.1.2 := measurable_snd.comp measurable_fst
  have h : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ unitInterval ∧ q.2 ∈ unitInterval ∧
      (w.2 j).run q.1 ≠ (w.2 j).run 1 ∧
      ((w.2 j).run q.1 = w.1.1.run q.2 ∨ (w.2 j).run q.1 = w.1.2.run q.2)} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_C measurable_fst j measurable_const)).compl.inter
      ((measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_run (m1.comp measurable_fst) (measurable_snd.comp measurable_snd))).union
      (measurableSet_eq_fun (m_C measurable_fst j (measurable_fst.comp measurable_snd))
        (m_run (m2.comp measurable_fst) (measurable_snd.comp measurable_snd))))))
  refine h.congr fun w => ?_
  rw [Set.disjoint_left]
  constructor
  · rintro hd ⟨⟨s, t⟩, hs, ht, hne, h⟩
    refine hd ⟨⟨s, hs, rfl⟩, hne⟩ ?_
    rcases h with h | h
    · exact Or.inl ⟨t, ht, h.symm⟩
    · exact Or.inr ⟨t, ht, h.symm⟩
  · rintro hn _ ⟨⟨s, hs, rfl⟩, hne⟩ (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · exact hn ⟨(s, t), hs, ht, hne, Or.inl h.symm⟩
    · exact hn ⟨(s, t), hs, ht, hne, Or.inr h.symm⟩

theorem um_pole : UM {w : Pairs | (lineG w.1 w.2 j).finish = pole} :=
  UM.of (measurableSet_eq_fun (m_L measurable_id j measurable_const) measurable_const)

theorem um_times_pole : UM {w : Pairs | (lineG w.1 w.2 j).times pole = {1}} := by
  have h : UM {w : Pairs | (lineG w.1 w.2 j).run 1 = pole ∧
      ¬∃ t : ℝ, t ∈ unitInterval ∧ (lineG w.1 w.2 j).run t = pole ∧ t ≠ 1} := by
    refine UM.and (UM.of (measurableSet_eq_fun (m_L measurable_id j measurable_const) measurable_const))
      (um_nex ?_)
    exact (measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun (m_L measurable_fst j measurable_snd) measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const).compl)
  refine h.congr fun w => ?_
  constructor
  · intro hs
    have h1 : (1:ℝ) ∈ (lineG w.1 w.2 j).times pole := by rw [hs]; rfl
    refine ⟨h1.2, ?_⟩
    rintro ⟨t, ht, h, hne⟩
    have : t ∈ (lineG w.1 w.2 j).times pole := ⟨ht, h⟩
    rw [hs] at this
    exact hne this
  · rintro ⟨h1, hn⟩
    refine Subset.antisymm (fun t ht => ?_) (fun t ht => ?_)
    · by_contra hne
      exact hn ⟨t, ht.1, ht.2, hne⟩
    · rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨unitInterval.one_mem, h1⟩

theorem um_before : UM {w : Pairs | (pr w.1 j).run '' Ico 0 (arriveG w.1 w.2 j) ⊆ room w} := by
  have h : UM {w : Pairs | arriveG w.1 w.2 j ≤ 0 ∨
      ((∃ γ : RawCurve, γ 0 = pt 0 ∧ γ 1 = (pr w.1 j).run 0 ∧ Misses w γ) ∧
        ¬∃ q : ℝ × Bool × ℝ, q.1 ∈ Ico 0 (arriveG w.1 w.2 j) ∧ q.2.2 ∈ unitInterval ∧
          (pr w.1 j).run q.1 = (lineG w.1 w.2 q.2.1).run q.2.2)} := by
    refine UM.or (UM.of (measurableSet_le (m_arr measurable_id j) measurable_const)) (UM.and ?_ ?_)
    · exact um_ex ((measurableSet_eq_fun (m_eval measurable_snd 0) measurable_const).inter
        ((measurableSet_eq_fun (m_eval measurable_snd 1) (m_R measurable_fst j measurable_const)).inter
        (m_misses measurable_fst measurable_snd)))
    · refine um_nex ?_
      have key : ∀ i : Bool, MeasurableSet {q : Pairs × (ℝ × Bool × ℝ) |
          (pr q.1.1 j).run q.2.1 = (lineG q.1.1 q.1.2 i).run q.2.2.2} := fun i =>
        measurableSet_eq_fun (m_R measurable_fst j (measurable_fst.comp measurable_snd))
          (m_L measurable_fst i (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      have hb : Measurable fun q : Pairs × (ℝ × Bool × ℝ) => q.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have e3 : {q : Pairs × (ℝ × Bool × ℝ) | (pr q.1.1 j).run q.2.1 = (lineG q.1.1 q.1.2 q.2.2.1).run q.2.2.2} =
          ⋃ i : Bool, ({q | q.2.2.1 = i} ∩ {q | (pr q.1.1 j).run q.2.1 = (lineG q.1.1 q.1.2 i).run q.2.2.2}) := by
        ext q
        simp
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · exact (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
          (measurableSet_lt (measurable_fst.comp measurable_snd) (m_arr measurable_fst j))
      · exact (measurable_snd.comp (measurable_snd.comp measurable_snd))
          (measurableSet_Icc (a := (0:ℝ)) (b := 1))
      · change MeasurableSet {q : Pairs × (ℝ × Bool × ℝ) |
          (pr q.1.1 j).run q.2.1 = (lineG q.1.1 q.1.2 q.2.2.1).run q.2.2.2}
        rw [e3]
        exact MeasurableSet.iUnion fun i => (hb (measurableSet_singleton i)).inter (key i)
  refine h.congr fun w => ?_
  rcases le_or_gt (arriveG w.1 w.2 j) 0 with ha | ha
  · simp [ha, Ico_eq_empty_of_le ha]
  rw [or_iff_right (not_le.2 ha), ← mem_room]
  have h0 : (pr w.1 j).run 0 ∈ (pr w.1 j).run '' Ico 0 (arriveG w.1 w.2 j) := ⟨0, ⟨le_rfl, ha⟩, rfl⟩
  constructor
  · intro hs
    refine ⟨hs h0, ?_⟩
    rintro ⟨⟨t, i, s⟩, ht, hs', h⟩
    have h1 := connectedComponentIn_subset _ _ (hs ⟨t, ht, rfl⟩)
    exact (mem_compl_lines w _).1 h1 i ⟨s, hs'⟩ h
  · rintro ⟨hr, hn⟩
    have hsub : (pr w.1 j).run '' Ico 0 (arriveG w.1 w.2 j) ⊆ (lines w)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      refine (mem_compl_lines w _).2 fun i s h => hn ⟨(t, i, s), ht, s.2, h⟩
    have hpc : IsPreconnected ((pr w.1 j).run '' Ico 0 (arriveG w.1 w.2 j)) :=
      isPreconnected_Ico.image _ (N17_2Window.continuous_run _).continuousOn
    have := hpc.subset_connectedComponentIn h0 hsub
    rwa [← connectedComponentIn_eq hr] at this

theorem um_arc : UM {w : Pairs | (w.2 j).finish ∈ (lineG w.1 w.2 j).run '' e.arc j} := by
  have h : UM {w : Pairs | ∃ t : ℝ, t ∈ e.arc j ∧ (lineG w.1 w.2 j).run t = (w.2 j).run 1} :=
    um_ex ((measurable_snd (measurableSet_Ioo (a := ((e.2.2.2.2 j).1 : ℝ)) (b := ((e.2.2.2.2 j).2 : ℝ)))).inter
      (measurableSet_eq_fun (m_L measurable_fst j measurable_snd) (m_C measurable_fst j measurable_const)))
  exact h

theorem um_after : UM {w : Pairs | ∀ τ ∈ unitInterval,
    (pr w.1 j).run τ ∈ (lineG w.1 w.2 j).run '' e.arc j → ∀ i : Bool,
      ((pr w.1 j).part τ 1).trace ∩ (w.2 i).trace ⊆ {(w.2 i).finish}} := by
  have h : UM {w : Pairs | ∀ i : Bool, ¬∃ q : (ℝ × ℝ) × (ℝ × ℝ), q.1.1 ∈ unitInterval ∧ q.1.2 ∈ e.arc j ∧
      (pr w.1 j).run q.1.1 = (lineG w.1 w.2 j).run q.1.2 ∧ q.2.1 ∈ unitInterval ∧ q.2.2 ∈ unitInterval ∧
      ((pr w.1 j).part q.1.1 1).run q.2.1 = (w.2 i).run q.2.2 ∧ (w.2 i).run q.2.2 ≠ (w.2 i).run 1} := by
    refine UM.all fun i => um_nex ?_
    have a : Measurable fun q : Pairs × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.1.1 :=
      measurable_fst.comp (measurable_fst.comp measurable_snd)
    have b : Measurable fun q : Pairs × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.1.2 :=
      measurable_snd.comp (measurable_fst.comp measurable_snd)
    have c : Measurable fun q : Pairs × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have d : Measurable fun q : Pairs × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact (a (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((b (measurableSet_Ioo (a := ((e.2.2.2.2 j).1 : ℝ)) (b := ((e.2.2.2.2 j).2 : ℝ)))).inter
      ((measurableSet_eq_fun (m_R measurable_fst j a) (m_L measurable_fst j b)).inter
      ((c (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((d (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun (m_part measurable_fst j a c) (m_C measurable_fst i d)).inter
      (measurableSet_eq_fun (m_C measurable_fst i d) (m_C measurable_fst i measurable_const)).compl)))))
  refine h.congr fun w => ?_
  constructor
  · rintro hs i ⟨⟨⟨τ, σ⟩, ⟨s, t⟩⟩, hτ, hσ, h1, hs', ht, h2, h3⟩
    exact h3 (hs τ hτ ⟨σ, hσ, h1.symm⟩ i ⟨⟨s, hs', h2⟩, ⟨t, ht, rfl⟩⟩)
  · rintro hn τ hτ ⟨σ, hσ, h1⟩ i y ⟨⟨s, hs', h2⟩, ⟨t, ht, h3⟩⟩
    by_contra hy
    refine hn i ⟨((τ, σ), (s, t)), hτ, hσ, h1.symm, hs', ht, h2.trans h3.symm, ?_⟩
    rw [h3]
    exact hy

theorem um_off : UM {w : Pairs | Disjoint ((lineG w.1 w.2 j).run '' e.arc j) (lineG w.1 w.2 (!j)).trace} := by
  have h : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ e.arc j ∧ q.2 ∈ unitInterval ∧
      (lineG w.1 w.2 j).run q.1 = (lineG w.1 w.2 (!j)).run q.2} := by
    refine um_nex ?_
    exact ((measurable_fst.comp measurable_snd)
        (measurableSet_Ioo (a := ((e.2.2.2.2 j).1 : ℝ)) (b := ((e.2.2.2.2 j).2 : ℝ)))).inter
      (((measurable_snd.comp measurable_snd) (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (measurableSet_eq_fun (m_L measurable_fst j (measurable_fst.comp measurable_snd))
        (m_L measurable_fst (!j) (measurable_snd.comp measurable_snd))))
  refine h.congr fun w => ?_
  rw [Set.disjoint_left]
  constructor
  · rintro hd ⟨⟨s, t⟩, hs, ht, h⟩
    exact hd ⟨s, hs, rfl⟩ ⟨t, ht, h.symm⟩
  · rintro hn _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    exact hn ⟨(s, t), hs, ht, h.symm⟩

theorem um_once : UM {w : Pairs | ∀ τ ∈ e.arc j,
    (lineG w.1 w.2 j).times ((lineG w.1 w.2 j).run τ) = {τ}} := by
  have h : UM {w : Pairs | ¬∃ q : ℝ × ℝ, q.1 ∈ e.arc j ∧ (q.1 ∉ unitInterval ∨
      (q.2 ∈ unitInterval ∧ (lineG w.1 w.2 j).run q.2 = (lineG w.1 w.2 j).run q.1 ∧ q.2 ≠ q.1))} := by
    refine um_nex ?_
    have a : Measurable fun q : Pairs × (ℝ × ℝ) => q.2.1 := measurable_fst.comp measurable_snd
    have b : Measurable fun q : Pairs × (ℝ × ℝ) => q.2.2 := measurable_snd.comp measurable_snd
    exact (a (measurableSet_Ioo (a := ((e.2.2.2.2 j).1 : ℝ)) (b := ((e.2.2.2.2 j).2 : ℝ)))).inter
      ((a (measurableSet_Icc (a := (0:ℝ)) (b := 1))).compl.union
      ((b (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      ((measurableSet_eq_fun (m_L measurable_fst j b) (m_L measurable_fst j a)).inter
      (measurableSet_eq_fun b a).compl)))
  refine h.congr fun w => ?_
  constructor
  · rintro hs ⟨⟨τ, t⟩, hτ, h⟩
    have hτ' : τ ∈ (lineG w.1 w.2 j).times ((lineG w.1 w.2 j).run τ) := by
      rw [hs τ hτ]; rfl
    rcases h with h | ⟨ht, h, hne⟩
    · exact h hτ'.1
    · have : t ∈ (lineG w.1 w.2 j).times ((lineG w.1 w.2 j).run τ) := ⟨ht, h⟩
      rw [hs τ hτ] at this
      exact hne this
  · intro hn τ hτ
    have hI : τ ∈ unitInterval := by
      by_contra h
      exact hn ⟨(τ, 0), hτ, Or.inl h⟩
    refine Subset.antisymm (fun t ht => ?_) (fun t ht => ?_)
    · by_contra hne
      exact hn ⟨(τ, t), hτ, Or.inr ⟨ht.1, ht.2, hne⟩⟩
    · rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨hI, rfl⟩

theorem um_frontier : UM {w : Pairs | (lineG w.1 w.2 j).run '' e.arc j ⊆ frontier (room w)} := by
  set a : ℝ := ((e.2.2.2.2 j).1 : ℝ) with ha
  set b : ℝ := ((e.2.2.2.2 j).2 : ℝ) with hb
  have h : UM {w : Pairs | (∀ r : ℚ, (r:ℝ) ∈ Ioo a b → ∀ n : ℕ, ∃ γ : RawCurve, γ 0 = pt 0 ∧
        dist ((lineG w.1 w.2 j).run r) (γ 1) < 1 / ((n:ℝ) + 1) ∧ Misses w γ) ∧
      ¬∃ q : ℝ × RawCurve, q.1 ∈ Ioo a b ∧ q.2 0 = pt 0 ∧ q.2 1 = (lineG w.1 w.2 j).run q.1 ∧ Misses w q.2} := by
    refine UM.and (UM.all fun r => ?_) (um_nex ?_)
    · by_cases hr : (r:ℝ) ∈ Ioo a b
      · have : UM {w : Pairs | ∀ n : ℕ, ∃ γ : RawCurve, γ 0 = pt 0 ∧
            dist ((lineG w.1 w.2 j).run r) (γ 1) < 1 / ((n:ℝ) + 1) ∧ Misses w γ} := by
          refine UM.all fun n => um_ex ?_
          exact (measurableSet_eq_fun (m_eval measurable_snd 0) measurable_const).inter
            ((measurableSet_lt ((m_L measurable_fst j measurable_const).dist (m_eval measurable_snd 1))
              measurable_const).inter (m_misses measurable_fst measurable_snd))
        exact this.congr fun w => by simp [hr]
      · exact (UM.const True).congr fun w => by simp [hr]
    · have c : Measurable fun q : Pairs × (ℝ × RawCurve) => q.2.1 := measurable_fst.comp measurable_snd
      have d : Measurable fun q : Pairs × (ℝ × RawCurve) => q.2.2 := measurable_snd.comp measurable_snd
      exact (c (measurableSet_Ioo (a := a) (b := b))).inter
        ((measurableSet_eq_fun (m_eval d 0) measurable_const).inter
        ((measurableSet_eq_fun (m_eval d 1) (m_L measurable_fst j c)).inter (m_misses measurable_fst d)))
  refine h.congr fun w => ?_
  have hopen : IsOpen (room w) := (isOpen_compl_lines w).connectedComponentIn
  have harc : e.arc j = Ioo a b := rfl
  set f := (lineG w.1 w.2 j).run with hf
  have hfc : Continuous f := N17_2Window.continuous_run _
  have hcl : ∀ z, z ∈ closure (room w) ↔
      ∀ n : ℕ, ∃ γ : RawCurve, γ 0 = pt 0 ∧ dist z (γ 1) < 1 / ((n:ℝ) + 1) ∧ Misses w γ := by
    intro z
    rw [Metric.mem_closure_iff]
    constructor
    · intro h n
      obtain ⟨y, hy, hd⟩ := h (1 / ((n:ℝ) + 1)) Nat.one_div_pos_of_nat
      obtain ⟨γ, h0, h1, hm⟩ := (mem_room w y).1 hy
      exact ⟨γ, h0, h1 ▸ hd, hm⟩
    · intro h ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨γ, h0, hd, hm⟩ := h n
      exact ⟨γ 1, (mem_room w _).2 ⟨γ, h0, rfl, hm⟩, hd.trans hn⟩
  rw [harc, hopen.frontier_eq]
  constructor
  · intro hs
    refine ⟨fun r hr => (hcl _).1 (hs ⟨r, hr, rfl⟩).1, ?_⟩
    rintro ⟨⟨t, γ⟩, ht, h0, h1, hm⟩
    exact (hs ⟨t, ht, rfl⟩).2 ((mem_room w _).2 ⟨γ, h0, h1, hm⟩)
  · rintro ⟨h1, h2⟩ _ ⟨t, ht, rfl⟩
    refine ⟨?_, fun hr => ?_⟩
    · have hsub : Ioo a b ∩ range ((↑) : ℚ → ℝ) ⊆ f ⁻¹' closure (room w) := by
        rintro _ ⟨hr, r, rfl⟩
        exact (hcl _).2 (h1 r hr)
      have ht' : t ∈ closure (Ioo a b ∩ range ((↑) : ℚ → ℝ)) :=
        Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo ht
      exact (isClosed_closure.preimage hfc).closure_subset_iff.2 hsub ht'
    · obtain ⟨γ, h0, h3, hm⟩ := (mem_room w _).1 hr
      exact h2 ⟨(t, γ), ht, h0, h3, hm⟩

end Clauses

/-! ### The fifth part -/

theorem geoUniversal : GeoUniversal := by
  intro e
  have m1 : Measurable fun w : Pairs => w.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun w : Pairs => w.1.2 := measurable_snd.comp measurable_fst
  show UM {w : Pairs | Geo e w.1 w.2}
  refine UM.and (um_proper _ m1) (UM.and (um_proper _ m2) (UM.and (UM.const _) (UM.and um_disjoint_aux
    (UM.and (UM.const _) (UM.all fun j => ?_)))))
  exact UM.and (um_simpleEnd j) (UM.and (um_start e j) (UM.and (um_openTrace e j) (UM.and (UM.const _)
    (UM.and (um_finish j) (UM.and (um_disjoint_paths j) (UM.and (um_pole j) (UM.and (um_times_pole j)
    (UM.and (um_before j) (UM.and (um_arc e j) (UM.and (um_after e j) (UM.and (UM.const _)
    (UM.and (um_off e j) (UM.and (um_once e j) (um_frontier e j))))))))))))))

/-- `base_measurable` from the four parts which remain. -/
theorem base_measurable_of_four (hO : OrderedMeas) (hC : ChartsMeas) (hA : AuxMeas) (hL : LandingMeas)
    (p : PairParameters) (P : Measure DirectedPair)
    (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (κ : Kernel DirectedPair (Ray × Ray))
    [IsMarkovKernel κ] (hκ : ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)) :
    NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (P ⊗ₘ κ) :=
  base_measurable_of_parts hO hC hA hL geoUniversal p P hp hP e κ hκ


end IGBlueprint.E3
end

section
/-! The first clause of `trial_measurable` of node 78.1 (`AEMeasurable (S.trial δ u D) S.μ`, with `J = P`) from seven named
parts. The other two clauses are not proved here.

The trial is `badTrial` where there is no success, and `goodTrial` at the first deep cut otherwise. The observation is a
measurable function of the paths and the two auxiliary curves (proved). The success set splits into the countably many
sets "the first deep cut has index k" (proved from the parts). What the parts must supply: the auxiliaries, the success
conditions of the cut, the selected cut and the selected crossing pair are measurable. The last two carry the real
content: they need that the cut and the crossing pair are unique (the objects are chosen by `Classical.epsilon`) and
depend measurably on the data. Nothing of the parts is proved here.

`W78b.E3Words` is the text of PiecesE3 7f04c8bb7167 (only the import line differs).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-! ### The parts -/

/-- `aux_kernel`: the conditional law of the two rays given the paths. -/
def KernelExists : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P →
  ∀ e : Exp, ∃ κ : Kernel DirectedPair (Ray × Ray), IsMarkovKernel κ ∧
    ∀ᵐ x ∂P, κ x = (auxLaw p e x false).prod (auxLaw p e x true)

/-- `base_measurable`. -/
def BaseMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ →
  NullMeasurableSet {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} (P ⊗ₘ κ)

/-- The conditions of `DeepCut` other than the lower bound of the modulus. -/
def GoodAt (e : Exp) (δ : Decor) (u : ℝ) (k : ℕ) (q : DirectedPair × (Ray × Ray)) : Prop :=
  stubHull (orderedPrefix q.1.1 (u - (k : ℝ))) ⊆ (obs e δ q.1 q.2).region ∧
    CutGood (obs e δ q.1 q.2) q.1 (u - (k : ℝ))

/-- These conditions define a null-measurable set. -/
def CutGoodMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ δ : Decor, (∀ e, Measurable (δ e)) → ∀ u : ℝ,
    SingleTips P u → ∀ k : ℕ,
  NullMeasurableSet {q : DirectedPair × (Ray × Ray) | GoodAt e δ u k q} (P ⊗ₘ κ)

/-- The selected cut is measurable where the success conditions hold. -/
def CutMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ δ : Decor, (∀ e, Measurable (δ e)) → ∀ u : ℝ,
    SingleTips P u → ∀ k : ℕ,
  AEMeasurable (fun q : DirectedPair × (Ray × Ray) => cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ)))
    ((P ⊗ₘ κ).restrict ({q | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q}))

/-- The selected crossing pair of the selected cut is measurable there. -/
def CrossingMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ δ : Decor, (∀ e, Measurable (δ e)) → ∀ u : ℝ,
    SingleTips P u → ∀ k : ℕ,
  AEMeasurable (fun q : DirectedPair × (Ray × Ray) =>
      Classical.epsilon (crossProp (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))) q.1))
    ((P ⊗ₘ κ).restrict ({q | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q}))

/-- The auxiliary of the successful trial (rational segments from the seed, then the simple end of the ray) is measurable
on the success conditions. It is a countable choice from the paths and the auxiliary curve. -/
def AuxTrialMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ j : Bool,
  AEMeasurable (fun q : DirectedPair × (Ray × Ray) => auxTrial e q.1 q.2 j)
    ((P ⊗ₘ κ).restrict {q | Base e q.1 q.2})

/-! ### The observation -/

/-- The observation with the two auxiliaries as free curves. -/
def obsG (e : Exp) (δ : Decor) (x : DirectedPair) (c : Bool → Curve) : OuterObservation :=
  let m := (lineG x c false, lineG x c true)
  ⟨m, (δ e m).1, (δ e m).2.1, (δ e m).2.2, e.seed, fun j => (e.seed j, e.radius j)⟩

theorem obs_eq (e : Exp) (δ : Decor) (x : DirectedPair) (γ : Ray × Ray) :
    obs e δ x γ = obsG e δ x (aux e x γ) := rfl

theorem m_obs (e : Exp) (δ : Decor) (hδ : ∀ e, Measurable (δ e)) :
    Measurable fun w : Pairs => obsG e δ w.1 w.2 := by
  have hm : Measurable fun w : Pairs => (lineG w.1 w.2 false, lineG w.1 w.2 true) :=
    (m_line measurable_id false).prodMk (m_line measurable_id true)
  have hd := (hδ e).comp hm
  refine measurable_comap_iff.2 ?_
  exact hm.prodMk ((measurable_fst.comp hd).prodMk ((measurable_fst.comp (measurable_snd.comp hd)).prodMk
    ((measurable_snd.comp (measurable_snd.comp hd)).prodMk (measurable_const.prodMk measurable_const))))

theorem m_modulus : Measurable fun I : AnnularCut => I.modulus := by
  have h : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
    comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h)))

theorem aem_trial {α : Type} [MeasurableSpace α] {m : Measure α} {o : α → OuterObservation} {I : α → AnnularCut}
    {a c f : α → DirectedPair} {F : α → PlaneField} {b : α → Bool} (ho : AEMeasurable o m) (hI : AEMeasurable I m)
    (ha : AEMeasurable a m) (hc : AEMeasurable c m) (hf : AEMeasurable f m) (hF : AEMeasurable F m)
    (hb : AEMeasurable b m) :
    AEMeasurable (fun x => (⟨o x, I x, a x, c x, f x, F x, b x⟩ : OuterTrial)) m := by
  refine ⟨fun x => ⟨ho.mk o x, hI.mk I x, ha.mk a x, hc.mk c x, hf.mk f x, hF.mk F x, hb.mk b x⟩,
    measurable_comap_iff.2 (ho.measurable_mk.prodMk (hI.measurable_mk.prodMk (ha.measurable_mk.prodMk
      (hc.measurable_mk.prodMk (hf.measurable_mk.prodMk (hF.measurable_mk.prodMk hb.measurable_mk)))))), ?_⟩
  filter_upwards [ho.ae_eq_mk, hI.ae_eq_mk, ha.ae_eq_mk, hc.ae_eq_mk, hf.ae_eq_mk, hF.ae_eq_mk, hb.ae_eq_mk]
    with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]

/-! ### The root -/

attribute [local irreducible] aux auxTrial cut lineG obsG in
set_option maxHeartbeats 1000000 in
theorem trial_measurable_of_parts (hK : KernelExists) (hB : BaseMeas) (hA : AuxMeas) (hG : CutGoodMeas)
    (hC : CutMeas) (hX : CrossingMeas) (hY : AuxTrialMeas) (p : PairParameters) (P J : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (e : Exp) (S : Source p J e)
    (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (hf : Measurable δ.field) (D : ℝ) :
    AEMeasurable (S.trial δ u D) S.μ := by
  subst J
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨κ, hκm, hκ⟩ := hK p P hp hP e
  have s : Setting p P e κ := ⟨hp, hP, hκm, hκ⟩
  letI := S.ms
  have := S.fin
  set ν := P ⊗ₘ κ with hν
  have hXΓ : AEMeasurable (fun ω => (S.X ω, S.Γ ω)) S.μ := S.hX.prodMk S.hΓ
  have hlaw : S.μ.map (fun ω => (S.X ω, S.Γ ω)) = ν := by
    refine Measure.ext_prod (fun {B C} hB' hC' => ?_)
    rw [Measure.map_apply_of_aemeasurable hXΓ (hB'.prod hC'), hν, Measure.compProd_apply_prod hB' hC']
    rw [show (fun ω => (S.X ω, S.Γ ω)) ⁻¹' B ×ˢ C = {ω | S.X ω ∈ B ∧ S.Γ ω ∈ C} from rfl,
      S.auxiliaries B C hB' hC']
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hκ] with x hx
    rw [hx]
  set vol := volume.restrict (Ioo (0:ℝ) 1) with hvol
  have main : AEMeasurable
      (fun r : (DirectedPair × (Ray × Ray)) × ℝ => trialMap e δ u D r.1.1 r.1.2 r.2) (ν.prod vol) := by
    -- the auxiliaries and the observation
    have hauxj : ∀ j, AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2 j) ν :=
      fun j => hA p P e κ s j
    have haux : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => (aux e q.1 q.2 false, aux e q.1 q.2 true)) ν :=
      (hauxj false).prodMk (hauxj true)
    have hobs : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => obs e δ q.1 q.2) ν := by
      have key : ∀ A : DirectedPair × (Ray × Ray) → Bool → Curve, (∀ j, AEMeasurable (fun q => A q j) ν) →
          AEMeasurable (fun q => obsG e δ q.1 (A q)) ν := by
        intro A hA'
        have hA'' : AEMeasurable A ν := aemeasurable_pi_iff.2 hA'
        have hc : AEMeasurable (fun q => ((q.1, A q) : Pairs)) ν := measurable_fst.aemeasurable.prodMk hA''
        have h := (m_obs e δ hδ).comp_aemeasurable hc
        exact h
      simp only [obs_eq]
      exact key (fun q => aux e q.1 q.2) hauxj
    -- the sets
    set T : ℕ → Set (DirectedPair × (Ray × Ray)) :=
      fun k => {q | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q} with hT
    have hTn : ∀ k, NullMeasurableSet (T k) ν := fun k => (hB p P e κ s).inter (hG p P e κ s δ hδ u hu k)
    have hcut : ∀ k : ℕ, AEMeasurable
        (fun q : DirectedPair × (Ray × Ray) => cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))) (ν.restrict (T k)) :=
      fun k => hC p P e κ s δ hδ u hu k
    set E : ℕ → Set (DirectedPair × (Ray × Ray)) :=
      fun k => T k ∩ {q | D < (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).modulus} with hE
    have hEn : ∀ k, NullMeasurableSet (E k) ν := fun k => by
      have h : NullMeasurableSet {q : DirectedPair × (Ray × Ray) |
          D < (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).modulus} (ν.restrict (T k)) := by
        have hm := m_modulus.comp_aemeasurable (hcut k)
        exact nullMeasurableSet_lt aemeasurable_const hm
      rw [nullMeasurableSet_restrict (hTn k), inter_comm] at h
      exact h
    have hEiff : ∀ (q : DirectedPair × (Ray × Ray)) (k : ℕ),
        q ∈ E k ↔ Base e q.1 q.2 ∧ DeepCut u D (obs e δ q.1 q.2) q.1 k := by
      intro q k
      simp only [hE, hT, GoodAt, DeepCut, mem_inter_iff, mem_ofPred_eq, and_assoc]
    set F : ℕ → Set (DirectedPair × (Ray × Ray)) := fun k => E k ∩ ⋂ j : Fin k, (E j)ᶜ with hF
    have hFn : ∀ k, NullMeasurableSet (F k) ν := fun k =>
      (hEn k).inter (NullMeasurableSet.iInter fun j => (hEn j).compl)
    set Z : Option ℕ → Set (DirectedPair × (Ray × Ray)) := fun i => i.elim (⋃ k, E k)ᶜ F with hZ
    have hZn : ∀ i, NullMeasurableSet (Z i) ν := by
      rintro (_ | k)
      · exact (NullMeasurableSet.iUnion hEn).compl
      · exact hFn k
    have hcover : (⋃ i, Z i ×ˢ (univ : Set ℝ)) = univ := by
      refine eq_univ_of_forall fun r => mem_iUnion.2 ?_
      by_cases h : ∃ k, r.1 ∈ E k
      · refine ⟨some (Nat.find h), ⟨Nat.find_spec h, mem_iInter.2 fun j => ?_⟩, mem_univ _⟩
        exact Nat.find_min h j.2
      · refine ⟨none, ?_, mem_univ _⟩
        exact fun h' => h (mem_iUnion.1 h')
    have key : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => trialMap e δ u D r.1.1 r.1.2 r.2)
        ((ν.prod vol).restrict (⋃ i, Z i ×ˢ (univ : Set ℝ))) := by
      refine aemeasurable_iUnion_iff.2 fun i => ?_
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      have hmem : ∀ᵐ r ∂(ν.restrict (Z i)).prod vol, r.1 ∈ Z i :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem₀ (hZn i))
      have pull : ∀ {β : Type} [MeasurableSpace β] {g : DirectedPair × (Ray × Ray) → β},
          AEMeasurable g (ν.restrict (Z i)) →
          AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => g r.1) ((ν.restrict (Z i)).prod vol) :=
        fun hg => hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      have hx : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ => r.1.1) ((ν.restrict (Z i)).prod vol) :=
        (measurable_fst.comp measurable_fst).aemeasurable
      cases i with
      | none =>
        have ho := pull (hobs.restrict (s := Z none))
        have hdata : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ =>
            (⟨obs e δ r.1.1 r.1.2, default, 0, 0, 0, 0⟩ : AnnularCut)) ((ν.restrict (Z none)).prod vol) := by
          have m : Measurable fun o : OuterObservation => (⟨o, default, 0, 0, 0, 0⟩ : AnnularCut) :=
            measurable_comap_iff.2 (measurable_id.prodMk
              (measurable_const (a := ((default : Curve), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)))))
          have h := m.comp_aemeasurable ho
          exact h
        have hbad := aem_trial ho hdata (pull (haux.restrict (s := Z none)))
          (aemeasurable_const (b := (default : DirectedPair))) hx
          (aemeasurable_const (b := (Classical.ofNonempty : PlaneField))) (aemeasurable_const (b := false))
        refine hbad.congr ?_
        filter_upwards [hmem] with r hr
        have hn : ¬ Succeeds e δ u D r.1.1 r.1.2 := by
          rintro ⟨hb, k, hk⟩
          exact hr (mem_iUnion.2 ⟨k, (hEiff r.1 k).2 ⟨hb, hk⟩⟩)
        unfold trialMap
        rw [dif_neg hn]
        rfl
      | some k =>
        have hsub : Z (some k) ⊆ T k := fun q hq => hq.1.1
        have hI := pull ((hcut k).mono_measure (Measure.restrict_mono hsub le_rfl))
        have hcr := pull (AEMeasurable.mono_measure (hX p P e κ s δ hδ u hu k) (Measure.restrict_mono hsub le_rfl))
        have hfield : AEMeasurable (fun r : (DirectedPair × (Ray × Ray)) × ℝ =>
            δ.field (cut (obs e δ r.1.1 r.1.2) r.1.1 (u - (k : ℝ)), r.1.1, r.2)) ((ν.restrict (Z (some k))).prod vol) := by
          have h := hf.comp_aemeasurable (hI.prodMk (hx.prodMk measurable_snd.aemeasurable))
          exact h
        have hsubB : Z (some k) ⊆ {q | Base e q.1 q.2} := fun q hq => (hsub hq).1
        have hauxT := pull (AEMeasurable.mono_measure ((hY p P e κ s false).prodMk (hY p P e κ s true))
          (Measure.restrict_mono hsubB le_rfl))
        have hgood := aem_trial (pull (hobs.restrict (s := Z (some k)))) hI hauxT hcr hx hfield
          (aemeasurable_const (b := true))
        refine hgood.congr ?_
        filter_upwards [hmem] with r hr
        have h1 := (hEiff r.1 k).1 hr.1
        have hs : Succeeds e δ u D r.1.1 r.1.2 := ⟨h1.1, k, h1.2⟩
        have hfind : Nat.find hs.2 = k := by
          refine (Nat.find_eq_iff hs.2).2 ⟨h1.2, fun j hj hd => ?_⟩
          exact mem_iInter.1 hr.2 ⟨j, hj⟩ ((hEiff r.1 j).2 ⟨h1.1, hd⟩)
        unfold trialMap
        rw [dif_pos hs, hfind]
        rfl
    rwa [hcover, Measure.restrict_univ] at key
  have h3 : AEMeasurable (fun ω => ((S.X ω, S.Γ ω), S.U ω)) S.μ := hXΓ.prodMk S.hU
  rw [← hlaw, ← S.noise] at main
  have h := main.comp_aemeasurable h3
  exact h


end IGBlueprint.E3
end

section
/-! `CutGoodMeas` of the root of `trial_measurable`, from three named parts: the two auxiliaries are measurable
(`AuxMeas`), the capacity prefix and the single tip event are measurable (`PrefixMeas`), and the set on which a cut exists
is null measurable (`CutExistsMeas`). The other conditions of `CutGood` are proved here: membership in a connected
component of the complement of two traces is a Borel condition, because it is reached by a chain of basic open sets. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

local instance sphBorel_cut : BorelSpace Sph := ⟨rfl⟩

local instance sphPolish_cut : PolishSpace Sph := by
  infer_instance

/-! ### The parts -/

/-- The capacity prefix of the first path and the single tip event. -/
def PrefixMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ s : ℝ,
  AEMeasurable (fun x => orderedPrefix x.1 s) P ∧ NullMeasurableSet {x : DirectedPair | singleTip x.1 s} P

/-- The set on which some cut at the capacity `u - k` exists. -/
def CutExistsMeas : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) (e : Exp)
    (κ : Kernel DirectedPair (Ray × Ray)), Setting p P e κ → ∀ δ : Decor, (∀ e, Measurable (δ e)) → ∀ u : ℝ,
    SingleTips P u → ∀ k : ℕ,
  NullMeasurableSet {q : DirectedPair × (Ray × Ray) | ∃ I, cutProp (obs e δ q.1 q.2) q.1 (u - (k : ℝ)) I} (P ⊗ₘ κ)

/-! ### A countable basis of preconnected open sets of the sphere -/

abbrev BI := (ℚ × ℚ × ℚ) ⊕ ℕ

def bset : BI → Set Sph
  | .inl i => pt '' Metric.ball ((i.1 : ℂ) + (i.2.1 : ℂ) * Complex.I) (i.2.2 : ℝ)
  | .inr n => (pt '' Metric.closedBall (0 : ℂ) ((n : ℝ) + 1))ᶜ

theorem isOpen_bset (i : BI) : IsOpen (bset i) := by
  cases i with
  | inl i => exact OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  | inr n =>
    exact (OnePoint.isOpen_compl_image_coe).2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩

theorem ext_eq (n : ℕ) : (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1))ᶜ =
    (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) '' (Ioi ((n : ℝ) + 1) ×ˢ univ) := by
  ext z
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod, mem_Ioi, mem_univ,
    and_true]
  constructor
  · intro h
    exact ⟨(‖z‖, Complex.arg z), h, Complex.norm_mul_exp_arg_mul_I z⟩
  · rintro ⟨q, hq, rfl⟩
    have h0 : 0 < q.1 := lt_trans (by positivity) hq
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact hq

theorem isPreconnected_bset (i : BI) : IsPreconnected (bset i) := by
  cases i with
  | inl i => exact (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  | inr n =>
    set A : Set Sph := pt '' (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1))ᶜ with hA
    have hpre : IsPreconnected A := by
      refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
      rw [ext_eq n]
      refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
      fun_prop
    have hsub : A ⊆ bset (.inr n) := by
      rintro y ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      exact hz (OnePoint.coe_injective h ▸ hw)
    refine hpre.subset_closure hsub ?_
    intro y hy
    induction y using OnePoint.rec with
    | infty =>
      refine mem_closure_of_tendsto (OnePoint.tendsto_coe_infty (X := ℂ)) ?_
      have : (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1))ᶜ ∈ coclosedCompact ℂ :=
        Filter.hasBasis_coclosedCompact.mem_iff.2 ⟨_, ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩, Subset.rfl⟩
      filter_upwards [this] with z hz
      exact ⟨z, hz, rfl⟩
    | coe z =>
      refine subset_closure ⟨z, fun hz => hy ⟨z, hz, rfl⟩, rfl⟩

theorem exists_bset {U : Set Sph} (hU : IsOpen U) {z : Sph} (hz : z ∈ U) : ∃ i, z ∈ bset i ∧ bset i ⊆ U := by
  induction z using OnePoint.rec with
  | infty =>
    have h := ((OnePoint.isOpen_iff_of_mem hz).1 hU).2
    obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨.inr n, fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw, fun y hy => ?_⟩
    induction y using OnePoint.rec with
    | infty => exact hz
    | coe w =>
      by_contra hw
      exact hy ⟨w, Metric.closedBall_subset_closedBall (by linarith) (hR hw), rfl⟩
  | coe z =>
    have hV : IsOpen ((fun w : ℂ => (w : Sph)) ⁻¹' U) := hU.preimage OnePoint.continuous_coe
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV z hz
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hd : dist z ((a : ℂ) + (b : ℂ) * Complex.I) < ε / 4 := by
      rw [Complex.dist_eq]
      refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
      have h1 : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).re| < ε / 8 := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have h2 : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).im| < ε / 8 := by
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    refine ⟨.inl (a, b, r), ⟨z, ?_, rfl⟩, ?_⟩
    · exact Metric.mem_ball.2 (lt_trans hd hr1)
    · rintro y ⟨w, hw, rfl⟩
      refine hb (Metric.mem_ball.2 ?_)
      have h1 := dist_triangle w ((a : ℂ) + (b : ℂ) * Complex.I) z
      have h3 := dist_comm ((a : ℂ) + (b : ℂ) * Complex.I) z
      have h2 : dist w ((a : ℂ) + (b : ℂ) * Complex.I) < r := Metric.mem_ball.1 hw
      linarith

/-! ### Chains of basic sets -/

def chainN (U : Set Sph) (x0 : Sph) : ℕ → BI → Prop
  | 0, i => x0 ∈ bset i ∧ bset i ⊆ U
  | n + 1, j => chainN U x0 n j ∨ ∃ i, chainN U x0 n i ∧ (bset i ∩ bset j).Nonempty ∧ bset j ⊆ U

def Reach (U : Set Sph) (x0 : Sph) (i : BI) : Prop := ∃ n, chainN U x0 n i

theorem chainN_sub (U : Set Sph) (x0 : Sph) : ∀ n i, chainN U x0 n i → bset i ⊆ connectedComponentIn U x0 := by
  intro n
  induction n with
  | zero => exact fun i h => (isPreconnected_bset i).subset_connectedComponentIn h.1 h.2
  | succ n ih =>
    rintro j (h | ⟨i, hi, ⟨y, hyi, hyj⟩, hj⟩)
    · exact ih j h
    · have hy := ih i hi hyi
      rw [connectedComponentIn_eq hy]
      exact (isPreconnected_bset j).subset_connectedComponentIn hyj hj

theorem comp_eq {U : Set Sph} (hU : IsOpen U) (x0 : Sph) :
    connectedComponentIn U x0 = ⋃ i, ⋃ _ : Reach U x0 i, bset i := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun i h => ?_)
  swap
  · obtain ⟨n, hn⟩ := h
    exact chainN_sub U x0 n i hn
  by_cases hx : x0 ∈ U
  swap
  · rw [connectedComponentIn_eq_empty hx]
    exact empty_subset _
  set W : Set Sph := ⋃ i, ⋃ _ : Reach U x0 i, bset i with hW
  set W' : Set Sph := ⋃ i, ⋃ _ : (¬ Reach U x0 i ∧ bset i ⊆ U), bset i with hW'
  have hWo : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_bset i
  have hW'o : IsOpen W' := isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_bset i
  have hdisj : Disjoint W W' := by
    rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨i, ⟨n, hn⟩, hyi⟩ := mem_iUnion₂.1 hy
    obtain ⟨j, ⟨hj, hjU⟩, hyj⟩ := mem_iUnion₂.1 hy'
    exact hj ⟨n + 1, Or.inr ⟨i, hn, ⟨y, hyi, hyj⟩, hjU⟩⟩
  have hcov : U ⊆ W ∪ W' := by
    intro y hy
    obtain ⟨i, hyi, hiU⟩ := exists_bset hU hy
    by_cases h : Reach U x0 i
    · exact Or.inl (mem_iUnion₂.2 ⟨i, h, hyi⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, ⟨h, hiU⟩, hyi⟩)
  have hxW : x0 ∈ W := by
    obtain ⟨i, hxi, hiU⟩ := exists_bset hU hx
    exact mem_iUnion₂.2 ⟨i, ⟨0, hxi, hiU⟩, hxi⟩
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hWo hW'o hdisj
    ((connectedComponentIn_subset U x0).trans hcov) ⟨x0, mem_connectedComponentIn hx, hxW⟩

/-! ### The component of the complement of two curves -/

def off (a b : Curve) : Set Sph := (a.trace ∪ b.trace)ᶜ

theorem isCompact_trace (a : Curve) : IsCompact a.trace :=
  isCompact_Icc.image (N17_2Window.continuous_run a)

theorem isOpen_off (a b : Curve) : IsOpen (off a b) :=
  ((isCompact_trace a).union (isCompact_trace b)).isClosed.isOpen_compl

theorem avoid_iff (a : Curve) (i : BI) :
    Disjoint a.trace (bset i) ↔ ∀ q : ℚ, (q : ℝ) ∈ unitInterval → a.run q ∉ bset i := by
  constructor
  · intro h q hq hm
    exact Set.disjoint_left.1 h ⟨q, hq, rfl⟩ hm
  · intro h
    rw [Set.disjoint_left]
    rintro y ⟨t, ht, rfl⟩ hy
    have hd : t ∈ closure (Ioo (0:ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))) := by
      have h1 := (Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter (isOpen_Ioo (a := (0:ℝ)) (b := 1))
      have h2 := closure_minimal h1 isClosed_closure
      rw [closure_Ioo (zero_ne_one)] at h2
      exact h2 ht
    obtain ⟨s, hs, hs1, q, rfl⟩ := mem_closure_iff.1 hd _ ((isOpen_bset i).preimage (N17_2Window.continuous_run a)) hy
    exact h q ⟨hs1.1.le, hs1.2.le⟩ hs

theorem sub_off_iff (a b : Curve) (i : BI) :
    bset i ⊆ off a b ↔ Disjoint a.trace (bset i) ∧ Disjoint b.trace (bset i) := by
  rw [off, subset_compl_iff_disjoint_left, disjoint_union_left]

theorem meas_avoid {α : Type} [MeasurableSpace α] {a : α → Curve} (ha : Measurable a) (i : BI) :
    MeasurableSet {c : α | Disjoint (a c).trace (bset i)} := by
  have e : {c : α | Disjoint (a c).trace (bset i)} =
      ⋂ q : ℚ, {c | (q : ℝ) ∈ unitInterval → (a c).run q ∉ bset i} := by
    ext c
    rw [mem_iInter]
    exact avoid_iff (a c) i
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ unitInterval
  · have : {c : α | (q : ℝ) ∈ unitInterval → (a c).run q ∉ bset i} = ((fun c => (a c).run q) ⁻¹' bset i)ᶜ := by
      ext c
      simp [hq]
    rw [this]
    exact ((meas_run.comp (ha.prodMk measurable_const)) (isOpen_bset i).measurableSet).compl
  · have : {c : α | (q : ℝ) ∈ unitInterval → (a c).run q ∉ bset i} = univ := by
      ext c
      simp [hq]
    rw [this]
    exact MeasurableSet.univ

theorem meas_chain {α : Type} [MeasurableSpace α] {a b : α → Curve} (ha : Measurable a) (hb : Measurable b)
    (x0 : Sph) : ∀ n i, MeasurableSet {c : α | chainN (off (a c) (b c)) x0 n i} := by
  have hsub : ∀ i, MeasurableSet {c : α | bset i ⊆ off (a c) (b c)} := fun i => by
    have : {c : α | bset i ⊆ off (a c) (b c)} =
        {c | Disjoint (a c).trace (bset i)} ∩ {c | Disjoint (b c).trace (bset i)} := by
      ext c
      exact sub_off_iff _ _ _
    rw [this]
    exact (meas_avoid ha i).inter (meas_avoid hb i)
  intro n
  induction n with
  | zero => exact fun i => (MeasurableSet.const (x0 ∈ bset i)).inter (hsub i)
  | succ n ih =>
    intro j
    have : {c : α | chainN (off (a c) (b c)) x0 (n + 1) j} = {c | chainN (off (a c) (b c)) x0 n j} ∪
        ⋃ i, ({c | chainN (off (a c) (b c)) x0 n i} ∩ ({_c : α | (bset i ∩ bset j).Nonempty} ∩
          {c | bset j ⊆ off (a c) (b c)})) := by
      ext c
      simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      rfl
    rw [this]
    exact (ih j).union (MeasurableSet.iUnion fun i => (ih i).inter ((MeasurableSet.const _).inter (hsub j)))

theorem meas_reach {α : Type} [MeasurableSpace α] {a b : α → Curve} (ha : Measurable a) (hb : Measurable b)
    (x0 : Sph) (i : BI) : MeasurableSet {c : α | Reach (off (a c) (b c)) x0 i} := by
  have : {c : α | Reach (off (a c) (b c)) x0 i} = ⋃ n, {c | chainN (off (a c) (b c)) x0 n i} := by
    ext c
    rw [mem_iUnion]
    rfl
  rw [this]
  exact MeasurableSet.iUnion fun n => meas_chain ha hb x0 n i

theorem meas_memComp {α : Type} [MeasurableSpace α] {a b : α → Curve} (ha : Measurable a) (hb : Measurable b)
    (x0 : Sph) : MeasurableSet {q : α × Sph | q.2 ∈ connectedComponentIn (off (a q.1) (b q.1)) x0} := by
  have : {q : α × Sph | q.2 ∈ connectedComponentIn (off (a q.1) (b q.1)) x0} =
      ⋃ i, ({q : α × Sph | Reach (off (a q.1) (b q.1)) x0 i} ∩ {q | q.2 ∈ bset i}) := by
    ext q
    rw [mem_ofPred_eq, comp_eq (isOpen_off _ _) x0]
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  rw [this]
  exact MeasurableSet.iUnion fun i => (measurable_fst (meas_reach ha hb x0 i)).inter
    (measurable_snd (isOpen_bset i).measurableSet)

theorem meas_memFront {α : Type} [MeasurableSpace α] {a b : α → Curve} (ha : Measurable a) (hb : Measurable b)
    (x0 : Sph) : MeasurableSet {q : α × Sph | q.2 ∈ frontier (connectedComponentIn (off (a q.1) (b q.1)) x0)} := by
  have hcl : MeasurableSet {q : α × Sph | q.2 ∈ closure (connectedComponentIn (off (a q.1) (b q.1)) x0)} := by
    have : {q : α × Sph | q.2 ∈ closure (connectedComponentIn (off (a q.1) (b q.1)) x0)} =
        ⋂ i, ({q : α × Sph | q.2 ∈ bset i}ᶜ ∪
          ⋃ j, ({q : α × Sph | Reach (off (a q.1) (b q.1)) x0 j} ∩ {_q | (bset i ∩ bset j).Nonempty})) := by
      ext q
      simp only [mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      rw [comp_eq (isOpen_off _ _) x0]
      constructor
      · intro h i
        by_cases hi : q.2 ∈ bset i
        · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 h _ (isOpen_bset i) hi
          obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy'
          exact Or.inr ⟨j, hj, y, hy, hyj⟩
        · exact Or.inl hi
      · intro h
        refine mem_closure_iff.2 fun V hV hqV => ?_
        obtain ⟨i, hi, hiV⟩ := exists_bset hV hqV
        obtain h | ⟨j, hj, y, hy, hyj⟩ := h i
        · exact absurd hi h
        · exact ⟨y, hiV hy, mem_iUnion₂.2 ⟨j, hj, hyj⟩⟩
    rw [this]
    refine MeasurableSet.iInter fun i => (measurable_snd (isOpen_bset i).measurableSet).compl.union ?_
    exact MeasurableSet.iUnion fun j => (measurable_fst (meas_reach ha hb x0 j)).inter (MeasurableSet.const _)
  have : {q : α × Sph | q.2 ∈ frontier (connectedComponentIn (off (a q.1) (b q.1)) x0)} =
      {q | q.2 ∈ closure (connectedComponentIn (off (a q.1) (b q.1)) x0)} \
        {q | q.2 ∈ connectedComponentIn (off (a q.1) (b q.1)) x0} := by
    ext q
    have ho : IsOpen (connectedComponentIn (off (a q.1) (b q.1)) x0) := by
      rw [comp_eq (isOpen_off _ _) x0]
      exact isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_bset i
    simp only [mem_ofPred_eq, mem_diff, ho.frontier_eq]
  rw [this]
  exact hcl.diff (meas_memComp ha hb x0)

/-! ### The conditions of `CutGood` which do not ask for a cut -/

/-- Prefix, first path, second path, first line, second line. -/
abbrev Five := Curve × Curve × Curve × Curve × Curve

def regionF (c : Five) : Set Sph := connectedComponentIn (off c.2.2.2.1 c.2.2.2.2) (pt 0)

def Side (c : Five) : Prop :=
  stubHull c.1 ⊆ regionF c ∧ c.1.finish ∉ c.2.2.1.trace ∧
    c.2.1.run (c.2.1.firstTime (frontier (regionF c))) ∈ c.2.2.2.1.trace ∧
    c.2.1.run (c.2.1.firstTime (frontier (regionF c))) ≠ pole

theorem um_hull : UM {c : Five | stubHull c.1 ⊆ regionF c} := by
  have h : UM {c : Five | ¬∃ z : Sph, z ∉ connectedComponentIn (off c.1 c.1) pole ∧ z ∉ regionF c} := by
    refine um_nex ?_
    exact (meas_memComp (α := Five) measurable_fst measurable_fst pole).compl.inter
      (meas_memComp (α := Five) measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd (pt 0)).compl
  have e : {c : Five | stubHull c.1 ⊆ regionF c} =
      {c : Five | ¬∃ z : Sph, z ∉ connectedComponentIn (off c.1 c.1) pole ∧ z ∉ regionF c} := by
    ext c
    have h1 : off c.1 c.1 = c.1.traceᶜ := by rw [off, union_self]
    simp only [mem_ofPred_eq, stubHull, h1, not_exists, not_and, not_not]
    exact Iff.rfl
  rw [e]
  exact h

theorem meas_memTrace {α : Type} [MeasurableSpace α] [StandardBorelSpace α] {a : α → Curve} (ha : Measurable a)
    {y : α → Sph} (hy : Measurable y) : UM {c : α | y c ∈ (a c).trace} := by
  have h : UM {c : α | ∃ t : ℝ, t ∈ unitInterval ∧ (a c).run t = y c} := by
    refine um_ex ?_
    exact (measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter
      (measurableSet_eq_fun (meas_run.comp ((ha.comp measurable_fst).prodMk measurable_snd))
        (hy.comp measurable_fst))
  exact h

theorem aem_firstTime (ν : Measure Five) [IsFiniteMeasure ν] :
    AEMeasurable (fun c : Five => c.2.1.firstTime (frontier (regionF c))) ν := by
  have h : ∀ r : ℝ, NullMeasurableSet {c : Five | c.2.1.firstTime (frontier (regionF c)) < r} ν := by
    intro r
    have hb : ∀ c : Five, BddBelow (insert (1:ℝ) {t ∈ unitInterval | c.2.1.run t ∈ frontier (regionF c)}) := fun c =>
      ⟨0, by
        rintro t (rfl | ⟨ht, -⟩)
        exacts [zero_le_one, ht.1]⟩
    have e : {c : Five | c.2.1.firstTime (frontier (regionF c)) < r} = {_c : Five | (1:ℝ) < r} ∪
        {c | ∃ t : ℝ, t < r ∧ t ∈ unitInterval ∧ c.2.1.run t ∈ frontier (regionF c)} := by
      ext c
      change sInf (insert (1:ℝ) {t ∈ unitInterval | c.2.1.run t ∈ frontier (regionF c)}) < r ↔ _
      rw [csInf_lt_iff (hb c) ⟨1, mem_insert _ _⟩]
      constructor
      · rintro ⟨t, rfl | ⟨ht, hm⟩, htr⟩
        exacts [Or.inl htr, Or.inr ⟨t, htr, ht, hm⟩]
      · rintro (h1 | ⟨t, htr, ht, hm⟩)
        exacts [⟨1, mem_insert _ _, h1⟩, ⟨t, mem_insert_of_mem _ ⟨ht, hm⟩, htr⟩]
    rw [e]
    refine (MeasurableSet.const _).nullMeasurableSet.union (um_ex ?_ ν)
    have hf := meas_memFront (α := Five) measurable_snd.snd.snd.fst measurable_snd.snd.snd.snd (pt 0)
    have hm : Measurable fun q : Five × ℝ => (q.1, q.1.2.1.run q.2) :=
      measurable_fst.prodMk (meas_run.comp (measurable_fst.snd.fst.prodMk measurable_snd))
    exact (measurable_snd measurableSet_Iio).inter
      ((measurable_snd (measurableSet_Icc (a := (0:ℝ)) (b := 1))).inter (hm hf))
  refine NullMeasurable.aemeasurable ?_
  have h' : Measurable (fun c : NullMeasurableSpace Five ν => c.2.1.firstTime (frontier (regionF c))) :=
    measurable_of_Iio h
  exact h'
theorem um_side : UM {c : Five | Side c} := by
  intro ν _
  have h1 := um_hull ν
  have h2 : NullMeasurableSet {c : Five | c.1.finish ∈ c.2.2.1.trace} ν :=
    meas_memTrace (α := Five) measurable_snd.snd.fst (meas_run.comp (measurable_fst.prodMk measurable_const)) ν
  have ht := aem_firstTime ν
  set τ := ht.mk _ with hτ
  have hy : Measurable fun c : Five => c.2.1.run (τ c) :=
    meas_run.comp (measurable_snd.fst.prodMk ht.measurable_mk)
  have h3 : NullMeasurableSet {c : Five | c.2.1.run (τ c) ∈ c.2.2.2.1.trace} ν :=
    meas_memTrace (α := Five) measurable_snd.snd.snd.fst hy ν
  have h4 : NullMeasurableSet {c : Five | c.2.1.run (τ c) ≠ pole} ν :=
    (hy (measurableSet_singleton pole)).compl.nullMeasurableSet
  refine (h1.inter (h2.compl.inter (h3.inter h4))).congr ?_
  filter_upwards [ht.ae_eq_mk] with c hc
  apply propext
  show (stubHull c.1 ⊆ regionF c ∧ c.1.finish ∉ c.2.2.1.trace ∧ c.2.1.run (τ c) ∈ c.2.2.2.1.trace ∧
    c.2.1.run (τ c) ≠ pole) ↔ Side c
  rw [show τ c = c.2.1.firstTime (frontier (regionF c)) from hc.symm]
  exact Iff.rfl

/-! ### The root -/

theorem cutGoodMeas_of (hA : AuxMeas) (hP : PrefixMeas) (hE : CutExistsMeas) : CutGoodMeas := by
  intro p P e κ s δ hδ u hu k
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  set ν := P ⊗ₘ κ with hν
  set t := u - (k : ℝ) with ht
  have hfst : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) ν P := by
    refine ⟨measurable_fst, ?_⟩
    rw [show ν.map Prod.fst = P from Measure.fst_compProd P κ]
  obtain ⟨hpre, htip⟩ := hP p P s.good s.resampling t
  have h1 : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => orderedPrefix q.1.1 t) ν :=
    hpre.comp_quasiMeasurePreserving hfst
  have haux : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2) ν :=
    aemeasurable_pi_iff.2 fun j => hA p P e κ s j
  have hc : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => ((q.1, aux e q.1 q.2) : Pairs)) ν :=
    measurable_fst.aemeasurable.prodMk haux
  have hl : ∀ j, AEMeasurable (fun q : DirectedPair × (Ray × Ray) => lineG q.1 (aux e q.1 q.2) j) ν := by
    intro j
    have h := (m_line measurable_id j).comp_aemeasurable hc
    exact h
  have hF : AEMeasurable (fun q : DirectedPair × (Ray × Ray) =>
      ((orderedPrefix q.1.1 t, q.1.1, q.1.2, lineG q.1 (aux e q.1 q.2) false, lineG q.1 (aux e q.1 q.2) true) : Five))
      ν :=
    h1.prodMk (measurable_fst.fst.aemeasurable.prodMk (measurable_fst.snd.aemeasurable.prodMk
      ((hl false).prodMk (hl true))))
  set F : DirectedPair × (Ray × Ray) → Five := fun q =>
    (orderedPrefix q.1.1 t, q.1.1, q.1.2, lineG q.1 (aux e q.1 q.2) false, lineG q.1 (aux e q.1 q.2) true) with hFd
  set G := hF.mk F with hG
  have hGm : Measurable G := hF.measurable_mk
  have hside : NullMeasurableSet (G ⁻¹' {c : Five | Side c}) ν :=
    (um_side (ν.map G)).preimage ⟨hGm, Measure.AbsolutelyContinuous.rfl⟩
  have hside' : NullMeasurableSet {q | Side (F q)} ν := by
    refine hside.congr ?_
    filter_upwards [hF.ae_eq_mk] with q hq
    show (G q ∈ {c : Five | Side c}) = (F q ∈ {c : Five | Side c})
    rw [show F q = G q from hq]
  have htip' := htip.preimage hfst
  refine (hside'.inter (htip'.inter (hE p P e κ s δ hδ u hu k))).congr (Eventually.of_forall fun q => ?_)
  apply propext
  show (Side (F q) ∧ singleTip q.1.1 t ∧ ∃ I, cutProp (obs e δ q.1 q.2) q.1 t I) ↔ GoodAt e δ u k q
  unfold GoodAt CutGood Side
  simp only [hFd]
  rw [← ht]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, h, hI⟩
    exact ⟨a, h, b, hI, c, d⟩
  · rintro ⟨a, h, b, hI, c, d⟩
    exact ⟨⟨a, b, c, d⟩, h, hI⟩


end IGBlueprint.E3
end

section
/-! `CutExistsMeas`, `CutMeas` and `CrossingMeas` of the root of `trial_measurable` (node 78.1) from two new named parts,
the uniqueness of the chosen cut and crossing pair (`CutUnique`, deterministic) and a Borel coding of the relation which
they solve (`CutCoding`), and from the measurability of the prefix, of the auxiliaries and of the base event. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### The two new parts -/

/-- On proper paths with a good cut there is one annular cut and one crossing pair. -/
def CutUnique : Prop := ∀ (o : OuterObservation) (x : DirectedPair) (s : ℝ), x.1 ∈ properCurves → x.2 ∈ properCurves →
  CutGood o x s → ∀ I I' : AnnularCut, ∀ B B' : DirectedPair, cutProp o x s I → cutProp o x s I' → crossProp I x B →
    crossProp I' x B' → I = I' ∧ B = B'

/-- The clauses on the three numbers of the cut and on the crossing pair, with the stub as a free curve. -/
def Solves (o : OuterObservation) (x : DirectedPair) (t : Curve) (s : ℝ) (n : ℝ × ℝ × ℝ) (B : DirectedPair) : Prop :=
  let I : AnnularCut := ⟨o, t, s, n.1, n.2.1, n.2.2⟩
  I.marked ∧ I.separated ∧ I.stubMark ∧ crossProp I x B

/-- The relation is a projection of a Borel set, over the paths, the two auxiliary curves and the stub. -/
def CutCoding : Prop := ∀ (e : Exp) (δ : Decor), (∀ e, Measurable (δ e)) → ∀ s : ℝ,
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (G : Set ((Pairs × Curve) × Z))
    (dec : Z → (ℝ × ℝ × ℝ) × DirectedPair), MeasurableSet G ∧ Measurable dec ∧
    ∀ (w : Pairs) (t : Curve), w.1.1 ∈ properCurves → w.1.2 ∈ properCurves → t = orderedPrefix w.1.1 s →
      ∀ (n : ℝ × ℝ × ℝ) (B : DirectedPair),
        (∃ z, ((w, t), z) ∈ G ∧ dec z = (n, B)) ↔ Solves (obsG e δ w.1 w.2) w.1 t s n B

/-! ### Projections pulled back -/

theorem UM.preimage_aem {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → β} (hg : AEMeasurable g μ) {S : Set β} (hS : UM S) : NullMeasurableSet (g ⁻¹' S) μ := by
  have h : NullMeasurableSet (hg.mk g ⁻¹' S) μ :=
    (hS (μ.map (hg.mk g))).preimage ⟨hg.measurable_mk, Measure.AbsolutelyContinuous.rfl⟩
  refine h.congr ?_
  filter_upwards [hg.ae_eq_mk] with a ha
  show (hg.mk g a ∈ S) = (g a ∈ S)
  rw [ha]

/-- A function which is the only solution of a relation coded by a Borel set is measurable. -/
theorem aem_of_coding {α Y Z β : Type} [MeasurableSpace α] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
    {ν : Measure α} [IsFiniteMeasure ν] {g : α → Y} (hg : AEMeasurable g ν) {G : Set (Y × Z)} (hG : MeasurableSet G)
    {dec : Z → β} (hdec : Measurable dec) {T : Set α} (hT : NullMeasurableSet T ν) {f : α → β}
    (h : ∀ᵐ a ∂ν, a ∈ T → (∃ z, (g a, z) ∈ G) ∧ ∀ z, (g a, z) ∈ G → dec z = f a) :
    AEMeasurable f (ν.restrict T) := by
  refine NullMeasurable.aemeasurable fun V hV => ?_
  have hum : UM {y : Y | ∃ z, (y, z) ∈ G ∧ dec z ∈ V} :=
    um_ex (hG.inter ((hdec hV).preimage measurable_snd))
  have h1 : NullMeasurableSet (g ⁻¹' {y : Y | ∃ z, (y, z) ∈ G ∧ dec z ∈ V}) (ν.restrict T) :=
    (UM.preimage_aem hg hum).mono_ac Measure.restrict_le_self.absolutelyContinuous
  refine h1.congr ?_
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem₀ hT] with a ha haT
  obtain ⟨⟨z, hz⟩, huniq⟩ := ha haT
  apply propext
  show (∃ z, (g a, z) ∈ G ∧ dec z ∈ V) ↔ f a ∈ V
  constructor
  · rintro ⟨z', hz', hV'⟩
    rwa [huniq z' hz'] at hV'
  · intro hfa
    exact ⟨z, hz, by rwa [huniq z hz]⟩

/-! ### The three conclusions -/

theorem qmp_fst {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)}
    (s : Setting p P e κ) :
    Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × (Ray × Ray) → DirectedPair) (P ⊗ₘ κ) P := by
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  refine ⟨measurable_fst, ?_⟩
  rw [show (P ⊗ₘ κ).map Prod.fst = P from Measure.fst_compProd P κ]

/-- The paths, the two auxiliaries and the stub. -/
theorem aem_data (hA : AuxMeas) (hP : PrefixMeas) {p : PairParameters} {P : Measure DirectedPair} {e : Exp}
    {κ : Kernel DirectedPair (Ray × Ray)} (s : Setting p P e κ) (t : ℝ) :
    AEMeasurable (fun q : DirectedPair × (Ray × Ray) =>
      (((q.1, aux e q.1 q.2), orderedPrefix q.1.1 t) : Pairs × Curve)) (P ⊗ₘ κ) := by
  have h1 : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => orderedPrefix q.1.1 t) (P ⊗ₘ κ) :=
    (hP p P s.good s.resampling t).1.comp_quasiMeasurePreserving (qmp_fst s)
  have haux : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => aux e q.1 q.2) (P ⊗ₘ κ) :=
    aemeasurable_pi_iff.2 fun j => hA p P e κ s j
  exact (measurable_fst.aemeasurable.prodMk haux).prodMk h1

theorem cutExistsMeas_of (hC : CutCoding) (hA : AuxMeas) (hP : PrefixMeas) : CutExistsMeas := by
  intro p P e κ s δ hδ u _ k
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  obtain ⟨Z, _, _, G, dec, hG, _, hGS⟩ := hC e δ hδ (u - (k : ℝ))
  have hum : UM {y : Pairs × Curve | ∃ z, (y, z) ∈ G} := um_ex hG
  refine (UM.preimage_aem (aem_data hA hP s (u - (k : ℝ))) hum).congr ?_
  filter_upwards [(qmp_fst s).ae s.resampling.2.1] with q hq
  apply propext
  show (∃ z, (((q.1, aux e q.1 q.2), orderedPrefix q.1.1 (u - (k : ℝ))), z) ∈ G) ↔
    ∃ I, cutProp (obs e δ q.1 q.2) q.1 (u - (k : ℝ)) I
  have key := hGS (q.1, aux e q.1 q.2) (orderedPrefix q.1.1 (u - (k : ℝ))) hq.1 hq.2 rfl
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h1, h2, h3, h4⟩ := (key (dec z).1 (dec z).2).1 ⟨z, hz, rfl⟩
    exact ⟨_, rfl, rfl, rfl, h1, h2, h3, _, h4⟩
  · rintro ⟨⟨o, t, r, a, b, c⟩, ho, ht, hr, h1, h2, h3, B, h4⟩
    change o = obs e δ q.1 q.2 at ho
    change t = orderedPrefix q.1.1 (u - (k : ℝ)) at ht
    change r = u - (k : ℝ) at hr
    subst o
    subst t
    subst r
    obtain ⟨z, hz, _⟩ := (key (a, b, c) B).2 ⟨h1, h2, h3, h4⟩
    exact ⟨z, hz⟩

/-- The three numbers and the crossing pair of the selected cut are measurable where the success conditions hold. -/
theorem aem_solution (hU : CutUnique) (hC : CutCoding) (hA : AuxMeas) (hP : PrefixMeas) (hB : BaseMeas)
    {p : PairParameters} {P : Measure DirectedPair} {e : Exp} {κ : Kernel DirectedPair (Ray × Ray)}
    (s : Setting p P e κ) (δ : Decor) (hδ : ∀ e, Measurable (δ e)) (u : ℝ) (hu : SingleTips P u) (k : ℕ) :
    AEMeasurable (fun q : DirectedPair × (Ray × Ray) =>
      (((cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).modulus, (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).driver,
          (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))).force),
        Classical.epsilon (crossProp (cut (obs e δ q.1 q.2) q.1 (u - (k : ℝ))) q.1)))
      ((P ⊗ₘ κ).restrict ({q | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q})) := by
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  obtain ⟨Z, _, _, G, dec, hG, hdec, hGS⟩ := hC e δ hδ (u - (k : ℝ))
  have hgood : CutGoodMeas := cutGoodMeas_of hA hP (cutExistsMeas_of hC hA hP)
  refine aem_of_coding (aem_data hA hP s (u - (k : ℝ))) hG hdec
    ((hB p P e κ s).inter (hgood p P e κ s δ hδ u hu k)) (Eventually.of_forall fun q hq => ?_)
  obtain ⟨hbase, _, hcg⟩ := hq
  have hx1 : q.1.1 ∈ properCurves := hbase.1
  have hx2 : q.1.2 ∈ properCurves := hbase.2.1
  set o := obs e δ q.1 q.2 with ho
  set t := u - (k : ℝ) with ht
  have key := hGS (q.1, aux e q.1 q.2) (orderedPrefix q.1.1 t) hx1 hx2 rfl
  have hex : ∃ I, cutProp o q.1 t I := hcg.2.2.1
  have hI : cutProp o q.1 t (cut o q.1 t) := Classical.epsilon_spec hex
  have hBex : ∃ B, crossProp (cut o q.1 t) q.1 B := hI.2.2.2.2.2.2
  have hBs : crossProp (cut o q.1 t) q.1 (Classical.epsilon (crossProp (cut o q.1 t) q.1)) :=
    Classical.epsilon_spec hBex
  -- every coded solution is the chosen one
  have uniq : ∀ z, (((q.1, aux e q.1 q.2), orderedPrefix q.1.1 t), z) ∈ G →
      dec z = (((cut o q.1 t).modulus, (cut o q.1 t).driver, (cut o q.1 t).force),
        Classical.epsilon (crossProp (cut o q.1 t) q.1)) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := (key (dec z).1 (dec z).2).1 ⟨z, hz, rfl⟩
    have hI' : cutProp o q.1 t ⟨o, orderedPrefix q.1.1 t, t, (dec z).1.1, (dec z).1.2.1, (dec z).1.2.2⟩ :=
      ⟨rfl, rfl, rfl, h1, h2, h3, _, h4⟩
    obtain ⟨e1, e2⟩ := hU o q.1 t hx1 hx2 hcg _ _ _ _ hI' hI h4 hBs
    refine Prod.ext ?_ e2
    rw [← e1]
  refine ⟨?_, uniq⟩
  have hsol : Solves (obsG e δ q.1 (aux e q.1 q.2)) q.1 (orderedPrefix q.1.1 t) t
      ((cut o q.1 t).modulus, (cut o q.1 t).driver, (cut o q.1 t).force)
      (Classical.epsilon (crossProp (cut o q.1 t) q.1)) := by
    have heta : (⟨obsG e δ q.1 (aux e q.1 q.2), orderedPrefix q.1.1 t, t, (cut o q.1 t).modulus,
        (cut o q.1 t).driver, (cut o q.1 t).force⟩ : AnnularCut) = cut o q.1 t := by
      obtain ⟨h1, h2, h3, _⟩ := hI
      rw [← obs_eq, ← ho]
      generalize cut o q.1 t = I at h1 h2 h3 ⊢
      cases I
      simp only at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    obtain ⟨_, _, _, h4, h5, h6, _⟩ := hI
    unfold Solves
    simp only
    rw [heta]
    exact ⟨h4, h5, h6, hBs⟩
  obtain ⟨z, hz, _⟩ := (key _ _).2 hsol
  exact ⟨z, hz⟩

theorem crossingMeas_of (hU : CutUnique) (hC : CutCoding) (hA : AuxMeas) (hP : PrefixMeas) (hB : BaseMeas) :
    CrossingMeas := by
  intro p P e κ s δ hδ u hu k
  exact (aem_solution hU hC hA hP hB s δ hδ u hu k).snd

theorem cutMeas_of (hU : CutUnique) (hC : CutCoding) (hA : AuxMeas) (hP : PrefixMeas) (hB : BaseMeas) :
    CutMeas := by
  intro p P e κ s δ hδ u hu k
  have : IsProbabilityMeasure P := s.resampling.1
  have := s.markov
  set t := u - (k : ℝ) with ht
  have hgood : CutGoodMeas := cutGoodMeas_of hA hP (cutExistsMeas_of hC hA hP)
  have hT : NullMeasurableSet ({q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q}) (P ⊗ₘ κ) :=
    (hB p P e κ s).inter (hgood p P e κ s δ hδ u hu k)
  set ν := (P ⊗ₘ κ).restrict ({q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} ∩ {q | GoodAt e δ u k q}) with hν
  have hn := (aem_solution hU hC hA hP hB s δ hδ u hu k).fst
  have hdata := (aem_data hA hP s t).restrict (s := {q : DirectedPair × (Ray × Ray) | Base e q.1 q.2} ∩
    {q | GoodAt e δ u k q})
  have hobs : AEMeasurable (fun q : DirectedPair × (Ray × Ray) => obs e δ q.1 q.2) ν := by
    have h := (m_obs e δ hδ).comp_aemeasurable hdata.fst
    exact h
  have mk : Measurable fun a : (OuterObservation × Curve) × (ℝ × ℝ × ℝ) =>
      (⟨a.1.1, a.1.2, t, a.2.1, a.2.2.1, a.2.2.2⟩ : AnnularCut) :=
    measurable_comap_iff.2 (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_const.prodMk
      (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)))))
  have h := mk.comp_aemeasurable ((hobs.prodMk hdata.snd).prodMk hn)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem₀ hT] with q hq
  obtain ⟨_, _, hcg⟩ := hq
  have hI : cutProp (obs e δ q.1 q.2) q.1 t (cut (obs e δ q.1 q.2) q.1 t) := Classical.epsilon_spec hcg.2.2.1
  obtain ⟨h1, h2, h3, _⟩ := hI
  show (⟨obs e δ q.1 q.2, orderedPrefix q.1.1 t, t, (cut (obs e δ q.1 q.2) q.1 t).modulus,
      (cut (obs e δ q.1 q.2) q.1 t).driver, (cut (obs e δ q.1 q.2) q.1 t).force⟩ : AnnularCut) =
    cut (obs e δ q.1 q.2) q.1 t
  rw [← h2]
  generalize cut (obs e δ q.1 q.2) q.1 t = I at h1 h2 h3 ⊢
  cases I
  simp only at h1 h3 ⊢
  rw [h1, h3]


end IGBlueprint.E3
end

section
/-! `CutUnique` (node 78.1) from five named parts: the modulus, the driver up to whole turns, the force, the number of
turns, and the crossing pair. Proved here: all clauses on the cut are invariant under a joint shift of driver and force by
whole turns, and the parts give `CutUnique`. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

/-- Driver and force moved by `k` turns. -/
def turnCut (I : AnnularCut) (k : ℤ) : AnnularCut :=
  ⟨I.outer, I.stub, I.time, I.modulus, I.driver + k * fullTurn, I.force + k * fullTurn⟩

/-- The clauses of `cutProp` on the three numbers. -/
def Numbers (I : AnnularCut) : Prop := I.marked ∧ I.separated ∧ I.stubMark

/-- Same observed data. -/
def SameData (I I' : AnnularCut) : Prop := I'.outer = I.outer ∧ I'.stub = I.stub ∧ I'.time = I.time

/-! ### The five parts -/

/-- The modulus of the ring is an invariant of the region. -/
def ModulusUnique : Prop := ∀ I I' : AnnularCut, Numbers I → Numbers I' → SameData I I' → I'.modulus = I.modulus

/-- The tip is read at one height of each turn. -/
def DriverUnique : Prop := ∀ I I' : AnnularCut, Numbers I → Numbers I' → SameData I I' → I'.modulus = I.modulus →
  ∃ k : ℤ, I'.driver = I.driver + k * fullTurn

/-- The two banks of the stub meet at one height. -/
def ForceUnique : Prop := ∀ I I' : AnnularCut, Numbers I → Numbers I' → SameData I I' → I'.modulus = I.modulus →
  I'.driver = I.driver → I'.force = I.force

/-- The receiving condition fixes the number of turns. -/
def TurnUnique : Prop := ∀ (o : OuterObservation) (x : DirectedPair) (s : ℝ), x.1 ∈ properCurves →
  x.2 ∈ properCurves → CutGood o x s → ∀ (I : AnnularCut) (k : ℤ) (B B' : DirectedPair), cutProp o x s I →
  crossProp I x B → crossProp (turnCut I k) x B' → k = 0

/-- One crossing pair for one cut. -/
def PairUnique : Prop := ∀ (o : OuterObservation) (x : DirectedPair) (s : ℝ), x.1 ∈ properCurves →
  x.2 ∈ properCurves → CutGood o x s → ∀ (I : AnnularCut) (B B' : DirectedPair), cutProp o x s I →
  crossProp I x B → crossProp I x B' → B = B'

/-! ### Whole turns -/

theorem logPoint_turn (I : AnnularCut) (k : ℤ) (z : ℂ) :
    I.logPoint (z + (k : ℂ) * ((fullTurn : ℂ) * Complex.I)) = I.logPoint z := by
  have h : Complex.exp (z + (k : ℂ) * ((fullTurn : ℂ) * Complex.I) - (I.modulus : ℂ)) =
      Complex.exp (z - (I.modulus : ℂ)) := by
    have h2 : ((fullTurn : ℂ) * Complex.I) = 2 * (π : ℂ) * Complex.I := by
      simp [fullTurn]
    rw [h2, add_sub_right_comm]
    exact Complex.exp_periodic.int_mul k _
  unfold AnnularCut.logPoint
  rw [h]

theorem turn_height (y : ℝ) (k : ℤ) :
    ((y + k * fullTurn : ℝ) : ℂ) * Complex.I = (y : ℂ) * Complex.I + (k : ℂ) * ((fullTurn : ℂ) * Complex.I) := by
  push_cast
  ring

theorem marked_turn {I : AnnularCut} (h : I.marked) (k : ℤ) : (turnCut I k).marked := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, ⟨e, he, hstub, htip⟩, h9⟩ := h
  have hlp : (turnCut I k).logPoint = I.logPoint := rfl
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ⟨e, he, hstub, ?_⟩, h9⟩
  · show I.logPoint (((I.driver + k * fullTurn : ℝ) : ℂ) * Complex.I) = I.stub.finish
    rw [turn_height, logPoint_turn]
    exact h6
  · show I.force + k * fullTurn - (I.driver + k * fullTurn) ∈ Icc 0 fullTurn
    rw [add_sub_add_right_eq_sub]
    exact h7
  · set c : ℂ := (k : ℂ) * ((fullTurn : ℂ) * Complex.I) with hc
    have hre : c.re = 0 := by simp [hc]
    have hmap : Tendsto (fun w : ℂ => w - c) (𝓝[I.openStrip] ((turnCut I k).driver * Complex.I))
        (𝓝[I.openStrip] (I.driver * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hpt : ((turnCut I k).driver : ℂ) * Complex.I - c = (I.driver : ℂ) * Complex.I := by
          show ((I.driver + k * fullTurn : ℝ) : ℂ) * Complex.I - c = _
          rw [turn_height, hc, add_sub_cancel_right]
        rw [← hpt]
        exact ((continuous_sub_right c).tendsto _).mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun w hw => ?_
        show (w - c).re ∈ Ioo 0 I.modulus
        rw [Complex.sub_re, hre, sub_zero]
        exact hw
    refine (htip.comp hmap).congr fun w => ?_
    have h' : I.logPoint w = I.logPoint (w - c) := by
      conv_lhs => rw [← sub_add_cancel w c, hc]
      rw [logPoint_turn]
    show value (e.j I.time (I.logPoint (w - c))) = value (e.j I.time (I.logPoint w))
    rw [h']

theorem separated_turn {I : AnnularCut} (h : I.separated) (k : ℤ) : (turnCut I k).separated := by
  show I.force + k * fullTurn - (I.driver + k * fullTurn) ∈ Ioo 0 fullTurn
  rw [add_sub_add_right_eq_sub]
  exact h

theorem stubMark_turn {I : AnnularCut} (h : I.stubMark) (k : ℤ) : (turnCut I k).stubMark := by
  obtain ⟨m₁, m₂, ⟨c1, a1, e1, f1⟩, ⟨c2, a2, e2, f2⟩, hne⟩ := h
  set d : ℝ := k * fullTurn with hd
  have sub1 : MapsTo (fun y => y - d) (Icc (I.driver + d) (I.force + d)) (Icc I.driver I.force) :=
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have sub2 : MapsTo (fun y => y - d) (Icc (I.force + d) (I.driver + d + fullTurn))
      (Icc I.force (I.driver + fullTurn)) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hlog : ∀ y : ℝ, I.logPoint (((y - d : ℝ) : ℂ) * Complex.I) = I.logPoint ((y : ℂ) * Complex.I) := by
    intro y
    have h := turn_height (y - d) k
    rw [← hd, sub_add_cancel] at h
    rw [h, logPoint_turn]
  refine ⟨fun y => m₁ (y - d), fun y => m₂ (y - d), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact c1.comp (continuous_sub_right d).continuousOn sub1
  · exact fun y hy z hz hyz => a1 (sub1 hy) (sub1 hz) (by linarith)
  · show m₁ (I.driver + d - d) = 1
    rw [add_sub_cancel_right]
    exact e1
  · intro y hy
    refine ⟨(f1 _ (sub1 hy)).1, ?_⟩
    show I.logPoint ((y : ℂ) * Complex.I) = I.stub.run (m₁ (y - d))
    rw [← hlog]
    exact (f1 _ (sub1 hy)).2
  · exact c2.comp (continuous_sub_right d).continuousOn sub2
  · exact fun y hy z hz hyz => a2 (sub2 hy) (sub2 hz) (by linarith)
  · show m₂ (I.driver + d + fullTurn - d) = 1
    rw [show I.driver + d + fullTurn - d = I.driver + fullTurn by ring]
    exact e2
  · intro y hy
    refine ⟨(f2 _ (sub2 hy)).1, ?_⟩
    show I.logPoint ((y : ℂ) * Complex.I) = I.stub.run (m₂ (y - d))
    rw [← hlog]
    exact (f2 _ (sub2 hy)).2
  · show m₁ (I.force + d - d) ≠ m₂ (I.force + d - d) ∨ (m₁ (I.force + d - d) = 0 ∧ m₂ (I.force + d - d) = 0)
    rw [add_sub_cancel_right]
    exact hne

theorem numbers_turn {I : AnnularCut} (h : Numbers I) (k : ℤ) : Numbers (turnCut I k) :=
  ⟨marked_turn h.1 k, separated_turn h.2.1 k, stubMark_turn h.2.2 k⟩

/-! ### The root -/

theorem cutUnique_of (hM : ModulusUnique) (hD : DriverUnique) (hF : ForceUnique) (hT : TurnUnique)
    (hP : PairUnique) : CutUnique := by
  intro o x s hx1 hx2 hg I I' B B' hI hI' hB hB'
  have n : Numbers I := ⟨hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1⟩
  have n' : Numbers I' := ⟨hI'.2.2.2.1, hI'.2.2.2.2.1, hI'.2.2.2.2.2.1⟩
  have d : SameData I I' :=
    ⟨hI'.1.trans hI.1.symm, hI'.2.1.trans hI.2.1.symm, hI'.2.2.1.trans hI.2.2.1.symm⟩
  have hm := hM I I' n n' d
  obtain ⟨k, hk⟩ := hD I I' n n' d hm
  have hf : I'.force = (turnCut I k).force := hF (turnCut I k) I' (numbers_turn n k) n' d hm hk
  have he : I' = turnCut I k := by
    obtain ⟨d1, d2, d3⟩ := d
    cases I'
    unfold turnCut at hf ⊢
    simp only at d1 d2 d3 hm hk hf
    rw [d1, d2, d3, hm, hk, hf]
  have hk0 : k = 0 := hT o x s hx1 hx2 hg I k B B' hI hB (he ▸ hB')
  have hII : I' = I := by
    rw [he, hk0]
    unfold turnCut
    simp
  exact ⟨hII.symm, hP o x s hx1 hx2 hg I B B' hI hB (hII ▸ hB')⟩


end IGBlueprint.E3
end

section
/-! `TurnUnique` and `PairUnique` of the root of `CutUnique`, from two named parts: `LiftShift` (the crossing pair of a
cut whose two heights are moved by `k` turns is the old pair moved by `k` turns) and `EdgeTurn` (the disk angle of the
outer edge gains one turn over one turn). -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

/-- Part: the crossing pair follows the heights of the cut. -/
def LiftShift : Prop := ∀ (o : OuterObservation) (x : DirectedPair) (s : ℝ), x.1 ∈ properCurves →
  x.2 ∈ properCurves → CutGood o x s → ∀ (I : AnnularCut) (k : ℤ) (B B' : DirectedPair), cutProp o x s I →
  crossProp I x B → crossProp (turnCut I k) x B' →
  B' = (AnnularCut.liftShift B.1 k, AnnularCut.liftShift B.2 k)

/-- Part: the disk angle of the outer edge goes once round in one turn. -/
def EdgeTurn : Prop := ∀ I : AnnularCut, I.marked → ∀ (y : ℝ) (k : ℤ),
  I.edgeAngle (y + fullTurn * k) = I.edgeAngle y + fullTurn * k

theorem cis_turn (θ : ℝ) (n : ℤ) : cis (θ + fullTurn * n) = cis θ := by
  unfold cis fullTurn
  rw [show (((θ + 2 * π * (n : ℝ) : ℝ)) : ℂ) * Complex.I
    = (θ : ℂ) * Complex.I + (n : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A receiver of a good observation is not longer than one turn, since the other one is not empty. -/
theorem receiver_short {o : OuterObservation} (h : o.good) (j : Bool) :
    (o.receiverEnds j).2 - (o.receiverEnds j).1 ≤ fullTurn := by
  obtain ⟨-, -, -, -, -, -, -, hlt, hdis, -⟩ := h
  by_contra hc
  rw [not_le] at hc
  have hp : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  obtain ⟨c, hc1, hc2⟩ := exists_between (hlt (!j))
  set c' := toIocMod hp (o.receiverEnds j).1 c with hc'
  have hm := toIocMod_mem_Ioc hp (o.receiverEnds j).1 c
  rw [← hc'] at hm
  have h1 : c' ∈ o.receivers j := ⟨hm.1, by linarith [hm.2]⟩
  have h2 : c ∈ o.receivers (!j) := ⟨hc1, hc2⟩
  have e : cis c' = cis c := by
    have e1 : c' = c + fullTurn * ((-(toIocDiv hp (o.receiverEnds j).1 c) : ℤ) : ℝ) := by
      rw [hc', toIocMod, zsmul_eq_mul]
      push_cast
      ring
    rw [e1, cis_turn]
  have m1 : cis c ∈ cis '' o.receivers j := ⟨c', h1, e⟩
  have m2 : cis c ∈ cis '' o.receivers (!j) := ⟨c, h2, rfl⟩
  cases j
  · exact Set.disjoint_left.1 hdis m1 m2
  · exact Set.disjoint_left.1 hdis m2 m1

theorem finish_mapC (c : Curve) {g : Sph → Sph} (hg : Continuous g) : (c.map g).finish = g c.finish := by
  have hr : Continuous c.run := by
    have e : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := by
      funext t
      unfold Curve.run
      split_ifs with h h0
      · rw [projIcc_of_mem _ h]
      · rw [projIcc_of_le_left _ h0.le]; rfl
      · have h1 : 1 ≤ t := by
          by_contra hc
          exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
        rw [projIcc_of_right_le _ h1]; rfl
    rw [e]
    exact c.rep.continuous.comp continuous_projIcc
  have h : Curve.ofFun (g ∘ c.run) = Curve.ofRaw
      ⟨unitInterval.restrict (g ∘ c.run), (hg.comp hr).continuousOn.restrict⟩ :=
    N17_2Chart.ofFun_eq fun _ => rfl
  show (Curve.ofFun (g ∘ c.run)).finish = g c.finish
  rw [h, N4_3Rep.finish_ofRaw]
  rfl

theorem liftShift_zero (A : Curve) : AnnularCut.liftShift A 0 = A := by
  have e : atInfinity (deck 0) = id := by
    have h : deck 0 = id := by funext w; simp [deck]
    rw [h]
    exact OnePoint.map_id
  show Curve.ofFun (atInfinity (deck 0) ∘ A.run) = A
  rw [e, Function.id_comp]
  have h : Curve.ofFun A.run = Curve.ofRaw A.rep := by
    refine N17_2Chart.ofFun_eq fun u => ?_
    unfold Curve.run
    rw [dif_pos u.2]
  rw [h]
  exact CurveMeas.ofRaw_rep A

theorem continuous_deckInf (k : ℤ) : Continuous (atInfinity (deck k)) := by
  have h : deck k = Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I) := by
    funext w; simp [deck]
  rw [h]
  exact (Homeomorph.addRight ((fullTurn : ℂ) * (k : ℂ) * Complex.I)).onePointCongr.continuous

theorem turnUnique_of (hL : LiftShift) (hE : EdgeTurn) : TurnUnique := by
  intro o x s h1 h2 hg I k B B' hI hB hB'
  have e := hL o x s h1 h2 hg I k B B' hI hB hB'
  have hm : I.marked := hI.2.2.2.1
  have r1 : B.1.finish ∈ I.receive false := hB.1.2.1
  have r2 : B'.1.finish ∈ I.receive false := hB'.1.2.1
  obtain ⟨⟨w, -, hw⟩, u1⟩ := r1
  have hf : B'.1.finish = pt (deck k w) := by
    rw [e]
    show (B.1.map (atInfinity (deck k))).finish = _
    rw [finish_mapC _ (continuous_deckInf k), ← hw]
    rfl
  have u2 := r2.2
  rw [hf] at u2
  rw [← hw] at u1
  have him : (value (pt (deck k w))).im = (value (pt w)).im + fullTurn * k := by
    show (deck k w).im = w.im + fullTurn * k
    simp [deck]
  rw [him, hE I hm] at u2
  have short := receiver_short hm.1 false
  set a := I.edgeAngle (value (pt w)).im - fullTurn * I.outer.offsets false with ha
  have u3 : a + fullTurn * k ∈ I.outer.receivers false := by
    have : a + fullTurn * k
        = I.edgeAngle (value (pt w)).im + fullTurn * k - fullTurn * I.outer.offsets false := by
      rw [ha]; ring
    rw [this]; exact u2
  have hp : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have b1 : fullTurn * (k : ℝ) < fullTurn * 1 := by
    linarith [u1.1, u1.2, u3.1, u3.2, short]
  have b2 : fullTurn * (-1) < fullTurn * (k : ℝ) := by
    linarith [u1.1, u1.2, u3.1, u3.2, short]
  have k1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_left b1 hp.le
  have k2 : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_left b2 hp.le
  have k3 : k < 1 := by exact_mod_cast k1
  have k4 : -1 < k := by exact_mod_cast k2
  omega

theorem pairUnique_of (hL : LiftShift) : PairUnique := by
  intro o x s h1 h2 hg I B B' hI hB hB'
  have e0 : turnCut I 0 = I := by
    unfold turnCut
    rw [Int.cast_zero, zero_mul, add_zero, add_zero]
  have e := hL o x s h1 h2 hg I 0 B B' hI hB (by rw [e0]; exact hB')
  rw [e, liftShift_zero, liftShift_zero]

end IGBlueprint.E3
end

section
/-! The force of a cut is fixed by `stubMark`: `ForceUnique` of the root of `CutUnique`, from two facts. The stub of a
marked cut never runs over an earlier part of itself (capacity grows strictly along a generated ray), and the boundary
values of the ring map are constant on no arc of the inner edge. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib

namespace IGBlueprint.E3

/-! ### The stub does not retrace -/

def NoRetrace (t : Curve) : Prop := ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → ¬ t.run '' Icc c d ⊆ t.run '' Icc 0 c

def stubFn (e : PlaneRay) (T : ℝ) : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))

theorem ray_cont {e : PlaneRay} (he : e.generated) : Continuous e.η := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  exact (he (x + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith))

theorem stubFn_cont {e : PlaneRay} (he : e.generated) (T : ℝ) : ContinuousOn (stubFn e T) unitInterval := by
  set G : ℝ → ℂ := fun t => if t ≤ 0 then 0 else e.η (T + Real.log t) with hG
  have hFG : stubFn e T = pt ∘ G := by
    funext t
    simp only [stubFn, hG, Function.comp]
    split <;> rfl
  rw [hFG]
  refine (show Continuous pt from OnePoint.continuous_coe).comp_continuousOn ?_
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    have h : ContinuousWithinAt G (Ioi 0) 0 := by
      have hlog : Tendsto (fun u : ℝ => T + Real.log u) (𝓝[>] 0) atBot :=
        Filter.tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero
      have hlim := ((he 0).1).comp hlog
      have h0 : G 0 = 0 := by simp [hG]
      unfold ContinuousWithinAt
      rw [h0]
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      show e.η (T + Real.log u) = G u
      simp [hG, not_le.2 (mem_Ioi.1 hu)]
    exact (continuousWithinAt_Ioi_iff_Ici.1 h).mono fun u hu => hu.1
  · have hloc : G =ᶠ[𝓝 t] fun u => e.η (T + Real.log u) := by
      filter_upwards [isOpen_Ioi.mem_nhds h0] with u hu
      simp [hG, not_le.2 (mem_Ioi.1 hu)]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hloc.symm)
    exact (ray_cont he).continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h0.ne'))

theorem stub_clock {e : PlaneRay} (he : e.generated) (T : ℝ) :
    ∃ φ : ℝ → ℝ, MonotoneOn φ unitInterval ∧ ContinuousOn φ unitInterval ∧ MapsTo φ unitInterval unitInterval ∧
      (∀ t ∈ unitInterval, ∃ s ∈ unitInterval, φ s = t) ∧
      ∀ s ∈ unitInterval, (e.prefixTo T).run (φ s) = stubFn e T s := by
  obtain ⟨φ, h1, h2, h3, _, _, h4, h5⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists (stubFn_cont he T)
  exact ⟨φ, h1, h2, h3, h4, h5⟩

theorem noRetrace_prefix {e : PlaneRay} (he : e.generated) (T : ℝ) : NoRetrace (e.prefixTo T) := by
  intro c d hc hcd hd hsub
  obtain ⟨φ, hmono, hcont, hmaps, hsurj, hrun⟩ := stub_clock he T
  have hcI : c ∈ unitInterval := ⟨hc, hcd.le.trans hd⟩
  have hdI : d ∈ unitInterval := ⟨hc.trans hcd.le, hd⟩
  -- the last time of the ray at which the stub is at the clock `c`
  set S : Set ℝ := unitInterval ∩ φ ⁻¹' {c} with hS
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSne : S.Nonempty := by
    obtain ⟨s, hs, h⟩ := hsurj c hcI
    exact ⟨s, hs, h⟩
  have hSb : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  set a := sSup S with ha
  have haS : a ∈ S := hSc.csSup_mem hSne hSb
  obtain ⟨b, hbI, hbd⟩ := hsurj d hdI
  have hab : a < b := by
    by_contra h
    have := hmono hbI haS.1 (not_lt.1 h)
    rw [hbd, haS.2] at this
    linarith
  have hb0 : 0 < b := haS.1.1.trans_lt hab
  -- every time between `a` and `b` has a time of at most `a` at the same point
  have key : ∀ s ∈ Ioc a b, ∃ r ∈ Icc 0 a, stubFn e T r = stubFn e T s := by
    intro s hs
    have hsI : s ∈ unitInterval := ⟨haS.1.1.trans hs.1.le, hs.2.trans hbI.2⟩
    have h1 : c ≤ φ s := by
      have := hmono haS.1 hsI hs.1.le
      rwa [haS.2] at this
    have h2 : φ s ≤ d := by
      have := hmono hsI hbI hs.2
      rwa [hbd] at this
    obtain ⟨u, hu, hue⟩ := hsub ⟨φ s, ⟨h1, h2⟩, rfl⟩
    have huI : u ∈ unitInterval := ⟨hu.1, hu.2.trans hcI.2⟩
    obtain ⟨r, hrI, hru⟩ := hsurj u huI
    have hra : r ≤ a := by
      by_contra h
      have h' := hmono haS.1 hrI (not_le.1 h).le
      rw [haS.2, hru] at h'
      have : r ∈ S := ⟨hrI, by show φ r = c; rw [hru]; exact le_antisymm hu.2 h'⟩
      exact h (le_csSup hSb this)
    refine ⟨r, ⟨hrI.1, hra⟩, ?_⟩
    rw [← hrun r hrI, ← hrun s hsI, hru, hue]
  have hval : ∀ r : ℝ, 0 < r → stubFn e T r = pt (e.η (T + Real.log r)) := fun r hr => by
    simp [stubFn, not_le.2 hr]
  -- a nondegenerate interval of the ray inside its earlier trace
  set a' := if 0 < a then a else b / 2 with ha'
  have ha'0 : 0 < a' := by
    rw [ha']; split
    · assumption
    · linarith
  have ha'b : a' < b := by
    rw [ha']; split
    · exact hab
    · linarith
  have haa' : a ≤ a' := by
    rw [ha']; split
    · exact le_rfl
    · have := haS.1.1; linarith
  refine IGBlueprint.Lib.N29_1.not_retrace he (a := T + Real.log a') (b := T + Real.log b)
    (by have := Real.log_lt_log ha'0 ha'b; linarith) ?_
  rintro z ⟨τ, hτ, rfl⟩
  set s := Real.exp (τ - T) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hτs : T + Real.log s = τ := by rw [hs, Real.log_exp]; ring
  have hsa : a' ≤ s := by
    rw [hs, ← Real.exp_log ha'0]
    exact Real.exp_le_exp.2 (by linarith [hτ.1])
  have hsb : s ≤ b := by
    rw [hs, ← Real.exp_log hb0]
    exact Real.exp_le_exp.2 (by linarith [hτ.2])
  rcases eq_or_lt_of_le (haa'.trans hsa) with h | h
  · have h1 : a' = a := le_antisymm (hsa.trans h.symm.le) haa'
    have h2 : τ = T + Real.log a' := by rw [← hτs, ← h, h1]
    rw [h2]
    exact mem_insert_of_mem _ ⟨_, self_mem_Iic, rfl⟩
  · obtain ⟨r, hr, hre⟩ := key s ⟨h, hsb⟩
    rw [hval s hs0, hτs] at hre
    rcases eq_or_lt_of_le hr.1 with h0 | h0
    · rw [← h0] at hre
      have : (pt 0 : Sph) = pt (e.η τ) := by simpa [stubFn] using hre
      rw [← OnePoint.coe_injective this]
      exact mem_insert _ _
    · rw [hval r h0] at hre
      rw [← OnePoint.coe_injective hre]
      refine mem_insert_of_mem _ ⟨_, ?_, rfl⟩
      have h3 : r ≤ a' := hr.2.trans haa'
      have := Real.log_le_log h0 h3
      show T + Real.log r ≤ T + Real.log a'
      linarith

theorem stub_finite {e : PlaneRay} (he : e.generated) (T : ℝ) {u : ℝ} (hu : u ∈ unitInterval) :
    (e.prefixTo T).run u ≠ pole := by
  obtain ⟨φ, _, _, _, hsurj, hrun⟩ := stub_clock he T
  obtain ⟨s, hs, rfl⟩ := hsurj u hu
  rw [hrun s hs]
  unfold stubFn
  split <;> exact OnePoint.coe_ne_infty _

/-! ### No arc of the inner edge goes to one point -/

theorem value_inj {a b : Sph} (ha : a ≠ pole) (hb : b ≠ pole) (h : value a = value b) : a = b := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hb
  exact congrArg _ h

theorem value_contAt {a : Sph} (ha : a ≠ pole) : ContinuousAt value a := by
  obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ha
  rw [ContinuousAt, OnePoint.nhds_coe_eq, tendsto_map'_iff]
  exact tendsto_id

theorem prod_zero_factor {A : Set ℂ} (hA : IsPreconnected A) (hne : A.Nonempty) (f : ℕ → ℂ → ℂ)
    (s : Finset ℕ) (hf : ∀ k ∈ s, AnalyticOnNhd ℂ (f k) A) (h0 : ∀ z ∈ A, ∏ k ∈ s, f k z = 0) :
    ∃ k ∈ s, ∀ z ∈ A, f k z = 0 := by
  induction s using Finset.induction with
  | empty =>
    obtain ⟨z, hz⟩ := hne
    simpa using h0 z hz
  | insert k s hk ih =>
    have h1 : AnalyticOnNhd ℂ (f k) A := hf k (Finset.mem_insert_self _ _)
    have h2 : AnalyticOnNhd ℂ (fun z => ∏ j ∈ s, f j z) A := fun z hz =>
      Finset.analyticAt_fun_prod s fun j hj => hf j (Finset.mem_insert_of_mem hj) z hz
    have h3 : ∀ z ∈ A, f k z * (∏ j ∈ s, f j z) = 0 := fun z hz => by
      have h := h0 z hz
      rwa [Finset.prod_insert hk] at h
    rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero h1 h2 h3 hA with h | h
    · exact ⟨k, Finset.mem_insert_self _ _, h⟩
    · obtain ⟨j, hj, h'⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) h
      exact ⟨j, Finset.mem_insert_of_mem hj, h'⟩

theorem noArc {I : AnnularCut} (hn : Numbers I) {y1 y2 : ℝ} (h12 : y1 < y2) :
    ¬ ∀ y ∈ Icc y1 y2, I.logPoint ((y : ℂ) * Complex.I) = I.logPoint ((y1 : ℂ) * Complex.I) := by
  intro hconst
  obtain ⟨⟨hgood, _, _, hm, hext, _, _, ⟨e, he, hstub, _⟩, _⟩, _, hsm⟩ := hn
  obtain ⟨m₁, m₂, ⟨_, _, _, f1⟩, ⟨_, _, _, f2⟩, _⟩ := hsm
  set m := I.modulus with hmdef
  set r := Real.exp (-m) with hr
  set r' := Real.exp (-(m / 2)) with hr'
  have hr0 : 0 < r := Real.exp_pos _
  have hrr : r < r' := Real.exp_lt_exp.2 (by linarith)
  have hr1 : r' < 1 := by
    rw [hr', ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  set g : ℂ → ℂ := localCoord I.map with hg
  set A : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r'} with hAdef
  have hAopen : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAring : A ⊆ AnnularCut.ring m := fun z hz => ⟨hz.1, hz.2.trans hr1⟩
  have hclA : closure A ⊆ {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ r'} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hpole : pole ∉ I.region := by
    intro h
    have h1 : pole ∈ I.outer.region := h.1
    have h2 := connectedComponentIn_subset _ _ h1
    exact h2 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hgood.1⟩)
  have hfin : ∀ z ∈ AnnularCut.ring m, I.map (pt z) ≠ pole := fun z hz h =>
    hpole (h ▸ hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  -- the inner edge
  have hedge : ∀ z : ℂ, ‖z‖ = r → ∀ y0 : ℝ, ∃ y ∈ Ico y0 (y0 + fullTurn),
      z = Complex.exp ((y : ℂ) * Complex.I - (m : ℂ)) := by
    intro z hz y0
    refine ⟨toIcoMod hT y0 z.arg, toIcoMod_mem_Ico hT y0 _, ?_⟩
    have h1 : z = Complex.exp ((z.arg : ℂ) * Complex.I - (m : ℂ)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz, hr]
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : ((toIcoMod hT y0 z.arg : ℝ) : ℂ) * Complex.I - (m : ℂ) =
        ((z.arg : ℂ) * Complex.I - (m : ℂ)) + (-(toIcoDiv hT y0 z.arg) : ℤ) * (2 * (π : ℂ) * Complex.I) := by
      rw [← self_sub_toIcoDiv_zsmul hT y0 z.arg]
      simp only [zsmul_eq_mul, fullTurn]
      push_cast
      ring
    conv_lhs => rw [h1]
    rw [h2]
    exact (Complex.exp_periodic.int_mul _ _).symm
  have hinner : ∀ y : ℝ, I.map (pt (Complex.exp ((y : ℂ) * Complex.I - (m : ℂ)))) ≠ pole := by
    intro y
    set y' := toIcoMod hT I.driver y with hy'
    have hy'm := toIcoMod_mem_Ico hT I.driver y
    have hsame : I.logPoint ((y : ℂ) * Complex.I) = I.logPoint ((y' : ℂ) * Complex.I) := by
      have h : y = y' + (toIcoDiv hT I.driver y : ℤ) * fullTurn := by
        rw [hy', ← self_sub_toIcoDiv_zsmul hT I.driver y, zsmul_eq_mul]
        ring
      conv_lhs => rw [h]
      rw [turn_height, logPoint_turn]
    show I.logPoint ((y : ℂ) * Complex.I) ≠ pole
    rw [hsame]
    have hrun : ∀ u ∈ unitInterval, I.stub.run u ≠ pole := fun u hu => by
      rw [hstub]
      exact stub_finite he _ hu
    rcases le_or_gt y' I.force with h | h
    · obtain ⟨hu, h'⟩ := f1 y' ⟨hy'm.1, h⟩
      rw [h']
      exact hrun _ hu
    · obtain ⟨hu, h'⟩ := f2 y' ⟨h.le, hy'm.2.le⟩
      rw [h']
      exact hrun _ hu
  have hne_pole : ∀ z ∈ closure A, I.map (pt z) ≠ pole := by
    intro z hz
    rcases eq_or_lt_of_le (hclA hz).1 with h | h
    · obtain ⟨y, _, hy⟩ := hedge z h.symm 0
      rw [hy]
      exact hinner y
    · exact hfin z ⟨h, (hclA hz).2.trans_lt hr1⟩
  have hgc : ContinuousOn g (closure A) := by
    intro z hz
    have hmem : MapsTo pt (closure A) (closure (pt '' AnnularCut.ring m)) := fun w hw =>
      closure_mono (image_mono hAring)
        (image_closure_subset_closure_image (show Continuous pt from OnePoint.continuous_coe) ⟨w, hw, rfl⟩)
    have h1 : ContinuousWithinAt (I.map ∘ pt) (closure A) z :=
      (hext.2 _ (hmem hz)).comp (show Continuous pt from OnePoint.continuous_coe).continuousWithinAt hmem
    exact ContinuousAt.comp_continuousWithinAt (f := I.map ∘ pt) (value_contAt (hne_pole z hz)) h1
  have hgd : DifferentiableOn ℂ g A := fun z hz =>
    (hext.1.2.2.2.2 z ⟨z, hAring hz, rfl⟩ (hfin z (hAring hz))).differentiableWithinAt
  -- rotations of the arc cover the inner edge
  set δ := y2 - y1 with hδ
  have hδ0 : 0 < δ := by linarith
  set ω : ℂ := Complex.exp (-((δ : ℂ) * Complex.I)) with hω
  have hωn : ‖ω‖ = 1 := by
    rw [hω, show -((δ : ℂ) * Complex.I) = ((-δ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hrot : ∀ (k : ℕ) (z : ℂ), ‖z * ω ^ k‖ = ‖z‖ := fun k z => by
    rw [norm_mul, norm_pow, hωn, one_pow, mul_one]
  have hrotA : ∀ k : ℕ, MapsTo (fun z => z * ω ^ k) A A := fun k z hz => by
    show r < ‖z * ω ^ k‖ ∧ ‖z * ω ^ k‖ < r'
    rwa [hrot]
  set a := g (Complex.exp ((y1 : ℂ) * Complex.I - (m : ℂ))) with haa
  set f : ℕ → ℂ → ℂ := fun k z => g (z * ω ^ k) - a with hfdef
  set n := ⌈fullTurn / δ⌉₊ + 1 with hn'
  set G : ℂ → ℂ := fun z => ∏ k ∈ Finset.range n, f k z with hGdef
  have hfc : ∀ k, ContinuousOn (f k) (closure A) := fun k =>
    (hgc.comp (continuous_mul_const (ω ^ k)).continuousOn
      ((hrotA k).closure (continuous_mul_const (ω ^ k)))).sub continuousOn_const
  have hfd : ∀ k, DifferentiableOn ℂ (f k) A := fun k =>
    (hgd.comp ((differentiable_id.mul_const (ω ^ k)).differentiableOn) (hrotA k)).sub_const a
  have hGc : ContinuousOn G (closure A) := continuousOn_finsetProd _ fun k _ => hfc k
  have hGd : DifferentiableOn ℂ G A := DifferentiableOn.fun_finsetProd fun k _ => hfd k
  have hG0 : ∀ z ∈ closure A, ‖z‖ = r → G z = 0 := by
    intro z _ hz
    obtain ⟨y, hy, hze⟩ := hedge z hz y1
    set k := ⌊(y - y1) / δ⌋₊ with hk
    have hq : 0 ≤ (y - y1) / δ := div_nonneg (by linarith [hy.1]) hδ0.le
    have hk1 : (k : ℝ) * δ ≤ y - y1 := (le_div_iff₀ hδ0).1 (Nat.floor_le hq)
    have hk2 : y - y1 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ0).1 (Nat.lt_floor_add_one _)
    have hkn : k ∈ Finset.range n := by
      rw [Finset.mem_range, hn']
      refine Nat.lt_succ_of_le ((Nat.floor_le_ceil _).trans (Nat.ceil_mono ?_))
      exact div_le_div_of_nonneg_right (by linarith [hy.2]) hδ0.le
    refine Finset.prod_eq_zero hkn ?_
    have hmem : y - k * δ ∈ Icc y1 y2 := ⟨by linarith, by linarith⟩
    have hz' : z * ω ^ k = Complex.exp (((y - k * δ : ℝ) : ℂ) * Complex.I - (m : ℂ)) := by
      rw [hze, hω, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    show g (z * ω ^ k) - a = 0
    have h := congrArg value (hconst _ hmem)
    rw [sub_eq_zero, hz']
    exact h
  have hGA : ∀ z ∈ A, G z = 0 := by
    intro z hz
    have hAb : Bornology.IsBounded A :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := r')).subset fun w hw => by
        rw [mem_ball_zero_iff]; exact hw.2
    obtain ⟨M, hM⟩ := (hAb.isCompact_closure).exists_bound_of_continuousOn hGc
    have hz0 : 0 < ‖z‖ := hr0.trans hz.1
    have hbound : ∀ N : ℕ, ‖G z‖ * (r' / ‖z‖) ^ N ≤ M := by
      intro N
      have hw0 : ∀ w ∈ closure A, w ≠ 0 := fun w hw => norm_pos_iff.1 (hr0.trans_le (hclA hw).1)
      have hd : DiffContOnCl ℂ (fun w => G w * ((r' : ℂ) / w) ^ N) A := by
        refine ⟨hGd.mul (DifferentiableOn.pow (fun w hw => ?_) N),
          hGc.mul (ContinuousOn.pow (continuousOn_const.div continuousOn_id hw0) N)⟩
        exact ((differentiableAt_const _).div differentiableAt_id
          (hw0 w (subset_closure hw))).differentiableWithinAt
      have h := Complex.norm_le_of_forall_mem_frontier_norm_le hAb hd (C := M) (fun w hw => ?_)
        (subset_closure hz)
      · have hr'0 : 0 < r' := hr0.trans hrr
        rwa [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr'0.le] at h
      · rw [hAopen.frontier_eq] at hw
        have h1 := hclA hw.1
        rcases eq_or_lt_of_le h1.1 with h2 | h2
        · rw [hG0 w hw.1 h2.symm, zero_mul, norm_zero]
          exact (norm_nonneg _).trans (hM w hw.1)
        · have h3 : ‖w‖ = r' := le_antisymm h1.2 (not_lt.1 fun h => hw.2 ⟨h2, h⟩)
          have hr'0 : 0 < r' := hr0.trans hrr
          rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr'0.le, h3,
            div_self hr'0.ne', one_pow, mul_one]
          exact hM w hw.1
    by_contra hG
    have hpos : 0 < ‖G z‖ := norm_pos_iff.2 hG
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / ‖G z‖) ((one_lt_div hz0).2 hz.2)
    have h := hbound N
    rw [div_lt_iff₀ hpos] at hN
    linarith
  -- one factor vanishes, so the map is constant on the ring
  set ρ := (r + r') / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρA : ∀ z : ℂ, ‖z‖ = ρ → z ∈ A := fun z hz => by
    refine ⟨?_, ?_⟩ <;> rw [hz, hρ] <;> linarith
  have hAne : A.Nonempty := ⟨(ρ : ℂ), hρA _ (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le])⟩
  have hApc : IsPreconnected A := by
    have h : A = Complex.exp '' (Complex.reLm ⁻¹' Ioo (-m) (-(m / 2))) := by
      apply Subset.antisymm
      · intro z hz
        have hz0 : z ≠ 0 := norm_pos_iff.1 (hr0.trans hz.1)
        refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
        show (Complex.log z).re ∈ Ioo (-m) (-(m / 2))
        rw [Complex.log_re]
        have hp : 0 < ‖z‖ := norm_pos_iff.2 hz0
        refine ⟨?_, ?_⟩
        · rw [Real.lt_log_iff_exp_lt hp]; exact hz.1
        · rw [Real.log_lt_iff_lt_exp hp]; exact hz.2
      · rintro z ⟨w, hw, rfl⟩
        show r < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < r'
        rw [Complex.norm_exp]
        exact ⟨Real.exp_lt_exp.2 hw.1, Real.exp_lt_exp.2 hw.2⟩
    rw [h]
    exact (((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected).image _
      Complex.continuous_exp.continuousOn
  obtain ⟨k, _, hk⟩ := prod_zero_factor hApc hAne f (Finset.range n)
    (fun k _ => (hfd k).analyticOnNhd hAopen) hGA
  have hga : ∀ w ∈ A, g w = a := by
    intro w hw
    have hω0 : ω ^ k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hz : w / ω ^ k ∈ A := by
      have h : ‖w / ω ^ k‖ = ‖w‖ := by rw [norm_div, norm_pow, hωn, one_pow, div_one]
      show r < ‖w / ω ^ k‖ ∧ ‖w / ω ^ k‖ < r'
      rwa [h]
    have h := sub_eq_zero.1 (hk _ hz)
    rwa [div_mul_cancel₀ _ hω0] at h
  have h1 : ((ρ : ℂ)) ∈ A := hρA _ (by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le])
  have h2 : (-(ρ : ℂ)) ∈ A := hρA _ (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ0.le])
  have heq : I.map (pt (ρ : ℂ)) = I.map (pt (-(ρ : ℂ))) :=
    value_inj (hfin _ (hAring h1)) (hfin _ (hAring h2)) ((hga _ h1).trans (hga _ h2).symm)
  have h3 := hext.1.2.2.1.injOn ⟨_, hAring h1, rfl⟩ ⟨_, hAring h2, rfl⟩ heq
  have h4 : (ρ : ℂ) = -(ρ : ℂ) := OnePoint.coe_injective h3
  have h5 := congrArg Complex.re h4
  rw [Complex.neg_re, Complex.ofReal_re] at h5
  linarith

/-! ### The test on the force -/

theorem logPoint_congr {I I' : AnnularCut} (ho : I'.outer = I.outer) (hs : I'.stub = I.stub)
    (hm : I'.modulus = I.modulus) : I'.logPoint = I.logPoint := by
  cases I
  cases I'
  simp only at ho hs hm
  subst ho
  subst hs
  subst hm
  rfl

theorem force_not_lt {I I' : AnnularCut} (n : Numbers I) (n' : Numbers I') (ho : I'.outer = I.outer)
    (hs : I'.stub = I.stub) (hm : I'.modulus = I.modulus) (hd : I'.driver = I.driver)
    (hlt : I.force < I'.force) : False := by
  have hlp := logPoint_congr ho hs hm
  have hsep : I.force - I.driver ∈ Ioo 0 fullTurn := n.2.1
  have hsep' : I'.force - I'.driver ∈ Ioo 0 fullTurn := n'.2.1
  have hret : NoRetrace I.stub := by
    obtain ⟨_, _, _, _, _, _, _, ⟨e, he, hstub, _⟩, _⟩ := n.1
    rw [hstub]
    exact noRetrace_prefix he _
  obtain ⟨_, m₂, _, ⟨c2, a2, _, f2⟩, _⟩ := n.2.2
  obtain ⟨m₁, _, ⟨c1, a1, _, f1⟩, _, _⟩ := n'.2.2
  rw [hd] at c1 a1 f1 hsep'
  have s2 : Icc I.force I'.force ⊆ Icc I.force (I.driver + fullTurn) :=
    Icc_subset_Icc le_rfl (by linarith [hsep'.2])
  have s1 : Icc I.force I'.force ⊆ Icc I.driver I'.force := Icc_subset_Icc (by linarith [hsep.1]) le_rfl
  have r2 : ∀ y ∈ Icc I.force I'.force, I.logPoint ((y : ℂ) * Complex.I) = I.stub.run (m₂ y) :=
    fun y hy => (f2 y (s2 hy)).2
  have r1 : ∀ y ∈ Icc I.force I'.force, I.logPoint ((y : ℂ) * Complex.I) = I.stub.run (m₁ y) := by
    intro y hy
    have h := (f1 y (s1 hy)).2
    rwa [hlp, hs] at h
  by_cases hall : ∀ y ∈ Icc I.force I'.force, m₂ y = m₁ y
  · have hmem : I.force ∈ Icc I.force I'.force := left_mem_Icc.2 hlt.le
    refine noArc n hlt fun y hy => ?_
    have h1 : m₂ y = m₂ I.force := by
      refine le_antisymm ?_ (a2 (s2 hmem) (s2 hy) hy.1)
      rw [hall y hy, hall _ hmem]
      exact a1 (s1 hmem) (s1 hy) hy.1
    rw [r2 y hy, r2 _ hmem, h1]
  push Not at hall
  obtain ⟨y0, hy0, hne⟩ := hall
  set d := |m₂ y0 - m₁ y0| / 3 with hdd
  have hd0 : 0 < d := by
    have := abs_pos.2 (sub_ne_zero.2 hne)
    positivity
  obtain ⟨ε1, hε1, h1⟩ := Metric.continuousWithinAt_iff.1 ((c2.mono s2) y0 hy0) d hd0
  obtain ⟨ε2, hε2, h2⟩ := Metric.continuousWithinAt_iff.1 ((c1.mono s1) y0 hy0) d hd0
  set ε := min ε1 ε2 with hε
  have hε0 : 0 < ε := lt_min hε1 hε2
  set u := max I.force (y0 - ε / 2) with hu
  set v := min I'.force (y0 + ε / 2) with hv
  have huv : u < v := by
    rw [hu, hv, max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hlt, by linarith [hy0.1]⟩, ⟨by linarith [hy0.2], by linarith⟩⟩
  have hJ : Icc u v ⊆ Icc I.force I'.force := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hclose : ∀ y ∈ Icc u v, |m₂ y - m₂ y0| < d ∧ |m₁ y - m₁ y0| < d := by
    intro y hy
    have h3 : dist y y0 < ε := by
      have l1 : y0 - ε / 2 ≤ y := (le_max_right _ _).trans hy.1
      have l2 : y ≤ y0 + ε / 2 := hy.2.trans (min_le_right _ _)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have e1 := h1 (hJ hy) (h3.trans_le (min_le_left _ _))
    have e2 := h2 (hJ hy) (h3.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at e1 e2
    exact ⟨e1, e2⟩
  have hnc : ¬ ∀ y ∈ Icc u v, I.logPoint ((y : ℂ) * Complex.I) = I.logPoint ((u : ℂ) * Complex.I) :=
    noArc n huv
  push Not at hnc
  obtain ⟨w, hw, hwne⟩ := hnc
  have huI : u ∈ Icc u v := left_mem_Icc.2 huv.le
  have huw : u ≤ w := hw.1
  have hsub : Icc u w ⊆ Icc u v := Icc_subset_Icc le_rfl hw.2
  have hm2ne : m₂ u ≠ m₂ w := fun h => hwne (by rw [r2 w (hJ hw), r2 u (hJ huI), h])
  have hm1ne : m₁ u ≠ m₁ w := fun h => hwne (by rw [r1 w (hJ hw), r1 u (hJ huI), h])
  have h3d : |m₂ y0 - m₁ y0| = 3 * d := by rw [hdd]; ring
  rcases lt_or_gt_of_ne hne with hcase | hcase
  · -- `m₂ y0 < m₁ y0`: the first bank runs over the second
    rw [abs_of_neg (by linarith)] at h3d
    have hle : m₁ w ≤ m₁ u := a1 (s1 (hJ huI)) (s1 (hJ hw)) huw
    refine hret (m₁ w) (m₁ u) (f1 w (s1 (hJ hw))).1.1 (lt_of_le_of_ne hle hm1ne.symm)
      (f1 u (s1 (hJ huI))).1.2 ?_
    rintro p ⟨t, ht, rfl⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc' huw ((c1.mono s1).mono (hsub.trans hJ)) ht
    have hzJ := hsub hz
    refine ⟨m₂ z, ⟨(f2 z (s2 (hJ hzJ))).1.1, ?_⟩, ?_⟩
    · have e1 := (abs_lt.1 (hclose z hzJ).1).2
      have e2 := (abs_lt.1 (hclose w hw).2).1
      linarith
    · rw [← r2 z (hJ hzJ), ← r1 z (hJ hzJ)]
  · rw [abs_of_pos (by linarith)] at h3d
    have hle : m₂ u ≤ m₂ w := a2 (s2 (hJ huI)) (s2 (hJ hw)) huw
    refine hret (m₂ u) (m₂ w) (f2 u (s2 (hJ huI))).1.1 (lt_of_le_of_ne hle hm2ne)
      (f2 w (s2 (hJ hw))).1.2 ?_
    rintro p ⟨t, ht, rfl⟩
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc huw ((c2.mono s2).mono (hsub.trans hJ)) ht
    have hzJ := hsub hz
    refine ⟨m₁ z, ⟨(f1 z (s1 (hJ hzJ))).1.1, ?_⟩, ?_⟩
    · have e1 := (abs_lt.1 (hclose z hzJ).2).2
      have e2 := (abs_lt.1 (hclose u huI).1).1
      linarith
    · rw [← r1 z (hJ hzJ), ← r2 z (hJ hzJ)]

theorem forceUnique : ForceUnique := by
  intro I I' n n' d hm hd
  rcases lt_trichotomy I'.force I.force with h | h | h
  · exact (force_not_lt n' n d.1.symm d.2.1.symm hm.symm hd.symm h).elim
  · exact h
  · exact (force_not_lt n n' d.1 d.2.1 hm hd h).elim


end IGBlueprint.E3
end

section
/-! `ModulusUnique` of the root of `CutUnique`: two round rings `exp (-m) < |z| < 1` which are conformally equivalent have
the same `m`. For a biholomorphism `h` which keeps the two edges, the maximum principle for `h ^ p / z ^ q` gives
`|h z| = |z| ^ (m' / m)`; the exponent is then a whole number, for `h` and for its inverse. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate

open IGBlueprint.Lib

namespace IGBlueprint.E3

abbrev Rg (m : ℝ) : Set ℂ := AnnularCut.ring m

theorem rg_open (m : ℝ) : IsOpen (Rg m) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- A conformal equivalence of two rings. -/
structure Equiv2 (m m' : ℝ) (h k : ℂ → ℂ) : Prop where
  pos : 0 < m
  pos' : 0 < m'
  dh : DifferentiableOn ℂ h (Rg m)
  dk : DifferentiableOn ℂ k (Rg m')
  mh : MapsTo h (Rg m) (Rg m')
  back : MapsTo k (Rg m') (Rg m)
  kh : ∀ z ∈ Rg m, k (h z) = z
  hk : ∀ w ∈ Rg m', h (k w) = w

theorem Equiv2.symm {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) : Equiv2 m' m k h :=
  ⟨E.pos', E.pos, E.dk, E.dh, E.back, E.mh, E.hk, E.kh⟩

/-- A circular modulus makes the exponent a whole number. -/
theorem int_of_norm {m α : ℝ} (hm : 0 < m) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (Rg m))
    (hn : ∀ z ∈ Rg m, ‖h z‖ = ‖z‖ ^ α) : ∃ n : ℤ, α = n := by
  set ρ : ℝ := Real.exp (-(m / 2)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρm : Real.exp (-m) < ρ := Real.exp_lt_exp.2 (by linarith)
  have hρ1 : ρ < 1 := by
    rw [hρ, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hmem : ∀ z : ℂ, ‖z‖ = ρ → z ∈ Rg m := fun z hz => ⟨hz.symm ▸ hρm, hz.symm ▸ hρ1⟩
  have hD : ∀ z ∈ Rg m, HasDerivAt h (deriv h z) z := fun z hz =>
    (hd.differentiableAt ((rg_open m).mem_nhds hz)).hasDerivAt
  set c : ℝ → ℂ := fun t => (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) with hc
  have hcn : ∀ t, ‖c t‖ = ρ := fun t => by
    rw [hc]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcd : ∀ t : ℝ, HasDerivAt c (c t * Complex.I) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
    have h2 := (h1.cexp).const_mul (ρ : ℂ)
    rwa [← mul_assoc] at h2
  -- the logarithmic derivative is `α / z`
  have key : ∀ z ∈ Rg m, z * deriv h z = (α : ℂ) * h z := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hh0 : h z ≠ 0 := norm_pos_iff.1 (by rw [hn z hz]; exact Real.rpow_pos_of_pos hzp _)
    have radial : ∀ v : ℂ, ∀ d : ℝ, HasDerivAt (fun t : ℝ => ‖h (z * (1 + (t : ℂ) * v))‖ ^ 2) d 0 →
        d = 2 * (conj (h z) * (deriv h z * (z * v))).re := by
      intro v d hd'
      have h1 : HasDerivAt (fun t : ℝ => z * (1 + (t : ℂ) * v)) (z * v) 0 := by
        have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v
        exact (h0.const_add 1).const_mul z
      have h2 : HasDerivAt (fun t : ℝ => h (z * (1 + (t : ℂ) * v))) (deriv h z * (z * v)) 0 := by
        have h3 : HasDerivAt h (deriv h z) (z * (1 + ((0 : ℝ) : ℂ) * v)) := by simpa using hD z hz
        exact h3.comp (0 : ℝ) h1
      have h4 := h2.norm_sq
      have h5 := hd'.unique h4
      rw [h5, Complex.inner]
      simp [mul_comm]
    have hopen : ∀ v : ℂ, ∀ᶠ t : ℝ in 𝓝 0, z * (1 + (t : ℂ) * v) ∈ Rg m := by
      intro v
      have hcont : Continuous fun t : ℝ => z * (1 + (t : ℂ) * v) := by fun_prop
      exact hcont.continuousAt.preimage_mem_nhds (by simpa using (rg_open m).mem_nhds hz)
    have hsq : ‖h z‖ ^ 2 = (‖z‖ ^ α) ^ 2 := by rw [hn z hz]
    -- radial direction
    have r1 : 2 * (α * ‖h z‖ ^ 2) = 2 * (conj (h z) * (deriv h z * (z * 1))).re := by
      refine radial 1 _ ?_
      have h1 : HasDerivAt (fun t : ℝ => (‖z‖ ^ α) ^ 2 * (1 + t) ^ (2 * α)) ((‖z‖ ^ α) ^ 2 * (2 * α)) 0 := by
        have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        have h3 := h2.rpow_const (p := 2 * α) (Or.inl (by norm_num))
        simpa using h3.const_mul ((‖z‖ ^ α) ^ 2)
      rw [show 2 * (α * ‖h z‖ ^ 2) = (‖z‖ ^ α) ^ 2 * (2 * α) by rw [hsq]; ring]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hopen 1, Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht ht1
      have ht0 : 0 ≤ 1 + t := by have := mem_Ioi.1 ht1; linarith
      have h4 : ‖z * (1 + (t : ℂ) * 1)‖ = ‖z‖ * (1 + t) := by
        rw [norm_mul, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg ht0]
      rw [hn _ ht, h4, Real.mul_rpow hzp.le ht0, mul_pow, ← Real.rpow_mul_natCast ht0 α 2]
      norm_num [mul_comm]
    -- angular direction
    have r2 : (0 : ℝ) = 2 * (conj (h z) * (deriv h z * (z * Complex.I))).re := by
      refine radial Complex.I _ ?_
      have h1 : HasDerivAt (fun t : ℝ => (‖z‖ ^ α) ^ 2 * (1 + t ^ 2) ^ α) 0 0 := by
        have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 1
        have h3 := h2.rpow_const (p := α) (Or.inl (by norm_num))
        simpa using h3.const_mul ((‖z‖ ^ α) ^ 2)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hopen Complex.I] with t ht
      have ht0 : 0 ≤ 1 + t ^ 2 := by positivity
      have h4 : ‖z * (1 + (t : ℂ) * Complex.I)‖ = ‖z‖ * Real.sqrt (1 + t ^ 2) := by
        rw [norm_mul, ← Complex.ofReal_one, Complex.norm_add_mul_I]
        simp
      have h5 : (Real.sqrt (1 + t ^ 2) ^ α) ^ 2 = (1 + t ^ 2) ^ α := by
        rw [Real.rpow_pow_comm (Real.sqrt_nonneg _), Real.sq_sqrt ht0]
      rw [hn _ ht, h4, Real.mul_rpow hzp.le (Real.sqrt_nonneg _), mul_pow, h5]
    set w := conj (h z) * (deriv h z * z) with hw
    have e1 : w.re = α * ‖h z‖ ^ 2 := by
      rw [mul_one] at r1
      linarith
    have e2 : w.im = 0 := by
      have h1 : conj (h z) * (deriv h z * (z * Complex.I)) = w * Complex.I := by rw [hw]; ring
      rw [h1, Complex.mul_I_re] at r2
      linarith
    have e3 : w = conj (h z) * ((α : ℂ) * h z) := by
      have h1 : conj (h z) * ((α : ℂ) * h z) = ((α * ‖h z‖ ^ 2 : ℝ) : ℂ) := by
        rw [show conj (h z) * ((α : ℂ) * h z) = (α : ℂ) * (h z * conj (h z)) by ring, Complex.mul_conj']
        push_cast
        ring
      rw [h1]
      apply Complex.ext
      · rw [e1, Complex.ofReal_re]
      · rw [e2, Complex.ofReal_im]
    have h6 := mul_left_cancel₀ (show conj (h z) ≠ 0 by simpa using hh0) e3
    rw [mul_comm]
    exact h6
  -- once around the circle
  set G : ℝ → ℂ := fun t => h (c t) * Complex.exp (-((α : ℂ) * ((t : ℂ) * Complex.I))) with hG
  have hGd : ∀ t, HasDerivAt G 0 t := fun t => by
    have h1 : HasDerivAt (fun t => h (c t)) (deriv h (c t) * (c t * Complex.I)) t :=
      (hD _ (hmem _ (hcn t))).comp t (hcd t)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-((α : ℂ) * ((t : ℂ) * Complex.I))))
        (Complex.exp (-((α : ℂ) * ((t : ℂ) * Complex.I))) * -((α : ℂ) * Complex.I)) t := by
      have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const Complex.I
      exact ((h3.const_mul (α : ℂ)).neg).cexp
    have h4 := h1.mul h2
    refine h4.congr_deriv ?_
    have h5 := key _ (hmem _ (hcn t))
    linear_combination (Complex.exp (-((α : ℂ) * ((t : ℂ) * Complex.I))) * Complex.I) * h5
  have hconst := is_const_of_deriv_eq_zero (fun t => (hGd t).differentiableAt) (fun t => (hGd t).deriv) (2 * π) 0
  have hc2 : c (2 * π) = c 0 := by
    simp only [hc]
    push_cast
    rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]
  have hh0 : h (c 0) ≠ 0 := by
    refine norm_pos_iff.1 ?_
    rw [hn _ (hmem _ (hcn 0)), hcn]
    exact Real.rpow_pos_of_pos hρ0 _
  simp only [hG, hc2] at hconst
  have h7 : Complex.exp (-((α : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I))) = 1 := by
    refine mul_left_cancel₀ hh0 (hconst.trans ?_)
    simp
  obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 h7
  refine ⟨-n, ?_⟩
  have h8 : (-(α : ℂ)) * (2 * (π : ℂ) * Complex.I) = (n : ℂ) * (2 * (π : ℂ) * Complex.I) := by
    rw [← hn']
    push_cast
    ring
  have h9 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h8
  have h10 : -α = (n : ℝ) := by exact_mod_cast h9
  push_cast
  linarith

/-- Near an edge of the source ring, a map which keeps the side stays near the same edge of the target. -/
theorem edge_of_side {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) {a b : ℝ} (ha : Real.exp (-m') < a)
    (hb : b < 1) : ∃ r1 r2 : ℝ, Real.exp (-m) < r1 ∧ r2 < 1 ∧
      ∀ w ∈ Rg m', a ≤ ‖w‖ → ‖w‖ ≤ b → r1 ≤ ‖k w‖ ∧ ‖k w‖ ≤ r2 := by
  have h1 : Real.exp (-m) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith [E.pos])
  set K : Set ℂ := {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} with hK
  have hKsub : K ⊆ Rg m' := fun w hw => ⟨ha.trans_le hw.1, hw.2.trans_lt hb⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := b)).subset fun w hw => by
        rw [mem_closedBall_zero_iff]; exact hw.2
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨(Real.exp (-m) + 1) / 2, (Real.exp (-m) + 1) / 2, by linarith, by linarith, fun w _ h2 h3 => ?_⟩
    have : w ∈ K := ⟨h2, h3⟩
    rw [he] at this
    exact this.elim
  have hc : ContinuousOn (fun w => ‖k w‖) K := (E.dk.continuousOn.mono hKsub).norm
  obtain ⟨x, hx, hmin⟩ := hKc.exists_isMinOn hne hc
  obtain ⟨y, hy, hmax⟩ := hKc.exists_isMaxOn hne hc
  exact ⟨‖k x‖, ‖k y‖, (E.back (hKsub hx)).1, (E.back (hKsub hy)).2, fun w _ h2 h3 =>
    ⟨hmin ⟨h2, h3⟩, hmax ⟨h2, h3⟩⟩⟩

theorem collar_connected {a b : ℝ} (ha : 0 < a) : IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  rcases le_or_gt b a with hab | hab
  · have : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} = ∅ :=
      eq_empty_of_forall_notMem fun z hz => by linarith [hz.1, hz.2]
    rw [this]
    exact isPreconnected_empty
  have hb : 0 < b := ha.trans hab
  have h : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} = Complex.exp '' (Complex.reLm ⁻¹' Ioo (Real.log a) (Real.log b)) := by
    apply Subset.antisymm
    · intro z hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (ha.trans hz.1)
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      show (Complex.log z).re ∈ Ioo (Real.log a) (Real.log b)
      rw [Complex.log_re]
      exact ⟨Real.log_lt_log ha hz.1, Real.log_lt_log (norm_pos_iff.2 hz0) hz.2⟩
    · rintro z ⟨w, hw, rfl⟩
      show a < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < b
      rw [Complex.norm_exp]
      exact ⟨(Real.log_lt_iff_lt_exp ha).1 hw.1, (Real.lt_log_iff_exp_lt hb).1 hw.2⟩
  rw [h]
  exact (((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected).image _
    Complex.continuous_exp.continuousOn

/-- With the edges kept, the modulus of `h z` is the power `m' / m` of the modulus of `z`. -/
theorem norm_eq {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) {r1 r2 s : ℝ} (hs1 : Real.exp (-m') < s)
    (hs2 : s < 1) (hr1 : Real.exp (-m) < r1) (hr2 : r2 < 1)
    (hin : ∀ z ∈ Rg m, ‖z‖ < r1 → ‖h z‖ < s) (hout : ∀ z ∈ Rg m, r2 < ‖z‖ → s < ‖h z‖) :
    ∀ z ∈ Rg m, ‖h z‖ = ‖z‖ ^ (m' / m) := by
  intro z hz
  set r := Real.exp (-m) with hr
  set r' := Real.exp (-m') with hr'
  set α := m' / m with hα
  have hr0 : 0 < r := Real.exp_pos _
  have hr'0 : 0 < r' := Real.exp_pos _
  have hα0 : 0 < α := div_pos E.pos' E.pos
  have hrα : r' = r ^ α := by
    rw [hr, hr', ← Real.exp_mul, hα]
    congr 1
    field_simp [E.pos.ne']
  have hz0 : 0 < ‖z‖ := hr0.trans hz.1
  have hh : ∀ w ∈ Rg m, 0 < ‖h w‖ := fun w hw => hr'0.trans (E.mh hw).1
  -- the two edges
  have innerEdge : ∀ η > 0, ∃ δ > r, ∀ w ∈ Rg m, ‖w‖ < δ → ‖h w‖ < r' + η := by
    intro η hη
    obtain ⟨t1, t2, ht1, _, ht⟩ := edge_of_side E (a := r' + η) (b := s) (by linarith) hs2
    refine ⟨min r1 t1, lt_min hr1 ht1, fun w hw hwn => ?_⟩
    have h1 := hin w hw (hwn.trans_le (min_le_left _ _))
    by_contra hc
    have h2 := (ht (h w) (E.mh hw) (not_lt.1 hc) h1.le).1
    rw [E.kh w hw] at h2
    exact absurd (hwn.trans_le (min_le_right _ _)) (not_lt.2 h2)
  have outerEdge : ∀ η > 0, ∃ δ < 1, ∀ w ∈ Rg m, δ < ‖w‖ → 1 - η < ‖h w‖ := by
    intro η hη
    obtain ⟨t1, t2, _, ht2, ht⟩ := edge_of_side E (a := s) (b := 1 - η) hs1 (by linarith)
    refine ⟨max r2 t2, max_lt hr2 ht2, fun w hw hwn => ?_⟩
    have h1 := hout w hw ((le_max_left _ _).trans_lt hwn)
    by_contra hc
    have h2 := (ht (h w) (E.mh hw) h1.le (not_lt.1 hc)).2
    rw [E.kh w hw] at h2
    exact absurd ((le_max_right _ _).trans_lt hwn) (not_lt.2 h2)
  -- the maximum principle on a smaller ring
  have maxp : ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f (Rg m) → ∀ ε > 0, ∀ δ1 δ2 : ℝ, r < δ1 → δ2 < 1 →
      (∀ w ∈ Rg m, ‖w‖ < δ1 → ‖f w‖ ≤ 1 + ε) → (∀ w ∈ Rg m, δ2 < ‖w‖ → ‖f w‖ ≤ 1 + ε) →
      ‖f z‖ ≤ 1 + ε := by
    intro f hf ε hε δ1 δ2 h1 h2 b1 b2
    obtain ⟨a, ha1, ha2⟩ : ∃ a, r < a ∧ a < min δ1 ‖z‖ := exists_between (lt_min h1 hz.1)
    obtain ⟨b, hb1, hb2⟩ : ∃ b, max δ2 ‖z‖ < b ∧ b < 1 := exists_between (max_lt h2 hz.2)
    set A : Set ℂ := {w | a < ‖w‖ ∧ ‖w‖ < b} with hA
    have haz : a < ‖z‖ := ha2.trans_le (min_le_right _ _)
    have hbz : ‖z‖ < b := (le_max_right _ _).trans_lt hb1
    have hAo : IsOpen A :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hcl : closure A ⊆ {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} :=
      closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    have hsub : closure A ⊆ Rg m := fun w hw => ⟨ha1.trans_le (hcl hw).1, (hcl hw).2.trans_lt hb2⟩
    have hAb : Bornology.IsBounded A :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := b)).subset fun w hw => by
        rw [mem_ball_zero_iff]; exact hw.2
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hAb
      ⟨hf.mono (subset_closure.trans hsub), hf.continuousOn.mono hsub⟩ (fun w hw => ?_)
      (subset_closure (show z ∈ A from ⟨haz, hbz⟩))
    rw [hAo.frontier_eq] at hw
    have h3 := hcl hw.1
    rcases eq_or_lt_of_le h3.1 with h4 | h4
    · exact b1 w (hsub hw.1) (h4 ▸ ha2.trans_le (min_le_left _ _))
    · have h5 : ‖w‖ = b := le_antisymm h3.2 (not_lt.1 fun h6 => hw.2 ⟨h4, h6⟩)
      exact b2 w (hsub hw.1) (h5.symm ▸ (le_max_left _ _).trans_lt hb1)
  have hrz : ∀ w ∈ Rg m, w ≠ 0 := fun w hw => norm_pos_iff.1 (hr0.trans hw.1)
  have hh0 : ∀ w ∈ Rg m, h w ≠ 0 := fun w hw => norm_pos_iff.1 (hh w hw)
  -- upper bound
  have upper : ∀ p q : ℕ, (q : ℝ) ≤ α * p → ‖h z‖ ^ p ≤ ‖z‖ ^ q := by
    intro p q hpq
    have hf : DifferentiableOn ℂ (fun w => h w ^ p / w ^ q) (Rg m) :=
      (E.dh.pow p).div (differentiableOn_id.pow q) fun w hw => pow_ne_zero _ (hrz w hw)
    have hle : r' ^ p / r ^ q ≤ 1 := by
      rw [div_le_one (pow_pos hr0 _), hrα, ← Real.rpow_mul_natCast hr0.le, ← Real.rpow_natCast r q]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 (by
        rw [hr, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith [E.pos])) hpq
    have hnorm : ∀ w : ℂ, ‖h w ^ p / w ^ q‖ = ‖h w‖ ^ p / ‖w‖ ^ q := fun w => by
      rw [norm_div, norm_pow, norm_pow]
    have key : ∀ ε > 0, ‖h z ^ p / z ^ q‖ ≤ 1 + ε := by
      intro ε hε
      have c1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (r' + η) ^ p / r ^ q < 1 + ε := by
        have hc : Continuous fun η : ℝ => (r' + η) ^ p / r ^ q := by fun_prop
        refine (hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const ?_
        rw [add_zero]; linarith
      obtain ⟨η, hη1, hη2⟩ := (c1.and self_mem_nhdsWithin).exists
      obtain ⟨δ1, hδ1, b1⟩ := innerEdge η hη2
      have c2 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / t ^ q < 1 + ε := by
        have hc : ContinuousAt (fun t : ℝ => 1 / t ^ q) 1 :=
          continuousAt_const.div (continuousAt_id.pow q) (by simp)
        refine (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
        simp [hε]
      obtain ⟨t, ht1, ht2, ht3⟩ := (c2.and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
      refine maxp _ hf ε hε δ1 t hδ1 ht3 (fun w hw hwn => ?_) (fun w hw hwn => ?_)
      · rw [hnorm]
        refine le_trans ?_ hη1.le
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (b1 w hw hwn).le _)
          (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le hw.1.le _)
      · rw [hnorm]
        refine le_trans ?_ ht1.le
        exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) (E.mh hw).2.le) (pow_pos ht2 _)
          (pow_le_pow_left₀ ht2.le hwn.le _)
    have h1 : ‖h z ^ p / z ^ q‖ ≤ 1 := le_of_forall_pos_le_add key
    rw [hnorm, div_le_one (pow_pos hz0 _)] at h1
    exact h1
  have lower : ∀ p q : ℕ, α * p ≤ (q : ℝ) → ‖z‖ ^ q ≤ ‖h z‖ ^ p := by
    intro p q hpq
    have hf : DifferentiableOn ℂ (fun w => w ^ q / h w ^ p) (Rg m) :=
      (differentiableOn_id.pow q).div (E.dh.pow p) fun w hw => pow_ne_zero _ (hh0 w hw)
    have hle : r ^ q / r' ^ p ≤ 1 := by
      rw [div_le_one (pow_pos hr'0 _), hrα, ← Real.rpow_mul_natCast hr0.le, ← Real.rpow_natCast r q]
      exact Real.rpow_le_rpow_of_exponent_ge hr0 (by
        rw [hr, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith [E.pos])) hpq
    have hnorm : ∀ w : ℂ, ‖w ^ q / h w ^ p‖ = ‖w‖ ^ q / ‖h w‖ ^ p := fun w => by
      rw [norm_div, norm_pow, norm_pow]
    have key : ∀ ε > 0, ‖z ^ q / h z ^ p‖ ≤ 1 + ε := by
      intro ε hε
      have c1 : ∀ᶠ t in 𝓝[>] r, t ^ q / r' ^ p < 1 + ε := by
        have hc : Continuous fun t : ℝ => t ^ q / r' ^ p := by fun_prop
        refine ((hc.tendsto r).mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
        linarith
      obtain ⟨δ1, hδ1, hδ2⟩ := (c1.and self_mem_nhdsWithin).exists
      have c2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 1 / (1 - η) ^ p < 1 + ε ∧ η < 1 := by
        have hc : ContinuousAt (fun η : ℝ => 1 / (1 - η) ^ p) 0 :=
          continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow p) (by simp)
        refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp [hε])).and
          (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
      obtain ⟨η, ⟨hη1, hη2⟩, hη3⟩ := (c2.and self_mem_nhdsWithin).exists
      obtain ⟨t, ht1, b2⟩ := outerEdge η hη3
      refine maxp _ hf ε hε δ1 t hδ2 ht1 (fun w hw hwn => ?_) (fun w hw hwn => ?_)
      · rw [hnorm]
        refine le_trans ?_ hδ1.le
        exact div_le_div₀ (pow_nonneg (hr0.le.trans (le_of_lt hδ2)) _)
          (pow_le_pow_left₀ (norm_nonneg _) hwn.le _) (pow_pos hr'0 _)
          (pow_le_pow_left₀ hr'0.le (E.mh hw).1.le _)
      · rw [hnorm]
        refine le_trans ?_ hη1.le
        have h1 : 0 < 1 - η := by linarith
        exact div_le_div₀ zero_le_one (pow_le_one₀ (norm_nonneg _) hw.2.le) (pow_pos h1 _)
          (pow_le_pow_left₀ h1.le (b2 w hw hwn).le _)
    have h1 : ‖z ^ q / h z ^ p‖ ≤ 1 := le_of_forall_pos_le_add key
    rw [hnorm, div_le_one (pow_pos (hh z hz) _)] at h1
    exact h1
  -- pass to the limit in `p`
  have hz1 : ‖z‖ ≤ 1 := hz.2.le
  have lim : Tendsto (fun n : ℕ => α + 1 / (n : ℝ)) atTop (𝓝 α) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add α
  have lim' : Tendsto (fun n : ℕ => α - 1 / (n : ℝ)) atTop (𝓝 α) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub α
  have root : ∀ (n : ℕ), 0 < n → ∀ x : ℝ, 0 ≤ x → (x ^ n) ^ ((n : ℝ)⁻¹) = x := fun n hn x hx =>
    Real.pow_rpow_inv_natCast hx hn.ne'
  have expo : ∀ (n q : ℕ), (‖z‖ ^ q) ^ ((n : ℝ)⁻¹) = ‖z‖ ^ ((q : ℝ) / n) := fun n q => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le, div_eq_mul_inv]
  apply le_antisymm
  · have h1 : Tendsto (fun n : ℕ => ‖z‖ ^ (α - 1 / (n : ℝ))) atTop (𝓝 (‖z‖ ^ α)) :=
      (Real.continuousAt_const_rpow hz0.ne').tendsto.comp lim'
    refine ge_of_tendsto h1 ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set q := ⌊α * n⌋₊ with hq
    have hq1 : (q : ℝ) ≤ α * n := Nat.floor_le (by positivity)
    have hq2 : α * n - 1 < q := by
      have := Nat.lt_floor_add_one (α * n)
      rw [← hq] at this
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) (upper n q hq1) (inv_nonneg.2 hn'.le)
    rw [root n hn _ (norm_nonneg _), expo] at h2
    refine h2.trans (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 ?_)
    rw [le_div_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne']
    linarith
  · have h1 : Tendsto (fun n : ℕ => ‖z‖ ^ (α + 1 / (n : ℝ))) atTop (𝓝 (‖z‖ ^ α)) :=
      (Real.continuousAt_const_rpow hz0.ne').tendsto.comp lim
    refine le_of_tendsto h1 ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set q := ⌈α * n⌉₊ with hq
    have hq1 : α * n ≤ (q : ℝ) := Nat.le_ceil _
    have hq2 : (q : ℝ) < α * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 := Real.rpow_le_rpow (by positivity) (lower n q hq1) (inv_nonneg.2 hn'.le)
    rw [root n hn _ (norm_nonneg _), expo] at h2
    refine (Real.rpow_le_rpow_of_exponent_ge hz0 hz1 ?_).trans h2
    rw [div_le_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne']
    linarith

/-- With the edges kept, conformally equivalent rings are equal. -/
theorem eq_of_sides {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) {r1 r2 s : ℝ} (hs1 : Real.exp (-m') < s)
    (hs2 : s < 1) (hr1 : Real.exp (-m) < r1) (hr2 : r2 < 1)
    (hin : ∀ z ∈ Rg m, ‖z‖ < r1 → ‖h z‖ < s) (hout : ∀ z ∈ Rg m, r2 < ‖z‖ → s < ‖h z‖) : m' = m := by
  have H := norm_eq E hs1 hs2 hr1 hr2 hin hout
  have K : ∀ w ∈ Rg m', ‖k w‖ = ‖w‖ ^ (m / m') := by
    intro w hw
    have h1 := H (k w) (E.back hw)
    rw [E.hk w hw] at h1
    rw [h1, ← Real.rpow_mul (norm_nonneg _), show m' / m * (m / m') = 1 by
      field_simp [E.pos.ne', E.pos'.ne'], Real.rpow_one]
  obtain ⟨a, ha⟩ := int_of_norm E.pos E.dh H
  obtain ⟨b, hb⟩ := int_of_norm E.pos' E.dk K
  have ha0 : (0 : ℝ) < a := ha ▸ div_pos E.pos' E.pos
  have hb0 : (0 : ℝ) < b := hb ▸ div_pos E.pos E.pos'
  have hab : (a : ℝ) * b = 1 := by
    rw [← ha, ← hb]
    field_simp [E.pos.ne', E.pos'.ne']
  have hab' : a * b = 1 := by exact_mod_cast hab
  have ha1 : a = 1 := by
    have h1 : 0 < a := by exact_mod_cast ha0
    exact Int.eq_one_of_mul_eq_one_right h1.le hab'
  rw [ha1, Int.cast_one, div_eq_one_iff_eq E.pos.ne'] at ha
  exact ha

/-- Conformally equivalent rings are equal. -/
theorem ring_unique {m m' : ℝ} {h k : ℂ → ℂ} (E : Equiv2 m m' h k) : m' = m := by
  set r := Real.exp (-m) with hr
  set r' := Real.exp (-m') with hr'
  set s := Real.exp (-(m' / 2)) with hs
  have hr0 : 0 < r := Real.exp_pos _
  have hr'0 : 0 < r' := Real.exp_pos _
  have hs1 : r' < s := Real.exp_lt_exp.2 (by linarith [E.pos'])
  have hs2 : s < 1 := by
    rw [hs, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith [E.pos'])
  have hs0 : 0 < s := hr'0.trans hs1
  have hss : s * s = r' := by
    rw [hs, hr', ← Real.exp_add]
    congr 1
    ring
  obtain ⟨r1, r2, hr1, hr2, hmid⟩ := edge_of_side E (a := s) (b := s) hs1 hs2
  have hrr : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith [E.pos])
  set U : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < min r1 1} with hU
  set V : Set ℂ := {z | max r2 r < ‖z‖ ∧ ‖z‖ < 1} with hV
  have hUsub : U ⊆ Rg m := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩
  have hVsub : V ⊆ Rg m := fun z hz => ⟨(le_max_right _ _).trans_lt hz.1, hz.2⟩
  -- the middle circle of the target is not reached from the collars
  have off : ∀ z ∈ Rg m, ‖z‖ < r1 ∨ r2 < ‖z‖ → ‖h z‖ ≠ s := by
    intro z hz h1 h2
    have h3 := hmid (h z) (E.mh hz) h2.ge h2.le
    rw [E.kh z hz] at h3
    rcases h1 with h1 | h1
    · exact absurd h3.1 (not_le.2 h1)
    · exact absurd h3.2 (not_le.2 h1)
  have side : ∀ W : Set ℂ, IsPreconnected W → W ⊆ Rg m → (∀ z ∈ W, ‖h z‖ ≠ s) →
      (∀ z ∈ W, ‖h z‖ < s) ∨ (∀ z ∈ W, s < ‖h z‖) := by
    intro W hW hsub hne
    by_contra hc
    rw [not_or] at hc
    push Not at hc
    obtain ⟨⟨a, ha, has⟩, ⟨b, hb, hbs⟩⟩ := hc
    obtain ⟨c, hc1, hc2⟩ := hW.intermediate_value hb ha ((E.dh.continuousOn.mono hsub).norm) ⟨hbs, has⟩
    exact hne c hc1 hc2
  have hUc := side U (collar_connected hr0) hUsub fun z hz =>
    off z (hUsub hz) (Or.inl (hz.2.trans_le (min_le_left _ _)))
  have hVc := side V (collar_connected (lt_max_of_lt_right hr0)) hVsub fun z hz =>
    off z (hVsub hz) (Or.inr ((le_max_left _ _).trans_lt hz.1))
  have memU : ∀ z ∈ Rg m, ‖z‖ < r1 → z ∈ U := fun z hz h1 => ⟨hz.1, lt_min h1 hz.2⟩
  have memV : ∀ z ∈ Rg m, r2 < ‖z‖ → z ∈ V := fun z hz h1 => ⟨max_lt h1 hz.1, hz.2⟩
  -- the two collars go to different sides
  obtain ⟨t1, t2, ht1, ht2, hmid2⟩ := edge_of_side E.symm (a := min r1 ((r + 1) / 2))
    (b := max r2 ((r + 1) / 2)) (lt_min hr1 (by linarith)) (max_lt hr2 (by linarith))
  have mid : ∀ z ∈ Rg m, ¬ ‖z‖ < r1 → ¬ r2 < ‖z‖ → t1 ≤ ‖h z‖ ∧ ‖h z‖ ≤ t2 := fun z hz h1 h2 =>
    hmid2 z hz ((min_le_left _ _).trans (not_lt.1 h1)) ((not_lt.1 h2).trans (le_max_left _ _))
  have far : ∀ x : ℝ, r' < x → x < 1 → ∃ z ∈ Rg m, ‖h z‖ = x := by
    intro x h1 h2
    have hx : (x : ℂ) ∈ Rg m' := by
      show r' < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_of_nonneg (hr'0.trans h1).le]
      exact ⟨h1, h2⟩
    refine ⟨k x, E.back hx, ?_⟩
    rw [E.hk _ hx, Complex.norm_real, Real.norm_of_nonneg (hr'0.trans h1).le]
  have not_both_low : (∀ z ∈ U, ‖h z‖ < s) → (∀ z ∈ V, ‖h z‖ < s) → False := by
    intro a b
    obtain ⟨x, hx1, hx2⟩ : ∃ x, max s t2 < x ∧ x < 1 := exists_between (max_lt hs2 ht2)
    obtain ⟨z, hz, he⟩ := far x (hs1.trans ((le_max_left _ _).trans_lt hx1)) hx2
    have hsx : s < ‖h z‖ := he ▸ (le_max_left _ _).trans_lt hx1
    by_cases h1 : ‖z‖ < r1
    · exact absurd (a z (memU z hz h1)) (not_lt.2 hsx.le)
    by_cases h2 : r2 < ‖z‖
    · exact absurd (b z (memV z hz h2)) (not_lt.2 hsx.le)
    exact absurd (mid z hz h1 h2).2 (not_le.2 (he ▸ (le_max_right _ _).trans_lt hx1))
  have not_both_high : (∀ z ∈ U, s < ‖h z‖) → (∀ z ∈ V, s < ‖h z‖) → False := by
    intro a b
    have ht1' : r' < t1 := ht1
    obtain ⟨x, hx1, hx2⟩ : ∃ x, r' < x ∧ x < min s t1 := exists_between (lt_min hs1 ht1')
    obtain ⟨z, hz, he⟩ := far x hx1 ((hx2.trans_le (min_le_left _ _)).trans hs2)
    have hsx : ‖h z‖ < s := he ▸ hx2.trans_le (min_le_left _ _)
    by_cases h1 : ‖z‖ < r1
    · exact absurd (a z (memU z hz h1)) (not_lt.2 hsx.le)
    by_cases h2 : r2 < ‖z‖
    · exact absurd (b z (memV z hz h2)) (not_lt.2 hsx.le)
    exact absurd (mid z hz h1 h2).1 (not_le.2 (he ▸ hx2.trans_le (min_le_right _ _)))
  rcases hUc with a | a <;> rcases hVc with b | b
  · exact (not_both_low a b).elim
  · exact eq_of_sides E hs1 hs2 hr1 hr2 (fun z hz h1 => a z (memU z hz h1)) fun z hz h1 => b z (memV z hz h1)
  · -- the edges are exchanged: compose with the inversion of the target
    set c : ℂ → ℂ := fun w => (r' : ℂ) / w with hc
    have hcn : ∀ w : ℂ, ‖c w‖ = r' / ‖w‖ := fun w => by
      rw [hc]
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hr'0.le]
    have hcm : MapsTo c (Rg m') (Rg m') := fun w hw => by
      have hw0 : 0 < ‖w‖ := hr'0.trans hw.1
      refine ⟨?_, ?_⟩
      · show r' < ‖c w‖
        rw [hcn, lt_div_iff₀ hw0]
        nlinarith [hw.2]
      · show ‖c w‖ < 1
        rw [hcn, div_lt_one hw0]
        exact hw.1
    have hcc : ∀ w ∈ Rg m', c (c w) = w := fun w _ => by
      rw [hc]
      exact div_div_cancel₀ (Complex.ofReal_ne_zero.2 hr'0.ne')
    have hcd : DifferentiableOn ℂ c (Rg m') := fun w hw =>
      ((differentiableAt_const _).div differentiableAt_id
        (norm_pos_iff.1 (hr'0.trans hw.1))).differentiableWithinAt
    have E' : Equiv2 m m' (c ∘ h) (k ∘ c) :=
      ⟨E.pos, E.pos', hcd.comp E.dh E.mh, E.dk.comp hcd hcm, hcm.comp E.mh, E.back.comp hcm,
        fun z hz => by show k (c (c (h z))) = z; rw [hcc _ (E.mh hz), E.kh z hz],
        fun w hw => by show c (h (k (c w))) = w; rw [E.hk _ (hcm hw), hcc w hw]⟩
    refine eq_of_sides E' (s := s) hs1 hs2 hr1 hr2 (fun z hz h1 => ?_) (fun z hz h1 => ?_)
    · have h2 := a z (memU z hz h1)
      have h3 : 0 < ‖h z‖ := hr'0.trans (E.mh hz).1
      show ‖c (h z)‖ < s
      rw [hcn, div_lt_iff₀ h3, ← hss]
      exact mul_lt_mul_of_pos_left h2 hs0
    · have h2 := b z (memV z hz h1)
      have h3 : 0 < ‖h z‖ := hr'0.trans (E.mh hz).1
      show s < ‖c (h z)‖
      rw [hcn, lt_div_iff₀ h3, ← hss]
      exact mul_lt_mul_of_pos_left h2 hs0
  · exact (not_both_high a b).elim

/-! ### The modulus of a cut -/

theorem ring_chart {I : AnnularCut} (hn : Numbers I) :
    InjOn (localCoord I.map) (Rg I.modulus) ∧ DifferentiableOn ℂ (localCoord I.map) (Rg I.modulus) ∧
      localCoord I.map '' Rg I.modulus = value '' I.region ∧ pole ∉ I.region ∧ 0 < I.modulus := by
  obtain ⟨⟨hgood, _, _, hm, hext, _⟩, _, _⟩ := hn
  have hpole : pole ∉ I.region := by
    intro h
    have h2 := connectedComponentIn_subset _ _ h.1
    exact h2 (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, hgood.1⟩)
  have hfin : ∀ z ∈ Rg I.modulus, I.map (pt z) ≠ pole := fun z hz h =>
    hpole (h ▸ hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
  refine ⟨fun a ha b hb hab => ?_, fun z hz => ?_, ?_, hpole, hm⟩
  · have h := value_inj (hfin a ha) (hfin b hb) hab
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h)
  · exact (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt
  · apply Subset.antisymm
    · rintro w ⟨z, hz, rfl⟩
      exact ⟨_, hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩, rfl⟩
    · rintro w ⟨x, hx, rfl⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hext.1.2.2.1.surjOn hx
      exact ⟨z, hz, rfl⟩

theorem modulusUnique : ModulusUnique := by
  intro I I' n n' d
  obtain ⟨hi, hd, him, _, hm⟩ := ring_chart n
  obtain ⟨hi', hd', him', _, hm'⟩ := ring_chart n'
  have hreg : I'.region = I.region := by
    unfold AnnularCut.region AnnularCut.fill
    rw [d.1, d.2.1]
  rw [hreg] at him'
  set g := localCoord I.map with hg
  set g' := localCoord I'.map with hg'
  set A := Rg I.modulus with hA
  set A' := Rg I'.modulus with hA'
  have himg : g '' A = g' '' A' := him.trans him'.symm
  have m1 : MapsTo g A (g' '' A') := fun z hz => himg ▸ mem_image_of_mem g hz
  have m2 : MapsTo g' A' (g '' A) := fun z hz => himg.symm ▸ mem_image_of_mem g' hz
  refine ring_unique (m := I.modulus) (m' := I'.modulus) (h := Function.invFunOn g' A' ∘ g)
    (k := Function.invFunOn g A ∘ g') ⟨hm, hm', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv (rg_open _) hd' hi').comp hd m1
  · exact (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv (rg_open _) hd hi).comp hd' m2
  · exact fun z hz => Function.invFunOn_mem (m1 hz)
  · exact fun z hz => Function.invFunOn_mem (m2 hz)
  · intro z hz
    have h1 : g' (Function.invFunOn g' A' (g z)) = g z := Function.invFunOn_eq (m1 hz)
    show Function.invFunOn g A (g' (Function.invFunOn g' A' (g z))) = z
    rw [h1]
    exact hi.leftInvOn_invFunOn hz
  · intro z hz
    have h1 : g (Function.invFunOn g A (g' z)) = g' z := Function.invFunOn_eq (m2 hz)
    show Function.invFunOn g' A' (g (Function.invFunOn g A (g' z))) = z
    rw [h1]
    exact hi'.leftInvOn_invFunOn hz


end IGBlueprint.E3
end

section
/-! Copies of a few chart facts and of the edge lemma of a ring map. The library files that hold them reach data modules
whose names collide with those used here, so they cannot be imported. -/

set_option autoImplicit false
noncomputable section

open Set Metric Complex Filter Topology TopologicalSpace
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Ring
open scoped Topology Real

namespace IGBlueprint.E3.Cp

/-- the closed ring -/
def cAnn (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

theorem subset_closure_ann {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : cAnn a ⊆ closure (ann a) := by
  intro z hz
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le ha0 hz.1
  set u : ℂ := z / (‖z‖ : ℂ) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le, div_self hz0.ne']
  have hzu : (‖z‖ : ℂ) * u = z := by
    rw [hu, mul_div_cancel₀]
    exact_mod_cast hz0.ne'
  have hr : ‖z‖ ∈ closure (Ioo a 1) := by
    rw [closure_Ioo ha1.ne]; exact hz
  have hmaps : MapsTo (fun r : ℝ => (r : ℂ) * u) (Ioo a 1) (ann a) := by
    intro r hr
    have : ‖(r : ℂ) * u‖ = r := by
      rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (ha0.trans hr.1))]
    exact ⟨this.symm ▸ hr.1, this.symm ▸ hr.2⟩
  have := map_mem_closure (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * u) hr hmaps
  simpa only [hzu] using this

/-- The stub with its holes, seen from the pole. -/
def stubFill (S : Curve) : Set Sph := (connectedComponentIn S.traceᶜ pole)ᶜ

/-- The stub with its holes, in the outer disk coordinate. -/
def chartSet (M : OuterObservation) (S : Curve) : Set ℂ :=
  {u | u ∈ ball (0 : ℂ) 1 ∧ M.diskChart (pt u) ∈ stubFill S}

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

theorem isClosed_stubFill (S : Curve) : IsClosed (stubFill S) := by
  have h : IsClosed S.trace := (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run
      S)).isClosed
  exact (h.isOpen_compl.connectedComponentIn).isClosed_compl

variable {M : OuterObservation} {S : Curve}

theorem chart_extended (hM : M.good) : Extended M.diskChart disc M.region := hM.2.2.2.1

theorem pole_notMem_region (hM : M.good) : pole ∉ M.region := by
  intro h
  refine (connectedComponentIn_subset _ _ h) (Or.inl ?_)
  exact ⟨1, unitInterval.one_mem, hM.1⟩

theorem chart_mem (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : M.diskChart (pt u) ∈ M.region :=
  (chart_extended hM).1.2.2.1.mapsTo (mem_image_of_mem _ hu)

theorem chart_ne (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) : M.diskChart (pt u) ≠ pole :=
  fun h => pole_notMem_region hM (h ▸ chart_mem hM hu)

theorem chart_inj (hM : M.good) : InjOn (fun u => M.diskChart (pt u)) (ball 0 1) :=
    fun x hx y hy h =>
  OnePoint.coe_injective ((chart_extended hM).1.2.2.1.injOn (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) h)

theorem chart_inverse (hM : M.good) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    InverseOn M.diskChart disc (M.diskChart (pt u)) = pt u := by
  have h : ∃ x, x ∈ disc ∧ M.diskChart x = M.diskChart (pt u) := ⟨pt u, mem_image_of_mem _ hu, rfl⟩
  have := Classical.epsilon_spec h
  exact (chart_extended hM).1.2.2.1.injOn this.1 (mem_image_of_mem _ hu) this.2

theorem image_chart (hM : M.good) (hF : stubFill S ⊆ M.region) :
    (fun u => M.diskChart (pt u)) '' (ball 0 1 \ chartSet M S) = M.region \ stubFill S := by
  apply Subset.antisymm
  · rintro _ ⟨u, ⟨hu, huK⟩, rfl⟩
    exact ⟨chart_mem hM hu, fun h => huK ⟨hu, h⟩⟩
  · rintro x ⟨hx, hxF⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := (chart_extended hM).1.2.2.1.surjOn hx
    exact ⟨u, ⟨hu, fun h => hxF h.2⟩, rfl⟩

theorem closure_ring {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : closure (pt '' ann r) = pt '' cAnn r :=
    by
  have hc : IsCompact (cAnn r) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) ?_
    exact fun z hz => mem_closedBall_zero_iff.2 hz.2
  refine Subset.antisymm (closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
    (hc.image OnePoint.continuous_coe).isClosed) ?_
  exact (image_mono (subset_closure_ann hr0 hr1)).trans
    (image_closure_subset_closure_image OnePoint.continuous_coe)

theorem edges {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKb : K ⊆ ball 0 1) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ann r)) (hi : InjOn k (ann r))
    (him : k '' ann r = ball 0 1 \ K) (hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε := by
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm1 : ‖m‖ < 1 := mem_ball_zero_iff.1 (hKb hm)
  set g := Function.invFunOn k (ann r) with hg
  have hgc : ContinuousOn g (ball 0 1 \ K) :=
    him ▸ (differentiableOn_invFunOn (isOpen_ann r) hk hi).continuousOn
  have hgk : ∀ z ∈ ann r, g (k z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hcomp : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball 0 1 \ K → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ z ∈ ann r, k z ∈ Q → z ∈ mid r δ := by
    intro Q hQ hQs δ₀ hδ₀
    have hc : IsCompact (g '' Q) := hQ.image_of_continuousOn (hgc.mono hQs)
    have hsub : g '' Q ⊆ ann r := by
      rintro _ ⟨w, hw, rfl⟩
      have : w ∈ k '' ann r := him ▸ hQs hw
      exact Function.invFunOn_mem this
    obtain ⟨δ, hδ, hle, h⟩ := subset_mid hr hc hsub hδ₀
    exact ⟨δ, hδ, hle, fun z hz hzQ => h ⟨k z, hzQ, hgk z hz⟩⟩
  have hsplit : ∀ η : ℝ, ‖m‖ < η → η < 1 → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ z ∈ ann r, 1 - δ < ‖z‖ → η < ‖k z‖) ∧ ∀ z ∈ ann r, ‖z‖ < r + δ → ‖k z‖ < η := by
    intro η hmη hη δ₀ hδ₀
    have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) hmη
    have hS : IsCompact (sphere (0 : ℂ) η) := isCompact_sphere _ _
    have hSs : sphere (0 : ℂ) η ⊆ ball 0 1 \ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_ball_zero_iff.2 (hw ▸ hη), fun hwK => ?_⟩
      have h1 : ‖w‖ ≤ ‖m‖ := hmax hwK
      linarith
    obtain ⟨δ, hδ, hle, hmid⟩ := hcomp _ hS hSs (min δ₀ ((1 - r) / 3))
      (lt_min hδ₀ (by linarith))
    have hδr : δ ≤ (1 - r) / 3 := hle.trans (min_le_right _ _)
    refine ⟨δ, hδ, hle.trans (min_le_left _ _), ?_⟩
    set Co : Set ℂ := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1} with hCo
    set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + δ} with hCi
    have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hsplit' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ann r → (∀ z ∈ S, z ∉ mid r δ) →
        (∀ z ∈ S, ‖k z‖ < η) ∨ ∀ z ∈ S, η < ‖k z‖ := by
      intro S hS hSA hSm
      have hc : IsPreconnected (k '' S) := hS.image k (hk.continuousOn.mono hSA)
      have hd : Disjoint {w : ℂ | ‖w‖ < η} {w : ℂ | η < ‖w‖} :=
        disjoint_left.2 fun w (h1 : ‖w‖ < η) (h2 : η < ‖w‖) => lt_irrefl _ (h1.trans h2)
      have hcov : k '' S ⊆ {w : ℂ | ‖w‖ < η} ∪ {w : ℂ | η < ‖w‖} := by
        rintro _ ⟨z, hz, rfl⟩
        rcases lt_trichotomy ‖k z‖ η with h | h | h
        · exact Or.inl h
        · exact absurd (hmid z (hSA hz) (mem_sphere_zero_iff_norm.2 h)) (hSm z hz)
        · exact Or.inr h
      rcases hc.subset_or_subset (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt continuous_const continuous_norm) hd hcov with h | h
      · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
      · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩
    have hout : ∀ z ∈ Co, η < ‖k z‖ := by
      rcases hsplit' Co (isPreconnected_ring (by linarith)) hCoA
        (fun z hz hzm => absurd hz.1 (not_lt.2 hzm.2)) with h | h
      · exfalso
        have := neBot_one hr
        have h1 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
          hbase.norm.eventually (lt_mem_nhds (by rw [norm_one]; exact hη))
        have h2 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - δ < ‖z‖ :=
          eventually_nhdsWithin_of_eventually_nhds
            (continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1 : ℂ)‖ by rw [norm_one]; linarith)))
        obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact absurd hz1 (not_lt.2 (h z ⟨hz2, hzA.2⟩).le)
      · exact h
    have hin : ∀ z ∈ Ci, ‖k z‖ < η := by
      rcases hsplit' Ci (isPreconnected_ring hr0.le) hCiA
        (fun z hz hzm => absurd hz.2 (not_lt.2 hzm.1)) with h | h
      · exact h
      exfalso
      have hc : IsCompact (k '' mid r δ) :=
        (isCompact_mid r δ hδ).image_of_continuousOn (hk.continuousOn.mono (mid_subset hδ))
      have hsub : ball (0 : ℂ) η \ K ⊆ k '' mid r δ := by
        rintro w ⟨hw, hwK⟩
        rw [mem_ball_zero_iff] at hw
        have : w ∈ k '' ann r := him ▸ ⟨mem_ball_zero_iff.2 (hw.trans hη), hwK⟩
        obtain ⟨z, hz, rfl⟩ := this
        refine ⟨z, ?_, rfl⟩
        by_contra hzm
        have h1 : ¬1 - δ < ‖z‖ := fun h1 => absurd (hout z ⟨h1, hz.2⟩) (not_lt.2 hw.le)
        have h2 : ¬‖z‖ < r + δ := fun h2 => absurd (h z ⟨hz.1, h2⟩) (not_lt.2 hw.le)
        exact hzm ⟨not_lt.1 h2, not_lt.1 h1⟩
      obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hpη : ‖p‖ < η := lt_of_le_of_lt (hmax hp) hmη
      have hcl : p ∈ closure (ball (0 : ℂ) η \ K) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set t := min (ε / 2) ((η - ‖p‖) / 2) with ht
        have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
        have ht1 : t ≤ ε / 2 := min_le_left _ _
        have ht2 : t ≤ (η - ‖p‖) / 2 := min_le_right _ _
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨p + t, ⟨?_, fun hpK => ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have := norm_add_le p (t : ℂ)
          rw [htn] at this
          linarith
        · have : (p + (t : ℂ)).re ≤ p.re := hpmax hpK
          rw [Complex.add_re, Complex.ofReal_re] at this
          linarith
        · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, htn]
          linarith
      have := closure_minimal hsub hc.isClosed hcl
      obtain ⟨z, hz, rfl⟩ := this
      have : k z ∈ ball 0 1 \ K := him ▸ mem_image_of_mem k (mid_subset hδ hz)
      exact this.2 hp
    exact ⟨fun z hz h => hout z ⟨h, hz.2⟩, fun z hz h => hin z ⟨hz.1, h⟩⟩
  constructor
  · intro ε hε
    set η := max (1 - ε) ((‖m‖ + 1) / 2) with hη
    have h1 : ‖m‖ < η := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : η < 1 := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, -, ho, -⟩ := hsplit η h1 h2 1 one_pos
    exact ⟨δ, hδ, fun z hz h => lt_of_le_of_lt (le_max_left _ _) (ho z hz h)⟩
  · intro ε hε
    set η := (‖m‖ + 1) / 2 with hη
    have h1 : ‖m‖ < η := by rw [hη]; linarith
    have h2 : η < 1 := by rw [hη]; linarith
    set Q : Set ℂ := closedBall 0 η ∩ {w | ∀ p ∈ K, ε ≤ ‖w - p‖} with hQ
    have hQc : IsCompact Q := by
      refine (isCompact_closedBall _ _).inter_right ?_
      have : {w : ℂ | ∀ p ∈ K, ε ≤ ‖w - p‖} = ⋂ p ∈ K, {w : ℂ | ε ≤ ‖w - p‖} := by
        ext w
        simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hQs : Q ⊆ ball 0 1 \ K := by
      rintro w ⟨hw, hwf⟩
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hw h2), fun hwK => ?_⟩
      have := hwf w hwK
      rw [sub_self, norm_zero] at this
      linarith
    obtain ⟨d, hd, -, hmid⟩ := hcomp Q hQc hQs 1 one_pos
    obtain ⟨δ, hδ, hle, -, hin⟩ := hsplit η h1 h2 d hd
    refine ⟨δ, hδ, fun z hz h => ?_⟩
    by_contra hcon
    have hQz : k z ∈ Q := by
      refine ⟨mem_closedBall_zero_iff.2 (hin z hz h).le, fun p hp => ?_⟩
      exact not_lt.1 fun h' => hcon ⟨p, hp, h'⟩
    exact absurd h (not_lt.2 ((add_le_add_right hle r).trans (hmid z hz hQz).1))


end IGBlueprint.E3.Cp
end

section
/-! `DriverUnique` of the root of `CutUnique`. Two cuts with the same outer datum, stub, time and modulus have the same ring
map. Their two rays have the same chain up to the time of the cut, hence the same exterior map and the same driver mod one
turn. The ring map read through that exterior map moves strictly monotonically along the inner circle. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real Classical

open IGBlueprint.Lib IGBlueprint.E3.Cp
open IGBlueprint.Lib.N79_1Ring (ann)

namespace IGBlueprint.E3

/-! ### The driver of a ray is fixed by its chain up to a time -/

theorem trace_of_eqOn {e e' : PlaneRay} {T s : ℝ} (h : EqOn e.η e'.η (Iic T)) (hs : s ≤ T) :
    e.trace s = e'.trace s := by
  unfold PlaneRay.trace
  rw [image_congr (h.mono (Iic_subset_Iic.2 hs))]

theorem inv_of_eqOn {e e' : PlaneRay} {T s : ℝ} (h : EqOn e.η e'.η (Iic T)) (hs : s ≤ T) :
    e.inv s = e'.inv s := by
  unfold PlaneRay.inv
  rw [trace_of_eqOn h hs]

/-- Two radial chains with the same maps up to a positive time have the same driver at time `0`. -/
theorem cis_eq_local {W W' : Angle} (hW : ∀ t, diskGenerated W t) (hW' : ∀ t, diskGenerated W' t) {δ : ℝ≥0}
    (hδ : 0 < δ) (h : ∀ t ≤ δ, EqOn (radialInv W t) (radialInv W' t) D) : cis (-W 0) = cis (-W' 0) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W δ, z ≠ 0 := by
    have hinj := (hW δ).2.2.1.injOn
    have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1 / 2 : ℂ) ∈ D := by
      show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    by_cases hc : radialInv W δ 0 = 0
    · refine ⟨radialInv W δ (1 / 2), (hW δ).2.2.1.mapsTo h2, fun h' => ?_⟩
      have := hinj h2 h0 (h'.trans hc.symm)
      norm_num at this
    · exact ⟨radialInv W δ 0, (hW δ).2.2.1.mapsTo h0, hc⟩
  obtain ⟨y, hy⟩ := hz
  obtain ⟨y', hy'⟩ := (IGBlueprint.Lib.N24_5.radialMap_eq_of_inv (hW δ) (hW' δ) (h δ le_rfl) ⟨y, hy⟩).1
  have hyy : EqOn y y' (Icc 0 (δ : ℝ)) := by
    intro u hu
    set t : ℝ≥0 := ⟨u, hu.1⟩
    have ht : t ≤ δ := by show u ≤ (δ : ℝ); exact hu.2
    have h1 := IGBlueprint.Lib.N21_3.radialMap_eq_of_le hy ht
    have h2 := IGBlueprint.Lib.N21_3.radialMap_eq_of_le hy' ht
    have hd := (IGBlueprint.Lib.N24_5.radialMap_eq_of_inv (hW t) (hW' t) (h t ht)
      ⟨y, IGBlueprint.Lib.N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hmem : (0 : ℝ) ∈ Icc 0 (δ : ℝ) := ⟨le_rfl, δ.2⟩
  have d1 := hy.2.2 0 hmem
  have d2 := (hy'.2.2 0 hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (δ : ℝ)) 0 :=
    uniqueDiffOn_Icc (show (0 : ℝ) < (δ : ℝ) by exact_mod_cast hδ) 0 hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, hy.1, Real.toNNReal_zero] at heq
  have hq := mul_left_cancel₀ hz0 heq
  have hzD : ‖z‖ < 1 := by
    have : z ∈ Metric.ball (0 : ℂ) 1 := IGBlueprint.Lib.N24_5.mem_D_of_radialDomain (W := W) (t := δ) ⟨y, hy⟩
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hc1 : ‖z * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  have hc2 : ‖z * cis (-W' 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  exact mul_left_cancel₀ hz0 (IGBlueprint.Lib.N24_5.radQ_inj (IGBlueprint.Lib.N24_5.ne_one_of_mem_D hc1)
    (IGBlueprint.Lib.N24_5.ne_one_of_mem_D hc2) hq)

/-- Equal chains up to `T` give the same driver mod one turn at `T`. -/
theorem cis_w_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ} (h : EqOn e.η e'.η (Iic T)) :
    cis (e.w T) = cis (e'.w T) := by
  have before : ∀ s < T, cis (e.U s) = cis (e'.U s) := by
    intro s hs
    set δ : ℝ≥0 := (T - s).toNNReal with hδ
    have hδ0 : 0 < δ := Real.toNNReal_pos.2 (by linarith)
    have hsδ : ∀ u ≤ δ, s + (u : ℝ) ≤ T := by
      intro u hu
      have h1 : (u : ℝ) ≤ T - s := by
        have h2 : (u : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hu
        rwa [hδ, Real.coe_toNNReal _ (by linarith)] at h2
      linarith
    have hstep := fun (a : PlaneRay) (ha : a.generated) (u : ℝ≥0) => IGBlueprint.Lib.N24_5.step_of_generated ha s u
    have hrad : ∀ u ≤ δ, EqOn (radialInv (e.inward s).W u) (radialInv (e'.inward s).W u) D := by
      intro u hu z hz
      have h1 := (hstep e hg u).2.2 z (subset_closure hz)
      have h2 := (hstep e' hg' u).2.2 z (subset_closure hz)
      have hd1 := (hstep e hg u).1
      have hd2 := (hstep e' hg' u).1
      rw [inv_of_eqOn h hs.le, inv_of_eqOn h (hsδ u hu)] at h1
      have hinj : InjOn (e'.inv s) disc := (IGBlueprint.Lib.N24_5Scale.inv_spec hg' s).1.1.1.2.2.1.injOn
      have hm1 : radialInv (e.inward s).W u z ∈ D :=
        IGBlueprint.Lib.N24_5.mem_D_of_radialDomain (hd1.2.2.1.mapsTo hz)
      have hm2 : radialInv (e'.inward s).W u z ∈ D :=
        IGBlueprint.Lib.N24_5.mem_D_of_radialDomain (hd2.2.2.1.mapsTo hz)
      exact OnePoint.coe_injective (hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (h1.symm.trans h2))
    have := cis_eq_local (W := (e.inward s).W) (W' := (e'.inward s).W) (fun t => (hstep e hg t).1)
      (fun t => (hstep e' hg' t).1) hδ0 hrad
    rwa [IGBlueprint.Lib.N24_5.inward_W_zero, IGBlueprint.Lib.N24_5.inward_W_zero,
      IGBlueprint.Lib.N24_5.cis_neg_w, IGBlueprint.Lib.N24_5.cis_neg_w] at this
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  have hat : cis (e.U T) = cis (e'.U T) := by
    have hc := hcis.comp (IGBlueprint.Lib.N24_5.continuous_U_of_generated hg)
    have hc' := hcis.comp (IGBlueprint.Lib.N24_5.continuous_U_of_generated hg')
    have h1 : EqOn (cis ∘ e.U) (cis ∘ e'.U) (closure (Iio T)) :=
      EqOn.closure (fun s hs => before s hs) hc hc'
    rw [closure_Iio] at h1
    exact h1 self_mem_Iic
  rw [← IGBlueprint.Lib.N24_5.cis_neg_w e, ← IGBlueprint.Lib.N24_5.cis_neg_w e'] at hat
  have inv : ∀ x : ℝ, cis x = (cis (-x))⁻¹ := fun x => by
    unfold cis
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring
  rw [inv (e.w T), inv (e'.w T), hat]

/-! ### The inner circle of a marked cut lies in the hole -/

theorem marked_inner {I : AnnularCut} (hn : Numbers I) {z : ℂ} (hz : ‖z‖ = Real.exp (-I.modulus)) :
    I.map (pt z) ∈ I.fill := by
  obtain ⟨⟨hgood, hF, hFc, hm, hext, htip, _, ⟨e, he, hstub, _⟩, hfit⟩, _, _⟩ := hn
  set M := I.outer with hM
  set r := Real.exp (-I.modulus) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hfill : I.fill = stubFill I.stub := rfl
  have hreg : I.region = M.region \ stubFill I.stub := rfl
  set K := chartSet M I.stub with hK
  have himg := image_chart hgood (hfill ▸ hF)
  set h : ℂ → ℂ := fun u => value (M.diskChart (pt u)) with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := fun u hu =>
    ((chart_extended hgood).1.2.2.2.2 u (mem_image_of_mem _ hu) (chart_ne hgood hu)).differentiableWithinAt
  have hhi : InjOn h (ball 0 1) := fun a ha b hb hab =>
    chart_inj hgood ha hb (value_inj (chart_ne hgood ha) (chart_ne hgood hb) hab)
  have hgc : ContinuousOn (Function.invFunOn h (ball 0 1)) (h '' ball 0 1) :=
    (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv isOpen_ball hhd hhi).continuousOn
  -- the hole in the disk coordinate is compact
  have hfp : ∀ x ∈ stubFill I.stub, x ≠ pole := fun x hx h' =>
    pole_notMem_region hgood (h' ▸ hF (hfill ▸ hx))
  have hsub : value '' stubFill I.stub ⊆ h '' ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := (chart_extended hgood).1.2.2.1.surjOn (hF (hfill ▸ hx))
    exact ⟨u, hu, rfl⟩
  have hKeq : K = Function.invFunOn h (ball 0 1) '' (value '' stubFill I.stub) := by
    apply Subset.antisymm
    · rintro u ⟨hu, huf⟩
      exact ⟨h u, ⟨_, huf, rfl⟩, hhi.leftInvOn_invFunOn hu⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨u, hu, hux⟩ := hsub ⟨x, hx, rfl⟩
      have h1 : M.diskChart (pt u) = x := value_inj (chart_ne hgood hu) (hfp x hx) hux
      rw [← hux, hhi.leftInvOn_invFunOn hu]
      exact ⟨hu, h1.symm ▸ hx⟩
  have hKc : IsCompact K := by
    rw [hKeq]
    refine IsCompact.image_of_continuousOn ?_ (hgc.mono hsub)
    exact (hfill ▸ hFc : IsCompact (stubFill I.stub)).image_of_continuousOn fun x hx =>
      (value_contAt (hfp x hx)).continuousWithinAt
  have hKb : K ⊆ ball 0 1 := fun u hu => hu.1
  have hKne : K.Nonempty := by
    have h0 : I.stub.run 0 ∈ stubFill I.stub := fun h' =>
      connectedComponentIn_subset _ _ h' ⟨0, unitInterval.zero_mem, rfl⟩
    rw [hKeq]
    exact ⟨_, _, ⟨_, h0, rfl⟩, rfl⟩
  -- the ring map in the disk coordinate
  set k : ℂ → ℂ := fun w => Function.invFunOn h (ball 0 1) (value (I.map (pt w))) with hk
  have hmreg : ∀ w ∈ ann r, I.map (pt w) ∈ M.region \ stubFill I.stub := fun w hw =>
    hreg ▸ hext.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have hku : ∀ w ∈ ann r, k w ∈ ball (0 : ℂ) 1 \ K ∧ M.diskChart (pt (k w)) = I.map (pt w) := by
    intro w hw
    obtain ⟨u, hu, e1⟩ : I.map (pt w) ∈ (fun u => M.diskChart (pt u)) '' (ball 0 1 \ K) := by
      rw [hK, himg]
      exact hmreg w hw
    have h1 : k w = u := by
      show Function.invFunOn h (ball 0 1) (value (I.map (pt w))) = u
      rw [← e1]
      exact hhi.leftInvOn_invFunOn hu.1
    exact ⟨h1 ▸ hu, by rw [h1]; exact e1⟩
  have hmd : DifferentiableOn ℂ (fun w => value (I.map (pt w))) (ann r) := by
    refine fun w hw => ((hext.1.2.2.2.2 w ⟨w, hw, rfl⟩ fun h' => ?_).differentiableWithinAt)
    exact pole_notMem_region hgood (h' ▸ (hmreg w hw).1)
  have hkd : DifferentiableOn ℂ k (ann r) := by
    refine (IGBlueprint.Lib.N27_5.exit_differentiableOn_inv isOpen_ball hhd hhi).comp hmd fun w hw => ?_
    refine ⟨k w, (hku w hw).1.1, ?_⟩
    show value (M.diskChart (pt (k w))) = _
    rw [(hku w hw).2]
  have hmi : InjOn (fun w => I.map (pt w)) (ann r) := fun a ha b hb hab =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab)
  have hki : InjOn k (ann r) := fun a ha b hb hab =>
    hmi ha hb (by show I.map (pt a) = I.map (pt b); rw [← (hku a ha).2, ← (hku b hb).2, hab])
  have hkim : k '' ann r = ball 0 1 \ K := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact (hku w hw).1
    · intro u hu
      have h1 : M.diskChart (pt u) ∈ I.region := by
        rw [hreg, ← himg]
        exact ⟨u, hu, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, e1⟩ := hext.1.2.2.1.surjOn h1
      refine ⟨w, hw, ?_⟩
      show Function.invFunOn h (ball 0 1) (value (I.map (pt w))) = u
      rw [e1]
      exact hhi.leftInvOn_invFunOn hu.1
  -- at the outer point 1
  have hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have hlog : Tendsto (fun w : ℂ => (I.modulus : ℂ) + Complex.log w) (𝓝[ann r] 1)
        (𝓝[I.openStrip] (I.modulus : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
      · have h1 : ContinuousAt (fun w : ℂ => (I.modulus : ℂ) + Complex.log w) 1 :=
          continuousAt_const.add (continuousAt_clog (by simp))
        have h2 := h1.tendsto
        rw [Complex.log_one, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · have hw0 : 0 < ‖w‖ := hr0.trans hw.1
        show ((I.modulus : ℂ) + Complex.log w).re ∈ Ioo 0 I.modulus
        rw [Complex.add_re, Complex.ofReal_re, Complex.log_re]
        have h1 : Real.log ‖w‖ < 0 := Real.log_neg hw0 hw.2
        have h2 : -I.modulus < Real.log ‖w‖ := by
          have := Real.log_lt_log hr0 hw.1
          rwa [hr, Real.log_exp] at this
        exact ⟨by linarith, by linarith⟩
    refine (hfit.1.comp hlog).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hr0.trans hw.1)
    have h1 : I.logPoint ((I.modulus : ℂ) + Complex.log w) = I.map (pt w) := by
      unfold AnnularCut.logPoint
      rw [add_sub_cancel_left, Complex.exp_log hw0]
    show value (InverseOn M.diskChart disc (pt (value (I.logPoint ((I.modulus : ℂ) + Complex.log w))))) = k w
    rw [h1, pt_value fun h' => pole_notMem_region hgood (h' ▸ (hmreg w hw).1), ← (hku w hw).2,
      chart_inverse hgood (hku w hw).1.1]
    rfl
  have hedge := (IGBlueprint.E3.Cp.edges hr0 hr1 hKc hKne hKb hkd hki hkim hbase).2
  -- the inner circle
  have hcl : pt z ∈ closure (pt '' ann r) := by
    rw [closure_ring hr0 hr1]
    exact ⟨z, ⟨hz.ge, hz.le.trans hr1.le⟩, rfl⟩
  have hne : (𝓝[ann r] z).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact hcl
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝[ann r] z)
  have hUA : ∀ᶠ w in (U : Filter ℂ), w ∈ ann r := hU self_mem_nhdsWithin
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (U.map k)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      filter_upwards [hUA] with w hw
      exact ball_subset_closedBall (hku w hw).1.1)
  rw [Ultrafilter.coe_map] at ha
  change Tendsto k U (𝓝 a) at ha
  have haK : a ∈ K := by
    rw [← hKc.isClosed.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := hedge (ε / 2) (half_pos hε)
    have hn : ∀ᶠ w in (U : Filter ℂ), ‖w‖ < r + δ := by
      have h1 : ∀ᶠ w in 𝓝 z, ‖w‖ < r + δ :=
        continuous_norm.continuousAt.eventually_lt_const (show ‖z‖ < r + δ by rw [hz]; linarith)
      exact hU (nhdsWithin_le_nhds h1)
    have h2 := Metric.tendsto_nhds.1 ha (ε / 2) (half_pos hε)
    obtain ⟨w, ⟨hwA, hwn⟩, hwa⟩ := ((hUA.and hn).and h2).exists
    obtain ⟨p, hp, hpk⟩ := hd w hwA hwn
    refine ⟨p, hp, ?_⟩
    have h3 : dist a p ≤ dist (k w) a + dist (k w) p := dist_triangle_left a p (k w)
    rw [dist_eq_norm (k w) p] at h3
    linarith
  have haB : a ∈ ball (0 : ℂ) 1 := haK.1
  have t1 : Tendsto (fun w => I.map (pt w)) U (𝓝 (I.map (pt z))) := by
    have h1 : Tendsto (fun w => pt w) U (𝓝[closure (pt '' ann r)] pt z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (OnePoint.continuous_coe.tendsto z).comp ((tendsto_id'.2 (hU.trans nhdsWithin_le_nhds)))
      · filter_upwards [hUA] with w hw
        exact subset_closure ⟨w, hw, rfl⟩
    exact (hext.2 _ hcl).tendsto.comp h1
  have t2 : Tendsto (fun w => I.map (pt w)) U (𝓝 (M.diskChart (pt a))) := by
    have h1 : Tendsto (fun w => pt (k w)) U (𝓝[closure disc] pt a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto a).comp ha, ?_⟩
      filter_upwards [hUA] with w hw
      exact subset_closure ⟨_, (hku w hw).1.1, rfl⟩
    have h2 := ((chart_extended hgood).2 _ (subset_closure ⟨a, haB, rfl⟩)).tendsto.comp h1
    refine h2.congr' ?_
    filter_upwards [hUA] with w hw
    exact (hku w hw).2
  rw [tendsto_nhds_unique t1 t2]
  exact haK.2

/-! ### The inner circle read through the exterior map of the ray -/

theorem cut_read {I : AnnularCut} (hn : Numbers I) {e : PlaneRay} (he : e.generated)
    (hstub : I.stub = e.prefixTo I.time) :
    ∃ θ : ℝ → ℝ, StrictAnti θ ∧ (∀ y, θ (y + 2 * π) = θ y - 2 * π) ∧
      ∀ d : ℝ, Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] ((d : ℂ) * Complex.I))
        (𝓝 (cis (θ d))) := by
  have inner := fun z hz => marked_inner hn (z := z) hz
  obtain ⟨⟨hgood, hF, _, hm, hext, _⟩, _, _⟩ := hn
  set r := Real.exp (-I.modulus) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    rw [hr, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have htr : I.stub.trace = pt '' e.trace I.time := by
    rw [hstub]; exact IGBlueprint.Lib.N23_1.prefix_trace_eq he I.time
  have hU : unboundedComp (e.trace I.time) = connectedComponentIn I.stub.traceᶜ pole := by
    unfold unboundedComp; rw [htr]
  set m : ℂ → Sph := fun z => I.map (pt z) with hmm
  have hmreg : ∀ w ∈ ann r, m w ∈ I.region := fun w hw => hext.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  have hmp : ∀ w ∈ ann r, m w ≠ pole := fun w hw h' =>
    pole_notMem_region hgood (h' ▸ (hmreg w hw).1)
  have hmc : ContinuousOn m {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => by
      show pt z ∈ closure (pt '' ann r)
      rw [closure_ring hr0 hr1]
      exact ⟨z, hz, rfl⟩
  have hmi : InjOn m (ann r) := fun a ha b hb hab =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab)
  have hmU : MapsTo m (ann r) (unboundedComp (e.trace I.time)) := fun w hw => by
    rw [hU]
    exact not_not.1 (hmreg w hw).2
  have hmd : DifferentiableOn ℂ (fun z => value (m z)) (ann r) := fun w hw =>
    (hext.1.2.2.2.2 w ⟨w, hw, rfl⟩ (hmp w hw)).differentiableWithinAt
  have hin : ∀ z : ℂ, ‖z‖ = r → m z ∉ unboundedComp (e.trace I.time) := by
    intro z hz h'
    rw [hU] at h'
    exact inner z hz h'
  obtain ⟨G, θ, hGdef, -, hθa, hθp, -, -, -, hGt⟩ :=
    IGBlueprint.Lib.N79_Arms.chart e he I.time r hr0 hr1 m hmc hmi hmU hmp hmd hin
  refine ⟨θ, hθa, hθp, fun d => ?_⟩
  have hexp : Tendsto (fun w : ℂ => Complex.exp (w - (I.modulus : ℂ))) (𝓝[I.openStrip] ((d : ℂ) * Complex.I))
      (𝓝[ann r] IGBlueprint.Lib.N79_Boundary.ringPt r d) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
    · have h1 : Complex.exp ((d : ℂ) * Complex.I - (I.modulus : ℂ)) = IGBlueprint.Lib.N79_Boundary.ringPt r d := by
        unfold IGBlueprint.Lib.N79_Boundary.ringPt
        rw [sub_eq_add_neg, Complex.exp_add, mul_comm, hr, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [← h1]
      have h2 : Continuous fun w : ℂ => Complex.exp (w - (I.modulus : ℂ)) := by fun_prop
      exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
    · show r < ‖Complex.exp (w - (I.modulus : ℂ))‖ ∧ ‖Complex.exp (w - (I.modulus : ℂ))‖ < 1
      have h1 : w.re ∈ Ioo 0 I.modulus := hw
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, hr, ← Real.exp_zero]
      exact ⟨Real.exp_lt_exp.2 (by linarith [h1.1]), Real.exp_lt_exp.2 (by linarith [h1.2])⟩
  refine ((hGt d).comp hexp).congr fun w => ?_
  show G (Complex.exp (w - (I.modulus : ℂ))) = _
  rw [hGdef]
  rfl

theorem driverUnique : DriverUnique := by
  intro I I' n n' d hmod
  have n0 := n
  have n0' := n'
  obtain ⟨⟨_, _, _, hm, _, _, _, ⟨e, he, hstub, htip⟩, _⟩, _, _⟩ := n
  obtain ⟨⟨_, _, _, _, _, _, _, ⟨e', he', hstub', htip'⟩, _⟩, _, _⟩ := n'
  have hmap : I'.map = I.map := by
    unfold AnnularCut.map AnnularCut.openStrip AnnularCut.region AnnularCut.fill
    rw [d.1, d.2.1, hmod]
  have hlp : I'.logPoint = I.logPoint := by
    unfold AnnularCut.logPoint
    rw [hmap, hmod]
  have hos : I'.openStrip = I.openStrip := by
    unfold AnnularCut.openStrip
    rw [hmod]
  -- the two chains agree up to the cut
  have hη : EqOn e.η e'.η (Iic I.time) := fun s hs =>
    (IGBlueprint.Lib.N26_1Fin.match_time (he I.time) (he' I.time)
      (by rw [← hstub, ← d.2.2, ← hstub', d.2.1]) hs).2
  have hcis := cis_w_eq he he' hη
  have hj : e'.j I.time = e.j I.time := by
    unfold PlaneRay.j
    rw [inv_of_eqOn hη le_rfl]
  obtain ⟨θ, hθa, hθp, hθt⟩ := cut_read n0 he hstub
  have hne : ∀ x : ℝ, (𝓝[I.openStrip] ((x : ℂ) * Complex.I)).NeBot := by
    intro x
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have h1 : Tendsto (fun r : ℝ => (x : ℂ) * Complex.I + (r : ℂ)) (𝓝[>] 0) (𝓝 ((x : ℂ) * Complex.I)) := by
      have h2 : Continuous fun r : ℝ => (x : ℂ) * Complex.I + (r : ℂ) := by fun_prop
      have h3 := h2.tendsto 0
      rw [Complex.ofReal_zero, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT hm] with r hr
    show ((x : ℂ) * Complex.I + (r : ℂ)).re ∈ Ioo 0 I.modulus
    simpa using hr
  have r1 : cis (θ I.driver) = cis (e.w I.time) := by
    have := hne I.driver
    exact tendsto_nhds_unique (hθt I.driver) htip
  have r2 : cis (θ I'.driver) = cis (e'.w I.time) := by
    have := hne I'.driver
    refine tendsto_nhds_unique (hθt I'.driver) ?_
    unfold AnnularCut.readsTip at htip'
    rw [hlp, hos, d.2.2, hj] at htip'
    exact htip'
  have h12 : cis (θ I.driver - θ I'.driver) = 1 := by
    rw [sub_eq_add_neg, IGBlueprint.Lib.N24_5.cis_add, r1, hcis, ← r2, ← IGBlueprint.Lib.N24_5.cis_add,
      add_neg_cancel]
    simp [cis]
  obtain ⟨k, hk⟩ := IGBlueprint.Lib.N24_5.eq_of_cis_eq_one h12
  have hper : Function.Periodic (fun y => θ y + y) (2 * π) := fun y => by
    show θ (y + 2 * π) + (y + 2 * π) = θ y + y
    rw [hθp]
    ring
  have h3 := hper.int_mul k I.driver
  change θ (I.driver + k * (2 * π)) + (I.driver + k * (2 * π)) = θ I.driver + I.driver at h3
  have h4 : θ (I.driver + k * (2 * π)) = θ I'.driver := by linarith
  have h5 := hθa.injective h4
  refine ⟨k, ?_⟩
  rw [← h5]
  rfl


end IGBlueprint.E3
end

section
/-! The edge angle of a marked cut: `diskLift` has a limit at every height of the outer edge,
`edgeAngle` is strictly increasing, and the receivers are connected and relatively open.
The proofs are us. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace AnnularCut

open Metric

private theorem mem_ring {I : AnnularCut} {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ ring I.modulus := by
  have h : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
    rw [Complex.norm_exp]
    simp
  refine ⟨?_, ?_⟩
  · rw [h]
    exact Real.exp_lt_exp.2 (by linarith [hw.1])
  · rw [h]
    exact Real.exp_lt_one_iff.2 (by linarith [hw.2])

private theorem zero_mem_fill (I : AnnularCut) (hI : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, hgen, hstub, -⟩ := hI.2.2.2.2.2.2.2.1
  have hg := hgen I.time
  set f : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (e.η (I.time + Real.log t)) with hf
  have hcont : ContinuousOn f unitInterval := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have hf0 : f 0 = pt 0 := by simp [hf]
      rw [ContinuousWithinAt, hf0]
      have h1 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) := by
        have h2 : Tendsto (fun t : ℝ => I.time + Real.log t) (𝓝[>] (0 : ℝ)) atBot :=
          tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero
        have h3 : Tendsto (fun t : ℝ => pt (e.η (I.time + Real.log t))) (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) :=
          (OnePoint.continuous_coe.tendsto 0).comp (hg.1.comp h2)
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hf, not_le.2 (show (0 : ℝ) < s from hs)]
      have h4 : unitInterval ⊆ insert (0 : ℝ) (Ioi 0) := fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr h
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h4)
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ h1
      rw [← hf0]
      exact tendsto_pure_nhds f 0
    · have hlog : ContinuousWithinAt (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) t :=
        (continuousAt_const.add (Real.continuousAt_log h0.ne')).continuousWithinAt
      have hmaps : MapsTo (fun s : ℝ => I.time + Real.log s) (Ioc 0 1) (Iic I.time) :=
        fun s hs => by
          have := Real.log_nonpos hs.1.le hs.2
          show I.time + Real.log s ≤ I.time
          linarith
      have h1 : ContinuousWithinAt (fun s : ℝ => pt (e.η (I.time + Real.log s))) (Ioc 0 1) t :=
        OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (hg.2.2.1 _ (hmaps ⟨h0, ht.2⟩)) hlog hmaps)
      have h2 : ContinuousWithinAt f (Ioc 0 1) t :=
        h1.congr (fun s hs => by simp [hf, not_le.2 hs.1]) (by simp [hf, not_le.2 h0])
      refine h2.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h0, fun s hs => ⟨hs.1, hs.2.2⟩⟩
  have h0 : pt 0 ∈ I.stub.trace := by
    have h : I.stub = Curve.ofFun f := hstub
    rw [h, IGBlueprint.Lib.N30_2Trace.trace_ofFun hcont]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hf]⟩
  intro hc
  exact (connectedComponentIn_subset _ _ hc) h0

private theorem pole_not_mem_region (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  refine h1 (Or.inl ?_)
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hI.1.1⟩

/-- What the edge argument needs from `diskLog`. -/
private theorem diskLog_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ I.diskLog I.openStrip ∧
    (∀ w ∈ I.openStrip, ‖I.diskLog w‖ < 1 ∧ I.diskLog w ≠ 0) ∧
    (∀ w1 ∈ I.openStrip, ∀ w2 ∈ I.openStrip, I.diskLog w1 = I.diskLog w2 →
      Complex.exp (w1 - (I.modulus : ℂ)) = Complex.exp (w2 - (I.modulus : ℂ))) := by
  have hzero := zero_mem_fill I hI
  have hpole := pole_not_mem_region I hI
  have hgood := hI.1
  have hchart0 : I.outer.diskChart (pt 0) = pt 0 := hgood.2.2.1
  have hchart : Extended I.outer.diskChart disc I.outer.region := hgood.2.2.2.1
  have hmap : Extended I.map (pt '' ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨-, -, hbij, -, hdiff⟩ := hchart.1
  obtain ⟨-, -, hbij', -, hdiff'⟩ := hmap.1
  set g : ℂ → ℂ := localCoord I.outer.diskChart with hgdef
  have hpt : ∀ v ∈ D, pt v ∈ disc := fun v hv => ⟨v, hv, rfl⟩
  have hfin : ∀ x ∈ I.outer.region, pt (value x) = x := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe z => rfl
  have hne : ∀ x ∈ I.outer.region, x ≠ pole := fun x hx h => hpole (h ▸ hx)
  have hgpt : ∀ v ∈ D, pt (g v) = I.outer.diskChart (pt v) := fun v hv =>
    hfin _ (hbij.mapsTo (hpt v hv))
  have hginj : InjOn g D := by
    intro a ha b hb hab
    have h : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by
      rw [← hgpt a ha, ← hgpt b hb, hab]
    exact OnePoint.coe_injective (hbij.injOn (hpt a ha) (hpt b hb) h)
  have hgd : DifferentiableOn ℂ g D := fun v hv =>
    (hdiff v (hpt v hv) (hne _ (hbij.mapsTo (hpt v hv)))).differentiableWithinAt
  set x : ℂ → Sph := fun w => I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) with hxdef
  have hxr : ∀ w ∈ I.openStrip, x w ∈ I.region := fun w hw =>
    hbij'.mapsTo ⟨_, mem_ring hw, rfl⟩
  have hsurj : ∀ w ∈ I.openStrip, value (x w) ∈ g '' D := by
    intro w hw
    have h1 := (hxr w hw).1
    obtain ⟨p, ⟨v, hv, rfl⟩, hp⟩ := hbij.surjOn h1
    exact ⟨v, hv, by show value (I.outer.diskChart (pt v)) = value (x w); rw [hp]⟩
  have hlog : ∀ w ∈ I.openStrip, I.diskLog w = Function.invFunOn g D (value (x w)) := by
    intro w hw
    have h1 := (hxr w hw).1
    have hex : ∃ p, p ∈ disc ∧ I.outer.diskChart p = x w := by
      obtain ⟨p, hp, h⟩ := hbij.surjOn h1
      exact ⟨p, hp, h⟩
    have hsp := Classical.epsilon_spec hex
    set p := Classical.epsilon (fun p => p ∈ disc ∧ I.outer.diskChart p = x w) with hpdef
    obtain ⟨v, hv, hvp⟩ := hsp.1
    have h2 : I.diskLog w = v := by
      show value (InverseOn I.outer.diskChart disc (pt (value (x w)))) = v
      rw [hfin _ h1]
      show value p = v
      rw [← hvp]
      rfl
    have h3 : g v = value (x w) := by
      show value (I.outer.diskChart (pt v)) = value (x w)
      rw [hvp, hsp.2]
    rw [h2, ← h3]
    exact (hginj.leftInvOn_invFunOn hv).symm
  have hmem : ∀ w ∈ I.openStrip, I.diskLog w ∈ D ∧ g (I.diskLog w) = value (x w) := by
    intro w hw
    rw [hlog w hw]
    exact ⟨Function.invFunOn_mem (hsurj w hw), Function.invFunOn_eq (hsurj w hw)⟩
  refine ⟨?_, ?_, ?_⟩
  · have hinv := IGBlueprint.Lib.N28_2.differentiableOn_invFunOn_ball hgd hginj
    have hf : DifferentiableOn ℂ (fun w => value (x w)) I.openStrip := by
      intro w hw
      have h1 : DifferentiableAt ℂ (localCoord I.map) (Complex.exp (w - (I.modulus : ℂ))) :=
        hdiff' _ ⟨_, mem_ring hw, rfl⟩ (hne _ (hxr w hw).1)
      have h2 : DifferentiableAt ℂ (fun w => Complex.exp (w - (I.modulus : ℂ))) w :=
        (differentiableAt_id.sub_const _).cexp
      exact (h1.comp w h2).differentiableWithinAt
    exact (hinv.comp hf hsurj).congr hlog
  · intro w hw
    refine ⟨by simpa [D] using (hmem w hw).1, fun h0 => ?_⟩
    have h1 := (hmem w hw).2
    rw [h0] at h1
    have h2 : x w = pt 0 := by
      have h3 : pt (g 0) = pt 0 := by
        rw [hgpt 0 (by simp [D]), hchart0]
      rw [← hfin _ (hxr w hw).1, ← h1]
      exact h3
    exact (hxr w hw).2 (by rw [h2]; exact hzero)
  · intro w1 h1 w2 h2 h
    have h3 : value (x w1) = value (x w2) := by
      rw [← (hmem w1 h1).2, ← (hmem w2 h2).2, h]
    have h4 : x w1 = x w2 := by
      rw [← hfin _ (hxr w1 h1).1, ← hfin _ (hxr w2 h2).1, h3]
    exact OnePoint.coe_injective (hbij'.injOn ⟨_, mem_ring h1, rfl⟩ ⟨_, mem_ring h2, rfl⟩ h4)

private theorem isOpen_openStrip (I : AnnularCut) : IsOpen I.openStrip :=
  isOpen_Ioo.preimage Complex.continuous_re

private theorem edge_neBot (I : AnnularCut) (hm : 0 < I.modulus) (y : ℝ) :
    (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
  simpa using hm.le

/-- A holomorphic logarithm of a nonvanishing function on the strip, tending to 0 at `modulus`. -/
private theorem exists_strip_log (I : AnnularCut) (hm : 0 < I.modulus)
    (hd : DifferentiableOn ℂ I.diskLog I.openStrip)
    (hne : ∀ w ∈ I.openStrip, I.diskLog w ≠ 0)
    (h1 : Tendsto I.diskLog (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1)) :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
      Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  set m := I.modulus with hmdef
  set c : ℂ := (m : ℂ) / π * Complex.I with hc
  have hmpos : (0 : ℝ) < m / π := div_pos hm Real.pi_pos
  set φ : ℂ → ℂ := fun u => (m : ℂ) / 2 + c * Complex.log ((1 + u) / (1 - u)) with hφ
  set ψ : ℂ → ℂ := fun w => (Complex.exp ((w - (m : ℂ) / 2) / c) - 1) /
    (Complex.exp ((w - (m : ℂ) / 2) / c) + 1) with hψ
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (div_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hden : ∀ u ∈ ball (0 : ℂ) 1, 1 - u ≠ 0 := fun u hu h => by
    have : u = 1 := (sub_eq_zero.1 h).symm
    simp [this] at hu
  have hre : ∀ u ∈ ball (0 : ℂ) 1, 0 < ((1 + u) / (1 - u)).re := by
    intro u hu
    have hu1 : Complex.normSq u < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have : ‖u‖ < 1 := by simpa using hu
      nlinarith [norm_nonneg u]
    have hpos : 0 < Complex.normSq (1 - u) := Complex.normSq_pos.2 (hden u hu)
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ hpos
    rw [Complex.normSq_apply] at hu1
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im]
    nlinarith
  have hcim : ∀ z : ℂ, (c * z).re = -(m / π) * z.im := by
    intro z
    have h : c = ((m / π : ℝ) : ℂ) * Complex.I := by
      rw [hc]
      push_cast
      rfl
    rw [h]
    simp [Complex.mul_re]
  have hφmem : ∀ u ∈ ball (0 : ℂ) 1, φ u ∈ I.openStrip := by
    intro u hu
    have harg : |(Complex.log ((1 + u) / (1 - u))).im| < π / 2 := by
      rw [Complex.log_im]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre u hu))
    have h : (φ u).re = m / 2 - (m / π) * (Complex.log ((1 + u) / (1 - u))).im := by
      simp only [hφ]
      rw [Complex.add_re, hcim]
      simp
      ring
    have h2 : (m / π) * (π / 2) = m / 2 := by
      have := Real.pi_ne_zero
      field_simp
    obtain ⟨ha, hb⟩ := abs_lt.1 harg
    have h3 := mul_lt_mul_of_pos_left hb hmpos
    have h4 := mul_lt_mul_of_pos_left ha hmpos
    rw [mul_neg] at h4
    refine ⟨?_, ?_⟩
    · show 0 < (φ u).re
      linarith
    · show (φ u).re < m
      linarith
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro u hu
    have h1' : DifferentiableAt ℂ (fun u : ℂ => (1 + u) / (1 - u)) u :=
      ((differentiableAt_const 1).add differentiableAt_id).div
        ((differentiableAt_const 1).sub differentiableAt_id) (hden u hu)
    have h2' : DifferentiableAt ℂ φ u :=
      ((h1'.clog (Or.inl (hre u hu))).const_mul c).const_add _
    exact h2'.differentiableWithinAt
  have hψ1 : ∀ w ∈ I.openStrip, Complex.exp ((w - (m : ℂ) / 2) / c) + 1 ≠ 0 ∧
      ψ w ∈ ball (0 : ℂ) 1 ∧ φ (ψ w) = w := by
    intro w hw
    set s : ℂ := (w - (m : ℂ) / 2) / c with hs
    have hsim : |s.im| < π / 2 := by
      have h : w.re - m / 2 = -(m / π) * s.im := by
        rw [← hcim, hs, mul_div_cancel₀ _ hc0]
        simp
      have h2 : (m / π) * (π / 2) = m / 2 := by
        have := Real.pi_ne_zero
        field_simp
      have h3 : (m / π) * |s.im| < (m / π) * (π / 2) := by
        rw [h2, ← abs_of_pos hmpos, ← abs_mul, abs_lt]
        have hw1 : 0 < w.re := hw.1
        have hw2 : w.re < m := hw.2
        constructor <;> linarith
      exact lt_of_mul_lt_mul_left h3 hmpos.le
    have hE : 0 < (Complex.exp s).re := by
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.1 hsim))
    have h1' : Complex.exp s + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    refine ⟨h1', ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      show ‖(Complex.exp s - 1) / (Complex.exp s + 1)‖ < 1
      rw [norm_div, div_lt_one (norm_pos_iff.2 h1')]
      have h : ‖Complex.exp s - 1‖ ^ 2 < ‖Complex.exp s + 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
          Complex.sub_im]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
    · have h2' : (1 + ψ w) / (1 - ψ w) = Complex.exp s := by
        have h3 : ψ w = (Complex.exp s - 1) / (Complex.exp s + 1) := rfl
        have h4 : 1 + ψ w = 2 * Complex.exp s / (Complex.exp s + 1) := by
          rw [h3]
          field_simp
          ring
        have h5 : 1 - ψ w = 2 / (Complex.exp s + 1) := by
          rw [h3]
          field_simp
          ring
        rw [h4, h5]
        field_simp
      have h6 : Complex.log (Complex.exp s) = s := by
        obtain ⟨ha, hb⟩ := abs_lt.1 hsim
        exact Complex.log_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      show (m : ℂ) / 2 + c * Complex.log ((1 + ψ w) / (1 - ψ w)) = w
      rw [h2', h6, hs, mul_div_cancel₀ _ hc0]
      ring
  have hψd : DifferentiableOn ℂ ψ I.openStrip := by
    intro w hw
    have h2' : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((w - (m : ℂ) / 2) / c)) w :=
      ((differentiableAt_id.sub_const _).div_const c).cexp
    exact ((h2'.sub_const 1).div (h2'.add_const 1) (hψ1 w hw).1).differentiableWithinAt
  set a : ℂ := I.diskLog (φ 0) with ha
  have ha0 : a ≠ 0 := hne _ (hφmem 0 (by simp))
  set h : ℂ → ℂ := fun u => I.diskLog (φ u) / a with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (hd.comp hφd hφmem).div_const a
  obtain ⟨L, hLd, -, hL⟩ := IGBlueprint.Lib.N21_3.exists_log_ball hhd
    (fun u hu => div_ne_zero (hne _ (hφmem u hu)) ha0) (div_self ha0)
  set ζ₀ : ℂ → ℂ := fun w => L (ψ w) + Complex.log a with hζ₀
  have hζ₀d : DifferentiableOn ℂ ζ₀ I.openStrip :=
    (hLd.comp hψd (fun w hw => (hψ1 w hw).2.1)).add_const _
  have hexp : ∀ w ∈ I.openStrip, Complex.exp (ζ₀ w) = I.diskLog w := by
    intro w hw
    simp only [hζ₀]
    rw [Complex.exp_add, hL _ (hψ1 w hw).2.1, Complex.exp_log ha0]
    simp only [hh]
    rw [(hψ1 w hw).2.2, div_mul_cancel₀ _ ha0]
  have hbot : (𝓝[I.openStrip] (m : ℂ)).NeBot := by
    simpa [hmdef] using edge_neBot I hm 0
  have hlog : Tendsto (fun w => Complex.log (I.diskLog w)) (𝓝[I.openStrip] (m : ℂ)) (𝓝 0) := by
    simpa using h1.clog (by simp [Complex.slitPlane])
  -- near `modulus` the two logarithms differ by a constant
  have hsl : ∀ᶠ w in 𝓝[I.openStrip] (m : ℂ), I.diskLog w ∈ Complex.slitPlane :=
    h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.slitPlane]))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhdsWithin_iff.1 hsl
  set S : Set ℂ := ball (m : ℂ) r ∩ I.openStrip with hS
  have hSo : IsOpen S := isOpen_ball.inter (isOpen_openStrip I)
  have hSc : Convex ℝ S := by
    refine (convex_ball _ _).inter ?_
    exact (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm
  have hSn : S ∈ 𝓝[I.openStrip] (m : ℂ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin
  set d : ℂ → ℂ := fun w => ζ₀ w - Complex.log (I.diskLog w) with hddef
  have hdS : DifferentiableOn ℂ d S :=
    (hζ₀d.mono inter_subset_right).sub
      ((hd.mono inter_subset_right).clog (fun w hw => hrsub hw))
  have hdexp : ∀ w ∈ S, Complex.exp (d w) = 1 := by
    intro w hw
    simp only [hddef]
    rw [Complex.exp_sub, hexp w hw.2, Complex.exp_log (hne w hw.2), div_self (hne w hw.2)]
  have hderiv : ∀ w ∈ S, deriv d w = 0 := by
    intro w hw
    have h2' : HasDerivAt d (deriv d w) w :=
      (hdS.differentiableAt (hSo.mem_nhds hw)).hasDerivAt
    have h3 : (fun z => Complex.exp (d z)) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
      filter_upwards [hSo.mem_nhds hw] with z hz using hdexp z hz
    have h4 : Complex.exp (d w) * deriv d w = 0 :=
      (h2'.cexp.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const w (1 : ℂ))
    exact (mul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨w₀, hw₀⟩ := hbot.nonempty_of_mem hSn
  have hconst : ∀ w ∈ S, d w = d w₀ := fun w hw =>
    hSo.is_const_of_deriv_eq_zero hSc.isPreconnected hdS hderiv hw hw₀
  set k : ℂ := d w₀ with hk
  have hk1 : Complex.exp k = 1 := hdexp w₀ hw₀
  refine ⟨fun w => ζ₀ w - k, hζ₀d.sub_const k, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, hexp w hw, hk1, div_one]
  · refine hlog.congr' ?_
    filter_upwards [hSn] with w hw
    have h2' := hconst w hw
    simp only [hddef] at h2'
    linear_combination -h2'

/-- Reflection at the edge: near every height `edgeAngle` increases strictly and `diskLift` has a
limit within the strip. -/
private theorem edge_local (I : AnnularCut) (hI : I.marked) (y₀ : ℝ) :
    (StrictMonoOn I.edgeAngle (Ioo (y₀ - min I.modulus 1) (y₀ + min I.modulus 1)) ∧
      ∀ t ∈ Ioo (y₀ - min I.modulus 1) (y₀ + min I.modulus 1), ∃ L : ℂ,
        Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 L)) ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (y₀ : ℂ) (min I.modulus 1)) ∧
        InjOn g (ball (y₀ : ℂ) (min I.modulus 1)) ∧
        (∀ z ∈ ball (y₀ : ℂ) (min I.modulus 1), 0 < (g z).im → 0 < z.im) ∧
        (∀ z ∈ ball (y₀ : ℂ) (min I.modulus 1), 0 < z.im →
          (I.modulus : ℂ) + Complex.I * z ∈ I.openStrip ∧
          g z = -Complex.I * I.diskLift ((I.modulus : ℂ) + Complex.I * z)) ∧
        g y₀ = (I.edgeAngle y₀ : ℂ) := by
  obtain ⟨hd, hbd, hinj⟩ := diskLog_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfits : I.fits := hI.2.2.2.2.2.2.2.2
  set m := I.modulus with hmdef
  -- the logarithm chosen by `diskLift`
  have hζ : DifferentiableOn ℂ I.diskLift I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (exists_strip_log I hm hd (fun w hw => (hbd w hw).2) hfits.1)
  obtain ⟨hζd, hζe, -⟩ := hζ
  -- the modulus of `diskLog` tends to 1 on the edge
  have hper : ∀ (w : ℂ) (k : ℤ), I.diskLog (w + k * (2 * π * Complex.I)) = I.diskLog w := by
    intro w k
    have h : Complex.exp (w + k * (2 * π * Complex.I) - (I.modulus : ℂ)) =
        Complex.exp (w - (I.modulus : ℂ)) := by
      rw [show w + k * (2 * π * Complex.I) - (I.modulus : ℂ) =
        (w - (I.modulus : ℂ)) + k * (2 * π * Complex.I) by ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [diskLog, logPoint, h]
  have hnorm : ∀ y : ℝ, Tendsto (fun w => ‖I.diskLog w‖)
      (𝓝[I.openStrip] ((m : ℂ) + y * Complex.I)) (𝓝 1) := by
    intro y
    set k : ℤ := ⌊y / (2 * π)⌋ with hk
    set y' : ℝ := y - k * (2 * π) with hy'
    have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
    have hy0 : 0 ≤ y' := by
      have h := Int.floor_le (y / (2 * π))
      rw [le_div_iff₀ h2π] at h
      rw [hy', hk]
      linarith
    have hy1 : y' < 2 * π := by
      have h := Int.lt_floor_add_one (y / (2 * π))
      rw [div_lt_iff₀ h2π] at h
      rw [hy', hk]
      linarith
    have h' : Tendsto (fun w => ‖I.diskLog w‖)
        (𝓝[I.openStrip] ((m : ℂ) + y' * Complex.I)) (𝓝 1) := by
      rcases eq_or_lt_of_le hy0 with h0 | h0
      · rw [← h0]
        simpa [hmdef] using hfits.1.norm
      · obtain ⟨a, -, ha⟩ := hfits.2.2 y' ⟨h0, hy1⟩
        have h1 : ‖cis a‖ = 1 := by
          rw [cis, Complex.norm_exp_ofReal_mul_I]
        rw [← h1]
        exact ha.norm
    have hsh : Tendsto (fun w : ℂ => w + (-k : ℤ) * (2 * π * Complex.I))
        (𝓝[I.openStrip] ((m : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((m : ℂ) + y' * Complex.I)) := by
      have he : (m : ℂ) + y * Complex.I + (-k : ℤ) * (2 * π * Complex.I) =
          (m : ℂ) + y' * Complex.I := by
        rw [hy']
        push_cast
        ring
      rw [← he]
      refine ContinuousWithinAt.tendsto_nhdsWithin
        (continuous_id.add continuous_const).continuousWithinAt ?_
      intro w hw
      have h : (w + (-k : ℤ) * (2 * π * Complex.I)).re = w.re := by
        simp [Complex.mul_re]
      exact ⟨by rw [h]; exact hw.1, by rw [h]; exact hw.2⟩
    refine (h'.comp hsh).congr fun w => ?_
    simp only [Function.comp_apply, hper]
  -- reflection at each edge point
  set δ : ℝ := min m 1 with hδdef
  have hδ : 0 < δ := lt_min hm one_pos
  have hδm : δ ≤ m := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set τ : ℂ → ℂ := fun z => (m : ℂ) + Complex.I * z with hτ
  set Φ : ℂ → ℂ := fun z => -Complex.I * I.diskLift (τ z) with hΦ
  have hτre : ∀ z, (τ z).re = m - z.im := fun z => by simp [hτ, sub_eq_add_neg]
  have hτim : ∀ z, (τ z).im = z.re := fun z => by simp [hτ]
  have hU : ∀ z ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H, τ z ∈ I.openStrip := by
    intro z hz
    have h1 : 0 < z.im := hz.2
    have h2 : z.im < m := by
      have h3 : |z.im| ≤ ‖z - (y₀ : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z - (y₀ : ℂ))
      have h4 : ‖z - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using hz.1
      linarith [le_abs_self z.im]
    refine ⟨?_, ?_⟩
    · show 0 < (τ z).re
      rw [hτre]
      linarith
    · show (τ z).re < I.modulus
      rw [hτre, ← hmdef]
      linarith
  have hΦim : ∀ z, (Φ z).im = -(I.diskLift (τ z)).re := fun z => by simp [hΦ]
  have hre : ∀ w ∈ I.openStrip, (I.diskLift w).re = Real.log ‖I.diskLog w‖ := by
    intro w hw
    rw [← hζe w hw, Complex.norm_exp, Real.log_exp]
  have hτd : Differentiable ℂ τ := (differentiable_id.const_mul Complex.I).const_add _
  have hdiff : DifferentiableOn ℂ Φ (ball (y₀ : ℂ) δ ∩ QuantumZipper.H) :=
    (hζd.comp hτd.differentiableOn hU).const_mul _
  have hpos : ∀ z ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H, 0 < (Φ z).im := by
    intro z hz
    have h1 := hbd _ (hU z hz)
    rw [hΦim, hre _ (hU z hz)]
    have := Real.log_neg (norm_pos_iff.2 h1.2) h1.1
    linarith
  have hΦinj : InjOn Φ (ball (y₀ : ℂ) δ ∩ QuantumZipper.H) := by
    intro a ha b hb hab
    have h1 : I.diskLift (τ a) = I.diskLift (τ b) := by
      have h2 : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
      exact mul_left_cancel₀ h2 hab
    have h3 : I.diskLog (τ a) = I.diskLog (τ b) := by
      rw [← hζe _ (hU a ha), ← hζe _ (hU b hb), h1]
    have h4 := hinj _ (hU a ha) _ (hU b hb) h3
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : Complex.I * (a - b) = n * (2 * π * Complex.I) := by
      have h6 : τ a - (m : ℂ) - (τ b - (m : ℂ)) = Complex.I * (a - b) := by
        simp only [hτ]
        ring
      rw [← h6, hn]
      ring
    have h7 : a - b = n * (2 * π) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      rw [h5]
      ring
    have h8 : ‖a - b‖ < 2 := by
      have h9 : ‖a - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using ha.1
      have h10 : ‖b - (y₀ : ℂ)‖ < δ := by simpa [dist_eq_norm] using hb.1
      have h11 := norm_sub_le (a - (y₀ : ℂ)) (b - (y₀ : ℂ))
      rw [sub_sub_sub_cancel_right] at h11
      linarith
    have h12 : n = 0 := by
      by_contra hn0
      have h13 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have h14 : ‖a - b‖ = |(n : ℝ)| * (2 * π) := by
        rw [h7]
        simp [abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    rw [h12] at h7
    exact sub_eq_zero.1 (by simpa using h7)
  have hlim : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ),
      Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H ∩ ball (y₀ : ℂ) δ] (t : ℂ)) (𝓝 0) := by
    intro t _
    have h1 : Tendsto τ (𝓝[QuantumZipper.H ∩ ball (y₀ : ℂ) δ] (t : ℂ))
        (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) := by
      have h2 : τ (t : ℂ) = (m : ℂ) + t * Complex.I := by
        simp only [hτ]
        ring
      rw [← h2]
      refine ContinuousWithinAt.tendsto_nhdsWithin hτd.continuous.continuousWithinAt ?_
      exact fun z hz => hU z ⟨hz.2, hz.1⟩
    have h3 := ((hnorm t).comp h1).log one_ne_zero
    rw [Real.log_one] at h3
    have h4 := h3.neg
    rw [neg_zero] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hΦim, hre _ (hU z ⟨hz.2, hz.1⟩)] <;> rfl
  have hlim' : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ),
      Tendsto (fun z => (Φ z).im) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 0) := by
    intro t ht
    have h1 : ball (y₀ : ℂ) δ ∈ 𝓝 (t : ℂ) := by
      refine isOpen_ball.mem_nhds ?_
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 := hlim t ht
    rwa [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds h1)] at h2
  obtain ⟨g, hgd, hgeq, hgreal, hgneg, hginj⟩ :=
    IGBlueprint.Lib.N27_4.exists_schwarz_inj_extension_of_im_zero hδ hdiff hpos hΦinj hlim'
  have hball : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), (t : ℂ) ∈ ball (y₀ : ℂ) δ := by
    intro t ht
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgat : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), DifferentiableAt ℂ g (t : ℂ) := fun t ht =>
    hgd.differentiableAt (isOpen_ball.mem_nhds (hball t ht))
  set e : ℝ → ℝ := fun t => (g (t : ℂ)).re with he
  have hed : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), HasDerivAt e (deriv g (t : ℂ)).re t := fun t ht =>
    (hgat t ht).hasDerivAt.real_of_complex
  have hder : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), 0 ≤ (deriv g (t : ℂ)).re := by
    intro t ht
    set v : ℝ → ℝ := fun s => (g ((t : ℂ) + s * Complex.I)).im with hv
    have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) + s * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (t : ℂ)
    have h2 : HasDerivAt g (deriv g (t : ℂ)) ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using (hgat t ht).hasDerivAt
    have h3 : HasDerivAt v (deriv g (t : ℂ) * Complex.I).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h2.comp (0 : ℝ) h1)
    have h4 : (deriv g (t : ℂ) * Complex.I).im = (deriv g (t : ℂ)).re := by simp
    rw [h4] at h3
    have h5 := h3.tendsto_slope_zero_right
    refine ge_of_tendsto h5 ?_
    have h6 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) + s * Complex.I ∈ ball (y₀ : ℂ) δ := by
      refine nhdsWithin_le_nhds (h1.continuousAt.preimage_mem_nhds ?_)
      simpa using isOpen_ball.mem_nhds (hball t ht)
    filter_upwards [h6, self_mem_nhdsWithin] with s hs hs0
    have hs' : (0 : ℝ) < s := hs0
    have h7 : (t : ℂ) + s * Complex.I ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H :=
      ⟨hs, show 0 < ((t : ℂ) + s * Complex.I).im by simpa using hs'⟩
    have h8 : 0 < v s := by
      show 0 < (g ((t : ℂ) + s * Complex.I)).im
      rw [hgeq h7]
      exact hpos _ h7
    have h9 : v 0 = 0 := by
      show (g ((t : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)).im = 0
      simpa using hgreal (t : ℂ) (hball t ht) (by simp)
    show 0 ≤ s⁻¹ • (v (0 + s) - v 0)
    rw [zero_add, h9, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs'.le) h8.le
  have hemono : MonotoneOn e (Ioo (y₀ - δ) (y₀ + δ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun t ht => (hed t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hed t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hder t (interior_subset ht))
  have heinj : InjOn e (Ioo (y₀ - δ) (y₀ + δ)) := by
    intro a ha b hb hab
    have h1 : g (a : ℂ) = g (b : ℂ) := by
      refine Complex.ext hab ?_
      rw [hgreal _ (hball a ha) (by simp), hgreal _ (hball b hb) (by simp)]
    exact_mod_cast hginj (hball a ha) (hball b hb) h1
  have hesm : StrictMonoOn e (Ioo (y₀ - δ) (y₀ + δ)) := fun a ha b hb hab =>
    lt_of_le_of_ne (hemono ha hb hab.le) fun h => hab.ne (heinj ha hb h)
  -- the limit of `diskLift` on the edge
  have hedge : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) +
      t * Complex.I))
        (𝓝 (Complex.I * g (t : ℂ))) := by
      intro t ht
      set κ : ℂ → ℂ := fun w => -Complex.I * (w - (m : ℂ)) with hκ
      have hκt : κ ((m : ℂ) + t * Complex.I) = (t : ℂ) := by
        simp only [hκ]
        linear_combination -(t : ℂ) * Complex.I_mul_I
      have hτκ : ∀ w, τ (κ w) = w := fun w => by
        simp only [hτ, hκ]
        linear_combination -(w - (m : ℂ)) * Complex.I_mul_I
      have hκc : Continuous κ := continuous_const.mul (continuous_id.sub continuous_const)
      have h2 : Tendsto (fun w => Complex.I * g (κ w))
          (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) (𝓝 (Complex.I * g (t : ℂ))) := by
        have h3 : Tendsto κ (𝓝[I.openStrip] ((m : ℂ) + t * Complex.I)) (𝓝 (t : ℂ)) := by
          have h := (hκc.tendsto ((m : ℂ) + t * Complex.I)).mono_left
            (nhdsWithin_le_nhds (s := I.openStrip))
          rwa [hκt] at h
        exact ((hgat t ht).continuousAt.tendsto.comp h3).const_mul _
      refine h2.congr' ?_
      have h4 : ∀ᶠ w in 𝓝[I.openStrip] ((m : ℂ) + t * Complex.I), κ w ∈ ball (y₀ : ℂ) δ := by
        refine nhdsWithin_le_nhds (hκc.continuousAt.preimage_mem_nhds ?_)
        rw [hκt]
        exact isOpen_ball.mem_nhds (hball t ht)
      filter_upwards [h4, self_mem_nhdsWithin] with w hw hws
      have h5 : κ w ∈ ball (y₀ : ℂ) δ ∩ QuantumZipper.H := by
        refine ⟨hw, ?_⟩
        have h6 : (κ w).im = m - w.re := by simp [hκ]
        show 0 < (κ w).im
        rw [h6]
        have h7 : w.re < m := hws.2
        linarith
      rw [hgeq h5]
      simp only [hΦ, hτκ]
      linear_combination -(I.diskLift w) * Complex.I_mul_I
  -- `edgeAngle` is `e`
  have heq : ∀ t ∈ Ioo (y₀ - δ) (y₀ + δ), I.edgeAngle t = e t := by
    intro t ht
    have hbot := edge_neBot I hm t
    have h1 := hedge t ht
    show (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) I.diskLift).im = e t
    rw [h1.limUnder_eq]
    simp [he]
  have h0 : y₀ ∈ Ioo (y₀ - δ) (y₀ + δ) := ⟨by linarith, by linarith⟩
  refine ⟨⟨fun a ha b hb hab => ?_, fun t ht => ⟨_, hedge t ht⟩⟩, g, hgd, hginj, ?_, ?_, ?_⟩
  · rw [heq a ha, heq b hb]
    exact hesm ha hb hab
  · intro z hz h
    rcases lt_trichotomy z.im 0 with h1 | h1 | h1
    · exact absurd (hgneg z hz h1) (not_lt.2 h.le)
    · exact absurd (hgreal z hz h1) h.ne'
    · exact h1
  · intro z hz h
    exact ⟨hU z ⟨hz, h⟩, hgeq ⟨hz, h⟩⟩
  · rw [heq y₀ h0]
    exact Complex.ext (by simp [he]) (by simpa using hgreal _ (hball y₀ h0) (by simp))

theorem exists_edge_limit (I : AnnularCut) (hI : I.marked) (y : ℝ) : ∃ L : ℂ,
    Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 L) := by
  have hδ : 0 < min I.modulus 1 := lt_min hI.2.2.2.1 one_pos
  exact (edge_local I hI y).1.2 y ⟨by linarith, by linarith⟩

theorem edgeAngle_mono (I : AnnularCut) (hI : I.marked) : StrictMono I.edgeAngle := by
  set δ : ℝ := min I.modulus 1 with hδdef
  have hδ : 0 < δ := lt_min hI.2.2.2.1 one_pos
  have hlocal : ∀ y₀ : ℝ, StrictMonoOn I.edgeAngle (Ioo (y₀ - δ) (y₀ + δ)) := fun y₀ =>
    (edge_local I hI y₀).1.1
  intro a b hab
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hn
  set s : ℝ := (b - a) / n with hs
  have hs0 : 0 < s := div_pos (by linarith) hn0
  have hsδ : s < δ := by
    rw [hs, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hstep : ∀ x : ℝ, I.edgeAngle x < I.edgeAngle (x + s) := fun x =>
    hlocal x ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hmono : StrictMono (fun k : ℕ => I.edgeAngle (a + k * s)) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h : a + ((k + 1 : ℕ) : ℝ) * s = (a + k * s) + s := by
      push_cast
      ring
    simp only [h]
    exact hstep _
  have hn1 : 0 < n := by exact_mod_cast hn0
  have h := hmono hn1
  have h2 : a + (n : ℝ) * s = b := by
    rw [hs, mul_div_cancel₀ _ hn0.ne']
    ring
  simpa [h2] using h

theorem edgeAngle_continuous (I : AnnularCut) (hI : I.marked) : Continuous I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set line : ℝ → ℂ := fun y => (I.modulus : ℂ) + y * Complex.I with hline
  have hlc : Continuous line :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hsub : range line ⊆ closure I.openStrip := by
    rintro w ⟨y, rfl⟩
    have h : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
    rw [h, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simp [hline, hm.le]
  have hlim : ∀ w ∈ range line, ∃ L : ℂ, Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 L) := by
    rintro w ⟨y, rfl⟩
    exact exists_edge_limit I hI y
  exact Complex.continuous_im.comp
    ((continuousOn_extendFrom hsub hlim).comp_continuous hlc (fun y => mem_range_self y))

theorem receive_connected (I : AnnularCut) (hI : I.marked) (s : Bool) :
    IsPreconnected (I.receive s) := by
  set J : Set ℝ := {y | I.edgeAngle y - fullTurn * I.outer.offsets s ∈ I.outer.receivers s} with hJ
  have h : I.receive s = (fun y : ℝ => pt ((I.modulus : ℂ) + y * Complex.I)) '' J := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have hw' : (I.modulus : ℂ) + w.im * Complex.I = w := by
        have h1 : w.re = I.modulus := hw
        rw [← h1]
        exact Complex.re_add_im w
      exact ⟨w.im, hz, by simp only [hw']⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨_, by simp, rfl⟩, ?_⟩
      have h1 : (value (pt ((I.modulus : ℂ) + y * Complex.I))).im = y := by
        show ((I.modulus : ℂ) + y * Complex.I).im = y
        simp
      rw [h1]
      exact hy
  rw [h]
  have hmono : Monotone (fun y => I.edgeAngle y - fullTurn * I.outer.offsets s) := fun a b hab =>
    sub_le_sub_right ((edgeAngle_mono I hI).monotone hab) _
  have hJc : J.OrdConnected := (ordConnected_Ioo : (I.outer.receivers
      s).OrdConnected).preimage_mono hmono
  exact hJc.isPreconnected.image _ (OnePoint.continuous_coe.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn

theorem receive_relOpen (I : AnnularCut) (hI : I.marked) (s : Bool) :
    ∃ O : Region, IsOpen O ∧ I.receive s = O ∩ I.oneEdge := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcont : Continuous I.edgeAngle := edgeAngle_continuous I hI
  set J : Set ℝ := {y | I.edgeAngle y - fullTurn * I.outer.offsets s ∈ I.outer.receivers s} with hJ
  have hJo : IsOpen J :=
    (isOpen_Ioo : IsOpen (I.outer.receivers s)).preimage (hcont.sub continuous_const)
  refine ⟨pt '' (Complex.im ⁻¹' J),
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (hJo.preimage Complex.continuous_im), ?_⟩
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨⟨w, hz, rfl⟩, ⟨w, hw, rfl⟩⟩
  · rintro ⟨⟨w, hw, rfl⟩, ⟨w', hw', h⟩⟩
    exact ⟨⟨w', hw', h⟩, hw⟩

/-- A continuous `φ` with `exp φ = 1` is constant on a preconnected open set. -/
private theorem const_of_exp_eq_one {V : Set ℂ} (hVc : IsPreconnected V) {φ : ℂ → ℂ}
    (hc : ContinuousOn φ V) (h1 : ∀ z ∈ V, Complex.exp (φ z) = 1) {x y : ℂ} (hx : x ∈ V)
    (hy : y ∈ V) : φ x = φ y := by
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
  have hl : IsLocallyConstant (V.restrict φ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have h2 : ∀ᶠ b in 𝓝 a, ‖V.restrict φ b - V.restrict φ a‖ < 1 := by
      have h3 := (continuousOn_iff_continuous_restrict.1 hc).tendsto a
      exact (Metric.tendsto_nhds.1 h3 1 one_pos).mono fun b hb => by rwa [← dist_eq_norm]
    refine h2.mono fun b hb => ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp (φ b - φ a) = 1 by rw [Complex.exp_sub, h1 _ b.2, h1 _ a.2, div_one])
    have h4 : n = 0 := by
      have h5 : ‖(n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)‖ < 1 := by rwa [← hn]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at h5
      have h6 : |(n:ℝ)| < 1 := by
        nlinarith [abs_nonneg (n:ℝ), Real.pi_gt_three]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- The disk angle of the outer edge gains one turn over one turn. -/
theorem edgeAngle_one (I : AnnularCut) (hI : I.marked) (y : ℝ) :
    I.edgeAngle (y + 2 * π) = I.edgeAngle y + 2 * π := by
  obtain ⟨hd, hbd, hinj⟩ := diskLog_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hfits : I.fits := hI.2.2.2.2.2.2.2.2
  have hζ : DifferentiableOn ℂ I.diskLift I.openStrip ∧
      (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (exists_strip_log I hm hd (fun w hw => (hbd w hw).2) hfits.1)
  obtain ⟨hζd, hζe, -⟩ := hζ
  set P : ℂ := 2 * π * Complex.I with hP
  have hPre : ∀ w : ℂ, (w + P).re = w.re := fun w => by simp [hP]
  have shift : ∀ w ∈ I.openStrip, w + P ∈ I.openStrip := fun w hw => by
    show (w + P).re ∈ Ioo 0 I.modulus
    rw [hPre]; exact hw
  have hper : ∀ w : ℂ, I.diskLog (w + P) = I.diskLog w := by
    intro w
    have h : Complex.exp (w + P - (I.modulus : ℂ)) = Complex.exp (w - (I.modulus : ℂ)) := by
      rw [show w + P - (I.modulus : ℂ) = (w - (I.modulus : ℂ)) + P by ring, hP,
        Complex.exp_periodic]
    simp only [diskLog, logPoint, h]
  set F : ℂ → ℂ := fun w => I.diskLift (w + P) - I.diskLift w with hF
  have Fc : ContinuousOn F I.openStrip :=
    (hζd.continuousOn.comp (continuous_id.add continuous_const).continuousOn shift).sub
      hζd.continuousOn
  have Fe : ∀ w ∈ I.openStrip, Complex.exp (F w) = 1 := by
    intro w hw
    show Complex.exp (I.diskLift (w + P) - I.diskLift w) = 1
    rw [Complex.exp_sub, hζe _ (shift w hw), hζe w hw, hper, div_self (hbd w hw).2]
  have conv : Convex ℝ I.openStrip := (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm
  set w0 : ℂ := ((I.modulus / 2 : ℝ) : ℂ) with hw0
  have hw0m : w0 ∈ I.openStrip := by
    show w0.re ∈ Ioo 0 I.modulus
    rw [hw0, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (Fe w0 hw0m)
  have const : ∀ w ∈ I.openStrip, I.diskLift (w + P) = I.diskLift w + (n : ℂ) * P := by
    intro w hw
    have h := const_of_exp_eq_one conv.isPreconnected Fc Fe hw hw0m
    rw [hn] at h
    have h' : I.diskLift (w + P) - I.diskLift w = (n : ℂ) * P := h
    rw [← h']; ring
  have edge : ∀ t : ℝ, I.edgeAngle (t + 2 * π) = I.edgeAngle t + 2 * π * n := by
    intro t
    haveI := edge_neBot I hm t
    haveI := edge_neBot I hm (t + 2 * π)
    obtain ⟨L, hL⟩ := exists_edge_limit I hI t
    obtain ⟨L', hL'⟩ := exists_edge_limit I hI (t + 2 * π)
    have move : Tendsto (fun w : ℂ => w + P) (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + (t + 2 * π : ℝ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => shift w hw⟩
      have e : (I.modulus : ℂ) + (t + 2 * π : ℝ) * Complex.I
          = (I.modulus : ℂ) + t * Complex.I + P := by
        rw [hP]; push_cast; ring
      rw [e]
      exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    have t1 : Tendsto (fun w => I.diskLift (w + P))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 L') := hL'.comp move
    have t2 : Tendsto (fun w => I.diskLift (w + P))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + t * Complex.I)) (𝓝 (L + (n : ℂ) * P)) :=
      (hL.add_const _).congr' (eventually_mem_nhdsWithin.mono fun w hw => (const w hw).symm)
    have e := tendsto_nhds_unique t1 t2
    have a1 : I.edgeAngle t = L.im := by unfold edgeAngle; rw [hL.limUnder_eq]
    have a2 : I.edgeAngle (t + 2 * π) = L'.im := by unfold edgeAngle; rw [hL'.limUnder_eq]
    rw [a1, a2, e, hP]
    simp
    ring
  have h2π : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have n0 : 0 < n := by
    have h := edgeAngle_mono I hI (show (0 : ℝ) < 0 + 2 * π by linarith)
    rw [edge 0] at h
    have h' : (0 : ℝ) < (n : ℝ) := by
      refine lt_of_mul_lt_mul_left ?_ h2π.le
      rw [mul_zero]; linarith
    exact_mod_cast h'
  have n1 : n = 1 := by
    by_contra hne
    have n2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
    set φ := I.edgeAngle with hφ
    have big : φ 0 + 2 * π < φ (0 + 2 * π) := by
      rw [edge 0]
      nlinarith
    have mem : φ 0 + 2 * π ∈ Ioo (φ 0) (φ (0 + 2 * π)) := ⟨by linarith, big⟩
    obtain ⟨y1, hy1, hφ1⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 0 + 2 * π by linarith)
      (edgeAngle_continuous I hI).continuousOn mem
    rw [zero_add] at hy1
    obtain ⟨-, g0, g0d, g0i, -, g0v, g0c⟩ := edge_local I hI 0
    obtain ⟨-, g1, g1d, g1i, g1u, g1v, g1c⟩ := edge_local I hI y1
    set δ := min I.modulus 1 with hδ
    set r := min δ (min (y1 / 2) ((2 * π - y1) / 2)) with hr
    have r0 : 0 < r := lt_min (lt_min hm one_pos)
      (lt_min (by linarith [hy1.1]) (by linarith [hy1.2]))
    have rδ : r ≤ δ := min_le_left _ _
    have r1 : r ≤ y1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have r2 : r ≤ (2 * π - y1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have opn : ∀ (g : ℂ → ℂ) (c : ℝ), DifferentiableOn ℂ g (ball (c : ℂ) δ) →
        InjOn g (ball (c : ℂ) δ) → g '' ball (c : ℂ) r ∈ 𝓝 (g c) := by
      intro g c gd gi
      have hc : (c : ℂ) ∈ ball (c : ℂ) δ := mem_ball_self (r0.trans_le rδ)
      rcases (gd.analyticAt (isOpen_ball.mem_nhds hc)).eventually_constant_or_nhds_le_map_nhds
        with h | h
      · exfalso
        have h1 : ∀ᶠ z in 𝓝[≠] (c : ℂ), g z = g c ∧ z ∈ ball (c : ℂ) δ :=
          nhdsWithin_le_nhds (h.and (isOpen_ball.mem_nhds hc))
        obtain ⟨z, hz, hz'⟩ := (h1.and self_mem_nhdsWithin).exists
        exact hz' (gi hz.2 hc hz.1)
      · exact h (image_mem_map (ball_mem_nhds _ r0))
    have V0 := opn g0 0 g0d g0i
    have V1 := opn g1 y1 g1d g1i
    have c1 : g1 y1 = g0 ((0 : ℝ) : ℂ) + (2 * π : ℝ) := by
      rw [g1c, g0c, hφ1]; push_cast; ring
    have h0d : (((0 : ℝ) : ℂ)) ∈ ball (((0 : ℝ) : ℂ)) δ := mem_ball_self (r0.trans_le rδ)
    have up : Tendsto (fun s : ℝ => g0 ((s : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (g0 ((0 : ℝ) : ℂ))) := by
      have h1 : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((0 : ℝ) : ℂ)) := by
        have hc : Continuous fun s : ℝ => (s : ℂ) * Complex.I := by fun_prop
        have e : ((0 : ℝ) : ℂ) * Complex.I = ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_zero, zero_mul]
        have h := hc.tendsto (0 : ℝ)
        rw [e] at h
        exact h.mono_left nhdsWithin_le_nhds
      exact (g0d.differentiableAt (isOpen_ball.mem_nhds h0d)).continuousAt.tendsto.comp h1
    have e1 : ∀ᶠ s : ℝ in 𝓝[>] 0, g0 ((s : ℂ) * Complex.I) + (2 * π : ℝ) ∈ g1 '' ball (y1 : ℂ) r := by
      refine (up.add_const _).eventually ?_
      rw [← c1]; exact V1
    have e2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r := nhdsWithin_le_nhds (Iio_mem_nhds r0)
    obtain ⟨s, ⟨⟨z1, hz1, hz1e⟩, sr⟩, s0⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
    have s0' : (0 : ℝ) < s := s0
    set z0 : ℂ := (s : ℂ) * Complex.I with hz0
    have z0r : ‖z0‖ < r := by
      rw [hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg s0'.le]
      exact sr
    have z0b : z0 ∈ ball (((0 : ℝ) : ℂ)) δ := by
      rw [Complex.ofReal_zero, mem_ball_zero_iff]
      exact z0r.trans_le rδ
    have z0i : 0 < z0.im := by simpa [hz0] using s0'
    obtain ⟨w0s, v0⟩ := g0v z0 z0b z0i
    have p0 : 0 < (g0 z0).im := by
      have h1 := hbd _ w0s
      have h2 := Real.log_neg (norm_pos_iff.2 h1.2) h1.1
      rw [← hζe _ w0s, Complex.norm_exp, Real.log_exp] at h2
      rw [v0]
      simpa using h2
    have z1b : z1 ∈ ball (y1 : ℂ) δ := ball_subset_ball rδ hz1
    have z1i : 0 < z1.im := by
      refine g1u z1 z1b ?_
      rw [hz1e]
      simpa using p0
    obtain ⟨w1s, v1⟩ := g1v z1 z1b z1i
    have lifts : I.diskLift ((I.modulus : ℂ) + Complex.I * z1)
        = I.diskLift ((I.modulus : ℂ) + Complex.I * z0) + P := by
      have h : -Complex.I * I.diskLift ((I.modulus : ℂ) + Complex.I * z1)
          = -Complex.I * I.diskLift ((I.modulus : ℂ) + Complex.I * z0) + (2 * π : ℝ) := by
        rw [← v1, ← v0]; exact hz1e
      rw [hP]
      push_cast at h
      linear_combination Complex.I * h + (I.diskLift ((I.modulus : ℂ) + Complex.I * z1)
        - I.diskLift ((I.modulus : ℂ) + Complex.I * z0)) * Complex.I_mul_I
    have dl : I.diskLog ((I.modulus : ℂ) + Complex.I * z1)
        = I.diskLog ((I.modulus : ℂ) + Complex.I * z0) := by
      rw [← hζe _ w1s, ← hζe _ w0s, lifts, hP, Complex.exp_periodic]
    have h3 := hinj _ w1s _ w0s dl
    rw [add_sub_cancel_left, add_sub_cancel_left] at h3
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h4 : z1 - z0 = (k : ℂ) * (2 * π) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      rw [mul_sub, hk]; ring
    have h5 : ‖z1 - (y1 : ℂ)‖ < r := by
      rw [← dist_eq_norm]; exact mem_ball.1 hz1
    have h6 : ‖(k : ℂ) * (2 * π) - (y1 : ℂ)‖ < 2 * r := by
      have e : (k : ℂ) * (2 * π) - (y1 : ℂ) = (z1 - (y1 : ℂ)) - z0 := by rw [← h4]; ring
      rw [e]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have h7 : |(k : ℝ) * (2 * π) - y1| < 2 * r := by
      have e : (k : ℂ) * (2 * π) - (y1 : ℂ) = (((k : ℝ) * (2 * π) - y1 : ℝ) : ℂ) := by push_cast; ring
      rwa [e, Complex.norm_real, Real.norm_eq_abs] at h6
    obtain ⟨h8, h9⟩ := abs_lt.1 h7
    have k0 : (0 : ℝ) < k := by
      refine lt_of_mul_lt_mul_right ?_ h2π.le
      rw [zero_mul]; linarith
    have k1 : (k : ℝ) < 1 := by
      refine lt_of_mul_lt_mul_right ?_ h2π.le
      rw [one_mul]; linarith
    have k0' : 0 < k := by exact_mod_cast k0
    have k1' : k < 1 := by exact_mod_cast k1
    omega
  rw [edge y, n1, Int.cast_one, mul_one]

end AnnularCut

namespace E3

theorem edgeTurn : EdgeTurn := by
  intro I hI y k
  have one : ∀ t : ℝ, I.edgeAngle (t + fullTurn) = I.edgeAngle t + fullTurn := fun t =>
    AnnularCut.edgeAngle_one I hI t
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
      have e : y + fullTurn * ((j + 1 : ℤ) : ℝ) = y + fullTurn * ((j : ℤ) : ℝ) + fullTurn := by
        push_cast; ring
      rw [e, one, ih]
      push_cast; ring
  | pred j ih =>
      have e : y + fullTurn * ((-j : ℤ) : ℝ)
          = y + fullTurn * ((-j - 1 : ℤ) : ℝ) + fullTurn := by
        push_cast; ring
      rw [e, one] at ih
      have h : I.edgeAngle (y + fullTurn * ((-j - 1 : ℤ) : ℝ))
          = I.edgeAngle y + fullTurn * ((-j : ℤ) : ℝ) - fullTurn := by rw [← ih]; ring
      rw [h]
      push_cast; ring

/-- `CutUnique` from the one remaining part. -/
theorem cutUnique_of_liftShift (hL : LiftShift) : CutUnique :=
  cutUnique_of modulusUnique driverUnique forceUnique (turnUnique_of hL edgeTurn) (pairUnique_of hL)

end E3

end IGBlueprint
end

section

end

#print axioms IGBlueprint.E3.cutUnique_of_liftShift
