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
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N77_5Second
import IGBlueprint.Lib.N77_5RayOuter
import IGBlueprint.Lib.N53_2FinExp
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N29_5FinCurve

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
/-! Root of E5 (`IGBlueprint.E3.rules`) of node 78.1: three open pieces and, without further gaps, the statement of `rules`.

Over `PiecesE3` f9dd88be669d: the trial's field is sampled by `δ.field` from the source's uniform number, so `Observed`
no longer forces success to have mass 0 (`MEMBER-Observed.md, paper). No statement here changed in text.
By w1.

* `held_rules` (deep): given the cut and ONE crossing, the other crossing has the law of `crossingKernel`. This is the end
  of the proof of lem:annobserver (IG.tex, "This proves both normalized conditional laws") with sec:twoannular:
  independent chordal flow lines in the chambers, the terminal chamber, the ordering and the first match. 27.1, 27.3-27.5,
  28.3, 4.1, 4.5, 4.6.
* `held_determines` (elementary): each crossing is a measurable function `h` of the cut and its full path (the lift of the
  cut piece which starts at the mark); the FIRST path is in turn a function `g` of the cut and its crossing (stub, crossing,
  tail of the outer line); the cut and the two crossings are a crossing. On success these are `OuterTrial.success`.
* `inner_independent`: the second path is NOT a function of the cut and its crossing: before the mark `O` it has chords
  inside the filled stub `K`. lem:singlestub: given the first path they are independent chords whose law depends only on the
  retained segment; lem:annobserver: "no successful observation enters an enclosed disk of K, so its independent q
  coordinate integrates to one". So holding the whole second path says no more about the first crossing.

The first clause of `rules` (the two rules given the data) is disintegration of `held_rules`: nothing is needed about
uniqueness of `crossingKernel`. The other two clauses are `held_rules` with the condition replaced, by `held_determines`
for the first path and by `inner_independent` for the second.
Statements are for the success law `M`; if success has mass 0 then `M = 0` and the pieces are empty. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P J : Measure DirectedPair)

/-- E5, the deep part. -/
theorem held_rules (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (j : Bool) :
    Conditional (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, pr x.crossing j)) (fun x => pr x.crossing (!j))
      (fun z N => z.1.crossingKernel p z.2 (!j) N) := by
  sorry

/-- E5, the elementary part. -/
theorem held_determines (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) :
    let M := normalize (onSuccess (S.R δ u D))
    (∀ᵐ z ∂M.map (fun x => (x.data, x.crossing)), z.1.crossing z.2) ∧
    (∀ j : Bool, ∃ h : AnnularCut × Curve → Curve, Measurable h ∧
      (∀ᵐ x ∂M, h (x.data, pr x.full j) = pr x.crossing j) ∧
      ∀ᵐ z ∂M.map (fun x => (x.data, pr x.full j)), logCrossing z.1 j z.2 (h z)) ∧
    ∃ g : AnnularCut × Curve → Curve, Measurable g ∧ ∀ᵐ x ∂M, g (x.data, x.crossing.1) = x.full.1 := by
  sorry

/-- E5, the chords of the second path inside the filled stub. -/
theorem inner_independent (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) (h : AnnularCut × Curve → Curve) (hh : Measurable h)
    (hae : ∀ᵐ x ∂normalize (onSuccess (S.R δ u D)), h (x.data, x.full.2) = x.crossing.2)
    (K : AnnularCut × Curve → Measure Curve)
    (hK : Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.crossing.2)) (fun x => x.crossing.1) K) :
    Given (normalize (onSuccess (S.R δ u D))) (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z => K (z.1, h z)) := by
  sorry

/-! ### Measure theory (proved) -/

section Glue

variable {Ω Z A B : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace B]

theorem exists_markov [Nonempty B] (ν : Measure Z) (K : Z → Measure B) (hK : AEMeasurable K ν)
    (hp : ∀ᵐ z ∂ν, IsProbabilityMeasure (K z)) :
    ∃ L : Kernel Z B, IsMarkovKernel L ∧ K =ᵐ[ν] L := by
  set K0 := hK.mk K with hK0
  have hm : Measurable K0 := hK.measurable_mk
  set s := {z | K0 z univ = 1} with hs
  have hsm : MeasurableSet s :=
    (Measure.measurable_coe MeasurableSet.univ).comp hm (measurableSet_singleton 1)
  let L : Kernel Z B := ⟨fun z => if z ∈ s then K0 z else Measure.dirac (Classical.arbitrary B),
    Measurable.ite hsm hm measurable_const⟩
  refine ⟨L, ⟨fun z => ?_⟩, ?_⟩
  · show IsProbabilityMeasure (if z ∈ s then K0 z else Measure.dirac (Classical.arbitrary B))
    split_ifs with h
    · exact ⟨h⟩
    · infer_instance
  · filter_upwards [hK.ae_eq_mk, hp] with z hz hzp
    show K z = if z ∈ s then K0 z else Measure.dirac (Classical.arbitrary B)
    have h : z ∈ s := by
      show K0 z univ = 1
      have hz' : K0 z = K z := hz.symm
      rw [hz']; exact measure_univ
    rw [if_pos h]; exact hz

theorem conditional_map (M : Measure Ω) (T : Ω → Z) (hT : Measurable T) (F : Z → A) (G : Z → B)
    (hF : Measurable F) (hG : Measurable G) (R : A → Measure B → Prop)
    (h : Conditional M (fun x => F (T x)) (fun x => G (T x)) R) : Conditional (M.map T) F G R := by
  obtain ⟨K, ⟨-, -, hKm, hKp, hK⟩, hR⟩ := h
  have e : (M.map T).map F = M.map (fun x => F (T x)) := Measure.map_map hF hT
  refine ⟨K, ⟨hF.aemeasurable, hG.aemeasurable, by rw [e]; exact hKm, by rw [e]; exact hKp, ?_⟩,
    by rw [e]; exact hR⟩
  intro S U hS hU
  have h1 : (M.map T) {ω | F ω ∈ S ∧ G ω ∈ U} = M {x | F (T x) ∈ S ∧ G (T x) ∈ U} :=
    Measure.map_apply hT ((hF hS).inter (hG hU))
  have h2 : ∫⁻ ω in F ⁻¹' S, K (F ω) U ∂(M.map T)
      = ∫⁻ x in (fun x => F (T x)) ⁻¹' S, K (F (T x)) U ∂M := by
    have hk : AEMeasurable (fun ω => K (F ω) U) (M.map T) :=
      (Measure.measurable_coe hU).comp_aemeasurable
        ((show AEMeasurable K ((M.map T).map F) by rw [e]; exact hKm).comp_measurable hF)
    rw [Measure.restrict_map hT (hF hS)]
    exact lintegral_map' (hk.mono_measure (by
      rw [← Measure.restrict_map hT (hF hS)]; exact Measure.restrict_le_self)) hT.aemeasurable
  rw [h1, h2]
  exact hK S U hS hU

theorem conditional_swap (N : Measure (A × B)) (R : B → Measure A → Prop)
    (h : Conditional (N.map Prod.swap) Prod.fst Prod.snd R) : Conditional N Prod.snd Prod.fst R := by
  obtain ⟨K, ⟨-, -, hKm, hKp, hK⟩, hR⟩ := h
  have e : (N.map Prod.swap).map Prod.fst = N.map Prod.snd := by
    rw [Measure.map_map measurable_fst measurable_swap]; rfl
  rw [e] at hKm hKp hR
  refine ⟨K, ⟨measurable_snd.aemeasurable, measurable_fst.aemeasurable, hKm, hKp, ?_⟩, hR⟩
  intro S U hS hU
  have h1 := hK S U hS hU
  have h2 : (N.map Prod.swap) {ω | ω.1 ∈ S ∧ ω.2 ∈ U} = N {ω | ω.2 ∈ S ∧ ω.1 ∈ U} :=
    Measure.map_apply measurable_swap ((measurable_fst hS).inter (measurable_snd hU))
  have hk : AEMeasurable (fun ω : B × A => K ω.1 U) (N.map Prod.swap) :=
    (Measure.measurable_coe hU).comp_aemeasurable
      ((show AEMeasurable K ((N.map Prod.swap).map Prod.fst) by rw [e]; exact hKm).comp_measurable measurable_fst)
  have h3 : ∫⁻ ω in Prod.fst ⁻¹' S, K ω.1 U ∂(N.map Prod.swap) = ∫⁻ ω in Prod.snd ⁻¹' S, K ω.2 U ∂N := by
    rw [Measure.restrict_map measurable_swap (measurable_fst hS)]
    exact lintegral_map' (hk.mono_measure (by
      rw [← Measure.restrict_map measurable_swap (measurable_fst hS)]; exact Measure.restrict_le_self))
      measurable_swap.aemeasurable
  rw [h2, h3] at h1
  exact h1

/-- A conditional law given `(z, a)` gives, for almost every `z`, a conditional law given `a` inside the fibre of `z`. -/
theorem fibre_conditional [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B] [Nonempty B]
    (ρ : Measure (Z × A × B)) [IsFiniteMeasure ρ] (R : Z → A → Measure B → Prop)
    (h : Conditional ρ (fun w => (w.1, w.2.1)) (fun w => w.2.2) (fun y N => R y.1 y.2 N)) :
    ∀ᵐ z ∂ρ.fst, Conditional (ρ.condKernel z) Prod.fst Prod.snd (fun a N => R z a N) := by
  obtain ⟨K, ⟨-, -, hKm, hKp, hK⟩, hR⟩ := h
  have hF : Measurable fun w : Z × A × B => (w.1, w.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hG : Measurable fun w : Z × A × B => w.2.2 := measurable_snd.comp measurable_snd
  obtain ⟨L, hL, hKL⟩ := exists_markov _ K hKm hKp
  set κ1 : Kernel Z A := Kernel.fst ρ.condKernel with hκ1
  set ν := ρ.map (fun w : Z × A × B => (w.1, w.2.1)) with hνd
  have hν : ν = ρ.fst ⊗ₘ κ1 := by
    have e : (fun w : Z × A × B => (w.1, w.2.1)) = Prod.map id Prod.fst := rfl
    rw [hνd, e]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq]
  have h3 : ρ.map MeasurableEquiv.prodAssoc.symm = ν ⊗ₘ L := by
    refine Measure.ext_prod fun {S U} hS hU => ?_
    rw [Measure.map_apply (MeasurableEquiv.measurable _) (hS.prod hU), Measure.compProd_apply_prod hS hU]
    have e : MeasurableEquiv.prodAssoc.symm ⁻¹' (S ×ˢ U)
        = {w : Z × A × B | (w.1, w.2.1) ∈ S ∧ w.2.2 ∈ U} := rfl
    rw [e, hK S U hS hU]
    have e2 : ∫⁻ a in S, L a U ∂ν = ∫⁻ w in (fun w : Z × A × B => (w.1, w.2.1)) ⁻¹' S, L (w.1, w.2.1) U ∂ρ :=
      setLIntegral_map hS (L.measurable_coe hU) hF
    rw [e2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hF.aemeasurable hKL] with w hw
    rw [hw]
  have hρ : ρ = ρ.fst ⊗ₘ (κ1 ⊗ₖ L) := by
    have h4 : (ρ.fst ⊗ₘ (κ1 ⊗ₖ L)).map MeasurableEquiv.prodAssoc.symm = ρ.map MeasurableEquiv.prodAssoc.symm := by
      rw [Measure.compProd_assoc, ← hν, h3]
    have h5 := congrArg (Measure.map MeasurableEquiv.prodAssoc) h4
    rw [MeasurableEquiv.map_map_symm, MeasurableEquiv.map_map_symm] at h5
    exact h5.symm
  have hc : ρ.condKernel =ᵐ[ρ.fst] (κ1 ⊗ₖ L : Kernel Z (A × B)) := by
    exact (eq_condKernel_of_measure_eq_compProd (κ1 ⊗ₖ L) hρ).mono fun _ h => h.symm
  have hR' : ∀ᵐ y ∂(ρ.fst ⊗ₘ κ1), R y.1 y.2 (L y) := by
    rw [← hν]
    filter_upwards [hR, hKL] with y hy hy2
    rw [← hy2]; exact hy
  filter_upwards [hc, Measure.ae_ae_of_ae_compProd hR'] with z hz hz2
  set Mz : Kernel A B := L.comap (fun a => (z, a)) measurable_prodMk_left with hMz
  have : IsMarkovKernel Mz := by rw [hMz]; infer_instance
  have hJ : ρ.condKernel z = (κ1 z) ⊗ₘ Mz := by
    rw [hz]
    ext s hs
    rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
    rfl
  have hfst : (ρ.condKernel z).map Prod.fst = κ1 z := by
    rw [hJ]
    exact Measure.fst_compProd _ _
  refine ⟨fun a => Mz a, ⟨measurable_fst.aemeasurable, measurable_snd.aemeasurable, Mz.measurable.aemeasurable,
    Eventually.of_forall fun a => IsMarkovKernel.isProbabilityMeasure a, ?_⟩, by rw [hfst]; exact hz2⟩
  intro S U hS hU
  have h1 : (ρ.condKernel z) {ω | ω.1 ∈ S ∧ ω.2 ∈ U} = ∫⁻ a in S, Mz a U ∂(κ1 z) := by
    have e : {ω : A × B | ω.1 ∈ S ∧ ω.2 ∈ U} = S ×ˢ U := rfl
    rw [e, hJ, Measure.compProd_apply_prod hS hU]
  have h2 : ∫⁻ ω in Prod.fst ⁻¹' S, Mz ω.1 U ∂(ρ.condKernel z) = ∫⁻ a in S, Mz a U ∂(κ1 z) := by
    rw [← hfst]
    exact (setLIntegral_map hS (Mz.measurable_coe hU) measurable_fst).symm
  rw [h1, h2]

end Glue

/-! ### The statement of `rules` -/

theorem rules_of_pieces (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (hJ : J = P) (δ : Decor)
    (hδ : Observed p P u δ) (e : Exp) (S : Source p J e) (D : ℝ) :
    let M := normalize (onSuccess (S.R δ u D))
    Conditional M (fun x => x.data) OuterTrial.crossing (fun I => I.twoRules p) ∧
    Conditional M (fun x => (x.data, x.full.1)) (fun x => x.crossing.2)
      (fun z N => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true N) ∧
    Conditional M (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z N => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false N) := by
  intro M
  have hfin : IsFiniteMeasure (onSuccess (S.R δ u D)) := by
    unfold onSuccess Source.R; infer_instance
  have hM : IsFiniteMeasure M := by
    show IsFiniteMeasure (normalize (onSuccess (S.R δ u D)))
    unfold normalize
    by_cases h : onSuccess (S.R δ u D) = 0
    · rw [h, smul_zero]; infer_instance
    · exact Measure.smul_finite _ (ENNReal.inv_ne_top.2 (Measure.measure_univ_ne_zero.2 h))
  have hT : Measurable fun T : OuterTrial =>
      (T.observation, T.data, T.auxiliary, T.crossing, T.full, T.field, T.test) := comap_measurable _
  have hdata : Measurable fun x : OuterTrial => x.data := measurable_fst.comp (measurable_snd.comp hT)
  have hcr : Measurable fun x : OuterTrial => x.crossing :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT)))
  have hfull : Measurable fun x : OuterTrial => x.full :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hT))))
  obtain ⟨hcross, hdet, g, hg, haeg⟩ := held_determines p P J hp hP u hu hJ δ hδ e S D
  have held (j : Bool) := held_rules p P J hp hP u hu hJ δ hδ e S D j
  -- the clause with the first path held
  have full1 : Conditional M (fun x => (x.data, x.full.1)) (fun x => x.crossing.2)
      (fun z N => ∃ A : Curve, logCrossing z.1 false z.2 A ∧ z.1.crossingKernel p A true N) := by
    obtain ⟨h, hh, hae0, hlog0⟩ := hdet false
    have hae : ∀ᵐ x ∂M, h (x.data, x.full.1) = x.crossing.1 := hae0
    have hlog : ∀ᵐ z ∂M.map (fun x => (x.data, x.full.1)), logCrossing z.1 false z.2 (h z) := hlog0
    have h0 : Conditional M (fun x => (x.data, x.crossing.1)) (fun x => x.crossing.2)
        (fun z N => z.1.crossingKernel p z.2 true N) := held false
    obtain ⟨K, ⟨-, hG, hKm, hKp, hK⟩, hR⟩ := h0
    set T := fun x : OuterTrial => (x.data, x.full.1) with hTd
    set U := fun x : OuterTrial => (x.data, x.crossing.1) with hUd
    have hTm : Measurable T := hdata.prodMk (measurable_fst.comp hfull)
    set ψ := fun z : AnnularCut × Curve => (z.1, h z) with hψd
    have hψ : Measurable ψ := measurable_fst.prodMk hh
    set φ := fun y : AnnularCut × Curve => (y.1, g y) with hφd
    have hφ : Measurable φ := measurable_fst.prodMk hg
    have hTU : ∀ᵐ x ∂M, T x = φ (U x) ∧ U x = ψ (T x) := by
      filter_upwards [hae, haeg] with x hx hxg
      refine ⟨?_, ?_⟩
      · show (x.data, x.full.1) = (x.data, g (x.data, x.crossing.1))
        rw [hxg]
      · show (x.data, x.crossing.1) = (x.data, h (x.data, x.full.1))
        rw [hx]
    have hmap : (M.map T).map ψ = M.map U := by
      rw [Measure.map_map hψ hTm]
      exact Measure.map_congr (hTU.mono fun x hx => hx.2.symm)
    rw [← hmap] at hKm hKp hR
    refine ⟨fun z => K (ψ z), ⟨hTm.aemeasurable, hG, hKm.comp_measurable hψ,
      ae_of_ae_map hψ.aemeasurable hKp, ?_⟩, ?_⟩
    · intro A B hA hB
      have h1 : M {x | T x ∈ A ∧ x.crossing.2 ∈ B} = M {x | U x ∈ φ ⁻¹' A ∧ x.crossing.2 ∈ B} := by
        refine measure_congr (hTU.mono fun x hx => ?_)
        show (T x ∈ A ∧ x.crossing.2 ∈ B) = (φ (U x) ∈ A ∧ x.crossing.2 ∈ B)
        rw [← hx.1]
      have hset : (T ⁻¹' A : Set OuterTrial) =ᵐ[M] (U ⁻¹' (φ ⁻¹' A) : Set OuterTrial) := by
        refine hTU.mono fun x hx => ?_
        show (T x ∈ A) = (φ (U x) ∈ A)
        rw [← hx.1]
      rw [h1, hK _ B (hφ hA) hB, Measure.restrict_congr_set hset]
      refine lintegral_congr_ae (ae_restrict_of_ae (hTU.mono fun x hx => ?_))
      show K (U x) B = K (ψ (T x)) B
      rw [← hx.2]
    · filter_upwards [hlog, ae_of_ae_map hψ.aemeasurable hR] with z hz hz2
      exact ⟨h z, hz, hz2⟩
  -- the clause with the second path held
  have full2 : Conditional M (fun x => (x.data, x.full.2)) (fun x => x.crossing.1)
      (fun z N => ∃ A : Curve, logCrossing z.1 true z.2 A ∧ z.1.crossingKernel p A false N) := by
    obtain ⟨h, hh, hae0, hlog0⟩ := hdet true
    have hae : ∀ᵐ x ∂M, h (x.data, x.full.2) = x.crossing.2 := hae0
    have hlog : ∀ᵐ z ∂M.map (fun x => (x.data, x.full.2)), logCrossing z.1 true z.2 (h z) := hlog0
    have h0 : Conditional M (fun x => (x.data, x.crossing.2)) (fun x => x.crossing.1)
        (fun z N => z.1.crossingKernel p z.2 false N) := held true
    obtain ⟨K, hK, hR⟩ := h0
    have hTm : Measurable fun x : OuterTrial => (x.data, x.full.2) := hdata.prodMk (measurable_snd.comp hfull)
    set ψ := fun z : AnnularCut × Curve => (z.1, h z) with hψd
    have hψ : Measurable ψ := measurable_fst.prodMk hh
    have hmap : (M.map (fun x => (x.data, x.full.2))).map ψ = M.map (fun x => (x.data, x.crossing.2)) := by
      rw [Measure.map_map hψ hTm]
      refine Measure.map_congr (hae.mono fun x hx => ?_)
      show (x.data, h (x.data, x.full.2)) = (x.data, x.crossing.2)
      rw [hx]
    rw [← hmap] at hR
    refine ⟨fun z => K (ψ z), inner_independent p P J hp hP u hu hJ δ hδ e S D h hh hae K hK, ?_⟩
    filter_upwards [hlog, ae_of_ae_map hψ.aemeasurable hR] with z hz hz2
    exact ⟨h z, hz, hz2⟩
  refine ⟨?_, full1, full2⟩
  -- the two rules, by disintegration over the data
  set ρ : Measure (AnnularCut × DirectedPair) := M.map (fun x => (x.data, x.crossing)) with hρd
  have hpm : Measurable fun x : OuterTrial => (x.data, x.crossing) := hdata.prodMk hcr
  have hfst : ρ.fst = M.map (fun x => x.data) := by
    rw [Measure.fst, hρd, Measure.map_map measurable_fst hpm]; rfl
  refine ⟨fun I => ρ.condKernel I, ⟨hdata.aemeasurable, hcr.aemeasurable, ρ.condKernel.measurable.aemeasurable,
    Eventually.of_forall fun I => IsMarkovKernel.isProbabilityMeasure I, ?_⟩, ?_⟩
  · intro A B hA hB
    have h1 : M {x | x.data ∈ A ∧ x.crossing ∈ B} = ρ (A ×ˢ B) := by
      rw [hρd, Measure.map_apply hpm (hA.prod hB)]; rfl
    rw [h1, ← Measure.setLIntegral_condKernel_eq_measure_prod hA hB, hfst]
    exact setLIntegral_map hA (ρ.condKernel.measurable_coe hB) hdata
  rw [← hfst]
  -- first rule
  have r1 : ∀ᵐ I ∂ρ.fst, Conditional (ρ.condKernel I) Prod.fst Prod.snd (fun A N => I.crossingKernel p A true N) := by
    refine fibre_conditional ρ (fun I A N => I.crossingKernel p A true N) ?_
    exact conditional_map M _ hpm (fun w => (w.1, w.2.1)) (fun w => w.2.2)
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd) _
      (held false)
  -- second rule, on the swapped pair
  set ρs : Measure (AnnularCut × Curve × Curve) := ρ.map (Prod.map id Prod.swap) with hρs
  have hsm : Measurable (Prod.map id Prod.swap : AnnularCut × Curve × Curve → AnnularCut × Curve × Curve) :=
    measurable_id.prodMap measurable_swap
  have hsfst : ρs.fst = ρ.fst := by
    rw [Measure.fst, hρs, Measure.map_map measurable_fst hsm]; rfl
  have r2 : ∀ᵐ I ∂ρs.fst, Conditional (ρs.condKernel I) Prod.fst Prod.snd (fun A N => I.crossingKernel p A false N) := by
    refine fibre_conditional ρs (fun I A N => I.crossingKernel p A false N) ?_
    have e : ρs = M.map (fun x => (x.data, x.crossing.swap)) := by
      rw [hρs, hρd, Measure.map_map hsm hpm]; rfl
    rw [e]
    exact conditional_map M _ (hdata.prodMk (measurable_swap.comp hcr)) (fun w => (w.1, w.2.1)) (fun w => w.2.2)
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (measurable_snd.comp measurable_snd) _
      (held true)
  have hsw : ρs.condKernel =ᵐ[ρ.fst] ρ.condKernel.map Prod.swap := by
    have e : ρs = ρ.fst ⊗ₘ (ρ.condKernel.map Prod.swap) := by
      rw [hρs, Measure.compProd_map measurable_swap, ρ.disintegrate ρ.condKernel]
    have : IsMarkovKernel (ρ.condKernel.map Prod.swap) := Kernel.IsMarkovKernel.map _ measurable_swap
    have h1 := eq_condKernel_of_measure_eq_compProd (ρ := ρs) (ρ.condKernel.map Prod.swap) (by rw [hsfst]; exact e)
    rw [hsfst] at h1
    exact h1.mono fun _ h => h.symm
  have hc : ∀ᵐ I ∂ρ.fst, ∀ᵐ c ∂ρ.condKernel I, I.crossing c := by
    refine Measure.ae_ae_of_ae_compProd (p := fun z : AnnularCut × DirectedPair => z.1.crossing z.2) ?_
    rw [ρ.disintegrate ρ.condKernel]
    exact hcross
  rw [hsfst] at r2
  filter_upwards [r1, r2, hsw, hc] with I h1 h2 h3 h4
  refine ⟨IsMarkovKernel.isProbabilityMeasure I, h4, h1, conditional_swap _ _ ?_⟩
  have e : (ρ.condKernel I).map Prod.swap = ρs.condKernel I := by
    rw [h3, Kernel.map_apply _ measurable_swap]
  rw [e]
  exact h2


end IGBlueprint.E3
end

section
/-! Root of `stub_lenses` (node 78.1, geometry of lem:singlestub). The statement of the task is derived from
five named statements: `OuterMeasurable` and `FirstGeometry` (both already in the task list, with their own
suppliers) and three new deterministic pieces `FacesAreLenses`, `OuterFromChords`, `SecondFromStub`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The traversal of one lens of the first path `A` by the second path `B` (the `part` of `pairComponents`). -/
def lensPart (A : Curve) (l : Lens) (B : Curve) : Curve := l.traversal (relativeLift (heldLift A) B).packedLine

/-- The last time of the second path inside the filled stub of the first one (`0` if there is none): the access `O`. -/
def accessTime (s : ℝ) (x : DirectedPair) : ℝ :=
  sSup {t | t ∈ unitInterval ∧ x.2.run t ∈ interior (stubHull (orderedPrefix x.1 s))}

/-- The retained segment and the second path from the access on. -/
def stubOuter (s : ℝ) (x : DirectedPair) : Curve × Curve :=
  (orderedPrefix x.1 s, x.2.part (accessTime s x) 1)

/-- The indices of the bounded faces of a stub: the first point of `planeList` in each. Read from the stub alone. -/
def faceIdx (S : Curve) : Set ℕ :=
  {m | pt (planeList m) ∈ S.traceᶜ ∧ pt (planeList m) ∉ connectedComponentIn S.traceᶜ pole ∧
    ∀ i < m, pt (planeList i) ∉ connectedComponentIn S.traceᶜ (pt (planeList m))}

/-- `l` is a normalized lens of `A` whose first point of `planeList` has index `m`. -/
def stubLensAt (A : Curve) (m : ℕ) (l : Lens) : Prop :=
  (l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled) ∧ planeList m ∈ l.physical ∧
    ∀ i < m, planeList i ∉ l.physical

def lensAt (A : Curve) (m : ℕ) : Lens := Classical.epsilon (stubLensAt A m)

def lensIdx (A : Curve) : Set ℕ := {m | ∃ l, stubLensAt A m l}

/-- What is used of the first path: it holds almost surely. -/
def GoodFirst (s : ℝ) (A : Curve) : Prop :=
  A ∈ properCurves ∧ stubGeometry A ∧ singleTip A s ∧
    ∀ U, IsComp ((heldLift A).gapRegion ((heldLift A).translate 1)) U →
      ∃ l : Lens, (l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled) ∧ points l.dom = U

/-- What is used of the second path given the first: it holds almost surely. -/
def GoodSecond (A B : Curve) : Prop :=
  B ∈ properCurves ∧ orderedLifts (heldLift A) (relativeLift (heldLift A) B) (A, B) ∧
  (∀ l : Lens, l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled →
    l.crosses (relativeLift (heldLift A) B).packedLine) ∧
  ∀ l j : Lens, l.incident (heldLift A) ((heldLift A).translate 1) ∧ l.scaled →
    j.incident (heldLift A) ((heldLift A).translate 1) ∧ j.scaled →
    (heldLift A).packedLine.precedes l.exit j.entry →
    (relativeLift (heldLift A) B).packedLine.precedes l.exit j.entry

/-! ### The pieces -/

/-- Supplier: `stubOuter_aemeasurable` of the task file. -/
def OuterMeasurable (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) (n : ℕ) : Prop :=
  AEMeasurable (stubOuter (u - (n : ℝ))) P

/-- Supplier: `geometry_ae` (node 77.5). -/
def FirstGeometry (P : Measure DirectedPair) : Prop :=
  ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ stubGeometry x.1

/-- Piece 1: there is a lens, and every bounded face of the stub is a lens of the whole first path. -/
def FacesAreLenses : Prop :=
  ∀ (s : ℝ) (A : Curve), GoodFirst s A → (∃ B, GoodSecond A B) →
    (lensIdx A).Nonempty ∧ faceIdx (orderedPrefix A s) ⊆ lensIdx A

/-- Piece 2: the outer part is fixed by the chords of the lenses outside the stub. -/
def OuterFromChords : Prop :=
  ∀ (s : ℝ) (A : Curve), GoodFirst s A → ∀ B B' : Curve, GoodSecond A B → GoodSecond A B' →
    (∀ m ∈ lensIdx A \ faceIdx (orderedPrefix A s), lensPart A (lensAt A m) B = lensPart A (lensAt A m) B') →
    (stubOuter s (A, B)).2 = (stubOuter s (A, B')).2

/-- Piece 3: one Borel map, which does not see `A`, puts the second path together. -/
def SecondFromStub : Prop :=
  ∀ s : ℝ, ∃ h : (Curve × Curve) × (ℕ → Curve) → Curve, Measurable h ∧
    ∀ A : Curve, GoodFirst s A → ∀ B : Curve, GoodSecond A B → ∀ ζ : ℕ → Curve,
      (∀ m ∈ faceIdx (orderedPrefix A s), ζ m = lensPart A (lensAt A m) B) → B = h (stubOuter s (A, B), ζ)

/-! ### The root -/

theorem eq_compProd_of_given {P : Measure DirectedPair} [IsFiniteMeasure P] {κ : Kernel Curve Curve}
    [IsMarkovKernel κ] (h : Given P Prod.fst Prod.snd (fun A => κ A)) : P = (P.map Prod.fst).compProd κ := by
  refine Measure.ext_prod fun {S T} hS hT => ?_
  have h5 := h.2.2.2.2 S T hS hT
  rw [show (S ×ˢ T : Set DirectedPair) = {ω | Prod.fst ω ∈ S ∧ Prod.snd ω ∈ T} from rfl, h5,
    show {ω : DirectedPair | Prod.fst ω ∈ S ∧ Prod.snd ω ∈ T} = S ×ˢ T from rfl,
    Measure.compProd_apply_prod hS hT, setLIntegral_map hS (κ.measurable_coe hT) measurable_fst]

theorem lensAt_spec {A : Curve} {m : ℕ} (h : m ∈ lensIdx A) : stubLensAt A m (lensAt A m) :=
  Classical.epsilon_spec h

theorem lensAt_injOn (A : Curve) : InjOn (fun m => (lensAt A m).dom) (lensIdx A) := by
  intro m hm k hk h
  have e : (lensAt A m).physical = (lensAt A k).physical := by
    simp only at h
    unfold Lens.physical
    rw [h]
  have a := lensAt_spec hm
  have b := lensAt_spec hk
  rcases lt_trichotomy m k with c | c | c
  · exact (b.2.2 m c (e ▸ a.2.1)).elim
  · exact c
  · exact (a.2.2 k c (e.symm ▸ b.2.1)).elim

theorem stub_lenses_of (hF : FacesAreLenses) (hO : OuterFromChords) (hS : SecondFromStub)
    (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (n : ℕ) (hM : OuterMeasurable p P u n) (hG : FirstGeometry P) :
    ∃ h : (Curve × Curve) × (ℕ → Curve) → Curve, Measurable h ∧
      ∀ κ : Kernel Curve Curve, IsMarkovKernel κ → Given P Prod.fst Prod.snd (fun A => κ A) →
        ∀ᵐ A ∂P.map Prod.fst, pairComponents p A (κ A) →
          ∃ (lens : ℕ → Lens) (J J' : Set ℕ) (g : (ℕ → Curve) → Curve),
            (∀ m ∈ J ∪ J', (lens m).incident (heldLift A) ((heldLift A).translate 1) ∧ (lens m).scaled) ∧
            InjOn (fun m => (lens m).dom) (J ∪ J') ∧ Disjoint J J' ∧ (J ∪ J').Nonempty ∧ Measurable g ∧
            ∀ᵐ B ∂κ A,
              (stubOuter (u - (n : ℝ)) (A, B)).2
                  = g (J'.piecewise (fun m => lensPart A (lens m) B) (fun _ => default)) ∧
              ∀ ζ : ℕ → Curve, (∀ m ∈ J, ζ m = lensPart A (lens m) B) →
                B = h (stubOuter (u - (n : ℝ)) (A, B), ζ) := by
  set s : ℝ := u - (n : ℝ) with hs
  haveI : IsProbabilityMeasure P := hP.1
  obtain ⟨h, hh, hrec⟩ := hS s
  refine ⟨h, hh, fun κ hκ hgiven => ?_⟩
  haveI := hκ
  have hc := eq_compProd_of_given hgiven
  have hM' : AEMeasurable (stubOuter s) P := hM
  obtain ⟨M, hMm, hMe⟩ : ∃ M : DirectedPair → Curve × Curve, Measurable M ∧ stubOuter s =ᵐ[P] M :=
    ⟨hM'.mk _, hM'.measurable_mk, hM'.ae_eq_mk⟩
  have hx : ∀ᵐ x ∂P, x.1 ∈ properCurves ∧ x.2 ∈ properCurves ∧ stubGeometry x.1 ∧ singleTip x.1 s ∧
      stubOuter s x = M x := by
    filter_upwards [hP.2.1, hG, hu, hMe] with x h1 h2 h3 h4
    refine ⟨h1.1, h1.2, h2.2, ?_, h4⟩
    have := (h3 (-(n : ℚ))).1
    rwa [show u + ((-(n : ℚ) : ℚ) : ℝ) = s by rw [hs]; push_cast; ring] at this
  rw [hc] at hx
  filter_upwards [Measure.ae_ae_of_ae_compProd hx] with A hA hpc
  have hgood : ∀ᵐ B ∂κ A, GoodSecond A B := by
    filter_upwards [hA, hpc.2.2.2] with B h1 h2
    exact ⟨h1.2.1, h2.1, h2.2.1, h2.2.2⟩
  obtain ⟨B₀, hB₀⟩ := hgood.exists
  have hfirst : GoodFirst s A := by
    obtain ⟨B, h1⟩ := hA.exists
    exact ⟨h1.1, h1.2.2.1, h1.2.2.2.1, hpc.1⟩
  obtain ⟨hne, hsub⟩ := hF s A hfirst ⟨B₀, hB₀⟩
  set J : Set ℕ := faceIdx (orderedPrefix A s) with hJ
  set J' : Set ℕ := lensIdx A \ J with hJ'
  have hU : J ∪ J' = lensIdx A := union_diff_cancel hsub
  set prt : Curve → ℕ → Curve := fun B => J'.piecewise (fun m => lensPart A (lensAt A m) B) (fun _ => default) with hprt
  set φ : Curve → Curve := fun B => (stubOuter s (A, B)).2 with hφ
  have hprtm : AEMeasurable prt (κ A) := by
    refine aemeasurable_pi_iff.2 fun m => ?_
    by_cases hm : m ∈ J'
    · have e : (fun B => prt B m) = fun B => lensPart A (lensAt A m) B := by
        funext B; simp only [hprt]; rw [piecewise_eq_of_mem _ _ _ hm]
      rw [e]
      exact (hpc.2.1 (lensAt A m) (lensAt_spec hm.1).1).1
    · have e : (fun B => prt B m) = fun _ => (default : Curve) := by
        funext B; simp only [hprt]; rw [piecewise_eq_of_notMem _ _ _ hm]
      rw [e]
      exact aemeasurable_const
  have hφm : AEMeasurable φ (κ A) := by
    refine ⟨fun B => (M (A, B)).2, (hMm.comp measurable_prodMk_left).snd, ?_⟩
    filter_upwards [hA] with B h1
    simp only [hφ]
    rw [h1.2.2.2.2]
  let ψ : (ℕ → Curve) → Curve := fun z =>
    if hz : ∃ B, GoodSecond A B ∧ prt B = z then φ hz.choose else default
  have hψ : ∀ᵐ B ∂κ A, φ B = ψ (prt B) := by
    filter_upwards [hgood] with B hB
    have hz : ∃ B', GoodSecond A B' ∧ prt B' = prt B := ⟨B, hB, rfl⟩
    have c := hz.choose_spec
    simp only [ψ, dif_pos hz]
    refine hO s A hfirst B hz.choose hB c.1 fun m hm => ?_
    have e := congrFun c.2 m
    simp only [hprt] at e
    rw [piecewise_eq_of_mem J' _ _ hm, piecewise_eq_of_mem J' _ _ hm] at e
    exact e.symm
  obtain ⟨g, hg, -, hfac⟩ := IGBlueprint.Lib.AeFactor.ae_factor (P := κ A)
    hprtm.measurable_mk hφm.measurable_mk (ψ := ψ) (by
      filter_upwards [hψ, hprtm.ae_eq_mk, hφm.ae_eq_mk] with B h1 h2 h3
      rw [← h3, ← h2, h1])
  refine ⟨lensAt A, J, J', g, ?_, ?_, ?_, ?_, hg, ?_⟩
  · intro m hm
    exact (lensAt_spec (hU ▸ hm)).1
  · rw [hU]
    exact lensAt_injOn A
  · exact disjoint_sdiff_right
  · rw [hU]
    exact hne
  · filter_upwards [hgood, hfac, hprtm.ae_eq_mk, hφm.ae_eq_mk] with B hB h1 h2 h3
    refine ⟨?_, fun ζ hζ => hrec A hfirst B hB ζ hζ⟩
    have key : φ B = g (prt B) := by rw [h3, h2, h1]
    convert key using 3

end IGBlueprint.E3
end

section
/-! Piece `FacesAreLenses` of `stub_lenses`: every bounded face of the stub is a lens of the first path. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)

/-- The finite points of the exponential of a lifted line are those of the line, and the origin. -/
theorem stub_lift_trace {a : Passage} {A : Curve} (h : a.lifts A) :
    (∀ w : ℂ, pt w ∈ A.trace → w = 0 ∨ w ∈ Complex.exp '' range a.pos) ∧
      ∀ x : ℝ, pt (Complex.exp (a.pos x)) ∈ A.trace := by
  have hp := N77_5Second.pl h.1
  have htr := N29_5Fin.packed_trace hp
  have hsub : a.packedLine.trace ⊆ N53_2Fin.Pts := by
    rw [htr]
    rintro _ ⟨_, ⟨t, _, rfl⟩, rfl⟩
    by_cases h0 : t ≤ 0
    · left; simp [N29_5Fin.lineArc, h0]
    by_cases h1 : 1 ≤ t
    · right; left; simp [N29_5Fin.lineArc, h0, h1]
    · right; right
      exact ⟨a.pos (lt t), by rw [N29_5Fin.lineArc_mid ⟨not_le.1 h0, not_le.1 h1⟩]⟩
  have hA : A.trace = expPacked '' a.packedLine.trace := by
    rw [← h.2]; exact N53_2Fin.exp_trace hsub
  constructor
  · intro w hw
    rw [hA, htr] at hw
    obtain ⟨_, ⟨_, ⟨t, _, rfl⟩, rfl⟩, e⟩ := hw
    by_cases h0 : t ≤ 0
    · have e1 : lineArc a.pos t = -1 := by simp [N29_5Fin.lineArc, h0]
      rw [e1, N42_4Fin.expPacked_neg] at e
      exact Or.inl (OnePoint.coe_injective e).symm
    by_cases h1 : 1 ≤ t
    · have e1 : lineArc a.pos t = 1 := by simp [N29_5Fin.lineArc, h0, h1]
      rw [e1, N42_4Fin.expPacked_one] at e
      exact absurd e.symm (OnePoint.coe_ne_infty w)
    · rw [N29_5Fin.lineArc_mid ⟨not_le.1 h0, not_le.1 h1⟩, N34_5FinPrj.expPacked_pk] at e
      exact Or.inr ⟨_, ⟨lt t, rfl⟩, OnePoint.coe_injective e⟩
  · intro x
    obtain ⟨t, ht, hx⟩ := N29_5Fin.exists_lt x
    rw [hA, htr]
    refine ⟨pt (pk (a.pos x)), ⟨pk (a.pos x), ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩, rfl⟩,
      N34_5FinPrj.expPacked_pk _⟩
    rw [N29_5Fin.lineArc_mid ht, hx]

/-- The stub lies on the curve, holds the origin, and the curve leaves it only outwards. -/
theorem stub_prefix {A : Curve} {s : ℝ} (hA : A ∈ properCurves) (hg : stubGeometry A) :
    (orderedPrefix A s).trace ⊆ A.trace ∧ pt 0 ∈ (orderedPrefix A s).trace ∧
      A.trace ⊆ (orderedPrefix A s).trace ∪ closedExterior (orderedPrefix A s) := by
  obtain ⟨t, ht⟩ := N77_5RayMeas.prefix_nonempty hg s
  have htr : (orderedPrefix A s).trace = A.run '' Icc 0 t := by
    have e : orderedPrefix A s = A.part 0 t := ht.2.symm
    rw [e]; exact N15_1.trace_part A le_rfl ht.1.1 ht.1.2
  refine ⟨?_, ?_, ?_⟩
  · rw [htr]
    exact image_mono (Icc_subset_Icc le_rfl ht.1.2)
  · rw [htr]
    exact ⟨0, ⟨le_rfl, ht.1.1⟩, hA.1⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hc : (coordinateRay A).capTime A s ≤ t := csInf_le ⟨0, fun v hv => hv.1.1⟩ ht
    by_cases h : u ≤ (coordinateRay A).capTime A s
    · left
      rw [htr]
      exact ⟨u, ⟨hu.1, h.trans hc⟩, rfl⟩
    · right
      exact hg.2.2.1 s ⟨u, ⟨(not_le.1 h).le, hu.2⟩, rfl⟩

theorem facesAreLenses : FacesAreLenses := by
  intro s A hA ⟨B, hB⟩
  obtain ⟨hprop, hg, _, hlens⟩ := hA
  have hord := hB.2.1
  have hlift : (heldLift A).lifts A := hord.1
  obtain ⟨T, _, hlp⟩ := N77_5Second.triple_of hord
  obtain ⟨_, _, _, hbij, -⟩ := hlp
  obtain ⟨htr1, htr2⟩ := stub_lift_trace hlift
  have hD : DenseRange planeList := Classical.epsilon_spec (p := fun f : ℕ → ℂ => DenseRange f)
    ⟨_, TopologicalSpace.denseRange_denseSeq ℂ⟩
  set a := heldLift A with ha
  set c := (heldLift A).translate 1 with hc
  -- the lens of a gap component has a first point of the list
  have hcomp : ∀ y ∈ a.gapRegion c, ∃ l : Lens, (l.incident a c ∧ l.scaled) ∧
      l.physical = Complex.exp '' connectedComponentIn (a.gapRegion c) y := by
    intro y hy
    obtain ⟨l, hl, e⟩ := hlens _ ⟨y, hy, rfl⟩
    exact ⟨l, hl, by rw [Lens.physical, e]⟩
  constructor
  · obtain ⟨x, _, hx⟩ := N77_5Second.exists_gap T (show (0 : ℝ) < 1 by norm_num)
    have hy : (relativeLift a B).pos x ∈ a.gapRegion c := hx
    obtain ⟨l, hl, e⟩ := hcomp _ hy
    have hopen : IsOpen l.physical := Complex.isOpenMap_exp _ l.dom.isOpen
    have hne : l.physical.Nonempty := by
      rw [e]; exact ⟨_, _, mem_connectedComponentIn hy, rfl⟩
    have hex : ∃ i, planeList i ∈ l.physical := hD.exists_mem_open hopen hne
    exact ⟨Nat.find hex, l, hl, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  · rintro m ⟨hm1, hm2, hm3⟩
    obtain ⟨hsub, h0, hext⟩ := stub_prefix (s := s) hprop hg
    set S := orderedPrefix A s with hS
    set z := planeList m with hz
    have hSc : IsClosed S.trace := (N4_1.isCompact_trace S).isClosed
    have hzA : pt z ∉ A.trace := by
      intro hzA
      rcases hext hzA with h | h
      · exact hm1 h
      · have hV : IsOpen (connectedComponentIn S.traceᶜ (pt z)) := hSc.isOpen_compl.connectedComponentIn
        obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h _ hV (mem_connectedComponentIn hm1)
        apply hm2
        rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn hm1
    have hz0 : z ≠ 0 := fun h => hm1 (h ▸ h0)
    have hzs : z ∈ a.slitRegion := by
      rintro (h | ⟨_, ⟨x, rfl⟩, h⟩)
      · exact hz0 h
      · exact hzA (h ▸ htr2 x)
    obtain ⟨y, hy, hyz⟩ := hbij.surjOn hzs
    obtain ⟨l, hl, e⟩ := hcomp y hy
    have hzl : z ∈ l.physical := by
      rw [e]; exact ⟨y, mem_connectedComponentIn hy, hyz⟩
    refine ⟨l, hl, hzl, fun i hi hil => hm3 i hi ?_⟩
    have hconn : IsPreconnected ((fun w : ℂ => pt w) '' l.physical) := by
      rw [e]
      exact (isPreconnected_connectedComponentIn.image _ Complex.continuous_exp.continuousOn).image _
        OnePoint.continuous_coe.continuousOn
    have hin : (fun w : ℂ => pt w) '' l.physical ⊆ S.traceᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hwS
      rw [e] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      have hvs := hbij.mapsTo (connectedComponentIn_subset _ _ hv)
      rcases htr1 _ (hsub hwS) with h | h
      · exact hvs (Or.inl h)
      · exact hvs (Or.inr h)
    exact hconn.subset_connectedComponentIn ⟨z, hzl, rfl⟩ hin ⟨_, hil, rfl⟩

end IGBlueprint.E3
end

section
/-! The piece `OuterFromChords` of `stub_lenses`, reduced to one geometric statement, `OuterSuffix`: the second path from
the access on is the image of a tail of the packed lift, and that tail is the closure of the chords of the outer lenses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

open IGBlueprint IGBlueprint.Lib

/-- **Open.** The second path from the access on is the projection of the tail, after some time `σ`, of its packed lift;
the tail ends at the end `pt 1` of the packed line and is the closure of the pieces of the lift across the lenses not enclosed by the stub. -/
def OuterSuffix : Prop :=
  ∀ s : ℝ, ∀ A : Curve, GoodFirst s A → ∀ B : Curve, GoodSecond A B →
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧
      B.part (accessTime s (A, B)) 1 = ((relativeLift (heldLift A) B).packedLine.part σ 1).map expPacked ∧
      ((relativeLift (heldLift A) B).packedLine.part σ 1).finish = pt 1 ∧
      ((relativeLift (heldLift A) B).packedLine.part σ 1).trace =
        closure (⋃ m ∈ lensIdx A \ faceIdx (orderedPrefix A s),
          ((relativeLift (heldLift A) B).packedLine.between (lensAt A m).entry (lensAt A m).exit).trace)

/-- Two simple curves with the same trace and the same finish have the same start. -/
theorem start_of_trace_finish {a b : Curve} (ha : a.Simple) (hb : b.Simple) (hfn : a.finish = b.finish)
    (htr : a.trace = b.trace) : a.start = b.start := by
  let ea := N7_4.homeo_of_simple ha
  let eb := N7_4.homeo_of_simple hb
  let e : unitInterval ≃ₜ unitInterval := ea.trans ((Homeomorph.setCongr htr).trans eb.symm)
  have he : ∀ u, b.rep (e u) = a.rep u := fun u =>
    congrArg Subtype.val (eb.apply_symm_apply (Homeomorph.setCongr htr (ea u)))
  have h1 : e 1 = 1 := by
    refine N7_1C.injective_rep hb ?_
    rw [he, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
    exact hfn
  have h0 : e 0 = 0 := by
    rcases e.continuous.strictMono_of_inj e.injective with h | h
    · obtain ⟨v, hv⟩ := e.surjective 0
      refine le_antisymm ?_ unitInterval.nonneg'
      calc e 0 ≤ e v := h.monotone unitInterval.nonneg'
        _ = 0 := hv
    · have h01 : (0 : unitInterval) < 1 := zero_lt_one
      have := h h01
      rw [h1] at this
      exact absurd this (not_lt.2 unitInterval.le_one')
  have := he 0
  rw [h0, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at this
  exact this.symm

/-- **`OuterFromChords` from `OuterSuffix`.** -/
theorem outerFromChords_of (hS : OuterSuffix) : OuterFromChords := by
  intro s A hA B B' hB hB' hchord
  obtain ⟨σ, h0, h1, hP, hfin, htr⟩ := hS s A hA B hB
  obtain ⟨σ', h0', h1', hP', hfin', htr'⟩ := hS s A hA B' hB'
  show B.part (accessTime s (A, B)) 1 = B'.part (accessTime s (A, B')) 1
  rw [hP, hP']
  set b := (relativeLift (heldLift A) B).packedLine with hb
  set b' := (relativeLift (heldLift A) B').packedLine with hb'
  have hbs : b.Simple := N29_5Fin.packed_simple (N77_5Second.pl hB.2.1.2.1.1)
  have hbs' : b'.Simple := N29_5Fin.packed_simple (N77_5Second.pl hB'.2.1.2.1.1)
  have hbtw : ∀ m ∈ lensIdx A \ faceIdx (orderedPrefix A s),
      b.between (lensAt A m).entry (lensAt A m).exit = b'.between (lensAt A m).entry (lensAt A m).exit := by
    intro m hm
    have hsp := lensAt_spec hm.1
    have hl := hsp.1
    have hv := hl.1.1
    set l := lensAt A m with hlm
    have hbij : BijOn l.chart (closure half) (closure l.room) := hv.2.2.2.1
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hco : ContinuousOn (InverseOn l.chart (closure half)) (closure l.room) := by
      rw [← hbij.image_eq]
      exact N14_1.continuousOn_inverseOn hK hv.2.2.1 hbij.injOn
    have hinj : InjOn (InverseOn l.chart (closure half)) (closure l.room) := by
      intro x hx y hy hxy
      rw [← hbij.image_eq] at hx hy
      rw [← (N14_1.inverseOn_spec hx).2, ← (N14_1.inverseOn_spec hy).2, hxy]
    have hsub : (b.between l.entry l.exit).trace ⊆ closure l.room := by
      rw [(hB.2.2.1 l hl).2.1]; exact inter_subset_right
    have hsub' : (b'.between l.entry l.exit).trace ⊆ closure l.room := by
      rw [(hB'.2.2.1 l hl).2.1]; exact inter_subset_right
    exact N7_4.map_injective_on isClosed_closure.isCompact hsub hsub' hco hinj (hchord m hm)
  have htrace : (b.part σ 1).trace = (b'.part σ' 1).trace := by
    rw [htr, htr']
    exact congrArg closure (iUnion₂_congr fun m hm => by rw [hbtw m hm])
  have hs1 : (b.part σ 1).Simple := N4_5B.simple_part hbs h0 h1 le_rfl
  have hs2 : (b'.part σ' 1).Simple := N4_5B.simple_part hbs' h0' h1' le_rfl
  have hfn : (b.part σ 1).finish = (b'.part σ' 1).finish := by rw [hfin, hfin']
  rw [N7_4.eq_of_simple_trace_ends hs1 hs2 (start_of_trace_finish hs1 hs2 hfn htrace) hfn htrace]

end IGBlueprint.E3
end

section
/-! `stub_lenses` from the statements that are still open: `OuterSuffix`, `SecondFromStub` and the two supplied ones,
`OuterMeasurable` and `FirstGeometry`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem stub_lenses_of_open (hO : OuterSuffix) (hS : SecondFromStub)
    (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (n : ℕ) (hM : OuterMeasurable p P u n) (hG : FirstGeometry P) :
    ∃ h : (Curve × Curve) × (ℕ → Curve) → Curve, Measurable h ∧
      ∀ κ : Kernel Curve Curve, IsMarkovKernel κ → Given P Prod.fst Prod.snd (fun A => κ A) →
        ∀ᵐ A ∂P.map Prod.fst, pairComponents p A (κ A) →
          ∃ (lens : ℕ → Lens) (J J' : Set ℕ) (g : (ℕ → Curve) → Curve),
            (∀ m ∈ J ∪ J', (lens m).incident (heldLift A) ((heldLift A).translate 1) ∧ (lens m).scaled) ∧
            InjOn (fun m => (lens m).dom) (J ∪ J') ∧ Disjoint J J' ∧ (J ∪ J').Nonempty ∧ Measurable g ∧
            ∀ᵐ B ∂κ A,
              (stubOuter (u - (n : ℝ)) (A, B)).2
                  = g (J'.piecewise (fun m => lensPart A (lens m) B) (fun _ => default)) ∧
              ∀ ζ : ℕ → Curve, (∀ m ∈ J, ζ m = lensPart A (lens m) B) →
                B = h (stubOuter (u - (n : ℝ)) (A, B), ζ) :=
  stub_lenses_of facesAreLenses (outerFromChords_of hO) hS p P hP u hu n hM hG

end IGBlueprint.E3
end
