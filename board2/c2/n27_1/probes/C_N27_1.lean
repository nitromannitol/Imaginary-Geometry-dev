import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_3Lift
import IGBlueprint.Lib.N21_3Wrap
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N29_1ArgExp
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N20_0Given
import IGBlueprint.Windows
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N24_5ScaleCore
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N4_6RandomMap
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N25_2Far
import IGBlueprint.Lib.N25_2Harm
import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N21_2Lift
import IGBlueprint.Lib.N21_3Cmp
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.S04Local
import IGBlueprint.Lib.N4_6Restart
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6ReceiverIndex
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_6LaunchLift
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N6_4Reflect
import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N4_6Rs
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N5_4GraphLaw
import LQGMetric.Field.StandardBorelRange
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N21_3InteriorDerivative
import IGBlueprint.Lib.GapContraction
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N21_3CutNoise
import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1Posterior
import IGBlueprint.Lib.N23_1ObserverChart
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.S22
import IGBlueprint.S23
import IGBlueprint.S24Coordinate
import IGBlueprint.S25Interior
import IGBlueprint.S26Inverse
import IGBlueprint.Arrivals
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N22_1PrefixRead
import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.N4_6ChartCode
import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N30_1PrefixParts
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.RayFamilies
import IGBlueprint.RadialMarkov
import IGBlueprint.Lib.N5_4
import IGBlueprint.Lib.N21_2GivenCondDistrib
import IGBlueprint.Lib.N2_9T
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1AmbientCollarEquiv
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N15_4CapTransfer
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N22_1DecodedFiberRead
import IGBlueprint.Lib.N25_2FieldBasics

-- ===== N27_1AdmissibleMeas =====
section

/-! Node 27.1 (board draft, igc-c2): measurability of admissibility conditions.

The opening and nest choice of the cap cover must be a measurable function of the stop data. The
one non-algebraic admissibility condition is `MapsTo (F ω) K V`: the step chart maps the closed
outer cap into the exit window. For `F ω` continuous on a compact `K`, pointwise measurable in
`ω`, and `V` open, this set of parameters is measurable (`measurableSet_mapsTo`). The proof uses a
countable dense subset of `K` and a rational distance margin to `Vᶜ`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N27_1

namespace AdmissibleMeas

theorem exists_countable_dense_subset (K : Set ℂ) :
    ∃ D ⊆ K, D.Countable ∧ K ⊆ closure D := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense K
  refine ⟨Subtype.val '' s, ?_, hsc.image _, fun z hz => ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  have h := mem_closure_image (f := (Subtype.val : K → ℂ)) continuous_subtype_val.continuousAt
    (hsd ⟨z, hz⟩)
  exact h

/-- A margin from the complement on a dense subset gives `MapsTo` on the whole compact set. -/
theorem mapsTo_of_dense {K D V : Set ℂ} (hK : IsClosed K) (hDK : K ⊆ closure D) (hDs : D ⊆ K)
    {f : ℂ → ℂ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε)
    (hD : ∀ z ∈ D, ε ≤ infDist (f z) Vᶜ) : MapsTo f K V := by
  have hcl : IsClosed (K ∩ (fun z => infDist (f z) Vᶜ) ⁻¹' Ici ε) :=
    ((continuous_infDist_pt _).comp_continuousOn hf).preimage_isClosed_of_isClosed hK isClosed_Ici
  have hsub : D ⊆ K ∩ (fun z => infDist (f z) Vᶜ) ⁻¹' Ici ε := fun z hz => ⟨hDs hz, hD z hz⟩
  intro z hz
  have h := (hcl.closure_subset_iff.2 hsub) (hDK hz)
  by_contra hV
  have h0 : infDist (f z) Vᶜ = 0 := infDist_zero_of_mem hV
  have h1 : ε ≤ infDist (f z) Vᶜ := h.2
  linarith

/-- On a compact set mapped into an open set the distance to the complement has a positive
lower bound. -/
theorem exists_margin {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hVc : Vᶜ.Nonempty)
    {f : ℂ → ℂ} (hf : ContinuousOn f K) (hm : MapsTo f K V) :
    ∃ n : ℕ, ∀ z ∈ K, 1 / ((n : ℝ) + 1) ≤ infDist (f z) Vᶜ := by
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · exact ⟨0, fun z hz => by rw [hKe] at hz; exact absurd hz (notMem_empty z)⟩
  have hc : ContinuousOn (fun z => infDist (f z) Vᶜ) K :=
    (continuous_infDist_pt _).comp_continuousOn hf
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKn hc
  have hpos : 0 < infDist (f z₀) Vᶜ := by
    rw [← hV.isClosed_compl.notMem_iff_infDist_pos hVc]
    exact fun h => h (hm hz₀)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact ⟨n, fun z hz => hn.le.trans (isMinOn_iff.1 hmin z hz)⟩

/-- **`MapsTo` into an open set is a measurable condition on the parameter.** -/
theorem measurableSet_mapsTo {Ω : Type*} [MeasurableSpace Ω] {F : Ω → ℂ → ℂ} {K V : Set ℂ}
    (hK : IsCompact K) (hV : IsOpen V) (hc : ∀ ω, ContinuousOn (F ω) K)
    (hm : ∀ z, Measurable fun ω => F ω z) : MeasurableSet {ω | MapsTo (F ω) K V} := by
  rcases Vᶜ.eq_empty_or_nonempty with hVe | hVc
  · have : {ω | MapsTo (F ω) K V} = univ := by
      ext ω
      simp only [mem_setOf_eq, mem_univ, iff_true]
      intro z _
      by_contra h
      have : F ω z ∈ Vᶜ := h
      rw [hVe] at this
      exact (notMem_empty _) this
    rw [this]
    exact MeasurableSet.univ
  obtain ⟨D, hDs, hDc, hDK⟩ := exists_countable_dense_subset K
  have heq : {ω | MapsTo (F ω) K V} =
      ⋃ n : ℕ, ⋂ z ∈ D, {ω | 1 / ((n : ℝ) + 1) ≤ infDist (F ω z) Vᶜ} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hmap
      obtain ⟨n, hn⟩ := exists_margin hK hV hVc (hc ω) hmap
      exact ⟨n, fun z hz => hn z (hDs hz)⟩
    · rintro ⟨n, hn⟩
      exact mapsTo_of_dense hK.isClosed hDK hDs (hc ω) Nat.one_div_pos_of_nat hn
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.biInter hDc fun z _ => ?_
  exact measurableSet_le measurable_const ((continuous_infDist_pt _).measurable.comp (hm z))

end AdmissibleMeas

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1ArgGrid =====
section

/-! Node 27.1 (board draft, igc-c2): measurable reads of continuous logarithms along radii.

`gridArg g w m` adds the principal-argument increments of `g` along the grid `τ_i = i/m` of the
segment `[0, w]`, each reduced to `[−π, π)`. It is jointly measurable whenever `g` is
(`measurable_gridArg`). If `ℓ` is a logarithm of `g` along the segment, continuous there, with
`ℓ 0 = 0`, then `gridArg g w m = Im ℓ(w)` for all large `m` (`eventually_gridArg_eq`). This is
`N21_3.eventually_sum_rep_eq` with `r = 2π`.

The intended use is the chart term. `Im Q(chart w)` is such a lift for
`g = chart·id/eˢ` (value `1` at `0`); `Im L(chart w)` likewise. So the chart term at `F z` is a
limit of measurable functions of the prefix and `z`, given the Borel chart read of
`N27_1HullRead`. The one input still stated as a hypothesis is continuity at the radius'
origin (`hℓ`), which comes from `Tendsto Q (cocompact) (𝓝 0)` and `chart → ∞` at `0`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

instance factTwoPi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Grid sum of reduced principal-argument increments of `g` along `[0, w]`. -/
def gridArg (g : ℂ → ℂ) (w : ℂ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, N21_3.circRep (2 * π)
    (((Complex.arg (g ((N21_3.tgrid 0 1 m (i + 1) : ℂ) * w)) -
      Complex.arg (g ((N21_3.tgrid 0 1 m i : ℂ) * w)) : ℝ) : AddCircle (2 * π)))

theorem measurable_gridArg {X : Type*} [MeasurableSpace X] {g : X → ℂ → ℂ}
    (hg : Measurable (Function.uncurry g)) (m : ℕ) :
    Measurable (fun p : X × ℂ => gridArg (g p.1) p.2 m) := by
  unfold gridArg
  refine Finset.measurable_sum _ fun i _ => ?_
  have hpt : ∀ c : ℂ, Measurable (fun p : X × ℂ => Complex.arg (g p.1 (c * p.2))) := fun c =>
    Complex.measurable_arg.comp (hg.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  exact (N21_3.measurable_circRep (2 * π)).comp
    (AddCircle.measurable_mk'.comp ((hpt (N21_3.tgrid 0 1 m (i + 1) : ℂ)).sub
      (hpt (N21_3.tgrid 0 1 m i : ℂ))))

/-- Two arguments of one value agree on the circle `ℝ/2πℤ`. -/
theorem coe_eq_of_argOf {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ((x - y : ℝ) : AddCircle (2 * π)) = 0 := by
  obtain ⟨n, hn⟩ := ArcTurn.argOf_sub hx hy
  rw [hn, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by rw [zsmul_eq_mul]; rfl⟩

/-- **Grid sums read a continuous logarithm.** -/
theorem eventually_gridArg_eq {g ℓ : ℂ → ℂ} {w : ℂ}
    (hℓ : ContinuousOn (fun τ : ℝ => ℓ ((τ : ℂ) * w)) (Icc 0 1))
    (hexp : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.exp (ℓ ((τ : ℂ) * w)) = g ((τ : ℂ) * w))
    (h0 : ℓ 0 = 0) :
    ∀ᶠ m in atTop, gridArg g w m = (ℓ w).im := by
  set L : ℝ → ℝ := fun τ => (ℓ ((τ : ℂ) * w)).im with hLdef
  have hL : ContinuousOn L (Icc 0 1) := Complex.continuous_im.comp_continuousOn hℓ
  have h := N21_3.eventually_sum_rep_eq (r := 2 * π) zero_le_one hL
  have key : ∀ τ ∈ Icc (0 : ℝ) 1,
      ((L τ - Complex.arg (g ((τ : ℂ) * w)) : ℝ) : AddCircle (2 * π)) = 0 := by
    intro τ hτ
    have h1 : ArgOf (L τ) (g ((τ : ℂ) * w)) := by
      rw [← hexp τ hτ]; exact N29_1.argOf_exp_im _
    have h2 : ArgOf (Complex.arg (g ((τ : ℂ) * w))) (g ((τ : ℂ) * w)) :=
      ⟨h1.1, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    exact coe_eq_of_argOf h1 h2
  filter_upwards [h, eventually_gt_atTop 0] with m hm hm0
  have hmem : ∀ j ≤ m, N21_3.tgrid 0 1 m j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨N21_3.tgrid_ge 0 1 zero_le_one m j, N21_3.tgrid_le 0 1 zero_le_one hj hm0⟩
  have hterm : ∀ i ∈ Finset.range m,
      N21_3.circRep (2 * π)
        (((Complex.arg (g ((N21_3.tgrid 0 1 m (i + 1) : ℂ) * w)) -
          Complex.arg (g ((N21_3.tgrid 0 1 m i : ℂ) * w)) : ℝ) : AddCircle (2 * π))) =
      N21_3.circRep (2 * π)
        (((L (N21_3.tgrid 0 1 m (i + 1)) - L (N21_3.tgrid 0 1 m i) : ℝ) : AddCircle (2 * π))) := by
    intro i hi
    have hi' : i + 1 ≤ m := Finset.mem_range.1 hi
    have hb := key _ (hmem (i + 1) hi')
    have ha := key _ (hmem i (by omega))
    congr 1
    set b := N21_3.tgrid 0 1 m (i + 1)
    set a := N21_3.tgrid 0 1 m i
    have e : L b - L a = (Complex.arg (g ((b : ℂ) * w)) - Complex.arg (g ((a : ℂ) * w))) +
        ((L b - Complex.arg (g ((b : ℂ) * w))) - (L a - Complex.arg (g ((a : ℂ) * w)))) := by ring
    have hz : (((L b - Complex.arg (g ((b : ℂ) * w))) - (L a - Complex.arg (g ((a : ℂ) * w))) : ℝ) :
        AddCircle (2 * π)) = 0 := by
      rw [AddCircle.coe_sub, hb, ha, sub_zero]
    rw [e, AddCircle.coe_add, hz, add_zero]
  unfold gridArg
  rw [Finset.sum_congr rfl hterm, hm]
  simp only [hLdef, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, h0,
    Complex.zero_im, sub_zero]

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Hyp =====
section

/-! Node 27.1 (board draft, igc-c2): the exact frozen propositions of the declared inputs
22.1, 23.1, 24.3, 25.6 and 26.1, taken as explicit hypotheses of the conditional proof.
Each abbrev is the verbatim statement of the frozen theorem, universally closed. The root
`n27_1` instantiates them with the original declarations (see ROOT-PATCH.md). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- Exact frozen proposition of `IGBlueprint.n22_1`. -/
abbrev H22 : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → properData U m →
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m)

/-- Exact frozen proposition of `IGBlueprint.n23_1`. -/
abbrev H23 : Prop :=
  ∀ (p : Seed), p.good → p.q < 4 →
    (∀ᵐ e ∂p.rayLaw, ∀ T, e.ordinaryTo T) ∧
    (∀ U V m, properData U m → exitWindow V U →
      ∀ᵐ x ∂exitJoint p m V U, x.1.ordinaryTo (x.1.exitTime V)) ∧
    (∀ s : Side, ∀ x ∈ insert (0 : ℝ) s.ray,
      let L := chordal p.q (.one s x p.ρ)
      (∀ᵐ c ∂L, c.Simple ∧ (avoid p.q ≤ p.ρ → c.realTrace = {0})) ∧
      ∀ y : ℝ, y ≠ 0 → ∀ᵐ c ∂L, y ∉ c.realTrace) ∧
    ∀ w g, g ∈ Icc (0 : ℝ) fullTurn → ∀ y ∈ circle, y ≠ cis w →
      ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) w g, y ∉ range r.tip

/-- Exact frozen proposition of `IGBlueprint.n24_3`. -/
abbrev H24 : Prop :=
  ∀ (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ), flowing k → c.good → properData c.U m →
    ∀ B, exitWindow B c.U → c.pair k m B ∧
      ∀ O, exitWindow O c.U → insideCompactly B O → c.localKernel k m B O

/-- Exact frozen proposition of `IGBlueprint.n25_6`. -/
abbrev H25 : Prop :=
  ∀ (k : ℝ), flowing k →
    InteriorTests k ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m) ∧
    ∀ d : Steps, d.valid → ∀ z ∈ H, ∀ x : ℝ,
      let J := maximal (.flow k 0 0) (around hWin z) (fun u => d.mean (u+z))
      ∀ᵐ y ∂J, Ray.lands hWin z y.1 (realPt x) →
        (limUnder (𝓝[>] x) d.value - limUnder (𝓝[<] x) d.value)/lam k ≤ -2 ∧
        (∃ s F α, Aimed k z y.1 x s F α) ∧
        ∀ s F α, Aimed k z y.1 x s F α → terminalTest k d x α

/-- Exact frozen proposition of `IGBlueprint.n26_1`. -/
abbrev H26 : Prop :=
  ∀ (k : ℝ), flowing k → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    let p := Seed.flow k 0 0
    (∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      let J := exitJoint p m V U
      ∀ τ, GeometricExit V J τ → ∀ g, plateau (closure (points O)) U g 1 →
        BankPosterior J τ (period k) m g) ∧
    ∀ V, Exhausts U V → ∀ J, Maximal p U m V J →
      let Z := fun y : MaxPair U => fun i => (y.1 i).exitPath (V i)
      Recovers (J.restrict {y | divergent U (Z y)}) Z
        (fun y => fun i => (y.1 i).index ((y.1 i).exitTime (V i)))

/-- The statement of 27.1 at parameter k, for the root application. -/
abbrev Goal (k : ℝ) : Prop :=
  (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧ ShrinkingTrials k

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Reduce =====
section

/-! Node 27.1 (board draft, igc-c2): elementary reductions of `WallTrial`.
The event in `WallTrial k e J` is monotone in `J`. Every open `J ∋ 0` contains some
`Ioo (-δ) δ` with `0 < δ ≤ 2`, so the first conjunct of 27.1 reduces to symmetric
intervals with radius at most 2, which makes `|x| < 2` automatic. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem wallTrial_mono {k : ℝ} {e : Side} {J J' : Set ℝ} (hJ : J ⊆ J')
    (h : WallTrial k e J) : WallTrial k e J' := by
  unfold WallTrial at h ⊢
  refine N5_4.positive_mono (fun y hy => ?_) h
  obtain ⟨h1, h2, x, hx, h3⟩ := hy
  exact ⟨h1, h2, x, hJ hx, h3⟩

theorem exists_Ioo_subset {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧ Ioo (-δ) δ ⊆ J := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ 0 h0
  refine ⟨min ε 2, lt_min hε two_pos, min_le_right _ _, fun x hx => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩

/-- First conjunct of 27.1 from the small symmetric case. -/
theorem wallTrial_of_small {k : ℝ}
    (h : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ)) :
    ∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J := by
  intro e J hJ h0
  obtain ⟨δ, hδ, hδ2, hsub⟩ := exists_Ioo_subset hJ h0
  exact wallTrial_mono hsub (h e δ hδ hδ2)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Law =====
section

/-! Node 27.1 (board draft, igc-c2), step A1: identify the law in `WallTrial` from 22.1.
`maximal p U m` is the epsilon of `Maximal p U m (exhauster U)`, and `exhauster U` is the epsilon
of `Exhausts U`. Under `H22` both epsilons are attained, so the stopped coordinates of the maximal
law are the exit joints. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem flow_good' {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1, ?_⟩
  simp only [Seed.flow, mul_zero, zero_div, add_zero]
  linarith [hk.2]

theorem exhausts_exhauster (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) : Exhausts U (exhauster U) := by
  obtain ⟨-, hex, -, -⟩ := h22 p U m hp hU
  exact Classical.epsilon_spec hex

theorem maximal_spec (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) : Maximal p U m (exhauster U) (maximal p U m) := by
  obtain ⟨-, -, huniq, -⟩ := h22 p U m hp hU
  exact Classical.epsilon_spec (huniq _ (exhausts_exhauster h22 hp hU)).exists

/-- The maximal law is a probability measure. -/
theorem isProb_maximal (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) : IsProbabilityMeasure (maximal p U m) :=
  (maximal_spec h22 hp hU).1

/-- Each stopped coordinate of the maximal law has the exit joint as its law. -/
theorem hasLawOn_maximal (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) (i : ℕ) :
    HasLawOn (maximal p U m) (fun x => (x.1 i, x.2)) (exitJoint p m (exhauster U i) U) :=
  (maximal_spec h22 hp hU).2.2 i

/-- **(e4) index decoder** (premise 26.1, clause 2). On the divergent event, the exit indices of the
maximal ray are a measurable function of its prefix code. The decoded prefix event can therefore
carry the terminal index. -/
theorem exists_index_decoder (h22 : H22) (h26 : H26) {k : ℝ} (hk : flowing k) {U : Window}
    {m : ℂ → ℝ} (hU : properData U m) :
    ∃ ι : OpenPath → (ℕ → ℤ), Measurable ι ∧
      ∀ᵐ y ∂maximal (.flow k 0 0) U m, divergent U (Ray.code U y.1) →
        ι (Ray.code U y.1) = Ray.indices U y.1 := by
  have hp := flow_good' hk
  obtain ⟨-, hrec⟩ := h26 k hk U m hU
  obtain ⟨-, ι, hι, hae⟩ :=
    hrec (exhauster U) (exhausts_exhauster h22 hp hU) _ (maximal_spec h22 hp hU)
  exact ⟨ι, hι, ae_imp_of_ae_restrict hae⟩

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Data =====
section

/-! Node 27.1 (board draft, igc-c2), step A1 data: the window in `WallTrial` is
`around hWin I = {w | 0 < (w + I).im}`, with a constant mean. It has proper data
(admissible because it misses the ball of radius 1 about -3i), so `maximal_spec` applies
to the law of every `WallTrial`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem hWin_ne_top : hWin ≠ ⊤ := by
  intro h
  have h0 : (0 : ℂ) ∈ points hWin := by rw [h]; trivial
  have : (0 : ℝ) < (0 : ℂ).im := h0
  simp at this

theorem points_aroundI : points (around hWin Complex.I) = (· + Complex.I) ⁻¹' points hWin := by
  have ho : IsOpen ((· + Complex.I) ⁻¹' points hWin) :=
    hWin.2.preimage (continuous_id.add continuous_const)
  simp only [around, hWin_ne_top, ↓reduceIte, points, win]
  exact ho.interior_eq

theorem mem_aroundI {w : ℂ} : w ∈ points (around hWin Complex.I) ↔ -1 < w.im := by
  rw [points_aroundI, mem_preimage]
  show 0 < (w + Complex.I).im ↔ _
  simp only [Complex.add_im, Complex.I_im]
  constructor <;> intro h <;> linarith

theorem properData_aroundI (m : ℝ) : properData (around hWin Complex.I) (fun _ => m) := by
  have h0 : (0 : ℂ) ∈ points (around hWin Complex.I) := mem_aroundI.2 (by norm_num)
  have hdisj : Disjoint (points (around hWin Complex.I)) (ball (-(3 : ℂ) * Complex.I) 1) := by
    refine Set.disjoint_left.2 fun w hw hb => ?_
    have h1 := mem_aroundI.1 hw
    rw [mem_ball, Complex.dist_eq] at hb
    have h2 := (Complex.abs_im_le_norm _).trans_lt hb
    have h3 : (w - -(3 : ℂ) * Complex.I).im = w.im + 3 := by simp
    rw [h3] at h2
    have h4 := (abs_lt.1 h2).2
    linarith
  have hH : IsConnected QuantumZipper.H :=
    (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp [QuantumZipper.H]⟩
  refine ⟨⟨⟨0, h0⟩, N22_1.zbAdmissible_of_disjoint_ball one_pos hdisj⟩, ?_, h0, ?_, ?_⟩
  · rw [points_aroundI]
    exact (Homeomorph.addRight Complex.I).isConnected_preimage.2 hH
  · intro htop
    have : (-(2 : ℂ) * Complex.I) ∈ points (around hWin Complex.I) := by rw [htop]; trivial
    have h := mem_aroundI.1 this
    norm_num at h
  · intro x _
    exact InnerProductSpace.harmonicAt_const m

/-- The law of `WallTrial k e J` is the maximal law of 22.1. -/
theorem wallLaw_spec (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    Maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m)
      (exhauster (around hWin Complex.I)) (maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m)) :=
  maximal_spec h22 (flow_good' hk) (properData_aroundI m)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Transfer =====
section

/-! Node 27.1 (board draft, igc-c2), step A4 measure theory: `Positive` is transported through
mutual absolute continuity (`Equivalent`), through a law (`HasLawOn`), and out of a disintegration
(`Given`) by a positive-mass slice on which the kernel is positive. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

theorem positive_of_nullMeasurable {P : Measure Ω} {S A : Set Ω} (hS : NullMeasurableSet S P)
    (hSA : S ⊆ A) (hpos : 0 < P S) : Positive P A := by
  obtain ⟨C, hCS, hC, hCe⟩ := hS.exists_measurable_subset_ae_eq
  exact ⟨C, hC, hCS.trans hSA, by rw [measure_congr hCe]; exact hpos⟩

theorem positive_of_equivalent {μ ν : Measure X} {A : Set X} (h : Equivalent μ ν)
    (hA : Positive ν A) : Positive μ A := by
  obtain ⟨B, hB, hBA, hpos⟩ := hA
  refine ⟨B, hB, hBA, pos_iff_ne_zero.2 fun h0 => hpos.ne' (h.2 h0)⟩

theorem positive_preimage {P : Measure Ω} {F : Ω → X} {A : Set X} (hF : AEMeasurable F P)
    (hA : Positive (P.map F) A) : Positive P (F ⁻¹' A) := by
  obtain ⟨B, hB, hBA, hpos⟩ := hA
  rw [Measure.map_apply_of_aemeasurable hF hB] at hpos
  exact positive_of_nullMeasurable (hF.nullMeasurable hB) (preimage_mono hBA) hpos

theorem positive_of_hasLawOn {P : Measure Ω} {F : Ω → X} {μ : Measure X} {A : Set X}
    (hF : HasLawOn P F μ) (hA : Positive μ A) : Positive P (F ⁻¹' A) := by
  rw [← hF.2] at hA
  exact positive_preimage hF.1 hA

/-- A positive-mass slice `F ∈ A` on which the conditional law charges `B` gives a positive event. -/
theorem positive_of_given {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hFA : 0 < P (F ⁻¹' A)) (hK : ∀ᵐ x ∂P.map F, x ∈ A → 0 < K x B) :
    Positive P {ω | F ω ∈ A ∧ G ω ∈ B} := by
  obtain ⟨hF, hGm, hKm, -, hform⟩ := hG
  have hS : NullMeasurableSet {ω | F ω ∈ A ∧ G ω ∈ B} P :=
    (hF.nullMeasurable hA).inter (hGm.nullMeasurable hB)
  refine positive_of_nullMeasurable hS subset_rfl ?_
  rw [hform A B hA hB]
  have hmeasK : AEMeasurable (fun ω => K (F ω) B) P :=
    ((Measure.measurable_coe hB).comp_aemeasurable hKm).comp_aemeasurable hF
  have hK' : ∀ᵐ ω ∂P, F ω ∈ A → 0 < K (F ω) B := ae_of_ae_map hF hK
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff' hmeasK.restrict] at h0
  have hfalse : ∀ᵐ ω ∂P.restrict (F ⁻¹' A), False := by
    have h1 : ∀ᵐ ω ∂P.restrict (F ⁻¹' A), F ω ∈ A := ae_restrict_mem₀ (hF.nullMeasurable hA)
    filter_upwards [h0, h1, ae_restrict_of_ae hK'] with ω h0ω h1ω hKω
    have h2 := hKω h1ω
    simp only [Pi.zero_apply] at h0ω
    rw [h0ω] at h2
    exact lt_irrefl _ h2
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, setOf_true, Measure.restrict_apply_univ] at hfalse
  exact hFA.ne' hfalse

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Gap =====
section

/-! Node 27.1 (board draft, igc-c2), step A6 bookkeeping: for the angle-zero ray the passage
offset is zero. Then a zero gap against the constant wall `e.sign * λ` means exactly a
terminal index of 1 for a right landing and 0 for a left one. These are the "+λ wall, −λ wall"
of the frozen docstring. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem period_pos' {k : ℝ} (hk : flowing k) : 0 < period k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsk := Real.sq_sqrt hk.1.le
  have hc : 0 < chi k := by
    change 0 < 2 / Real.sqrt k - Real.sqrt k / 2
    apply sub_pos.2
    apply (lt_div_iff₀ hs).2
    nlinarith [hk.2]
  exact mul_pos (by positivity : 0 < 2 * Real.pi) hc

theorem ray_offset (U : Window) (z : ℂ) (γ : Ray) (k : ℝ) :
    (Passage.ray U z γ k 0).offset = 0 := by
  simp [Passage.ray, Passage.fromRay, Passage.logLine, Passage.project]

/-- The zero-gap condition of `WallTrial` as a terminal index. -/
theorem wallGap_ray_iff {k : ℝ} (hk : flowing k) (U : Window) (z : ℂ) (γ : Ray) (x : ℝ)
    (e : Side) :
    (Passage.ray U z γ k 0).wallGap k x (e.sign * lam k) e 0 ↔
      (Passage.ray U z γ k 0).terminalIndex x (e.select 0 1) := by
  have hP := (period_pos' hk).ne'
  unfold Passage.wallGap
  rw [ray_offset]
  have hlS : Side.left.select (-lam k) (lam k - period k) = -lam k := rfl
  have hrS : Side.right.select (-lam k) (lam k - period k) = lam k - period k := rfl
  have hlI : Side.left.select (0 : ℤ) 1 = 0 := rfl
  have hrI : Side.right.select (0 : ℤ) 1 = 1 := rfl
  have hl1 : Side.left.sign = -1 := rfl
  have hr1 : Side.right.sign = 1 := rfl
  constructor
  · rintro ⟨j, hj, hd⟩
    cases e with
    | left =>
      rw [hlS, hl1] at hd
      rw [hlI]
      have h2 : (j : ℝ) * period k = 0 := by linear_combination -hd
      have h3 : (j : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right hP
      have hj0 : j = 0 := by exact_mod_cast h3
      rw [← hj0]
      exact hj
    | right =>
      rw [hrS, hr1] at hd
      rw [hrI]
      have h2 : ((j : ℝ) - 1) * period k = 0 := by linear_combination -hd
      have h3 : (j : ℝ) = 1 := by linarith [(mul_eq_zero.1 h2).resolve_right hP]
      have hj1 : j = 1 := by exact_mod_cast h3
      rw [← hj1]
      exact hj
  · intro h
    refine ⟨e.select 0 1, h, ?_⟩
    cases e with
    | left => rw [hlS, hl1, hlI]; push_cast; ring
    | right => rw [hrS, hr1, hrI]; push_cast; ring

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Limsup =====
section

/-! Node 27.1 (board draft, igc-c2), step B3 (first half): the limsup bound. If every trial
succeeds with probability at least `c` under a finite measure, then infinitely many trials
succeed with probability at least `c`. The 0–1 upgrade to probability one is a separate step. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem le_measure_limsup {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℝ≥0∞} (hc : ∀ n, c ≤ P (E n)) :
    c ≤ P (limsup E atTop) := by
  rw [limsup_eq_iInf_iSup_of_nat]
  let s : ℕ → Set Ω := fun n => ⋃ i, ⋃ (_ : i ≥ n), E i
  show c ≤ P (⋂ n, s n)
  have hanti : Antitone s := by
    intro m n hmn x hx
    simp only [s, mem_iUnion] at hx ⊢
    obtain ⟨i, hi, hx⟩ := hx
    exact ⟨i, le_trans hmn hi, hx⟩
  have hmeas : ∀ n, NullMeasurableSet (s n) P := fun n =>
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hE i).nullMeasurableSet
  rw [hanti.measure_iInter hmeas ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n => (hc n).trans (measure_mono ?_)
  intro x hx
  simp only [s, mem_iUnion]
  exact ⟨n, le_rfl, hx⟩

/-- Positive-probability form: under a probability measure, a uniform lower bound for the trial
events gives a positive event of infinitely many successes. -/
theorem positive_frequently {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℝ≥0∞} (hc0 : 0 < c)
    (hc : ∀ n, c ≤ P (E n)) : Positive P (limsup E atTop) :=
  ⟨limsup E atTop, MeasurableSet.measurableSet_limsup hE, subset_rfl, hc0.trans_le (le_measure_limsup hE hc)⟩

/-- B3, second half, for a fixed receiver: under independent coordinates (the conditional form of
`IndependentOver`), trials on distinct coordinates `j n` with a uniform lower bound succeed
infinitely often almost surely (second Borel–Cantelli lemma). -/
theorem measure_limsup_coord_eq_one' {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν) {j : ℕ → ℕ} (hj : Function.Injective j)
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n))
    (hsum : ∑' n, ν ((fun z : ℕ → X => z (j n)) ⁻¹' A n) = ∞) :
    ν (limsup (fun n => (fun z : ℕ → X => z (j n)) ⁻¹' A n) atTop) = 1 := by
  have hEm : ∀ n, MeasurableSet ((fun z : ℕ → X => z (j n)) ⁻¹' A n) := fun n =>
    measurable_pi_apply (j n) (hA n)
  have hpre := hind.precomp hj
  have hset : iIndepSet (fun n => (fun z : ℕ → X => z (j n)) ⁻¹' A n) ν := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro S
    exact hpre.measure_inter_preimage_eq_mul S (sets := A) (fun i _ => hA i)
  exact measure_limsup_eq_one hEm hset hsum

theorem measure_limsup_coord_eq_one {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν) {j : ℕ → ℕ} (hj : Function.Injective j)
    {A : ℕ → Set X} (hA : ∀ n, MeasurableSet (A n)) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ n, c ≤ ν ((fun z : ℕ → X => z (j n)) ⁻¹' A n)) :
    ν (limsup (fun n => (fun z : ℕ → X => z (j n)) ⁻¹' A n) atTop) = 1 :=
  measure_limsup_coord_eq_one' hind hj hA
    (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hc0).symm.le.trans (ENNReal.tsum_le_tsum hc)))

/-- **Step 1 of the paper's 0–1 argument.** If the success probabilities `p n ≤ 1` have mean at
least `c > 0`, then their sum diverges with probability at least `c/2`. A reverse Markov bound gives
`P(p n ≥ c/2) ≥ c/2`, the limsup bound applies, and on the limsup event the sum diverges. Together with
a 0–1 law for `{∑ p n = ∞}` this gives the S-b link. -/
theorem half_le_measure_tsum_eq_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable (p n))
    (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂P) :
    c / 2 ≤ P {ω | ∑' n, p n ω = ∞} := by
  have hcfin : c ≠ ∞ := by
    have h1 : ∫⁻ ω, p 0 ω ∂P ≤ 1 := by
      calc ∫⁻ ω, p 0 ω ∂P ≤ ∫⁻ _, 1 ∂P := lintegral_mono (hp1 0)
        _ = 1 := by rw [lintegral_const, measure_univ, one_mul]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((hc 0).trans h1)
  set E : ℕ → Set Ω := fun n => {ω | c / 2 ≤ p n ω} with hE
  have hEm : ∀ n, MeasurableSet (E n) := fun n => measurableSet_le measurable_const (hpm n)
  have hEn : ∀ n, c / 2 ≤ P (E n) := fun n => by
    have hpt : ∀ ω, p n ω ≤ (E n).indicator 1 ω + c / 2 := fun ω => by
      by_cases hω : ω ∈ E n
      · rw [indicator_of_mem hω, Pi.one_apply]
        exact (hp1 n ω).trans le_self_add
      · rw [indicator_of_notMem hω, zero_add]
        have h' : ¬ c / 2 ≤ p n ω := hω
        exact (not_le.1 h').le
    have hint : ∫⁻ ω, p n ω ∂P ≤ P (E n) + c / 2 := by
      calc ∫⁻ ω, p n ω ∂P ≤ ∫⁻ ω, ((E n).indicator 1 ω + c / 2) ∂P := lintegral_mono hpt
        _ = P (E n) + c / 2 := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one (hEm n),
            lintegral_const, measure_univ, mul_one]
    have h2 : c / 2 + c / 2 ≤ P (E n) + c / 2 := by
      rw [ENNReal.add_halves]
      exact (hc n).trans hint
    exact ENNReal.le_of_add_le_add_right (ENNReal.div_ne_top hcfin two_ne_zero) h2
  refine (le_measure_limsup hEm hEn).trans (measure_mono fun ω hω => ?_)
  rw [Filter.mem_limsup_iff_frequently_mem] at hω
  show ∑' n, p n ω = ∞
  by_contra hne
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hne
  have hpos : (0 : ℝ≥0∞) < c / 2 := ENNReal.div_pos hc0 ENNReal.ofNat_ne_top
  obtain ⟨n, hn1, hn2⟩ := (hω.and_eventually (ht.eventually (gt_mem_nhds hpos))).exists
  have hn1' : c / 2 ≤ p n ω := hn1
  exact absurd hn1' (not_le.2 hn2)

/-- **The S-b link from its two analytic inputs.**
- (L1) every trial succeeds with probability at least `c > 0`, i.e. `∫ p n ≥ c`;
- (L2) the divergence event satisfies a 0–1 law.
Then almost surely the conditional success probabilities have divergent sum. -/
theorem ae_tsum_eq_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable (p n)) (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : ∀ n, c ≤ ∫⁻ ω, p n ω ∂P)
    (h01 : P {ω | ∑' n, p n ω = ∞} = 0 ∨ P {ω | ∑' n, p n ω = ∞} = 1) :
    ∀ᵐ ω ∂P, ∑' n, p n ω = ∞ := by
  have hS : MeasurableSet {ω | ∑' n, p n ω = ∞} :=
    (Measurable.ennreal_tsum hpm) (measurableSet_singleton ∞)
  have hhalf := half_le_measure_tsum_eq_top hpm hp1 hc0 hc
  rcases h01 with h0 | h1
  · rw [h0] at hhalf
    exact absurd (le_zero_iff.1 hhalf) (ENNReal.div_pos hc0 ENNReal.ofNat_ne_top).ne'
  · exact (ae_iff_measure_eq hS.nullMeasurableSet).2 (by rw [h1, measure_univ])

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Kernel =====
section

/-! Node 27.1 (board draft, igc-c2): the measure-theoretic core of the prelanding corridor route.
1. `positive_of_graph`: the same measurable graph Ψ on both sides, with field laws ordered by
   absolute continuity. Then positivity of a path event transfers from the model to the maximal law.
2. `chain`, `ae_eq_chain`, `measurable_chain`: per-cap step decoders, carried through a countable cap
   cover, give one measurable graph for the whole prelanding prefix sequence.
3. `positive_of_same_kernel`: the kernel form (24.3 `localKernel` gives one kernel K for two laws).
   Absolute continuity of the field laws and the same conditional kernel transfer positivity of
   rectangle events. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

variable {Ω₁ Ω₂ Y Z : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Y]
  [MeasurableSpace Z]

theorem measure_preimage_graph {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Y}
    {X : Ω → Z} {Ψ : Y → Z} (hΨ : Measurable Ψ) (hF : AEMeasurable F P)
    (hX : ∀ᵐ ω ∂P, X ω = Ψ (F ω)) {B : Set Z} (hB : MeasurableSet B) :
    P (X ⁻¹' B) = P.map F (Ψ ⁻¹' B) := by
  rw [Measure.map_apply_of_aemeasurable hF (hΨ hB)]
  refine measure_congr (hX.mono fun ω h => ?_)
  show (X ω ∈ B) = (Ψ (F ω) ∈ B)
  rw [h]

/-- Graph transfer: the maximal side (P₁) inherits positivity from the model side (P₂). -/
theorem positive_of_graph {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F₁ : Ω₁ → Y} {F₂ : Ω₂ → Y}
    {X₁ : Ω₁ → Z} {X₂ : Ω₂ → Z} {Ψ : Y → Z} (hΨ : Measurable Ψ) (hF₁ : AEMeasurable F₁ P₁)
    (hF₂ : AEMeasurable F₂ P₂) (hX₁ : ∀ᵐ ω ∂P₁, X₁ ω = Ψ (F₁ ω))
    (hX₂ : ∀ᵐ ω ∂P₂, X₂ ω = Ψ (F₂ ω)) (hac : P₂.map F₂ ≪ P₁.map F₁) {B : Set Z}
    (hB : MeasurableSet B) (hpos : 0 < P₂ (X₂ ⁻¹' B)) : Positive P₁ (X₁ ⁻¹' B) := by
  rw [measure_preimage_graph hΨ hF₂ hX₂ hB] at hpos
  have h1 : 0 < P₁.map F₁ (Ψ ⁻¹' B) := pos_iff_ne_zero.2 fun h0 => hpos.ne' (hac h0)
  rw [← measure_preimage_graph hΨ hF₁ hX₁ hB] at h1
  have hX1m : AEMeasurable X₁ P₁ := (hΨ.comp_aemeasurable hF₁).congr (hX₁.mono fun ω h => h.symm)
  exact positive_of_nullMeasurable (hX1m.nullMeasurable hB) subset_rfl h1

/-- The prefix sequence generated by an initial decoder and per-cap step decoders. -/
def chain (Φ₀ : Y → Z) (Φ : ℕ → Y × Z → Z) (y : Y) : ℕ → Z
  | 0 => Φ₀ y
  | n + 1 => Φ n (y, chain Φ₀ Φ y n)

theorem chain_zero (Φ₀ : Y → Z) (Φ : ℕ → Y × Z → Z) (y : Y) : chain Φ₀ Φ y 0 = Φ₀ y := rfl

theorem chain_succ (Φ₀ : Y → Z) (Φ : ℕ → Y × Z → Z) (y : Y) (n : ℕ) :
    chain Φ₀ Φ y (n + 1) = Φ n (y, chain Φ₀ Φ y n) := rfl

theorem measurable_chain {Φ₀ : Y → Z} {Φ : ℕ → Y × Z → Z} (h₀ : Measurable Φ₀)
    (h : ∀ n, Measurable (Φ n)) : Measurable (chain Φ₀ Φ) := by
  refine Measurable.of_eval fun n => ?_
  induction n with
  | zero => exact h₀
  | succ n ih =>
    show Measurable fun y => Φ n (y, chain Φ₀ Φ y n)
    exact (h n).comp (measurable_id.prodMk ih)

/-- Carrying the graph through a countable cap cover. If each cap's prefix is decoded from the
field and the previous prefix by the same step decoder, the whole sequence is one graph. -/
theorem ae_eq_chain {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Y} {X : Ω → ℕ → Z}
    {Φ₀ : Y → Z} {Φ : ℕ → Y × Z → Z} (h₀ : ∀ᵐ ω ∂P, X ω 0 = Φ₀ (F ω))
    (hs : ∀ n, ∀ᵐ ω ∂P, X ω (n + 1) = Φ n (F ω, X ω n)) :
    ∀ᵐ ω ∂P, X ω = chain Φ₀ Φ (F ω) := by
  have h : ∀ n, ∀ᵐ ω ∂P, X ω n = chain Φ₀ Φ (F ω) n := by
    intro n
    induction n with
    | zero => exact h₀
    | succ n ih =>
      filter_upwards [ih, hs n] with ω h1 h2
      rw [h2, h1, chain_succ]
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact funext hω

/-- Chain transfer: positivity of any measurable event of the decoded prefix sequence. -/
theorem positive_of_chain {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F₁ : Ω₁ → Y} {F₂ : Ω₂ → Y}
    {X₁ : Ω₁ → ℕ → Z} {X₂ : Ω₂ → ℕ → Z} {Φ₀ : Y → Z} {Φ : ℕ → Y × Z → Z}
    (hΦ₀ : Measurable Φ₀) (hΦ : ∀ n, Measurable (Φ n)) (hF₁ : AEMeasurable F₁ P₁)
    (hF₂ : AEMeasurable F₂ P₂)
    (h₁0 : ∀ᵐ ω ∂P₁, X₁ ω 0 = Φ₀ (F₁ ω)) (h₁s : ∀ n, ∀ᵐ ω ∂P₁, X₁ ω (n + 1) = Φ n (F₁ ω, X₁ ω n))
    (h₂0 : ∀ᵐ ω ∂P₂, X₂ ω 0 = Φ₀ (F₂ ω)) (h₂s : ∀ n, ∀ᵐ ω ∂P₂, X₂ ω (n + 1) = Φ n (F₂ ω, X₂ ω n))
    (hac : P₂.map F₂ ≪ P₁.map F₁) {B : Set (ℕ → Z)} (hB : MeasurableSet B)
    (hpos : 0 < P₂ (X₂ ⁻¹' B)) : Positive P₁ (X₁ ⁻¹' B) :=
  positive_of_graph (measurable_chain hΦ₀ hΦ) hF₁ hF₂ (ae_eq_chain h₁0 h₁s) (ae_eq_chain h₂0 h₂s)
    hac hB hpos

/-- Kernel transfer: the same conditional kernel of the path given the field, and absolute
continuity of the field laws, transfer positivity of a rectangle event. -/
theorem positive_of_same_kernel {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {F₁ : Ω₁ → Y} {F₂ : Ω₂ → Y}
    {X₁ : Ω₁ → Z} {X₂ : Ω₂ → Z} {K : Y → Measure Z} (h₁ : Given P₁ F₁ X₁ K)
    (h₂ : Given P₂ F₂ X₂ K) (hac : P₂.map F₂ ≪ P₁.map F₁) {A : Set Y} {B : Set Z}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hpos : 0 < P₂ {ω | F₂ ω ∈ A ∧ X₂ ω ∈ B}) :
    Positive P₁ {ω | F₁ ω ∈ A ∧ X₁ ω ∈ B} := by
  obtain ⟨hF₁, hX₁, hK₁, -, e₁⟩ := h₁
  obtain ⟨hF₂, -, -, -, e₂⟩ := h₂
  have hg : AEMeasurable (fun y => K y B) (P₁.map F₁) :=
    (Measure.measurable_coe hB).comp_aemeasurable hK₁
  have he₁ : (fun y => K y B) =ᵐ[P₁.map F₁] hg.mk _ := hg.ae_eq_mk
  have he₂ : (fun y => K y B) =ᵐ[P₂.map F₂] hg.mk _ := hac.ae_le he₁
  have hSm : MeasurableSet (A ∩ {y | hg.mk _ y ≠ 0}) :=
    hA.inter (hg.measurable_mk (measurableSet_singleton 0).compl)
  have hS₂ : P₂.map F₂ (A ∩ {y | hg.mk _ y ≠ 0}) ≠ 0 := by
    intro h0
    have hae : ∀ᵐ y ∂P₂.map F₂, y ∈ A → K y B = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, he₂] with y hy he hyA
      rw [show K y B = hg.mk _ y from he]
      by_contra hne
      exact hy ⟨hyA, hne⟩
    have hae' : ∀ᵐ ω ∂P₂, F₂ ω ∈ A → K (F₂ ω) B = 0 := ae_of_ae_map hF₂ hae
    have hzero : P₂ {ω | F₂ ω ∈ A ∧ X₂ ω ∈ B} = 0 := by
      rw [e₂ A B hA hB]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      rw [Filter.EventuallyEq, ae_restrict_iff'₀ (hF₂.nullMeasurable hA)]
      filter_upwards [hae'] with ω h hω
      exact h hω
    exact hpos.ne' hzero
  have hS₁ : P₁.map F₁ (A ∩ {y | hg.mk _ y ≠ 0}) ≠ 0 := fun h0 => hS₂ (hac h0)
  have hS : NullMeasurableSet {ω | F₁ ω ∈ A ∧ X₁ ω ∈ B} P₁ :=
    (hF₁.nullMeasurable hA).inter (hX₁.nullMeasurable hB)
  refine positive_of_nullMeasurable hS subset_rfl (pos_iff_ne_zero.2 fun h0 => hS₁ ?_)
  have hgm : AEMeasurable (fun ω => K (F₁ ω) B) P₁ := hg.comp_aemeasurable hF₁
  rw [e₁ A B hA hB, lintegral_eq_zero_iff' hgm.restrict] at h0
  rw [Filter.EventuallyEq, ae_restrict_iff'₀ (hF₁.nullMeasurable hA)] at h0
  have he₁' : ∀ᵐ ω ∂P₁, K (F₁ ω) B = hg.mk _ (F₁ ω) := ae_of_ae_map hF₁ he₁
  rw [Measure.map_apply_of_aemeasurable hF₁ hSm, measure_eq_zero_iff_ae_notMem]
  filter_upwards [h0, he₁'] with ω h1 h2 hω
  exact hω.2 (by rw [← h2]; exact h1 hω.1)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Fields =====
section

/-! Node 27.1 (board draft, igc-c2): field marginals. Under H22 the exit joints satisfy their
prescription, so their field marginal is `gffLaw U m` (GFF laws are unique on admissible windows).
The maximal law projects onto an exit joint, so it has the same field marginal. This is the left
side of the H25.2 corridor comparison. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- Uniqueness of the GFF law on an admissible window (the `hWin` argument of `N4_1.map_eq_gffLaw'`). -/
theorem map_eq_gffLaw_of {W : Window} (hW : LQGMetric.ZBAdmissible W) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Fld W} {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points W))
    (hG : GFF P h m) : P.map h = gffLaw W m := by
  obtain ⟨-, hh, hZ⟩ := (N25_2.gff_iff hm).1 hG
  obtain ⟨-, -, hZ'⟩ := (N25_2.gff_iff hm).1 (N25_2.gff_gffLaw hW hm)
  have e1 := N25_2.map_eq_gffLaw_zero hW hZ
  have e2 := N25_2.map_eq_gffLaw_zero hW hZ'
  have hs := N25_2.measurable_sub_fld (W := W) (regular W m)
  have ha := N25_2.measurable_add_fld (W := W) (regular W m)
  have e3 : P.map (fun ω => h ω - regular W m) =
      (gffLaw W m).map (fun T => T - regular W m) := by
    rw [e1, ← e2]
    try rfl
  calc P.map h = (P.map (fun ω => h ω - regular W m)).map (fun T => T + regular W m) := by
        rw [Measure.map_map (f := fun ω => h ω - regular W m) ha (hs.comp hh)]
        congr 1
        funext ω
        simp
    _ = ((gffLaw W m).map (fun T => T - regular W m)).map (fun T => T + regular W m) := by
        rw [e3]
    _ = gffLaw W m := by
        rw [Measure.map_map ha hs]
        have : ((fun T => T + regular W m) ∘ fun T => T - regular W m) = id := by
          funext T
          simp
        rw [this, Measure.map_id]

theorem exitJoint_spec (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) {V : Window} (hV : exitWindow V U) :
    ExitPrescription p m V (exitJoint p m V U) := by
  have h := (h22 p U m hp hU).1 V hV
  exact Classical.epsilon_spec h.1.exists

theorem exitJoint_field (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) {V : Window} (hV : exitWindow V U)
    (hm : LocallyIntegrableOn m (points U)) :
    (exitJoint p m V U).map Prod.snd = gffLaw U m :=
  map_eq_gffLaw_of hU.1.2 hm (exitJoint_spec h22 hp hU hV).1

theorem maximal_field (h22 : H22) {p : Seed} {U : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) (hm : LocallyIntegrableOn m (points U)) :
    (maximal p U m).map Prod.snd = gffLaw U m := by
  have hl := (maximal_spec h22 hp hU).2.2 0
  have hV := ((exhausts_exhauster h22 hp hU).1 0).1
  rw [← exitJoint_field h22 hp hU hV hm, ← hl.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hl.1]
  rfl

/-- The field marginal of the `WallTrial` law. -/
theorem wall_field (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    (maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m)).map Prod.snd =
      gffLaw (around hWin Complex.I) (fun _ => m) :=
  maximal_field h22 (flow_good' hk) (properData_aroundI m) (locallyIntegrableOn_const m)

/-- **I-b, step (b1).** The first marginal of a joint conditional law is the conditional distribution
of the first component. With `a` = the field and `b` = the prefix sequence, this turns the slice
kernel of `wallTrial_of_fieldRoute` into `condDistrib field F`. That is the object of the Lib
domain-Markov readers (`N22_1AmbientGaussian.greenGiven_condDistrib_full`). -/
theorem ae_map_fst_eq_condDistrib {Ω Y A B : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B] [Nonempty B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Y} {a : Ω → A} {b : Ω → B}
    {K : Y → Measure (A × B)} (hG : Given P F (fun x => (a x, b x)) K) :
    ∀ᵐ y ∂P.map F, (K y).map Prod.fst = condDistrib a F P y := by
  obtain ⟨hF, hab, hK, hp, hrect⟩ := hG
  have ha : AEMeasurable a P := hab.fst
  have hG1 : Given P F a (fun y => (K y).map Prod.fst) := by
    refine ⟨hF, ha, (Measure.measurable_map _ measurable_fst).comp_aemeasurable hK, ?_, ?_⟩
    · filter_upwards [hp] with y hy
      haveI := hy
      exact inferInstance
    · intro S T hS hT
      have e : {ω | F ω ∈ S ∧ a ω ∈ T} = {ω | F ω ∈ S ∧ (a ω, b ω) ∈ T ×ˢ (univ : Set B)} := by
        ext ω
        simp only [mem_setOf_eq, mem_prod, mem_univ, and_true]
      calc P {ω | F ω ∈ S ∧ a ω ∈ T}
          = P {ω | F ω ∈ S ∧ (a ω, b ω) ∈ T ×ˢ (univ : Set B)} := by rw [e]
        _ = ∫⁻ ω in F ⁻¹' S, K (F ω) (T ×ˢ (univ : Set B)) ∂P :=
          hrect S _ hS (hT.prod MeasurableSet.univ)
        _ = ∫⁻ ω in F ⁻¹' S, (K (F ω)).map Prod.fst T ∂P := lintegral_congr fun ω => by
          rw [Measure.map_apply measurable_fst hT, Set.prod_univ]
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG1
  haveI := hκ
  have h := condDistrib_ae_eq_of_measure_eq_compProd hF ha hlaw
  filter_upwards [h, hκK] with y hy hyK
  exact hyK.symm.trans hy.symm

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Route =====
section

/-! Node 27.1 (board draft, igc-c2): the prelanding corridor decoder route for `WallTrial`, in
conditional form.

Layer 1 (`wallTrial_of_slices`): integrate positive conditional slices over the initial arc (the
paper's stop at the first exit from B(i,1/2)). The maximal ray starts at an interior point, so a
corridor (whose contacts map to the boundary of its window) can only be used after this conditioning.

Layer 2 (`positive_of_corridor`): in one slice, the field of the conditional law on the slit window
`V` is the GFF with harmonic mean `m`. A fitting, matched corridor (comparison from the proved n4_1 clause 2, which is word for word n25_6 clause 2) plus step decoders carrying
both prefix sequences through the countable cap cover (`positive_of_chain`) transfer positivity
from the chordal model `paired k w`.

`wallTrial_of_condRoute` combines the layers. It needs a Given kernel on all of `MaxPair`, which is not
standard Borel, so no general existence theorem supplies one. **The route in use is
`wallTrial_of_fieldRoute`.** It disintegrates only (field, prefix sequence), which is standard Borel, via
`condDistrib`, so the slicing (I-a) is automatic. Its hypotheses are the interface still to be supplied
(see DESIGN-27.1.md, I-b…I-f). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The law in `WallTrial k e J`. -/
abbrev wallLaw (k : ℝ) (e : Side) : Measure (MaxPair (around hWin Complex.I)) :=
  maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => e.sign * lam k)

/-- The event in `WallTrial k e J`. -/
def wallSet (k : ℝ) (e : Side) (J : Set ℝ) : Set (MaxPair (around hWin Complex.I)) :=
  {y | let b := Passage.ray hWin Complex.I y.1 k 0
    (Ray.rangeAt hWin Complex.I y.1 ⊆ Metric.ball 0 2) ∧
    (∃ s, Ray.fresh hWin Complex.I y.1 s) ∧
    ∃ x ∈ J, |x| < 2 ∧ Ray.lands hWin Complex.I y.1 (realPt x) ∧ b.wallGap k x (e.sign * lam k) e 0}

theorem wallTrial_iff {k : ℝ} {e : Side} {J : Set ℝ} :
    WallTrial k e J ↔ Positive (wallLaw k e) (wallSet k e J) := Iff.rfl

theorem obs_le_hWin {C : Corridor} {V : Window} (hfits : C.fits V) : C.obs ≤ hWin :=
  SetLike.coe_subset_coe.1 fun _ hz => hfits.2.2.1 (hfits.2.2.2.2.2.2.1 hz)

/-- **Layer 2, the corridor in one slice.** `L` is any law whose field `R`, restricted to a window `V`,
is the GFF with harmonic mean `m`. A corridor fitting `V` and matched to `w`, plus step decoders that
carry the prelanding prefixes of both `L` and the chordal model through the cap cover, transfer
positivity of a measurable path event from `paired k w` to `L`. -/
theorem positive_of_corridor {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω]
    {L : Measure Ω} {V : Window} {m : ℂ → ℝ} {R : Ω → Fld V} (hR : Measurable R)
    (hlaw : L.map R = gffLaw V m) (hharm : Harmonic (points V) m) {C : Corridor} {w : Word}
    (hfits : C.fits V) (hw : w.ordered) (hmatch : C.matched k w m)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {Φ₀ : Fld C.obs → Curve} {Φ : ℕ → Fld C.obs × Curve → Curve} (hΦ₀ : Measurable Φ₀)
    (hΦ : ∀ n, Measurable (Φ n)) {X₁ : Ω → ℕ → Curve} {X₂ : Curve × HField → ℕ → Curve}
    (h10 : ∀ᵐ x ∂L, X₁ x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x)))
    (h1s : ∀ n, ∀ᵐ x ∂L, X₁ x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X₁ x n))
    (h20 : ∀ᵐ x ∂paired k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2))
    (h2s : ∀ n, ∀ᵐ x ∂paired k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n))
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hpos : 0 < paired k w (X₂ ⁻¹' B)) :
    Positive L (X₁ ⁻¹' B) := by
  have hcomp := (IGBlueprint.n4_1 k hk.1).2 C V w m hfits hw hharm hmatch
  have hres : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (obs_le_hWin hfits)
  have hF₁ : Measurable fun x => coordField C.obs C.f C.a (chi k) (R x) := hcoord.comp hR
  have hF₂ : Measurable fun x : Curve × HField => restrictField C.obs x.2 :=
    hres.comp measurable_snd
  have e1 : L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) =
      (gffLaw V m).map (coordField C.obs C.f C.a (chi k)) := by
    rw [← hlaw, Measure.map_map hcoord hR]
    try rfl
  have e2 : (paired k w).map (fun x => restrictField C.obs x.2) =
      (w.field k).map (restrictField C.obs) := by
    rw [← N4_1.paired_snd' hk.1 hw, Measure.map_map hres measurable_snd]
    try rfl
  have hac : (paired k w).map (fun x => restrictField C.obs x.2) ≪
      L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) := by
    rw [e1, e2]
    exact hcomp.2
  exact positive_of_chain hΦ₀ hΦ hF₁.aemeasurable hF₂.aemeasurable h10 h1s h20 h2s hac hB hpos

theorem pos_of_positive {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    (h : Positive P E) : 0 < P E := by
  obtain ⟨D, -, hDE, hD⟩ := h
  exact hD.trans_le (measure_mono hDE)

/-- **Layer 1, integration over the initial arc.** If the maximal law disintegrates over a prefix
statistic `F` with kernel `K`, a positive-mass set `A` of prefixes has `K y E > 0` for a measurable
`E ⊆ wallSet`, then `WallTrial` holds. -/
theorem wallTrial_of_slices {k : ℝ} {e : Side} {J : Set ℝ} {Y : Type} [MeasurableSpace Y]
    {F : MaxPair (around hWin Complex.I) → Y} {K : Y → Measure (MaxPair (around hWin Complex.I))}
    (hG : Given (wallLaw k e) F id K) {A : Set Y} (hA : MeasurableSet A)
    (hApos : 0 < wallLaw k e (F ⁻¹' A)) {E : Set (MaxPair (around hWin Complex.I))}
    (hE : MeasurableSet E) (hEsub : E ⊆ wallSet k e J)
    (hK : ∀ᵐ y ∂(wallLaw k e).map F, y ∈ A → 0 < K y E) : WallTrial k e J := by
  rw [wallTrial_iff]
  exact N5_4.positive_mono (fun _ h => hEsub h.2) (positive_of_given hG hA hE hApos hK)

/-- **Corridor transfer with the chordal side under the coupled law.** As `positive_of_corridor`,
with the chordal prefix sequence defined on the coupled space `Stage × HField` (law `coupled k w`).
The chordal step identities of 4.6 (`N4_6.RestartInt`, from `ChordalStep.exists_restart_graph`) are
statements about the coupled stage at stops of its path, so no stage-from-path reconstruction is
needed. Only the field law enters the comparison (`N4_1.coupled_snd'`). -/
theorem positive_of_corridor_coupled {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω]
    {L : Measure Ω} {V : Window} {m : ℂ → ℝ} {R : Ω → Fld V} (hR : Measurable R)
    (hlaw : L.map R = gffLaw V m) (hharm : Harmonic (points V) m) {C : Corridor} {w : Word}
    (hfits : C.fits V) (hw : w.ordered) (hmatch : C.matched k w m)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {Φ₀ : Fld C.obs → Curve} {Φ : ℕ → Fld C.obs × Curve → Curve} (hΦ₀ : Measurable Φ₀)
    (hΦ : ∀ n, Measurable (Φ n)) {X₁ : Ω → ℕ → Curve} {X₂ : Stage × HField → ℕ → Curve}
    (h10 : ∀ᵐ x ∂L, X₁ x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x)))
    (h1s : ∀ n, ∀ᵐ x ∂L, X₁ x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X₁ x n))
    (h20 : ∀ᵐ x ∂coupled k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2))
    (h2s : ∀ n, ∀ᵐ x ∂coupled k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n))
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hpos : 0 < coupled k w (X₂ ⁻¹' B)) :
    Positive L (X₁ ⁻¹' B) := by
  have hcomp := (IGBlueprint.n4_1 k hk.1).2 C V w m hfits hw hharm hmatch
  have hres : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (obs_le_hWin hfits)
  have hF₁ : Measurable fun x => coordField C.obs C.f C.a (chi k) (R x) := hcoord.comp hR
  have hF₂ : Measurable fun x : Stage × HField => restrictField C.obs x.2 :=
    hres.comp measurable_snd
  have e1 : L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) =
      (gffLaw V m).map (coordField C.obs C.f C.a (chi k)) := by
    rw [← hlaw, Measure.map_map hcoord hR]
    try rfl
  have e2 : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) =
      (w.field k).map (restrictField C.obs) := by
    rw [← N4_1.coupled_snd' hk.1 hw, Measure.map_map hres measurable_snd]
    try rfl
  have hac : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) ≪
      L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) := by
    rw [e1, e2]
    exact hcomp.2
  exact positive_of_chain hΦ₀ hΦ hF₁.aemeasurable hF₂.aemeasurable h10 h1s h20 h2s hac hB hpos

/-- **Corridor transfer with a general decoded state** (for (G2-class)). As
`positive_of_corridor_coupled`, with the decoded state in any measurable space `Z`, for instance
`Curve × ℝ` (prefix, force angle). The force-angle class then selects the fixed graph at each stop.
`positive_of_chain` is already generic in `Z`. -/
theorem positive_of_corridor_coupled_state {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {Z : Type} [MeasurableSpace Z]
    {L : Measure Ω} {V : Window} {m : ℂ → ℝ} {R : Ω → Fld V} (hR : Measurable R)
    (hlaw : L.map R = gffLaw V m) (hharm : Harmonic (points V) m) {C : Corridor} {w : Word}
    (hfits : C.fits V) (hw : w.ordered) (hmatch : C.matched k w m)
    (hcoord : Measurable (coordField (U := V) C.obs C.f C.a (chi k)))
    {Φ₀ : Fld C.obs → Z} {Φ : ℕ → Fld C.obs × Z → Z} (hΦ₀ : Measurable Φ₀)
    (hΦ : ∀ n, Measurable (Φ n)) {X₁ : Ω → ℕ → Z} {X₂ : Stage × HField → ℕ → Z}
    (h10 : ∀ᵐ x ∂L, X₁ x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x)))
    (h1s : ∀ n, ∀ᵐ x ∂L, X₁ x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X₁ x n))
    (h20 : ∀ᵐ x ∂coupled k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2))
    (h2s : ∀ n, ∀ᵐ x ∂coupled k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n))
    {B : Set (ℕ → Z)} (hB : MeasurableSet B) (hpos : 0 < coupled k w (X₂ ⁻¹' B)) :
    Positive L (X₁ ⁻¹' B) := by
  have hcomp := (IGBlueprint.n4_1 k hk.1).2 C V w m hfits hw hharm hmatch
  have hres : Measurable (restrictField (U := hWin) C.obs) :=
    N25_2.measurable_restrictField (obs_le_hWin hfits)
  have hF₁ : Measurable fun x => coordField C.obs C.f C.a (chi k) (R x) := hcoord.comp hR
  have hF₂ : Measurable fun x : Stage × HField => restrictField C.obs x.2 :=
    hres.comp measurable_snd
  have e1 : L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) =
      (gffLaw V m).map (coordField C.obs C.f C.a (chi k)) := by
    rw [← hlaw, Measure.map_map hcoord hR]
    try rfl
  have e2 : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) =
      (w.field k).map (restrictField C.obs) := by
    rw [← N4_1.coupled_snd' hk.1 hw, Measure.map_map hres measurable_snd]
    try rfl
  have hac : (coupled k w).map (fun x : Stage × HField => restrictField C.obs x.2) ≪
      L.map (fun x => coordField C.obs C.f C.a (chi k) (R x)) := by
    rw [e1, e2]
    exact hcomp.2
  exact positive_of_chain hΦ₀ hΦ hF₁.aemeasurable hF₂.aemeasurable h10 h1s h20 h2s hac hB hpos

/-- **Positivity test of 27.1 from the conditional corridor route** (layers 1 and 2 combined).
Per slice `y ∈ A`, the conditional law `K y` has the slit window `V y`, mean `m y`, field map `R y`
and corridor data. The prefix sequence `X` is measurable, and the path event `B` is the same for all
slices. -/
theorem wallTrial_of_condRoute {k : ℝ} (hk : flowing k) {e : Side} {J : Set ℝ}
    {Y : Type} [MeasurableSpace Y] {F : MaxPair (around hWin Complex.I) → Y}
    {K : Y → Measure (MaxPair (around hWin Complex.I))} (hG : Given (wallLaw k e) F id K)
    {A : Set Y} (hA : MeasurableSet A) (hApos : 0 < wallLaw k e (F ⁻¹' A))
    {X : MaxPair (around hWin Complex.I) → ℕ → Curve} (hX : Measurable X)
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hsub : X ⁻¹' B ⊆ wallSet k e J)
    (hslice : ∀ᵐ y ∂(wallLaw k e).map F, y ∈ A →
      ∃ (V : Window) (m : ℂ → ℝ) (R : MaxPair (around hWin Complex.I) → Fld V) (C : Corridor)
        (w : Word) (Φ₀ : Fld C.obs → Curve) (Φ : ℕ → Fld C.obs × Curve → Curve)
        (X₂ : Curve × HField → ℕ → Curve),
        Measurable R ∧ (K y).map R = gffLaw V m ∧ Harmonic (points V) m ∧ C.fits V ∧
        w.ordered ∧ C.matched k w m ∧ Measurable (coordField (U := V) C.obs C.f C.a (chi k)) ∧
        Measurable Φ₀ ∧ (∀ n, Measurable (Φ n)) ∧
        (∀ᵐ x ∂K y, X x 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x))) ∧
        (∀ n, ∀ᵐ x ∂K y, X x (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), X x n)) ∧
        (∀ᵐ x ∂paired k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2)) ∧
        (∀ n, ∀ᵐ x ∂paired k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n)) ∧
        0 < paired k w (X₂ ⁻¹' B)) :
    WallTrial k e J := by
  refine wallTrial_of_slices hG hA hApos (hX hB) hsub ?_
  filter_upwards [hslice] with y hy hyA
  obtain ⟨V, m, R, C, w, Φ₀, Φ, X₂, hR, hlaw, hharm, hfits, hw, hmatch, hcoord, hΦ₀, hΦ, h10, h1s,
    h20, h2s, hpos⟩ := hy hyA
  exact pos_of_positive (positive_of_corridor hk hR hlaw hharm hfits hw hmatch hcoord hΦ₀ hΦ
    h10 h1s h20 h2s hB hpos)

/-- **Positivity test with the slicing kernel for free (I-a removed).** Instead of disintegrating the
whole maximal pair (`Ray` is not standard Borel), disintegrate only (field, prefix sequence). That
codomain is standard Borel, so `condDistrib` supplies the kernel (`N21_2.given_condDistrib`). The
corridor route only uses the field and the prefix under the slice law. The slice data are required
for every Markov kernel of (field, prefix) given `F`, almost surely over the joint law at `y = F x₀`.
That is the form of the domain-Markov readers of H22 (`greenGiven_condDistrib_full`, which is a.e. in
the joint law). -/
theorem wallTrial_of_fieldRoute {k : ℝ} (hk : flowing k) {e : Side} {J : Set ℝ}
    (hP : IsProbabilityMeasure (wallLaw k e))
    {Y : Type} [MeasurableSpace Y] {F : MaxPair (around hWin Complex.I) → Y} (hF : Measurable F)
    {X : MaxPair (around hWin Complex.I) → ℕ → Curve} (hX : Measurable X)
    {A : Set Y} (hA : MeasurableSet A) (hApos : 0 < wallLaw k e (F ⁻¹' A))
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hsub : X ⁻¹' B ⊆ wallSet k e J)
    (hslice : ∀ K : Kernel Y (Fld (around hWin Complex.I) × (ℕ → Curve)), IsMarkovKernel K →
      Given (wallLaw k e) F (fun x => (x.2, X x)) K →
      ∀ᵐ x₀ ∂wallLaw k e, F x₀ ∈ A → let y := F x₀;
      ∃ (V : Window) (m : ℂ → ℝ) (R : Fld (around hWin Complex.I) × (ℕ → Curve) → Fld V)
        (C : Corridor) (w : Word) (Φ₀ : Fld C.obs → Curve) (Φ : ℕ → Fld C.obs × Curve → Curve)
        (X₂ : Curve × HField → ℕ → Curve),
        Measurable R ∧ (K y).map R = gffLaw V m ∧ Harmonic (points V) m ∧ C.fits V ∧
        w.ordered ∧ C.matched k w m ∧ Measurable (coordField (U := V) C.obs C.f C.a (chi k)) ∧
        Measurable Φ₀ ∧ (∀ n, Measurable (Φ n)) ∧
        (∀ᵐ x ∂K y, x.2 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x))) ∧
        (∀ n, ∀ᵐ x ∂K y, x.2 (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), x.2 n)) ∧
        (∀ᵐ x ∂paired k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2)) ∧
        (∀ n, ∀ᵐ x ∂paired k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n)) ∧
        0 < paired k w (X₂ ⁻¹' B)) :
    WallTrial k e J := by
  haveI := hP
  have hGm : Measurable fun x : MaxPair (around hWin Complex.I) => (x.2, X x) :=
    measurable_snd.prodMk hX
  have hGiv := N21_2.given_condDistrib (P := wallLaw k e) hF.aemeasurable hGm.aemeasurable
  have hB' : MeasurableSet ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B) :=
    measurable_snd hB
  set κ := condDistrib (fun x : MaxPair (around hWin Complex.I) => (x.2, X x)) F (wallLaw k e)
    with hκdef
  have hmeas : MeasurableSet {y | y ∈ A → 0 < κ y
      ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} := by
    have e : {y | y ∈ A → 0 < κ y
        ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} =
        Aᶜ ∪ {y | 0 < κ y ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} := by
      ext y
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact hA.compl.union (measurableSet_lt measurable_const (Kernel.measurable_coe κ hB'))
  have hpos := positive_of_given hGiv hA hB' hApos ?_
  · rw [wallTrial_iff]
    refine N5_4.positive_mono (fun x hx => ?_) hpos
    exact hsub hx.2
  rw [ae_map_iff hF.aemeasurable hmeas]
  filter_upwards [hslice κ (by rw [hκdef]; infer_instance) hGiv] with x₀ hy hyA
  obtain ⟨V, m, R, C, w, Φ₀, Φ, X₂, hR, hlaw, hharm, hfits, hw, hmatch, hcoord, hΦ₀, hΦ, h10, h1s,
    h20, h2s, hpos⟩ := hy hyA
  exact pos_of_positive (positive_of_corridor hk hR hlaw hharm hfits hw hmatch hcoord hΦ₀ hΦ
    (X₁ := fun x => x.2) h10 h1s h20 h2s hB hpos)

/-- **The field route with an almost sure decoder.** As `wallTrial_of_fieldRoute`, but the prefix
decoder `X` only has to land in `wallSet` almost surely on `X ⁻¹' B`. This is the form available when
`X` is the measurable version of `Ray.code` from `ProperGraph` (S22Data, a.e. recovery). -/
theorem wallTrial_of_fieldRoute_ae {k : ℝ} (hk : flowing k) {e : Side} {J : Set ℝ}
    (hP : IsProbabilityMeasure (wallLaw k e))
    {Y : Type} [MeasurableSpace Y] {F : MaxPair (around hWin Complex.I) → Y} (hF : Measurable F)
    {X : MaxPair (around hWin Complex.I) → ℕ → Curve} (hX : Measurable X)
    {A : Set Y} (hA : MeasurableSet A) (hApos : 0 < wallLaw k e (F ⁻¹' A))
    {B : Set (ℕ → Curve)} (hB : MeasurableSet B) (hsub : ∀ᵐ x ∂wallLaw k e, X x ∈ B → x ∈ wallSet k e J)
    (hslice : ∀ K : Kernel Y (Fld (around hWin Complex.I) × (ℕ → Curve)), IsMarkovKernel K →
      Given (wallLaw k e) F (fun x => (x.2, X x)) K →
      ∀ᵐ x₀ ∂wallLaw k e, F x₀ ∈ A → let y := F x₀;
      ∃ (V : Window) (m : ℂ → ℝ) (R : Fld (around hWin Complex.I) × (ℕ → Curve) → Fld V)
        (C : Corridor) (w : Word) (Φ₀ : Fld C.obs → Curve) (Φ : ℕ → Fld C.obs × Curve → Curve)
        (X₂ : Curve × HField → ℕ → Curve),
        Measurable R ∧ (K y).map R = gffLaw V m ∧ Harmonic (points V) m ∧ C.fits V ∧
        w.ordered ∧ C.matched k w m ∧ Measurable (coordField (U := V) C.obs C.f C.a (chi k)) ∧
        Measurable Φ₀ ∧ (∀ n, Measurable (Φ n)) ∧
        (∀ᵐ x ∂K y, x.2 0 = Φ₀ (coordField C.obs C.f C.a (chi k) (R x))) ∧
        (∀ n, ∀ᵐ x ∂K y, x.2 (n + 1) = Φ n (coordField C.obs C.f C.a (chi k) (R x), x.2 n)) ∧
        (∀ᵐ x ∂paired k w, X₂ x 0 = Φ₀ (restrictField C.obs x.2)) ∧
        (∀ n, ∀ᵐ x ∂paired k w, X₂ x (n + 1) = Φ n (restrictField C.obs x.2, X₂ x n)) ∧
        0 < paired k w (X₂ ⁻¹' B)) :
    WallTrial k e J := by
  haveI := hP
  have hGm : Measurable fun x : MaxPair (around hWin Complex.I) => (x.2, X x) :=
    measurable_snd.prodMk hX
  have hGiv := N21_2.given_condDistrib (P := wallLaw k e) hF.aemeasurable hGm.aemeasurable
  have hB' : MeasurableSet ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B) :=
    measurable_snd hB
  set κ := condDistrib (fun x : MaxPair (around hWin Complex.I) => (x.2, X x)) F (wallLaw k e)
    with hκdef
  have hmeas : MeasurableSet {y | y ∈ A → 0 < κ y
      ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} := by
    have e : {y | y ∈ A → 0 < κ y
        ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} =
        Aᶜ ∪ {y | 0 < κ y ((fun x : Fld (around hWin Complex.I) × (ℕ → Curve) => x.2) ⁻¹' B)} := by
      ext y
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    rw [e]
    exact hA.compl.union (measurableSet_lt measurable_const (Kernel.measurable_coe κ hB'))
  have hpos := positive_of_given hGiv hA hB' hApos ?_
  · rw [wallTrial_iff]
    refine N2_9.positive_mono_ae hpos ?_
    filter_upwards [hsub] with x hx hxE
    exact hx hxE.2
  rw [ae_map_iff hF.aemeasurable hmeas]
  filter_upwards [hslice κ (by rw [hκdef]; infer_instance) hGiv] with x₀ hy hyA
  obtain ⟨V, m, R, C, w, Φ₀, Φ, X₂, hR, hlaw, hharm, hfits, hw, hmatch, hcoord, hΦ₀, hΦ, h10, h1s,
    h20, h2s, hpos⟩ := hy hyA
  exact pos_of_positive (positive_of_corridor hk hR hlaw hharm hfits hw hmatch hcoord hΦ₀ hΦ
    (X₁ := fun x => x.2) h10 h1s h20 h2s hB hpos)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Seq =====
section

/-! Node 27.1 (board draft, igc-c2): the sequence test (`ShrinkingTrials`), part B.
* `trial_mono`, `forall_nhds_frequently`, `ae_forall_nhds_frequently`: "for every neighbourhood O" reduces
  to the countable family of balls of radius 1/(j+1), because a trial in O is a trial in every larger set.
* `iIndepFun_coord_map`, `ae_frequently_fibre`: second Borel–Cantelli in receiver fibres. Coordinate 0 (the
  receiver) is independent of the other coordinates. If, for every receiver value r, trial n uses the
  coordinate `j r n ≠ 0` (injective in n) and succeeds with probability ≥ c > 0, then almost surely
  infinitely many trials succeed. This is the conditional form needed under `IndependentOver`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem trial_mono {a b : Passage} {k : ℝ} {e : Side} {T : ℝ} {V V' : Set ℂ} (hV : V ⊆ V')
    (h : a.trial b k e T V) : a.trial b k e T V' := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s, t, h1, h2.trans hV, h3, h4⟩

theorem forall_nhds_frequently {p : ℂ} {Q : Set ℂ → ℕ → Prop}
    (hQ : ∀ V V' n, V ⊆ V' → Q V n → Q V' n)
    (h : ∀ j : ℕ, ∃ᶠ n in atTop, Q (Metric.ball p (1 / ((j : ℝ) + 1))) n) :
    ∀ O ∈ 𝓝 p, ∃ᶠ n in atTop, Q O n := by
  intro O hO
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  exact (h j).mono fun n hn => hQ _ _ n ((Metric.ball_subset_ball hj.le).trans hball) hn

theorem ae_forall_nhds_frequently {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Ω → ℂ}
    {H : Ω → Prop} {Q : Ω → Set ℂ → ℕ → Prop} (hQ : ∀ x V V' n, V ⊆ V' → Q x V n → Q x V' n)
    (h : ∀ j : ℕ, ∀ᵐ x ∂P, H x → ∃ᶠ n in atTop, Q x (Metric.ball (p x) (1 / ((j : ℝ) + 1))) n) :
    ∀ᵐ x ∂P, H x → ∀ O ∈ 𝓝 (p x), ∃ᶠ n in atTop, Q x O n := by
  filter_upwards [ae_all_iff.2 h] with x hx hH
  exact forall_nhds_frequently (hQ x) fun j => hx j hH

/-- Independence of coordinates transfers to the law of a reindexing `g`. -/
theorem iIndepFun_coord_map {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    {g : (ℕ → X) → ℕ → X} (hg : Measurable g) (h : iIndepFun (fun i z => g z i) ν) :
    iIndepFun (fun i (t : ℕ → X) => t i) (ν.map g) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hm : ∀ i ∈ S, MeasurableSet ((fun t : ℕ → X => t i) ⁻¹' sets i) := fun i hi =>
    measurable_pi_apply i (hsets i hi)
  rw [Measure.map_apply hg (Finset.measurableSet_biInter S hm),
    Finset.prod_congr rfl fun i hi => Measure.map_apply hg (hm i hi), preimage_iInter₂]
  exact h S hsets

/-- Under independent coordinates, the head (coordinate 0) and the tail are independent: the joint
law is the product of the marginals. -/
theorem map_head_tail {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    [IsProbabilityMeasure ν] (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν) :
    ν.map (fun z => (z 0, fun n => z (n + 1))) =
      (ν.map fun z => z 0).prod (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) := by
  let tail : (ℕ → X) → ℕ → X := fun z n => z (n + 1)
  have htm : Measurable tail := Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  have h0m : Measurable fun z : ℕ → X => z 0 := measurable_pi_apply 0
  -- coordinate 0 is independent of the tail
  let m : ℕ → MeasurableSpace (ℕ → X) := fun i => MeasurableSpace.comap (fun z => z i) inferInstance
  have hiI : iIndep m ν := (iIndepFun_iff_iIndep _ _ _).1 hind
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace (ℕ → X)) := fun i =>
    measurable_iff_comap_le.1 (measurable_pi_apply i)
  have hdis : Disjoint ({0} : Set ℕ) {i | i ≠ 0} := Set.disjoint_singleton_left.2 (by simp)
  have hInd := indep_iSup_of_disjoint hle hiI hdis
  have htail : @Measurable _ _ (⨆ i ∈ ({i | i ≠ 0} : Set ℕ), m i) _ tail := by
    rw [measurable_iff_comap_le]
    show MeasurableSpace.comap tail
      (⨆ n, MeasurableSpace.comap (fun f : ℕ → X => f n) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun n => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂ (f := fun i (_ : i ∈ ({i | i ≠ 0} : Set ℕ)) => m i) (n + 1) (Nat.succ_ne_zero n)
  have hInd' : Indep (MeasurableSpace.comap (fun z : ℕ → X => z 0) inferInstance)
      (MeasurableSpace.comap tail inferInstance) ν :=
    indep_of_indep_of_le_right
      (indep_of_indep_of_le_left hInd
        (le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) => m i) 0 (mem_singleton 0)))
      (measurable_iff_comap_le.1 htail)
  have hIF : IndepFun (fun z : ℕ → X => z 0) tail ν := (IndepFun_iff_Indep _ _ _).2 hInd'
  have hprod : ν.map (fun z => (z 0, tail z)) = (ν.map fun z => z 0).prod (ν.map tail) :=
    (indepFun_iff_map_prod_eq_prod_map_map h0m.aemeasurable htm.aemeasurable).1 hIF
  exact hprod

/-- Second Borel–Cantelli in receiver fibres. -/
theorem ae_frequently_fibre {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    [IsProbabilityMeasure ν] (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν)
    {j : X → ℕ → ℕ} (hjm : ∀ n, Measurable fun r => j r n) (hj0 : ∀ r n, j r n ≠ 0)
    (hjinj : ∀ r, Function.Injective (j r)) {A : ℕ → Set (X × X)}
    (hA : ∀ n, MeasurableSet (A n))
    (hsum : ∀ r, ∑' n, ν {z | (r, z (j r n)) ∈ A n} = ∞) :
    ∀ᵐ z ∂ν, ∃ᶠ n in atTop, (z 0, z (j (z 0) n)) ∈ A n := by
  let tail : (ℕ → X) → ℕ → X := fun z n => z (n + 1)
  have htm : Measurable tail := Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  have h0m : Measurable fun z : ℕ → X => z 0 := measurable_pi_apply 0
  have hprod : ν.map (fun z => (z 0, tail z)) = (ν.map fun z => z 0).prod (ν.map tail) :=
    map_head_tail hind
  -- the good set on the split space
  let E : ℕ → Set (X × (ℕ → X)) := fun n => {p | (p.1, p.2 (j p.1 n - 1)) ∈ A n}
  have hEm : ∀ n, MeasurableSet (E n) := by
    intro n
    have e : E n = ⋃ k : ℕ, ({p : X × (ℕ → X) | j p.1 n = k} ∩ {p | (p.1, p.2 (k - 1)) ∈ A n}) := by
      ext p
      simp only [E, mem_setOf_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        exact ⟨_, rfl, h⟩
      · rintro ⟨k, hk, h⟩
        rw [hk]
        exact h
    rw [e]
    exact MeasurableSet.iUnion fun k =>
      (((hjm n).comp measurable_fst) (measurableSet_singleton k)).inter
        ((measurable_fst.prodMk ((measurable_pi_apply (k - 1)).comp measurable_snd)) (hA n))
  have hGm : MeasurableSet (limsup E atTop) := MeasurableSet.measurableSet_limsup hEm
  have hpre : {z : ℕ → X | ∃ᶠ n in atTop, (z 0, z (j (z 0) n)) ∈ A n} =
      (fun z => (z 0, tail z)) ⁻¹' limsup E atTop := by
    ext z
    have e : ∀ n, z (j (z 0) n - 1 + 1) = z (j (z 0) n) := fun n => by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hj0 _ n))]
    simp only [mem_setOf_eq, mem_preimage, Filter.mem_limsup_iff_frequently_mem, E, tail, e]
  -- each fibre has full measure
  have hfib : ∀ r, (ν.map tail) (Prod.mk r ⁻¹' limsup E atTop) = 1 := by
    intro r
    have hset : Prod.mk r ⁻¹' limsup E atTop =
        limsup (fun n => (fun t : ℕ → X => t (j r n - 1)) ⁻¹' (Prod.mk r ⁻¹' A n)) atTop := by
      ext t
      simp only [mem_preimage, Filter.mem_limsup_iff_frequently_mem, E, mem_setOf_eq]
    have hinj : Function.Injective fun n => j r n - 1 := fun a b hab => by
      have h1 := hj0 r a
      have h2 := hj0 r b
      have hab' : j r a - 1 = j r b - 1 := hab
      exact hjinj r (by omega)
    haveI : IsProbabilityMeasure (ν.map tail) := inferInstance
    rw [hset]
    refine measure_limsup_coord_eq_one' (iIndepFun_coord_map htm (hind.precomp Nat.succ_injective))
      hinj (fun n => measurable_prodMk_left (hA n)) ?_
    have e : ∀ n, (ν.map tail) ((fun t : ℕ → X => t (j r n - 1)) ⁻¹' (Prod.mk r ⁻¹' A n)) =
        ν {z | (r, z (j r n)) ∈ A n} := fun n => by
      rw [Measure.map_apply htm (measurable_pi_apply (j r n - 1) (measurable_prodMk_left (hA n)))]
      congr 1
      ext z
      simp only [mem_setOf_eq, mem_preimage, tail]
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hj0 r n))]
    rw [tsum_congr e]
    exact hsum r
  -- assemble
  have hmeas : MeasurableSet {z : ℕ → X | ∃ᶠ n in atTop, (z 0, z (j (z 0) n)) ∈ A n} := by
    rw [hpre]
    exact (h0m.prodMk htm) hGm
  rw [ae_iff_measure_eq hmeas.nullMeasurableSet, hpre,
    ← Measure.map_apply (h0m.prodMk htm) hGm, hprod, Measure.prod_apply hGm]
  simp only [hfib, lintegral_const, one_mul, Measure.map_apply h0m MeasurableSet.univ,
    preimage_univ]

/-- `ShrinkingTrials` with "every neighbourhood" replaced by the balls of radius 1/(j+1). -/
def BallTrials (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ j : ℕ, ∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
        (a x 0).pos (s x) ≠ z 0 →
        Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
        (a x 0).approaching (s x) e (z ∘ i x) →
        ∃ᶠ n in atTop, (a x 0).trial (a x (i x n)) k e (T x)
          (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1)))

/-- The sequence test reduces to countably many balls. -/
theorem shrinkingTrials_of_ballTrials {k : ℝ} (hB : BallTrials k) : ShrinkingTrials k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec
  have H := fun j : ℕ => hB b P z θ h γ hfam T s i e hind hrec j
  filter_upwards [ae_all_iff.2 H] with x hx h1 h2 h3 h4 h5 h6
  exact forall_nhds_frequently (Q := fun W n => (a x 0).trial (a x (i x n)) k e (T x) W)
    (fun _ _ _ hW => trial_mono hW) fun j => hx j h1 h2 h3 h4 h5 h6

/-- **The sequence test under `IndependentOver`.** Conditionally on the field `F`, the rays are
independent (`IndependentOver`). Suppose that in almost every field fibre each good receiver `r` has a
divergent sum of conditional trial probabilities (second Borel–Cantelli lemma). Then almost surely a good receiver sees infinitely many
successful trials. The kernel statement is lifted with `N1_1.ae_of_given`. The joint measurability of
the event (`hE`) is interface S-c. -/
theorem ae_frequently_of_independentOver {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : G → Measure (ℕ → Y)} (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    (j : G → Y → ℕ → ℕ) (hjm : ∀ g n, Measurable fun r => j g r n) (hj0 : ∀ g r n, j g r n ≠ 0)
    (hjinj : ∀ g r, Function.Injective (j g r)) (Good : G → Set Y)
    (hGood : ∀ g, MeasurableSet (Good g)) (A : G → ℕ → Set (Y × Y))
    (hA : ∀ g n, MeasurableSet (A g n))
    (hE : MeasurableSet {p : G × (ℕ → Y) | p.2 0 ∈ Good p.1 →
      ∃ᶠ n in atTop, (p.2 0, p.2 (j p.1 (p.2 0) n)) ∈ A p.1 n})
    (hc : ∀ᵐ g ∂P.map F, ∀ r ∈ Good g, ∑' n, K g {z | (r, z (j g r n)) ∈ A g n} = ∞) :
    ∀ᵐ ω ∂P, Γ ω 0 ∈ Good (F ω) →
      ∃ᶠ n in atTop, (Γ ω 0, Γ ω (j (F ω) (Γ ω 0) n)) ∈ A (F ω) n := by
  have h := N1_1.ae_of_given hG hE ?_
  · exact h
  filter_upwards [hind, hG.2.2.2.1, hc] with g hg hgp hgc
  haveI := hgp
  classical
  let A' : ℕ → Set (Y × Y) := fun n => A g n ∪ {p | p.1 ∉ Good g}
  have hA' : ∀ n, MeasurableSet (A' n) := fun n =>
    (hA g n).union (measurable_fst (hGood g).compl)
  have hsum : ∀ r, ∑' n, K g {z | (r, z (j g r n)) ∈ A' n} = ∞ := fun r => by
    by_cases hr : r ∈ Good g
    · refine top_unique ((hgc r hr).symm.le.trans (ENNReal.tsum_le_tsum fun n => ?_))
      exact measure_mono fun z hz => Or.inl hz
    · have e : ∀ n, K g {z | (r, z (j g r n)) ∈ A' n} = 1 := fun n => by
        have e' : {z : ℕ → Y | (r, z (j g r n)) ∈ A' n} = univ := by
          ext z
          simp only [mem_setOf_eq, mem_univ, iff_true]
          show (r, z (j g r n)) ∈ A g n ∪ {p : Y × Y | p.1 ∉ Good g}
          exact Or.inr hr
        rw [e', measure_univ]
      rw [tsum_congr e]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hfib := ae_frequently_fibre hg (hjm g) (hj0 g) (hjinj g) hA' hsum
  filter_upwards [hfib] with z hz
  show z 0 ∈ Good g → ∃ᶠ n in atTop, (z 0, z (j g (z 0) n)) ∈ A g n
  intro hz0
  refine hz.mono fun n hn => ?_
  rcases hn with hn | hn
  · exact hn
  · exact absurd hz0 hn

/-- **Fibre identity.** Under independent coordinates, the head-conditional probability of a tail
event, integrated over a head event `T`, is the joint probability. -/
theorem lintegral_head_trial {X : Type} [MeasurableSpace X] {ν : Measure (ℕ → X)}
    [IsProbabilityMeasure ν] (hind : iIndepFun (fun i (z : ℕ → X) => z i) ν) {T : Set X}
    (hT : MeasurableSet T) {E : Set (X × (ℕ → X))} (hE : MeasurableSet E) :
    ∫⁻ z, T.indicator 1 (z 0) * ν {w | (z 0, fun n => w (n + 1)) ∈ E} ∂ν =
      ν {z | z 0 ∈ T ∧ (z 0, fun n => z (n + 1)) ∈ E} := by
  have htm : Measurable fun (z : ℕ → X) (n : ℕ) => z (n + 1) :=
    Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  have h0m : Measurable fun z : ℕ → X => z 0 := measurable_pi_apply 0
  have hprod := map_head_tail hind
  have hfib : ∀ r, ν {w | (r, fun n => w (n + 1)) ∈ E} =
      (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) (Prod.mk r ⁻¹' E) := fun r =>
    (Measure.map_apply (μ := ν) htm (measurable_prodMk_left hE)).symm
  have hf : Measurable fun r => T.indicator 1 r *
      (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) (Prod.mk r ⁻¹' E) :=
    (measurable_one.indicator hT).mul (measurable_measure_prodMk_left hE)
  have hS : MeasurableSet {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E} := (measurable_fst hT).inter hE
  calc ∫⁻ z, T.indicator 1 (z 0) * ν {w | (z 0, fun n => w (n + 1)) ∈ E} ∂ν
      = ∫⁻ z, (fun r => T.indicator 1 r *
          (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) (Prod.mk r ⁻¹' E)) (z 0) ∂ν :=
        lintegral_congr fun z => by rw [hfib (z 0)]
    _ = ∫⁻ r, T.indicator 1 r *
          (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)) (Prod.mk r ⁻¹' E) ∂(ν.map fun z => z 0) :=
        (lintegral_map hf h0m).symm
    _ = ∫⁻ r, (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1))
          (Prod.mk r ⁻¹' {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E}) ∂(ν.map fun z => z 0) :=
        lintegral_congr fun r => by
          by_cases hr : r ∈ T
          · rw [indicator_of_mem hr, Pi.one_apply, one_mul]
            congr 1
            ext t
            simp only [mem_preimage, mem_setOf_eq, hr, true_and]
          · rw [indicator_of_notMem hr, zero_mul]
            have e : Prod.mk r ⁻¹' {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E} = ∅ := by
              ext t
              simp only [mem_preimage, mem_setOf_eq, hr, false_and, mem_empty_iff_false]
            rw [e, measure_empty]
    _ = ((ν.map fun z => z 0).prod (ν.map fun (z : ℕ → X) (n : ℕ) => z (n + 1)))
          {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E} := (Measure.prod_apply hS).symm
    _ = (ν.map fun z => (z 0, fun n => z (n + 1))) {p : X × (ℕ → X) | p.1 ∈ T ∧ p ∈ E} := by
        rw [hprod]
    _ = ν {z | z 0 ∈ T ∧ (z 0, fun n => z (n + 1)) ∈ E} :=
        Measure.map_apply (h0m.prodMk htm) hS

/-- **(L1′) as an event statement.** Let the rays `Γ` be given the field `F` by `K`, with independent
coordinates. For a test set `T` of (field, receiver) and a trial event `E` of (receiver, other rays),
the conditional trial probability integrated over `{(F, Γ 0) ∈ T}` is the joint probability. So the
late-trial lower bound of `ae_tsum_eq_top_of_lower`, for finite-information events of (field,
receiver), is the plain statement `P(S ∩ trial) ≥ c P(S)`. -/
theorem setLIntegral_trial_eq {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : G → Measure (ℕ → Y)} (hF : AEMeasurable F P) (hΓ : AEMeasurable Γ P)
    (hG : Given P F Γ K) (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {T : Set (G × Y)} (hT : MeasurableSet T) {E : Set (Y × (ℕ → Y))} (hE : MeasurableSet E) :
    ∫⁻ ω in {ω | (F ω, Γ ω 0) ∈ T}, K (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E} ∂P =
      P {ω | (F ω, Γ ω 0) ∈ T ∧ (Γ ω 0, fun n => Γ ω (n + 1)) ∈ E} := by
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  haveI := hκ
  have h0 : Measurable fun z : ℕ → Y => z 0 := measurable_pi_apply 0
  have htm : Measurable fun (z : ℕ → Y) (n : ℕ) => z (n + 1) :=
    Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  have hFΓ : AEMeasurable (fun ω => (F ω, Γ ω)) P := hF.prodMk hΓ
  have hTq : MeasurableSet {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T} :=
    (measurable_fst.prodMk (h0.comp measurable_snd)) hT
  have hEq : MeasurableSet {q : G × (ℕ → Y) | (q.2 0, fun n => q.2 (n + 1)) ∈ E} :=
    ((h0.comp measurable_snd).prodMk (htm.comp measurable_snd)) hE
  have hS2 : MeasurableSet {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T ∧
      (q.2 0, fun n => q.2 (n + 1)) ∈ E} := hTq.inter hEq
  let κ' : Kernel (G × Y) (ℕ → Y) := κ.comap Prod.fst measurable_fst
  have hκ'm : Measurable fun a : G × Y => κ' a
      (Prod.mk a ⁻¹' {p : (G × Y) × (ℕ → Y) | (p.1.2, fun n => p.2 (n + 1)) ∈ E}) :=
    Kernel.measurable_kernel_prodMk_left
      (((measurable_snd.comp measurable_fst).prodMk (htm.comp measurable_snd)) hE)
  let Φ : G × (ℕ → Y) → ℝ≥0∞ := fun q =>
    {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T}.indicator 1 q *
      κ q.1 {w | (q.2 0, fun n => w (n + 1)) ∈ E}
  have hΦ : Measurable Φ :=
    (measurable_one.indicator hTq).mul (hκ'm.comp (measurable_fst.prodMk (h0.comp measurable_snd)))
  have hS : NullMeasurableSet {ω | (F ω, Γ ω 0) ∈ T} P :=
    (hF.prodMk ((measurable_pi_apply 0).comp_aemeasurable hΓ)).nullMeasurableSet_preimage hT
  have hae : ∀ᵐ ω ∂P, κ (F ω) = K (F ω) := ae_of_ae_map hF hκK
  calc ∫⁻ ω in {ω | (F ω, Γ ω 0) ∈ T}, K (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E} ∂P
      = ∫⁻ ω, Φ (F ω, Γ ω) ∂P := by
        rw [← lintegral_indicator₀ hS]
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with ω hω
        by_cases hω' : (F ω, Γ ω 0) ∈ T
        · rw [indicator_of_mem (show ω ∈ {ω | (F ω, Γ ω 0) ∈ T} from hω')]
          show K (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E} =
            {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T}.indicator 1 (F ω, Γ ω) *
              κ (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E}
          rw [indicator_of_mem (show (F ω, Γ ω) ∈ {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T} from hω'),
            Pi.one_apply, one_mul, hω]
        · rw [indicator_of_notMem (show ω ∉ {ω | (F ω, Γ ω 0) ∈ T} from hω')]
          show (0 : ℝ≥0∞) =
            {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T}.indicator 1 (F ω, Γ ω) *
              κ (F ω) {w | (Γ ω 0, fun n => w (n + 1)) ∈ E}
          rw [indicator_of_notMem
            (show (F ω, Γ ω) ∉ {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T} from hω'), zero_mul]
    _ = ∫⁻ q, Φ q ∂(P.map fun ω => (F ω, Γ ω)) := (lintegral_map' hΦ.aemeasurable hFΓ).symm
    _ = ∫⁻ g, ∫⁻ z, Φ (g, z) ∂κ g ∂(P.map F) := by rw [hlaw, Measure.lintegral_compProd hΦ]
    _ = ∫⁻ g, κ g {z | (g, z 0) ∈ T ∧ (z 0, fun n => z (n + 1)) ∈ E} ∂(P.map F) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hind, hκK] with g hg hgK
        rw [← hgK] at hg
        exact lintegral_head_trial hg (measurable_prodMk_left hT) hE
    _ = ((P.map F) ⊗ₘ κ) {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T ∧
          (q.2 0, fun n => q.2 (n + 1)) ∈ E} := (Measure.compProd_apply hS2).symm
    _ = (P.map fun ω => (F ω, Γ ω)) {q : G × (ℕ → Y) | (q.1, q.2 0) ∈ T ∧
          (q.2 0, fun n => q.2 (n + 1)) ∈ E} := by rw [hlaw]
    _ = P {ω | (F ω, Γ ω 0) ∈ T ∧ (Γ ω 0, fun n => Γ ω (n + 1)) ∈ E} :=
        Measure.map_apply_of_aemeasurable hFΓ hS2

/-- **The per-ball sequence interface (S-b, S-c, S-d).** For each ball radius `1/(j+1)`, the
following data are given:
- a selection `jf` of the trial labels as a measurable function of the receiver ray (S-d);
- measurable trial events `A n` on (receiver, trial ray) (S-c);
- one conditional law `K` of the rays given the field, with independent coordinates (for instance
  the kernel of `IndependentOver` in `OrdinaryFamily`), and for each field `g` a measurable set
  `Good g` of receivers on which the `K g`-probabilities of the trial events have a divergent sum
  (S-b). Naming the kernel avoids a uniqueness argument for conditional laws on the
  non-standard-Borel space `ℕ → Ray`;
- a link: on the hypotheses of the sequence test, almost surely the receiver is good for the field
  (the paper's `E p_n ≥ c` plus the 0–1 law over compact smooth energy coordinates), and membership
  in `A n` is a successful trial with label `i x n`.
Rays may be determined by the field, so the conditional kernel may be a Dirac mass. A uniform
conditional lower bound would then be false; the divergent-sum form is the correct interface. -/
def TrialBound (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ j : ℕ, ∃ (K : Fld b.U → Measure (ℕ → Ray)) (jf : Ray → ℕ → ℕ) (Good : Fld b.U → Set Ray)
        (A : ℕ → Set (Ray × Ray)),
        Given P h γ K ∧ (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ g, MeasurableSet (Good g)) ∧
        (∀ n, MeasurableSet (A n)) ∧
        MeasurableSet {p : Fld b.U × (ℕ → Ray) | p.2 0 ∈ Good p.1 →
          ∃ᶠ n in atTop, (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n} ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          γ x 0 ∈ Good (h x) ∧ ∀ n, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
            (a x 0).trial (a x (i x n)) k e (T x)
              (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1)))) ∧
        ∀ᵐ g ∂P.map h, ∀ r ∈ Good g, ∑' n, K g {w | (r, w (jf r n)) ∈ A n} = ∞

/-- **The sequence test from the per-ball interface.** Conditional independence of the rays given
the field (part of `OrdinaryFamily`) and the fibre Borel–Cantelli lemma turn the divergent sum of
conditional success probabilities into infinitely many successful trials. -/
theorem ballTrials_of_trialBound {k : ℝ} (hB : TrialBound k) : BallTrials k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, Good, A, hG, hindep, hjm, hj0, hjinj, hGood, hA, hE, hlink, hc⟩ :=
    hB b P z θ h γ hfam T s i e hind hrec j
  rcases isEmpty_or_nonempty Ω with hΩ | hΩne
  · exact Eventually.of_forall fun x => isEmptyElim x
  obtain ⟨x₀⟩ := hΩne
  haveI : Nonempty Ray := ⟨γ x₀ 0⟩
  haveI : IsProbabilityMeasure P := hfam.2.2.1
  have H := ae_frequently_of_independentOver hG hindep (fun _ => jf) (fun _ => hjm) (fun _ => hj0)
    (fun _ => hjinj) Good hGood (fun _ => A) (fun _ => hA) hE hc
  filter_upwards [H, hlink] with x hx hl h1 h2 h3 h4 h5 h6
  obtain ⟨hgood, hsel⟩ := hl h1 h2 h3 h4 h5 h6
  exact (hx hgood).mono fun n hn => hsel n hn

theorem shrinkingTrials_of_trialBound {k : ℝ} (hB : TrialBound k) : ShrinkingTrials k :=
  shrinkingTrials_of_ballTrials (ballTrials_of_trialBound hB)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Decoder =====
section

/-! Node 27.1 (board draft, igc-c2), interface I-d, route (a) of the lead's 07:24Z decision: a decoder
of the chordal model path from the field that is jointly Borel in (word, field).
1. `pairedKernel q`: a Markov kernel `Word → Curve × HField` equal to `paired q w` on ordered words,
   built from `N2_3KK.exists_coupled_kernel` and `N4_6.rawPair` by the pattern of
   `N5_3.orderedWordKernel`.
2. Swap to (field, curve) and disintegrate with Mathlib's `Kernel.condKernel`, parametrized by
   (word, field). `Curve` is standard Borel (CurveBorel); `HField` is standard Borel (LQGMetric).
3. Measurable inverse of `dirac`: `G (w, f) = g (∫ e dη(w, f))`, where `e = embeddingReal Curve` and `g`
   is a measurable left inverse of `e`.
4. For an ordered word the model path is a function of the field (`N5_4.fieldGraph_graphPath`), so the
   swapped law is `field ⊗ₘ deterministic graphPath`. Uniqueness of conditional kernels
   (`eq_condKernel_of_measure_eq_compProd`) gives `η (w, f) = dirac (graphPath q w f)` for a.e. `f`,
   hence `G (w, ·) = graphPath q w` a.e. and `FieldGraph q w (G (w, ·))`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The paired model law as a Markov kernel in the word. -/
def pairedKernel (q : ℝ) : Kernel Word (Curve × HField) := by
  let L := N2_3KK.exists_coupled_kernel.choose
  have hL : Measurable L := N2_3KK.exists_coupled_kernel.choose_spec.1
  have hLq : Measurable fun w : Word => L (q, w) := hL.comp (measurable_const.prodMk measurable_id)
  let R (w : Word) : Measure (Curve × HField) :=
    if L (q, w) univ = 1 then (L (q, w)).map N4_6.rawPair
    else Measure.dirac ((default : Curve), (0 : HField))
  have hR : Measurable R := Measurable.ite
    (measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hLq) measurable_const)
    ((Measure.measurable_map _ N4_6.measurable_rawPair).comp hLq) measurable_const
  exact ⟨R, hR⟩

instance pairedKernel_markov (q : ℝ) : IsMarkovKernel (pairedKernel q) := by
  constructor
  intro w
  change IsProbabilityMeasure (if N2_3KK.exists_coupled_kernel.choose (q, w) univ = 1 then
      (N2_3KK.exists_coupled_kernel.choose (q, w)).map N4_6.rawPair
      else Measure.dirac ((default : Curve), (0 : HField)))
  split_ifs with h
  · haveI : IsProbabilityMeasure (N2_3KK.exists_coupled_kernel.choose (q, w)) := ⟨h⟩
    exact inferInstance
  · infer_instance

theorem pairedKernel_spec {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) :
    pairedKernel q w = paired q w := by
  have h := N2_3KK.exists_coupled_kernel.choose_spec.2 q w hq hw
  haveI := N2_3KK.isProbabilityMeasure_coupled hq hw
  have h1 : N2_3KK.exists_coupled_kernel.choose (q, w) univ = 1 := by
    rw [h]
    exact measure_univ
  change (if N2_3KK.exists_coupled_kernel.choose (q, w) univ = 1 then
      (N2_3KK.exists_coupled_kernel.choose (q, w)).map N4_6.rawPair
      else Measure.dirac ((default : Curve), (0 : HField))) = _
  rw [if_pos h1, h, N4_6.paired_eq_map_raw hq hw]

/-- **Jointly Borel graph decoder for a kernel of graphs.** Let `κ` be a finite kernel from a
parameter space `W` to pairs (observation, output) in standard Borel spaces. One Borel map
`G : W × F → C` then agrees, for every parameter `w` at which the output is an a.s. Borel function
`Gw` of the observation, with `Gw` almost surely in the observation. The proof disintegrates `κ`
(`Kernel.condKernel`) and inverts `dirac` measurably. This is the reusable core of I-d. Applied to the
cap-local kernel `(word, chart data) ↦ law of (local field, segment)`, it gives the cap step decoders. -/
theorem exists_measurable_graph {W F C : Type} [MeasurableSpace W] [MeasurableSpace F]
    [StandardBorelSpace F] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (κ : Kernel W (F × C)) [IsFiniteKernel κ] :
    ∃ G : W × F → C, Measurable G ∧ ∀ (w : W) (Gw : F → C), Measurable Gw →
      (∀ᵐ p ∂κ w, Gw p.1 = p.2) → ∀ᵐ f ∂(κ w).fst, G (w, f) = Gw f := by
  let η : Kernel (W × F) C := κ.condKernel
  let e : C → ℝ := embeddingReal C
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal C
  obtain ⟨g, hgm, hge⟩ :=
    he.exists_measurable_extend (g := id) measurable_id fun _ => (inferInstance : Nonempty C)
  have hint : Measurable fun p : W × F => ∫ c, e c ∂η p :=
    (he.measurable.stronglyMeasurable.integral_kernel (κ := η)).measurable
  refine ⟨fun p => g (∫ c, e c ∂η p), hgm.comp hint, fun w Gw hGw hgraph => ?_⟩
  -- the law at `w` is the observation law composed with the deterministic graph
  have h1 : κ w = (κ w).fst ⊗ₘ Kernel.deterministic Gw hGw := by
    rw [Measure.compProd_deterministic hGw, Measure.fst, Measure.map_map
      (measurable_id'.prodMk hGw) measurable_fst]
    conv_lhs => rw [← Measure.map_id (μ := κ w)]
    refine Measure.map_congr ?_
    filter_upwards [hgraph] with p hp
    show p = (p.1, Gw p.1)
    exact Prod.ext rfl hp.symm
  -- the conditional kernel at the parameter `w`
  have h2 : κ w = (κ w).fst ⊗ₘ η.sectR w := by
    have hd := Kernel.disintegrate κ κ.condKernel
    calc κ w = (κ.fst ⊗ₖ κ.condKernel) w := by rw [hd]
      _ = (κ.fst w) ⊗ₘ η.sectR w := Kernel.compProd_apply_eq_compProd_sectR _ _ w
      _ = (κ w).fst ⊗ₘ η.sectR w := congrArg (fun μ => μ ⊗ₘ η.sectR w) (Kernel.fst_apply κ w)
  have hA := eq_condKernel_of_measure_eq_compProd _ h1
  have hB := eq_condKernel_of_measure_eq_compProd _ h2
  filter_upwards [hA, hB] with f hfA hfB
  have hη : η (w, f) = Measure.dirac (Gw f) := by
    rw [show η (w, f) = η.sectR w f from rfl, hfB, ← hfA, Kernel.deterministic_apply]
  show g (∫ c, e c ∂η (w, f)) = Gw f
  rw [hη, integral_dirac' _ _ he.measurable.stronglyMeasurable]
  exact congrFun hge (Gw f)

/-- **Jointly Borel model decoder.** One Borel map of (word, field) reads the chordal model path off
the field for every ordered word. -/
theorem exists_measurable_fieldGraph {q : ℝ} (hq : 0 < q) :
    ∃ G : Word × HField → Curve, Measurable G ∧
      ∀ w : Word, w.ordered → FieldGraph q w (fun f => G (w, f)) := by
  let κ : Kernel Word (HField × Curve) := (pairedKernel q).map Prod.swap
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_swap
  obtain ⟨G, hG, hspec⟩ := exists_measurable_graph κ
  refine ⟨G, hG, fun w hw => ⟨hG.comp measurable_prodMk_left, ?_⟩⟩
  obtain ⟨hGwm, hGwa⟩ := N5_4.fieldGraph_graphPath hq hw
  have hκw : κ w = (paired q w).map Prod.swap := by
    show ((pairedKernel q).map Prod.swap) w = _
    rw [Kernel.map_apply _ measurable_swap, pairedKernel_spec hq hw]
  have hgr : ∀ᵐ p ∂κ w, graphPath q w p.1 = p.2 := by
    rw [hκw]
    exact (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun (hGwm.comp measurable_fst) measurable_snd :
        MeasurableSet {x : HField × Curve | graphPath q w x.1 = x.2})).2 hGwa
  have hfst : (κ w).fst = (paired q w).map Prod.snd := by
    rw [hκw, Measure.fst]
    exact Measure.map_map measurable_fst measurable_swap
  have hC := hspec w (graphPath q w) hGwm hgr
  rw [hfst] at hC
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hC, hGwa] with p hp hp'
  exact hp.trans hp'

/-- Two field-graph decoders of the same ordered model agree for almost every field. -/
theorem fieldGraph_ae_eq {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.ordered) {G G' : HField → Curve}
    (h : FieldGraph q w G) (h' : FieldGraph q w G') : ∀ᵐ f ∂w.field q, G f = G' f := by
  rw [← N4_1.paired_snd' hq hw, ae_map_iff measurable_snd.aemeasurable
    (measurableSet_eq_fun h.1 h'.1)]
  filter_upwards [h.2, h'.2] with p hp hp'
  exact hp.trans hp'.symm

/-- **I-d, the per-word agreement.** The jointly Borel decoder agrees, field-almost surely, with any
fixed-word decoder, for instance the existential decoder of `InteriorTests` / `Launch41` once it is
read as a field graph of the cap model. So it may replace that decoder in every per-slice statement. -/
theorem exists_measurable_decoder {q : ℝ} (hq : 0 < q) :
    ∃ G : Word × HField → Curve, Measurable G ∧ ∀ w : Word, w.ordered →
      FieldGraph q w (fun f => G (w, f)) ∧
      ∀ G₀ : HField → Curve, FieldGraph q w G₀ → ∀ᵐ f ∂w.field q, G (w, f) = G₀ f := by
  obtain ⟨G, hG, hgraph⟩ := exists_measurable_fieldGraph hq
  exact ⟨G, hG, fun w hw => ⟨hgraph w hw, fun G₀ h0 => fieldGraph_ae_eq hq hw (hgraph w hw) h0⟩⟩

section Restart

open InteractingSLE IGBlueprint.Lib.N2_3KK InteractingSLE.Exist.Staged

/-- **The restarted model path is decoded by the jointly Borel decoder.** At a restart (conditional
law of the lifted future and active field given the stopped σ-algebra equal to the paired law of the
restarted word), the lifted future is almost surely `G (restarted word, active field)`. Here the
decoded set depends on the restarted word. Joint Borel measurability of `G` is what makes this set
measurable, so the parametrized disintegration (`ae_imp_of_ae_condExpKernel_param`) applies. -/
theorem ae_restart_decoded {k : ℝ} (hk : 0 < k) {nL nR : ℕ} {Ω : Type} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : N4_6.Restart k nL nR m P) {G : Word × HField → Curve} (hG : Measurable G)
    (hgraph : ∀ w : Word, w.ordered → FieldGraph k w (fun f => G (w, f))) :
    ∀ᵐ ω ∂P, ω ∈ R.F → (R.u ω).ordered → G (R.u ω, (R.Y ω).2) = (R.Y ω).1 := by
  set d : Ω → WordData nL nR := fun ω => N2_3KK.encN nL nR (R.u ω) with hd
  have hdm : Measurable[m] d := (N2_3KK.measurable_encN nL nR).comp R.mu
  have hdw : ∀ ω, N2_3KK.wordOf (d ω) = R.u ω := fun ω => N4_6.wordOf_encN (R.lenL ω) (R.lenR ω)
  set O : Set (WordData nL nR) := {θ | IsOrderedForceWord θ.1.1 θ.1.2} with hO
  have hOm : MeasurableSet O := Exist.Param12.measurableSet_isOrderedForceWord nL nR
  have hF' : MeasurableSet[m] (R.F ∩ d ⁻¹' O) := R.mF.inter (hdm hOm)
  set A : Set (WordData nL nR × Ω) :=
    {q | G (N2_3KK.wordOf q.1, (R.Y q.2).2) = (R.Y q.2).1} with hA
  have hAm : MeasurableSet A :=
    measurableSet_eq_fun
      (hG.comp ((N4_6.measurable_wordOf.comp measurable_fst).prodMk
        ((measurable_snd.comp R.mY).comp measurable_snd)))
      ((measurable_fst.comp R.mY).comp measurable_snd)
  have h := InteractingSLE.Theorem14.Disintegrate.ae_imp_of_ae_condExpKernel_param
    (P := P) R.le hdm hAm hF' ?_
  · filter_upwards [h] with ω hω hωF hord
    have hmem := hω ⟨hωF, (N4_6.ordered_iff_encN (R.lenL ω) (R.lenR ω)).1 hord⟩
    simp only [hA, mem_setOf_eq, hdw ω] at hmem
    exact hmem
  · filter_upwards [R.law] with ω₀ h₀ hω₀
    have hord : (R.u ω₀).ordered := (N4_6.ordered_iff_encN (R.lenL ω₀) (R.lenR ω₀)).2 hω₀.2
    have hset : MeasurableSet {x : Curve × HField | G (R.u ω₀, x.2) = x.1} :=
      measurableSet_eq_fun (hG.comp (measurable_const.prodMk measurable_snd)) measurable_fst
    have h1 : ∀ᵐ x ∂(condExpKernel P m ω₀).map R.Y, G (R.u ω₀, x.2) = x.1 := by
      rw [h₀ hω₀.1 hord]
      exact (hgraph _ hord).2
    filter_upwards [(ae_map_iff R.mY.aemeasurable hset).1 h1] with ω hω
    show G (N2_3KK.wordOf (d ω₀), (R.Y ω).2) = (R.Y ω).1
    rw [hdw ω₀]
    exact hω

end Restart

/-- **Jointly Borel cap decoder (I-d at a cap).** Fix a nest `N`. Suppose the identity-launch segment
has a word-independent Borel version `S` (a.e. for every ordered word) and the identity-launch local
field is the Borel map `LF`. Then one Borel map `Gc (word, local field)` decodes the actual cap
segment almost surely for every tested opening with an ordered word: `o.tested` gives a decoder `G`
of the actual experiment that also decodes the model, `Gc (o.word, ·) = G` a.e. for the model local
field law, and the actual local field law is absolutely continuous with respect to it. -/
theorem exists_measurable_capDecoder {k : ℝ} (hk : 0 < k) (N : Nest)
    {S : Curve → Curve} (hS : Measurable S) {LF : HField → Fld N.middle.inside}
    (hLF : Measurable LF) {Cl : Word → Prop} (hCl : ∀ w, Cl w → w.ordered)
    (hSeg : ∀ w : Word, Cl w →
      ∀ᵐ x ∂paired k w, S x.1 = (⟨w, id, fun _ => 0⟩ : Launch).segment N x.1)
    (hLoc : ∀ w : Word, (⟨w, id, fun _ => 0⟩ : Launch).localField N k = LF) :
    ∃ Gc : Word × Fld N.middle.inside → Curve, Measurable Gc ∧
      ∀ (o : Opening) (J : Measure (Curve × Fld N.middle.inside)), Cl o.word →
        o.tested N k J → ∀ᵐ x ∂J, Gc (o.word, x.2) = x.1 := by
  let Ψ : Curve × HField → Fld N.middle.inside × Curve := fun x => (LF x.2, S x.1)
  have hΨ : Measurable Ψ := (hLF.comp measurable_snd).prodMk (hS.comp measurable_fst)
  let κ : Kernel Word (Fld N.middle.inside × Curve) := (pairedKernel k).map Ψ
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hΨ
  obtain ⟨Gc, hGc, hspec⟩ := exists_measurable_graph κ
  refine ⟨Gc, hGc, fun o J hcl htest => ?_⟩
  have hord := hCl _ hcl
  obtain ⟨hequiv, G, hGm, hGJ, hGmod, -⟩ := htest
  have hκ : κ o.word = (paired k o.word).map Ψ := by
    show ((pairedKernel k).map Ψ) o.word = _
    rw [Kernel.map_apply _ hΨ, pairedKernel_spec hk hord]
  -- the common decoder reads the Borel segment off the model local field
  have hgr : ∀ᵐ p ∂κ o.word, G p.1 = p.2 := by
    rw [hκ]
    refine (ae_map_iff hΨ.aemeasurable
      (measurableSet_eq_fun (hGm.comp measurable_fst) measurable_snd :
        MeasurableSet {p : Fld N.middle.inside × Curve | G p.1 = p.2})).2 ?_
    filter_upwards [hGmod.1, hSeg o.word hcl] with x hx hs
    show G (LF x.2) = S x.1
    rw [hs, ← hLoc o.word]
    exact hx
  have hfst : (κ o.word).fst = (paired k o.word).map fun x => LF x.2 := by
    rw [hκ, Measure.fst]
    exact Measure.map_map measurable_fst hΨ
  have hC := hspec o.word G hGm hgr
  rw [hfst] at hC
  -- the actual local field law is absolutely continuous with respect to the model one
  have hm2 : Measurable fun x : Curve × HField => (S x.1, LF x.2) :=
    (hS.comp measurable_fst).prodMk (hLF.comp measurable_snd)
  have hexp : o.model.experiment N k = (paired k o.word).map fun x => (S x.1, LF x.2) := by
    refine Measure.map_congr ?_
    filter_upwards [hSeg o.word hcl] with x hs
    show ((⟨o.word, id, fun _ => 0⟩ : Launch).segment N x.1,
      (⟨o.word, id, fun _ => 0⟩ : Launch).localField N k x.2) = (S x.1, LF x.2)
    rw [hs, hLoc o.word]
  have hac : J.map Prod.snd ≪ (paired k o.word).map fun x => LF x.2 := by
    have h1 := hequiv.1.map measurable_snd
    rw [hexp, Measure.map_map measurable_snd hm2] at h1
    exact h1
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (hac.ae_le hC), hGJ] with x hx hx'
  exact hx.trans hx'

/-- **Word-independent Borel segment of identity launches.** For an identity launch the segment map
`c ↦ (c.through E).map g` does not depend on the word. A Borel version is the piecewise map on the
closed set of curves with trace in the image of the closed inner cap, where the curve map is
continuous (`continuousOn_map`). It agrees with the segment almost surely for every valid
identity launch. -/
theorem exists_borel_segment {N : Nest} (hN : N.valid) {w₀ : Word}
    (h₀ : (⟨w₀, id, fun _ => 0⟩ : Launch).valid N) :
    ∃ S : Curve → Curve, Measurable S ∧ ∀ {q : ℝ}, 0 < q → ∀ w : Word,
      (⟨w, id, fun _ => 0⟩ : Launch).valid N →
      ∀ᵐ x ∂paired q w, S x.1 = (⟨w, id, fun _ => 0⟩ : Launch).segment N x.1 := by
  classical
  set A₀ : Launch := ⟨w₀, id, fun _ => 0⟩ with hA₀
  set E : Set Sph := A₀.embed '' N.inner.edge.trace with hE
  set F : Set Sph := A₀.embed '' closure (onSphere N.inner.inside) with hF
  set g : SphereMap := InverseOn A₀.embed (closure (onSphere N.outer.inside)) with hg
  set T : Set Curve := {d | d.trace ⊆ F} with hT
  have hEc : IsClosed E := N4_1.isClosed_E hN h₀
  have hFc : IsCompact F := N4_1.isCompact_F hN h₀
  have hgc : ContinuousOn g F := N4_1.continuousOn_inverseOn hN h₀
  have hTm : MeasurableSet T := (N17_2Chart.isClosed_traceIn hFc.isClosed).measurableSet
  have hpw : Measurable (T.piecewise (fun d : Curve => d.map g) fun _ => default) :=
    (N17_2Chart.continuousOn_map hFc hgc).measurable_piecewise continuousOn_const hTm
  refine ⟨fun c => T.piecewise (fun d : Curve => d.map g) (fun _ => default) (c.through E),
    hpw.comp (N37_3.measurable_through hEc), fun {q} hq w hw => ?_⟩
  filter_upwards [N4_1.ae_paired_geom hq hw.1.1] with x hx
  have hsub : (x.1.through E) ∈ T := N4_1.segment_trace_subset hN hw hx.1 hx.2
  show T.piecewise (fun d : Curve => d.map g) (fun _ => default) (x.1.through E) = _
  rw [Set.piecewise_eq_of_mem _ _ _ hsub]
  try rfl

/-- **I-d at a cap, unconditional form.** With a valid identity launch on the nest, the Borel segment
and the identity local field give a jointly Borel cap decoder for every opening whose identity
launch is valid. -/
theorem exists_measurable_capDecoder_of_valid {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid)
    {w₀ : Word} (h₀ : (⟨w₀, id, fun _ => 0⟩ : Launch).valid N) :
    ∃ Gc : Word × Fld N.middle.inside → Curve, Measurable Gc ∧
      ∀ (o : Opening) (J : Measure (Curve × Fld N.middle.inside)),
        (⟨o.word, id, fun _ => 0⟩ : Launch).valid N →
        o.tested N k J → ∀ᵐ x ∂J, Gc (o.word, x.2) = x.1 := by
  obtain ⟨S, hS, hSeg⟩ := exists_borel_segment hN h₀
  exact exists_measurable_capDecoder hk N hS (N4_1.measurable_localField hN h₀ k)
    (Cl := fun w => (⟨w, id, fun _ => 0⟩ : Launch).valid N) (fun w hw => hw.1.1)
    (fun w hw => hSeg hk w hw) (fun w => rfl)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Levy =====
section

/-! Node 27.1 (board draft, igc-c2), Part B, link step (L2) without a new premise. The paper's 0–1
argument ("the event is independent of each finite list of uniforms and compact smooth energy
coordinates") is used in the quantitative form of Lévy's 0–1 law already proved in Lib
(`N20_1Z.ae_mem_of_lower`). Suppose that, given any event of the finite-information σ-algebra `ℱ n`,
the late trials `m + n` still succeed with conditional mean at least `c`. Then the sum of the success
probabilities diverges almost surely. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The bound of `half_le_measure_tsum_eq_top` only needs to hold for all large `n`, because divergence
of a series is a tail property. -/
theorem half_le_measure_tsum_eq_top_of_eventually {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → Ω → ℝ≥0∞} (hpm : ∀ n, Measurable (p n))
    (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ᶠ n in atTop, c ≤ ∫⁻ ω, p n ω ∂P) :
    c / 2 ≤ P {ω | ∑' n, p n ω = ∞} := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have h := half_le_measure_tsum_eq_top (fun n => hpm (n + N)) (fun n => hp1 (n + N)) hc0
    (fun n => hN (n + N) (Nat.le_add_left N n))
  refine h.trans (measure_mono fun ω hω => ?_)
  have hω' : ∑' n, p (n + N) ω = ∞ := hω
  show ∑' n, p n ω = ∞
  exact top_unique (hω'.symm.le.trans
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective N) (fun m => p m ω)))

/-- **(L2) by Lévy's 0–1 law.** Let `p n ≤ 1` be measurable for the limit σ-algebra of a filtration `ℱ`.
Assume that for every `n` and every `ℱ n`-event `S`, the late trials eventually have mean at least
`c * P S` on `S`; the threshold may depend on `S`. Then almost surely `∑ p n = ∞`.
- `half_le_measure_tsum_eq_top_of_eventually` under the conditional measure `P[|S]` gives
  `P(S ∩ {∑ = ∞}) ≥ (c/2) P S`.
- Lévy's 0–1 law (`N20_1Z.ae_mem_of_lower`) upgrades this to probability one.
This is the quantitative form of the paper's 0–1 step: by Fatou, it follows from the asymptotic
positivity of late trials under any finite-information conditioning. -/
theorem ae_tsum_eq_top_of_lower {Ω : Type} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {p : ℕ → Ω → ℝ≥0∞}
    (hpm : ∀ n, Measurable[⨆ i, ℱ i] (p n)) (hp1 : ∀ n ω, p n ω ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : ∀ n, ∀ S, MeasurableSet[ℱ n] S → ∀ᶠ m in atTop, c * P S ≤ ∫⁻ ω in S, p m ω ∂P) :
    ∀ᵐ ω ∂P, ∑' n, p n ω = ∞ := by
  have hle : (⨆ i, ℱ i) ≤ m0 := iSup_le ℱ.le
  have hpm0 : ∀ n, Measurable (p n) := fun n => (hpm n).mono hle le_rfl
  have hE : MeasurableSet[⨆ i, ℱ i] {ω | ∑' n, p n ω = ∞} := by
    letI : MeasurableSpace Ω := ⨆ i, ℱ i
    exact (Measurable.ennreal_tsum hpm) (measurableSet_singleton ∞)
  have hpos : (0 : ℝ≥0∞) < c / 2 := ENNReal.div_pos hc0 ENNReal.ofNat_ne_top
  refine N20_1Z.ae_mem_of_lower ℱ hE hpos (Eventually.of_forall fun n S hS => ?_)
  have hSm : MeasurableSet S := ℱ.le n S hS
  by_cases hS0 : P S = 0
  · rw [hS0, mul_zero]
    exact zero_le
  haveI : IsProbabilityMeasure (P[|S]) := cond_isProbabilityMeasure hS0
  have hSt : P S ≠ ∞ := measure_ne_top P S
  have hμ : ∀ᶠ m in atTop, c ≤ ∫⁻ ω, p m ω ∂(P[|S]) := (hc n S hS).mono fun m hm => by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    calc c = (P S)⁻¹ * (c * P S) := by
          rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel hS0 hSt, one_mul]
      _ ≤ (P S)⁻¹ * ∫⁻ ω in S, p m ω ∂P := by gcongr
  have h2 : c / 2 ≤ (P[|S]) {ω | ∑' m, p m ω = ∞} :=
    half_le_measure_tsum_eq_top_of_eventually (P := P[|S]) hpm0 hp1 hc0 hμ
  rw [cond_apply hSm] at h2
  calc c / 2 * P S ≤ (P S)⁻¹ * P (S ∩ {ω | ∑' m, p m ω = ∞}) * P S := by gcongr
    _ = P (S ∩ {ω | ∑' m, p m ω = ∞}) := by
      rw [mul_comm ((P S)⁻¹) _, mul_assoc, ENNReal.inv_mul_cancel hS0 hSt, mul_one]

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Record =====
section

/-! Node 27.1 (board draft, igc-c2), Part B, interface S-d: a record stop factors through the receiver.
If `T` is a `RecordStop` for the past `fun x => past (X x)` of a receiver `X`, and each `past · t` is
Borel, then `T = τ ∘ X` almost surely for a Borel `τ`. With `Recovers`, this makes the trial labels a
Borel function of the receiver alone, which is what the fibre Borel–Cantelli lemma needs. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The infimum of the rationals above a real number is that number. -/
theorem iInf_rat_ite_eq (t : ℝ) :
    (⨅ q : ℚ, if t ≤ (q : ℝ) then (((q : ℝ) : EReal)) else ⊤) = ((t : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
    refine (iInf_le _ q).trans ?_
    rw [if_pos (EReal.coe_lt_coe_iff.1 hq1).le]
    exact hq2.le
  · split_ifs with h
    · exact EReal.coe_le_coe_iff.2 h
    · exact le_top

/-- **S-d: a record stop is a Borel function of the receiver.** The past only needs a Borel version
`p'` on a set `S` that contains the receiver almost surely. Ray histories are Borel only on continuous
rays (Lib `measurable_absolute_cont`, through `planeContinuous`). -/
theorem exists_factor_of_recordStop {Ω R H : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace H] {P : Measure Ω} {X : Ω → R} {past : R → ℝ → H} {S : Set R}
    (hS : ∀ᵐ x ∂P, X x ∈ S) {p' : R → ℝ → H} (hp'm : ∀ t, Measurable fun r => p' r t)
    (hp' : ∀ r ∈ S, ∀ t, past r t = p' r t) {T : Ω → ℝ}
    (hT : RecordStop P (fun x => past (X x)) T) :
    ∃ τ : R → ℝ, Measurable τ ∧ ∀ᵐ x ∂P, T x = τ (X x) := by
  choose B hB hBe using fun q : ℚ => hT.2 (q : ℝ)
  choose D hD hDB using fun q : ℚ => MeasurableSpace.measurableSet_comap.1 (hB q)
  let C : ℚ → Set R := fun q => (fun r => p' r (q : ℝ)) ⁻¹' D q
  have hC : ∀ q, MeasurableSet (C q) := fun q => (hp'm (q : ℝ)) (hD q)
  have hae : ∀ᵐ x ∂P, ∀ q : ℚ, (T x ≤ (q : ℝ) ↔ X x ∈ C q) := by
    rw [ae_all_iff]
    intro q
    filter_upwards [hBe q, hS] with x hx hxS
    rw [← hDB q] at hx
    have e : past (X x) (q : ℝ) = p' (X x) (q : ℝ) := hp' (X x) hxS (q : ℝ)
    have hx' : T x ≤ (q : ℝ) ↔ past (X x) (q : ℝ) ∈ D q := hx
    rw [e] at hx'
    exact hx'
  let τE : R → EReal := fun r => ⨅ q : ℚ, if r ∈ C q then (((q : ℝ) : EReal)) else ⊤
  have hτE : Measurable τE :=
    Measurable.iInf fun q => Measurable.ite (hC q) measurable_const measurable_const
  refine ⟨fun r => (τE r).toReal, measurable_ereal_toReal.comp hτE, ?_⟩
  filter_upwards [hae] with x hx
  have e : τE (X x) = ((T x : ℝ) : EReal) := by
    rw [← iInf_rat_ite_eq (T x)]
    refine iInf_congr fun q => ?_
    by_cases h : T x ≤ (q : ℝ)
    · rw [if_pos h, if_pos ((hx q).1 h)]
    · rw [if_neg h, if_neg fun h' => h ((hx q).2 h')]
  show T x = (τE (X x)).toReal
  rw [e, EReal.toReal_coe]

/-- **S-d, the labels factor through the receiver.** Suppose the data `Yv` are recovered from the
marked record `(T, hist (X, T))`, the stop is a measurable function of the receiver
(`exists_factor_of_recordStop`), and the history agrees with a jointly measurable reading on a set
that holds the receiver a.s. Then `Yv` is a measurable function of the receiver, almost surely. -/
theorem exists_factor_of_recovers {Ω R Hs Y : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Hs] [MeasurableSpace Y] {P : Measure Ω} {X : Ω → R} {T : Ω → ℝ}
    {hist : R → ℝ → Hs} {Yv : Ω → Y} (hrec : Recovers P (fun x => (T x, hist (X x) (T x))) Yv)
    {τ : R → ℝ} (hτ : Measurable τ) (hT : ∀ᵐ x ∂P, T x = τ (X x))
    {S : Set R} (hS : ∀ᵐ x ∂P, X x ∈ S) {h' : R × ℝ → Hs} (hh' : Measurable h')
    (hh : ∀ r ∈ S, ∀ t, hist r t = h' (r, t)) :
    ∃ g : R → Y, Measurable g ∧ ∀ᵐ x ∂P, Yv x = g (X x) := by
  obtain ⟨-, f, hf, hfY⟩ := hrec
  refine ⟨fun r => f (τ r, h' (r, τ r)),
    hf.comp (hτ.prodMk (hh'.comp (measurable_id.prodMk hτ))), ?_⟩
  filter_upwards [hfY, hT, hS] with x h1 h2 h3
  rw [← h1, h2, hh _ h3]

/-- Receivers whose recovered labels are nonzero and injective. -/
def labelGood {R : Type} (g : R → ℕ → ℕ) : Set R :=
  {r | (∀ n, g r n ≠ 0) ∧ Function.Injective (g r)}

/-- **S-d labels.** The recovered labels on `labelGood`, and `n ↦ n + 1` elsewhere. These are the
`jf` of `EventLower`: measurable, nonzero, injective. -/
def safeLabels {R : Type} (g : R → ℕ → ℕ) (r : R) (n : ℕ) : ℕ :=
  if r ∈ labelGood g then g r n else n + 1

theorem measurableSet_labelGood {R : Type} [MeasurableSpace R] {g : R → ℕ → ℕ}
    (hg : ∀ n, Measurable fun r => g r n) : MeasurableSet (labelGood g) := by
  have heq : ∀ a b, MeasurableSet {r | g r a = g r b} := fun a b => by
    have e : {r | g r a = g r b} = ⋃ k : ℕ, ({r | g r a = k} ∩ {r | g r b = k}) := by
      ext r
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨k, h1, h2⟩ => h1.trans h2.symm⟩
    rw [e]
    exact MeasurableSet.iUnion fun k =>
      ((hg a) (measurableSet_singleton k)).inter ((hg b) (measurableSet_singleton k))
  have e : labelGood g = (⋂ n, {r | g r n = 0}ᶜ) ∩ ⋂ a, ⋂ b, ({r | g r a = g r b}ᶜ ∪
      {r | a = b}) := by
    ext r
    simp only [labelGood, Function.Injective, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_union]
    constructor
    · rintro ⟨h0, hi⟩
      exact ⟨h0, fun a b => (em (g r a = g r b)).elim (fun h => Or.inr (hi h)) Or.inl⟩
    · rintro ⟨h0, hi⟩
      exact ⟨h0, fun a b hab => (hi a b).resolve_left (not_not.2 hab)⟩
  rw [e]
  exact (MeasurableSet.iInter fun n => ((hg n) (measurableSet_singleton 0)).compl).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      (heq a b).compl.union (MeasurableSet.const (a = b)))

theorem measurable_safeLabels {R : Type} [MeasurableSpace R] {g : R → ℕ → ℕ}
    (hg : ∀ n, Measurable fun r => g r n) (n : ℕ) : Measurable fun r => safeLabels g r n := by
  unfold safeLabels
  exact Measurable.ite (p := fun r => r ∈ labelGood g) (measurableSet_labelGood hg) (hg n)
    measurable_const

theorem safeLabels_ne_zero {R : Type} (g : R → ℕ → ℕ) (r : R) (n : ℕ) : safeLabels g r n ≠ 0 := by
  unfold safeLabels
  split_ifs with h
  · exact h.1 n
  · exact Nat.succ_ne_zero n

theorem safeLabels_injective {R : Type} (g : R → ℕ → ℕ) (r : R) :
    Function.Injective (safeLabels g r) := by
  by_cases h : r ∈ labelGood g
  · intro a b hab
    simp only [safeLabels, if_pos h] at hab
    exact h.2 hab
  · intro a b hab
    simp only [safeLabels, if_neg h] at hab
    omega

/-- Under the trial hypotheses (nonzero labels, `z ∘ i` injective), the safe labels are the
recovered ones. -/
theorem safeLabels_eq {R : Type} {g : R → ℕ → ℕ} {r : R} {i : ℕ → ℕ} (hi : g r = i)
    (h0 : ∀ n, i n ≠ 0) {z : ℕ → ℂ} (hz : Function.Injective (z ∘ i)) : safeLabels g r = i := by
  have hgood : r ∈ labelGood g := ⟨fun n => hi ▸ h0 n, hi ▸ hz.of_comp⟩
  funext n
  simp only [safeLabels, if_pos hgood, hi]

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Slice =====
section

/-! Node 27.1 (board draft, igc-c2), interface I-b assembled from Lib. At an exit stop, the conditional
law of the field given the stopped prefix, restricted to the slit window `U \ trace`, is the
zero-boundary GFF there plus a harmonic mean. The pieces:
- `N22_1.greenGiven_condDistrib_full`: the conditional law is a zero-boundary extension plus `M`;
- `N22_1.grounded_represents_harmonic`: the grounded mean represents a harmonic function on the slit;
- `N22_1.ambient_restrict_gffLaw`: restricting gives `gffLaw`.
The hypotheses are those of H22's `ExitPrescription`, plus compactness of the stopped trace and
admissibility of the slit window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- **I-b at an exit stop.** -/
theorem ae_slice_gffLaw {U : Window} (hU : LQGMetric.ZBAdmissible U) {J : Measure (ExitPair U)}
    [IsProbabilityMeasure J] {p : Seed} {m : ℂ → ℝ} (hm : Harmonic (points U) m)
    {τ : PlaneRay → ℝ} {Rd : Type} [MeasurableSpace Rd] {H : ExitPair U → Rd} (hH : Measurable H)
    {M : ExitPair U → Fld U} (hgr : ∀ᵐ x ∂J, x.1.grounded p m (τ x.1) (M x))
    (hGG : GreenGiven J (readSigma J H) Prod.snd M (fun x => points U \ x.1.trace (τ x.1)))
    (hgeo : ∀ᵐ x ∂J, IsCompact (x.1.trace (τ x.1)) ∧ x.1.trace (τ x.1) ⊆ points U ∧
      LQGMetric.ZBAdmissible (win (points U \ x.1.trace (τ x.1)))) :
    ∀ᵐ x ∂J, ∃ g : ℂ → ℝ, Harmonic (points (win (points U \ x.1.trace (τ x.1)))) g ∧
      (condDistrib Prod.snd H J (H x)).map
        (InteractingSLE.GFF.restrictDist (win (points U \ x.1.trace (τ x.1)))) =
        gffLaw (win (points U \ x.1.trace (τ x.1))) g := by
  have hA : ∀ᵐ x ∂J, IsOpen (points U \ x.1.trace (τ x.1)) ∧
      points U \ x.1.trace (τ x.1) ⊆ points U := by
    filter_upwards [hgeo] with x hx
    exact ⟨U.isOpen.sdiff hx.1.isClosed, diff_subset⟩
  have hfull := N22_1.greenGiven_condDistrib_full hU measurable_snd.aemeasurable hH hA hGG
  filter_upwards [hfull, hgr, hgeo, hA] with x hx hxg hxgeo hxA
  obtain ⟨ν, hν, hZ, hcd⟩ := hx
  have hDpts : points (win (points U \ x.1.trace (τ x.1))) = points U \ x.1.trace (τ x.1) :=
    hxA.1.interior_eq
  have hDU : win (points U \ x.1.trace (τ x.1)) ≤ U := by
    intro z hz
    exact hxA.2 (interior_subset hz)
  obtain ⟨g, hg, hrep⟩ :=
    N22_1.grounded_represents_harmonic p (τ x.1) hU hDU hDpts hm hxgeo.1 hxgeo.2.1 hxg
  refine ⟨g, hg, ?_⟩
  haveI := hν
  rw [hcd, Measure.map_map (InteractingSLE.GFF.measurable_restrictDist _)
    (N25_2.measurable_add_fld (M x))]
  exact N22_1.ambient_restrict_gffLaw hDU hxgeo.2.2 hZ hg hrep

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Bridge =====
section

/-! Node 27.1 (board draft, igc-c2): the bridge from the (L1′) event inequality to the
good-receiver clause of `TrialBound`.

Take the kernel `K` of the rays given the field (Markov version, independent coordinates). Put
`Good g := {r | ∑ₙ K g {(r, w (jf r n)) ∈ A n} = ∞}`, so that the divergence clause of `TrialBound`
holds by definition. Then the a.s. clause `γ 0 ∈ Good (field)` follows from:
for a filtration `ℱ` of finite information about (field, receiver), every `S ∈ ℱ n` satisfies
`P(S ∩ trial m) ≥ c P(S)` eventually in `m`.
Proof: `setLIntegral_trial_eq` turns the event inequality into the conditional mean bound, and the
Lévy 0–1 step `ae_tsum_eq_top_of_lower` finishes. The measurability clauses of `TrialBound` for this
`Good` are proved here too. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- Evaluation of a sequence at a measurably chosen index is measurable. -/
theorem measurable_eval_index {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] {j : Z → ℕ}
    (hj : Measurable j) : Measurable fun q : Z × (ℕ → Y) => q.2 (j q.1) := by
  have h : Measurable fun p : ℕ × (ℕ → Y) => p.2 p.1 :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply k
  exact h.comp ((hj.comp measurable_fst).prodMk measurable_snd)

/-- The conditional success probability of trial `n` is jointly measurable in (field, receiver). -/
theorem measurable_trialProb {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y]
    (K : Kernel G (ℕ → Y)) [IsSFiniteKernel K] {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n)) (n : ℕ) :
    Measurable fun q : G × Y => K q.1 {w | (q.2, w (jf q.2 n)) ∈ A n} := by
  have ht : MeasurableSet {p : (G × Y) × (ℕ → Y) | (p.1.2, p.2 (jf p.1.2 n)) ∈ A n} :=
    ((measurable_snd.comp measurable_fst).prodMk
      (measurable_eval_index ((hjf n).comp measurable_snd))) (hA n)
  exact Kernel.measurable_kernel_prodMk_left (κ := K.comap Prod.fst measurable_fst) ht

/-- The canonical good set: receivers along which the conditional trial probabilities diverge. -/
def goodSet {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y] (K : Kernel G (ℕ → Y))
    (jf : Y → ℕ → ℕ) (A : ℕ → Set (Y × Y)) (g : G) : Set Y :=
  {r | ∑' n, K g {w | (r, w (jf r n)) ∈ A n} = ∞}

theorem measurableSet_goodSet {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y]
    (K : Kernel G (ℕ → Y)) [IsSFiniteKernel K] {jf : Y → ℕ → ℕ}
    (hjf : ∀ n, Measurable fun r => jf r n) {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n))
    (g : G) : MeasurableSet (goodSet K jf A g) :=
  (Measurable.ennreal_tsum fun n =>
    (measurable_trialProb K hjf hA n).comp (measurable_prodMk_left (x := g)))
    (measurableSet_singleton ∞)

/-- The joint event of `TrialBound` is measurable for the canonical good set. -/
theorem measurableSet_goodEvent {G Y : Type} [MeasurableSpace G] [MeasurableSpace Y]
    (K : Kernel G (ℕ → Y)) [IsSFiniteKernel K] {jf : Y → ℕ → ℕ}
    (hjf : ∀ n, Measurable fun r => jf r n) {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n)) :
    MeasurableSet {p : G × (ℕ → Y) | p.2 0 ∈ goodSet K jf A p.1 →
      ∃ᶠ n in atTop, (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n} := by
  have h0 : Measurable fun p : G × (ℕ → Y) => p.2 0 := (measurable_pi_apply 0).comp measurable_snd
  have hgood : MeasurableSet {p : G × (ℕ → Y) | p.2 0 ∈ goodSet K jf A p.1} :=
    (Measurable.ennreal_tsum fun n =>
      (measurable_trialProb K hjf hA n).comp (measurable_fst.prodMk h0)) (measurableSet_singleton ∞)
  have hB : ∀ n, MeasurableSet {p : G × (ℕ → Y) | (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n} := fun n =>
    (h0.prodMk ((measurable_eval_index (Z := G × (ℕ → Y)) ((hjf n).comp h0)).comp
      (measurable_id.prodMk measurable_snd))) (hA n)
  have e : {p : G × (ℕ → Y) | p.2 0 ∈ goodSet K jf A p.1 →
      ∃ᶠ n in atTop, (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n} =
      {p : G × (ℕ → Y) | p.2 0 ∈ goodSet K jf A p.1}ᶜ ∪
        limsup (fun n => {p : G × (ℕ → Y) | (p.2 0, p.2 (jf (p.2 0) n)) ∈ A n}) atTop := by
    ext p
    simp only [mem_setOf_eq, mem_union, mem_compl_iff, Filter.mem_limsup_iff_frequently_mem]
    tauto
  rw [e]
  exact hgood.compl.union (MeasurableSet.measurableSet_limsup hB)

/-- Set integral of one conditional trial probability over a finite-information event of
(field, receiver): it is the joint probability of the event and the realized success. -/
theorem setLIntegral_trialProb_eq {Ω G Y : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K] (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n) (hj0 : ∀ r n, jf r n ≠ 0)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n)) {T : Set (G × Y)} (hT : MeasurableSet T)
    (m : ℕ) :
    ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' T, K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} ∂P =
      P ((fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m}) := by
  have hE : MeasurableSet {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m} :=
    (measurable_fst.prodMk (measurable_eval_index
      ((measurable_from_nat (f := fun k : ℕ => k - 1)).comp (hjf m)))) (hA m)
  have h := setLIntegral_trial_eq hG.1 hG.2.1 hG hind hT hE
  have hsub : ∀ r, jf r m - 1 + 1 = jf r m := fun r =>
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (hj0 r m))
  have e1 : ∀ ω, {w : ℕ → Y | (Γ ω 0, fun n => w (n + 1)) ∈
      {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m}} =
      {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} := by
    intro ω
    ext w
    simp only [mem_setOf_eq, hsub]
  have e2 : {ω | (F ω, Γ ω 0) ∈ T ∧ (Γ ω 0, fun n => Γ ω (n + 1)) ∈
      {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m}} =
      (fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m} := by
    ext ω
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, hsub]
  calc ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' T, K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} ∂P
      = ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' T, K (F ω) {w : ℕ → Y | (Γ ω 0, fun n => w (n + 1)) ∈
          {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m}} ∂P :=
        lintegral_congr fun ω => by rw [e1 ω]
    _ = P {ω | (F ω, Γ ω 0) ∈ T ∧ (Γ ω 0, fun n => Γ ω (n + 1)) ∈
          {q : Y × (ℕ → Y) | (q.1, q.2 (jf q.1 m - 1)) ∈ A m}} := h
    _ = P ((fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m}) := by
        rw [e2]

/-- Lower bound of a set integral for the function that is `f` on `H` and `1` off `H`. -/
theorem le_setLIntegral_ite {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H S : Set Ω}
    (hH : MeasurableSet H) (hS : MeasurableSet S) {f : Ω → ℝ≥0∞} {c : ℝ≥0∞}
    (h : c * P (S ∩ H) ≤ ∫⁻ ω in S ∩ H, f ω ∂P) :
    min c 1 * P S ≤ ∫⁻ ω in S, (if ω ∈ H then f ω else 1) ∂P := by
  calc min c 1 * P S = min c 1 * P (S ∩ H) + min c 1 * P (S \ H) := by
        rw [← mul_add, measure_inter_add_sdiff _ hH]
    _ ≤ c * P (S ∩ H) + P (S \ H) :=
        add_le_add (by gcongr; exact min_le_left _ _)
          (mul_le_of_le_one_left zero_le (min_le_right _ _))
    _ ≤ ∫⁻ ω in S ∩ H, f ω ∂P + ∫⁻ ω in S \ H, 1 ∂P := by
        rw [setLIntegral_one]
        gcongr
    _ = ∫⁻ ω in S ∩ H, (if ω ∈ H then f ω else 1) ∂P +
          ∫⁻ ω in S \ H, (if ω ∈ H then f ω else 1) ∂P := by
        congr 1
        · exact setLIntegral_congr_fun (hS.inter hH) fun ω hω => (if_pos hω.2).symm
        · exact setLIntegral_congr_fun (hS.diff hH) fun ω hω => (if_neg hω.2).symm
    _ = ∫⁻ ω in S, (if ω ∈ H then f ω else 1) ∂P := lintegral_inter_add_sdiff _ _ hH

/-- **The bridge.** Let `H0` be a Borel set of receivers whose event is part of the initial
finite information `ℱ 0`. Suppose the (L1′) event inequality holds on `H0`: for every `S ∈ ℱ n`,
eventually in `m`, `c P(S ∩ H0) ≤ P(S ∩ H0 ∩ trial m)`. Then almost surely a receiver in `H0` lies in
the canonical good set. Restricting to `H0` is necessary: off the trial geometry (for example a
receiver that does not approach), successes may have probability zero.
Proof: apply the Lévy step to `p' = p` on `H0` and `1` off `H0`. -/
theorem ae_mem_goodSet {Ω G Y : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} {K : Kernel G (ℕ → Y)} [IsMarkovKernel K] (hG : Given P F Γ K)
    (hind : ∀ᵐ g ∂P.map F, iIndepFun (fun i (z : ℕ → Y) => z i) (K g))
    {jf : Y → ℕ → ℕ} (hjf : ∀ n, Measurable fun r => jf r n) (hj0 : ∀ r n, jf r n ≠ 0)
    {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n)) (ℱ : Filtration ℕ m0)
    (hle : ∀ n, ℱ n ≤ MeasurableSpace.comap (fun ω => (F ω, Γ ω 0)) inferInstance)
    (hpm : ∀ n, Measurable[⨆ i, ℱ i] fun ω => K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) n)) ∈ A n})
    {H0 : Set Y} (hH0m : MeasurableSet H0) (hH0 : MeasurableSet[ℱ 0] {ω | Γ ω 0 ∈ H0})
    {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hL : ∀ n S, MeasurableSet[ℱ n] S → ∀ᶠ m in atTop,
      c * P (S ∩ {ω | Γ ω 0 ∈ H0}) ≤
        P (S ∩ {ω | Γ ω 0 ∈ H0} ∩ {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m})) :
    ∀ᵐ ω ∂P, Γ ω 0 ∈ H0 → Γ ω 0 ∈ goodSet K jf A (F ω) := by
  have hHsup : MeasurableSet[⨆ i, ℱ i] {ω | Γ ω 0 ∈ H0} :=
    le_iSup (fun i => ℱ i) 0 _ hH0
  have hHm : MeasurableSet {ω | Γ ω 0 ∈ H0} := ℱ.le 0 _ hH0
  have hp'm : ∀ m, Measurable[⨆ i, ℱ i] fun ω =>
      if ω ∈ {ω | Γ ω 0 ∈ H0} then K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} else 1 :=
    fun m => Measurable.ite hHsup (hpm m) measurable_const
  have hp'1 : ∀ m ω, (if ω ∈ {ω | Γ ω 0 ∈ H0} then
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} else 1) ≤ 1 := by
    intro m ω
    split_ifs
    · exact prob_le_one
    · exact le_rfl
  have hc'0 : min c 1 ≠ 0 := (lt_min (pos_iff_ne_zero.2 hc0) one_pos).ne'
  have hmain := ae_tsum_eq_top_of_lower ℱ hp'm hp'1 hc'0 fun n S hS => by
    filter_upwards [hL n S hS] with m hm
    have hSm : MeasurableSet S := ℱ.le n S hS
    obtain ⟨T, hT, rfl⟩ := (MeasurableSpace.measurableSet_comap).1 (hle n S hS)
    have hT' : MeasurableSet (T ∩ {q : G × Y | q.2 ∈ H0}) := hT.inter (measurable_snd hH0m)
    have hI := setLIntegral_trialProb_eq hG hind hjf hj0 hA hT' m
    refine le_setLIntegral_ite (P := P) (c := c)
      (f := fun ω => K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m}) hHm hSm ?_
    calc c * P ((fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | Γ ω 0 ∈ H0})
        ≤ P ((fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | Γ ω 0 ∈ H0} ∩
            {ω | (Γ ω 0, Γ ω (jf (Γ ω 0) m)) ∈ A m}) := hm
      _ = ∫⁻ ω in (fun ω => (F ω, Γ ω 0)) ⁻¹' T ∩ {ω | Γ ω 0 ∈ H0},
            K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} ∂P := hI.symm
  filter_upwards [hmain] with ω hω hω0
  have e : ∀ m, (if ω ∈ {ω | Γ ω 0 ∈ H0} then
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} else 1) =
      K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} := fun m => if_pos hω0
  show ∑' m, K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) m)) ∈ A m} = ∞
  rw [← tsum_congr e]
  exact hω

/-- The finite-information filtration generated by an increasing family of readings `W n`. -/
def comapFiltration {Ω β : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace β] (W : ℕ → Ω → β)
    (hW : ∀ n, Measurable (W n))
    (hmono : ∀ n, MeasurableSpace.comap (W n) inferInstance ≤
      MeasurableSpace.comap (W (n + 1)) inferInstance) : Filtration ℕ m0 :=
  ⟨fun n => MeasurableSpace.comap (W n) inferInstance, monotone_nat_of_le_succ hmono,
    fun n => (hW n).comap_le⟩

/-- `hle` of `EventLower`: each reading factors measurably through (field, receiver). -/
theorem comap_le_of_factor {Ω β Z : Type} [MeasurableSpace β] [MeasurableSpace Z] {W : Ω → β}
    {Φ : Ω → Z} {g : Z → β} (hg : Measurable g) (hW : W = g ∘ Φ) :
    MeasurableSpace.comap W inferInstance ≤ MeasurableSpace.comap Φ inferInstance := by
  rw [hW, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hg.comap_le

/-- `hpm` of `EventLower`: if the finite information generates (field, receiver), the trial
probabilities are measurable for the limit σ-algebra. -/
theorem measurable_trialProb_iSup {Ω G Y : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace G]
    [MeasurableSpace Y] (ℱ : Filtration ℕ m0) {F : Ω → G} {Γ : Ω → ℕ → Y}
    (hgen : MeasurableSpace.comap (fun ω => (F ω, Γ ω 0)) inferInstance ≤ ⨆ i, ℱ i)
    (K : Kernel G (ℕ → Y)) [IsSFiniteKernel K] {jf : Y → ℕ → ℕ}
    (hjf : ∀ n, Measurable fun r => jf r n) {A : ℕ → Set (Y × Y)} (hA : ∀ n, MeasurableSet (A n))
    (n : ℕ) : Measurable[⨆ i, ℱ i] fun ω => K (F ω) {w | (Γ ω 0, w (jf (Γ ω 0) n)) ∈ A n} :=
  (measurable_trialProb K hjf hA n).comp (Measurable.of_comap_le hgen)

/-- The kernel input of `EventLower` comes from `IndependentOver` (part of `OrdinaryFamily`):
take a Markov version of its kernel. It agrees a.e., so it is still a Given kernel with independent
coordinates. -/
theorem exists_markov_of_independentOver {Ω G Y : Type} [MeasurableSpace Ω] [MeasurableSpace G]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → G}
    {Γ : Ω → ℕ → Y} (hI : IndependentOver P F Γ) :
    ∃ K : Kernel G (ℕ → Y), IsMarkovKernel K ∧ Given P F Γ K ∧
      ∀ᵐ g ∂P.map F, iIndepFun (fun i (w : ℕ → Y) => w i) (K g) := by
  obtain ⟨K₀, hG, hind⟩ := hI
  obtain ⟨κ, hκ, hκK, -⟩ := N1_1.map_pair_eq_compProd hG
  refine ⟨κ, hκ, N20_0.given_kernel_congr hG (hκK.mono fun g hg => hg.symm), ?_⟩
  filter_upwards [hind, hκK] with g hg hgK
  rw [hgK]
  exact hg

/-- **The per-ball interface reduced to (L1′).** Compared with `TrialBound`:
- the good set is the canonical `goodSet` and is no longer data;
- the divergence and measurability clauses are gone;
- the a.s. good-receiver clause is replaced by the event inequality (L1′) on a filtration `ℱ` of
  finite information about (field, receiver), restricted to a Borel set `H0` of good-geometry
  receivers that contains the receiver a.s. under the trial hypotheses.
What remains: the success sub-events `A n` (S-c), the labels `jf` (S-d), `H0` and (L1′). -/
def EventLower (k : ℝ) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray),
    OrdinaryFamily b k P z (fun _ => θ) h γ →
    ∀ (T s : Ω → ℝ) (i : Ω → ℕ → ℕ) (e : Side),
      let V := around b.U (z 0)
      let X := fun x => γ x 0
      let a := fun x j => Passage.ray b.U (z j) (γ x j) k θ
      Ray.individual V P X T →
      Recovers P (Ray.markedRecord V X T) (fun x => (s x,i x)) →
      ∀ j : ℕ, ∃ (K : Kernel (Fld b.U) (ℕ → Ray)) (jf : Ray → ℕ → ℕ) (A : ℕ → Set (Ray × Ray))
        (ℱ : Filtration ℕ mΩ) (H0 : Set Ray) (c : ℝ≥0∞),
        IsMarkovKernel K ∧ Given P h γ K ∧
        (∀ᵐ g ∂P.map h, iIndepFun (fun i (w : ℕ → Ray) => w i) (K g)) ∧
        (∀ n, Measurable fun r => jf r n) ∧ (∀ r n, jf r n ≠ 0) ∧
        (∀ r, Function.Injective (jf r)) ∧ (∀ n, MeasurableSet (A n)) ∧
        (∀ n, ℱ n ≤ MeasurableSpace.comap (fun x => (h x, γ x 0)) inferInstance) ∧
        (∀ n, Measurable[⨆ i, ℱ i] fun x => K (h x) {w | (γ x 0, w (jf (γ x 0) n)) ∈ A n}) ∧
        MeasurableSet H0 ∧ MeasurableSet[ℱ 0] {x | γ x 0 ∈ H0} ∧ c ≠ 0 ∧
        (∀ n S, MeasurableSet[ℱ n] S → ∀ᶠ m in atTop,
          c * P (S ∩ {x | γ x 0 ∈ H0}) ≤
            P (S ∩ {x | γ x 0 ∈ H0} ∩ {x | (γ x 0, γ x (jf (γ x 0) m)) ∈ A m})) ∧
        (∀ᵐ x ∂P, s x < T x → (a x 0).isolatedIn ((a x 0).I ∩ Iic (T x)) (s x) →
          (a x 0).pos (s x) ≠ z 0 →
          Function.Injective (z ∘ i x) → (∀ n, i x n ≠ 0) →
          (a x 0).approaching (s x) e (z ∘ i x) →
          γ x 0 ∈ H0 ∧ ∀ n, (γ x 0, γ x (jf (γ x 0) n)) ∈ A n →
            (a x 0).trial (a x (i x n)) k e (T x)
              (Metric.ball ((a x 0).pos (s x)) (1 / ((j : ℝ) + 1))))

theorem trialBound_of_eventLower {k : ℝ} (hL : EventLower k) : TrialBound k := by
  intro Ω _ b P z θ h γ hfam T s i e V X a hind hrec j
  obtain ⟨K, jf, A, ℱ, H0, c, hK, hG, hindep, hjm, hj0, hjinj, hA, hle, hpm, hH0m, hH0, hc0, hlow,
    hsucc⟩ :=
    hL b P z θ h γ hfam T s i e hind hrec j
  haveI := hK
  have hgood : ∀ᵐ x ∂P, γ x 0 ∈ H0 → γ x 0 ∈ goodSet K jf A (h x) := by
    rcases isEmpty_or_nonempty Ω with hΩ | hΩne
    · exact Eventually.of_forall fun x => isEmptyElim x
    obtain ⟨x₀⟩ := hΩne
    haveI : Nonempty Ray := ⟨γ x₀ 0⟩
    haveI : IsProbabilityMeasure P := hfam.2.2.1
    exact ae_mem_goodSet hG hindep hjm hj0 hA ℱ hle hpm hH0m hH0 hc0 hlow
  refine ⟨K, jf, goodSet K jf A, A, hG, hindep, hjm, hj0, hjinj,
    measurableSet_goodSet K hjm hA, hA, measurableSet_goodEvent K hjm hA, ?_,
    Eventually.of_forall fun g r hr => hr⟩
  filter_upwards [hgood, hsucc] with x hx hs h1 h2 h3 h4 h5 h6
  obtain ⟨hx0, hsel⟩ := hs h1 h2 h3 h4 h5 h6
  exact ⟨hx hx0, hsel⟩

theorem shrinkingTrials_of_eventLower {k : ℝ} (hL : EventLower k) : ShrinkingTrials k :=
  shrinkingTrials_of_trialBound (trialBound_of_eventLower hL)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Freeze =====
section

/-! Node 27.1 (board draft, igc-c2): the freezing step of the per-cap estimate (L1′_H0).

For independent `X` (the zero-boundary field inside cap `m`) and `W` (everything outside: the
harmonic part, the finitely many energy coordinates, the receiver data), assume a lower bound `c`
on the `X`-probability of every section `{x | (x, w) ∈ E}` with `w ∈ B`. Then the joint event has
probability at least `c` times `P(W ∈ B)`. In the application:
- the independence is `InteractingSLE.GFF.indepFun_zbExt_sub` (domain Markov) in the fibre of the
  receiver;
- the section bound is Part A positivity, moved to cap `m` by the local kernel and the TV cost
  of the harmonic shift (`N25_2.tv_shift_zb`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1

/-- **Freezing identity.** For independent `X` and `W`, the joint event is the integral over
`W ∈ B` of the `X`-probability of the section. -/
theorem measure_eq_setLIntegral_section {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {W : Ω → β}
    (hX : AEMeasurable X P) (hW : AEMeasurable W P) (hind : IndepFun X W P)
    {E : Set (α × β)} (hE : MeasurableSet E) {B : Set β} (hB : MeasurableSet B) :
    P (W ⁻¹' B ∩ {ω | (X ω, W ω) ∈ E}) = ∫⁻ w in B, (P.map X) {x | (x, w) ∈ E} ∂(P.map W) := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX hW).1 hind
  have hEB : MeasurableSet (E ∩ (univ ×ˢ B)) := hE.inter (MeasurableSet.univ.prod hB)
  have h1 : P (W ⁻¹' B ∩ {ω | (X ω, W ω) ∈ E}) =
      (P.map fun ω => (X ω, W ω)) (E ∩ (univ ×ˢ B)) := by
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hW) hEB]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_prod, mem_univ, true_and]
    tauto
  have hsec : ∀ w, (P.map X) ((fun x => (x, w)) ⁻¹' (E ∩ (univ ×ˢ B))) =
      B.indicator (fun w => (P.map X) {x | (x, w) ∈ E}) w := by
    intro w
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      congr 1
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and, mem_setOf_eq,
        and_iff_left hw, and_true]
    · rw [indicator_of_notMem hw]
      convert (measure_empty : (P.map X) (∅ : Set α) = 0)
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and, mem_empty_iff_false,
        iff_false, not_and]
      exact fun _ => hw
  rw [h1, hmap, Measure.prod_apply_symm hEB]
  simp_rw [hsec]
  exact lintegral_indicator hB _

/-- Uniform form of the freezing step: a section bound `c` on `W ∈ B` gives `c · P(W ∈ B)`. -/
theorem mul_le_measure_of_indepFun {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {W : Ω → β}
    (hX : AEMeasurable X P) (hW : AEMeasurable W P) (hind : IndepFun X W P)
    {E : Set (α × β)} (hE : MeasurableSet E) {B : Set β} (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hc : ∀ w ∈ B, c ≤ (P.map X) {x | (x, w) ∈ E}) :
    c * P (W ⁻¹' B) ≤ P (W ⁻¹' B ∩ {ω | (X ω, W ω) ∈ E}) := by
  rw [measure_eq_setLIntegral_section hX hW hind hE hB,
    ← Measure.map_apply_of_aemeasurable hW hB, ← setLIntegral_const]
  exact setLIntegral_mono' hB hc

/-- **Fatou step of (L1′_H0).** The per-cap estimate holds fibrewise (for each receiver `r`) only
for `m ≥ m(r)`. Integrated over the receivers it still holds eventually, with constant halved. -/
theorem eventually_half_le_lintegral {R : Type} [MeasurableSpace R] {ν : Measure R}
    {f : ℕ → R → ℝ≥0∞} (hf : ∀ m, Measurable (f m)) {g : R → ℝ≥0∞} (hg : Measurable g)
    {c : ℝ≥0∞} (hfin : c * ∫⁻ r, g r ∂ν ≠ ∞) (h : ∀ᵐ r ∂ν, ∀ᶠ m in atTop, c * g r ≤ f m r) :
    ∀ᶠ m in atTop, c * (∫⁻ r, g r ∂ν) / 2 ≤ ∫⁻ r, f m r ∂ν := by
  by_cases h0 : c * ∫⁻ r, g r ∂ν = 0
  · rw [h0, ENNReal.zero_div]
    exact Eventually.of_forall fun _ => zero_le
  have hlim : c * ∫⁻ r, g r ∂ν ≤ liminf (fun m => ∫⁻ r, f m r ∂ν) atTop :=
    calc c * ∫⁻ r, g r ∂ν = ∫⁻ r, c * g r ∂ν := (lintegral_const_mul c hg).symm
      _ ≤ ∫⁻ r, liminf (fun m => f m r) atTop ∂ν :=
          lintegral_mono_ae (h.mono fun r hr => le_liminf_of_le (by isBoundedDefault) hr)
      _ ≤ liminf (fun m => ∫⁻ r, f m r ∂ν) atTop := lintegral_liminf_le hf
  have hlt : c * (∫⁻ r, g r ∂ν) / 2 < liminf (fun m => ∫⁻ r, f m r ∂ν) atTop :=
    (ENNReal.half_lt_self h0 hfin).trans_le hlim
  exact (eventually_lt_of_lt_liminf hlt).mono fun m hm => hm.le

/-- **Per-cap estimate, abstract form.** Cap fields `X m`, eventually independent of the outside
data `W` (late caps miss the supports of the finite coordinates). If for
every outside configuration `w ∈ B` the section success probability is eventually at least `c`
(the threshold may depend on `w`, as the TV cost of the harmonic shift does), then eventually
`P(W ∈ B, success_m) ≥ (c/2) P(W ∈ B)`. -/
theorem eventually_half_mul_le_measure {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {W : Ω → β}
    (hX : ∀ᶠ m in atTop, AEMeasurable (X m) P) (hW : AEMeasurable W P)
    (hind : ∀ᶠ m in atTop, IndepFun (X m) W P)
    {E : ℕ → Set (α × β)} (hE : ∀ m, MeasurableSet (E m)) {B : Set β} (hB : MeasurableSet B)
    {c : ℝ≥0∞} (hct : c ≠ ∞)
    (hc : ∀ w ∈ B, ∀ᶠ m in atTop, c ≤ (P.map (X m)) {x | (x, w) ∈ E m}) :
    ∀ᶠ m in atTop, c * P (W ⁻¹' B) / 2 ≤ P (W ⁻¹' B ∩ {ω | (X m ω, W ω) ∈ E m}) := by
  have hone : ∫⁻ _, (1 : ℝ≥0∞) ∂((P.map W).restrict B) = P (W ⁻¹' B) := by
    rw [lintegral_one, Measure.restrict_apply_univ, Measure.map_apply_of_aemeasurable hW hB]
  have hfin : c * ∫⁻ _, (1 : ℝ≥0∞) ∂((P.map W).restrict B) ≠ ∞ := by
    rw [hone]
    exact ENNReal.mul_ne_top hct (measure_ne_top P _)
  have hae : ∀ᵐ w ∂((P.map W).restrict B), ∀ᶠ m in atTop,
      c * (1 : ℝ≥0∞) ≤ (P.map (X m)) {x | (x, w) ∈ E m} :=
    (ae_restrict_iff' hB).2 (Eventually.of_forall fun w hw =>
      (hc w hw).mono fun m hm => by rwa [mul_one])
  have h := eventually_half_le_lintegral (ν := (P.map W).restrict B)
    (f := fun m w => (P.map (X m)) {x | (x, w) ∈ E m})
    (fun m => measurable_measure_prodMk_right (hE m)) measurable_const hfin hae
  filter_upwards [h, hX, hind] with m hm hXm hindm
  rw [hone] at hm
  rw [measure_eq_setLIntegral_section hXm hW hindm (hE m) hB]
  exact hm

/-- **H0 resolution.** The set where a sequence of measurable section probabilities is eventually at
least `c` is measurable. Choosing `H0 := {r | ∀ᶠ m, c ≤ q m r}` (with `q m r` the unconditioned cap
success probability at receiver `r`) makes (L1′_H0) hold on `H0` by construction. The remaining
requirement, that receivers with the trial geometry lie in `H0`, is then a pointwise implication (the
cap bound), so no measurability of the geometric conditions (analytic sets) is needed. -/
theorem measurableSet_eventually_le {R : Type} [MeasurableSpace R] {q : ℕ → R → ℝ≥0∞}
    (hq : ∀ m, Measurable (q m)) (c : ℝ≥0∞) : MeasurableSet {r | ∀ᶠ m in atTop, c ≤ q m r} := by
  have e : {r | ∀ᶠ m in atTop, c ≤ q m r} = ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), {r | c ≤ q m r} := by
    ext r
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, Filter.eventually_atTop, ge_iff_le]
  rw [e]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (hq m)

/-- The unconditioned section probability `r ↦ (P.map X) {x | (x, r) ∈ E}` is measurable. -/
theorem measurable_sectionProb {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {E : Set (α × β)}
    (hE : MeasurableSet E) : Measurable fun r => (P.map X) {x | (x, r) ∈ E} :=
  measurable_measure_prodMk_right hE

/-- **(L1′_H0) on the H0 of the resolution.** If the section probabilities at the full finite
information `w` agree, from some index on, with the unconditioned ones at the receiver `ρ w` (the
paper's late caps miss the supports of the finite coordinates), then the section bound holds on
`W ⁻¹' (B ∩ ρ ⁻¹' H0)` for every finite-information set `B`, and Freeze gives the event inequality. -/
theorem eventually_half_mul_le_measure_H0 {Ω α β R : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace R] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {W : Ω → β} (hX : ∀ᶠ m in atTop, AEMeasurable (X m) P)
    (hW : AEMeasurable W P) (hind : ∀ᶠ m in atTop, IndepFun (X m) W P)
    {E : ℕ → Set (α × β)} (hE : ∀ m, MeasurableSet (E m)) {ρ : β → R} (hρ : Measurable ρ)
    {q : ℕ → R → ℝ≥0∞} (hq : ∀ m, Measurable (q m))
    (hlate : ∀ w, ∀ᶠ m in atTop, (P.map (X m)) {x | (x, w) ∈ E m} = q m (ρ w))
    {c : ℝ≥0∞} (hct : c ≠ ∞) {B : Set β} (hB : MeasurableSet B) :
    ∀ᶠ m in atTop, c * P (W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r})) / 2 ≤
      P (W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r}) ∩ {ω | (X m ω, W ω) ∈ E m}) := by
  have hH : MeasurableSet (ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r}) :=
    hρ (measurableSet_eventually_le hq c)
  refine eventually_half_mul_le_measure hX hW hind hE (hB.inter hH) hct fun w hw => ?_
  have hw2 : ∀ᶠ m in atTop, c ≤ q m (ρ w) := hw.2
  filter_upwards [hlate w, hw2] with m h1 h2
  rw [h1]
  exact h2

/-- **`hL` of `EventLower` from the H0 resolution.** Finite information at stage `n` is generated by
`W`, and the receiver is read from it: `Γ0 = ρ ∘ W`. Then every `S ∈ σ(W)` satisfies the (L1′_H0)
event inequality with constant `c / 2` and `H0 = {r | ∀ᶠ m, c ≤ q m r}`. -/
theorem eventually_le_of_H0 {Ω α β R : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace R] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {W : Ω → β} (hX : ∀ᶠ m in atTop, AEMeasurable (X m) P)
    (hW : AEMeasurable W P) (hind : ∀ᶠ m in atTop, IndepFun (X m) W P) {E : ℕ → Set (α × β)}
    (hE : ∀ m, MeasurableSet (E m))
    {ρ : β → R} (hρ : Measurable ρ) {Γ0 : Ω → R} (hΓ : ∀ ω, Γ0 ω = ρ (W ω))
    {q : ℕ → R → ℝ≥0∞} (hq : ∀ m, Measurable (q m))
    (hlate : ∀ w, ∀ᶠ m in atTop, (P.map (X m)) {x | (x, w) ∈ E m} = q m (ρ w))
    {c : ℝ≥0∞} (hct : c ≠ ∞) {S : Set Ω}
    (hS : MeasurableSet[MeasurableSpace.comap W inferInstance] S) :
    ∀ᶠ m in atTop, c / 2 * P (S ∩ {ω | Γ0 ω ∈ {r | ∀ᶠ m in atTop, c ≤ q m r}}) ≤
      P (S ∩ {ω | Γ0 ω ∈ {r | ∀ᶠ m in atTop, c ≤ q m r}} ∩ {ω | (X m ω, W ω) ∈ E m}) := by
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS
  have e : W ⁻¹' B ∩ {ω | Γ0 ω ∈ {r | ∀ᶠ m in atTop, c ≤ q m r}} =
      W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r}) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hΓ]
  rw [e]
  filter_upwards [eventually_half_mul_le_measure_H0 hX hW hind hE hρ hq hlate hct hB] with m hm
  calc c / 2 * P (W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r}))
      = c * P (W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r})) / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    _ ≤ _ := hm

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1History =====
section

/-! Node 27.1 (board draft, igc-c2), S-d input h′: a jointly measurable reading of the ray history.
For a bounded window the history has no index shift. On admissible rays `planeContinuous` is the
identity, so the history at time `t` agrees with the Borel reading
`(r, t) ↦ (i ↦ (planeContinuous (r i)).absolute t)`, which `N22_1.measurable_absolute_cont` makes
jointly measurable. This is the `h′` of `exists_factor_of_recovers`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem planeRay_addIndex_zero (e : PlaneRay) : e.addIndex 0 = e := by
  cases e
  simp [PlaneRay.addIndex]

/-- The Borel history reading. -/
def historyRead (q : Ray × ℝ) : ℕ → PlaneRay :=
  fun i => (N20_0.planeContinuous (q.1 i)).absolute q.2

theorem measurable_historyRead : Measurable historyRead :=
  Measurable.of_eval fun i =>
    N22_1.measurable_absolute_cont (R := fun q : Ray × ℝ => N20_0.planeContinuous (q.1 i))
      (N20_0.measurable_planeContinuous.comp ((measurable_pi_apply i).comp measurable_fst))
      (fun q => N20_0.planeContinuous_cont _) measurable_snd

/-- On a bounded window and admissible rays, the history is the Borel reading. -/
theorem history_eq_historyRead {U : Window} (hU : U ≠ ⊤) {r : Ray}
    (hr : ∀ i, (r i).admissible) (t : ℝ) : Ray.history U r t = historyRead (r, t) := by
  funext i
  simp only [Ray.history, if_neg hU, neg_zero, planeRay_addIndex_zero, historyRead,
    N21_3.planeContinuous_eq_of_admissible (hr i)]

theorem absolute_mem_planeCont {e : PlaneRay} (hc : e ∈ N20_0.planeCont) (t : ℝ) :
    e.absolute t ∈ N20_0.planeCont :=
  ⟨⟨hc.1.1.comp (continuous_const.min continuous_id), hc.1.2.comp (continuous_const.min continuous_id)⟩,
    hc.2.comp (continuous_const.min continuous_id)⟩

/-- The index shift of the history, read in a Borel way: for the whole plane, the bank index of ray
0 at the clock `min t (exit from the first exhaustion window)`. -/
def historyShift (U : Window) (q : Ray × ℝ) : ℤ :=
  if U = ⊤ then
    N22_1.historyIndex (min q.2 ((N20_0.planeContinuous (q.1 0)).exitTime (exhauster U 0)), q.1 0)
  else 0

/-- The Borel history reading for any window. -/
def historyReadW (U : Window) (q : Ray × ℝ) : ℕ → PlaneRay :=
  fun i => ((N20_0.planeContinuous (q.1 i)).absolute q.2).addIndex (-historyShift U q)

theorem measurable_historyShift (U : Window) : Measurable (historyShift U) := by
  by_cases hU : U = ⊤
  · have h0 : Measurable fun q : Ray × ℝ => q.1 0 := (measurable_pi_apply 0).comp measurable_fst
    have hm : Measurable fun q : Ray × ℝ =>
        N22_1.historyIndex (min q.2 ((N20_0.planeContinuous (q.1 0)).exitTime (exhauster U 0)), q.1 0) :=
      N22_1.measurable_historyIndex.comp
        ((measurable_snd.min ((N22_1.measurable_exitTime_version (exhauster U 0)).comp h0)).prodMk h0)
    have e : historyShift U = fun q : Ray × ℝ =>
        N22_1.historyIndex (min q.2 ((N20_0.planeContinuous (q.1 0)).exitTime (exhauster U 0)), q.1 0) := by
      funext q
      simp only [historyShift, if_pos hU]
    rw [e]
    exact hm
  · have e : historyShift U = fun _ => 0 := by
      funext q
      simp only [historyShift, if_neg hU]
    rw [e]
    exact measurable_const

theorem measurable_historyReadW (U : Window) : Measurable (historyReadW U) :=
  Measurable.of_eval fun i =>
    (N22_1.measurable_liftRay
      (E := fun q : Ray × ℝ => (N20_0.planeContinuous (q.1 i)).absolute q.2)
      (N22_1.measurable_absolute_cont (R := fun q : Ray × ℝ => N20_0.planeContinuous (q.1 i))
        (N20_0.measurable_planeContinuous.comp ((measurable_pi_apply i).comp measurable_fst))
        (fun q => N20_0.planeContinuous_cont _) measurable_snd)
      (fun q => absolute_mem_planeCont (N20_0.planeContinuous_cont _) _)
      ((measurable_of_countable fun n : ℤ => -n).comp (measurable_historyShift U)) :)

theorem planeContinuous_eq_of_mem {e : PlaneRay} (he : e ∈ N20_0.planeCont) :
    N20_0.planeContinuous e = e :=
  if_pos he

/-- On continuous rays the history is the Borel reading, for any window. -/
theorem history_eq_historyReadW (U : Window) {r : Ray} (hr : ∀ i, r i ∈ N20_0.planeCont) (t : ℝ) :
    Ray.history U r t = historyReadW U (r, t) := by
  funext i
  by_cases hU : U = ⊤
  · simp only [Ray.history, Ray.endTime, historyReadW, historyShift, if_pos hU, N22_1.historyIndex,
      planeContinuous_eq_of_mem (hr _)]
  · simp only [Ray.history, historyReadW, historyShift, if_neg hU, planeContinuous_eq_of_mem (hr _)]

/-- Under a law whose ray coordinates are exit laws (as in `Maximal`), every ray is continuous a.s.
This discharges the hypothesis of `history_eq_historyReadW` (via `N22_1.exit_continuous`). -/
theorem ae_planeCont_of_exitLaws {U : Window} {J : Measure (MaxPair U)} {p : Seed} {m : ℂ → ℝ}
    {V : ℕ → Window} (hlaw : ∀ i, HasLawOn J (fun x => (x.1 i, x.2)) (exitJoint p m (V i) U))
    (hspec : ∀ i, ExitPrescription p m (V i) (exitJoint p m (V i) U)) :
    ∀ᵐ x ∂J, ∀ i, x.1 i ∈ N20_0.planeCont := by
  rw [ae_all_iff]
  intro i
  have h := N22_1.exit_continuous (hspec i)
  rw [← (hlaw i).2] at h
  exact ae_of_ae_map (hlaw i).1 (p := fun z : ExitPair U => z.1 ∈ N20_0.planeCont) h

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Escape =====
section

/-! Node 27.1 (board draft, igc-c2), I-c piece: the last clause of `Corridor.fits` (near each contact
`f` leaves every compact of `V`) follows from a continuous left inverse `φ : V → H` of the corridor
map on its outer region. In the 27.1 route `f` is the inverse uniformizing map of the slit window,
so `φ` is the uniformizing map. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- One real point: if `φ ∘ f = id` on `O`, `O` contains a punctured upper half-neighbourhood of `t`,
and `φ` is continuous on the compact `K` with values in `H`, then `f` eventually avoids `K` at `t`. -/
theorem eventually_not_mem_of_leftInv {f φ : ℂ → ℂ} {O : Set ℂ}
    (hinv : ∀ z ∈ O, φ (f z) = z) {K : Set ℂ} (hK : IsCompact K) (hφ : ContinuousOn φ K)
    (hφK : φ '' K ⊆ IGBlueprint.H) {t : ℝ} (hO : ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), z ∈ O) :
    ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), f z ∉ K := by
  have hc : IsClosed (φ '' K) := (hK.image_of_continuousOn hφ).isClosed
  have ht : (t : ℂ) ∉ φ '' K := fun h => by
    have h' : 0 < ((t : ℂ)).im := hφK h
    simp at h'
  have h1 : ∀ᶠ z in 𝓝 (t : ℂ), z ∉ φ '' K := hc.isOpen_compl.mem_nhds ht
  filter_upwards [nhdsWithin_le_nhds h1, hO] with z hz1 hz2 hfz
  exact hz1 ⟨f z, hfz, hinv z hz2⟩

/-- Escape from a boundary limit outside `V`. -/
theorem eventually_not_mem_of_tendsto {f : ℂ → ℂ} {t : ℝ} {q : ℂ} {V K : Set ℂ} (hq : q ∉ V)
    (hf : Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), f z ∉ K :=
  hf (hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKV h))

theorem ofReal_mem_ball_of_mem_Ioo {x r t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) :
    (t : ℂ) ∈ Metric.ball (x : ℂ) r := by
  rw [Metric.mem_ball, Complex.dist_of_im_eq (z := (t : ℂ)) (w := (x : ℂ)) (by simp),
    Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [ht.1, ht.2]

/-- **Escape clause of `Corridor.fits`.** It holds for any corridor whose map has a continuous left
inverse `φ : V → H` on its outer region, given the collar inclusions at the contacts. -/
theorem corridor_escape {C : Corridor} {V : Window} {φ : ℂ → ℂ}
    (hinv : ∀ z ∈ points C.outer, φ (C.f z) = z) (hφ : ContinuousOn φ (points V))
    (hφV : MapsTo φ (points V) IGBlueprint.H)
    (hcol : ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℂ) r ∩ IGBlueprint.H ⊆ points C.outer) :
    ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℂ) r ∩ IGBlueprint.H ⊆ points C.outer ∧
      ∀ t ∈ Ioo (x - r) (x + r), ∀ K ⊆ points V, IsCompact K →
        ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), C.f z ∉ K := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := hcol x hx
  refine ⟨r, hr, hball, fun t ht K hKV hK => ?_⟩
  have hO : ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), z ∈ points C.outer := by
    have hb : ∀ᶠ z in 𝓝 (t : ℂ), z ∈ Metric.ball (x : ℂ) r :=
      Metric.isOpen_ball.mem_nhds (ofReal_mem_ball_of_mem_Ioo ht)
    filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with z hz1 hz2
    exact hball ⟨hz1, hz2⟩
  exact eventually_not_mem_of_leftInv hinv hK (hφ.mono hKV)
    (fun _ ⟨w, hw, hwz⟩ => hwz ▸ hφV (hKV hw)) hO

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CorridorFit =====
section

/-! Node 27.1 (board draft, igc-c2), I-c: `Corridor.fits` for the paper's narrow Jordan corridor.
Take the outer region to be the whole upper half-plane `hWin`, so the outer clauses (collars,
closure) are trivial. `f` is the conformal map of `H` onto the Jordan corridor in the slit window `V`.
`V` itself is doubly connected, so `f` is not onto `V`. Escape comes from boundary limits of `f`
outside `V` near the contacts (prime-end collars at the tip `p` and at `0`). The observation window is
the actual crosscut corridor of `N5_4.actual_crosscut_corridor`. Its collar clause makes both
endpoints interior contacts. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem ofReal_mem_closure_H (t : ℝ) : (t : ℂ) ∈ closure IGBlueprint.H := by
  change (t : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im 0]
  simp

/-- A collar `ball u δ ∩ H` inside the observation window makes `u` an interior contact. -/
theorem mem_interior_contacts {C : Corridor} {u δ : ℝ} (hδ : 0 < δ)
    (hsub : Metric.ball (u : ℂ) δ ∩ IGBlueprint.H ⊆ points C.obs) : u ∈ interior C.contacts := by
  refine mem_interior.2 ⟨Ioo (u - δ) (u + δ), fun t ht => ?_, isOpen_Ioo,
    ⟨by linarith, by linarith⟩⟩
  have hb : (t : ℂ) ∈ Metric.ball (u : ℂ) δ := ofReal_mem_ball_of_mem_Ioo ht
  exact closure_mono hsub (Metric.isOpen_ball.inter_closure ⟨hb, ofReal_mem_closure_H t⟩)

/-- A continuous arg-lift of `f′` on `H` for an injective holomorphic `f` (Lib). -/
theorem exists_lift_H {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f IGBlueprint.H)
    (hi : InjOn f IGBlueprint.H) : ∃ a : ℂ → ℝ, Lift IGBlueprint.H f a :=
  N4_6LaunchLift.exists_physical_lift hd hi

/-- **Boundary limits from a continuous extension.** If the sphere extension `F` of the corridor
chart (as in `N5_4InverseChart.exists_inverse_chart`) is continuous within the closed half-plane at
the real point `t` with a finite value `q`, then the corridor map `localCoord F` tends to `q` at `t`
from `H`. This supplies the limits `hlim` of `fits_of_halfPlane` once `q ∉ V` is known on the
collars. -/
theorem tendsto_localCoord_of_continuousWithinAt {F : SphereMap} {t : ℝ} {q : ℂ}
    (hF : ContinuousWithinAt F (closure half) (realPt t)) (hq : F (realPt t) = pt q) :
    Tendsto (localCoord F) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have h1 : Tendsto pt (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝[closure half] (realPt t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hpt.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_of_forall fun z hz =>
      subset_closure (show pt z ∈ half from ⟨z, hz, rfl⟩)
  have h2 : Tendsto F (𝓝[closure half] (realPt t)) (𝓝 (pt q)) := by
    rw [← hq]
    exact hF
  exact (N1_1.continuousAt_value q).tendsto.comp (h2.comp h1)

/-- **`fits` with outer region `H`.** `f` is a conformal map of `H` onto a Jordan corridor inside the
slit window `V` (the paper's narrow corridor from the tip `p` to `0`). The slit window itself is
doubly connected, so `f` is not onto `V`. Near the contacts, `f` has boundary limits outside `V` (the
prime-end collars at `p` and `0`). This gives the escape clause. -/
theorem fits_of_halfPlane {V obs : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} {x y : ℝ}
    (hV : Greenian V) (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hmap : MapsTo f IGBlueprint.H (points V)) (hL : Lift IGBlueprint.H f a)
    (hobs : IsRegion (points obs)) (hcpt : IsCompact (closure (points obs)))
    (hobsH : points obs ⊆ IGBlueprint.H) (hxy : x ≠ y)
    (hx : x ∈ interior (Corridor.mk hWin obs x y f a).contacts)
    (hy : y ∈ interior (Corridor.mk hWin obs x y f a).contacts)
    (hlim : ∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Ioo (u - r) (u + r), ∃ q ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) :
    (Corridor.mk hWin obs x y f a).fits V := by
  have hreg : IsRegion (points hWin) := N2_3.isRegion_H
  refine ⟨hV, hreg, fun z hz => hz, hobs, hcpt, fun z hz => hz.2, fun z hz => hobsH hz, hxy, hx, hy,
    hd, hi, hmap, hL, fun u hu => ?_⟩
  obtain ⟨r, hr, ht⟩ := hlim u hu
  refine ⟨r, hr, fun z hz => hz.2, fun t htr K hKV hK => ?_⟩
  obtain ⟨q, hq, hfq⟩ := ht t htr
  exact eventually_not_mem_of_tendsto hq hfq hK hKV

/-- **`fits` from a conformal corridor chart.** A conformal bijection `f : H → D` onto a corridor
`D ⊆ V` (as produced by `exists_inverse_chart`, `localCoord F`) gives the outer clauses of
`fits_of_halfPlane`, with the lift from `exists_lift_H`. -/
theorem fits_of_conformal {V obs : Window} {f : ℂ → ℂ} {D : Set ℂ} {x y : ℝ} (hV : Greenian V)
    (hf : SupercriticalConformalCovariance.IsConformalBijection f IGBlueprint.H D)
    (hDV : D ⊆ points V) (hobs : IsRegion (points obs)) (hcpt : IsCompact (closure (points obs)))
    (hobsH : points obs ⊆ IGBlueprint.H) (hxy : x ≠ y) :
    ∃ a : ℂ → ℝ, Lift IGBlueprint.H f a ∧
      ((x ∈ interior (Corridor.mk hWin obs x y f a).contacts) →
        (y ∈ interior (Corridor.mk hWin obs x y f a).contacts) →
        (∀ u ∈ (Corridor.mk hWin obs x y f a).contacts, ∃ r : ℝ, 0 < r ∧
          ∀ t ∈ Ioo (u - r) (u + r), ∃ q ∉ points V, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) →
        (Corridor.mk hWin obs x y f a).fits V) := by
  obtain ⟨a, ha⟩ := exists_lift_H hf.1 hf.2.injOn
  exact ⟨a, ha, fun hx hy hlim => fits_of_halfPlane hV hf.1 hf.2.injOn
    (fun z hz => hDV (hf.2.mapsTo hz)) ha hobs hcpt hobsH hxy hx hy hlim⟩

/-- **The observation window from the actual crosscut corridor.** The image of the open disk is a
region with compact closure inside `H`, and both crosscut endpoints are interior contacts. -/
theorem obs_of_crosscut {g : ℂ → ℂ} {x : ℝ} (hgc : ContinuousOn g (Metric.closedBall 0 1))
    (hgo : IsOpen (g '' Metric.ball 0 1)) (hgH : g '' Metric.ball 0 1 ⊆ IGBlueprint.H)
    (hcol : ∀ u ∈ ({0, x} : Set ℝ), ∃ δ > 0,
      Metric.ball (u : ℂ) δ ∩ IGBlueprint.H ⊆ g '' Metric.ball 0 1)
    (V : Window) (f : ℂ → ℂ) (a : ℂ → ℝ) :
    let obs : Window := ⟨g '' Metric.ball 0 1, hgo⟩
    IsRegion (points obs) ∧ IsCompact (closure (points obs)) ∧ points obs ⊆ IGBlueprint.H ∧
      (0 : ℝ) ∈ interior (Corridor.mk V obs 0 x f a).contacts ∧
      x ∈ interior (Corridor.mk V obs 0 x f a).contacts := by
  intro obs
  have hK : IsCompact (g '' Metric.closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hgc
  have hsub : g '' Metric.ball 0 1 ⊆ g '' Metric.closedBall 0 1 :=
    image_mono Metric.ball_subset_closedBall
  refine ⟨⟨hgo, (Metric.isConnected_ball one_pos).image _ (hgc.mono Metric.ball_subset_closedBall)⟩,
    hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed), hgH, ?_, ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hcol 0 (by simp)
    exact mem_interior_contacts hδ h
  · obtain ⟨δ, hδ, h⟩ := hcol x (by simp)
    exact mem_interior_contacts hδ h

/-- The lift of `arg f'` of a half-plane self-map that is real on an open real set tends to one
integer turn along each interval of that set (reflection, `N6_4.turnRegular_of`, `N6_4.interval_turn`). -/
theorem contact_turn {F : ℂ → ℂ} {a : ℂ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hc : ContinuousOn F (QuantumZipper.H ∪ Complex.ofReal '' I))
    (hd : DifferentiableOn ℂ F QuantumZipper.H) (hreal : ∀ x ∈ I, (F x).im = 0)
    (hm : MapsTo F QuantumZipper.H QuantumZipper.H) (hi : InjOn F QuantumZipper.H)
    (hl : Lift QuantumZipper.H F a) {l r : ℝ} (hlr : l < r) (hsub : Ioo l r ⊆ I) :
    ∃ n : ℤ, ∀ x ∈ Ioo l r,
      Tendsto a (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ((n : ℝ) * (2 * Real.pi))) :=
  N6_4.interval_turn hlr fun x hx => N6_4.turnRegular_of hI hc hd hreal hm hi hl (hsub hx)

/-- **I-c (iii): `matched` from boundary limits.** For constant ambient data `m₀`, a corridor is
matched to a word if near every contact the lift of `arg f'` tends to one integer turn `n·2π`
(N6_4.interval_turn gives this for corridor maps real on the contacts), the contacts avoid the
marks, and the word heights there equal `m₀ − χ·n·2π`. The word mean has the heights as boundary
values off the marks (`N4_1.mean_spec'`). -/
theorem matched_of_limits {C : Corridor} {q : ℝ} {w : Word} {m₀ : ℝ} (n : ℤ)
    (h : ∀ x ∈ C.contacts, ∃ r > 0, ∀ t ∈ Ioo (x - r) (x + r),
      Tendsto C.a (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 ((n : ℝ) * (2 * Real.pi))) ∧
      t ∉ w.marks ∧ w.heights q t = m₀ - chi q * ((n : ℝ) * (2 * Real.pi))) :
    C.matched q w (fun _ => m₀) := by
  intro x hx
  obtain ⟨r, hr, hx'⟩ := h x hx
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨ha, hm, hh⟩ := hx' t ht
  have hmean : Tendsto (w.mean q) (𝓝[QuantumZipper.H] (t : ℂ)) (𝓝 (w.heights q t)) :=
    (N4_1.mean_spec' q w).2.2 t hm
  have hlim : Tendsto (fun z => m₀ - chi q * C.a z - w.mean q z) (𝓝[QuantumZipper.H] (t : ℂ))
      (𝓝 (m₀ - chi q * ((n : ℝ) * (2 * Real.pi)) - w.heights q t)) :=
    (tendsto_const_nhds.sub (ha.const_mul (chi q))).sub hmean
  rw [hh, sub_self] at hlim
  exact hlim

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapTV =====
section

/-! Node 27.1 (board draft, igc-c2), Part B cap bound, TV step. At cap `m` the local field is the
unit-scale model plus a harmonic correction of Dirichlet energy `E m → 0` (IG.tex, Part B: the
correction is `O(y_m)`, cut off between radii 3 and 4). By `N25_2.tv_shift_zb` the total variation
to the model is at most `√(exp (E m) - 1) → 0`, so each Borel success event of model probability at
least `c > 0` has cap probability eventually at least `c / 2`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem tendsto_sqrt_exp_sub_one {E : ℕ → ℝ} (hE : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun m => Real.sqrt (Real.exp (E m) - 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun m => Real.exp (E m) - 1) atTop (𝓝 (Real.exp 0 - 1)) :=
    ((Real.continuous_exp.tendsto 0).comp hE).sub_const 1
  rw [Real.exp_zero, sub_self] at h
  simpa using h.sqrt

/-- **Abstract TV transfer.** -/
theorem eventually_half_le_of_tv {X : Type} [MeasurableSpace X] {μ : ℕ → Measure X} {ν : Measure X}
    [∀ m, IsFiniteMeasure (μ m)] [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A) {c : ℝ}
    (hc0 : 0 < c) (hc : c ≤ (ν A).toReal) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (htv : ∀ m, tv (μ m) ν ≤ δ m) : ∀ᶠ m in atTop, c / 2 ≤ ((μ m) A).toReal := by
  filter_upwards [hδ.eventually (gt_mem_nhds (half_pos hc0))] with m hm
  have h1 := (abs_le.1 ((N25_2.le_tv (μ := μ m) (ν := ν) hA).trans (htv m))).1
  linarith

/-- ENNReal form, as consumed by `eventually_half_mul_le_measure` (Freeze, hypothesis `hc`). -/
theorem eventually_ofReal_half_le_of_tv {X : Type} [MeasurableSpace X] {μ : ℕ → Measure X}
    {ν : Measure X} [∀ m, IsFiniteMeasure (μ m)] [IsFiniteMeasure ν] {A : Set X}
    (hA : MeasurableSet A) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ (ν A).toReal) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (htv : ∀ m, tv (μ m) ν ≤ δ m) :
    ∀ᶠ m in atTop, ENNReal.ofReal (c / 2) ≤ (μ m) A :=
  (eventually_half_le_of_tv hA hc0 hc hδ htv).mono fun _ hm => ENNReal.ofReal_le_of_le_toReal hm

/-- **Cap bound from Cameron–Martin shifts.** The cap laws are the model `P.map h` shifted by regular
fields `f m` with Dirichlet energy tending to 0. -/
theorem eventually_half_le_of_shift {W : Window} (hadm : LQGMetric.ZBAdmissible W)
    (hne : (points W).Nonempty) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld W} (hh : LQGMetric.IsZeroBoundaryGFF W h P)
    (f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ))
    (hE : Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0))
    {A : Set (Fld W)} (hA : MeasurableSet A) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ ((P.map h) A).toReal) :
    ∀ᶠ m in atTop, c / 2 ≤ (((P.map h).map (· + IGBlueprint.regular W (f m).1)) A).toReal := by
  exact eventually_half_le_of_tv hA hc0 hc (tendsto_sqrt_exp_sub_one hE)
    fun m => N25_2.tv_shift_zb hadm hne hh (f m)

theorem dirichletEnergyOn_nonneg (D : Set ℂ) (f : ℂ → ℝ) :
    0 ≤ QuantumZipper.dirichletEnergyOn D f := by
  unfold QuantumZipper.dirichletEnergyOn
  exact mul_nonneg (inv_nonneg.2 (by positivity)) (integral_nonneg fun _ => sq_nonneg _)

/-- Energies bounded by `K₀ s_m²` with oscillations `s_m → 0` tend to 0. -/
theorem tendsto_energy_of_osc {E s : ℕ → ℝ} {K₀ : ℝ} (hE0 : ∀ m, 0 ≤ E m)
    (hEs : ∀ m, E m ≤ K₀ * s m ^ 2) (hs : Tendsto s atTop (𝓝 0)) : Tendsto E atTop (𝓝 0) := by
  have h : Tendsto (fun m => K₀ * s m ^ 2) atTop (𝓝 (K₀ * 0 ^ 2)) := (hs.pow 2).const_mul K₀
  rw [zero_pow two_ne_zero, mul_zero] at h
  exact squeeze_zero hE0 hEs h

/-- **Cap input (a), analytic half.** For harmonic corrections `gh m` whose oscillation on
`ball z (2r)` is at most `s m → 0`, `N25_2.exists_cut` writes each cap field as a constant shift plus a
regular field `f m` whose energies tend to 0. So `eventually_half_le_of_shift` applies. -/
theorem exists_cut_seq {r : ℝ} (hr : 0 < r) {W : Window} {z : ℂ}
    (hzW : Metric.ball z (4 * r) ⊆ points W) {k : ℕ → Fld W} {gh : ℕ → ℂ → ℝ}
    (hgh : ∀ m, Harmonic (points W) (gh m)) (hrep : ∀ m, Represents (k m) (points W) (gh m))
    {s : ℕ → ℝ} (hs0 : ∀ m, 0 < s m) (hs : Tendsto s atTop (𝓝 0))
    (hosc : ∀ m, ∀ w ∈ Metric.ball z (2 * r), |gh m w - gh m z| ≤ s m) :
    ∃ f : ℕ → LQGMetric.MarkovZB.zsSub (W : Set ℂ),
      (∀ m, InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (k m) =
        IGBlueprint.shift
          (InteractingSLE.GFF.restrictDist (win (Metric.ball z r)) (IGBlueprint.regular W (f m).1))
          (gh m z)) ∧
      Tendsto (fun m => QuantumZipper.dirichletEnergyOn (W : Set ℂ) (f m).1) atTop (𝓝 0) := by
  obtain ⟨K₀, -, hK⟩ := N25_2.exists_cut hr
  choose f hf hE using fun m => hK W z hzW (k m) (gh m) (hgh m) (hrep m) (s m) (hs0 m) (hosc m)
  exact ⟨f, hf, tendsto_energy_of_osc (fun m => dirichletEnergyOn_nonneg _ _) hE hs⟩

/-- A regular distribution restricted to `V` only sees the function on `V`. Used to absorb the
constant `gh_m(z)` left by `exists_cut` into a Cameron–Martin shift `c • φ`, with `φ = 1` on the
ball (see DESIGN). -/
theorem restrictDist_regular_congr {V W : Window} (hVW : V ≤ W) {g g' : ℂ → ℝ}
    (hg : LocallyIntegrableOn g (points W)) (hg' : LocallyIntegrableOn g' (points W))
    (heq : ∀ z ∈ points V, g z = g' z) :
    InteractingSLE.GFF.restrictDist V (IGBlueprint.regular W g) =
      InteractingSLE.GFF.restrictDist V (IGBlueprint.regular W g') := by
  ext φ
  rw [InteractingSLE.GFF.restrictDist_apply, InteractingSLE.GFF.restrictDist_apply,
    N25_2.regular_apply hg, N25_2.regular_apply hg', InteractingSLE.GFF.coe_testIncl hVW]
  congr 1
  funext z
  by_cases hz : z ∈ points V
  · rw [heq z hz]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h), mul_zero, mul_zero]

/-- **Constant absorption.** On a window `V` with compact closure inside `W`, the constant
distribution `c` coincides after restriction with a Cameron–Martin shift `regular W f` for some
`f ∈ zsSub W` (Lib `N25_2.exists_cutoff` applied to the constant, which is harmonic). -/
theorem exists_const_shift {V W : Window} (hVc : IsCompact (closure (points V)))
    (hVW : closure (points V) ⊆ points W) (hle : V ≤ W) (c : ℝ) :
    ∃ f : LQGMetric.MarkovZB.zsSub (W : Set ℂ),
      InteractingSLE.GFF.restrictDist V (IGBlueprint.regular W fun _ => c) =
        InteractingSLE.GFF.restrictDist V (IGBlueprint.regular W f.1) := by
  obtain ⟨f, hf, heq⟩ := N25_2.exists_cutoff hVc hVW (g := fun _ => c)
    (InnerProductSpace.harmonicOnNhd_const c)
  refine ⟨⟨f, hf⟩, restrictDist_regular_congr hle
    (continuous_const.locallyIntegrable.locallyIntegrableOn _)
    (hf.1.continuous.locallyIntegrable.locallyIntegrableOn _) fun z hz => (heq z hz).symm⟩

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Range =====
section

/-! Node 27.1 (board draft, igc-c2), I-e step (e1): the range clause of `wallSet` from the decoded
prefixes. `Ray.rangeAt U z γ` is the union of the finite traces of the prefix curves
`geometry U z γ i`. So if each decoded prefix has finite trace in `ball 0 2`, so does the range. The
per-curve condition is Borel: a countable intersection of `N4_1.measurableSet_disjoint_trace` over
the compact annuli `closedBall 0 n \ ball 0 2`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem measurableSet_finiteTrace_subset_ball (R : ℝ) :
    MeasurableSet {c : Curve | c.finiteTrace ⊆ ball (0 : ℂ) R} := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have e : {c : Curve | c.finiteTrace ⊆ ball (0 : ℂ) R} =
      ⋂ n : ℕ, {c : Curve | Disjoint c.trace (pt '' (closedBall (0 : ℂ) n \ ball 0 R))} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h n
      rw [Set.disjoint_left]
      rintro _ hx ⟨z, ⟨-, hz2⟩, rfl⟩
      exact hz2 (h (show z ∈ c.finiteTrace from hx))
    · intro h z hz
      by_contra hzb
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact Set.disjoint_left.1 (h n) (show pt z ∈ c.trace from hz)
        ⟨z, ⟨mem_closedBall_zero_iff.2 hn, hzb⟩, rfl⟩
  rw [e]
  exact MeasurableSet.iInter fun n => N4_1.measurableSet_disjoint_trace
    (((isCompact_closedBall (0 : ℂ) n).diff isOpen_ball).image hpt)

/-- (e1): the range clause from the decoded prefixes. -/
theorem rangeAt_subset_ball {U : Window} {z : ℂ} {γ : Ray} {R : ℝ}
    (h : ∀ i, (Ray.geometry U z γ i).finiteTrace ⊆ ball (0 : ℂ) R) :
    Ray.rangeAt U z γ ⊆ ball (0 : ℂ) R :=
  iUnion_subset h

/-- The decoded event for (e1) is Borel on prefix sequences. -/
theorem measurableSet_prefixes_in_ball (R : ℝ) :
    MeasurableSet {X : ℕ → Curve | ∀ i, (X i).finiteTrace ⊆ ball (0 : ℂ) R} := by
  have e : {X : ℕ → Curve | ∀ i, (X i).finiteTrace ⊆ ball (0 : ℂ) R} =
      ⋂ i, (fun X : ℕ → Curve => X i) ⁻¹' {c : Curve | c.finiteTrace ⊆ ball (0 : ℂ) R} := by
    ext X
    simp only [mem_setOf_eq, mem_iInter, mem_preimage]
  rw [e]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_finiteTrace_subset_ball R)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1WallGap =====
section

/-! Node 27.1 (board draft, igc-c2), I-e step (e4), arithmetic half. For the ray passage
`Passage.ray U z γ k 0` the offset is `0`. With wall reading `m = e.sign * lam k` and target gap
`0`, the gap equation `0 = offset + j·period k + e.select (-λ) (λ - period k) - m` forces
`j = e.select 0 1`, since `period k ≠ 0` for flowing `k`. So the wall clause of `WallTrial` is
exactly `terminalIndex x (e.select 0 1)`: the passage lands at `x` with the carried argument tending
to `arg (x - pos) + j₀ · fullTurn`, where `j₀ = 0` on the left and `j₀ = 1` on the right. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

theorem period_pos_flowing {k : ℝ} (hk : flowing k) : 0 < period k := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsk := Real.sq_sqrt hk.1.le
  have hc : 0 < chi k := by
    change 0 < 2 / Real.sqrt k - Real.sqrt k / 2
    apply sub_pos.2
    apply (lt_div_iff₀ hs).2
    nlinarith [hk.2]
  exact mul_pos (by positivity : 0 < 2 * Real.pi) hc

theorem offset_ray (U : Window) (z : ℂ) (γ : Ray) (k : ℝ) : (Passage.ray U z γ k 0).offset = 0 := by
  simp [Passage.ray, Passage.fromRay, Passage.project, Passage.logLine]

theorem select_sub_sign (k : ℝ) (e : Side) :
    e.select (-lam k) (lam k - period k) - e.sign * lam k =
      -((e.select (0 : ℤ) 1 : ℤ) : ℝ) * period k := by
  cases e
  · show (if Side.left = Side.left then -lam k else lam k - period k) - (-1) * lam k =
      -(((if Side.left = Side.left then (0 : ℤ) else 1 : ℤ)) : ℝ) * period k
    rw [if_pos (rfl : Side.left = Side.left), if_pos (rfl : Side.left = Side.left)]
    push_cast
    ring
  · show (if Side.right = Side.left then -lam k else lam k - period k) - 1 * lam k =
      -(((if Side.right = Side.left then (0 : ℤ) else 1 : ℤ)) : ℝ) * period k
    have hne : Side.right ≠ Side.left := fun h => Side.noConfusion h
    rw [if_neg hne, if_neg hne]
    push_cast
    ring

/-- (e4), arithmetic half: the wall clause is a terminal index condition with a fixed index. -/
theorem wallGap_iff {k : ℝ} (hk : flowing k) {a : Passage} (ha : a.offset = 0) (x : ℝ) (e : Side) :
    a.wallGap k x (e.sign * lam k) e 0 ↔ a.terminalIndex x (e.select (0 : ℤ) 1) := by
  have hP : period k ≠ 0 := (period_pos_flowing hk).ne'
  constructor
  · rintro ⟨j, hj, hd⟩
    rw [ha, add_sub_assoc, select_sub_sign] at hd
    have h1 : ((j : ℝ) - ((e.select (0 : ℤ) 1 : ℤ) : ℝ)) * period k = 0 := by
      linear_combination -1 * hd
    have h2 : (j : ℝ) = ((e.select (0 : ℤ) 1 : ℤ) : ℝ) :=
      sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hP)
    have h3 : j = e.select (0 : ℤ) 1 := by exact_mod_cast h2
    subst h3
    exact hj
  · intro h
    refine ⟨e.select (0 : ℤ) 1, h, ?_⟩
    rw [ha, add_sub_assoc, select_sub_sign]
    ring

/-- The wall clause of `wallSet`, in terminal index form. -/
theorem ray_wallGap_iff {k : ℝ} (hk : flowing k) (U : Window) (z : ℂ) (γ : Ray) (x : ℝ) (e : Side) :
    (Passage.ray U z γ k 0).wallGap k x (e.sign * lam k) e 0 ↔
      (Passage.ray U z γ k 0).terminalIndex x (e.select (0 : ℤ) 1) :=
  wallGap_iff hk (offset_ray U z γ k) x e

/-- The matched corridor word reads `k − 4` on the landing contacts. This lies in n5_4's window
`(crit k, avoid k)` exactly for flowing `k`. -/
theorem wall_reading_mem {k : ℝ} (hk : flowing k) : crit k < k - 4 ∧ k - 4 < avoid k := by
  unfold crit avoid
  constructor <;> linarith [hk.1, hk.2]

/-- Heights `λ(1 + (k − 4)) = λ − period k`: one full turn of the corridor lift against the wall
reading `λ` (the paper's target reading `s(λ − P)`). -/
theorem lam_one_add_wall {k : ℝ} (hk : 0 < k) : lam k * (1 + (k - 4)) = lam k - period k := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ k = s ^ 2 :=
    ⟨Real.sqrt k, Real.sqrt_pos.2 hk, (Real.sq_sqrt hk.le).symm⟩
  show Real.pi / Real.sqrt (s ^ 2) * (1 + (s ^ 2 - 4)) =
    Real.pi / Real.sqrt (s ^ 2) - 2 * Real.pi * (2 / Real.sqrt (s ^ 2) - Real.sqrt (s ^ 2) / 2)
  rw [Real.sqrt_sq hs0.le]
  have hs1 : s ≠ 0 := hs0.ne'
  field_simp
  try ring

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Tested =====
section

/-! Node 27.1 (board draft, igc-c2), Part A route R2: positivity through the actual conditional joint
graph. InteriorTests (the first conjunct of the premise n25_6) gives, conditionally on the actual
absolute prefix at a stopping time, `o.tested N k J'` for the continuation cut at the inner cap edge,
jointly with the middle-cap field. `tested` includes `Equivalent J' (o.model.experiment N k)`, and
`o.model` is the identity launch. Lib `N15_4.experiment_hit_measure` computes the model mass of a
confined hit event as a chordal probability. So a positive chordal confined landing (n5_4) gives
positive conditional mass for the actual continuation. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem pos_of_equivalent {X : Type} [MeasurableSpace X] {μ ν : Measure X} (h : Equivalent μ ν)
    {S : Set X} (hS : 0 < ν S) : 0 < μ S :=
  pos_iff_ne_zero.2 fun h0 => hS.ne' (h.2 h0)

theorem model_eq_idLaunch (o : Opening) : o.model = N4_6.idLaunch o.word := rfl

/-- The confined hit event of `N15_4.experiment_hit_measure`. -/
def hitSet (K T : Set Sph) : Set Curve := {c | ∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T}

/-- **R2 transfer.** If the chordal model gives a confined hit positive probability, so does every
law `tested` against the identity launch. -/
theorem pos_of_tested {k : ℝ} (hk : 0 < k) {o : Opening} {N : Nest} (hN : N.valid)
    (hw : o.word.ready) {J' : Measure (Curve × Fld N.middle.inside)} (h : o.tested N k J')
    {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T) (hd : Disjoint T N.inner.edge.trace)
    (hpos : 0 < chordal k o.word (hitSet K T)) : 0 < J' (Prod.fst ⁻¹' hitSet K T) := by
  refine pos_of_equivalent h.1 ?_
  have e : (N4_6.idLaunch o.word).experiment N k (Prod.fst ⁻¹' hitSet K T) =
      chordal k o.word (hitSet K T) := N15_4.experiment_hit_measure hk hN hw hK hT hd
  rw [model_eq_idLaunch, e]
  exact hpos

/-- A confined landing is a confined hit of the closed landing set inside the closed confinement. -/
theorem confinedLanding_mem_hitSet {c : Curve} {J : Set ℝ} {T U : Region} {d : Prop}
    (h : ConfinedLanding c J T U d) : c ∈ hitSet (closure (realPt '' J)) (closure T) := by
  obtain ⟨t, ht, hJ, hT, -, -⟩ := h
  exact ⟨t, ⟨ht.1.le, ht.2⟩, subset_closure hJ, hT.trans subset_closure⟩

/-- n5_4's positivity, as the input `hpos` of `pos_of_tested`. -/
theorem pos_hitSet_of_positive {μ : Measure Curve} {J : Set ℝ} {T U : Region} {d : Prop}
    (h : Positive μ {c | ConfinedLanding c J T U d}) :
    0 < μ (hitSet (closure (realPt '' J)) (closure T)) := by
  obtain ⟨B, -, hB, hpos⟩ := h
  exact hpos.trans_le (measure_mono fun c hc => confinedLanding_mem_hitSet (hB hc))

/-- **The conditional joint graph of one cap.** `tested` supplies one measurable decoder `G` of the
middle-cap field that recovers (i) the actual continuation cut at the inner edge, almost surely under
the tested law, (ii) the identity-launch chordal segment, and (iii) the segment of every valid launch
matching the model on the outer cap. (iii) is how a corridor launch and the actual ray share a step
decoder on each cap of the cover. -/
theorem tested_decoder {o : Opening} {N : Nest} {k : ℝ} {J' : Measure (Curve × Fld N.middle.inside)}
    (h : o.tested N k J') :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧ (∀ᵐ x ∂J', G x.2 = x.1) ∧
      (∀ᵐ x ∂paired k o.word, G (o.model.localField N k x.2) = o.model.segment N x.1) ∧
      ∀ B : Launch, B.valid N → o.model.matchesOn N k B →
        ∀ᵐ x ∂paired k B.word, G (B.localField N k x.2) = B.segment N x.1 := by
  obtain ⟨-, G, hG, hJ, hmod, hB⟩ := h
  exact ⟨G, hG, hJ, hmod.1, fun B hBv hBm => (hB B hBv hBm).1⟩

/-- **A fixed decoder recovers the actual continuation.** If a fixed measurable `D` recovers the
identity-launch segment from its local field almost surely under the paired law (the paired graph),
then `D` recovers the actual continuation almost surely under every law tested against that
launch. The existential decoder `G` of `tested` agrees with `D` on the model experiment, hence on
the tested law by absolute continuity. This replaces the per-point `G` by one measurable `D`, as in
the lead's kernel route. -/
theorem decoder_eq_of_tested {k : ℝ} (hk : 0 < k) {o : Opening} {N : Nest} (hN : N.valid)
    (hw : o.word.ready) {J' : Measure (Curve × Fld N.middle.inside)} (h : o.tested N k J')
    {D : Fld N.middle.inside → Curve} (hD : Measurable D)
    (hDmod : ∀ᵐ x ∂paired k o.word,
      D ((N4_6.idLaunch o.word).localField N k x.2) = (N4_6.idLaunch o.word).segment N x.1) :
    ∀ᵐ x ∂J', D x.2 = x.1 := by
  obtain ⟨hEq, G, hG, hJ, hmod, -⟩ := h
  have hf := N4_1.experiment_aemeasurable hN (N4_6.idLaunch_valid hN hw) hk
  have hS : MeasurableSet {p : Curve × Fld N.middle.inside | G p.2 = D p.2} :=
    measurableSet_eq_fun (hG.comp measurable_snd) (hD.comp measurable_snd)
  have hE : ∀ᵐ p ∂(o.model.experiment N k), G p.2 = D p.2 := by
    rw [model_eq_idLaunch, Launch.experiment, ae_map_iff hf hS]
    filter_upwards [hmod.1, hDmod] with x h1 h2
    exact h1.trans h2.symm
  have hJ2 : ∀ᵐ p ∂J', G p.2 = D p.2 := hEq.1.ae_le hE
  filter_upwards [hJ, hJ2] with p h1 h2
  exact h2.symm.trans h1

/-- **Integrating fiberwise decoder identities.** If, for every conditioning value `x` in a
measurable admissible set `A` and every conditional law `ν` passing the test `R`, the decoder
`D x` recovers the curve component of the reading `φ x` almost surely under `ν.map (φ x)`, then
along the disintegration the decoder recovers it almost surely. The reading map and the decoder
are jointly measurable in the conditioning value. -/
theorem ae_decoder_of_conditional {Ω X Y W : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace W] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop} (hC : Conditional P F G R)
    {A : Set X} (hA : MeasurableSet A) {φ : X → Y → Curve × W}
    (hφ : Measurable fun z : X × Y => φ z.1 z.2) {D : X → W → Curve}
    (hD : Measurable fun z : X × W => D z.1 z.2)
    (h : ∀ x ν, R x ν → x ∈ A → ∀ᵐ c ∂ν.map (φ x), D x c.2 = c.1) :
    ∀ᵐ ω ∂P, F ω ∈ A → D (F ω) (φ (F ω) (G ω)).2 = (φ (F ω) (G ω)).1 := by
  have hD' : Measurable fun z : X × Y => D z.1 (φ z.1 z.2).2 :=
    hD.comp (measurable_fst.prodMk (measurable_snd.comp hφ))
  have hE : MeasurableSet {z : X × Y | z.1 ∈ A → D z.1 (φ z.1 z.2).2 = (φ z.1 z.2).1} :=
    MeasurableSet.imp (measurable_fst hA) (measurableSet_eq_fun hD' (measurable_fst.comp hφ))
  refine N1_1.ae_of_conditional hC hE fun x ν hR => ?_
  by_cases hx : x ∈ A
  · have hφx : Measurable (φ x) := hφ.comp (measurable_const.prodMk measurable_id)
    have hDx : Measurable (D x) := hD.comp (measurable_const.prodMk measurable_id)
    have hS : MeasurableSet {c : Curve × W | D x c.2 = c.1} :=
      measurableSet_eq_fun (hDx.comp measurable_snd) measurable_fst
    have := h x ν hR hx
    rw [ae_map_iff hφx.aemeasurable hS] at this
    filter_upwards [this] with y hy _
    exact hy
  · exact Filter.Eventually.of_forall fun y hA' => absurd hA' hx

/-- **Integrating fiberwise decoder identities, a.e.-measurable reading.** As
`ae_decoder_of_conditional`, but the reading map need only be a.e.-measurable for the joint law of
(conditioning value, conditioned variable). The joint law is `(P.map F) ⊗ₘ κ` with `κ = K` a.e.
(`N1_1.map_pair_eq_compProd`), so the reading agrees with a measurable version on almost every
fiber. This is the form available for the ray reading `fromExit`, whose measurability is known
only almost surely (code representatives). -/
theorem ae_decoder_of_conditional_ae {Ω X Y W : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace W] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop} (hC : Conditional P F G R)
    {A : Set X} (hA : MeasurableSet A) {φ : X → Y → Curve × W}
    (hφ : AEMeasurable (fun z : X × Y => φ z.1 z.2) (P.map fun ω => (F ω, G ω)))
    {D : X → W → Curve} (hD : Measurable fun z : X × W => D z.1 z.2)
    (h : ∀ x ν, R x ν → x ∈ A → ∀ᵐ c ∂ν.map (φ x), D x c.2 = c.1) :
    ∀ᵐ ω ∂P, F ω ∈ A → D (F ω) (φ (F ω) (G ω)).2 = (φ (F ω) (G ω)).1 := by
  obtain ⟨K, hG, hR⟩ := hC
  obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
  obtain ⟨φ', hφ', heq⟩ := hφ
  have hfib : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, φ x y = φ' (x, y) := by
    rw [hlaw] at heq
    exact Measure.ae_ae_of_ae_compProd heq
  have hD' : Measurable fun z : X × Y => D z.1 (φ' z).2 :=
    hD.comp (measurable_fst.prodMk (measurable_snd.comp hφ'))
  have hE : MeasurableSet {z : X × Y | z.1 ∈ A → D z.1 (φ' z).2 = (φ' z).1} :=
    MeasurableSet.imp (measurable_fst hA) (measurableSet_eq_fun hD' (measurable_fst.comp hφ'))
  have hmain : ∀ᵐ ω ∂P, (F ω, G ω) ∈ {z : X × Y | z.1 ∈ A → D z.1 (φ' z).2 = (φ' z).1} := by
    refine N1_1.ae_of_given hG hE ?_
    filter_upwards [hR, hfib, hκK] with x hRx hfx hκx
    by_cases hx : x ∈ A
    · have hφx : Measurable fun y => φ' (x, y) := hφ'.comp (measurable_const.prodMk measurable_id)
      have hDx : Measurable (D x) := hD.comp (measurable_const.prodMk measurable_id)
      have hS : MeasurableSet {c : Curve × W | D x c.2 = c.1} :=
        measurableSet_eq_fun (hDx.comp measurable_snd) measurable_fst
      have hmap : (K x).map (φ x) = (K x).map fun y => φ' (x, y) := by
        rw [← hκx]
        exact Measure.map_congr hfx
      have := h x (K x) hRx hx
      rw [hmap, ae_map_iff hφx.aemeasurable hS] at this
      filter_upwards [this] with y hy _
      exact hy
    · exact Filter.Eventually.of_forall fun y hA' => absurd hA' hx
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hG.1.prodMk hG.2.1
  have heqP : ∀ᵐ ω ∂P, φ (F ω) (G ω) = φ' (F ω, G ω) := ae_of_ae_map hFG heq
  filter_upwards [hmain, heqP] with ω hω he hA'
  rw [he]
  exact hω hA'

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Lands =====
section

/-! Node 27.1 (board draft, igc-c2), I-e step (e3): landing from decoded traces. `Curve`s are
reparametrisation classes, so the decoded landing condition is phrased through traces only. Once
the ray is fresh at `s`, the points it visits after `endTime i > s` are exactly the points of later
prefix traces that are not in the `i`-th prefix trace. So shrinking trace differences give
`Ray.lands`. The two trace descriptions (`hfront`, `hgeo`) are deterministic facts about consistent
continuous rays and are discharged separately. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

/-- Consistency forces each stopped ray to agree with the next one up to its own exit. -/
theorem step_of_consistent {V : ℕ → Window} {γ : Ray} (hc : Ray.consistent V γ) (n : ℕ) :
    (γ n).exitTime (V n) ≤ (γ (n + 1)).exitTime (V n) ∧
      ∀ r ≤ (γ n).exitTime (V n), (γ (n + 1)).η r = (γ n).η r := by
  obtain ⟨⟨h1, h2, -⟩, he⟩ := hc n
  set τ := (γ (n + 1)).exitTime (V n) with hτ
  have hη : ∀ r, (γ n).η r = (γ (n + 1)).η (min τ r) := fun r => by
    rw [← he]
    try rfl
  have hle : (γ n).exitTime (V n) ≤ τ := by
    by_contra hlt
    push_neg at hlt
    apply h1
    rw [hη, min_eq_left hlt.le]
    have h3 := h2 τ hlt
    rw [hη, min_self] at h3
    exact h3
  exact ⟨hle, fun r hr => by rw [hη r, min_eq_right (hr.trans hle)]⟩

/-- Consistency along increasing windows makes the end times monotone. -/
theorem exitTime_mono_of_consistent {V : ℕ → Window} {γ : Ray} (hc : Ray.consistent V γ)
    (hV : ∀ n, points (V n) ⊆ points (V (n + 1))) (n : ℕ) :
    (γ n).exitTime (V n) ≤ (γ (n + 1)).exitTime (V (n + 1)) := by
  have hstep := (step_of_consistent hc n).2
  obtain ⟨⟨-, h2, -⟩, -⟩ := hc n
  obtain ⟨⟨h1', -, -⟩, -⟩ := hc (n + 1)
  by_contra hlt
  push_neg at hlt
  apply h1'
  rw [hstep _ hlt.le]
  exact hV n (h2 _ hlt)

/-- `hmono` and `hstep` for the exhauster of a window, from consistency. -/
theorem mono_step_of_consistent {U : Window} {γ : Ray} (hex : Exhausts U (exhauster U))
    (hc : Ray.consistent (exhauster U) γ) :
    Monotone (Ray.endTime U γ) ∧
      ∀ n, ∀ r ≤ Ray.endTime U γ n, (γ (n + 1)).η r = (γ n).η r := by
  have hV : ∀ n, points (exhauster U n) ⊆ points (exhauster U (n + 1)) := fun n =>
    subset_closure.trans (hex.1 n).2.2
  exact ⟨monotone_nat_of_le_succ fun n => exitTime_mono_of_consistent hc hV n,
    fun n => (step_of_consistent hc n).2⟩

/-- `atPoint` reads the first stopped ray that is still alive. -/
theorem atPoint_eq_eta (U : Window) (z : ℂ) (γ : Ray) (t : ℝ) :
    Ray.atPoint U z γ t = (γ (sInf {n | t ≤ Ray.endTime (around U z) γ n})).η t + z := by
  show (γ (sInf {n | t ≤ Ray.endTime (around U z) γ n})).η (min t t) + z = _
  rw [min_self]

/-- One-step agreement along a monotone sequence of end times propagates. -/
theorem eta_agree_of_step {γ : Ray} {T : ℕ → ℝ} (hmono : Monotone T)
    (hstep : ∀ n, ∀ r ≤ T n, (γ (n + 1)).η r = (γ n).η r) {n i : ℕ} (hni : n ≤ i) {r : ℝ}
    (hr : r ≤ T n) : (γ i).η r = (γ n).η r := by
  induction i, hni using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => rw [hstep m r (hr.trans (hmono hnm)), ih]

/-- `hagree` of `geometry_finiteTrace`. -/
theorem atPoint_agree {U : Window} {z : ℂ} {γ : Ray}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r) {i : ℕ}
    {r : ℝ} (hr : r ≤ Ray.endTime (around U z) γ i) : Ray.atPoint U z γ r = (γ i).η r + z := by
  rw [atPoint_eq_eta]
  have hmem : i ∈ {n | r ≤ Ray.endTime (around U z) γ n} := hr
  have h1 := Nat.sInf_le hmem
  have h2 : r ≤ Ray.endTime (around U z) γ (sInf {n | r ≤ Ray.endTime (around U z) γ n}) :=
    Nat.sInf_mem (s := {n | r ≤ Ray.endTime (around U z) γ n}) ⟨i, hmem⟩
  rw [eta_agree_of_step hmono hstep h1 h2]

/-- `hagree` of `front_mem`. -/
theorem atPoint_agree_clock {U : Window} {z : ℂ} {γ : Ray}
    (hmono : Monotone (Ray.endTime (around U z) γ))
    (hstep : ∀ n, ∀ r ≤ Ray.endTime (around U z) γ n, (γ (n + 1)).η r = (γ n).η r) {s : ℝ}
    (hs : Ray.live (around U z) γ s) {r : ℝ} (hr : r ≤ s) :
    Ray.atPoint U z γ r = (Ray.atClock (around U z) γ s).η r + z := by
  have h2 : s ≤ Ray.endTime (around U z) γ (sInf {n | s ≤ Ray.endTime (around U z) γ n}) :=
    Nat.sInf_mem (s := {n | s ≤ Ray.endTime (around U z) γ n}) hs
  rw [atPoint_agree hmono hstep (hr.trans h2)]
  show _ = (γ (sInf {n | s ≤ Ray.endTime (around U z) γ n})).η (min s r) + z
  rw [min_eq_right hr]

/-- `hgeo` of `lands_of_traces`: the `i`-th prefix trace is the start point together with the ray's
points up to `endTime i`, given continuity of the prefix parametrisation and agreement of
`atPoint` with the `i`-th stopped ray up to its exit. -/
theorem geometry_finiteTrace {U : Window} {z : ℂ} {γ : Ray} {i : ℕ}
    (hcont : ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else
      pt ((γ i).η (Ray.endTime (around U z) γ i + Real.log u))) unitInterval)
    (hagree : ∀ r ≤ Ray.endTime (around U z) γ i, Ray.atPoint U z γ r = (γ i).η r + z) :
    (Ray.geometry U z γ i).finiteTrace =
      insert z (Ray.atPoint U z γ '' Iic (Ray.endTime (around U z) γ i)) := by
  set T := Ray.endTime (around U z) γ i with hT
  have htr : (Ray.geometry U z γ i).trace = translate z ''
      ((fun u : ℝ => if u ≤ 0 then pt 0 else pt ((γ i).η (T + Real.log u))) '' unitInterval) := by
    show ((Ray.code (around U z) γ i).map (translate z)).trace = _
    rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate z)]
    congr 1
    exact N30_2Trace.trace_ofFun hcont
  ext q
  show pt q ∈ (Ray.geometry U z γ i).trace ↔ q ∈ insert z (Ray.atPoint U z γ '' Iic T)
  rw [htr, mem_insert_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, hq⟩
    by_cases h0 : u ≤ 0
    · simp only [if_pos h0] at hq
      have h1 : pt (0 + z) = pt q := hq
      exact Or.inl ((OnePoint.coe_injective h1).symm.trans (zero_add z))
    · simp only [if_neg h0] at hq
      have hle : T + Real.log u ≤ T := by
        have := Real.log_nonpos hu.1 hu.2
        linarith
      have h1 : pt ((γ i).η (T + Real.log u) + z) = pt q := hq
      refine Or.inr ⟨T + Real.log u, hle, ?_⟩
      rw [hagree _ hle]
      exact OnePoint.coe_injective h1
  · rintro (hq | ⟨r, hr, rfl⟩)
    · rw [hq]
      refine ⟨pt 0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ?_⟩
      show pt (0 + z) = pt z
      rw [zero_add]
    · have hr' : r ≤ T := hr
      refine ⟨pt ((γ i).η r), ⟨Real.exp (r - T), ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩, ?_⟩
      · show (if Real.exp (r - T) ≤ 0 then pt 0 else pt ((γ i).η (T + Real.log (Real.exp (r - T))))) =
          pt ((γ i).η r)
        rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]
        congr 2
        ring
      · rw [hagree r hr']
        try rfl

/-- `hfront` of `lands_of_traces`, from continuity of the front parametrisation and agreement of
earlier `atPoint`s with the clock ray at `s`. -/
theorem front_mem {U : Window} {z : ℂ} {γ : Ray} {s : ℝ}
    (hcont : ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else
      pt ((Ray.atClock (around U z) γ s).η (s + Real.log u))) unitInterval)
    (hagree : ∀ r ≤ s, Ray.live (around U z) γ r →
      Ray.atPoint U z γ r = (Ray.atClock (around U z) γ s).η r + z) :
    z ∈ (Ray.front U z γ s).finiteTrace ∧
      ∀ r ≤ s, Ray.live (around U z) γ r → Ray.atPoint U z γ r ∈ (Ray.front U z γ s).finiteTrace := by
  have htr : (Ray.front U z γ s).trace = translate z ''
      ((fun u : ℝ => if u ≤ 0 then pt 0 else
        pt ((Ray.atClock (around U z) γ s).η (s + Real.log u))) '' unitInterval) := by
    show (((Ray.atClock (around U z) γ s).prefixTo s).map (translate z)).trace = _
    rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate z)]
    congr 1
    exact N30_2Trace.trace_ofFun hcont
  refine ⟨?_, fun r hr hlive => ?_⟩
  · show pt z ∈ (Ray.front U z γ s).trace
    rw [htr]
    refine ⟨pt 0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, ?_⟩
    show pt (0 + z) = pt z
    rw [zero_add]
  · show pt (Ray.atPoint U z γ r) ∈ (Ray.front U z γ s).trace
    rw [htr, hagree r hr hlive]
    refine ⟨pt ((Ray.atClock (around U z) γ s).η r), ⟨Real.exp (r - s), ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩, rfl⟩
    show (if Real.exp (r - s) ≤ 0 then pt 0 else
        pt ((Ray.atClock (around U z) γ s).η (s + Real.log (Real.exp (r - s))))) =
      pt ((Ray.atClock (around U z) γ s).η r)
    rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp]
    congr 2
    ring

/-- (e3) from traces. -/
theorem lands_of_traces {U : Window} {z : ℂ} {γ : Ray} {w : Sph} {s : ℝ}
    (hfresh : Ray.fresh U z γ s)
    (hfront : z ∈ (Ray.front U z γ s).finiteTrace ∧
      ∀ r ≤ s, Ray.live (around U z) γ r → Ray.atPoint U z γ r ∈ (Ray.front U z γ s).finiteTrace)
    (hgeo : ∀ i, (Ray.geometry U z γ i).finiteTrace =
      insert z (Ray.atPoint U z γ '' Iic (Ray.endTime (around U z) γ i)))
    (htr : ∀ ε > 0, ∃ i, s < Ray.endTime (around U z) γ i ∧ ∀ j,
      (Ray.geometry U z γ j).finiteTrace \ (Ray.geometry U z γ i).finiteTrace ⊆
        {q | sdist (pt q) w < ε}) :
    Ray.lands U z γ w := by
  intro ε hε
  obtain ⟨i, hsi, hi⟩ := htr ε hε
  refine ⟨i, fun t ht hit => ?_⟩
  have hst : s < t := hsi.trans hit
  have hE : t ∈ {t | s ≤ t ∧ Ray.live (around U z) γ t} := ⟨hst.le, ht⟩
  have hnf : Ray.atPoint U z γ t ∉ (Ray.front U z γ s).finiteTrace := hfresh.2.2 t hE hst
  obtain ⟨j, hj⟩ := ht
  have hmem : Ray.atPoint U z γ t ∈ (Ray.geometry U z γ j).finiteTrace := by
    rw [hgeo j]
    exact mem_insert_of_mem _ ⟨t, hj, rfl⟩
  have hnot : Ray.atPoint U z γ t ∉ (Ray.geometry U z γ i).finiteTrace := by
    rw [hgeo i]
    rintro (h | ⟨r, hr, hrt⟩)
    · exact hnf (by rw [h]; exact hfront.1)
    · by_cases hrs : s ≤ r
      · have hrE : r ∈ {t | s ≤ t ∧ Ray.live (around U z) γ t} := ⟨hrs, i, hr⟩
        have hrt' : r = t := hfresh.2.1 hrE hE hrt
        have hr' : r ≤ Ray.endTime (around U z) γ i := hr
        linarith
      · exact hnf (by rw [← hrt]; exact hfront.2 r (not_le.1 hrs).le ⟨i, hr⟩)
  exact hi j ⟨hmem, hnot⟩

/-- **(e3), decoded form.** For a consistent ray along the exhauster, with continuous prefix and
front parametrisations, freshness at `s` and shrinking trace differences give landing. -/
theorem lands_of_decoded {U : Window} {z : ℂ} {γ : Ray} {w : Sph} {s : ℝ}
    (hex : Exhausts (around U z) (exhauster (around U z)))
    (hc : Ray.consistent (exhauster (around U z)) γ)
    (hcont : ∀ i, ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else
      pt ((γ i).η (Ray.endTime (around U z) γ i + Real.log u))) unitInterval)
    (hcontF : ContinuousOn (fun u : ℝ => if u ≤ 0 then pt 0 else
      pt ((Ray.atClock (around U z) γ s).η (s + Real.log u))) unitInterval)
    (hfresh : Ray.fresh U z γ s)
    (htr : ∀ ε > 0, ∃ i, s < Ray.endTime (around U z) γ i ∧ ∀ j,
      (Ray.geometry U z γ j).finiteTrace \ (Ray.geometry U z γ i).finiteTrace ⊆
        {q | sdist (pt q) w < ε}) :
    Ray.lands U z γ w := by
  obtain ⟨hmono, hstep⟩ := mono_step_of_consistent hex hc
  exact lands_of_traces hfresh
    (front_mem hcontF fun r hr _ => atPoint_agree_clock hmono hstep hfresh.1 hr)
    (fun i => geometry_finiteTrace (hcont i) fun r hr => atPoint_agree hmono hstep hr) htr

/-- A stopped admissible ray is prefix regular (continuous, tending to the centre at `−∞`). -/
theorem prefixRegular_of_stopped {e : PlaneRay} {V : Window} (he : e.stoppedAt V)
    (ha : e.admissibleTo (e.exitTime V)) : e ∈ N22_1.PrefixRegular :=
  N22_1.prefixRegular_of_cont (N22_1.continuous_stopped_plane he ha) ha.1.1

/-- Freezing at a time keeps prefix regularity. -/
theorem absolute_mem_prefixRegular {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) :
    e.absolute s ∈ N22_1.PrefixRegular := by
  have hmin : Continuous fun r : ℝ => min s r := continuous_const.min continuous_id
  refine N22_1.prefixRegular_of_cont ?_ ?_
  · obtain ⟨⟨hU, hη⟩, hX⟩ := he.1
    exact ⟨⟨hU.comp hmin, hη.comp hmin⟩, hX.comp hmin⟩
  · refine (N22_1.prefixRegular_tendsto he).congr' ?_
    filter_upwards [eventually_le_atBot s] with u hu
    show e.η u = e.η (min s u)
    rw [min_eq_right hu]

/-- Almost surely every stopped coordinate of a law with exit marginals is prefix regular. -/
theorem ae_prefixRegular_of_exitLaws {U : Window} {J : Measure (MaxPair U)} {p : Seed}
    {m : ℂ → ℝ} {V : ℕ → Window}
    (hlaw : ∀ i, HasLawOn J (fun x => (x.1 i, x.2)) (exitJoint p m (V i) U))
    (hspec : ∀ i, ExitPrescription p m (V i) (exitJoint p m (V i) U)) :
    ∀ᵐ x ∂J, ∀ i, x.1 i ∈ N22_1.PrefixRegular := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ z ∂exitJoint p m (V i) U, z.1 ∈ N22_1.PrefixRegular := by
    filter_upwards [(hspec i).2.1] with z hz
    exact prefixRegular_of_stopped hz.1 hz.2.1
  rw [← (hlaw i).2] at h
  exact ae_of_ae_map (hlaw i).1 (p := fun z : ExitPair U => z.1 ∈ N22_1.PrefixRegular) h

/-- **(e3), regular form.** `lands_of_decoded` with the continuity inputs supplied by prefix
regularity of every stopped coordinate (almost sure, `ae_prefixRegular_of_exitLaws`). -/
theorem lands_of_regular {U : Window} {z : ℂ} {γ : Ray} {w : Sph} {s : ℝ}
    (hex : Exhausts (around U z) (exhauster (around U z)))
    (hc : Ray.consistent (exhauster (around U z)) γ) (hreg : ∀ i, γ i ∈ N22_1.PrefixRegular)
    (hfresh : Ray.fresh U z γ s)
    (htr : ∀ ε > 0, ∃ i, s < Ray.endTime (around U z) γ i ∧ ∀ j,
      (Ray.geometry U z γ j).finiteTrace \ (Ray.geometry U z γ i).finiteTrace ⊆
        {q | sdist (pt q) w < ε}) :
    Ray.lands U z γ w :=
  lands_of_decoded hex hc
    (fun i => (N22_1.continuous_prefixFun (hreg i) _).continuousOn)
    (N22_1.continuous_prefixFun (absolute_mem_prefixRegular
      (hreg (sInf {n | s ≤ Ray.endTime (around U z) γ n})) s) s).continuousOn
    hfresh htr

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Assembly =====
section

/-! Node 27.1 (board draft, igc-c2): assembly. Part A (small symmetric WallTrial) and Part B
(ShrinkingTrials) are combined into the frozen statement. The final `n27_1_of` takes the five
exact premises once Parts A and B are proved from them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem n27_1_of_parts {k : ℝ}
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hB : ShrinkingTrials k) : Goal k :=
  ⟨wallTrial_of_small hA, hB⟩

/-- The current reduction: 27.1 follows from small symmetric wall trials (Part A, whose remaining
inputs are I-c…I-f for `wallTrial_of_fieldRoute`) and the Part B interface `EventLower`
(S-c, H0 and the per-cap estimate (L1′_H0)). Intermediate only, not a root premise. -/
theorem n27_1_of_eventLower {k : ℝ}
    (hA : ∀ (e : Side) (δ : ℝ), 0 < δ → δ ≤ 2 → WallTrial k e (Ioo (-δ) δ))
    (hB : EventLower k) : Goal k :=
  n27_1_of_parts hA (shrinkingTrials_of_eventLower hB)

/-- **I-e reduction.** Membership in `wallSet` from the decoded clauses: e1 in prefix form
(`N27_1Range`), e2 (fresh), e3 (lands), and e4 in terminal-index form (`N27_1WallGap`). -/
theorem mem_wallSet_of {k : ℝ} (hk : flowing k) {e : Side} {J : Set ℝ}
    {y : MaxPair (around hWin Complex.I)}
    (h1 : ∀ i, (Ray.geometry hWin Complex.I y.1 i).finiteTrace ⊆ Metric.ball (0 : ℂ) 2)
    (h2 : ∃ s, Ray.fresh hWin Complex.I y.1 s) {x : ℝ} (hx : x ∈ J) (hx2 : |x| < 2)
    (h3 : Ray.lands hWin Complex.I y.1 (realPt x))
    (h4 : (Passage.ray hWin Complex.I y.1 k 0).terminalIndex x (e.select (0 : ℤ) 1)) :
    y ∈ wallSet k e J :=
  ⟨rangeAt_subset_ball h1, h2, x, hx, hx2, h3,
    (ray_wallGap_iff hk hWin Complex.I y.1 x e).2 h4⟩

/-- **(e3) under the wall law.** Almost surely, freshness at `s` and shrinking decoded trace
differences around `w` give landing at `w` (consistency and prefix regularity are almost sure). -/
theorem ae_lands_of_decoded (h22 : H22) {k : ℝ} (hk : flowing k) (m : ℝ) :
    ∀ᵐ y ∂maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => m), ∀ (s : ℝ) (w : Sph),
      Ray.fresh hWin Complex.I y.1 s →
      (∀ ε > 0, ∃ i, s < Ray.endTime (around hWin Complex.I) y.1 i ∧ ∀ j,
        (Ray.geometry hWin Complex.I y.1 j).finiteTrace \
          (Ray.geometry hWin Complex.I y.1 i).finiteTrace ⊆ {q | sdist (pt q) w < ε}) →
      Ray.lands hWin Complex.I y.1 w := by
  have hp := flow_good' hk
  have hU := properData_aroundI m
  have hex := exhausts_exhauster h22 hp hU
  obtain ⟨-, hcons, hlaw⟩ := maximal_spec h22 hp hU
  have hreg := ae_prefixRegular_of_exitLaws hlaw fun i => exitJoint_spec h22 hp hU (hex.1 i).1
  filter_upwards [hcons, hreg] with y hc hr s w hf htr
  exact lands_of_regular hex hc hr hf htr

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1OpeningLift =====
section

/-! Node 27.1 (board draft, igc-c2): the opening's argument lifts on small nests.

A `DiskWindow.Opening` is the Möbius map `o.f w = P·(w − z)/(w − z̄)` with `P = cis a.w · z̄/z` and
`Im z > 8R`. On the closed ball of radius `3R`, `w/z` and `w/z̄` have modulus `< 3/8`, so
`o.f w / cis a.w = (1 − w/z)/(1 − w/z̄)` and `o.f′ w / o.f′ 0 = 1/(1 − w/z̄)²` have positive real
part. That gives explicit continuous lifts based at `0`, the `sameBranch` specifications that
`InteriorTests` reads (`sameBranch_f_spec`, `sameBranch_df_spec`) on every nest whose closed
outer cap lies in that ball. The cap-chain admissible family is restricted to such nests; the
restriction costs nothing, since steps are local at the tip.

`o.f` maps the open upper half-plane minus `z` into the punctured unit disc (`f_mem_puncDisc`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem argOf_cis' (u : ℝ) : ArgOf u (cis u) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  have h : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u
  rw [h, Complex.ofReal_one, one_mul]

theorem argOf_arg' {z : ℂ} (hz : z ≠ 0) : ArgOf (Complex.arg z) z :=
  ⟨hz, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

/-- Two small perturbations of `1`: their ratio has positive real part. -/
theorem re_ratio_pos {a b : ℂ} (ha : ‖a‖ < 3 / 8) (hb : ‖b‖ < 3 / 8) :
    0 < ((1 - a) / (1 - b)).re := by
  have hb1 : 1 - b ≠ 0 := by
    intro h
    have hb' : b = 1 := by linear_combination -h
    rw [hb', norm_one] at hb; norm_num at hb
  have hn : 0 < Complex.normSq (1 - b) := Complex.normSq_pos.2 hb1
  have h1 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm a) ha)
  have h2 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm a) ha)
  have h3 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm b) hb)
  have h4 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm b) hb)
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hn
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  nlinarith [mul_pos (by linarith : (0:ℝ) < 3/8 - a.im) (by linarith : (0:ℝ) < 3/8 - b.im),
    mul_pos (by linarith : (0:ℝ) < 3/8 + a.im) (by linarith : (0:ℝ) < 3/8 + b.im),
    mul_pos (by linarith : (0:ℝ) < 1 - a.re - 5/8) (by linarith : (0:ℝ) < 1 - b.re - 5/8)]

/-- A small perturbation of `1`: the reciprocal of its square has positive real part. -/
theorem re_inv_sq_pos {b : ℂ} (hb : ‖b‖ < 3 / 8) : 0 < (1 / (1 - b) ^ 2).re := by
  have hb1 : 1 - b ≠ 0 := by
    intro h
    have hb' : b = 1 := by linear_combination -h
    rw [hb', norm_one] at hb; norm_num at hb
  have hn : 0 < Complex.normSq ((1 - b) ^ 2) := Complex.normSq_pos.2 (pow_ne_zero 2 hb1)
  have h3 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm b) hb)
  have h4 := abs_lt.1 (lt_of_le_of_lt (Complex.abs_im_le_norm b) hb)
  rw [one_div, Complex.inv_re]
  apply div_pos _ hn
  simp only [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im]
  nlinarith [mul_pos (by linarith : (0:ℝ) < 3/8 - b.im) (by linarith : (0:ℝ) < 3/8 + b.im),
    mul_pos (by linarith : (0:ℝ) < 1 - b.re - 5/8) (by linarith : (0:ℝ) < 1 - b.re - 5/8)]

namespace OpeningLift

variable (o : Opening)

theorem z_ne_zero (hz : 0 < o.z.im) : o.z ≠ 0 := by
  intro h; rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz

theorem star_z_ne_zero (hz : 0 < o.z.im) : star o.z ≠ 0 := by
  rw [Ne, star_eq_zero]; exact z_ne_zero o hz

theorem norm_div_lt (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) {w : ℂ} (hw : ‖w‖ ≤ 3 * o.R) :
    ‖w / o.z‖ < 3 / 8 ∧ ‖w / star o.z‖ < 3 / 8 := by
  have hzn : 8 * o.R < ‖o.z‖ := lt_of_lt_of_le hz ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hpos : 0 < ‖o.z‖ := by linarith
  have key : ‖w‖ / ‖o.z‖ < 3 / 8 := by rw [div_lt_iff₀ hpos]; nlinarith
  exact ⟨by rw [norm_div]; exact key, by rw [norm_div, Complex.star_def, Complex.norm_conj]; exact key⟩

theorem ne_star_of_small {w : ℂ} (hz : 0 < o.z.im) (hb : ‖w / star o.z‖ < 3 / 8) :
    w ≠ star o.z := by
  intro h
  rw [h, div_self (star_z_ne_zero o hz), norm_one] at hb; norm_num at hb

/-- The opening as `cis a.w` times a ratio of perturbations of `1`. -/
theorem f_eq_ratio (hz : 0 < o.z.im) {w : ℂ} (hw : w ≠ star o.z) :
    o.f w = cis o.a.w * ((1 - w / o.z) / (1 - w / star o.z)) := by
  have h1 := z_ne_zero o hz
  have h2 := star_z_ne_zero o hz
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hw
  have h5 : star o.z - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  simp only [Opening.f, Opening.poleImage]
  field_simp
  try ring

theorem hasDerivAt_f {w : ℂ} (hw : w ≠ star o.z) :
    HasDerivAt o.f (o.poleImage * (o.z - star o.z) / (w - star o.z) ^ 2) w := by
  have h := (((hasDerivAt_id' w).sub_const o.z).const_mul o.poleImage).div
    ((hasDerivAt_id' w).sub_const (star o.z)) (sub_ne_zero.2 hw)
  have hval : (o.poleImage * 1 * (w - star o.z) - o.poleImage * (w - o.z) * 1) /
      (w - star o.z) ^ 2 = o.poleImage * (o.z - star o.z) / (w - star o.z) ^ 2 := by ring
  exact h.congr_deriv hval

theorem deriv_f_eq (hz : 0 < o.z.im) {w : ℂ} (hw : w ≠ star o.z) :
    deriv o.f w = deriv o.f 0 * (1 / (1 - w / star o.z) ^ 2) := by
  have h0 : (0 : ℂ) ≠ star o.z := Ne.symm (star_z_ne_zero o hz)
  have h2 := star_z_ne_zero o hz
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hw
  have h5 : star o.z - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  rw [(hasDerivAt_f o hw).deriv, (hasDerivAt_f o h0).deriv]
  field_simp
  try ring

/-- `o.f′(0)` has argument `a.w + π/2`. -/
theorem argOf_deriv_f_zero (hz : 0 < o.z.im) :
    ArgOf (o.a.w + π / 2) (deriv o.f 0) := by
  have h0 : (0 : ℂ) ≠ star o.z := Ne.symm (star_z_ne_zero o hz)
  have h1 := z_ne_zero o hz
  have h2 := star_z_ne_zero o hz
  have hns : 0 < Complex.normSq o.z := Complex.normSq_pos.2 h1
  have hc : 0 < 2 * o.z.im / Complex.normSq o.z := div_pos (by linarith) hns
  have hI : cis (π / 2) = Complex.I := by
    unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hval : deriv o.f 0 =
      cis o.a.w * (cis (π / 2) * ((2 * o.z.im / Complex.normSq o.z : ℝ) : ℂ)) := by
    rw [(hasDerivAt_f o h0).deriv, hI]
    simp only [Opening.poleImage]
    have hsub : o.z - star o.z = (2 * o.z.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.star_def] <;> ring
    have hmul : o.z * star o.z = (Complex.normSq o.z : ℂ) := by
      rw [Complex.star_def]; exact Complex.mul_conj o.z
    rw [hsub]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← hmul]
    field_simp
    try ring
  rw [hval]
  have := N29_1.argOf_product (argOf_cis' o.a.w)
    (N29_1.argOf_product (argOf_cis' (π / 2)) (N4_5X.argOf_pos hc))
  rwa [add_zero] at this

/-- The explicit lift of `arg o.f`. -/
def liftF (w : ℂ) : ℝ := o.a.w + Complex.arg ((1 - w / o.z) / (1 - w / star o.z))

/-- The explicit lift of `arg o.f′`. -/
def liftDF (w : ℂ) : ℝ := o.a.w + π / 2 + Complex.arg (1 / (1 - w / star o.z) ^ 2)

/-- **The explicit lift of `arg o.f` on a small set.** -/
theorem exists_lift_f (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) {K : Set ℂ}
    (hK : K ⊆ closedBall 0 (3 * o.R)) :
    ContinuousOn (liftF o) K ∧ liftF o 0 = o.a.w ∧ ∀ w ∈ K, ArgOf (liftF o w) (o.f w) := by
  have hz0 : 0 < o.z.im := by linarith
  have hsmall : ∀ w ∈ K, ‖w / o.z‖ < 3 / 8 ∧ ‖w / star o.z‖ < 3 / 8 := fun w hw =>
    norm_div_lt o hR hz (by simpa using hK hw)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨ha, hb⟩ := hsmall w hw
    have hden : 1 - w / star o.z ≠ 0 := by
      intro h
      have : w / star o.z = 1 := by linear_combination -h
      rw [this, norm_one] at hb; norm_num at hb
    have hslit : (1 - w / o.z) / (1 - w / star o.z) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (re_ratio_pos ha hb))
    have hc : ContinuousAt (fun w : ℂ => (1 - w / o.z) / (1 - w / star o.z)) w :=
      (continuousAt_const.sub (continuousAt_id.div_const _)).div
        (continuousAt_const.sub (continuousAt_id.div_const _)) hden
    exact (continuousAt_const.add
      ((Complex.continuousAt_arg hslit).comp_of_eq hc rfl)).continuousWithinAt
  · simp [liftF]
  · intro w hw
    obtain ⟨ha, hb⟩ := hsmall w hw
    have hne : (1 - w / o.z) / (1 - w / star o.z) ≠ 0 := by
      intro h; have := re_ratio_pos ha hb; rw [h, Complex.zero_re] at this
      exact lt_irrefl 0 this
    rw [f_eq_ratio o hz0 (ne_star_of_small o hz0 hb)]
    exact N29_1.argOf_product (argOf_cis' _) (argOf_arg' hne)

/-- **The lift of `arg o.f′` on a small set.** -/
theorem exists_lift_df (hR : 0 < o.R) (hz : 8 * o.R < o.z.im) {K : Set ℂ}
    (hK : K ⊆ closedBall 0 (3 * o.R)) :
    ContinuousOn (liftDF o) K ∧ liftDF o 0 = o.a.w + π / 2 ∧
      ∀ w ∈ K, ArgOf (liftDF o w) (deriv o.f w) := by
  have hz0 : 0 < o.z.im := by linarith
  have hsmall : ∀ w ∈ K, ‖w / o.z‖ < 3 / 8 ∧ ‖w / star o.z‖ < 3 / 8 := fun w hw =>
    norm_div_lt o hR hz (by simpa using hK hw)
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨-, hb⟩ := hsmall w hw
    have hden : (1 - w / star o.z) ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 fun h => ?_
      have : w / star o.z = 1 := by linear_combination -h
      rw [this, norm_one] at hb; norm_num at hb
    have hslit : 1 / (1 - w / star o.z) ^ 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.2 (Or.inl (re_inv_sq_pos hb))
    have hc : ContinuousAt (fun w : ℂ => 1 / (1 - w / star o.z) ^ 2) w :=
      continuousAt_const.div ((continuousAt_const.sub (continuousAt_id.div_const _)).pow 2) hden
    exact (continuousAt_const.add
      ((Complex.continuousAt_arg hslit).comp_of_eq hc rfl)).continuousWithinAt
  · simp [liftDF]
  · intro w hw
    obtain ⟨-, hb⟩ := hsmall w hw
    have hne : 1 / (1 - w / star o.z) ^ 2 ≠ 0 := by
      intro h; have := re_inv_sq_pos hb; rw [h, Complex.zero_re] at this
      exact lt_irrefl 0 this
    rw [deriv_f_eq o hz0 (ne_star_of_small o hz0 hb)]
    exact N29_1.argOf_product (argOf_deriv_f_zero o hz0) (argOf_arg' hne)

/-- **`sameBranch` of the opening is a continuous lift, on a small nest.** -/
theorem sameBranch_f_spec (N : Nest) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ContinuousOn (Opening.sameBranch N o.f o.a.w) (closure (points N.outer.inside)) ∧
      Opening.sameBranch N o.f o.a.w 0 = o.a.w ∧
      ∀ w ∈ closure (points N.outer.inside), ArgOf (Opening.sameBranch N o.f o.a.w w) (o.f w) :=
  by
    have h := Classical.epsilon_spec (p := fun l : ℂ → ℝ =>
      ContinuousOn l (closure (points N.outer.inside)) ∧ l 0 = o.a.w ∧
        ∀ z ∈ closure (points N.outer.inside), ArgOf (l z) (o.f z))
      ⟨liftF o, exists_lift_f o hR hz hK⟩
    exact h

/-- **`sameBranch` of the opening's derivative is a continuous lift, on a small nest.** -/
theorem sameBranch_df_spec (N : Nest) (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ContinuousOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2))
        (closure (points N.outer.inside)) ∧
      Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) 0 = o.a.w + π / 2 ∧
      ∀ w ∈ closure (points N.outer.inside),
        ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w) (deriv o.f w) :=
  by
    have h := Classical.epsilon_spec (p := fun l : ℂ → ℝ =>
      ContinuousOn l (closure (points N.outer.inside)) ∧ l 0 = o.a.w + π / 2 ∧
        ∀ z ∈ closure (points N.outer.inside), ArgOf (l z) (deriv o.f z))
      ⟨liftDF o, exists_lift_df o hR hz hK⟩
    exact h

/-- **The opening maps the upper half-plane minus `z` into the punctured disc.** -/
theorem f_mem_puncDisc (hz : 0 < o.z.im) {w : ℂ} (hw : 0 < w.im) (hwz : w ≠ o.z) :
    o.f w ∈ ball (0 : ℂ) 1 \ {0} := by
  have h1 := z_ne_zero o hz
  have h2 := star_z_ne_zero o hz
  have hws : w ≠ star o.z := by
    intro h; have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hws
  have h4 : w - o.z ≠ 0 := sub_ne_zero.2 hwz
  have hP : ‖o.poleImage‖ = 1 := by
    simp only [Opening.poleImage, cis]
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.star_def, Complex.norm_conj,
      one_mul, div_self (norm_ne_zero_iff.2 h1)]
  have hlt : ‖w - o.z‖ < ‖w - star o.z‖ := by
    have hsq : ‖w - o.z‖ ^ 2 < ‖w - star o.z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      nlinarith [mul_pos hw hz]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    show ‖o.poleImage * (w - o.z) / (w - star o.z)‖ < 1
    rw [norm_div, norm_mul, hP, one_mul, div_lt_one (norm_pos_iff.2 h3)]
    exact hlt
  · show o.poleImage * (w - o.z) / (w - star o.z) ∉ ({0} : Set ℂ)
    rw [mem_singleton_iff]
    exact div_ne_zero (mul_ne_zero (fun h => by rw [h, norm_zero] at hP; norm_num at hP) h4) h3

/-- **The opening maps the closed upper half-plane into the closed disc.** -/
theorem norm_f_le_one (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) : ‖o.f w‖ ≤ 1 := by
  have h1 := z_ne_zero o hz
  have hws : w ≠ star o.z := by
    intro h; have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hws
  have hP : ‖o.poleImage‖ = 1 := by
    simp only [Opening.poleImage, cis]
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.star_def, Complex.norm_conj,
      one_mul, div_self (norm_ne_zero_iff.2 h1)]
  have hle : ‖w - o.z‖ ≤ ‖w - star o.z‖ := by
    have hsq : ‖w - o.z‖ ^ 2 ≤ ‖w - star o.z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      nlinarith [mul_nonneg hw hz.le]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  show ‖o.poleImage * (w - o.z) / (w - star o.z)‖ ≤ 1
  rw [norm_div, norm_mul, hP, one_mul, div_le_one (norm_pos_iff.2 h3)]
  exact hle

/-- The opening map is continuous at every point of the closed upper half-plane. -/
theorem continuousAt_f (hz : 0 < o.z.im) {w : ℂ} (hw : 0 ≤ w.im) : ContinuousAt o.f w := by
  have hws : w - star o.z ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this; linarith
  show ContinuousAt (fun w : ℂ => o.poleImage * (w - o.z) / (w - star o.z)) w
  exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
    (continuousAt_id.sub continuousAt_const) hws

/-- The pole image is nonzero. -/
theorem poleImage_ne_zero (hz : 0 < o.z.im) : o.poleImage ≠ 0 := by
  unfold Opening.poleImage
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (star_z_ne_zero o hz)) (z_ne_zero o hz)

/-- The opening inverse is continuous off the pole image. -/
theorem continuousAt_inv {v : ℂ} (hv : v ≠ o.poleImage) : ContinuousAt o.inv v := by
  show ContinuousAt (fun v => (v * star o.z - o.poleImage * o.z) / (v - o.poleImage)) v
  exact ((continuousAt_id.mul continuousAt_const).sub continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hv)

/-- **The opening map undoes its inverse** off the pole image (map-back of decoded segments). -/
theorem f_inv (hz : 0 < o.z.im) {v : ℂ} (hv : v ≠ o.poleImage) : o.f (o.inv v) = v := by
  have hP : o.poleImage ≠ 0 := poleImage_ne_zero o hz
  have hvP : v - o.poleImage ≠ 0 := sub_ne_zero.2 hv
  have hD : star o.z - o.z ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h'
    linarith
  have h1 : o.inv v - o.z = v * (star o.z - o.z) / (v - o.poleImage) := by
    rw [eq_div_iff hvP]
    unfold Opening.inv
    rw [sub_mul, div_mul_cancel₀ _ hvP]
    ring
  have h2 : o.inv v - star o.z = o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
    rw [eq_div_iff hvP]
    unfold Opening.inv
    rw [sub_mul, div_mul_cancel₀ _ hvP]
    ring
  have hfe : o.f (o.inv v) = o.poleImage * (o.inv v - o.z) / (o.inv v - star o.z) := rfl
  rw [hfe, h1, h2]
  field_simp
  try ring

/-- The opening map sends the open lower half-plane (minus the conjugate pole) outside the closed
disc. -/
theorem one_lt_norm_f (hz : 0 < o.z.im) {w : ℂ} (hw : w.im < 0) (hws : w ≠ star o.z) :
    1 < ‖o.f w‖ := by
  have h1 := z_ne_zero o hz
  have h3 : w - star o.z ≠ 0 := sub_ne_zero.2 hws
  have hP : ‖o.poleImage‖ = 1 := by
    simp only [Opening.poleImage, cis]
    rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.star_def, Complex.norm_conj,
      one_mul, div_self (norm_ne_zero_iff.2 h1)]
  have hlt : ‖w - star o.z‖ < ‖w - o.z‖ := by
    have hsq : ‖w - star o.z‖ ^ 2 < ‖w - o.z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      nlinarith [mul_pos (neg_pos.2 hw) hz]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  show 1 < ‖o.poleImage * (w - o.z) / (w - star o.z)‖
  rw [norm_div, norm_mul, hP, one_mul, one_lt_div (norm_pos_iff.2 h3)]
  exact hlt

/-- **The inverse opening map lands in the closed upper half-plane** on the closed disc minus the
pole image. -/
theorem im_inv_nonneg (hz : 0 < o.z.im) {v : ℂ} (hv1 : ‖v‖ ≤ 1) (hv : v ≠ o.poleImage) :
    0 ≤ (o.inv v).im := by
  have hP : o.poleImage ≠ 0 := poleImage_ne_zero o hz
  have hvP : v - o.poleImage ≠ 0 := sub_ne_zero.2 hv
  have hD : star o.z - o.z ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h'
    linarith
  have h2 : o.inv v - star o.z = o.poleImage * (star o.z - o.z) / (v - o.poleImage) := by
    rw [eq_div_iff hvP]
    unfold Opening.inv
    rw [sub_mul, div_mul_cancel₀ _ hvP]
    ring
  have hws : o.inv v ≠ star o.z := by
    intro h
    have h0 : o.inv v - star o.z = 0 := sub_eq_zero.2 h
    rw [h2] at h0
    exact div_ne_zero (mul_ne_zero hP hD) hvP h0
  by_contra hneg
  have hlt : 1 < ‖o.f (o.inv v)‖ := one_lt_norm_f o hz (not_le.1 hneg) hws
  rw [f_inv o hz hv] at hlt
  linarith

end OpeningLift

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CurveSplit =====
section

/-! Node 27.1 (board draft, igc-c2): curve algebra for the stop-to-stop recursion (P4).

The cap chain's decoded prefixes satisfy `cut_{n+1} = joinC (cut_n, segment_n)`. This file has the
generic pieces:
- `ofFun_congr_I`: `Curve.ofFun` depends only on the values on `[0,1]`;
- `run_part0`: the clock of a prefix is the scaled clock;
- `part_suffix_prefix`: a suffix of a prefix is a part;
- `joinC_prefix_split`: a prefix splits as the join of two consecutive parts (`N1_1J.joinC_part`
  applied to the longer prefix);
- `suffixRaw`, `part_suffix_eq`, `firstTime_ofRaw_set`, `part_ofRaw_Phi`, `through_suffix`,
  `firstTime_eq_suffix`: first hits and cuts of a suffix through the clock reparametrisation `Phi`;
- `through_join`: the stop-to-stop recursion `c.through E₂ = joinC (c.through E₁, tail.through E₂)`. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CurveSplit

local notation "I" => unitInterval

theorem ofFun_congr_I {f g : ℝ → Sph} (h : ∀ u : I, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  have e : (fun p : RawCurve => ∀ u : I, p u = f u) = (fun p => ∀ u : I, p u = g u) := by
    funext p
    apply propext
    exact forall_congr' fun u => by rw [h u]
  show Curve.ofRaw (Classical.epsilon (fun p : RawCurve => ∀ u : I, p u = f u)) =
    Curve.ofRaw (Classical.epsilon (fun p : RawCurve => ∀ u : I, p u = g u))
  exact congrArg (fun P => Curve.ofRaw (Classical.epsilon P)) e

theorem run_of_mem (c : Curve) {x : ℝ} (hx : x ∈ I) : c.run x = c.rep ⟨x, hx⟩ := by
  unfold Curve.run
  rw [dif_pos hx]

theorem run_part0 (c : Curve) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ I) :
    (c.part 0 t).run x = c.run (t * x) := by
  rw [run_of_mem _ hx, run_of_mem c (unitInterval.mul_mem ht hx), N1_1.rep_part c ht]
  try rfl

/-- **A suffix of a prefix is a part.** -/
theorem part_suffix_prefix (c : Curve) {t v : ℝ} (ht : t ∈ I) (hv : v ∈ I) :
    (c.part 0 t).part v 1 = c.part (t * v) t := by
  show Curve.ofFun (fun s => (c.part 0 t).run (v + (1 - v) * s)) =
    Curve.ofFun (fun s => c.run (t * v + (t - t * v) * s))
  apply ofFun_congr_I
  intro u
  show (c.part 0 t).run (v + (1 - v) * (u : ℝ)) = c.run (t * v + (t - t * v) * u)
  have hw : v + (1 - v) * (u : ℝ) ∈ I :=
    Set.mem_Icc.2 ⟨by nlinarith [u.2.1, u.2.2, hv.1, hv.2], by nlinarith [u.2.1, u.2.2, hv.1, hv.2]⟩
  have he : t * v + (t - t * v) * (u : ℝ) = t * (v + (1 - v) * u) := by ring
  rw [he, run_part0 c ht hw]

/-- **A prefix splits as the join of two consecutive parts.** -/
theorem joinC_prefix_split (c : Curve) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hL : 0 < N1_1.Lc (c.part 0 t)) (h1 : c.run s ≠ c.run t) :
    N1_1J.joinC (c.part 0 s, c.part s t) = c.part 0 t := by
  have ht0 : 0 < t := hs.trans hst
  have htI : t ∈ I := ⟨ht0.le, ht⟩
  have hq : s / t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hs ht0, (div_lt_one ht0).2 hst⟩
  have hqI : s / t ∈ I := ⟨hq.1.le, hq.2.le⟩
  have hts : t * (s / t) = s := by field_simp [ht0.ne']
  have e1 : (c.part 0 t).part 0 (s / t) = c.part 0 s := by
    rw [N1_1.part_part c htI hqI, hts]
  have e2 : (c.part 0 t).part (s / t) 1 = c.part s t := by
    rw [part_suffix_prefix c htI hqI, hts]
  have hrun : (c.part 0 t).run (s / t) ≠ (c.part 0 t).run 1 := by
    rw [run_part0 c htI hqI, run_part0 c htI unitInterval.one_mem, hts, mul_one]
    exact h1
  have h := N1_1J.joinC_part (c.part 0 t) hq hL hrun
  rwa [e1, e2] at h

/-- **First hit of a set through the clock reparametrisation** (`N15_1.firstTime_ofRaw` for a
general target set `E` instead of a point). -/
theorem firstTime_ofRaw_set {p : RawCurve} (hL : 0 < Curve.clock p 1) {E : Set Sph} {t₀ : I}
    (hx : p t₀ ∈ E) (hmin : ∀ t : I, p t ∈ E → t₀ ≤ t) :
    (Curve.ofRaw p).firstTime E = N4_3Rep.Phi p t₀ := by
  unfold Curve.firstTime
  have hmem : (N4_3Rep.Phi p t₀ : ℝ) ∈
      insert (1 : ℝ) {y ∈ unitInterval | (Curve.ofRaw p).run y ∈ E} :=
    Or.inr ⟨(N4_3Rep.Phi p t₀).2, by rw [N15_1.run_ofRaw_Phi hL]; exact hx⟩
  have hlb : BddBelow (insert (1 : ℝ) {y ∈ unitInterval | (Curve.ofRaw p).run y ∈ E}) := by
    refine ⟨0, ?_⟩
    rintro y (rfl | ⟨hy, -⟩)
    · exact zero_le_one
    · exact hy.1
  apply le_antisymm (csInf_le hlb hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro y (rfl | ⟨hy, hyx⟩)
  · exact (N4_3Rep.Phi p t₀).2.2
  · obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj p hL ⟨y, hy⟩
    have hpw : p w ∈ E := by rw [← N15_1.run_ofRaw_Phi hL, hw]; exact hyx
    have h := N4_3Rep.Phi_mono p (hmin w hpw)
    rw [hw] at h
    exact h

theorem continuous_Phi (p : RawCurve) : Continuous (N4_3Rep.Phi p) := by
  unfold N4_3Rep.Phi
  exact continuous_projIcc.comp ((N4_3Rep.continuous_clock p).div_const _)

/-- **The prefix of a reparametrised curve.** Cutting `ofRaw p` at the clock time `Phi p t₀` gives
the raw restriction of `p` to `[0, t₀]` (through `N6_3.ofRaw_comp_mono`). -/
theorem part_ofRaw_Phi {p : RawCurve} (hL : 0 < Curve.clock p 1) {t₀ : I}
    (ht : 0 < Curve.clock p t₀) :
    (Curve.ofRaw p).part 0 (N4_3Rep.Phi p t₀) = Curve.ofRaw (N1_1.scaleRaw p t₀) := by
  have hΦ : (0 : ℝ) < N4_3Rep.Phi p t₀ := by
    rw [N4_3Rep.Phi_coe p hL]
    exact div_pos ht hL
  have hle : ∀ u : I, N4_3Rep.Phi p (N1_1.scaleI t₀ u) ≤ N4_3Rep.Phi p t₀ := fun u =>
    N4_3Rep.Phi_mono p (show N1_1.scaleI t₀ u ≤ t₀ from mul_le_of_le_one_right t₀.2.1 u.2.2)
  let ψ : I → I := fun u =>
    ⟨(N4_3Rep.Phi p (N1_1.scaleI t₀ u) : ℝ) / N4_3Rep.Phi p t₀,
      div_nonneg (N4_3Rep.Phi p (N1_1.scaleI t₀ u)).2.1 hΦ.le, (div_le_one hΦ).2 (hle u)⟩
  have hsc : Continuous (N1_1.scaleI t₀) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hc : Continuous ψ :=
    ((continuous_subtype_val.comp ((continuous_Phi p).comp hsc)).div_const _).subtype_mk _
  have hm : Monotone ψ := fun u v huv => by
    show (N4_3Rep.Phi p (N1_1.scaleI t₀ u) : ℝ) / N4_3Rep.Phi p t₀ ≤
      (N4_3Rep.Phi p (N1_1.scaleI t₀ v) : ℝ) / N4_3Rep.Phi p t₀
    have h := N4_3Rep.Phi_mono p
      (show N1_1.scaleI t₀ u ≤ N1_1.scaleI t₀ v from mul_le_mul_of_nonneg_left huv t₀.2.1)
    exact div_le_div_of_nonneg_right h hΦ.le
  have hs0 : N1_1.scaleI t₀ 0 = 0 := Subtype.ext (mul_zero _)
  have hs1 : N1_1.scaleI t₀ 1 = t₀ := Subtype.ext (mul_one _)
  have hψ0 : ψ 0 = 0 := Subtype.ext (by
    show (N4_3Rep.Phi p (N1_1.scaleI t₀ 0) : ℝ) / N4_3Rep.Phi p t₀ = 0
    rw [hs0, N4_3Rep.Phi_zero p hL]
    exact zero_div _)
  have hψ1 : ψ 1 = 1 := Subtype.ext (by
    show (N4_3Rep.Phi p (N1_1.scaleI t₀ 1) : ℝ) / N4_3Rep.Phi p t₀ = 1
    rw [hs1]
    exact div_self hΦ.ne')
  rw [N1_1.part_eq_scale (Curve.ofRaw p) (N4_3Rep.Phi p t₀).2]
  symm
  refine N6_3.ofRaw_comp_mono hc hm hψ0 hψ1 fun u => ?_
  have e : N1_1.scaleI ⟨(N4_3Rep.Phi p t₀ : ℝ), (N4_3Rep.Phi p t₀).2⟩ (ψ u) =
      N4_3Rep.Phi p (N1_1.scaleI t₀ u) := by
    apply Subtype.ext
    show (N4_3Rep.Phi p t₀ : ℝ) * ((N4_3Rep.Phi p (N1_1.scaleI t₀ u) : ℝ) / N4_3Rep.Phi p t₀) =
      N4_3Rep.Phi p (N1_1.scaleI t₀ u)
    field_simp [hΦ.ne']
    try ring
  show p (N1_1.scaleI t₀ u) =
    (Curve.ofRaw p).rep (N1_1.scaleI ⟨(N4_3Rep.Phi p t₀ : ℝ), (N4_3Rep.Phi p t₀).2⟩ (ψ u))
  rw [e, N1_1.rep_ofRaw_Phi hL]

theorem mem_suffix (τ u : I) : (τ : ℝ) + (1 - τ) * u ∈ I :=
  Set.mem_Icc.2 ⟨by nlinarith [τ.2.1, τ.2.2, u.2.1, u.2.2],
    by nlinarith [τ.2.1, τ.2.2, u.2.1, u.2.2]⟩

/-- The raw suffix `u ↦ c (τ + (1 − τ) u)` of the representative. -/
def suffixRaw (c : Curve) (τ : I) : RawCurve :=
  ⟨fun u => c.rep ⟨(τ : ℝ) + (1 - τ) * u, mem_suffix τ u⟩,
    c.rep.continuous.comp ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _)⟩

theorem part_suffix_eq (c : Curve) (τ : I) : c.part τ 1 = Curve.ofRaw (suffixRaw c τ) := by
  show Curve.ofFun (fun s => c.run ((τ : ℝ) + (1 - τ) * s)) = _
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  show c.rep ⟨(τ : ℝ) + (1 - τ) * u, mem_suffix τ u⟩ = c.run ((τ : ℝ) + (1 - τ) * u)
  rw [run_of_mem c (mem_suffix τ u)]

/-- A closed target hit by a raw curve has a first raw hitting time. -/
theorem exists_first_raw {q : RawCurve} {E : Set Sph} (hE : IsClosed E) (hne : ∃ u, q u ∈ E) :
    ∃ σ₀ : I, q σ₀ ∈ E ∧ ∀ t : I, q t ∈ E → σ₀ ≤ t := by
  have hk : IsCompact {u : I | q u ∈ E} := (hE.preimage q.continuous).isCompact
  obtain ⟨σ₀, hσ, hmin⟩ := hk.exists_isLeast hne
  exact ⟨σ₀, hσ, fun t ht => hmin ht⟩

/-- **The first-hit cut of a suffix is a part of the curve.** -/
theorem through_suffix (c : Curve) (τ : I) {E : Set Sph} {σ₀ : I}
    (hx : suffixRaw c τ σ₀ ∈ E) (hmin : ∀ t : I, suffixRaw c τ t ∈ E → σ₀ ≤ t)
    (hL : 0 < Curve.clock (suffixRaw c τ) 1) (hσ : 0 < Curve.clock (suffixRaw c τ) σ₀) :
    (c.part τ 1).through E = c.part τ ((τ : ℝ) + (1 - τ) * σ₀) := by
  rw [part_suffix_eq]
  show (Curve.ofRaw (suffixRaw c τ)).part 0 ((Curve.ofRaw (suffixRaw c τ)).firstTime E) = _
  rw [firstTime_ofRaw_set hL hx hmin, part_ofRaw_Phi hL hσ]
  symm
  show Curve.ofFun (fun s => c.run ((τ : ℝ) + ((τ + (1 - τ) * σ₀) - τ) * s)) = _
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  have hm : (τ : ℝ) + (1 - τ) * ((σ₀ : ℝ) * u) ∈ I := mem_suffix τ (N1_1.scaleI σ₀ u)
  have he : (τ : ℝ) + ((τ + (1 - τ) * σ₀) - τ) * u = τ + (1 - τ) * ((σ₀ : ℝ) * u) := by ring
  show c.rep ⟨(τ : ℝ) + (1 - τ) * ((σ₀ : ℝ) * u), hm⟩ =
    c.run ((τ : ℝ) + ((τ + (1 - τ) * σ₀) - τ) * u)
  rw [he, run_of_mem c hm]

/-- **The first hit after a time with no earlier hit** is read off the suffix. -/
theorem firstTime_eq_suffix (c : Curve) (τ : I) {E : Set Sph} {σ₀ : I}
    (hx : suffixRaw c τ σ₀ ∈ E) (hmin : ∀ t : I, suffixRaw c τ t ∈ E → σ₀ ≤ t)
    (hbefore : ∀ t : I, (t : ℝ) ≤ τ → c.rep t ∉ E) :
    c.firstTime E = (τ : ℝ) + (1 - τ) * σ₀ := by
  have hT := mem_suffix τ σ₀
  have hmem : (τ : ℝ) + (1 - τ) * σ₀ ∈ insert (1 : ℝ) {y ∈ unitInterval | c.run y ∈ E} := by
    refine Or.inr ⟨hT, ?_⟩
    rw [run_of_mem c hT]
    exact hx
  have hlb : BddBelow (insert (1 : ℝ) {y ∈ unitInterval | c.run y ∈ E}) := by
    refine ⟨0, ?_⟩
    rintro y (rfl | ⟨hy, -⟩)
    · exact zero_le_one
    · exact hy.1
  unfold Curve.firstTime
  apply le_antisymm (csInf_le hlb hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro y (rfl | ⟨hy, hyE⟩)
  · exact hT.2
  · rw [run_of_mem c hy] at hyE
    by_cases hyτ : y ≤ τ
    · exact absurd hyE (hbefore ⟨y, hy⟩ hyτ)
    · have hτy : (τ : ℝ) < y := not_le.1 hyτ
      have h1τ : (0 : ℝ) < 1 - τ := by linarith [hy.2]
      have hsI : (y - τ) / (1 - τ) ∈ I :=
        ⟨div_nonneg (by linarith) h1τ.le, (div_le_one h1τ).2 (by linarith [hy.2])⟩
      have hys : (τ : ℝ) + (1 - τ) * ((y - τ) / (1 - τ)) = y := by
        rw [mul_div_assoc', mul_div_right_comm, div_self h1τ.ne', one_mul]
        ring
      have hq : suffixRaw c τ ⟨(y - τ) / (1 - τ), hsI⟩ ∈ E := by
        show c.rep ⟨(τ : ℝ) + (1 - τ) * ((y - τ) / (1 - τ)), _⟩ ∈ E
        have e : (⟨(τ : ℝ) + (1 - τ) * ((y - τ) / (1 - τ)), mem_suffix τ ⟨_, hsI⟩⟩ : I) = ⟨y, hy⟩ :=
          Subtype.ext hys
        rw [e]
        exact hyE
      have hσs : (σ₀ : ℝ) ≤ (y - τ) / (1 - τ) := hmin _ hq
      calc (τ : ℝ) + (1 - τ) * σ₀ ≤ τ + (1 - τ) * ((y - τ) / (1 - τ)) := by
            have := mul_le_mul_of_nonneg_left hσs h1τ.le
            linarith
        _ = y := hys

/-- **Stop-to-stop recursion.** If `E₂` is not met up to the first hit `τ` of `E₁`, the cut at
`E₂` is the join of the cut at `E₁` and the first-hit cut at `E₂` of the tail. The tail is the
`PrefixStop` tail `c.after (c.through E₁)` (`N1_1.after_part`). -/
theorem through_join (c : Curve) (τ : I) {E₁ E₂ : Set Sph} {σ₀ : I}
    (hτ : c.firstTime E₁ = τ) (hLc : 0 < N1_1.Lc c)
    (hx : suffixRaw c τ σ₀ ∈ E₂) (hmin : ∀ t : I, suffixRaw c τ t ∈ E₂ → σ₀ ≤ t)
    (hbefore : ∀ t : I, (t : ℝ) ≤ τ → c.rep t ∉ E₂)
    (hL : 0 < Curve.clock (suffixRaw c τ) 1) (hσ : 0 < Curve.clock (suffixRaw c τ) σ₀)
    (hτ0 : 0 < (τ : ℝ)) (hlt : (τ : ℝ) < τ + (1 - τ) * σ₀)
    (hLT : 0 < N1_1.Lc (c.part 0 ((τ : ℝ) + (1 - τ) * σ₀)))
    (hrun : c.run τ ≠ c.run ((τ : ℝ) + (1 - τ) * σ₀)) :
    c.through E₂ = N1_1J.joinC (c.through E₁, (c.after (c.through E₁)).through E₂) := by
  have h1 : c.through E₁ = c.part 0 τ := by
    show c.part 0 (c.firstTime E₁) = _
    rw [hτ]
  have h2 : c.through E₂ = c.part 0 ((τ : ℝ) + (1 - τ) * σ₀) := by
    show c.part 0 (c.firstTime E₂) = _
    rw [firstTime_eq_suffix c τ hx hmin hbefore]
  rw [h1, N1_1.after_part c τ.2 hLc, through_suffix c τ hx hmin hL hσ, h2]
  exact (joinC_prefix_split c hτ0 hlt (mem_suffix τ σ₀).2 hLT hrun).symm

end CurveSplit

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1MapBack =====
section

/-! # 27.1 board draft (igc-c2): mapping a decoded segment back to the plane

The cap step `CapStep.capStepDecoder` appends `ofRaw (rawImage (F c) (D …))` to the prefix `c`.
`rawImage` maps the constant-speed representative of the decoded curve. These lemmas show that
the result is the image of *any* raw parametrisation of the decoded curve (`ofRaw_rawImage`). So
the appended curve is computed from the decoded segment's natural parametrisation:

* `trace_ofRaw_subset`: the trace of `ofRaw p` is the range of `p`;
* `ofRaw_rawImage`: `ofRaw (rawImage f (ofRaw p)) = ofRaw (f ∘ p)`;
* `ofRaw_rawImage_ofFun`: the same for a curve given by `ofFun`;
* `mapBack_tip`: through the opening map `o.f` and the stop chart, the opening-coordinate tip goes
  back to the plane ray (`PlaneGrowth.step`, `OpeningLift.f_inv`).

Board only, not compiled before b65. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace MapBack

local notation "I" => unitInterval

/-- The trace of a reparametrised raw curve is the range of the raw curve (given positive length). -/
theorem trace_ofRaw_subset {p : RawCurve} (hL : 0 < Curve.clock p 1) {K : Set Sph}
    (hK : ∀ u, p u ∈ K) : (Curve.ofRaw p).trace ⊆ K := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj p hL ⟨x, hx⟩
  have h := N15_1.run_ofRaw_Phi hL w
  rw [hw] at h
  have h' : (Curve.ofRaw p).run x = p w := h
  rw [h']
  exact hK w

/-- The image raw curve of `p` under `f`, for `p` inside the domain `K`. -/
def imageRaw {K : Set Sph} (f : C(K, Sph)) (p : RawCurve) (hp : ∀ u, p u ∈ K) : RawCurve :=
  ⟨fun u => f ⟨p u, hp u⟩, f.continuous.comp (p.continuous.subtype_mk _)⟩

/-- **Mapping commutes with reparametrisation.** -/
theorem ofRaw_rawImage {K : Set Sph} (f : C(K, Sph)) {p : RawCurve} (hL : 0 < Curve.clock p 1)
    (hp : ∀ u, p u ∈ K) :
    Curve.ofRaw (N4_6RandomMap.rawImage f (Curve.ofRaw p)) = Curve.ofRaw (imageRaw f p hp) := by
  have htr : (Curve.ofRaw p).trace ⊆ K := trace_ofRaw_subset hL hp
  have hraw : N4_6RandomMap.rawImage f (Curve.ofRaw p) =
      ⟨fun u => f ⟨(Curve.ofRaw p).rep u, htr (N17_2Chart.rep_mem_trace _ u)⟩,
        f.continuous.comp ((Curve.ofRaw p).rep.continuous.subtype_mk _)⟩ := by
    unfold N4_6RandomMap.rawImage
    rw [dif_pos htr]
    try rfl
  rw [hraw]
  symm
  refine N6_3.ofRaw_comp_mono (CurveSplit.continuous_Phi p) (N4_3Rep.Phi_mono p)
    (N4_3Rep.Phi_zero p hL) (N4_3Rep.Phi_one p hL) fun u => ?_
  show f ⟨p u, hp u⟩ =
    f ⟨(Curve.ofRaw p).rep (N4_3Rep.Phi p u), htr (N17_2Chart.rep_mem_trace _ _)⟩
  exact congrArg (fun x => f x) (Subtype.ext (N1_1.rep_ofRaw_Phi hL u).symm)

/-- **Mapping a curve given by a function.** If `q` is a raw curve agreeing with `g` on `[0, 1]`,
staying in `K`, and `f ∘ q` agrees with `g'`, then the mapped curve of `ofFun g` is `ofFun g'`. -/
theorem ofRaw_rawImage_ofFun {K : Set Sph} (f : C(K, Sph)) {g g' : ℝ → Sph} {q : RawCurve}
    (hq : ∀ u : I, q u = g u) (hL : 0 < Curve.clock q 1) (hK : ∀ u, q u ∈ K)
    (hfg : ∀ u : I, f ⟨q u, hK u⟩ = g' u) :
    Curve.ofRaw (N4_6RandomMap.rawImage f (Curve.ofFun g)) = Curve.ofFun g' := by
  rw [N1_2.ofFun_eq_ofRaw hq, ofRaw_rawImage f hL hK]
  exact (N1_2.ofFun_eq_ofRaw (q := imageRaw f q hK) fun u => hfg u).symm

/-- **The tip goes back to the ray.** At a stop `s` of a plane ray, with `r = e.inward s`, the
opening-coordinate tip `o.inv (r.tip t)` is sent by `o.f` then the stop chart to `e.η (s + t)`,
when the tip avoids the pole image. -/
theorem mapBack_tip (o : Opening) (hz : 0 < o.z.im) (e : PlaneRay) (s : ℝ) {t : NNReal}
    (hstep : e.step s t) (hne : (e.inward s).tip t ≠ o.poleImage) :
    e.inv s (pt (o.f (o.inv ((e.inward s).tip t)))) = pt (e.η (s + t)) := by
  rw [OpeningLift.f_inv o hz hne]
  exact hstep.2.1

/-- **The inward path at any stop is good** (`N20_1P.inward_good` at a general cut `s`): a
continuous driver, a valid radial path and infinite life, on a generated ray. -/
theorem inward_good_at {a : PlaneRay} (hg : a.generated) (s : ℝ) :
    Continuous (a.inward s).W ∧ (a.inward s).valid ∧ (a.inward s).life = ⊤ := by
  have hU : Continuous a.U := continuous_iff_continuousAt.2 fun u =>
    ((hg (u + 1)).2.1 u (by simp)).continuousAt (Iic_mem_nhds (by linarith))
  have hW : Continuous (a.inward s).W := by
    show Continuous fun t : ℝ≥0 => a.w s - (a.U (s + t) - a.U s)
    fun_prop
  refine ⟨hW, ⟨?_, fun t _ => ?_⟩, rfl⟩
  · have hu : {t : ℝ≥0 | (t : ENNReal) < (a.inward s).life} = univ := by
      ext t; simp [PlaneRay.inward]
    rw [hu, continuousOn_univ, continuous_iff_continuousAt]
    intro t₀
    obtain ⟨-, -, -, hs⟩ := hg (s + t₀ + 1)
    have hc := (hs s (by linarith [t₀.coe_nonneg])).2.2.1
    refine hc.continuousAt ?_
    have : {u : ℝ≥0 | s + u ≤ s + t₀ + 1} = Iic (t₀ + 1) := by
      ext u
      show s + (u : ℝ) ≤ s + t₀ + 1 ↔ u ≤ t₀ + 1
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
      constructor <;> intro h <;> linarith
    rw [this]
    exact Iic_mem_nhds (lt_add_one t₀)
  · obtain ⟨-, -, -, hs⟩ := hg (s + t)
    exact ((hs s (le_add_of_nonneg_right t.coe_nonneg)).2.2.2 t le_rfl).1

/-- The tip of the inward path at a stop is continuous. -/
theorem continuous_inward_tip {a : PlaneRay} (hg : a.generated) (s : ℝ) :
    Continuous (a.inward s).tip := by
  obtain ⟨-, hv, hl⟩ := inward_good_at hg s
  have h := hv.1
  rw [hl] at h
  have hu : {t : ℝ≥0 | (t : ENNReal) < ⊤} = univ := by
    ext t
    simp
  rwa [hu, continuousOn_univ] at h

/-- On the unit interval the clipped time `(T u)₊` is at most `T`. -/
theorem toNNReal_mul_le (T : ℝ≥0) (u : I) : ((T : ℝ) * (u : ℝ)).toNNReal ≤ T := by
  rw [Real.toNNReal_le_iff_le_coe]
  exact mul_le_of_le_one_right T.2 u.2.2

/-- The opening-coordinate edge function is continuous when the tip avoids the pole image. -/
theorem continuous_edgeFun (o : Opening) (r : Radial) (T : ℝ≥0) (htc : Continuous r.tip)
    (hne : ∀ t ≤ T, r.tip t ≠ o.poleImage) :
    Continuous fun u : I => pt (o.inv (r.tip ((T : ℝ) * (u : ℝ)).toNNReal)) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have h1 : Continuous fun u : I => r.tip ((T : ℝ) * (u : ℝ)).toNNReal :=
    htc.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val))
  refine hpt.comp (continuous_iff_continuousAt.2 fun u => ?_)
  exact (OpeningLift.continuousAt_inv o (hne _ (toNNReal_mul_le T u))).comp_of_eq
    h1.continuousAt rfl

/-- The raw edge curve (the natural parametrisation of `o.toEdge N r`). -/
def edgeRaw (o : Opening) (N : Nest) (r : Radial) (htc : Continuous r.tip)
    (hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage) : RawCurve :=
  ⟨fun u => pt (o.inv (r.tip (((o.exitClock N r : ℝ) * u).toNNReal))),
    continuous_edgeFun o r _ htc hne⟩

theorem toEdge_eq_ofRaw (o : Opening) (N : Nest) (r : Radial) (htc : Continuous r.tip)
    (hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage) :
    o.toEdge N r = Curve.ofRaw (edgeRaw o N r htc hne) :=
  N1_2.ofFun_eq_ofRaw fun _ => rfl

/-- **The mapped decoded segment is the plane segment.** At a stop `s` of a generated ray, a map
`F` on a compact `K ∋` edge points that acts as `x ↦ e.inv s (pt (o.f (value x)))` sends the
opening-coordinate edge curve `o.toEdge N (e.inward s)` to the plane curve
`u ↦ e.η (s + (T u)₊)`, `T` the exit clock. -/
theorem mapped_toEdge (o : Opening) (hz : 0 < o.z.im) (N : Nest) {e : PlaneRay}
    (hg : e.generated) (s : ℝ)
    (hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage)
    {K : Set Sph} (F : C(K, Sph))
    (hK : ∀ u, edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne u ∈ K)
    (hF : ∀ x : K, F x = e.inv s (pt (o.f (value (x : Sph)))))
    (hL : 0 < Curve.clock (edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne) 1) :
    Curve.ofRaw (N4_6RandomMap.rawImage F (o.toEdge N (e.inward s))) =
      Curve.ofFun fun u => pt (e.η (s + ((o.exitClock N (e.inward s) : ℝ) * u).toNNReal)) := by
  show Curve.ofRaw (N4_6RandomMap.rawImage F (Curve.ofFun fun t =>
    pt (o.inv ((e.inward s).tip (((o.exitClock N (e.inward s) : ℝ) * t).toNNReal))))) = _
  refine ofRaw_rawImage_ofFun F (q := edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne)
    (fun _ => rfl) hL hK fun u => ?_
  rw [hF]
  obtain ⟨-, -, -, hs⟩ := hg (s + ((o.exitClock N (e.inward s) : ℝ) * u).toNNReal)
  have hstep := (hs s (le_add_of_nonneg_right NNReal.zero_le_coe)).2.2.2
    ((o.exitClock N (e.inward s) : ℝ) * u).toNNReal le_rfl
  exact mapBack_tip o hz e s hstep (hne _ (toNNReal_mul_le _ u))

/-- The clipped tip curve is the frozen portion `e.portion s (s + T)` for `T ≥ 0`. -/
theorem ofFun_tip_eq_portion (e : PlaneRay) (s T : ℝ) (hT : 0 ≤ T) :
    Curve.ofFun (fun u : ℝ => pt (e.η (s + ((T * u).toNNReal : ℝ)))) = e.portion s (s + T) := by
  show _ = Curve.ofFun fun u => pt (e.η (s + (s + T - s) * u))
  apply CurveSplit.ofFun_congr_I
  intro u
  have h1 : ((T * (u : ℝ)).toNNReal : ℝ) = T * u := Real.coe_toNNReal _ (mul_nonneg hT u.2.1)
  have h2 : s + T - s = T := by ring
  show pt (e.η (s + ((T * (u : ℝ)).toNNReal : ℝ))) = pt (e.η (s + (s + T - s) * u))
  rw [h1, h2]

/-- **The appended segment is the ray portion between the stop and the exit.** -/
theorem mapped_toEdge_portion (o : Opening) (hz : 0 < o.z.im) (N : Nest) {e : PlaneRay}
    (hg : e.generated) (s : ℝ)
    (hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage)
    {K : Set Sph} (F : C(K, Sph))
    (hK : ∀ u, edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne u ∈ K)
    (hF : ∀ x : K, F x = e.inv s (pt (o.f (value (x : Sph)))))
    (hL : 0 < Curve.clock (edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne) 1) :
    Curve.ofRaw (N4_6RandomMap.rawImage F (o.toEdge N (e.inward s))) =
      e.portion s (s + (o.exitClock N (e.inward s) : ℝ)) := by
  rw [mapped_toEdge o hz N hg s hne F hK hF hL]
  exact ofFun_tip_eq_portion e s _ (o.exitClock N (e.inward s)).coe_nonneg

/-- **The tip of a valid radial path stays in the closed disc.** -/
theorem tip_norm_le_one {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (t : ℝ≥0) :
    ‖r.tip t‖ ≤ 1 := by
  have hd : diskGenerated r.W t := hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top)
  obtain ⟨hc, -, hbij, -, -, hU⟩ := hd
  have hcl : closure D = Metric.closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
  have hcis : cis (r.W t) ∈ closure D := by
    rw [hcl, Metric.mem_closedBall, dist_zero_right]
    unfold cis
    rw [Complex.norm_exp_ofReal_mul_I]
    try exact le_rfl
  have h1 : radialInv r.W t (cis (r.W t)) ∈ closure (radialInv r.W t '' D) :=
    hc.image_closure (mem_image_of_mem _ hcis)
  have hsub : radialInv r.W t '' D ⊆ D := by
    rw [hbij.image_eq, hU]
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have h2 := closure_mono hsub h1
  rw [hcl, Metric.mem_closedBall, dist_zero_right] at h2
  exact h2

/-- **Edge points are finite closed-upper-half-plane points**, given that the tip avoids the pole
image (`MapBackCode`'s condition on `K`). -/
theorem edge_mem_upper (o : Opening) (hz : 0 < o.z.im) {r : Radial} (hv : r.valid)
    (hl : r.life = ⊤) (t : ℝ≥0) (hne : r.tip t ≠ o.poleImage) :
    ∃ w : ℂ, pt (o.inv (r.tip t)) = pt w ∧ 0 ≤ w.im :=
  ⟨o.inv (r.tip t), rfl, OpeningLift.im_inv_nonneg o hz (tip_norm_le_one hv hl t) hne⟩

end MapBack

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1ChartIdent =====
section

/-! Node 27.1 (board draft, igc-c2): the step identity (G2-id).

`InteriorTests` reads the field after a ray exit stop through
`F = localCoord (inv s) ∘ o.f` with the additive term `windowTerm − chartTerm ∘ F`.
Here that term is computed. Up to one additive constant on the (connected) closed outer
cap, it is `−A·θ − b·log‖F‖ − σ·φ`, where θ is any continuous lift of `arg F` and φ any
continuous lift of `arg F′` (`exists_window_chart_const`). Hence the ray read is the plain
flow-line coordinate change of the total field `h + (−A·arg − b·log‖·‖)`, the same kind of read
as the chordal restart (`fromExit_read_eq`).

Ingredients:
- `strength (lifted word) = Seed.a`, the hypothesis `hstr`, proved separately from
  `lam = π/√q`;
- the extLog specs (`N21_3.extLog_Q_spec`, `extLog_L_spec`) and the inverse-chart identities
  (`jCoord_chart`, `hasDerivAt_jCoord`);
- integer-turn constancy on a preconnected set (`N4_5.isDiscrete_TT`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- An argument of an inverse. -/
theorem argOf_inv_ci {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  have h1 : ArgOf 0 ((1 : ℝ) : ℂ) := N4_5X.argOf_pos one_pos
  have h2 := N5_3LiftDivide.argOf_quotient h1 h
  rw [zero_sub, Complex.ofReal_one, one_div] at h2
  exact h2

/-- `π` is an argument of `−1`. -/
theorem argOf_neg_one : ArgOf π (-1 : ℂ) := by
  refine ⟨by norm_num, ?_⟩
  simp [cis, Complex.exp_pi_mul_I]

/-- **The argument and modulus of a normalised logarithm.** If `exp G = u / eˢ`, then `Im G` is an
argument of `u` and `Re G = log‖u‖ − s`. -/
theorem argOf_re_of_exp_eq {G u : ℂ} {s : ℝ} (h : Complex.exp G = u / (Real.exp s : ℂ)) :
    ArgOf G.im u ∧ G.re = Real.log ‖u‖ - s := by
  have hs : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne'
  have hu : u = Complex.exp G * (Real.exp s : ℂ) := by rw [h, div_mul_cancel₀ _ hs]
  refine ⟨?_, ?_⟩
  · have h3 := N29_1.argOf_product (N29_1.argOf_exp_im G) (N4_5X.argOf_pos (Real.exp_pos s))
    rw [add_zero] at h3
    rw [hu]; exact h3
  · have hn : ‖u‖ = Real.exp G.re * Real.exp s := by
      rw [hu, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos s)]
    rw [hn, Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    ring

/-- **The lifted word has the seed's strength.** `strength = χ + (2 + ρ)/(2√q)` and
`Seed.a = 2σ + A = χ + (ρ + 2)·λ/(2π)` with `λ = π/√q`. -/
theorem strength_lifted (p : Seed) (e : PlaneRay) (s : ℝ) (_hq : 0 < p.q) :
    (e.lifted p.ρ s).strength p.q = p.a := by
  show (CircleWord.reciprocal (-e.U s) (-e.V s) p.ρ).strength p.q = p.a
  exact N21_2.reciprocal_strength p (-e.U s) (-e.V s)

section Chart

variable {e : PlaneRay} {s : ℝ}

theorem chart_mem_exterior (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) : N21_3.chart (e.inv s) w ∈ e.exterior s := by
  rw [← N21_3.exterior_eq hf]; exact mem_image_of_mem _ hw

/-- **The chart term at a chart point.** With `x = F(w)`: `Im Q(x)` is an argument of `x·w`,
`Re Q(x) = log‖x‖ + log‖w‖ − s`, and `Im L(x)` is an argument of `−x²/F′(w)`. -/
theorem chartTerm_phase (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    ArgOf (e.extLog s (fun x => x * e.jCoord s x / Real.exp s)
        (N21_3.chart (e.inv s) w)).im (N21_3.chart (e.inv s) w * w) ∧
      (e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (N21_3.chart (e.inv s) w)).re =
        Real.log ‖N21_3.chart (e.inv s) w‖ + Real.log ‖w‖ - s ∧
      ArgOf (e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s)
        (N21_3.chart (e.inv s) w)).im
        (-(N21_3.chart (e.inv s) w) ^ 2 * (deriv (N21_3.chart (e.inv s)) w)⁻¹) := by
  have hx := chart_mem_exterior hf hw
  have hj : e.jCoord s (N21_3.chart (e.inv s) w) = w := N21_3.jCoord_chart hf hw
  have hQ := (N21_3.extLog_Q_spec hf).2.2 _ hx
  have hL := (N21_3.extLog_L_spec hf).2.2 _ hx
  have hd : deriv (e.jCoord s) (N21_3.chart (e.inv s) w) = (deriv (N21_3.chart (e.inv s)) w)⁻¹ := by
    rw [(N21_3.hasDerivAt_jCoord hf hx).deriv, hj]
  rw [hj] at hQ
  rw [hd] at hL
  obtain ⟨hQa, hQr⟩ := argOf_re_of_exp_eq hQ
  obtain ⟨hLa, -⟩ := argOf_re_of_exp_eq hL
  have hne := mul_ne_zero_iff.1 hQa.1
  refine ⟨hQa, ?_, hLa⟩
  rw [hQr, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hne.1) (norm_ne_zero_iff.2 hne.2)]

/-- An integer-turn difference that is continuous on a preconnected set is constant. -/
theorem turn_const {K : Set ℂ} (hK : IsPreconnected K) {d : ℂ → ℝ} (hd : ContinuousOn d K)
    (hT : ∀ z ∈ K, ∃ n : ℤ, d z = n * fullTurn) {z z₀ : ℂ} (hz : z ∈ K) (hz₀ : z₀ ∈ K) :
    d z = d z₀ := by
  refine hK.constant_of_mapsTo N4_5.isDiscrete_TT hd (fun y hy => ?_) hz hz₀
  obtain ⟨n, hn⟩ := hT y hy
  rw [hn]; exact N4_5.mem_TT n

/-- **(G2-id): the window term minus the chart term is the singular total-field term plus a
constant.** `θ` lifts `arg F`, `φ` lifts `arg F′ = arg (chart′ ∘ o.f · o.f′)`, on a preconnected
set `S` where `o.f` lands in the punctured disc. Typically `S` is the open outer cap: on its real
boundary `o.f` is unimodular, outside `puncDisc`. -/
theorem exists_window_chart_const (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (o : Opening) (N : Nest) {S : Set ℂ} (hK : IsPreconnected S)
    (hstr : o.a.strength p.q = p.a)
    (hfc : ContinuousOn o.f S)
    (hfK : MapsTo o.f (S) (N21_3.puncDisc : Set ℂ))
    (h₁ : ContinuousOn (Opening.sameBranch N o.f o.a.w) S)
    (h₁a : ∀ z ∈ S,
      ArgOf (Opening.sameBranch N o.f o.a.w z) (o.f z))
    (h₂ : ContinuousOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2))
      S)
    (h₂a : ∀ z ∈ S,
      ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z) (deriv o.f z))
    {θ φ : ℂ → ℝ} (hθ : ContinuousOn θ S)
    (hθa : ∀ z ∈ S, ArgOf (θ z) (N21_3.chart (e.inv s) (o.f z)))
    (hφ : ContinuousOn φ S)
    (hφa : ∀ z ∈ S,
      ArgOf (φ z) (deriv (N21_3.chart (e.inv s)) (o.f z) * deriv o.f z)) :
    ∃ c : ℝ, ∀ z ∈ S,
      o.windowTerm N p.q p.b z - e.chartTerm p s (N21_3.chart (e.inv s) (o.f z)) =
        -p.A * θ z - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ - p.σ * φ z + c := by
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQdef
  set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hLdef
  set α₁ := Opening.sameBranch N o.f o.a.w
  set α₂ := Opening.sameBranch N (deriv o.f) (o.a.w + π / 2)
  rcases S.eq_empty_or_nonempty with hE | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => by rw [hE] at hz; exact absurd hz (notMem_empty z)⟩
  have hch := (N21_3.isConformalBijection_chart hf).1.continuousOn
  have hFc : ContinuousOn (fun z => N21_3.chart (e.inv s) (o.f z)) S := hch.comp hfc hfK
  have hFx : MapsTo (fun z => N21_3.chart (e.inv s) (o.f z)) S (e.exterior s) :=
    fun z hz => chart_mem_exterior hf (hfK hz)
  have hQc : ContinuousOn (fun z => (Q (N21_3.chart (e.inv s) (o.f z))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_Q_spec hf).1.continuousOn.comp hFc hFx)
  have hLc : ContinuousOn (fun z => (L (N21_3.chart (e.inv s) (o.f z))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_L_spec hf).1.continuousOn.comp hFc hFx)
  -- the two integer-turn differences
  set d₁ : ℂ → ℝ := fun z => (Q (N21_3.chart (e.inv s) (o.f z))).im - (θ z + α₁ z) with hd₁
  set d₂ : ℂ → ℝ := fun z =>
    (L (N21_3.chart (e.inv s) (o.f z))).im - (π + (θ z + θ z) + -(φ z - α₂ z)) with hd₂
  have hd₁T : ∀ z ∈ S, ∃ n : ℤ, d₁ z = n * fullTurn := fun z hz =>
    ArcTurn.argOf_sub (chartTerm_phase hf (hfK hz)).1 (N29_1.argOf_product (hθa z hz) (h₁a z hz))
  have hd₂T : ∀ z ∈ S, ∃ n : ℤ, d₂ z = n * fullTurn := by
    intro z hz
    have hne : deriv o.f z ≠ 0 := (h₂a z hz).1
    have hc : ArgOf (φ z - α₂ z) (deriv (N21_3.chart (e.inv s)) (o.f z)) := by
      have := N5_3LiftDivide.argOf_quotient (hφa z hz) (h₂a z hz)
      rwa [mul_div_cancel_right₀ _ hne] at this
    have hsq : ArgOf (π + (θ z + θ z)) (-(N21_3.chart (e.inv s) (o.f z)) ^ 2) := by
      have := N29_1.argOf_product argOf_neg_one (N29_1.argOf_product (hθa z hz) (hθa z hz))
      have e2 : (-1 : ℂ) * (N21_3.chart (e.inv s) (o.f z) * N21_3.chart (e.inv s) (o.f z)) =
          -(N21_3.chart (e.inv s) (o.f z)) ^ 2 := by ring
      rwa [e2] at this
    exact ArcTurn.argOf_sub (chartTerm_phase hf (hfK hz)).2.2
      (N29_1.argOf_product hsq (argOf_inv_ci hc))
  have hd₁c : ContinuousOn d₁ S := hQc.sub (hθ.add h₁)
  have hd₂c : ContinuousOn d₂ S :=
    hLc.sub ((continuousOn_const.add (hθ.add hθ)).add (hφ.sub h₂).neg)
  refine ⟨2 * π * p.σ - p.a * d₁ z₀ + p.σ * d₂ z₀, fun z hz => ?_⟩
  have e₁ := turn_const hK hd₁c hd₁T hz hz₀
  have e₂ := turn_const hK hd₂c hd₂T hz hz₀
  have hQr : (Q (N21_3.chart (e.inv s) (o.f z))).re =
      Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ + Real.log ‖o.f z‖ - s :=
    (chartTerm_phase hf (hfK hz)).2.1
  have hQi : (Q (N21_3.chart (e.inv s) (o.f z))).im = θ z + α₁ z + d₁ z₀ := by
    rw [← e₁]; simp only [hd₁]; ring
  have hLi : (L (N21_3.chart (e.inv s) (o.f z))).im = π + 2 * θ z - φ z + α₂ z + d₂ z₀ := by
    rw [← e₂]; simp only [hd₂]; ring
  have hσ : p.σ = chi p.q := rfl
  have ha : p.a = 2 * p.σ + p.A := rfl
  have hW : o.windowTerm N p.q p.b z =
      o.a.strength p.q * α₁ z + p.b * Real.log ‖o.f z‖ - chi p.q * α₂ z := rfl
  have hC : e.chartTerm p s (N21_3.chart (e.inv s) (o.f z)) =
      p.a * (Q (N21_3.chart (e.inv s) (o.f z))).im - p.σ * (L (N21_3.chart (e.inv s) (o.f z))).im +
        p.b * (Q (N21_3.chart (e.inv s) (o.f z))).re + p.b * s - π * p.σ := rfl
  rw [hW, hC]
  linear_combination α₁ z * hstr + α₂ z * hσ - θ z * ha - p.a * hQi + p.σ * hLi - p.b * hQr

/-- **Both lifts come from the extLog terms.** On `S`, `θ := Im Q∘F − α₁` lifts `arg F` and
`φ := π + 2θ − Im L∘F + α₂` lifts `arg F′ = arg (chart′ ∘ o.f · o.f′)`; no topology is needed beyond
the `sameBranch` lifts. -/
theorem exists_lifts_F (hf : reciprocalDisk (e.trace s) s (e.inv s)) (o : Opening) (N : Nest)
    {S : Set ℂ} (hfc : ContinuousOn o.f S) (hfK : MapsTo o.f S (N21_3.puncDisc : Set ℂ))
    (h₁ : ContinuousOn (Opening.sameBranch N o.f o.a.w) S)
    (h₁a : ∀ z ∈ S, ArgOf (Opening.sameBranch N o.f o.a.w z) (o.f z))
    (h₂ : ContinuousOn (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2)) S)
    (h₂a : ∀ z ∈ S,
      ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z) (deriv o.f z)) :
    ∃ θ φ : ℂ → ℝ, ContinuousOn θ S ∧
      (∀ z ∈ S, ArgOf (θ z) (N21_3.chart (e.inv s) (o.f z))) ∧ ContinuousOn φ S ∧
      ∀ z ∈ S, ArgOf (φ z) (deriv (N21_3.chart (e.inv s)) (o.f z) * deriv o.f z) := by
  set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQdef
  set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hLdef
  set α₁ := Opening.sameBranch N o.f o.a.w
  set α₂ := Opening.sameBranch N (deriv o.f) (o.a.w + π / 2)
  have hch := (N21_3.isConformalBijection_chart hf).1.continuousOn
  have hFc : ContinuousOn (fun z => N21_3.chart (e.inv s) (o.f z)) S := hch.comp hfc hfK
  have hFx : MapsTo (fun z => N21_3.chart (e.inv s) (o.f z)) S (e.exterior s) :=
    fun z hz => chart_mem_exterior hf (hfK hz)
  have hQc : ContinuousOn (fun z => (Q (N21_3.chart (e.inv s) (o.f z))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_Q_spec hf).1.continuousOn.comp hFc hFx)
  have hLc : ContinuousOn (fun z => (L (N21_3.chart (e.inv s) (o.f z))).im) S :=
    Complex.continuous_im.comp_continuousOn ((N21_3.extLog_L_spec hf).1.continuousOn.comp hFc hFx)
  set θ : ℂ → ℝ := fun z => (Q (N21_3.chart (e.inv s) (o.f z))).im - α₁ z with hθdef
  have hθa : ∀ z ∈ S, ArgOf (θ z) (N21_3.chart (e.inv s) (o.f z)) := by
    intro z hz
    have h := N5_3LiftDivide.argOf_quotient (chartTerm_phase hf (hfK hz)).1 (h₁a z hz)
    rwa [mul_div_cancel_right₀ _ (h₁a z hz).1] at h
  refine ⟨θ, fun z => π + (θ z + θ z) - (L (N21_3.chart (e.inv s) (o.f z))).im + α₂ z,
    hQc.sub h₁, hθa,
    ((continuousOn_const.add ((hQc.sub h₁).add (hQc.sub h₁))).sub hLc).add h₂, ?_⟩
  intro z hz
  have hsq : ArgOf (π + (θ z + θ z)) (-(N21_3.chart (e.inv s) (o.f z)) ^ 2) := by
    have := N29_1.argOf_product argOf_neg_one (N29_1.argOf_product (hθa z hz) (hθa z hz))
    have e2 : (-1 : ℂ) * (N21_3.chart (e.inv s) (o.f z) * N21_3.chart (e.inv s) (o.f z)) =
        -(N21_3.chart (e.inv s) (o.f z)) ^ 2 := by ring
    rwa [e2] at this
  have hci : ArgOf ((L (N21_3.chart (e.inv s) (o.f z))).im - (π + (θ z + θ z)))
      (deriv (N21_3.chart (e.inv s)) (o.f z))⁻¹ := by
    have h := N5_3LiftDivide.argOf_quotient (chartTerm_phase hf (hfK hz)).2.2 hsq
    rwa [mul_div_cancel_left₀ _ hsq.1] at h
  have hc := argOf_inv_ci hci
  rw [inv_inv] at hc
  have h := N29_1.argOf_product hc (h₂a z hz)
  have e3 : -((L (N21_3.chart (e.inv s) (o.f z))).im - (π + (θ z + θ z))) + α₂ z =
      π + (θ z + θ z) - (L (N21_3.chart (e.inv s) (o.f z))).im + α₂ z := by ring
  rwa [e3] at h

/-- **The ray read is the total-field coordinate change.** On the middle cap, `fromExit`'s field
part is the pullback of `x.2` through `F` with additive term `−A·θ − b·log‖F‖ − σ·φ + c`. -/
theorem fromExit_read_eq {U : Window} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (o : Opening) (N : Nest) (x : ExitPair U) (hx : x.1 = e)
    {S : Set ℂ} (hMK : points N.middle.inside ⊆ S)
    {θ φ : ℂ → ℝ} {c : ℝ}
    (hc : ∀ z ∈ S,
      o.windowTerm N p.q p.b z - e.chartTerm p s (N21_3.chart (e.inv s) (o.f z)) =
        -p.A * θ z - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ - p.σ * φ z + c) :
    (o.fromExit N p s x).2 = pullAdd N.middle.inside (fun z => N21_3.chart (e.inv s) (o.f z))
      (fun z => -p.A * θ z - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ - p.σ * φ z + c)
      x.2 := by
  subst hx
  show pullAdd N.middle.inside (localCoord (x.1.inv s) ∘ o.f)
      (fun z => o.windowTerm N p.q p.b z - x.1.chartTerm p s ((localCoord (x.1.inv s) ∘ o.f) z))
      x.2 = _
  exact N4_6FieldRead.pullAdd_congr_on x.2 (fun z _ => rfl) (fun z hz => hc z (hMK hz))

end Chart

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1RayRead =====
section

/-! Node 27.1 (board draft, igc-c2): the ray-step read, assembled.

For a usable opening with a small nest (closed outer cap in `closedBall 0 (3R)`) and the lifted
word of the exit stop, `InteriorTests`' read `o.fromExit N p s x` has as field part the pullback of
`x.2` through `F = chart (inv s) ∘ o.f`, plus `−A·θ − b·log‖F‖ − σ·φ + c`. Here `θ` and `φ` are
continuous lifts of `arg F` and `arg F′` on the open outer cap (`ray_read_eq`).

Cap facts: `isConnected_points'` reproduces the proof of `N37_3.isConnected_points` (N37_3G1
reaches S27, so it is not imported; provenance recorded). The other facts come from `Cap.valid`
and `Cap.within`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- (Proof as in `N37_3.isConnected_points`.) -/
theorem isConnected_points' {A : Cap} (hA : A.valid) : IsConnected (points A.inside) := by
  obtain ⟨z₀, hz₀, hU⟩ := hA.2.2.2.2.2.1
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hc : IsConnected (onSphere A.inside) := by
    rw [hU]
    exact isConnected_connectedComponentIn_iff.2 hz₀
  obtain ⟨_, z, hz, -⟩ := hc.1
  exact ⟨⟨z, hz⟩, hind.isPreconnected_image.1 hc.2⟩

theorem im_pos_of_mem {A : Cap} (hA : A.valid) {w : ℂ} (hw : w ∈ points A.inside) :
    0 < w.im := by
  obtain ⟨z₀, -, hU⟩ := hA.2.2.2.2.2.1
  have h1 : pt w ∈ onSphere A.inside := ⟨w, hw, rfl⟩
  rw [hU] at h1
  obtain ⟨y, hy, hyw⟩ := (connectedComponentIn_subset _ _ h1).1
  have : y = w := OnePoint.coe_injective hyw
  rw [← this]; exact hy

theorem points_subset_of_within {A B : Cap} (h : A.within B) :
    points A.inside ⊆ points B.inside := by
  intro w hw
  obtain ⟨y, hy, hyw⟩ := h.2.2.1 ⟨w, hw, rfl⟩
  have : y = w := OnePoint.coe_injective hyw
  rw [← this]; exact hy

theorem continuousOn_f_of_im (o : Opening) (hz : 0 < o.z.im) {S : Set ℂ}
    (hS : ∀ w ∈ S, 0 < w.im) : ContinuousOn o.f S := by
  have hne : ∀ w ∈ S, w - star o.z ≠ 0 := by
    intro w hw h
    have := congrArg Complex.im (sub_eq_zero.1 h)
    rw [Complex.star_def, Complex.conj_im] at this
    linarith [hS w hw]
  show ContinuousOn (fun w => o.poleImage * (w - o.z) / (w - star o.z)) S
  exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
    (continuousOn_id.sub continuousOn_const) hne

/-- `0` lies in the closed cap: `realPt 0` is on the frontier, through the flat. -/
theorem zero_mem_closure_points {A : Cap} (hA : A.valid) : (0 : ℂ) ∈ closure (points A.inside) := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  rw [hind.closure_eq_preimage_closure_image]
  have hfr : realPt 0 ∈ frontier (onSphere A.inside) := by
    rw [hA.2.2.2.2.2.2.1]
    exact Or.inr ⟨0, ⟨hA.1.le, hA.2.1.le⟩, rfl⟩
  exact frontier_subset_closure hfr

/-- **`sameBranch` of the opening is the explicit lift on a small nest.** -/
theorem sameBranch_f_eq (o : Opening) (N : Nest) (hN : N.valid) (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ∀ w ∈ closure (points N.outer.inside),
      Opening.sameBranch N o.f o.a.w w = OpeningLift.liftF o w := by
  have hpc : IsPreconnected (closure (points N.outer.inside)) :=
    (isConnected_points' hN.2.2.1).2.closure
  have h0 := zero_mem_closure_points hN.2.2.1
  obtain ⟨hc₁, h0₁, ha₁⟩ := OpeningLift.sameBranch_f_spec o N hR hz hK
  obtain ⟨hc₂, h0₂, ha₂⟩ := OpeningLift.exists_lift_f o hR hz hK
  intro w hw
  have hT : ∀ z ∈ closure (points N.outer.inside), ∃ n : ℤ,
      (fun z => Opening.sameBranch N o.f o.a.w z - OpeningLift.liftF o z) z = n * fullTurn :=
    fun z hz' => ArcTurn.argOf_sub (ha₁ z hz') (ha₂ z hz')
  have := turn_const hpc (hc₁.sub hc₂) hT hw h0
  simp only [Pi.sub_apply, h0₁, h0₂, sub_self] at this
  linarith

/-- **`sameBranch` of the opening's derivative is the explicit lift on a small nest.** -/
theorem sameBranch_df_eq (o : Opening) (N : Nest) (hN : N.valid) (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R)) :
    ∀ w ∈ closure (points N.outer.inside),
      Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w = OpeningLift.liftDF o w := by
  have hpc : IsPreconnected (closure (points N.outer.inside)) :=
    (isConnected_points' hN.2.2.1).2.closure
  have h0 := zero_mem_closure_points hN.2.2.1
  obtain ⟨hc₁, h0₁, ha₁⟩ := OpeningLift.sameBranch_df_spec o N hR hz hK
  obtain ⟨hc₂, h0₂, ha₂⟩ := OpeningLift.exists_lift_df o hR hz hK
  intro w hw
  have hT : ∀ z ∈ closure (points N.outer.inside), ∃ n : ℤ,
      (fun z => Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z - OpeningLift.liftDF o z) z =
        n * fullTurn :=
    fun z hz' => ArcTurn.argOf_sub (ha₁ z hz') (ha₂ z hz')
  have := turn_const hpc (hc₁.sub hc₂) hT hw h0
  simp only [Pi.sub_apply, h0₁, h0₂, sub_self] at this
  linarith

/-- **The window term in closed form on a small nest.** -/
theorem windowTerm_eq (o : Opening) (N : Nest) (hN : N.valid) (hR : 0 < o.R)
    (hz : 8 * o.R < o.z.im) (hK : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R))
    (q b : ℝ) {w : ℂ} (hw : w ∈ closure (points N.outer.inside)) :
    o.windowTerm N q b w = o.a.strength q * OpeningLift.liftF o w + b * Real.log ‖o.f w‖ -
      chi q * OpeningLift.liftDF o w := by
  show o.a.strength q * Opening.sameBranch N o.f o.a.w w + b * Real.log ‖o.f w‖ -
      chi q * Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) w = _
  rw [sameBranch_f_eq o N hN hR hz hK w hw, sameBranch_df_eq o N hN hR hz hK w hw]

variable {e : PlaneRay} {s : ℝ}

/-- **The ray-step read.** -/
theorem ray_read_eq {U : Window} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (hq : 0 < p.q) (o : Opening) (N : Nest) (hu : o.usable N)
    (ho : o.a = e.lifted p.ρ s)
    (hsmall : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R))
    (x : ExitPair U) (hx : x.1 = e) :
    ∃ (θ φ : ℂ → ℝ) (c : ℝ), ContinuousOn θ (points N.outer.inside) ∧
      (∀ z ∈ points N.outer.inside, ArgOf (θ z) (N21_3.chart (e.inv s) (o.f z))) ∧
      ContinuousOn φ (points N.outer.inside) ∧
      (∀ z ∈ points N.outer.inside,
        ArgOf (φ z) (deriv (N21_3.chart (e.inv s)) (o.f z) * deriv o.f z)) ∧
      (o.fromExit N p s x).2 = pullAdd N.middle.inside (fun z => N21_3.chart (e.inv s) (o.f z))
        (fun z => -p.A * θ z - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖ - p.σ * φ z + c)
        x.2 := by
  obtain ⟨⟨-, hR, hz8, -⟩, hN, hzc⟩ := hu
  have hz : 0 < o.z.im := by linarith
  set S := points N.outer.inside with hSdef
  have hSH : ∀ w ∈ S, 0 < w.im := fun w hw => im_pos_of_mem hN.2.2.1 hw
  have hfc : ContinuousOn o.f S := continuousOn_f_of_im o hz hSH
  have hfK : MapsTo o.f S (N21_3.puncDisc : Set ℂ) := fun w hw =>
    OpeningLift.f_mem_puncDisc o hz (hSH w hw) (fun h => hzc (h ▸ subset_closure hw))
  have hs1 := OpeningLift.sameBranch_f_spec o N hR hz8 hsmall
  have hs2 := OpeningLift.sameBranch_df_spec o N hR hz8 hsmall
  have h₁ := hs1.1.mono (subset_closure : S ⊆ closure S)
  have h₁a : ∀ z ∈ S, ArgOf (Opening.sameBranch N o.f o.a.w z) (o.f z) :=
    fun z hz => hs1.2.2 z (subset_closure hz)
  have h₂ := hs2.1.mono (subset_closure : S ⊆ closure S)
  have h₂a : ∀ z ∈ S,
      ArgOf (Opening.sameBranch N (deriv o.f) (o.a.w + π / 2) z) (deriv o.f z) :=
    fun z hz => hs2.2.2 z (subset_closure hz)
  have hK : IsPreconnected S := (isConnected_points' hN.2.2.1).2
  have hstr : o.a.strength p.q = p.a := by rw [ho]; exact strength_lifted p e s hq
  obtain ⟨θ, φ, hθ, hθa, hφ, hφa⟩ := exists_lifts_F hf o N hfc hfK h₁ h₁a h₂ h₂a
  obtain ⟨c, hc⟩ := exists_window_chart_const hf p o N hK hstr hfc hfK h₁ h₁a h₂ h₂a hθ hθa hφ hφa
  have hMS : points N.middle.inside ⊆ S := points_subset_of_within hN.2.2.2.2
  exact ⟨θ, φ, c, hθ, hθa, hφ, hφa, fromExit_read_eq hf p o N x hx hMS hc⟩

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapTrap =====
section

/-! Node 27.1 (board draft, igc-c2): **the cap trap.**

A path in the closed upper half-plane that starts in the closure of a cap window stays there
until it meets the cap edge (`mem_closure_of_isPreconnected`). Only the component clause
`IsComp (half \ edge.trace) (onSphere inside)` of `Cap.valid` is used, together with the
closedness of the edge trace.

Applied to the opening-coordinate tip `o.inv (r.tip t)` of a valid radial path, up to the exit
clock of the inner cap (`before_exit`), this gives the per-cap side conditions of the map-back:
* the tip never meets the pole image of the opening before the exit, because `‖o.inv v‖ → ∞` as
  `v → poleImage` while the curve stays in the bounded closed cap (`pole ∉ closure`);
* the opening-coordinate curve lies in the closed cap, hence in a fixed closed half-disc of
  radius `R`, before the exit.
The initial conditions hold at a stop where `o.a.w` is the tip angle (`inv_cis_w`,
`cis_w_ne_poleImage`, and `realPt 0` on the cap frontier). -/

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapTrap

/-- Points of a window that is a component of `half \ E` lie in the open upper half-plane. -/
theorem im_pos_of_mem {W : Window} {E : Set Sph} (hW : IsComp (half \ E) (onSphere W)) {w : ℂ}
    (hw : w ∈ points W) : 0 < w.im := by
  obtain ⟨z0, -, hWe⟩ := hW
  have h1 : pt w ∈ onSphere W := mem_image_of_mem _ hw
  rw [hWe] at h1
  obtain ⟨w', hw', he⟩ := (connectedComponentIn_subset _ _ h1).1
  have hww : w' = w := OnePoint.coe_injective he
  rw [← hww]
  exact hw'

/-- **Local trap.** Near a point of the closed window off the edge, every point of the closed
upper half-plane is in the closed window. -/
theorem local_mem_closure {W : Window} {E : Set Sph} (hW : IsComp (half \ E) (onSphere W))
    (hE : IsClosed (pt ⁻¹' E)) {x : ℂ} (hx : x ∈ closure (points W)) (hxE : pt x ∉ E) :
    ∃ ε > 0, ∀ y : ℂ, dist y x < ε → 0 ≤ y.im → y ∈ closure (points W) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hE.isOpen_compl x hxE
  refine ⟨ε, hε, ?_⟩
  obtain ⟨z0, hz0, hWe⟩ := hW
  have hVc : IsPreconnected (ball x ε ∩ {z : ℂ | 0 < z.im}) :=
    ((convex_ball x ε).inter (convex_halfSpace_im_gt 0)).isPreconnected
  obtain ⟨b, hbW, hbx⟩ := Metric.mem_closure_iff.1 hx ε hε
  have hbH : 0 < b.im := im_pos_of_mem ⟨z0, hz0, hWe⟩ hbW
  have hsub : pt '' (ball x ε ∩ {z : ℂ | 0 < z.im}) ⊆ half \ E := by
    rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩
    exact ⟨⟨z, hzH, rfl⟩, hball hzb⟩
  have hbmem : pt b ∈ pt '' (ball x ε ∩ {z : ℂ | 0 < z.im}) := by
    refine mem_image_of_mem _ ⟨?_, hbH⟩
    rw [mem_ball, dist_comm]
    exact hbx
  have hcc : pt '' (ball x ε ∩ {z : ℂ | 0 < z.im}) ⊆ onSphere W := by
    have h1 := (hVc.image pt (OnePoint.continuous_coe : Continuous pt).continuousOn).subset_connectedComponentIn
      hbmem hsub
    have h2 : pt b ∈ connectedComponentIn (half \ E) z0 := by
      rw [← hWe]
      exact mem_image_of_mem _ hbW
    rw [hWe, connectedComponentIn_eq h2]
    exact h1
  have hVW : ball x ε ∩ {z : ℂ | 0 < z.im} ⊆ points W := by
    intro z hz
    obtain ⟨z', hz', he⟩ := hcc (mem_image_of_mem _ hz)
    have hzz : z' = z := OnePoint.coe_injective he
    rw [← hzz]
    exact hz'
  intro y hy hyi
  refine closure_mono hVW ?_
  have hlim : Tendsto (fun δ : ℝ => y + (δ : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous (fun δ : ℝ => y + (δ : ℂ) * Complex.I) := by fun_prop
    have h := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hd : 0 < ε - dist y x := sub_pos.2 hy
  filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ
  have hnorm : dist (y + (δ : ℂ) * Complex.I) y = δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ.1]
  have him : (y + (δ : ℂ) * Complex.I).im = y.im + δ := by simp
  refine ⟨?_, ?_⟩
  · rw [mem_ball]
    have htri := dist_triangle (y + (δ : ℂ) * Complex.I) y x
    linarith [hδ.2]
  · show 0 < (y + (δ : ℂ) * Complex.I).im
    rw [him]
    linarith [hδ.1]

/-- **The trap.** A continuous path on a preconnected parameter set, in the closed upper
half-plane and off the edge, that meets the closed window once stays in it. -/
theorem mem_closure_of_isPreconnected {W : Window} {E : Set Sph}
    (hW : IsComp (half \ E) (onSphere W)) (hE : IsClosed (pt ⁻¹' E)) {α : Type*}
    [TopologicalSpace α] {S : Set α} (hS : IsPreconnected S) {γ : α → ℂ}
    (hγ : ContinuousOn γ S) (him : ∀ u ∈ S, 0 ≤ (γ u).im) (hnE : ∀ u ∈ S, pt (γ u) ∉ E)
    {u0 : α} (hu0 : u0 ∈ S) (h0 : γ u0 ∈ closure (points W)) :
    ∀ u ∈ S, γ u ∈ closure (points W) := by
  haveI := Subtype.preconnectedSpace hS
  have hc : Continuous (S.restrict γ) := hγ.restrict
  obtain ⟨T, hT⟩ : ∃ T : Set S, T = (S.restrict γ) ⁻¹' closure (points W) := ⟨_, rfl⟩
  have hcl : IsClosed T := by
    rw [hT]
    exact isClosed_closure.preimage hc
  have hop : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    rw [hT] at hu ⊢
    have hu' : γ u ∈ closure (points W) := hu
    obtain ⟨ε, hε, hloc⟩ := local_mem_closure hW hE hu' (hnE u u.2)
    have hnb : S.restrict γ ⁻¹' ball (γ u) ε ∈ 𝓝 u :=
      hc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
    filter_upwards [hnb] with v hv
    have hv' : dist (γ v) (γ u) < ε := hv
    exact hloc (γ v) hv' (him v v.2)
  have hne : T.Nonempty := ⟨⟨u0, hu0⟩, by rw [hT]; exact h0⟩
  have huniv : T = univ := IsClopen.eq_univ ⟨hcl, hop⟩ hne
  intro u hu
  have hmem : (⟨u, hu⟩ : S) ∈ T := by
    rw [huniv]
    exact mem_univ _
  rw [hT] at hmem
  exact hmem

/-- **A closed window missing the pole is bounded.** -/
theorem exists_norm_le_of_pole {W : Window} (hp : pole ∉ closure (onSphere W)) :
    ∃ R, ∀ x ∈ closure (points W), ‖x‖ ≤ R := by
  have hmem : (closure (onSphere W))ᶜ ∈ 𝓝 (OnePoint.infty : Sph) :=
    isClosed_closure.isOpen_compl.mem_nhds hp
  obtain ⟨s, ⟨-, hsc⟩, hss⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hmem
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hsc.isBounded
  refine ⟨R, fun x hx => hR x ?_⟩
  by_contra hxs
  have h1 : pt x ∈ closure (onSphere W) :=
    image_closure_subset_closure_image (OnePoint.continuous_coe : Continuous pt) (mem_image_of_mem _ hx)
  exact hss (Or.inl ⟨x, hxs, rfl⟩) h1

/-- **The opening inverse blows up at the pole image.** -/
theorem tendsto_norm_inv (o : Opening) (hz : 0 < o.z.im) :
    Tendsto (fun v => ‖o.inv v‖) (𝓝[≠] o.poleImage) atTop := by
  have hP : o.poleImage ≠ 0 := OpeningLift.poleImage_ne_zero o hz
  have hD : star o.z - o.z ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h'
    linarith
  have hC : 0 < ‖o.poleImage * star o.z - o.poleImage * o.z‖ := by
    rw [← mul_sub]
    exact norm_pos_iff.2 (mul_ne_zero hP hD)
  have hnum : Tendsto (fun v => ‖v * star o.z - o.poleImage * o.z‖) (𝓝[≠] o.poleImage)
      (𝓝 ‖o.poleImage * star o.z - o.poleImage * o.z‖) := by
    have hc : Continuous fun v : ℂ => ‖v * star o.z - o.poleImage * o.z‖ := by fun_prop
    exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun v => ‖v - o.poleImage‖⁻¹) (𝓝[≠] o.poleImage) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hc : Continuous fun v : ℂ => ‖v - o.poleImage‖ := by fun_prop
      have h := hc.tendsto o.poleImage
      rw [sub_self, norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun v hv => ?_
      have hv' : v ≠ o.poleImage := hv
      exact norm_pos_iff.2 (sub_ne_zero.2 hv')
  refine (Tendsto.pos_mul_atTop hC hnum hden).congr fun v => ?_
  show ‖v * star o.z - o.poleImage * o.z‖ * ‖v - o.poleImage‖⁻¹ = ‖o.inv v‖
  unfold Opening.inv
  rw [norm_div, div_eq_mul_inv]

/-- **The trap for the opening-coordinate tip.** Up to a time `T` before which the curve
`pt (o.inv (τ t))` avoids the edge of a valid cap, a continuous path `τ` in the closed disc that
starts off the pole image, in the closed cap, never meets the pole image and stays in the closed
cap, up to and including `T`. -/
theorem trap (o : Opening) (hz : 0 < o.z.im) {A : Cap} (hA : A.valid) {τ : ℝ≥0 → ℂ}
    (hτ : Continuous τ) (h1 : ∀ t, ‖τ t‖ ≤ 1) (h0P : τ 0 ≠ o.poleImage)
    (h0 : o.inv (τ 0) ∈ closure (points A.inside)) {T : ℝ≥0}
    (hT : ∀ t < T, pt (o.inv (τ t)) ∉ A.edge.trace) :
    ∀ t ≤ T, τ t ≠ o.poleImage ∧ o.inv (τ t) ∈ closure (points A.inside) := by
  have hW : IsComp (half \ A.edge.trace) (onSphere A.inside) := hA.2.2.2.2.2.1
  have hcpt : IsCompact A.edge.trace := isCompact_Icc.image (N17_2Window.continuous_run A.edge)
  have hE : IsClosed (pt ⁻¹' A.edge.trace) := hcpt.isClosed.preimage (OnePoint.continuous_coe : Continuous pt)
  obtain ⟨R, hR⟩ := exists_norm_le_of_pole hA.2.2.2.2.2.2.2
  -- membership on an initial interval where the tip avoids the pole image and the edge
  have hmem : ∀ u, (∀ v ≤ u, τ v ≠ o.poleImage) →
      (∀ v ≤ u, pt (o.inv (τ v)) ∉ A.edge.trace) →
      o.inv (τ u) ∈ closure (points A.inside) := by
    intro u hP hE'
    refine mem_closure_of_isPreconnected hW hE (S := Icc 0 u) isPreconnected_Icc
      (γ := fun v => o.inv (τ v)) ?_ (fun v hv => ?_) (fun v hv => hE' v hv.2) (u0 := 0)
      ⟨le_rfl, zero_le⟩ h0 u ⟨zero_le, le_rfl⟩
    · intro v hv
      exact ((OpeningLift.continuousAt_inv o (hP v hv.2)).comp_of_eq hτ.continuousAt rfl).continuousWithinAt
    · exact OpeningLift.im_inv_nonneg o hz (h1 v) (hP v hv.2)
  -- the tip never meets the pole image up to `T`
  have hnoP : ∀ t ≤ T, τ t ≠ o.poleImage := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨t, htT, htP⟩ := hcon
    obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ≥0, Z = Iic T ∩ τ ⁻¹' {o.poleImage} := ⟨_, rfl⟩
    have hZc : IsClosed Z := by
      rw [hZ]
      exact isClosed_Iic.inter (isClosed_singleton.preimage hτ)
    have hZne : Z.Nonempty := ⟨t, by rw [hZ]; exact ⟨htT, htP⟩⟩
    obtain ⟨t1, ht1e⟩ : ∃ t1, t1 = sInf Z := ⟨_, rfl⟩
    have ht1 : t1 ∈ Z := by
      rw [ht1e]
      exact hZc.csInf_mem hZne (OrderBot.bddBelow Z)
    rw [hZ] at ht1
    have ht1T : t1 ≤ T := ht1.1
    have ht1P : τ t1 = o.poleImage := ht1.2
    have hbefore : ∀ v < t1, τ v ≠ o.poleImage := by
      intro v hv hvP
      have hvZ : v ∈ Z := by
        rw [hZ]
        exact ⟨hv.le.trans ht1T, hvP⟩
      have hlt : v < sInf Z := by
        rw [← ht1e]
        exact hv
      exact notMem_of_lt_csInf hlt (OrderBot.bddBelow Z) hvZ
    have ht1pos : 0 < t1 := pos_iff_ne_zero.2 fun h => h0P (h ▸ ht1P)
    have hbd : ∀ v < t1, ‖o.inv (τ v)‖ ≤ R := fun v hv =>
      hR _ (hmem v (fun w hw => hbefore w (hw.trans_lt hv))
        (fun w hw => hT w ((hw.trans_lt hv).trans_le ht1T)))
    haveI : (𝓝[<] t1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht1pos⟩
    have htend : Tendsto τ (𝓝[<] t1) (𝓝[≠] o.poleImage) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := hτ.tendsto t1
        rw [ht1P] at h
        exact h.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun v hv => ?_
        have hv' : v < t1 := hv
        exact hbefore v hv'
    have hblow := ((tendsto_norm_inv o hz).comp htend).eventually_gt_atTop R
    have hleft : ∀ᶠ v in 𝓝[<] t1, v < t1 := self_mem_nhdsWithin
    obtain ⟨v, hv1, hv2⟩ := (hblow.and hleft).exists
    have hv1' : R < ‖o.inv (τ v)‖ := hv1
    exact absurd (hbd v hv2) (not_le.2 hv1')
  intro t ht
  refine ⟨hnoP t ht, ?_⟩
  rcases eq_or_lt_of_le ht with h | h
  · rw [h]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with h0' | hpos
    · rw [← h0']
      exact h0
    · haveI : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      have hc : ContinuousAt (fun v => o.inv (τ v)) T :=
        (OpeningLift.continuousAt_inv o (hnoP T le_rfl)).comp_of_eq hτ.continuousAt rfl
      have hlim : Tendsto (fun v => o.inv (τ v)) (𝓝[<] T) (𝓝 (o.inv (τ T))) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      refine isClosed_closure.mem_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hv' : v < T := hv
      exact hmem v (fun w hw => hnoP w (hw.trans hv'.le)) (fun w hw => hT w (hw.trans_lt hv'))
  · exact hmem t (fun w hw => hnoP w (hw.trans ht)) (fun w hw => hT w (hw.trans_lt h))

/-- The tip of a valid radial path of infinite life is continuous. -/
theorem continuous_tip {r : Radial} (hv : r.valid) (hl : r.life = ⊤) : Continuous r.tip := by
  have h := hv.1
  rw [hl] at h
  have hu : {t : ℝ≥0 | (t : ENNReal) < ⊤} = univ := by
    ext t
    simp
  rwa [hu, continuousOn_univ] at h

/-- **Before the exit.** Up to and including the exit clock of the inner cap, the tip of a valid
radial path avoids the pole image and its opening coordinate lies in the closed inner cap. -/
theorem before_exit (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid) {r : Radial}
    (hv : r.valid) (hl : r.life = ⊤) (h0P : r.tip 0 ≠ o.poleImage)
    (h0 : o.inv (r.tip 0) ∈ closure (points N.inner.inside)) :
    ∀ t ≤ o.exitClock N r,
      r.tip t ≠ o.poleImage ∧ o.inv (r.tip t) ∈ closure (points N.inner.inside) := by
  refine trap o hz hN (continuous_tip hv hl) (MapBack.tip_norm_le_one hv hl) h0P h0 ?_
  intro t ht
  unfold Opening.exitClock at ht
  have hn := notMem_of_lt_csInf ht (OrderBot.bddBelow _)
  exact hn

/-- **Bounded edge before the exit.** There is a radius `R` with `‖o.inv (r.tip t)‖ ≤ R` and
`0 ≤ (o.inv (r.tip t)).im` up to the exit clock: the edge points lie in the compact
`pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R}` (MapBackCode's set `K`). -/
theorem bound_before_exit (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (h0P : r.tip 0 ≠ o.poleImage)
    (h0 : o.inv (r.tip 0) ∈ closure (points N.inner.inside)) :
    ∃ R, ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage ∧
      0 ≤ (o.inv (r.tip t)).im ∧ ‖o.inv (r.tip t)‖ ≤ R := by
  obtain ⟨R, hR⟩ := exists_norm_le_of_pole hN.2.2.2.2.2.2.2
  refine ⟨R, fun t ht => ?_⟩
  obtain ⟨hP, hm⟩ := before_exit o hz N hN hv hl h0P h0 t ht
  exact ⟨hP, OpeningLift.im_inv_nonneg o hz (MapBack.tip_norm_le_one hv hl t) hP, hR _ hm⟩

/-! ### Initial conditions at a stop -/

/-- The opening inverse sends the tip angle to `0`. -/
theorem inv_cis_w (o : Opening) (hz : 0 < o.z.im) : o.inv (cis o.a.w) = 0 := by
  have hz0 : o.z ≠ 0 := OpeningLift.z_ne_zero o hz
  unfold Opening.inv Opening.poleImage
  rw [div_mul_cancel₀ _ hz0, sub_self, zero_div]

/-- The tip angle is not the pole image (`z` is off the real line). -/
theorem cis_w_ne_poleImage (o : Opening) (hz : 0 < o.z.im) : cis o.a.w ≠ o.poleImage := by
  intro h
  have hz0 : o.z ≠ 0 := OpeningLift.z_ne_zero o hz
  have hc : cis o.a.w ≠ 0 := Complex.exp_ne_zero _
  unfold Opening.poleImage at h
  rw [eq_div_iff hz0] at h
  have h2 := mul_left_cancel₀ hc h
  have h3 := congrArg Complex.im h2
  rw [Complex.star_def, Complex.conj_im] at h3
  linarith

/-- **Before the exit, from the stop data.** If the radial tip starts at the tip angle of the
opening (`r.tip 0 = cis o.a.w`, e.g. by `N20_2.radialTip_time_zero` with `r.W 0 = o.a.w`), the
initial conditions of `before_exit` hold. -/
theorem bound_before_exit_of_start (o : Opening) (hz : 0 < o.z.im) (N : Nest)
    (hN : N.inner.valid) {r : Radial} (hv : r.valid) (hl : r.life = ⊤)
    (h0 : r.tip 0 = cis o.a.w) :
    ∃ R, ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage ∧
      0 ≤ (o.inv (r.tip t)).im ∧ ‖o.inv (r.tip t)‖ ≤ R := by
  refine bound_before_exit o hz N hN hv hl (h0 ▸ cis_w_ne_poleImage o hz) ?_
  rw [h0, inv_cis_w o hz]
  exact zero_mem_closure_points hN

/-- The radial tip at time `0` is the boundary point of the driver. -/
theorem tip_zero {r : Radial} (hv : r.valid) (hl : r.life = ⊤) : r.tip 0 = cis (r.W 0) :=
  N20_2.radialTip_time_zero (hv.2 0 (by rw [hl]; exact ENNReal.coe_lt_top))

/-- **The map-back side conditions of a cap step, from the stop data.** For a valid radial path
of infinite life starting at the tip angle of the opening, the tip avoids the pole image up to the
exit clock (MapBack's `hne`), and every point of the raw edge curve lies in the compact
`pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R}` (MapBack's `hK` with MapBackCode's `K`). -/
theorem edgeRaw_mem (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (h0 : r.tip 0 = cis o.a.w) :
    ∃ R, ∃ hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage,
      ∀ u, MapBack.edgeRaw o N r (continuous_tip hv hl) hne u ∈
        pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} := by
  obtain ⟨R, hR⟩ := bound_before_exit_of_start o hz N hN hv hl h0
  refine ⟨R, fun t ht => (hR t ht).1, fun u => ?_⟩
  have hle := MapBack.toNNReal_mul_le (o.exitClock N r) u
  exact ⟨o.inv (r.tip ((o.exitClock N r : ℝ) * (u : ℝ)).toNNReal),
    ⟨(hR _ hle).2.1, (hR _ hle).2.2⟩, rfl⟩

end CapTrap

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapExit =====
section

/-! Node 27.1 (board draft, igc-c2): **the cap exit happens, at a positive time.**

* `exists_tip_lt`: the tip of a radial Loewner path with continuous driver comes arbitrarily
  close to `0`. If the tips stayed outside `ball 0 δ`, that ball would lie in every radial domain
  (the component of `D` minus the tips that contains `0`). The Schwarz bound for the normalized
  map `g_t` (`g_t 0 = 0`, `g_t' 0 = e^t`, `g_t` into `D`) would then give `e^t ≤ 1/δ` for all `t`.
  The holomorphy of `g_t` is taken from the univalent inverse, as in Lib `N20_1.radialDomain_ne_D`.
* `exit_mem`: if the opening point `o.z` is off the closed inner cap, the tip in opening
  coordinates reaches the inner edge. Otherwise, by the trap (`CapTrap.trap`), it would stay in
  the closed cap forever, so the radial tip would stay in the compact `o.f '' closure`, which
  misses `0`. The exit clock is attained (`csInf_mem_closure` and continuity at the exit clock).
* `zero_not_mem_edge`: `pt 0` is not on the crosscut edge of a valid cap.
* `edge_clock_pos`: the raw edge curve has positive length. It starts at `pt 0` and ends on the
  edge (`N15_1.clock_pos_of`). This is MapBack's side condition `hL`. -/

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapExit

/-- **The radial tip comes arbitrarily close to `0`.** -/
theorem exists_tip_lt {W : Angle} (hW : Continuous W) (hdg : ∀ t, diskGenerated W t) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ t : ℝ≥0, ‖radialTip W t‖ < δ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = (Real.log (1 / δ) + 1).toNNReal := ⟨_, rfl⟩
  have hw := RadSew.contW hW t
  let f := radialInv W t
  have hf : DifferentiableOn ℂ f D := radialInv_differentiableOn hw
  have hbij : BijOn f D (radialDomain W t) := RadGen.bijOn_radialInv hw
  have hD : IsOpen D := isOpen_ball
  let e := QuantumZipper.CA.univalentOPH hD hf hbij.injOn
  have hge : EqOn (radialMap W t) e.symm (radialDomain W t) := by
    intro z hz
    have hs : radialMap W t z ∈ D := radialMap_mem hz
    have hse : radialMap W t z ∈ e.source := hs
    have he := e.left_inv hse
    change e.symm (radialInv W t (radialMap W t z)) = radialMap W t z at he
    rw [radialInv_radialMap hz] at he
    exact he.symm
  have hderiv := QuantumZipper.CA.differentiableOn_univalentOPH_symm hD hf hbij.injOn
  rw [hbij.image_eq] at hderiv
  have hd : DifferentiableOn ℂ (radialMap W t) (radialDomain W t) := hderiv.congr hge
  have h₀ : radialMap W t 0 = 0 := RadGen.radialMap_zero hw
  -- the ball of radius `δ` lies in the radial domain
  have hU := (hdg t).2.2.2.2.2
  have hball : ball (0 : ℂ) δ ⊆ radialDomain W t := by
    have hU' : radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := hU
    rw [hU']
    refine (convex_ball (0 : ℂ) δ).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hδ) ?_
    intro z hz
    have hz1 : ‖z‖ < δ := mem_ball_zero_iff.1 hz
    refine ⟨mem_ball_zero_iff.2 (lt_of_lt_of_le hz1 hδ1), ?_⟩
    rintro ⟨τ, -, hτ⟩
    have h1 := hcon τ
    rw [hτ] at h1
    linarith
  have hmap : MapsTo (radialMap W t) (ball (0 : ℂ) δ) (closedBall (radialMap W t 0) 1) := by
    rw [h₀]
    intro z hz
    exact ball_subset_closedBall (radialMap_mem (hball hz))
  have hbound := Complex.norm_deriv_le_div_of_mapsTo_ball (hd.mono hball) hmap hδ
  rw [RadGen.deriv_radialMap_zero hw, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hbound
  have htt : Real.log (1 / δ) + 1 ≤ (t : ℝ) := by
    rw [ht]
    exact Real.le_coe_toNNReal _
  have hlt : 1 / δ < Real.exp (t : ℝ) := by
    have h1 : Real.exp (Real.log (1 / δ)) = 1 / δ := Real.exp_log (by positivity)
    rw [← h1]
    exact Real.exp_lt_exp.2 (by linarith)
  linarith

/-- `pt 0` is not on the edge of a valid cap. The edge is a crosscut of the half-plane from
`realPt l` to `realPt r` with `l < 0 < r`. -/
theorem zero_not_mem_edge {A : Cap} (hA : A.valid) : pt 0 ∉ A.edge.trace := by
  rintro ⟨u, hu, hpu⟩
  obtain ⟨hl, hr, hcc, hs, hf, -⟩ := hA
  rcases eq_or_lt_of_le hu.1 with h0 | h0
  · have hstart : A.edge.run 0 = realPt A.l := hs
    rw [← h0] at hpu
    rw [hpu] at hstart
    have := OnePoint.coe_injective hstart
    have h' := congrArg Complex.re this
    simp at h'
    linarith
  rcases eq_or_lt_of_le hu.2 with h1 | h1
  · have hfin : A.edge.run 1 = realPt A.r := hf
    rw [h1] at hpu
    rw [hpu] at hfin
    have := OnePoint.coe_injective hfin
    have h' := congrArg Complex.re this
    simp at h'
    linarith
  · have hopen : A.edge.run u ∈ half := hcc.1.2.1 ⟨u, ⟨h0, h1⟩, rfl⟩
    rw [hpu] at hopen
    obtain ⟨w, hw, hwe⟩ := hopen
    have hw0 : w = 0 := OnePoint.coe_injective hwe
    have hwi : 0 < w.im := hw
    rw [hw0, Complex.zero_im] at hwi
    exact lt_irrefl 0 hwi

/-- **The exit happens, at the exit clock.** -/
theorem exit_mem (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid) {r : Radial}
    (hv : r.valid) (hl : r.life = ⊤) (hW : Continuous r.W) (h0 : r.tip 0 = cis o.a.w)
    (hzN : o.z ∉ closure (points N.inner.inside)) :
    pt (o.inv (r.tip (o.exitClock N r))) ∈ N.inner.edge.trace := by
  have hτ := CapTrap.continuous_tip hv hl
  have h0P : r.tip 0 ≠ o.poleImage := h0 ▸ CapTrap.cis_w_ne_poleImage o hz
  have h00 : o.inv (r.tip 0) ∈ closure (points N.inner.inside) := by
    rw [h0, CapTrap.inv_cis_w o hz]
    exact zero_mem_closure_points hN
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ≥0, S = {t | pt (o.inv (r.tip t)) ∈ N.inner.edge.trace} :=
    ⟨_, rfl⟩
  -- the hitting set is nonempty
  have hSne : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hnot : ∀ t, pt (o.inv (r.tip t)) ∉ N.inner.edge.trace := fun t ht => by
      have : t ∈ S := by rw [hS]; exact ht
      rw [hne] at this
      exact absurd this (notMem_empty t)
    have hall : ∀ t, r.tip t ≠ o.poleImage ∧
        o.inv (r.tip t) ∈ closure (points N.inner.inside) := fun t =>
      CapTrap.trap o hz hN hτ (MapBack.tip_norm_le_one hv hl) h0P h00
        (T := t) (fun t' _ => hnot t') t le_rfl
    -- the closed cap is compact and misses `o.z`; its image under `o.f` misses `0`
    obtain ⟨R, hR⟩ := CapTrap.exists_norm_le_of_pole hN.2.2.2.2.2.2.2
    have hKc : IsCompact (closure (points N.inner.inside)) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure
        (isBounded_iff_forall_norm_le.2 ⟨R, hR⟩)
    have hKim : ∀ w ∈ closure (points N.inner.inside), 0 ≤ w.im := by
      intro w hw
      have hsub : points N.inner.inside ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz' =>
        (CapTrap.im_pos_of_mem hN.2.2.2.2.2.1 hz').le
      exact closure_minimal hsub (isClosed_le continuous_const Complex.continuous_im) hw
    have hfc : ContinuousOn o.f (closure (points N.inner.inside)) := fun w hw =>
      (OpeningLift.continuousAt_f o hz (hKim w hw)).continuousWithinAt
    have hcpt : IsCompact (o.f '' closure (points N.inner.inside)) := hKc.image_of_continuousOn hfc
    have hne0 : ∀ y ∈ o.f '' closure (points N.inner.inside), y ≠ 0 := by
      rintro _ ⟨w, hw, rfl⟩ h
      have hP : o.poleImage ≠ 0 := OpeningLift.poleImage_ne_zero o hz
      have hwz : w ≠ o.z := fun h' => hzN (h' ▸ hw)
      have hws : w - star o.z ≠ 0 := by
        intro h'
        have h2 := congrArg Complex.im h'
        rw [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at h2
        linarith [hKim w hw]
      unfold Opening.f at h
      rw [div_eq_zero_iff] at h
      rcases h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact hP h
        · exact hwz (sub_eq_zero.1 h)
      · exact hws h
    -- a positive lower bound for the norm on the image
    obtain ⟨δ, hδ, hδle⟩ : ∃ δ > 0, ∀ y ∈ o.f '' closure (points N.inner.inside), δ ≤ ‖y‖ := by
      rcases (o.f '' closure (points N.inner.inside)).eq_empty_or_nonempty with he | he
      · exact ⟨1, one_pos, fun y hy => by rw [he] at hy; exact absurd hy (notMem_empty y)⟩
      obtain ⟨y0, hy0, hmin⟩ := hcpt.exists_isMinOn he continuous_norm.continuousOn
      exact ⟨‖y0‖, norm_pos_iff.2 (hne0 y0 hy0), fun y hy => isMinOn_iff.1 hmin y hy⟩
    obtain ⟨t, htlt⟩ := exists_tip_lt hW (fun t => hv.2 t (by rw [hl]; exact ENNReal.coe_lt_top))
      (lt_min hδ one_pos) (min_le_right _ _)
    have hmem : r.tip t ∈ o.f '' closure (points N.inner.inside) :=
      ⟨o.inv (r.tip t), (hall t).2, OpeningLift.f_inv o hz (hall t).1⟩
    have h1 := hδle _ hmem
    have h2 : ‖r.tip t‖ < δ := lt_of_lt_of_le htlt (min_le_left _ _)
    exact absurd h1 (not_le.2 h2)
  -- the exit clock is in the closure of the hitting set, and the curve is continuous there
  have hT : o.exitClock N r = sInf S := by
    rw [hS]
    rfl
  have hcl : o.exitClock N r ∈ closure S := by
    rw [hT]
    exact csInf_mem_closure hSne (OrderBot.bddBelow S)
  have hnoP := (CapTrap.before_exit o hz N hN hv hl h0P h00 _ le_rfl).1
  have hcont : ContinuousAt (fun t => pt (o.inv (r.tip t))) (o.exitClock N r) :=
    (OnePoint.continuous_coe : Continuous pt).continuousAt.comp_of_eq
      ((OpeningLift.continuousAt_inv o hnoP).comp_of_eq hτ.continuousAt rfl) rfl
  have himg := mem_closure_image hcont hcl
  have hsub : (fun t => pt (o.inv (r.tip t))) '' S ⊆ N.inner.edge.trace := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hS] at ht
    exact ht
  have hEc : IsClosed N.inner.edge.trace :=
    (isCompact_Icc.image (N17_2Window.continuous_run N.inner.edge)).isClosed
  exact closure_minimal hsub hEc himg

/-- **The raw edge curve has positive length** (MapBack's side condition `hL`). -/
theorem edge_clock_pos (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {r : Radial} (hv : r.valid) (hl : r.life = ⊤) (hW : Continuous r.W) (h0 : r.tip 0 = cis o.a.w)
    (hzN : o.z ∉ closure (points N.inner.inside))
    (hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage) :
    0 < Curve.clock (MapBack.edgeRaw o N r (CapTrap.continuous_tip hv hl) hne) 1 := by
  refine N15_1.clock_pos_of ?_
  have he0 : MapBack.edgeRaw o N r (CapTrap.continuous_tip hv hl) hne 0 = pt 0 := by
    show pt (o.inv (r.tip (((o.exitClock N r : ℝ) * ((0 : unitInterval) : ℝ)).toNNReal))) = pt 0
    have hz0 : ((o.exitClock N r : ℝ) * ((0 : unitInterval) : ℝ)).toNNReal = 0 := by
      simp
    rw [hz0, h0, CapTrap.inv_cis_w o hz]
  have he1 : MapBack.edgeRaw o N r (CapTrap.continuous_tip hv hl) hne 1 =
      pt (o.inv (r.tip (o.exitClock N r))) := by
    show pt (o.inv (r.tip (((o.exitClock N r : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal))) = _
    have hz1 : ((o.exitClock N r : ℝ) * ((1 : unitInterval) : ℝ)).toNNReal = o.exitClock N r := by
      simp
    rw [hz1]
  rw [he0, he1]
  intro h
  have hmem := exit_mem o hz N hN hv hl hW h0 hzN
  rw [← h] at hmem
  exact zero_not_mem_edge hN hmem

/-! ### Stop data -/

/-- `cis` does not see the reduction `fracTurn` (with a sign). -/
theorem cis_neg_fracTurn (x : ℝ) : cis (-fracTurn x) = cis (-x) := by
  have h := N24_5Scale.cis_fracTurn x
  unfold cis at h ⊢
  rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, h]

/-- **The inward radial tip starts at the tip angle of the lifted opening.** -/
theorem inward_tip_zero {e : PlaneRay} (hg : e.generated) (s ρ : ℝ) :
    (e.inward s).tip 0 = cis (e.lifted ρ s).w := by
  obtain ⟨-, hv, hl⟩ := MapBack.inward_good_at hg s
  rw [CapTrap.tip_zero hv hl]
  show cis (e.w s - (e.U (s + ((0 : ℝ≥0) : ℝ)) - e.U s)) = cis (-e.U s)
  rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]
  exact cis_neg_fracTurn (e.U s)

/-- **All per-cap side conditions of the map-back at a stop.** For a generated ray, a lifted
opening at the stop `s` whose point is off the closed inner cap of a nest with a valid inner cap:
the tip avoids the pole image up to the exit (`hne`), the raw edge curve lies in a compact
`pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R}` (`hK`), and it has positive length (`hL`). -/
theorem stop_side_conditions (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    {e : PlaneRay} (hg : e.generated) (s ρ : ℝ) (ho : o.a = e.lifted ρ s)
    (hzN : o.z ∉ closure (points N.inner.inside)) :
    ∃ R, ∃ hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage,
      (∀ u, MapBack.edgeRaw o N (e.inward s) (MapBack.continuous_inward_tip hg s) hne u ∈
        pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}) ∧
      0 < Curve.clock (MapBack.edgeRaw o N (e.inward s) (MapBack.continuous_inward_tip hg s)
        hne) 1 := by
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg s
  have h0 : (e.inward s).tip 0 = cis o.a.w := by
    rw [ho]
    exact inward_tip_zero hg s ρ
  obtain ⟨R, hne, hK⟩ := CapTrap.edgeRaw_mem o hz N hN hv hl h0
  exact ⟨R, hne, hK, edge_clock_pos o hz N hN hv hl hW h0 hzN hne⟩

end CapExit

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapStep =====
section

/-! # 27.1 board draft (igc-c2): the measurable cap-step decoder of the chain

The step decoder `Φ n : Fld C.obs × Curve → Curve` of `positive_of_corridor` takes the corridor
field and the current plane prefix `c`, and returns the next prefix. It reads the field through
a prefix-dependent chart `E c`, decodes the local segment with the cap's reference graph `D`, maps
the decoded segment back to the plane by a prefix-dependent continuous map `F c` on the closed cap
`K`, and appends it to `c`:

`capStepDecoder E g D F (h, c) = joinC (c, image of D (pullAdd W (E c) (g c) h) under F c)`.

* `measurable_capStepDecoder`: jointly measurable in (field, prefix). The ingredients are
  `N29_2.measurable_pullAdd_chartFamily` (chart family over `Ω := Curve`),
  `N4_6RandomMap.measurable_rawImage` (curve image under a varying continuous map of a compact set)
  and `N1_1J.measurable_joinC`.
* `measurable_indexed`: choosing the cap measurably from the prefix (countable index) keeps the step
  measurable.

In the chain, the charts are `E c = C.f⁻¹ ∘ localCoord (inv_c) ∘ o.f` and
`F c = pt ∘ localCoord (inv_c) ∘ o.f`, with `inv_c` read from the prefix hull
(`HullRead.exists_prefix_chart_read`), off a measurable admissible set (default chart outside).
Board only, not compiled before b65. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The generic cap step: read through `E c`, decode with `D`, map back with `F c`, append to
the prefix `c`. -/
def capStepDecoder {U W : Window} {K : Set Sph} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) (F : Curve → C(K, Sph)) (p : Fld U × Curve) : Curve :=
  N1_1J.joinC (p.2, Curve.ofRaw (N4_6RandomMap.rawImage (F p.2) (D (pullAdd W (E p.2) (g p.2) p.1))))

/-- **The cap step is jointly measurable** in (field, prefix), for a chart family admissible for
every prefix and pointwise measurable in it, a measurable decoder and a measurable map-back. -/
theorem measurable_capStepDecoder {U W : Window} {K : Set Sph} (hK : IsCompact K) (a : K)
    {E : Curve → ℂ → ℂ} {g : Curve → ℂ → ℝ}
    (hE : ∀ c, DifferentiableOn ℂ (E c) (points W)) (hEi : ∀ c, InjOn (E c) (points W))
    (hEU : ∀ c, MapsTo (E c) (points W) (points U))
    (hEm : ∀ z ∈ points W, Measurable fun c => E c z)
    (hg : ∀ c, ContinuousOn (g c) (points W)) (hgm : ∀ z ∈ points W, Measurable fun c => g c z)
    {D : Fld W → Curve} (hD : Measurable D) {F : Curve → C(K, Sph)} (hF : Measurable F) :
    Measurable (capStepDecoder (U := U) E g D F) := by
  have h1 : Measurable fun p : Fld U × Curve => pullAdd W (E p.2) (g p.2) p.1 :=
    N29_2.measurable_pullAdd_chartFamily E g hE hEi hEU hEm hg hgm
  have h3 : Measurable fun p : Fld U × Curve =>
      N4_6RandomMap.rawImage (F p.2) (D (pullAdd W (E p.2) (g p.2) p.1)) :=
    (N4_6RandomMap.measurable_rawImage hK a).comp ((hF.comp measurable_snd).prodMk (hD.comp h1))
  exact N1_1J.measurable_joinC.comp
    (measurable_snd.prodMk (CurveBorel.continuous_ofRaw.measurable.comp h3))

/-- **The cap step with the force angle in the state** ((G2-class)). The decoder `D` now reads the
angle (for instance `OpeningWord.selGraph G₀ G₁ G₂`), and `Ξ` gives the next angle (the force
transport, an explicit input). -/
def capStepDecoderX {U W : Window} {K : Set Sph} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : ℝ × Fld W → Curve) (F : Curve → C(K, Sph)) (Ξ : Fld U × (Curve × ℝ) → ℝ)
    (p : Fld U × (Curve × ℝ)) : Curve × ℝ :=
  (N1_1J.joinC (p.2.1, Curve.ofRaw (N4_6RandomMap.rawImage (F p.2.1)
    (D (p.2.2, pullAdd W (E p.2.1) (g p.2.1) p.1)))), Ξ p)

theorem measurable_capStepDecoderX {U W : Window} {K : Set Sph} (hK : IsCompact K) (a : K)
    {E : Curve → ℂ → ℂ} {g : Curve → ℂ → ℝ}
    (hE : ∀ c, DifferentiableOn ℂ (E c) (points W)) (hEi : ∀ c, InjOn (E c) (points W))
    (hEU : ∀ c, MapsTo (E c) (points W) (points U))
    (hEm : ∀ z ∈ points W, Measurable fun c => E c z)
    (hg : ∀ c, ContinuousOn (g c) (points W)) (hgm : ∀ z ∈ points W, Measurable fun c => g c z)
    {D : ℝ × Fld W → Curve} (hD : Measurable D) {F : Curve → C(K, Sph)} (hF : Measurable F)
    {Ξ : Fld U × (Curve × ℝ) → ℝ} (hΞ : Measurable Ξ) :
    Measurable (capStepDecoderX (U := U) E g D F Ξ) := by
  have h0 : Measurable fun q : Fld U × Curve => pullAdd W (E q.2) (g q.2) q.1 :=
    N29_2.measurable_pullAdd_chartFamily E g hE hEi hEU hEm hg hgm
  have h1 : Measurable fun p : Fld U × (Curve × ℝ) => pullAdd W (E p.2.1) (g p.2.1) p.1 :=
    h0.comp (measurable_fst.prodMk measurable_snd.fst)
  have h3 : Measurable fun p : Fld U × (Curve × ℝ) =>
      N4_6RandomMap.rawImage (F p.2.1) (D (p.2.2, pullAdd W (E p.2.1) (g p.2.1) p.1)) :=
    (N4_6RandomMap.measurable_rawImage hK a).comp
      ((hF.comp measurable_snd.fst).prodMk (hD.comp (measurable_snd.snd.prodMk h1)))
  exact (N1_1J.measurable_joinC.comp
    (measurable_snd.fst.prodMk (CurveBorel.continuous_ofRaw.measurable.comp h3))).prodMk hΞ

/-- **Measurable cap choice.** A countable family of measurable steps, indexed measurably by the
prefix, is a measurable step. -/
theorem measurable_indexed {ι : Type} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {Φ : ι → X → Y} (hΦ : ∀ j, Measurable (Φ j)) {σ : X → ι} (hσ : Measurable σ) :
    Measurable fun x => Φ (σ x) x := by
  have hH : Measurable fun q : X × ι => Φ q.2 q.1 :=
    measurable_from_prod_countable_left fun j => hΦ j
  exact hH.comp (measurable_id.prodMk hσ)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1HullRead =====
section

/-! # 27.1 board draft (igc-c2): the stop chart read from a decoded prefix curve

In the cap chain of the corridor route (`positive_of_corridor`), each step decoder
`Φ n : Fld C.obs × Curve → Curve` sees only the field and the previously decoded prefix *curve*.
A curve is time-less (a reparametrisation class). To pull the field back through the stop's
exterior chart `e.inv s`, the chart must be a Borel function of that prefix curve alone.

* `capacity_eq_of_reciprocalDisk`: the radial capacity of a hull is unique. This is the Schwarz
  lemma applied to the comparison map of `N21_3Cmp` in both directions. Lib proves uniqueness of
  the chart only at a fixed time (`N21_3Uniq`).
* `hullChart_eq`: hence the hull-normalised chart `N23_1.hullChart K` is the exterior inverse at
  the true capacity.
* `exists_hull_chart`: the stop chart `e.inv s` of a generated ray is a Borel function of its hull
  as a compact set (from `N23_1.exists_compact_chart`). The stop time is not needed as an input.
* `curveHull`: the hull of a curve that starts at `0` and avoids `∞`, read by the
  `traceHullRead` grid limit of the driver `t ↦ c(min eᵗ 1)`. It is Borel (`measurable_rep`),
  and `coe_curveHull` shows it is the curve's finite trace.
* `exists_prefix_chart_read`: one measurable `G : Curve × ℂ → Sph` with
  `G (c, z) = e.inv s (pt z)` whenever the curve `c` traces `e.trace s` from `0`.

Statements use only S27-free Lib modules. Board only, not compiled before b65. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- **The radial capacity of a hull is unique.** Two normalised exterior maps of the same hull
`K ∋ 0`, at capacities `s` and `t`, have `s = t`. The comparison map `g_t⁻¹ ∘ g_s` is a holomorphic
self-map of the unit disc fixing `0` with `log ‖(g_t⁻¹ ∘ g_s)'(0)‖ = t - s`
(`N21_3.log_norm_deriv_cmpMap`). By the Schwarz lemma `t - s ≤ 0`, and symmetrically. -/
theorem capacity_eq_of_reciprocalDisk {K : Set ℂ} {s t : ℝ} {fs ft : SphereMap}
    (hs : reciprocalDisk K s fs) (ht : reciprocalDisk K t ft) (h0 : (0 : ℂ) ∈ K) : s = t := by
  have key : ∀ {a b : ℝ} {fa fb : SphereMap}, reciprocalDisk K a fa → reciprocalDisk K b fb →
      b ≤ a := by
    intro a b fa fb ha hb
    have hB : N21_3.cmpDom fa fb = ball 0 1 := by
      refine Subset.antisymm (fun w hw => hw.1) fun w hw => ?_
      by_cases hw0 : w = 0
      · rw [hw0]
        exact N21_3.zero_mem_cmpDom ha hb subset_rfl h0
      have hwP := N21_3.mem_puncDisc hw hw0
      obtain ⟨v, hvP, hv⟩ := N21_3.exists_chart_eq hb ha subset_rfl h0 hwP
      refine ⟨hw, v, hvP.1, ?_⟩
      rw [N21_3.recipChart_eq hb hvP, N21_3.recipChart_eq ha hwP, hv]
    have hΦ := N21_3.isConformalBijection_cmpMap ha hb subset_rfl h0
    rw [hB] at hΦ
    have hmaps : MapsTo (N21_3.cmpMap fa fb) (ball 0 1)
        (closedBall (N21_3.cmpMap fa fb 0) 1) := by
      rw [N21_3.cmpMap_zero ha hb subset_rfl h0]
      exact fun w hw => ball_subset_closedBall (hΦ.2.mapsTo hw)
    have hle : ‖deriv (N21_3.cmpMap fa fb) 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hΦ.1 hmaps one_pos
    have hlog := N21_3.log_norm_deriv_cmpMap ha hb subset_rfl h0
    have hnp : Real.log ‖deriv (N21_3.cmpMap fa fb) 0‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hle
    linarith
  exact le_antisymm (key ht hs) (key hs ht)

/-- The capacity chosen by `N23_1.hullCapacity` is the true capacity. -/
theorem hullCapacity_eq {K : NonemptyCompacts ℂ} {s : ℝ}
    (hK : reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s))
    (h0 : (0 : ℂ) ∈ (K : Set ℂ)) : N23_1.hullCapacity K = s :=
  capacity_eq_of_reciprocalDisk (N23_1.reciprocal_hullChart ⟨h0, s, hK⟩) hK h0

/-- The hull-normalised chart is the exterior inverse at the true capacity. -/
theorem hullChart_eq {K : NonemptyCompacts ℂ} {s : ℝ}
    (hK : reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s))
    (h0 : (0 : ℂ) ∈ (K : Set ℂ)) : N23_1.hullChart K = exteriorInverse (K : Set ℂ) s := by
  show exteriorInverse (K : Set ℂ) (N23_1.hullCapacity K) = _
  rw [hullCapacity_eq hK h0]

/-- **The stop chart is a Borel function of the hull.** One measurable `G` reads the exterior
chart `e.inv s` of every generated ray at every time from the hull `e.trace s` as a compact set.
The capacity time is recovered from the hull. -/
theorem exists_hull_chart :
    ∃ G : NonemptyCompacts ℂ × ℂ → Sph, Measurable G ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (K : NonemptyCompacts ℂ),
        (K : Set ℂ) = e.trace s → ∀ z ∈ closure D, G (K, z) = e.inv s (pt z) := by
  obtain ⟨F, hF, hFread⟩ := N23_1.exists_compact_chart
  refine ⟨F, hF, fun e hg s K hK z hz => ?_⟩
  have hrec : reciprocalDisk (K : Set ℂ) s (exteriorInverse (K : Set ℂ) s) := by
    rw [hK]
    exact (N74_1Ray.atTip_of_generated hg s).1
  have h0 : (0 : ℂ) ∈ (K : Set ℂ) := by
    rw [hK]
    exact N74_1Ray.zero_mem_trace e s
  rw [hFread K ⟨h0, s, hrec⟩ z hz, hullChart_eq hrec h0]
  show exteriorInverse (K : Set ℂ) s (pt z) = exteriorInverse (e.trace s) s (pt z)
  rw [hK]

/-- The driver read off a curve: `t ↦ c(min eᵗ 1)` in plane coordinates. -/
def curveDriver (c : Curve) (t : ℝ) : ℂ := value (c.run (min (Real.exp t) 1))

/-- The hull of a curve, read by the finite-grid limit of `N23_1.traceHullRead` at time `0`. -/
def curveHull (c : Curve) : NonemptyCompacts ℂ := N23_1.traceHullRead 0 (curveDriver c)

theorem measurable_curveDriver : Measurable curveDriver :=
  measurable_pi_iff.2 fun t => by
    show Measurable fun c : Curve => value (c.run (min (Real.exp t) 1))
    exact N1_1.measurable_value.comp (N1_1.measurable_run _)

theorem measurable_curveHull : Measurable curveHull :=
  (N23_1.measurable_traceHullRead 0).comp measurable_curveDriver

/-- **The curve hull is the finite trace.** For a curve starting at `0` whose trace is `pt '' T`
(so it avoids `∞`), the grid read `curveHull c` is `T` as a set. The driver is continuous and tends
to `0` at `-∞`, so the auxiliary ray `⟨0, 0, curveDriver c⟩` is good (`N21_3.GoodRay`), and
`N23_1.traceHullRead_eq` identifies the read with its trace `{0} ∪ c((0, 1])`. -/
theorem coe_curveHull {c : Curve} {T : Set ℂ} (hT : c.trace = pt '' T) (h0 : c.run 0 = pt 0) :
    (curveHull c : Set ℂ) = T := by
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∃ z ∈ T, c.run x = pt z := by
    intro x hx
    have h : c.run x ∈ c.trace := mem_image_of_mem c.run hx
    rw [hT] at h
    obtain ⟨z, hz, he⟩ := h
    exact ⟨z, hz, he.symm⟩
  have hcl : ∀ t : ℝ, min (Real.exp t) 1 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_min (Real.exp_pos t).le zero_le_one, min_le_right _ _⟩
  let b : PlaneRay := ⟨fun _ => 0, fun _ => 0, curveDriver c⟩
  have hb : N21_3.GoodRay b := by
    show Continuous (curveDriver c) ∧ Tendsto (curveDriver c) atBot (𝓝 0)
    refine ⟨continuous_iff_continuousAt.2 fun t => ?_, ?_⟩
    · obtain ⟨z, -, hz⟩ := hmem _ (hcl t)
      have hv := N1_1.continuousAt_value z
      rw [← hz] at hv
      exact hv.comp_of_eq (((N17_2Window.continuous_run c).comp
        (Real.continuous_exp.min continuous_const)).continuousAt (x := t)) rfl
    · have h1 : Tendsto (fun t => min (Real.exp t) 1) atBot (𝓝 0) := by
        have h := Real.tendsto_exp_atBot.min
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atBot (𝓝 1))
        rwa [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] at h
      have h2 : Tendsto c.run (𝓝 0) (𝓝 (pt 0)) := by
        have h := (N17_2Window.continuous_run c).tendsto 0
        rwa [h0] at h
      have h3 : Tendsto value (𝓝 (pt 0)) (𝓝 0) := N1_1.continuousAt_value 0
      exact h3.comp (h2.comp h1)
  have htr : (curveHull c : Set ℂ) = b.trace 0 := N23_1.traceHullRead_eq hb 0
  rw [htr]
  ext w
  show w ∈ insert (0 : ℂ) (curveDriver c '' Iic 0) ↔ w ∈ T
  rw [Set.mem_insert_iff]
  constructor
  · rintro (rfl | ⟨t, -, rfl⟩)
    · obtain ⟨z, hz, he⟩ := hmem 0 ⟨le_rfl, zero_le_one⟩
      rw [h0] at he
      have hz0 : (0 : ℂ) = z := OnePoint.coe_injective he
      rw [hz0]
      exact hz
    · obtain ⟨z, hz, he⟩ := hmem _ (hcl t)
      show value (c.run (min (Real.exp t) 1)) ∈ T
      rw [he, N21_3.value_pt]
      exact hz
  · intro hw
    have h : pt w ∈ c.run '' unitInterval :=
      (show pt w ∈ c.trace by rw [hT]; exact mem_image_of_mem pt hw)
    obtain ⟨x, hx, hxw⟩ := h
    rcases hx.1.eq_or_lt with hx0 | hx0
    · refine Or.inl ?_
      rw [← hx0, h0] at hxw
      exact (OnePoint.coe_injective hxw).symm
    · refine Or.inr ⟨Real.log x, (Real.log_nonpos hx.1 hx.2 : Real.log x ≤ 0), ?_⟩
      show value (c.run (min (Real.exp (Real.log x)) 1)) = w
      rw [Real.exp_log hx0, min_eq_left hx.2, hxw, N21_3.value_pt]

/-- **The stop chart read from the decoded prefix curve.** One measurable `G` with
`G (c, z) = e.inv s (pt z)` on the closed disc whenever `c` is a curve from `0` tracing
`e.trace s` for a generated ray `e`. The step decoders of the cap chain may read the stop chart
from the previously decoded prefix alone, on both sides. -/
theorem exists_prefix_chart_read :
    ∃ G : Curve × ℂ → Sph, Measurable G ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ z ∈ closure D, G (c, z) = e.inv s (pt z) := by
  obtain ⟨F, hF, hFe⟩ := exists_hull_chart
  exact ⟨fun p => F (curveHull p.1, p.2),
    hF.comp ((measurable_curveHull.comp measurable_fst).prodMk measurable_snd),
    fun e hg s c hc h0 z hz => hFe e hg s _ (coe_curveHull hc h0) z hz⟩

/-- The prefix curve of a generated ray traces its hull (`N23_1.prefix_trace_eq`). -/
theorem curveHull_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ)
    (h0 : (e.prefixTo s).run 0 = pt 0) : (curveHull (e.prefixTo s) : Set ℂ) = e.trace s :=
  coe_curveHull (N23_1.prefix_trace_eq hg s) h0

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1MapBackCode =====
section

/-! # 27.1 board draft (igc-c2): the measurable map-back code

CapStep's map-back `F : Curve → C(K, Sph)` must be measurable in the prefix curve and equal to
`x ↦ e.inv s (pt (o.f (value x)))` on every valid prefix. The stop chart is read by
`HullRead.exists_prefix_chart_read`, a jointly measurable `G (c, z)`. It is continuous in `z` only
on valid prefixes (`Extended` of the true exterior inverse). `N4_6ChartCode.exists_continuous_code`
turns the pointwise measurable candidate `c ↦ G (c, o.f (value x))` into a measurable
`C(K, Sph)`-valued code. The code agrees with the candidate on every continuous fibre, so no
measurability of the set of valid prefixes is needed.

`K` is any compact set of finite closed-upper-half-plane points (`hKH`). Board only, not compiled
before the ticket after b65. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace MapBack

/-- The opening map composed with `value` is continuous on finite closed-upper-half-plane points
and lands in the closed disc. -/
theorem continuousOn_fvalue (o : Opening) (hz : 0 < o.z.im) {K : Set Sph}
    (hKH : ∀ x ∈ K, ∃ w : ℂ, x = pt w ∧ 0 ≤ w.im) :
    ContinuousOn (fun x : Sph => pt (o.f (value x))) K ∧
      ∀ x ∈ K, o.f (value x) ∈ closure D := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨w, rfl, hw⟩ := hKH x hx
    have hf : ContinuousAt o.f (value (pt w)) := OpeningLift.continuousAt_f o hz hw
    exact (hpt.continuousAt.comp (hf.comp (N1_1.continuousAt_value w))).continuousWithinAt
  · obtain ⟨w, rfl, hw⟩ := hKH x hx
    show o.f w ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]
    exact OpeningLift.norm_f_le_one o hz hw

/-- **The measurable map-back code.** -/
theorem exists_mapBack_code (o : Opening) (hz : 0 < o.z.im) {K : Set Sph} (hK : IsCompact K)
    (a : K) (hKH : ∀ x ∈ K, ∃ w : ℂ, x = pt w ∧ 0 ≤ w.im) :
    ∃ F : Curve → C(K, Sph), Measurable F ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : K, F c x = e.inv s (pt (o.f (value (x : Sph)))) := by
  obtain ⟨G, hG, hGe⟩ := exists_prefix_chart_read
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  haveI : Nonempty K := ⟨a⟩
  have hFr : ∀ x : K, Measurable fun c : Curve => G (c, o.f (value (x : Sph))) := fun x =>
    hG.comp (measurable_id.prodMk measurable_const)
  obtain ⟨F, hF, hFe⟩ := N4_6ChartCode.exists_continuous_code (X := K) (Y := Sph)
    (F := fun (c : Curve) (x : K) => G (c, o.f (value (x : Sph)))) hFr
  obtain ⟨hcont, hmem⟩ := continuousOn_fvalue o hz hKH
  refine ⟨F, hF, fun e hg s c hc h0 x => ?_⟩
  have heq : ∀ y : K, G (c, o.f (value (y : Sph))) = e.inv s (pt (o.f (value (y : Sph)))) :=
    fun y => hGe e hg s c hc h0 _ (hmem y y.2)
  have hext : ContinuousOn (e.inv s) (closure disc) := (N74_1Ray.atTip_of_generated hg s).1.1.2
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hsub : pt '' closure D ⊆ closure (pt '' D) := image_closure_subset_closure_image hpt
  have hmaps : MapsTo (fun x : Sph => pt (o.f (value x))) K (closure disc) := fun y hy => by
    have h1 : pt (o.f (value y)) ∈ pt '' closure D := mem_image_of_mem pt (hmem y hy)
    exact hsub h1
  have hc1 : Continuous fun y : K => e.inv s (pt (o.f (value (y : Sph)))) :=
    (hext.comp hcont hmaps).restrict
  have hc2 : Continuous fun y : K => G (c, o.f (value (y : Sph))) := by
    have e2 : (fun y : K => G (c, o.f (value (y : Sph)))) =
        fun y : K => e.inv s (pt (o.f (value (y : Sph)))) := funext heq
    rw [e2]
    exact hc1
  rw [hFe c hc2 x]
  exact heq x

/-- **The cap map-back on a valid prefix is the ray portion.** The decoded edge curve, mapped back
by the code `F` at a valid prefix `c` of stop `s`, is the ray portion from `s` to `s + T`. -/
theorem mapBack_code_portion (o : Opening) (hz : 0 < o.z.im) (N : Nest) {K : Set Sph}
    {F : Curve → C(K, Sph)}
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : K, F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) (s : ℝ) {c : Curve} (hc : c.trace = pt '' e.trace s)
    (h0 : c.run 0 = pt 0)
    (hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage)
    (hK : ∀ u, edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne u ∈ K)
    (hL : 0 < Curve.clock (edgeRaw o N (e.inward s) (continuous_inward_tip hg s) hne) 1) :
    Curve.ofRaw (N4_6RandomMap.rawImage (F c) (o.toEdge N (e.inward s))) =
      e.portion s (s + (o.exitClock N (e.inward s) : ℝ)) :=
  mapped_toEdge_portion o hz N hg s hne (F c) hK (hFe e hg s c hc h0) hL

end MapBack

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1PrefixState =====
section

/-! # 27.1 board draft (igc-c2): the prefix state of the cap chain

The cap chain's state is the decoded prefix curve. `HullRead.exists_prefix_chart_read` reads the
stop chart from any curve `c` with `c.trace = pt '' e.trace s` and `c.run 0 = pt 0`. This file
proves the chain keeps that invariant, plus `c.finish = pt (e.η s)` for joining:

* base case: `e.prefixTo s` (`trace_prefixTo`, `start_prefixTo`, `finish_prefixTo`);
* step: `joinC (c, e.portion s t)` (`state_step`), from `trace_joinC`, `start_joinC`,
  `finish_joinC` and the portion facts.

`MapBack.mapped_toEdge` identifies the appended decoded segment with `e.portion s (s + T)` (up to
`ofFun_congr_I`). Only S27-free Lib modules are imported: the Lib join-trace lemma
`N42_1JoinGeometry.trace_join` is not S27-free, so its proof is adapted here. Board only, not
compiled before the ticket after b65. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace PrefixState

/-- **The trace of an incident join** (`N42_1JoinGeometry.trace_join`, for `joinC`). -/
theorem trace_joinC {a b : Curve} (h : a.finish = b.start) :
    (N1_1J.joinC (a, b)).trace = a.trace ∪ b.trace := by
  rw [N1_1J.joinC_eq_join h, N1_1J.join_eq, N5_2.trace_ofFun (N1_1J.continuous_joinF h).continuousOn]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hhalf : t ≤ 1 / 2
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, (if_pos hhalf).symm⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith [not_le.1 hhalf], by linarith [ht.2]⟩, (if_neg hhalf).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      change (if u / 2 ≤ 1 / 2 then a.run (2 * (u / 2)) else b.run (2 * (u / 2) - 1)) = _
      rw [if_pos (by linarith [hu.2])]
      congr 1
      ring
    · refine ⟨(u + 1) / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      by_cases hz : u = 0
      · subst hz
        change (if ((0 : ℝ) + 1) / 2 ≤ 1 / 2 then a.run (2 * ((0 + 1) / 2))
          else b.run (2 * ((0 + 1) / 2) - 1)) = b.run 0
        have e1 : ((0 : ℝ) + 1) / 2 ≤ 1 / 2 := by norm_num
        have e2 : (2 : ℝ) * ((0 + 1) / 2) = 1 := by norm_num
        rw [if_pos e1, e2]
        exact h
      · change (if (u + 1) / 2 ≤ 1 / 2 then a.run (2 * ((u + 1) / 2))
          else b.run (2 * ((u + 1) / 2) - 1)) = _
        have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hz)
        rw [if_neg (by linarith)]
        congr 1
        ring

theorem start_joinC {a b : Curve} (h : a.finish = b.start) :
    (N1_1J.joinC (a, b)).start = a.start := by
  have h1 : (N1_1J.joinC (a, b)).start = N1_1J.joinF a b 0 := by
    rw [N1_1J.joinC_eq_join h, N1_1J.join_eq]
    exact N4_3Rep.start_ofFun (N1_1J.continuous_joinF h).continuousOn
  rw [h1]
  show (if (0 : ℝ) ≤ 1 / 2 then a.run (2 * 0) else b.run (2 * 0 - 1)) = a.run 0
  have e1 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [if_pos e1, mul_zero]

theorem finish_joinC {a b : Curve} (h : a.finish = b.start) :
    (N1_1J.joinC (a, b)).finish = b.finish := by
  rw [N1_1J.joinC_eq_join h]
  exact N1_1.join_finish a b h

/-! ### Portions -/

theorem continuousOn_portionFun {e : PlaneRay} {s t : ℝ} (hst : s ≤ t)
    (hη : ContinuousOn e.η (Icc s t)) :
    ContinuousOn (fun u : ℝ => pt (e.η (s + (t - s) * u))) unitInterval := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have haff : Continuous fun u : ℝ => s + (t - s) * u := continuous_const.add (continuous_const.mul continuous_id)
  have hmaps : MapsTo (fun u : ℝ => s + (t - s) * u) unitInterval (Icc s t) := fun u hu =>
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hst) hu.1],
      by nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hu.2)]⟩
  exact hpt.comp_continuousOn (hη.comp haff.continuousOn hmaps)

theorem trace_portion {e : PlaneRay} {s t : ℝ} (hst : s ≤ t) (hη : ContinuousOn e.η (Icc s t)) :
    (e.portion s t).trace = pt '' (e.η '' Icc s t) := by
  show (Curve.ofFun fun u => pt (e.η (s + (t - s) * u))).trace = _
  rw [N5_2.trace_ofFun (continuousOn_portionFun hst hη)]
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e.η (s + (t - s) * u), ⟨s + (t - s) * u,
      ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hst) hu.1],
        by nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hu.2)]⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rcases hst.eq_or_lt with h | h
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hxs : x = s := le_antisymm (by rw [h]; exact hx.2) hx.1
      show pt (e.η (s + (t - s) * 0)) = pt (e.η x)
      rw [mul_zero, add_zero, hxs]
    · have hne : t - s ≠ 0 := by linarith
      refine ⟨(x - s) / (t - s), ⟨div_nonneg (by linarith [hx.1]) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [hx.2])⟩, ?_⟩
      have e1 : s + (t - s) * ((x - s) / (t - s)) = x := by
        field_simp
        try ring
      show pt (e.η (s + (t - s) * ((x - s) / (t - s)))) = pt (e.η x)
      rw [e1]

theorem start_portion {e : PlaneRay} {s t : ℝ} (hst : s ≤ t) (hη : ContinuousOn e.η (Icc s t)) :
    (e.portion s t).start = pt (e.η s) := by
  have h1 : (e.portion s t).start = (fun u : ℝ => pt (e.η (s + (t - s) * u))) 0 :=
    N4_3Rep.start_ofFun (continuousOn_portionFun hst hη)
  rw [h1]
  show pt (e.η (s + (t - s) * 0)) = pt (e.η s)
  rw [mul_zero, add_zero]

theorem finish_portion {e : PlaneRay} {s t : ℝ} (hst : s ≤ t) (hη : ContinuousOn e.η (Icc s t)) :
    (e.portion s t).finish = pt (e.η t) := by
  have h1 : (e.portion s t).finish =
      (fun u : ℝ => pt (e.η (s + (t - s) * u))) ((1 : unitInterval) : ℝ) := by
    show (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact N1_2.ofFun_spec (continuousOn_portionFun hst hη) 1
  have hone : ((1 : unitInterval) : ℝ) = 1 := by first | rfl | simp
  rw [h1, hone]
  have e1 : s + (t - s) * 1 = t := by ring
  show pt (e.η (s + (t - s) * 1)) = pt (e.η t)
  rw [e1]

/-! ### Base case: the ray prefix -/

theorem continuousOn_prefixFun {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) unitInterval := by
  have h := OnePoint.continuous_coe.comp_continuousOn
    (N30_1PrefixParts.continuousOn_prefixParam (hg s).2.2.1 (hg s).1)
  refine h.congr fun t _ => ?_
  show (if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) =
    pt (N30_1PrefixParts.prefixParam e.η 0 s t)
  unfold N30_1PrefixParts.prefixParam
  split_ifs <;> rfl

theorem trace_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    (e.prefixTo s).trace = pt '' e.trace s :=
  N23_1.prefix_trace_eq hg s

theorem start_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    (e.prefixTo s).start = pt 0 := by
  have h1 : (e.prefixTo s).start =
      (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) 0 :=
    N4_3Rep.start_ofFun (continuousOn_prefixFun hg s)
  rw [h1]
  show (if (0 : ℝ) ≤ 0 then pt 0 else pt (e.η (s + Real.log 0))) = pt 0
  rw [if_pos le_rfl]

theorem finish_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ) :
    (e.prefixTo s).finish = pt (e.η s) := by
  have h1 : (e.prefixTo s).finish =
      (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))) ((1 : unitInterval) : ℝ) := by
    show (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact N1_2.ofFun_spec (continuousOn_prefixFun hg s) 1
  have hone : ((1 : unitInterval) : ℝ) = 1 := by first | rfl | simp
  rw [h1, hone]
  show (if (1 : ℝ) ≤ 0 then pt 0 else pt (e.η (s + Real.log 1))) = pt (e.η s)
  have e1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
  rw [if_neg e1, Real.log_one, add_zero]

/-! ### The step -/

/-- The prefix-state invariant. -/
def Inv (e : PlaneRay) (s : ℝ) (c : Curve) : Prop :=
  c.trace = pt '' e.trace s ∧ c.start = pt 0 ∧ c.finish = pt (e.η s)

theorem inv_prefixTo {e : PlaneRay} (hg : e.generated) (s : ℝ) : Inv e s (e.prefixTo s) :=
  ⟨trace_prefixTo hg s, start_prefixTo hg s, finish_prefixTo hg s⟩

/-- **The chain step keeps the invariant.** Appending the portion of the ray between two stops
`s ≤ t` to a state for `s` gives a state for `t`. -/
theorem state_step {e : PlaneRay} (hg : e.generated) {s t : ℝ} (hst : s ≤ t) {c : Curve}
    (hc : Inv e s c) : Inv e t (N1_1J.joinC (c, e.portion s t)) := by
  have hη : ContinuousOn e.η (Icc s t) := (hg t).2.2.1.mono Icc_subset_Iic_self
  have hm : c.finish = (e.portion s t).start := hc.2.2.trans (start_portion hst hη).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_joinC hm, hc.1, trace_portion hst hη, ← image_union]
    congr 1
    show insert 0 (e.η '' Iic s) ∪ e.η '' Icc s t = insert 0 (e.η '' Iic t)
    rw [insert_union, ← image_union, Iic_union_Icc_eq_Iic hst]
  · rw [start_joinC hm]
    exact hc.2.1
  · rw [finish_joinC hm]
    exact finish_portion hst hη

/-- The invariant gives the stop chart read (`HullRead.exists_prefix_chart_read`'s hypotheses). -/
theorem inv_read {e : PlaneRay} {s : ℝ} {c : Curve} (hc : Inv e s c) :
    c.trace = pt '' e.trace s ∧ c.run 0 = pt 0 :=
  ⟨hc.1, hc.2.1⟩

end PrefixState

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapStepState =====
section

/-! # 27.1 board draft (igc-c2): the cap step on a valid prefix

On a valid prefix `c` at stop `s`, suppose the cap decoder reads the true opening-coordinate edge
curve `o.toEdge N (e.inward s)` (the a.s. decode of `OpeningWord.ae_decode_ray_select`). Then the
generic cap step of `CapStep.capStepDecoder` with the measurable map-back code of
`MapBack.exists_mapBack_code` appends exactly the ray portion from `s` to the exit `s + T`, and the
result is a valid prefix at `s + T` (`PrefixState.state_step`). This is the deterministic half of
the chain hypothesis `h1s` of `Route.positive_of_corridor_coupled_state`. Board only, not compiled
before the ticket after b65. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace CapStepState

/-- **The cap step on a valid prefix.** -/
theorem capStep_valid {U W : Window} {K : Set Sph} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) {F : Curve → C(K, Sph)} (o : Opening) (hz : 0 < o.z.im) (N : Nest)
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : K, F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) (s : ℝ) {c : Curve} (hc : PrefixState.Inv e s c)
    (hne : ∀ t ≤ o.exitClock N (e.inward s), (e.inward s).tip t ≠ o.poleImage)
    (hK : ∀ u, MapBack.edgeRaw o N (e.inward s) (MapBack.continuous_inward_tip hg s) hne u ∈ K)
    (hL : 0 < Curve.clock (MapBack.edgeRaw o N (e.inward s) (MapBack.continuous_inward_tip hg s) hne) 1)
    (h : Fld U) (hD : D (pullAdd W (E c) (g c) h) = o.toEdge N (e.inward s)) :
    capStepDecoder (U := U) E g D F (h, c) =
        N1_1J.joinC (c, e.portion s (s + (o.exitClock N (e.inward s) : ℝ))) ∧
      PrefixState.Inv e (s + (o.exitClock N (e.inward s) : ℝ))
        (capStepDecoder (U := U) E g D F (h, c)) := by
  have hseg : Curve.ofRaw (N4_6RandomMap.rawImage (F c) (D (pullAdd W (E c) (g c) h))) =
      e.portion s (s + (o.exitClock N (e.inward s) : ℝ)) := by
    rw [hD]
    exact MapBack.mapBack_code_portion o hz N hFe hg s hc.1 hc.2.1 hne hK hL
  have heq : capStepDecoder (U := U) E g D F (h, c) =
      N1_1J.joinC (c, e.portion s (s + (o.exitClock N (e.inward s) : ℝ))) := by
    show N1_1J.joinC (c, Curve.ofRaw (N4_6RandomMap.rawImage (F c) (D (pullAdd W (E c) (g c) h)))) = _
    rw [hseg]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact PrefixState.state_step hg (le_add_of_nonneg_right NNReal.zero_le_coe) hc

/-- **The actual chain state**: the ray prefix at the first stop, then the ray portions between
consecutive stops appended one by one. -/
def chainState (e : PlaneRay) (τ : ℕ → ℝ) : ℕ → Curve
  | 0 => e.prefixTo (τ 0)
  | n + 1 => N1_1J.joinC (chainState e τ n, e.portion (τ n) (τ (n + 1)))

/-- The actual chain state is a valid prefix at every stop. -/
theorem inv_chainState {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) :
    ∀ n, PrefixState.Inv e (τ n) (chainState e τ n)
  | 0 => PrefixState.inv_prefixTo hg (τ 0)
  | n + 1 => PrefixState.state_step hg (hτ n) (inv_chainState hg hτ n)

/-- **The chain identity at one cap** (the pointwise content of `h1s`). If the next stop is the
exit of the cap and the cap decoder reads the true edge curve at the current state, the next
actual state is the cap step of the current one. -/
theorem chainState_succ {U W : Window} {K : Set Sph} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) {F : Curve → C(K, Sph)} (o : Opening) (hz : 0 < o.z.im) (N : Nest)
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : K, F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) (n : ℕ)
    (hnext : τ (n + 1) = τ n + (o.exitClock N (e.inward (τ n)) : ℝ))
    (hne : ∀ t ≤ o.exitClock N (e.inward (τ n)), (e.inward (τ n)).tip t ≠ o.poleImage)
    (hK : ∀ u, MapBack.edgeRaw o N (e.inward (τ n)) (MapBack.continuous_inward_tip hg (τ n)) hne u ∈ K)
    (hL : 0 < Curve.clock
      (MapBack.edgeRaw o N (e.inward (τ n)) (MapBack.continuous_inward_tip hg (τ n)) hne) 1)
    (h : Fld U) (hD : D (pullAdd W (E (chainState e τ n)) (g (chainState e τ n)) h) =
      o.toEdge N (e.inward (τ n))) :
    chainState e τ (n + 1) = capStepDecoder (U := U) E g D F (h, chainState e τ n) := by
  have hv := capStep_valid E g D o hz N hFe hg (τ n) (inv_chainState hg hτ n) hne hK hL h hD
  rw [hv.1]
  show N1_1J.joinC (chainState e τ n, e.portion (τ n) (τ (n + 1))) = _
  rw [hnext]

end CapStepState

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapChain =====
section

/-! # 27.1 board draft (igc-c2): the chain step at a cap stop, side conditions discharged

`CapStepState.chainState_succ` needs three per-cap side conditions of the map-back, `hne`, `hK`
and `hL`. Here they are proved from the stop data alone.

* The compact window `capBox R = pt '' {w | 0 ≤ w.im ∧ ‖w‖ ≤ R}`, with `R` bounding the closed
  inner cap. The bound depends only on the nest, not on the sample.
* `exists_capBox_code`: the measurable map-back code on `capBox R` (`MapBack.exists_mapBack_code`).
* `side_of_bound`: `hne` and `hK` (into `capBox R`), from `CapTrap.before_exit`.
* `chainState_succ_of_stop`: the chain identity at a cap stop. The remaining inputs are:
  * the opening is the lifted opening at the stop (`o.a = e.lifted ρ (τ n)`);
  * the opening point is off the closed inner cap;
  * the next stop is the exit;
  * the cap decoder reads the true edge curve (`hD`).

The side conditions are no longer hypotheses. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

namespace CapChain

theorem isCompact_halfBox (R : ℝ) : IsCompact {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} := by
  have h : {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} = {w : ℂ | 0 ≤ w.im} ∩ Metric.closedBall 0 R := by
    ext w
    simp [Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const Complex.continuous_im)

/-- **The measurable map-back code on the compact cap box.** -/
theorem exists_capBox_code (o : Opening) (hz : 0 < o.z.im) {R : ℝ} (hR0 : 0 ≤ R) :
    ∃ F : Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}, Sph), Measurable F ∧
      ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R},
          F c x = e.inv s (pt (o.f (value (x : Sph)))) := by
  have hK : IsCompact (pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}) :=
    (isCompact_halfBox R).image OnePoint.continuous_coe
  have h0K : pt 0 ∈ pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} :=
    ⟨0, ⟨by simp, by simpa using hR0⟩, rfl⟩
  refine MapBack.exists_mapBack_code o hz hK ⟨pt 0, h0K⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, rfl, hw.1⟩

/-- **The side conditions `hne` and `hK` at a stop**, with a bound `R` for the closed inner cap
that depends only on the nest. -/
theorem side_of_bound (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid) {R : ℝ}
    (hR : ∀ x ∈ closure (points N.inner.inside), ‖x‖ ≤ R) {r : Radial} (hv : r.valid)
    (hl : r.life = ⊤) (h0 : r.tip 0 = cis o.a.w) :
    ∃ hne : ∀ t ≤ o.exitClock N r, r.tip t ≠ o.poleImage,
      ∀ u, MapBack.edgeRaw o N r (CapTrap.continuous_tip hv hl) hne u ∈
        pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} := by
  have h0P : r.tip 0 ≠ o.poleImage := h0 ▸ CapTrap.cis_w_ne_poleImage o hz
  have h00 : o.inv (r.tip 0) ∈ closure (points N.inner.inside) := by
    rw [h0, CapTrap.inv_cis_w o hz]
    exact zero_mem_closure_points hN
  have hb := CapTrap.before_exit o hz N hN hv hl h0P h00
  refine ⟨fun t ht => (hb t ht).1, fun u => ?_⟩
  have hle := MapBack.toNNReal_mul_le (o.exitClock N r) u
  obtain ⟨hP, hm⟩ := hb _ hle
  exact ⟨o.inv (r.tip ((o.exitClock N r : ℝ) * (u : ℝ)).toNNReal),
    ⟨OpeningLift.im_inv_nonneg o hz (MapBack.tip_norm_le_one hv hl _) hP, hR _ hm⟩, rfl⟩

/-- **The chain identity at a cap stop, side conditions discharged.** -/
theorem chainState_succ_of_stop {U W : Window} (E : Curve → ℂ → ℂ) (g : Curve → ℂ → ℝ)
    (D : Fld W → Curve) {R : ℝ} {F : Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}, Sph)}
    (o : Opening) (hz : 0 < o.z.im) (N : Nest) (hN : N.inner.valid)
    (hR : ∀ x ∈ closure (points N.inner.inside), ‖x‖ ≤ R)
    (hzN : o.z ∉ closure (points N.inner.inside))
    (hFe : ∀ (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve), c.trace = pt '' e.trace s →
        c.run 0 = pt 0 → ∀ x : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R},
          F c x = e.inv s (pt (o.f (value (x : Sph)))))
    {e : PlaneRay} (hg : e.generated) {τ : ℕ → ℝ} (hτ : ∀ n, τ n ≤ τ (n + 1)) (n : ℕ) (ρ : ℝ)
    (ho : o.a = e.lifted ρ (τ n))
    (hnext : τ (n + 1) = τ n + (o.exitClock N (e.inward (τ n)) : ℝ))
    (h : Fld U)
    (hD : D (pullAdd W (E (CapStepState.chainState e τ n)) (g (CapStepState.chainState e τ n)) h) =
      o.toEdge N (e.inward (τ n))) :
    CapStepState.chainState e τ (n + 1) =
      capStepDecoder (U := U) E g D F (h, CapStepState.chainState e τ n) := by
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg (τ n)
  have h0 : (e.inward (τ n)).tip 0 = cis o.a.w := by
    rw [ho]
    exact CapExit.inward_tip_zero hg (τ n) ρ
  obtain ⟨hne, hK⟩ := side_of_bound o hz N hN hR hv hl h0
  exact CapStepState.chainState_succ E g D o hz N hFe hg hτ n hnext hne hK
    (CapExit.edge_clock_pos o hz N hN hv hl hW h0 hzN hne) h hD

end CapChain

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapChart =====
section

/-! Node 27.1, cap charts inside the corridor (board draft).

A cap whose chart factors through the corridor map reads a pull-add of the corridor coordinate
field (`N4_6FieldCompose.pullAdd_comp`). A countable family of caps, chosen measurably from the
previous decoded curve, each read through its own chart and decoded by its own measurable decoder,
is a measurable step decoder `Fld C.obs × Curve → Curve`, the form `positive_of_corridor` takes. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- **Cap field through the corridor.** If the cap chart `F` equals `C.f ∘ g` on the cap window,
with `g` a holomorphic injection of the cap into the observation window, then the cap field is
a pull-add of the corridor coordinate field. -/
theorem cap_field_factor {U W : Window} {C : Corridor} (hfits : C.fits U) (σ : ℝ)
    {F g : ℂ → ℂ} {c : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points C.obs)) (hc : ContinuousOn c (points W))
    (hF : EqOn F (C.f ∘ g) (points W)) (h : Fld U) :
    pullAdd W F c h =
      pullAdd W g (fun z => c z + σ * C.a (g z)) (coordField C.obs C.f C.a σ h) := by
  obtain ⟨-, -, -, -, -, -, hobs, -, -, -, hd, hi, hm, hl, -⟩ := hfits
  have ha : ContinuousOn (fun z => -σ * C.a z) (points C.obs) :=
    continuousOn_const.mul (hl.1.mono hobs)
  have hb : ContinuousOn (fun z => c z + σ * C.a (g z)) (points W) :=
    hc.add (continuousOn_const.mul ((hl.1.mono hobs).comp hg.continuousOn hgm))
  rw [coordField, N4_6FieldCompose.pullAdd_comp (hd.mono hobs) (hi.mono hobs) (hm.mono_left hobs)
    ha hg hgi hgm hb]
  exact N29_1.pullAdd_eqOn hF
    (fun z _ => show c z = -σ * C.a (g z) + (c z + σ * C.a (g z)) by ring) h

/-- A fixed chart reads measurably. -/
theorem measurable_pullAdd_fixed {V W : Window} {g : ℂ → ℂ} {b : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points V)) (hb : ContinuousOn b (points W)) :
    Measurable (pullAdd W g b : Fld V → Fld W) :=
  (N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (fun _ => g) (fun _ => b)
    (fun _ => hg) (fun _ => hgi) (fun _ => hgm) (fun _ _ => measurable_const)
    (fun _ => hb) (fun _ _ => measurable_const)).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Fld V => ()))

/-- **A countable cap step decoder is measurable.** The cap index is a measurable function of the
previous decoded curve; cap `i` reads the field through its chart `g i` with correction `b i` and
decodes with the measurable `D i`. -/
theorem measurable_capStep {V W : Window} {ι : Curve → ℕ} (hι : Measurable ι)
    (g : ℕ → ℂ → ℂ) (b : ℕ → ℂ → ℝ) (D : ℕ → Fld W → Curve) (hD : ∀ i, Measurable (D i))
    (hg : ∀ i, DifferentiableOn ℂ (g i) (points W)) (hgi : ∀ i, InjOn (g i) (points W))
    (hgm : ∀ i, MapsTo (g i) (points W) (points V)) (hb : ∀ i, ContinuousOn (b i) (points W)) :
    Measurable fun p : Fld V × Curve => D (ι p.2) (pullAdd W (g (ι p.2)) (b (ι p.2)) p.1) := by
  have hH : Measurable fun q : Fld V × ℕ => D q.2 (pullAdd W (g q.2) (b q.2) q.1) :=
    measurable_from_prod_countable_left fun i =>
      (hD i).comp (measurable_pullAdd_fixed (hg i) (hgi i) (hgm i) (hb i))
  exact hH.comp (measurable_fst.prodMk (hι.comp measurable_snd))

/-- A chart into a subwindow reads only the restricted field. -/
theorem pullAdd_restrict_input {U O W : Window} (hOU : O ≤ U) {F : ℂ → ℂ} {c : ℂ → ℝ}
    (hF : DifferentiableOn ℂ F (points W)) (hFi : InjOn F (points W))
    (hFm : MapsTo F (points W) (points O)) (hc : ContinuousOn c (points W)) (h : Fld U) :
    pullAdd W F c (restrictField O h) = pullAdd W F c h := by
  rw [← N21_2.pullAdd_id_restrict hOU h, N4_6FieldCompose.pullAdd_comp differentiableOn_id
    (injOn_id _) hOU continuousOn_const hF hFi hFm hc]
  exact N29_1.pullAdd_eqOn (fun z _ => rfl) (fun z _ => show 0 + c z = c z from zero_add _) h

/-- **Chordal cap step.** A launch whose chart maps the middle cap into the observation window
`O` is decoded from the field restricted to `O`: its graph `G` (from `Launch.agreement`)
recovers its segment from `pullAdd` of `restrictField O`. -/
theorem chordal_step {N : Nest} {k : ℝ} {B : Launch} {G : Fld N.middle.inside → Curve}
    (hB : B.agreement N k G) {O : Window} (hO : O ≤ hWin)
    (hd : DifferentiableOn ℂ (localCoord B.embed) (points N.middle.inside))
    (hi : InjOn (localCoord B.embed) (points N.middle.inside))
    (hm : MapsTo (localCoord B.embed) (points N.middle.inside) (points O))
    (ha : ContinuousOn B.arg (points N.middle.inside)) :
    ∀ᵐ x ∂paired k B.word, G (pullAdd N.middle.inside (localCoord B.embed)
      (fun z => -chi k * B.arg z) (restrictField O x.2)) = B.segment N x.1 := by
  filter_upwards [hB.1] with x hx
  rw [pullAdd_restrict_input hO hd hi hm
    (show ContinuousOn (fun z => -chi k * B.arg z) (points N.middle.inside) from
      continuousOn_const.mul ha)]
  exact hx

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapDecoders =====
section

/-! Node 27.1, fixed cap decoders (board draft).

For a countable family of ready words, the proven 4.1 graph (`N4_1.agreement_graph_L3`) gives one
measurable decoder per word that recovers the identity-launch segment from its local field. A
measurable choice of the index makes the decoder jointly measurable in the conditioning data. The
same fixed decoder recovers the segment of every valid launch matching the identity launch
(`N4_1.agreement_common`, `N4_1.experiment_equiv_actual_record`). This is the chordal side of the
corridor step, from proven 4.1 only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- One measurable graph decoder per ready word. -/
theorem exists_cap_decoders {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) (w : ℕ → Word)
    (hw : ∀ i, (w i).ready) :
    ∃ D : ℕ → Fld N.middle.inside → Curve, (∀ i, Measurable (D i)) ∧
      ∀ i, ∀ᵐ c ∂paired k (w i),
        D i ((N4_6.idLaunch (w i)).localField N k c.2) = (N4_6.idLaunch (w i)).segment N c.1 := by
  choose D hD hDa using fun i => N4_1.agreement_graph_L3 hk hN (N4_6.idLaunch_valid hN (hw i))
  exact ⟨D, hD, hDa⟩

/-- A measurably chosen decoder is jointly measurable. -/
theorem measurable_decoder_choice {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {ι : X → ℕ} (hι : Measurable ι) {D : ℕ → W → Curve} (hD : ∀ i, Measurable (D i)) :
    Measurable fun z : X × W => D (ι z.1) z.2 := by
  have hH : Measurable fun q : W × ℕ => D q.2 q.1 :=
    measurable_from_prod_countable_left fun i => hD i
  exact hH.comp (measurable_snd.prodMk (hι.comp measurable_fst))

/-- **The fixed decoder decodes every matching launch.** If `D` recovers the identity-launch
segment paired-a.s., then it recovers the segment of every valid launch matching the identity
launch on the outer cap, paired-a.s. under that launch's word. -/
theorem chordal_decoder_eq {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {w : Word}
    (hw : w.ready) {B : Launch} (hB : B.valid N) (hm : (N4_6.idLaunch w).matchesOn N k B)
    {D : Fld N.middle.inside → Curve} (hD : Measurable D)
    (hDmod : ∀ᵐ c ∂paired k w,
      D ((N4_6.idLaunch w).localField N k c.2) = (N4_6.idLaunch w).segment N c.1) :
    ∀ᵐ c ∂paired k B.word, D (B.localField N k c.2) = B.segment N c.1 := by
  have hA := N4_6.idLaunch_valid hN hw
  have hE := N4_1.experiment_equiv_actual_record hk hN hA hB hm
  obtain ⟨G, hG, hGA, hGB⟩ := N4_1.agreement_common hk hN hA hB hE
  have hS : MeasurableSet {p : Curve × Fld N.middle.inside | G p.2 = D p.2} :=
    measurableSet_eq_fun (hG.comp measurable_snd) (hD.comp measurable_snd)
  have hEA : ∀ᵐ p ∂(N4_6.idLaunch w).experiment N k, G p.2 = D p.2 := by
    rw [Launch.experiment, ae_map_iff (N4_1.experiment_aemeasurable hN hA hk) hS]
    filter_upwards [hGA.1, hDmod] with x h1 h2
    exact h1.trans h2.symm
  have hEB : ∀ᵐ p ∂B.experiment N k, G p.2 = D p.2 := hE.2.ae_le hEA
  rw [Launch.experiment, ae_map_iff (N4_1.experiment_aemeasurable hN hB hk) hS] at hEB
  filter_upwards [hGB.1, hEB] with x h1 h2
  exact h2.symm.trans h1

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapEnergy =====
section

/-! Node 27.1 (board draft, igc-c2): combining the two Cameron–Martin shifts of a cap.

`exists_cut_seq` leaves the cap field as a regular shift `f m` plus a constant `gh m z`. The
constant is the shift `gh m z • φ` for one fixed cutoff `φ ∈ zsSub W` equal to `1` near the cap
(`const_shift_smul`). The energy is subadditive up to a factor 2 (`energy_add_le`) and quadratic
under scaling (Lib `N25_2.energy_smul`). So the combined shift `f m + gh m z • φ` has energy
tending to 0 as soon as `gh m z → 0` (`tendsto_energy_combined`), and the TV bound
`eventually_half_le_of_shift` applies to the full cap correction. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapEnergy

theorem contDiff_one_of_mem {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ QuantumZipper.zeroSpace U) :
    ContDiff ℝ 1 f :=
  hf.1.of_le (by exact_mod_cast le_top)

/-- **Energy is subadditive up to a factor 2.** -/
theorem energy_add_le {U D : Set ℂ} {f g : ℂ → ℝ} (hf : f ∈ QuantumZipper.zeroSpace U)
    (hg : g ∈ QuantumZipper.zeroSpace U) :
    QuantumZipper.dirichletEnergyOn D (f + g) ≤
      2 * (QuantumZipper.dirichletEnergyOn D f + QuantumZipper.dirichletEnergyOn D g) := by
  have hf1 := contDiff_one_of_mem hf
  have hg1 := contDiff_one_of_mem hg
  have hfi := (N25_2.integrable_norm_fderiv_sq hf1 hf.2.1).integrableOn (s := D)
  have hgi := (N25_2.integrable_norm_fderiv_sq hg1 hg.2.1).integrableOn (s := D)
  have hpt : ∀ x, ‖fderiv ℝ (f + g) x‖ ^ 2 ≤
      2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := fun x => by
    rw [fderiv_add ((hf1.differentiable one_ne_zero) x) ((hg1.differentiable one_ne_zero) x)]
    have h1 := norm_add_le (fderiv ℝ f x) (fderiv ℝ g x)
    have h2 := norm_nonneg (fderiv ℝ f x + fderiv ℝ g x)
    nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - ‖fderiv ℝ g x‖), norm_nonneg (fderiv ℝ f x),
      norm_nonneg (fderiv ℝ g x)]
  have hint : ∫ z in D, ‖fderiv ℝ (f + g) z‖ ^ 2 ≤
      ∫ z in D, (2 * ‖fderiv ℝ f z‖ ^ 2 + 2 * ‖fderiv ℝ g z‖ ^ 2) :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((hfi.const_mul 2).add (hgi.const_mul 2)) (Eventually.of_forall hpt)
  rw [integral_add (hfi.const_mul 2) (hgi.const_mul 2), integral_const_mul,
    integral_const_mul] at hint
  unfold QuantumZipper.dirichletEnergyOn
  have hπ : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.2 (by positivity)
  calc (2 * Real.pi)⁻¹ * ∫ z in D, ‖fderiv ℝ (f + g) z‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * (2 * (∫ z in D, ‖fderiv ℝ f z‖ ^ 2) +
          2 * ∫ z in D, ‖fderiv ℝ g z‖ ^ 2) := mul_le_mul_of_nonneg_left hint hπ
    _ = _ := by ring

/-- **The combined cap shift has energy tending to 0.** -/
theorem tendsto_energy_combined {W : Set ℂ} {D : Set ℂ}
    (f : ℕ → LQGMetric.MarkovZB.zsSub W) (φ : LQGMetric.MarkovZB.zsSub W) {c : ℕ → ℝ}
    (hf : Tendsto (fun m => QuantumZipper.dirichletEnergyOn D (f m : ℂ → ℝ)) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun m => QuantumZipper.dirichletEnergyOn D ((f m : ℂ → ℝ) + c m • (φ : ℂ → ℝ)))
      atTop (𝓝 0) := by
  have hφ1 : ContDiff ℝ 1 (φ : ℂ → ℝ) := contDiff_one_of_mem (U := W) φ.2
  have hbound (m : ℕ) :
      QuantumZipper.dirichletEnergyOn D ((f m : ℂ → ℝ) + c m • (φ : ℂ → ℝ)) ≤
        2 * (QuantumZipper.dirichletEnergyOn D (f m : ℂ → ℝ) +
          c m ^ 2 * QuantumZipper.dirichletEnergyOn D (φ : ℂ → ℝ)) := by
    rw [← N25_2.energy_smul hφ1 (c m)]
    exact energy_add_le (U := W) (f m).2 ((LQGMetric.MarkovZB.zsSub W).smul_mem (c m) φ.2)
  have hlim : Tendsto (fun m => 2 * (QuantumZipper.dirichletEnergyOn D (f m : ℂ → ℝ) +
      c m ^ 2 * QuantumZipper.dirichletEnergyOn D (φ : ℂ → ℝ))) atTop
      (𝓝 (2 * (0 + 0 ^ 2 * QuantumZipper.dirichletEnergyOn D (φ : ℂ → ℝ)))) :=
    (hf.add ((hc.pow 2).mul_const _)).const_mul 2
  rw [zero_pow two_ne_zero, zero_mul, add_zero, mul_zero] at hlim
  exact squeeze_zero (fun m => dirichletEnergyOn_nonneg D _) hbound hlim

/-- The combined shift as an element of `zsSub W`. -/
theorem combined_mem {W : Set ℂ} (f φ : LQGMetric.MarkovZB.zsSub W) (c : ℝ) :
    (f : ℂ → ℝ) + c • (φ : ℂ → ℝ) ∈ LQGMetric.MarkovZB.zsSub W :=
  (LQGMetric.MarkovZB.zsSub W).add_mem f.2 ((LQGMetric.MarkovZB.zsSub W).smul_mem c φ.2)

end CapEnergy

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1ChartRead =====
section

/-! Node 27.1 (board draft, igc-c2): the `Q` part of the chart term as a grid limit.

On the unit ball set `logQ u = Q(chart u)` for `u ≠ 0` and `logQ 0 = 0`, and set
`gQ u = chart(u)·u/eˢ` for `u ≠ 0` and `gQ 0 = 1`. Then `exp ∘ logQ = gQ` and `logQ` is
continuous on the ball. At `0` this uses `chart = recipChart⁻¹ → ∞` (`tendsto_chart_zero`) and
`Q → 0` at infinity. Hence `Im Q(chart w)` is eventually the grid sum `gridArg gQ w m`
(`eventually_gridArg_Q`). That sum is measurable in `(prefix, w)` once `chart` is read
measurably (`exists_prefix_chart_read`, draft N27_1HullRead). The `L` part is the same with
`gL u = −chart(u)²/(chart′(u)·eˢ)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

variable {e : PlaneRay} {s : ℝ}

/-- **The plane chart tends to infinity at the origin.** -/
theorem tendsto_chart_zero (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    Tendsto (N21_3.chart (e.inv s)) (𝓝[≠] 0) (cocompact ℂ) := by
  have h0 := N21_3.zero_mem_trace e s
  have hg := N21_3.differentiableOn_recipChart hf h0
  have hi := N21_3.injOn_recipChart hf h0
  have hz := N21_3.recipChart_zero hf
  have hc : ContinuousAt (N21_3.recipChart (e.inv s)) 0 :=
    (hg.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  have h1 : Tendsto (N21_3.recipChart (e.inv s)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hc.tendsto
      rw [hz] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (ball_mem_nhds (0 : ℂ) one_pos)]
        with u hu
      intro hr
      exact (mem_compl_singleton_iff.1 hu.1)
        (hi hu.2 (mem_ball_self one_pos) ((mem_singleton_iff.1 hr).trans hz.symm))
  have h2 : Tendsto (fun u => (N21_3.recipChart (e.inv s) u)⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero.comp h1
  refine h2.congr' ?_
  filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (ball_mem_nhds (0 : ℂ) one_pos)] with u hu
  have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu.2, hu.1⟩
  have hr : N21_3.recipChart (e.inv s) u = (N21_3.chart (e.inv s) u)⁻¹ :=
    N21_3.chartRecip_eq hf hp
  rw [hr, inv_inv]

/-- The normalised logarithm `Q ∘ chart`, extended by `0` at the origin. -/
def logQ (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 0 else
    e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (N21_3.chart (e.inv s) u)

/-- Its exponential `chart·id/eˢ`, extended by `1` at the origin. -/
def gQ (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 1 else N21_3.chart (e.inv s) u * u / Real.exp s

theorem continuousAt_logQ_zero (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousAt (logQ e s) 0 := by
  rw [← continuousWithinAt_compl_self]
  show Tendsto (logQ e s) (𝓝[≠] 0) (𝓝 (logQ e s 0))
  have hl0 : logQ e s 0 = 0 := if_pos rfl
  rw [hl0]
  have hQ := (N21_3.extLog_Q_spec hf).2.1
  refine (hQ.comp (tendsto_chart_zero hf)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  show _ = logQ e s u
  rw [logQ, if_neg hu0]
  try rfl

theorem continuousOn_logQ (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousOn (logQ e s) (ball 0 1) := by
  intro u hu
  by_cases h0 : u = 0
  · subst h0; exact (continuousAt_logQ_zero hf).continuousWithinAt
  · have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu, h0⟩
    have hnhds : (N21_3.puncDisc : Set ℂ) ∈ 𝓝 u := N21_3.puncDisc.isOpen.mem_nhds hp
    have hch := (N21_3.isConformalBijection_chart hf).1.continuousOn
    have hQc := (N21_3.extLog_Q_spec hf).1.continuousOn
    have hmaps : MapsTo (N21_3.chart (e.inv s)) (N21_3.puncDisc : Set ℂ) (e.exterior s) :=
      fun v hv => chart_mem_exterior hf hv
    have hcw : ContinuousWithinAt
        (fun v => e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (N21_3.chart (e.inv s) v))
        (N21_3.puncDisc : Set ℂ) u :=
      (hQc _ (hmaps hp)).comp (hch u hp) hmaps
    have hca := hcw.continuousAt hnhds
    refine (hca.congr ?_).continuousWithinAt
    filter_upwards [hnhds] with v hv
    have hv0 : v ≠ 0 := hv.2
    rw [logQ, if_neg hv0]

theorem exp_logQ (hf : reciprocalDisk (e.trace s) s (e.inv s)) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    Complex.exp (logQ e s u) = gQ e s u := by
  by_cases h0 : u = 0
  · simp [logQ, gQ, h0]
  · have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu, h0⟩
    rw [logQ, gQ, if_neg h0, if_neg h0, (N21_3.extLog_Q_spec hf).2.2 _ (chart_mem_exterior hf hp),
      N21_3.jCoord_chart hf hp]

theorem mapsTo_segment {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    MapsTo (fun τ : ℝ => (τ : ℂ) * w) (Icc 0 1) (ball 0 1) := by
  intro τ hτ
  have hw' := mem_ball_zero_iff.1 hw
  show (τ : ℂ) * w ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ.1]
  nlinarith [mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg w)]

/-- **`Im Q(chart w)` is eventually a grid sum.** -/
theorem eventually_gridArg_Q (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    ∀ᶠ m in atTop, gridArg (gQ e s) w m =
      (e.extLog s (fun x => x * e.jCoord s x / Real.exp s) (N21_3.chart (e.inv s) w)).im := by
  have hb : w ∈ ball (0 : ℂ) 1 := hw.1
  have hseg := mapsTo_segment hb
  have hℓ : ContinuousOn (fun τ : ℝ => logQ e s ((τ : ℂ) * w)) (Icc 0 1) :=
    (continuousOn_logQ hf).comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      hseg
  have h := eventually_gridArg_eq hℓ (fun τ hτ => exp_logQ hf (hseg hτ)) (if_pos rfl)
  have hw0 : w ≠ 0 := hw.2
  filter_upwards [h] with m hm
  rw [hm, logQ, if_neg hw0]

/-! ### The `L` part -/

/-- The normalised logarithm `L ∘ chart`, extended by `0` at the origin. -/
def logL (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 0 else
    e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) (N21_3.chart (e.inv s) u)

/-- Its exponential `−chart²/(chart′·eˢ)`, extended by `1` at the origin. -/
def gL (e : PlaneRay) (s : ℝ) (u : ℂ) : ℂ :=
  if u = 0 then 1 else
    -(N21_3.chart (e.inv s) u) ^ 2 * (deriv (N21_3.chart (e.inv s)) u)⁻¹ / Real.exp s

theorem continuousAt_logL_zero (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousAt (logL e s) 0 := by
  rw [← continuousWithinAt_compl_self]
  show Tendsto (logL e s) (𝓝[≠] 0) (𝓝 (logL e s 0))
  have hl0 : logL e s 0 = 0 := if_pos rfl
  rw [hl0]
  have hL := (N21_3.extLog_L_spec hf).2.1
  refine (hL.comp (tendsto_chart_zero hf)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  show _ = logL e s u
  rw [logL, if_neg hu0]
  try rfl

theorem continuousOn_logL (hf : reciprocalDisk (e.trace s) s (e.inv s)) :
    ContinuousOn (logL e s) (ball 0 1) := by
  intro u hu
  by_cases h0 : u = 0
  · subst h0; exact (continuousAt_logL_zero hf).continuousWithinAt
  · have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu, h0⟩
    have hnhds : (N21_3.puncDisc : Set ℂ) ∈ 𝓝 u := N21_3.puncDisc.isOpen.mem_nhds hp
    have hch := (N21_3.isConformalBijection_chart hf).1.continuousOn
    have hLc := (N21_3.extLog_L_spec hf).1.continuousOn
    have hmaps : MapsTo (N21_3.chart (e.inv s)) (N21_3.puncDisc : Set ℂ) (e.exterior s) :=
      fun v hv => chart_mem_exterior hf hv
    have hcw : ContinuousWithinAt
        (fun v => e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s)
          (N21_3.chart (e.inv s) v))
        (N21_3.puncDisc : Set ℂ) u :=
      (hLc _ (hmaps hp)).comp (hch u hp) hmaps
    have hca := hcw.continuousAt hnhds
    refine (hca.congr ?_).continuousWithinAt
    filter_upwards [hnhds] with v hv
    have hv0 : v ≠ 0 := hv.2
    rw [logL, if_neg hv0]

theorem exp_logL (hf : reciprocalDisk (e.trace s) s (e.inv s)) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    Complex.exp (logL e s u) = gL e s u := by
  by_cases h0 : u = 0
  · simp [logL, gL, h0]
  · have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu, h0⟩
    have hx := chart_mem_exterior hf hp
    have hd : deriv (e.jCoord s) (N21_3.chart (e.inv s) u) =
        (deriv (N21_3.chart (e.inv s)) u)⁻¹ := by
      rw [(N21_3.hasDerivAt_jCoord hf hx).deriv, N21_3.jCoord_chart hf hp]
    rw [logL, gL, if_neg h0, if_neg h0, (N21_3.extLog_L_spec hf).2.2 _ hx, hd]

/-- **`Im L(chart w)` is eventually a grid sum.** -/
theorem eventually_gridArg_L (hf : reciprocalDisk (e.trace s) s (e.inv s)) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    ∀ᶠ m in atTop, gridArg (gL e s) w m =
      (e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s)
        (N21_3.chart (e.inv s) w)).im := by
  have hb : w ∈ ball (0 : ℂ) 1 := hw.1
  have hseg := mapsTo_segment hb
  have hℓ : ContinuousOn (fun τ : ℝ => logL e s ((τ : ℂ) * w)) (Icc 0 1) :=
    (continuousOn_logL hf).comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      hseg
  have h := eventually_gridArg_eq hℓ (fun τ hτ => exp_logL hf (hseg hτ)) (if_pos rfl)
  have hw0 : w ≠ 0 := hw.2
  filter_upwards [h] with m hm
  rw [hm, logL, if_neg hw0]

/-- **The chart term at a chart point, as a limit of grid sums.** With `x = chart w`, the
chart term is `a·lim gridArg gQ − σ·lim gridArg gL + b·(log‖x‖ + log‖w‖ − s) + b·s − π·σ`. -/
theorem eventually_chartTerm_grid (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) {w : ℂ}
    (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    ∀ᶠ m in atTop, e.chartTerm p s (N21_3.chart (e.inv s) w) =
      p.a * gridArg (gQ e s) w m - p.σ * gridArg (gL e s) w m +
        p.b * (Real.log ‖N21_3.chart (e.inv s) w‖ + Real.log ‖w‖ - s) + p.b * s - π * p.σ := by
  filter_upwards [eventually_gridArg_Q hf hw, eventually_gridArg_L hf hw] with m hQ hL
  have hre := (chartTerm_phase hf hw).2.1
  rw [hQ, hL, ← hre]
  try rfl

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1ChartTermMeas =====
section

/-! Node 27.1 (board draft, igc-c2): the chart term read measurably from a chart read.

Let `Gc : Curve × ℂ → Sph` be a measurable chart read, for instance the one from
`exists_prefix_chart_read` (draft N27_1HullRead). From it:
- `capRead`: the capacity, as `lim log‖uₙ·chart(uₙ)‖` with `uₙ = 1/(n+2)`;
- `derivRead`: `chart′`, as a limit of difference quotients;
- `chartTermRead`: the chart term, as the limit of the grid formula of
  `eventually_chartTerm_grid`.
All three are measurable (`measurable_capRead`, `measurable_derivRead`,
`measurable_chartTermRead`). When `Gc (c, ·)` is the plane chart `e.inv s` on the closed disc,
they equal `s`, `chart′` and `e.chartTerm p s ∘ chart` (`capRead_eq`, `derivRead_eq`,
`chartTermRead_eq`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

section Read

variable (Gc : Curve × ℂ → Sph)

def chartRd (c : Curve) (u : ℂ) : ℂ := value (Gc (c, u))

/-- The sample points `1/(n+2)`. -/
def uSeq (n : ℕ) : ℂ := (((n : ℝ) + 2)⁻¹ : ℝ)

def capRead (c : Curve) : ℝ :=
  limUnder atTop fun n : ℕ => Real.log ‖uSeq n * chartRd Gc c (uSeq n)‖

def derivRead (c : Curve) (u : ℂ) : ℂ :=
  limUnder atTop fun n : ℕ => (uSeq n)⁻¹ * (chartRd Gc c (u + uSeq n) - chartRd Gc c u)

def gQr (c : Curve) (u : ℂ) : ℂ :=
  if u = 0 then 1 else chartRd Gc c u * u / Real.exp (capRead Gc c)

def gLr (c : Curve) (u : ℂ) : ℂ :=
  if u = 0 then 1 else
    -(chartRd Gc c u) ^ 2 * (derivRead Gc c u)⁻¹ / Real.exp (capRead Gc c)

def chartTermSeq (p : Seed) (c : Curve) (w : ℂ) (m : ℕ) : ℝ :=
  p.a * gridArg (gQr Gc c) w m - p.σ * gridArg (gLr Gc c) w m +
    p.b * (Real.log ‖chartRd Gc c w‖ + Real.log ‖w‖ - capRead Gc c) + p.b * capRead Gc c -
      π * p.σ

def chartTermRead (p : Seed) (c : Curve) (w : ℂ) : ℝ :=
  limUnder atTop (chartTermSeq Gc p c w)

variable {Gc}

theorem measurable_chartRd (hG : Measurable Gc) :
    Measurable (fun q : Curve × ℂ => chartRd Gc q.1 q.2) :=
  N1_1.measurable_value.comp hG

theorem measurable_capRead (hG : Measurable Gc) : Measurable (capRead Gc) := by
  have h (n : ℕ) : Measurable fun c : Curve => Real.log ‖uSeq n * chartRd Gc c (uSeq n)‖ :=
    Real.measurable_log.comp (measurable_norm.comp (measurable_const.mul
      ((measurable_chartRd hG).comp (measurable_id.prodMk measurable_const))))
  exact (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem measurable_derivRead (hG : Measurable Gc) :
    Measurable (fun q : Curve × ℂ => derivRead Gc q.1 q.2) := by
  have h (n : ℕ) : Measurable fun q : Curve × ℂ =>
      (uSeq n)⁻¹ * (chartRd Gc q.1 (q.2 + uSeq n) - chartRd Gc q.1 q.2) :=
    measurable_const.mul (((measurable_chartRd hG).comp
      (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub (measurable_chartRd hG))
  exact (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem measurable_gQr (hG : Measurable Gc) :
    Measurable (Function.uncurry (gQr Gc)) := by
  have hs : MeasurableSet {q : Curve × ℂ | q.2 = 0} := measurableSet_eq_fun measurable_snd
    measurable_const
  have hexp : Measurable fun q : Curve × ℂ => ((Real.exp (capRead Gc q.1) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_capRead hG).comp
      measurable_fst))
  show Measurable fun q : Curve × ℂ =>
    if q.2 = 0 then (1 : ℂ) else chartRd Gc q.1 q.2 * q.2 / Real.exp (capRead Gc q.1)
  exact Measurable.ite hs measurable_const (((measurable_chartRd hG).mul measurable_snd).div hexp)

theorem measurable_gLr (hG : Measurable Gc) :
    Measurable (Function.uncurry (gLr Gc)) := by
  have hs : MeasurableSet {q : Curve × ℂ | q.2 = 0} := measurableSet_eq_fun measurable_snd
    measurable_const
  have hexp : Measurable fun q : Curve × ℂ => ((Real.exp (capRead Gc q.1) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((measurable_capRead hG).comp
      measurable_fst))
  show Measurable fun q : Curve × ℂ =>
    if q.2 = 0 then (1 : ℂ) else
      -(chartRd Gc q.1 q.2) ^ 2 * (derivRead Gc q.1 q.2)⁻¹ / Real.exp (capRead Gc q.1)
  exact Measurable.ite hs measurable_const
    ((((measurable_chartRd hG).pow_const 2).neg.mul (measurable_derivRead hG).inv).div hexp)

theorem measurable_chartTermRead (hG : Measurable Gc) (p : Seed) :
    Measurable (fun q : Curve × ℂ => chartTermRead Gc p q.1 q.2) := by
  have hcap : Measurable fun q : Curve × ℂ => capRead Gc q.1 :=
    (measurable_capRead hG).comp measurable_fst
  have h (m : ℕ) : Measurable fun q : Curve × ℂ => chartTermSeq Gc p q.1 q.2 m := by
    unfold chartTermSeq
    have h1 := measurable_gridArg (measurable_gQr hG) m
    have h2 := measurable_gridArg (measurable_gLr hG) m
    have h3 : Measurable fun q : Curve × ℂ => Real.log ‖chartRd Gc q.1 q.2‖ :=
      Real.measurable_log.comp (measurable_norm.comp (measurable_chartRd hG))
    have h4 : Measurable fun q : Curve × ℂ => Real.log ‖q.2‖ :=
      Real.measurable_log.comp (measurable_norm.comp measurable_snd)
    exact ((((measurable_const.mul h1).sub (measurable_const.mul h2)).add
      (measurable_const.mul ((h3.add h4).sub hcap))).add (measurable_const.mul hcap)).sub
      measurable_const
  exact (StronglyMeasurable.limUnder fun m => (h m).stronglyMeasurable).measurable

end Read

section Ident

variable {Gc : Curve × ℂ → Sph} {e : PlaneRay} {s : ℝ} {c : Curve}

theorem tendsto_uSeq : Tendsto uSeq atTop (𝓝[≠] 0) := by
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hc : Tendsto uSeq atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hr
    rwa [Complex.ofReal_zero] at this
  refine tendsto_nhdsWithin_iff.2 ⟨hc, Eventually.of_forall fun n => ?_⟩
  show uSeq n ≠ 0
  unfold uSeq
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (by positivity))

theorem norm_uSeq_le (n : ℕ) : ‖uSeq n‖ ≤ 1 / 2 := by
  unfold uSeq
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by positivity))]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

variable (hf : reciprocalDisk (e.trace s) s (e.inv s))
  (hGc : ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z))

include hGc in
theorem chartRd_eq {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    chartRd Gc c u = N21_3.chart (e.inv s) u := by
  show value (Gc (c, u)) = value (e.inv s (pt u))
  rw [hGc u (subset_closure hu)]

include hf in
/-- `u·chart(u) → eˢ` at the origin. -/
theorem tendsto_mul_chart :
    Tendsto (fun u => u * N21_3.chart (e.inv s) u) (𝓝[≠] 0) (𝓝 (Real.exp s : ℂ)) := by
  have hd : HasDerivAt (N21_3.recipChart (e.inv s)) (Real.exp (-s) : ℂ) 0 := by
    have h := (N21_3.differentiableAt_chartRecip_zero hf).hasDerivAt
    rwa [N21_3.deriv_chartRecip hf] at h
  have hsl := hd.tendsto_slope_zero
  simp only [zero_add, N21_3.recipChart_zero hf, sub_zero, smul_eq_mul] at hsl
  have hne : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hinv := hsl.inv₀ hne
  have hval : ((Real.exp (-s) : ℂ))⁻¹ = (Real.exp s : ℂ) := by
    rw [← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
  rw [hval] at hinv
  refine hinv.congr' ?_
  filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set ℂ) (ball_mem_nhds (0 : ℂ) one_pos)] with u hu
  have hp : u ∈ (N21_3.puncDisc : Set ℂ) := ⟨hu.2, hu.1⟩
  have hr : N21_3.recipChart (e.inv s) u = (N21_3.chart (e.inv s) u)⁻¹ :=
    N21_3.chartRecip_eq hf hp
  rw [hr, mul_inv, inv_inv, inv_inv]

include hf hGc in
theorem capRead_eq : capRead Gc c = s := by
  have hb (n : ℕ) : uSeq n ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (lt_of_le_of_lt (norm_uSeq_le n) (by norm_num))
  have h1 := (tendsto_mul_chart hf).comp tendsto_uSeq
  have h2 : Tendsto (fun n : ℕ => Real.log ‖uSeq n * N21_3.chart (e.inv s) (uSeq n)‖) atTop
      (𝓝 s) := by
    have hn : ‖((Real.exp s : ℝ) : ℂ)‖ = Real.exp s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
    have h1' := (continuous_norm.tendsto _).comp h1
    rw [hn] at h1'
    have hl := (Real.continuousAt_log (Real.exp_pos s).ne').tendsto.comp h1'
    rw [Real.log_exp] at hl
    exact hl
  unfold capRead
  refine (h2.congr fun n => ?_).limUnder_eq
  rw [chartRd_eq hGc (hb n)]

include hf hGc in
theorem derivRead_eq {u : ℂ} (hu : u ∈ (N21_3.puncDisc : Set ℂ)) :
    derivRead Gc c u = deriv (N21_3.chart (e.inv s)) u := by
  have hnhds : (N21_3.puncDisc : Set ℂ) ∈ 𝓝 u := N21_3.puncDisc.isOpen.mem_nhds hu
  have hd : HasDerivAt (N21_3.chart (e.inv s)) (deriv (N21_3.chart (e.inv s)) u) u :=
    ((N21_3.isConformalBijection_chart hf).1.differentiableAt hnhds).hasDerivAt
  have hsl := hd.tendsto_slope_zero.comp tendsto_uSeq
  have hball : ∀ᶠ n : ℕ in atTop, u + uSeq n ∈ ball (0 : ℂ) 1 := by
    have hadd : Tendsto (fun n => u + uSeq n) atTop (𝓝 u) := by
      have := (tendsto_const_nhds (x := u)).add (tendsto_nhdsWithin_iff.1 tendsto_uSeq).1
      rwa [add_zero] at this
    exact hadd (isOpen_ball.mem_nhds hu.1)
  unfold derivRead
  refine (hsl.congr' ?_).limUnder_eq
  filter_upwards [hball] with n hn
  simp only [Function.comp_apply, smul_eq_mul]
  rw [chartRd_eq hGc hn, chartRd_eq hGc hu.1]

/-- Grid sums only see the segment `[0, w]`. -/
theorem gridArg_congr {g₁ g₂ : ℂ → ℂ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (h : ∀ u ∈ ball (0 : ℂ) 1, g₁ u = g₂ u) (m : ℕ) : gridArg g₁ w m = gridArg g₂ w m := by
  unfold gridArg
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le i) (Finset.mem_range.1 hi)
  have hi' : i + 1 ≤ m := Finset.mem_range.1 hi
  have hmem : ∀ j ≤ m, N21_3.tgrid 0 1 m j ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨N21_3.tgrid_ge 0 1 zero_le_one m j, N21_3.tgrid_le 0 1 zero_le_one hj hm0⟩
  rw [h _ (mapsTo_segment hw (hmem (i + 1) hi')), h _ (mapsTo_segment hw (hmem i (by omega)))]

include hf hGc in
/-- **The measurable chart-term read is the chart term.** -/
theorem chartTermRead_eq (p : Seed) {w : ℂ} (hw : w ∈ (N21_3.puncDisc : Set ℂ)) :
    chartTermRead Gc p c w = e.chartTerm p s (N21_3.chart (e.inv s) w) := by
  have hcap := capRead_eq hf hGc
  have hQ : ∀ u ∈ ball (0 : ℂ) 1, gQr Gc c u = gQ e s u := by
    intro u hu
    unfold gQr gQ
    by_cases h0 : u = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, chartRd_eq hGc hu, hcap]
  have hL : ∀ u ∈ ball (0 : ℂ) 1, gLr Gc c u = gL e s u := by
    intro u hu
    unfold gLr gL
    by_cases h0 : u = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, chartRd_eq hGc hu, derivRead_eq hf hGc ⟨hu, h0⟩, hcap]
  unfold chartTermRead
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [eventually_chartTerm_grid hf p hw] with m hm
  rw [hm]
  unfold chartTermSeq
  rw [gridArg_congr hw.1 hQ, gridArg_congr hw.1 hL, chartRd_eq hGc hw.1, hcap]

end Ident

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CapRead =====
section

/-! # 27.1 board draft (igc-c2): the cap read from the prefix is the `fromExit` read

The chain's cap step reads the field through a chart family `E c` and an additive term `g c`
taken from the decoded prefix `c` alone. `capChart` and `capTerm` are those reads, built from a
measurable chart read `Gc`: `chartRd` and `chartTermRead` of `ChartTermMeas`, composed with the
opening map. On a valid prefix of stop `s` (`Gc (c, ·) = e.inv s` on the closed disc) the cap read
of a field `h` is exactly the field part of `o.fromExit N p s (e, h)`, the object decoded by
`RayStep.ray_cap_step_maximal` (`capRead_eq_fromExit`). With `CapStepState.chainState_succ`,
the a.s. decode identity `hD` is then the RayStep conclusion read at the actual state. Board
only, not compiled before the ticket after b65. -/

set_option autoImplicit false
noncomputable section

open Set Metric

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CapRead

/-- The cap chart read from a prefix curve. -/
def capChart (Gc : Curve × ℂ → Sph) (o : Opening) (c : Curve) (z : ℂ) : ℂ := chartRd Gc c (o.f z)

/-- The cap additive term read from a prefix curve. -/
def capTerm (Gc : Curve × ℂ → Sph) (o : Opening) (N : Nest) (p : Seed) (c : Curve) (z : ℂ) : ℝ :=
  o.windowTerm N p.q p.b z - chartTermRead Gc p c (o.f z)

/-- **The cap read is the `fromExit` read on a valid prefix.** -/
theorem capRead_eq_fromExit {Gc : Curve × ℂ → Sph} {e : PlaneRay} {s : ℝ} {c : Curve}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hGc : ∀ z ∈ closure D, Gc (c, z) = e.inv s (pt z)) (p : Seed) (o : Opening)
    (hz : 0 < o.z.im) (N : Nest) (hW : ∀ z ∈ points N.middle.inside, 0 < z.im ∧ z ≠ o.z)
    {U : Window} (h : Fld U) :
    pullAdd N.middle.inside (capChart Gc o c) (capTerm Gc o N p c) h = (o.fromExit N p s (e, h)).2 := by
  have hbd : ∀ z ∈ points N.middle.inside, o.f z ∈ ball (0 : ℂ) 1 \ {0} := fun z hzm =>
    OpeningLift.f_mem_puncDisc o hz (hW z hzm).1 (hW z hzm).2
  have hpd : ∀ z ∈ points N.middle.inside, o.f z ∈ (N21_3.puncDisc : Set ℂ) := fun z hz =>
    hbd z hz
  show _ = pullAdd N.middle.inside (localCoord (e.inv s) ∘ o.f)
    (fun z => o.windowTerm N p.q p.b z - e.chartTerm p s ((localCoord (e.inv s) ∘ o.f) z)) h
  refine N4_6FieldRead.pullAdd_congr_on h (fun z hz => ?_) (fun z hz => ?_)
  · show chartRd Gc c (o.f z) = N21_3.chart (e.inv s) (o.f z)
    exact chartRd_eq hGc (hbd z hz).1
  · show o.windowTerm N p.q p.b z - chartTermRead Gc p c (o.f z) =
      o.windowTerm N p.q p.b z - e.chartTerm p s (N21_3.chart (e.inv s) (o.f z))
    rw [chartTermRead_eq hf hGc p (hpd z hz)]

end CapRead

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1ChordalStep =====
section

/-! # 27.1 board draft (igc-c2): chordal cap-step graphs from 4.1 and 4.6

These are the chordal step identities (`h2s` of `positive_of_corridor`) for the countable cap family
of the cap chain. For every valid nest, in particular every rational flared nest
`N4_6ReceiverIndex.nest j`, one measurable graph `G` decodes the chordal continuation through the
inner edge from the restarted local field, at every valid prefix stop (`N4_6.RestartInt`).

* The 4.1 launch clause is the first clause of the frozen, proved `n4_1` (S04Local).
* The interior Markov property comes from 4.6's interior restart families
  (`N4_6.markovInt_of_restart`, `N4_6RestartFamily.int_restartHyp`).
* The graph is the bare-word opening graph (`N4_6.exists_atOpening`), and
  `N4_6.restartInt_of` transports it to every restart.

No premise beyond `0 < k`. Board only, not compiled before b65. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib

/-- The 4.1 launch clause, from the proved frozen `n4_1`. -/
theorem launch41_of {k : ℝ} (hk : 0 < k) : N4_6.Launch41 k := (IGBlueprint.n4_1 k hk).1

/-- The interior Markov property of every nest, from 4.6's interior restart families. -/
theorem markovInt_all {k : ℝ} (hk : 0 < k) (N : Nest) : N4_6.MarkovInt N k :=
  N4_6.markovInt_of_restart hk fun _ _ hw hS => N4_6RestartFamily.int_restartHyp hk hw hS

/-- **A chordal restart graph for every valid nest.** One measurable `G` with `RestartInt N k G`:
at every valid prefix stop, under the coupled chordal law of every ready word, `G` applied to the
restarted local field is the restarted future through the inner edge. -/
theorem exists_restart_graph {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧ N4_6.RestartInt N k G := by
  obtain ⟨G, hG⟩ := N4_6.exists_atOpening hk (launch41_of hk) N4_6.ready_bare hN
  exact ⟨G, hG.1, N4_6.restartInt_of hk (launch41_of hk) hN (markovInt_all hk N) hG⟩

/-- **Chordal restart graphs for the countable cap family.** One graph per rational flared nest. -/
theorem exists_restart_graphs {k : ℝ} (hk : 0 < k) :
    ∃ G : ∀ j : N4_6ReceiverIndex.FlaredIndex,
        Fld (N4_6ReceiverIndex.nest j).middle.inside → Curve,
      ∀ j, Measurable (G j) ∧ N4_6.RestartInt (N4_6ReceiverIndex.nest j) k (G j) := by
  choose G hG using fun j : N4_6ReceiverIndex.FlaredIndex =>
    exists_restart_graph hk (N4_6ReceiverIndex.nest_valid j)
  exact ⟨G, hG⟩

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1CommonDecoder =====
section

/-! Node 27.1 (board draft, igc-c2): one decoder for every ray step on a nest.

The decoder `G` that `Opening.tested` supplies depends on the conditional law, but its first
clause says the law of the ray read is `Equivalent` to the model experiment. So any measurable
`G` decoding the model experiment a.s. also decodes the ray read a.s.
(`ae_decode_of_equivalent`, `ae_decode_of_tested`). `Measure.map` of a non-AEMeasurable map is a
Dirac mass in this Mathlib, so the experiment map's a.e. measurability (`N4_1.experiment_aemeasurable`)
is used. Combined with `Launch41` (4.1 clause 1,
proved), every decoder of a launch matching the model also decodes the model. The uniform 4.6
graph `G_N` (`atOpening N k .bare`) therefore decodes ray steps on nests where the model matches
the bare identity launch. This removes the dependence of the step decoder on the conditional law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- **A.s. decoding transfers along equivalence.** No measurability is needed. -/
theorem ae_decode_of_equivalent {F : Type} [MeasurableSpace F] {J M : Measure (Curve × F)}
    (hJM : Equivalent J M) {G : F → Curve} (hM : ∀ᵐ y ∂M, G y.2 = y.1) :
    ∀ᵐ y ∂J, G y.2 = y.1 :=
  hJM.1.ae_le hM

/-- **A launch's agreement decodes its experiment a.s.** -/
theorem ae_decode_experiment {N : Nest} (hN : N.valid) {q : ℝ} (hq : 0 < q) {A : Launch}
    (hAv : A.valid N) {G : Fld N.middle.inside → Curve}
    (hG : Measurable G) (hA : A.agreement N q G) :
    ∀ᵐ y ∂A.experiment N q, G y.2 = y.1 := by
  unfold Launch.experiment
  have hf := N4_1.experiment_aemeasurable hN hAv hq
  have hs : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
    measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
  rw [ae_map_iff hf hs]
  exact hA.1

/-- **Two decoders of one experiment agree on the experiment.** -/
theorem ae_decoders_eq {F : Type} [MeasurableSpace F] {M : Measure (Curve × F)}
    {G G' : F → Curve} (h : ∀ᵐ y ∂M, G y.2 = y.1) (h' : ∀ᵐ y ∂M, G' y.2 = y.1) :
    ∀ᵐ y ∂M, G' y.2 = G y.2 := by
  filter_upwards [h, h'] with y hy hy' using hy'.trans hy.symm

/-- **A decoder of a matching launch decodes the model's experiment.** If `B` matches the model
on `N` (both valid), and `G'` decodes `B`'s experiment, then `G'` decodes the model's
experiment a.s. -/
theorem ae_decode_model_of_launch41 {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {N : Nest}
    (hN : N.valid)
    {A B : Launch} (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N k B)
    {G' : Fld N.middle.inside → Curve} (hG' : ∀ᵐ y ∂B.experiment N k, G' y.2 = y.1) :
    ∀ᵐ y ∂A.experiment N k, G' y.2 = y.1 := by
  obtain ⟨hE, G, hGm, hGA, hGB⟩ := h41 N A B hN hA hB hAB
  have hdA := ae_decode_experiment hN hk hA hGm hGA
  have hdB := ae_decode_experiment hN hk hB hGm hGB
  -- on B's experiment G' = G; transfer to A's experiment, where G decodes.
  have hEq : ∀ᵐ y ∂B.experiment N k, G' y.2 = G y.2 := ae_decoders_eq hdB hG'
  have hEqA : ∀ᵐ y ∂A.experiment N k, G' y.2 = G y.2 := hE.1.ae_le hEq
  filter_upwards [hEqA, hdA] with y h1 h2 using h1.trans h2

/-- **The ray-step decoder.** If the ray read's law `J` is tested on `(o, N)`, `B` is a valid
launch matching the model, and `G'` decodes `B`'s experiment, then `G'` decodes `J` a.s. -/
theorem ae_decode_of_tested {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening} {N : Nest}
    (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hmod : o.model.valid N) {B : Launch} (hB : B.valid N) (hmB : o.model.matchesOn N k B)
    {G' : Fld N.middle.inside → Curve} (hG' : ∀ᵐ y ∂B.experiment N k, G' y.2 = y.1) :
    ∀ᵐ y ∂J, G' y.2 = y.1 :=
  ae_decode_of_equivalent ht.1 (ae_decode_model_of_launch41 hk h41 hN hmod hB hmB hG')

/-- **The bare restart graph decodes the bare identity launch.** This is the converse of
`N4_6.exists_atOpening`: `atOpening` is restriction-level decoding, and `localField_id` and
`segment_id` identify it with the identity launch's experiment. -/
theorem ae_decode_idLaunch {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ y ∂(N4_6.idLaunch .bare).experiment N k, G y.2 = y.1 := by
  have hB := N4_6.idLaunch_valid hN N4_6.ready_bare
  unfold Launch.experiment
  have hf := N4_1.experiment_aemeasurable hN hB hk
  have hs : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
    measurableSet_eq_fun (hG.1.comp measurable_snd) measurable_fst
  rw [ae_map_iff hf hs]
  filter_upwards [hG.2, N4_1.ae_paired_geom hk N4_6.ready_bare.1] with x hx hg
  show G ((N4_6.idLaunch .bare).localField N k x.2) = (N4_6.idLaunch .bare).segment N x.1
  rw [N4_6.localField_id hN k .bare, N4_6.segment_id hN N4_6.ready_bare hg.1 hg.2]
  exact hx

/-- **The uniform ray-step decoder.** On a nest where the model launch is valid and matches the
bare identity launch, the bare 4.6 opening graph decodes every tested ray read a.s. The graph is
one per nest, independent of the conditional law, the opening word and the stop. -/
theorem ae_decode_ray_step {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening} {N : Nest}
    (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hmod : o.model.valid N) (hmB : o.model.matchesOn N k (N4_6.idLaunch .bare))
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ y ∂J, G y.2 = y.1 :=
  ae_decode_of_tested hk h41 hN ht hmod (N4_6.idLaunch_valid hN N4_6.ready_bare) hmB
    (ae_decode_idLaunch hk hN hG)

/-- `ae_decode_idLaunch` for any ready word. -/
theorem ae_decode_idLaunch_word {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid) {w : Word}
    (hw : w.ready) {G : Fld N.middle.inside → Curve} (hG : atOpening N k w G) :
    ∀ᵐ y ∂(N4_6.idLaunch w).experiment N k, G y.2 = y.1 := by
  have hB := N4_6.idLaunch_valid hN hw
  unfold Launch.experiment
  have hf := N4_1.experiment_aemeasurable hN hB hk
  have hs : MeasurableSet {y : Curve × Fld N.middle.inside | G y.2 = y.1} :=
    measurableSet_eq_fun (hG.1.comp measurable_snd) measurable_fst
  rw [ae_map_iff hf hs]
  filter_upwards [hG.2, N4_1.ae_paired_geom hk hw.1] with x hx hg
  show G ((N4_6.idLaunch w).localField N k x.2) = (N4_6.idLaunch w).segment N x.1
  rw [N4_6.localField_id hN k w, N4_6.segment_id hN hw hg.1 hg.2]
  exact hx

/-- **The ray-step decoder for a fixed ready word `w`.** -/
theorem ae_decode_ray_step_word {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening}
    {N : Nest} (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hmod : o.model.valid N) {w : Word} (hw : w.ready)
    (hmB : o.model.matchesOn N k (N4_6.idLaunch w))
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k w G) :
    ∀ᵐ y ∂J, G y.2 = y.1 :=
  ae_decode_of_tested hk h41 hN ht hmod (N4_6.idLaunch_valid hN hw) hmB
    (ae_decode_idLaunch_word hk hN hw hG)

theorem wall_id (w : Word) (a : ℂ → ℝ) (x : ℝ) : (⟨w, id, a⟩ : Launch).wall x = x := by
  show (value (pt (x : ℂ))).re = x
  rfl

/-- The model launch is the identity launch of the opening word. -/
theorem model_valid {o : Opening} {N : Nest} (hN : N.valid) (hw : o.word.ready) :
    o.model.valid N :=
  N4_6.idLaunch_valid hN hw

/-- **A word with no mark in the outer flat matches the bare word** (word level; the chordal
stage words at the cap stops use this). -/
theorem idLaunch_matches_bare {w : Word} {N : Nest} (hN : N.valid) (k : ℝ) (hord : w.ordered)
    (hno : ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ Set.range w.xL ∪ Set.range w.xR) :
    (N4_6.idLaunch w).matchesOn N k (N4_6.idLaunch .bare) := by
  have hl : N.outer.l < 0 := hN.2.2.1.1
  have hr : 0 < N.outer.r := hN.2.2.1.2.1
  intro x hx
  have hwA : (N4_6.idLaunch w).wall x = x := wall_id _ _ x
  have hwB : (N4_6.idLaunch .bare).wall x = x := wall_id _ _ x
  have hnx := hno x hx
  refine ⟨?_, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, ?_⟩
  · rw [hwA, hwB]
    show x ∈ InteractingSLE.forceJumpSet w.xL w.xR ↔
      x ∈ InteractingSLE.forceJumpSet Word.bare.xL Word.bare.xR
    unfold InteractingSLE.forceJumpSet
    have hb : ∀ y, y ∉ Set.range Word.bare.xL ∪ Set.range Word.bare.xR := by
      rintro y (⟨i, -⟩ | ⟨i, -⟩)
      · exact absurd i.isLt (Nat.not_lt_zero _)
      · exact absurd i.isLt (Nat.not_lt_zero _)
    rw [mem_insert_iff, mem_insert_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact absurd h hnx
    · rintro (h | h)
      · exact Or.inl h
      · exact absurd h (hb x)
  · intro _
    rw [hwA, hwB]
    show InteractingSLE.forceBoundaryData k w.ρL w.ρR w.xL w.xR x =
      InteractingSLE.forceBoundaryData k Word.bare.ρL Word.bare.ρR Word.bare.xL Word.bare.xR x
    have hL' : ∀ i, ¬ (x < w.xL i) := fun i hxi =>
      hno _ ⟨hx.1.trans hxi, lt_of_le_of_lt (hord.2.1 i) hr⟩ (Or.inl ⟨i, rfl⟩)
    have hR' : ∀ i, ¬ (w.xR i ≤ x) := fun i hxi =>
      hno _ ⟨lt_of_lt_of_le hl (hord.2.2.2 i), lt_of_le_of_lt hxi hx.2⟩ (Or.inr ⟨i, rfl⟩)
    haveI : IsEmpty (Fin Word.bare.left.length) := ⟨fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
    haveI : IsEmpty (Fin Word.bare.right.length) := ⟨fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
    unfold InteractingSLE.forceBoundaryData
    rw [Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (hL' i),
      Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (hR' i)]
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]

/-- **The model matches the bare identity launch** when the opening word is ordered and has no
mark location in the outer flat's interior. -/
theorem model_matches_bare {o : Opening} {N : Nest} (hN : N.valid) (k : ℝ)
    (hord : o.word.ordered)
    (hno : ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ Set.range o.word.xL ∪ Set.range o.word.xR) :
    o.model.matchesOn N k (N4_6.idLaunch .bare) :=
  idLaunch_matches_bare hN k hord hno

/-- **The uniform ray-step decoder under the family conditions.** -/
theorem ae_decode_ray_step' {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening}
    {N : Nest} (hN : N.valid) {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    (hw : o.word.ready)
    (hno : ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ Set.range o.word.xL ∪ Set.range o.word.xR)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ y ∂J, G y.2 = y.1 :=
  ae_decode_ray_step hk h41 hN ht (model_valid hN hw) (model_matches_bare hN k hw.1 hno) hG

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1TipRead =====
section

/-! Node 27.1 (board draft, igc-c2): **the driver at a stop is a function of the path up to the
stop.** These are prefix versions of Lib `N24_5J`, which uses the whole path.

* `trace_congr`, `inv_congr`: the trace and the exterior map at `s` depend only on `η` on `Iic s`.
* `radialInv_eq`: the radial inverses of the inward chain from `s` agree up to time `t` when
  `s + t ≤ T` and the paths agree on `Iic T`. This uses the `step` clause.
* `cis_eq_of_radialInv`: the radial Loewner field at time `0` determines `cis (-W 0)`. Lib
  `N24_5.cis_eq_of_radialInv` does this at time `1`; here any positive time works.
* `cis_U_eq_of_le`: `cis (U s)` agrees for `s ≤ T`. For `s < T` this is the field at time `0` of
  the inward chain from `s`; at `s = T` it follows by continuity.
* `U_eq_of_prefix`: for normalized rays and `0 ≤ T`, `U` agrees on `Iic T`, by uniqueness of
  continuous lifts (Lib `N24_5.eq_of_cis_comp`).
* `lifted_w_eq`: so the tip angle `(e.lifted ρ s).w = -U s` of the lifted opening at a stop
  `s ≥ 0` is a function of the path up to `s`.

This is the tip half of the (G2-class) stop-data interface (DIGEST, open item 1). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TipRead

theorem trace_congr {e e' : PlaneRay} {s : ℝ} (h : EqOn e.η e'.η (Iic s)) :
    e.trace s = e'.trace s := by
  unfold PlaneRay.trace
  rw [h.image_eq]

theorem inv_congr {e e' : PlaneRay} {s : ℝ} (h : EqOn e.η e'.η (Iic s)) : e.inv s = e'.inv s := by
  unfold PlaneRay.inv
  rw [trace_congr h]

/-- The radial maps of the inward chains agree while the paths agree. -/
theorem radialInv_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ}
    (h : EqOn e.η e'.η (Iic T)) (s : ℝ) (t : ℝ≥0) (hst : s + t ≤ T) {z : ℂ} (hz : z ∈ D) :
    radialInv (e.inward s).W t z = radialInv (e'.inward s).W t z := by
  have h1 := (N24_5.step_of_generated hg s t).2.2 z (subset_closure hz)
  have h2 := (N24_5.step_of_generated hg' s t).2.2 z (subset_closure hz)
  have hd1 := (N24_5.step_of_generated hg s t).1
  have hd2 := (N24_5.step_of_generated hg' s t).1
  have hs : s ≤ T := le_trans (le_add_of_nonneg_right t.2) hst
  have hA : EqOn e.η e'.η (Iic s) := h.mono (Iic_subset_Iic.2 hs)
  have hB : EqOn e.η e'.η (Iic (s + t)) := h.mono (Iic_subset_Iic.2 hst)
  rw [inv_congr hA, inv_congr hB] at h1
  have hinj : InjOn (e'.inv s) disc := (N24_5Scale.inv_spec hg' s).1.1.1.2.2.1.injOn
  have hm1 : radialInv (e.inward s).W t z ∈ D :=
    N24_5.mem_D_of_radialDomain (hd1.2.2.1.mapsTo hz)
  have hm2 : radialInv (e'.inward s).W t z ∈ D :=
    N24_5.mem_D_of_radialDomain (hd2.2.2.1.mapsTo hz)
  have := hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (h1.symm.trans h2)
  exact OnePoint.coe_injective this

/-- **The radial Loewner field at time `0` determines `cis (-W 0)`**, from the radial inverses up
to any positive time. -/
theorem cis_eq_of_radialInv {W W' : Angle} {τ : ℝ≥0} (hτ : 0 < τ)
    (hW : ∀ t ≤ τ, diskGenerated W t) (hW' : ∀ t ≤ τ, diskGenerated W' t)
    (h : ∀ t ≤ τ, EqOn (radialInv W t) (radialInv W' t) D) :
    cis (-W 0) = cis (-W' 0) := by
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ radialDomain W τ, z ≠ 0 := by
    have hinj := (hW τ le_rfl).2.2.1.injOn
    have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
    have h2 : (1/2 : ℂ) ∈ D := by
      show (1/2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right]; norm_num
    by_cases hc : radialInv W τ 0 = 0
    · refine ⟨radialInv W τ (1/2), (hW τ le_rfl).2.2.1.mapsTo h2, fun h' => ?_⟩
      have := hinj h2 h0 (h'.trans hc.symm)
      norm_num at this
    · exact ⟨radialInv W τ 0, (hW τ le_rfl).2.2.1.mapsTo h0, hc⟩
  obtain ⟨y, hy⟩ := hz
  have hz' := (N24_5.radialMap_eq_of_inv (hW τ le_rfl) (hW' τ le_rfl) (h τ le_rfl) ⟨y, hy⟩).1
  obtain ⟨y', hy'⟩ := hz'
  -- the two solutions agree on `[0,τ]`
  have hyy : EqOn y y' (Icc 0 (τ : ℝ)) := by
    intro u hu
    set t : ℝ≥0 := ⟨u, hu.1⟩
    have ht : t ≤ τ := by
      show u ≤ (τ : ℝ)
      exact hu.2
    have h1 := N21_3.radialMap_eq_of_le hy ht
    have h2 := N21_3.radialMap_eq_of_le hy' ht
    have hd := (N24_5.radialMap_eq_of_inv (hW t ht) (hW' t ht) (h t ht)
      ⟨y, N21_3.diskSol_restrict hy ht⟩).2
    rw [h1, h2] at hd
    exact hd
  have hmem : (0 : ℝ) ∈ Icc 0 (τ : ℝ) := ⟨le_rfl, τ.2⟩
  have d1 := hy.2.2 0 hmem
  have d2 := (hy'.2.2 0 hmem).congr hyy (hyy hmem)
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (τ : ℝ)) 0 :=
    uniqueDiffOn_Icc (NNReal.coe_pos.2 hτ) 0 hmem
  have heq := huniq.eq_deriv _ d1 d2
  rw [← hyy hmem, hy.1, Real.toNNReal_zero] at heq
  have hq := mul_left_cancel₀ hz0 heq
  have hzD : ‖z‖ < 1 := by
    have : z ∈ Metric.ball (0 : ℂ) 1 := N24_5.mem_D_of_radialDomain (W := W) (t := τ) ⟨y, hy⟩
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hc1 : ‖z * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  have hc2 : ‖z * cis (-W' 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one]; exact hzD
  exact mul_left_cancel₀ hz0
    (N24_5.radQ_inj (N24_5.ne_one_of_mem_D hc1) (N24_5.ne_one_of_mem_D hc2) hq)

/-- `cis U` agrees strictly before the end of the common prefix. -/
theorem cis_U_eq_of_lt {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ}
    (h : EqOn e.η e'.η (Iic T)) {s : ℝ} (hs : s < T) : cis (e.U s) = cis (e'.U s) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = T - s :=
    ⟨(T - s).toNNReal, Real.coe_toNNReal _ (by linarith)⟩
  have hτ0 : 0 < τ := by
    rw [← NNReal.coe_pos, hτ]
    linarith
  have := cis_eq_of_radialInv (W := (e.inward s).W) (W' := (e'.inward s).W) hτ0
    (fun t _ => (N24_5.step_of_generated hg s t).1)
    (fun t _ => (N24_5.step_of_generated hg' s t).1)
    (fun t ht z hz => radialInv_eq hg hg' h s t (by
      have h' : (t : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.2 ht
      linarith) hz)
  rwa [N24_5.inward_W_zero, N24_5.inward_W_zero, N24_5.cis_neg_w, N24_5.cis_neg_w] at this

/-- **`cis U` agrees on the common prefix**, its end included. -/
theorem cis_U_eq_of_le {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {T : ℝ}
    (h : EqOn e.η e'.η (Iic T)) {s : ℝ} (hs : s ≤ T) : cis (e.U s) = cis (e'.U s) := by
  rcases hs.lt_or_eq with hlt | heq
  · exact cis_U_eq_of_lt hg hg' h hlt
  · subst heq
    have hc : Continuous fun u => cis (e.U u) :=
      N21_2.continuous_cis.comp (N24_5.continuous_U_of_generated hg)
    have hc' : Continuous fun u => cis (e'.U u) :=
      N21_2.continuous_cis.comp (N24_5.continuous_U_of_generated hg')
    have h1 : Tendsto (fun u => cis (e.U u)) (𝓝[<] s) (𝓝 (cis (e.U s))) :=
      (hc.tendsto s).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun u => cis (e'.U u)) (𝓝[<] s) (𝓝 (cis (e'.U s))) :=
      (hc'.tendsto s).mono_left nhdsWithin_le_nhds
    have hev : (fun u => cis (e.U u)) =ᶠ[𝓝[<] s] fun u => cis (e'.U u) :=
      eventually_nhdsWithin_of_forall fun u hu => cis_U_eq_of_lt hg hg' h hu
    exact tendsto_nhds_unique (h1.congr' hev) h2

/-- **The driver agrees on the common prefix** for normalized rays, when the prefix reaches the
normalization time `0`. -/
theorem U_eq_of_prefix {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (hn : e.normalized) (hn' : e'.normalized) {T : ℝ} (hT : 0 ≤ T) (h : EqOn e.η e'.η (Iic T)) :
    EqOn e.U e'.U (Iic T) := by
  have hU := N24_5.continuous_U_of_generated hg
  have hU' := N24_5.continuous_U_of_generated hg'
  have hf : Continuous fun u => e.U (min u T) := hU.comp (continuous_id.min continuous_const)
  have hf' : Continuous fun u => e'.U (min u T) := hU'.comp (continuous_id.min continuous_const)
  have hc : ∀ u, cis (e.U (min u T)) = cis (e'.U (min u T)) := fun u =>
    cis_U_eq_of_le hg hg' h (min_le_right u T)
  have h0 : e.U (min 0 T) = e'.U (min 0 T) := by
    rw [min_eq_left hT]
    have e0 : e.U 0 = fracTurn (e.U 0) := hn
    have e0' : e'.U 0 = fracTurn (e'.U 0) := hn'
    rw [e0, e0']
    exact N24_5Scale.fracTurn_congr (cis_U_eq_of_le hg hg' h hT)
  have hfg := N24_5.eq_of_cis_comp hf hf' hc h0
  intro u hu
  have := congrFun hfg u
  simp only [min_eq_left (show u ≤ T from hu)] at this
  exact this

/-- **The tip angle of the lifted opening at a stop `s ≥ 0` is a function of the path up to `s`.** -/
theorem lifted_w_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (hn : e.normalized) (hn' : e'.normalized) {s : ℝ} (hs : 0 ≤ s) (h : EqOn e.η e'.η (Iic s))
    (ρ : ℝ) : (e.lifted ρ s).w = (e'.lifted ρ s).w := by
  show -e.U s = -e'.U s
  rw [U_eq_of_prefix hg hg' hn hn' hs h (mem_Iic.2 le_rfl)]

/-- The opening map's pole factor `cis (lifted w)` needs only `cis U`, at any stop. -/
theorem cis_lifted_w_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated) {s : ℝ}
    (h : EqOn e.η e'.η (Iic s)) (ρ : ℝ) : cis (e.lifted ρ s).w = cis (e'.lifted ρ s).w := by
  show cis (-e.U s) = cis (-e'.U s)
  have hc := cis_U_eq_of_le hg hg' h (le_refl s)
  unfold cis at hc ⊢
  rw [Complex.ofReal_neg, Complex.ofReal_neg, neg_mul, neg_mul, Complex.exp_neg, Complex.exp_neg, hc]

end TipRead

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1ForceUnique =====
section

/-! Node 27.1 (board draft, igc-c2): **the force transport is unique while the separator stays
interior.**

Lib `N21_3.hasDerivAt_force_of_interior` derives `V' = cot (X/2)` for admissible rays wherever
`X ∈ (0, 2π)`, with `X = V − U`. For two admissible rays with the same driver `U` on `[a, b]`, both
separators interior there and equal `V a`, the difference `D = V' − V` has derivative
`cot (X'/2) − cot (X/2)`. That derivative has the sign opposite to `D`, because `cot` is strictly
decreasing on `(0, π)` (`cot_half_anti`). So `D ≡ 0` (`V_eq_of_interior`). No Lipschitz bound is
needed: this is a one-sided comparison argument.

With `TipRead.U_eq_of_prefix` this gives the interior case of the (G2-class) force transport:
`X` at the end of an interior interval is a function of the path up to it and of `X` at its start
(`X_eq_of_prefix_interior`). The remaining (1b) residue is the boundary case `X ∈ {0, 2π}`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ForceUnique

/-- `cot (·/2)` is strictly decreasing on `(0, 2π)`. -/
theorem cot_half_anti {x y : ℝ} (hx : x ∈ Ioo 0 fullTurn) (hy : y ∈ Ioo 0 fullTurn) (hxy : x < y) :
    Real.cot (y / 2) < Real.cot (x / 2) := by
  have hx1 : 0 < x / 2 := by linarith [hx.1]
  have hy2 : y / 2 < Real.pi := by
    have h := hy.2
    unfold fullTurn at h
    linarith
  have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi hx1 (by linarith)
  have hsy : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hy2
  have hsd : 0 < Real.sin (y / 2 - x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsy hsx]
  rw [Real.sin_sub] at hsd
  nlinarith

/-- **One-sided comparison.** -/
theorem V_le_of_interior {e e' : PlaneRay} (he : e.admissible) (he' : e'.admissible) {a b : ℝ}
    (hU : EqOn e.U e'.U (Icc a b)) (hX : ∀ t ∈ Icc a b, e.X t ∈ Ioo 0 fullTurn)
    (hX' : ∀ t ∈ Icc a b, e'.X t ∈ Ioo 0 fullTurn) (h0 : e'.V a ≤ e.V a) :
    ∀ t ∈ Icc a b, e'.V t ≤ e.V t := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun u => e'.V u - e.V u)
      (Real.cot (e'.X t / 2) - Real.cot (e.X t / 2)) t := fun t ht =>
    (N21_3.hasDerivAt_force_of_interior he' (hX' t ht)).sub
      (N21_3.hasDerivAt_force_of_interior he (hX t ht))
  have hcont : ContinuousOn (fun u => e'.V u - e.V u) (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  intro t ht
  by_contra hlt
  push_neg at hlt
  have hDt : 0 < e'.V t - e.V t := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc a t ∩ (fun u => e'.V u - e.V u) ⁻¹' Iic 0 := ⟨_, rfl⟩
  have hSsub : S ⊆ Icc a t := by
    rw [hS]
    exact inter_subset_left
  have haS : a ∈ S := by
    rw [hS]
    refine ⟨⟨le_rfl, ht.1⟩, ?_⟩
    show e'.V a - e.V a ≤ 0
    linarith
  have hSc : IsClosed S := by
    rw [hS]
    exact (hcont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hbdd : BddAbove S := bddAbove_Icc.mono hSsub
  have hsS : sSup S ∈ S := hSc.csSup_mem ⟨a, haS⟩ hbdd
  have has : a ≤ sSup S := (hSsub hsS).1
  have hst : sSup S ≤ t := (hSsub hsS).2
  have hS2 : S ⊆ (fun u => e'.V u - e.V u) ⁻¹' Iic 0 := by
    rw [hS]
    exact inter_subset_right
  have hDs : e'.V (sSup S) - e.V (sSup S) ≤ 0 := hS2 hsS
  have hpos : ∀ u ∈ Ioc (sSup S) t, 0 < e'.V u - e.V u := by
    intro u hu
    by_contra hle
    push_neg at hle
    have huS : u ∈ S := by
      rw [hS]
      exact ⟨⟨le_trans has hu.1.le, hu.2⟩, hle⟩
    have := le_csSup hbdd huS
    linarith [hu.1]
  have hsab : Icc (sSup S) t ⊆ Icc a b := Icc_subset_Icc has ht.2
  have hanti : AntitoneOn (fun u => e'.V u - e.V u) (Icc (sSup S) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (sSup S) t) (hcont.mono hsab)
    · intro u hu
      rw [interior_Icc] at hu
      exact (hd u (hsab (Ioo_subset_Icc_self hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu' := hsab (Ioo_subset_Icc_self hu)
      rw [(hd u hu').deriv]
      have hDu := hpos u ⟨hu.1, hu.2.le⟩
      have hXlt : e.X u < e'.X u := by
        have hV : e'.V u - e.V u = e'.X u - e.X u := by
          unfold PlaneRay.V
          rw [hU hu']
          ring
        linarith
      have := cot_half_anti (hX u hu') (hX' u hu') hXlt
      linarith
  have h2 : e'.V t - e.V t ≤ e'.V (sSup S) - e.V (sSup S) := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  linarith

/-- **The force point is unique while both separators are interior.** -/
theorem V_eq_of_interior {e e' : PlaneRay} (he : e.admissible) (he' : e'.admissible) {a b : ℝ}
    (hU : EqOn e.U e'.U (Icc a b)) (hX : ∀ t ∈ Icc a b, e.X t ∈ Ioo 0 fullTurn)
    (hX' : ∀ t ∈ Icc a b, e'.X t ∈ Ioo 0 fullTurn) (h0 : e.V a = e'.V a) :
    EqOn e.V e'.V (Icc a b) := fun t ht =>
  le_antisymm (V_le_of_interior he' he (fun u hu => (hU hu).symm) hX' hX h0.le t ht)
    (V_le_of_interior he he' hU hX hX' h0.ge t ht)

/-- **Interior force transport from the prefix.** For admissible normalized generated rays with
the same path up to `T ≥ 0`, separators interior on `[a, T]` (`0 ≤ a`) and equal separators at
`a`, the separators agree on `[a, T]`. -/
theorem X_eq_of_prefix_interior {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e.admissible) (he' : e'.admissible) {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T)
    (h : EqOn e.η e'.η (Iic T)) (hX : ∀ t ∈ Icc a T, e.X t ∈ Ioo 0 fullTurn)
    (hX' : ∀ t ∈ Icc a T, e'.X t ∈ Ioo 0 fullTurn) (h0 : e.X a = e'.X a) :
    EqOn e.X e'.X (Icc a T) := by
  have hT : 0 ≤ T := le_trans ha haT
  have hUe := TipRead.U_eq_of_prefix hg hg' he.1 he'.1 hT h
  have hU : EqOn e.U e'.U (Icc a T) := fun u hu => hUe (mem_Iic.2 hu.2)
  have hV0 : e.V a = e'.V a := by
    unfold PlaneRay.V
    rw [hU ⟨le_rfl, haT⟩, h0]
  have hV := V_eq_of_interior he he' hU hX hX' hV0
  intro u hu
  have h1 := hV hu
  unfold PlaneRay.V at h1
  rw [hU hu] at h1
  linarith

end ForceUnique

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1ForceUniqueAE =====
section

/-! Node 27.1 (board draft, igc-c2): **the force transport is unique in integral form, boundary
touches included.**

The laws give the force point in integral form, `V (s+t) − V s = cotInt (X (s+·)) t`, with the
separator interior for a.e. time (`noCollisionTime`). Lib `N22_1.absolute_force` proves this a.s.
for absolute exit laws with `ρ ≠ 0`, and `N22_1.force_of_rational_horizons` extends it. Two
continuous force processes with the same driver and these integral forms cannot separate. Where
`D = V' − V > 0`, the separators satisfy `X' > X`, so the integrand `cot (X'/2) − cot (X/2)` is
negative a.e. Hence `D` cannot increase past `0` (`V_le_of_integral`, `V_eq_of_integral`). This
holds at times when `X ∈ {0, 2π}` as well, since only a.e. interiority is used.

Together with `TipRead.U_eq_of_prefix`: for two rays with the same path up to `s + T` (`s ≥ 0`),
both in integral form on `[s, s+T]` and with equal separators at `s`, the separators agree on
`[s, s + T]` (`X_eq_of_prefix_integral`). This is the pathwise uniqueness behind a Borel force
transport Ξ (via Lib `N22_1.recovers_of_decoded_conull_fiber_unique`). The remaining (1b) input
is the a.s. integral form under the laws used by the chain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ForceUniqueAE

/-- The force integrand of a ray from time `s`, in real time. -/
def cotX (e : PlaneRay) (s u : ℝ) : ℝ := Real.cot (e.X (s + (u.toNNReal : ℝ)) / 2)

theorem V_sub_eq {e : PlaneRay} {s : ℝ} {T : ℝ≥0}
    (hF : ∀ t : ℝ≥0, t ≤ T → e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t)
    {r : ℝ} (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    e.V (s + r) - e.V s = ∫ u in (0 : ℝ)..r, cotX e s u := by
  have hh := hF r.toNNReal (Real.toNNReal_le_iff_le_coe.2 hrT)
  have he : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr0
  unfold cotInt at hh
  rw [he] at hh
  exact hh

theorem intervalIntegrable_cotX {e : PlaneRay} {s : ℝ} {T : ℝ≥0} (hXc : Continuous e.X)
    (hn : noCollisionTime (fun t => e.X (s + t)) T) :
    IntervalIntegrable (cotX e s) volume 0 T := by
  have hXc0 : Continuous (fun u : ℝ≥0 => e.X (s + u)) :=
    hXc.comp (continuous_const.add NNReal.continuous_coe)
  exact GapContraction.intervalIntegrable_cot hXc0 hn

theorem mem_uIcc_T {T : ℝ≥0} {x : ℝ} (h0 : 0 ≤ x) (hT : x ≤ T) : x ∈ uIcc (0 : ℝ) T := by
  rw [uIcc_of_le (NNReal.coe_nonneg T)]
  exact ⟨h0, hT⟩

/-- **One-sided comparison in integral form.** -/
theorem V_le_of_integral {e e' : PlaneRay} {s : ℝ} {T : ℝ≥0}
    (hXc : Continuous e.X) (hXc' : Continuous e'.X) (hVc : Continuous e.V) (hVc' : Continuous e'.V)
    (hU : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.U (s + r) = e'.U (s + r))
    (hn : noCollisionTime (fun t => e.X (s + t)) T)
    (hn' : noCollisionTime (fun t => e'.X (s + t)) T)
    (hF : ∀ t : ℝ≥0, t ≤ T → e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t)
    (hF' : ∀ t : ℝ≥0, t ≤ T → e'.V (s + t) - e'.V s = cotInt (fun u => e'.X (s + u)) t)
    (h0 : e'.V s ≤ e.V s) : ∀ r : ℝ, 0 ≤ r → r ≤ T → e'.V (s + r) ≤ e.V (s + r) := by
  have hi := intervalIntegrable_cotX hXc hn
  have hi' := intervalIntegrable_cotX hXc' hn'
  have hDc : Continuous fun u : ℝ => e'.V (s + u) - e.V (s + u) :=
    (hVc'.comp (continuous_const.add continuous_id)).sub
      (hVc.comp (continuous_const.add continuous_id))
  intro r hr0 hrT
  by_contra hlt
  push_neg at hlt
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Icc 0 r ∩ (fun u => e'.V (s + u) - e.V (s + u)) ⁻¹' Iic 0 :=
    ⟨_, rfl⟩
  have hSsub : S ⊆ Icc 0 r := by
    rw [hS]
    exact inter_subset_left
  have h0S : (0 : ℝ) ∈ S := by
    rw [hS]
    refine ⟨⟨le_rfl, hr0⟩, ?_⟩
    show e'.V (s + 0) - e.V (s + 0) ≤ 0
    rw [add_zero]
    linarith
  have hSc : IsClosed S := by
    rw [hS]
    exact isClosed_Icc.inter (isClosed_Iic.preimage hDc)
  have hbdd : BddAbove S := bddAbove_Icc.mono hSsub
  have hsS : sSup S ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hbdd
  have h0s : 0 ≤ sSup S := (hSsub hsS).1
  have hsr : sSup S ≤ r := (hSsub hsS).2
  have hS2 : S ⊆ (fun u => e'.V (s + u) - e.V (s + u)) ⁻¹' Iic 0 := by
    rw [hS]
    exact inter_subset_right
  have hDs : e'.V (s + sSup S) - e.V (s + sSup S) ≤ 0 := hS2 hsS
  have hpos : ∀ u ∈ Ioc (sSup S) r, 0 < e'.V (s + u) - e.V (s + u) := by
    intro u hu
    by_contra hle
    push_neg at hle
    have huS : u ∈ S := by
      rw [hS]
      exact ⟨⟨le_trans h0s hu.1.le, hu.2⟩, hle⟩
    have := le_csSup hbdd huS
    linarith [hu.1]
  -- the increment of `D` over `[sSup S, r]` is an integral of a nonpositive function
  have hsT : (sSup S : ℝ) ≤ T := le_trans hsr hrT
  have hsub : Ioc (sSup S) r ⊆ Icc 0 (T : ℝ) := fun u hu =>
    ⟨le_trans h0s hu.1.le, le_trans hu.2 hrT⟩
  have hI1 : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume 0 T →
      (∫ u in (0 : ℝ)..r, g u) - (∫ u in (0 : ℝ)..sSup S, g u) = ∫ u in sSup S..r, g u :=
    fun hg => intervalIntegral.integral_interval_sub_left
      (hg.mono_set (uIcc_subset_uIcc (mem_uIcc_T le_rfl (NNReal.coe_nonneg T)) (mem_uIcc_T hr0 hrT)))
      (hg.mono_set (uIcc_subset_uIcc (mem_uIcc_T le_rfl (NNReal.coe_nonneg T)) (mem_uIcc_T h0s hsT)))
  have hsub2 : uIcc (sSup S) r ⊆ uIcc (0 : ℝ) T :=
    uIcc_subset_uIcc (mem_uIcc_T h0s hsT) (mem_uIcc_T hr0 hrT)
  have hincr : (e'.V (s + r) - e.V (s + r)) - (e'.V (s + sSup S) - e.V (s + sSup S)) =
      ∫ u in sSup S..r, (cotX e' s u - cotX e s u) := by
    have a1 := V_sub_eq hF hr0 hrT
    have a2 := V_sub_eq hF' hr0 hrT
    have a3 := V_sub_eq hF h0s hsT
    have a4 := V_sub_eq hF' h0s hsT
    rw [intervalIntegral.integral_sub (hi'.mono_set hsub2) (hi.mono_set hsub2), ← hI1 hi, ← hI1 hi']
    linarith
  have hnonpos : ∫ u in sSup S..r, (cotX e' s u - cotX e s u) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hsr]
    apply integral_nonpos_of_ae
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hn.1
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub hn'.1
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioc] with u hu hu' hmem
    have hu0 : 0 ≤ u := le_trans h0s hmem.1.le
    have he : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu0
    have hX1 : e.X (s + u) ∈ Ioo 0 fullTurn := by
      have h : e.X (s + (u.toNNReal : ℝ)) ∈ Ioo 0 (2 * Real.pi) := hu
      rw [he] at h
      exact h
    have hX2 : e'.X (s + u) ∈ Ioo 0 fullTurn := by
      have h : e'.X (s + (u.toNNReal : ℝ)) ∈ Ioo 0 (2 * Real.pi) := hu'
      rw [he] at h
      exact h
    have hDu := hpos u hmem
    have hXlt : e.X (s + u) < e'.X (s + u) := by
      have hV : e'.V (s + u) - e.V (s + u) = e'.X (s + u) - e.X (s + u) := by
        unfold PlaneRay.V
        rw [hU u hu0 (le_trans hmem.2 hrT)]
        ring
      linarith
    have hc := ForceUnique.cot_half_anti hX1 hX2 hXlt
    show cotX e' s u - cotX e s u ≤ (0 : ℝ → ℝ) u
    unfold cotX
    rw [he]
    simp only [Pi.zero_apply]
    linarith
  have hDr : 0 < e'.V (s + r) - e.V (s + r) := by linarith
  linarith

/-- **The force point is unique in integral form.** -/
theorem V_eq_of_integral {e e' : PlaneRay} {s : ℝ} {T : ℝ≥0}
    (hXc : Continuous e.X) (hXc' : Continuous e'.X) (hVc : Continuous e.V) (hVc' : Continuous e'.V)
    (hU : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.U (s + r) = e'.U (s + r))
    (hn : noCollisionTime (fun t => e.X (s + t)) T)
    (hn' : noCollisionTime (fun t => e'.X (s + t)) T)
    (hF : ∀ t : ℝ≥0, t ≤ T → e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t)
    (hF' : ∀ t : ℝ≥0, t ≤ T → e'.V (s + t) - e'.V s = cotInt (fun u => e'.X (s + u)) t)
    (h0 : e.V s = e'.V s) : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.V (s + r) = e'.V (s + r) := fun r h1 h2 =>
  le_antisymm
    (V_le_of_integral hXc' hXc hVc' hVc (fun u a b => (hU u a b).symm) hn' hn hF' hF h0.le r h1 h2)
    (V_le_of_integral hXc hXc' hVc hVc' hU hn hn' hF hF' h0.ge r h1 h2)

/-- **Force transport from the prefix, in integral form.** For normalized generated rays with the
same path up to `s + T` (`s ≥ 0`), both in integral form on `[s, s + T]`, with equal separators at
`s`: the separators agree on `[s, s + T]`. -/
theorem X_eq_of_prefix_integral {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (hn0 : e.normalized) (hn0' : e'.normalized) {s : ℝ} {T : ℝ≥0} (hs : 0 ≤ s)
    (h : EqOn e.η e'.η (Iic (s + T)))
    (hXc : Continuous e.X) (hXc' : Continuous e'.X) (hVc : Continuous e.V) (hVc' : Continuous e'.V)
    (hn : noCollisionTime (fun t => e.X (s + t)) T)
    (hn' : noCollisionTime (fun t => e'.X (s + t)) T)
    (hF : ∀ t : ℝ≥0, t ≤ T → e.V (s + t) - e.V s = cotInt (fun u => e.X (s + u)) t)
    (hF' : ∀ t : ℝ≥0, t ≤ T → e'.V (s + t) - e'.V s = cotInt (fun u => e'.X (s + u)) t)
    (h0 : e.X s = e'.X s) : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.X (s + r) = e'.X (s + r) := by
  have hT : 0 ≤ s + T := add_nonneg hs (NNReal.coe_nonneg T)
  have hUe := TipRead.U_eq_of_prefix hg hg' hn0 hn0' hT h
  have hU : ∀ r : ℝ, 0 ≤ r → r ≤ T → e.U (s + r) = e'.U (s + r) := fun r _ h2 =>
    hUe (mem_Iic.2 (by linarith))
  have hU0 : e.U s = e'.U s := hUe (mem_Iic.2 (by linarith [NNReal.coe_nonneg T]))
  have hV0 : e.V s = e'.V s := by
    unfold PlaneRay.V
    rw [hU0, h0]
  have hV := V_eq_of_integral hXc hXc' hVc hVc' hU hn hn' hF hF' hV0
  intro r h1 h2
  have hr := hV r h1 h2
  unfold PlaneRay.V at hr
  rw [hU r h1 h2] at hr
  linarith

end ForceUniqueAE

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1Harness =====
section

/-! Node 27.1, statement-match harness for ROOT-PATCH.md (board probe; not for installation).
The premise lambdas of the root patch have exactly the types `H22`…`H26` built from the frozen
originals, and `Goal k` is the verbatim text of the frozen `n27_1` conclusion. The standalone
probe `probes/H_N27_1.lean` checks that verbatim text against `IGBlueprint.S27Arrival.n27_1`. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

example : H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
example : H23 := fun p hp hq => IGBlueprint.n23_1 p hp hq
example : H24 := fun c k m hk hc hm => IGBlueprint.n24_3 c k m hk hc hm
example : H25 := fun k hk => IGBlueprint.n25_6 k hk
example : H26 := fun k hk U m hu => IGBlueprint.n26_1 k hk U m hu
example (k : ℝ) : Goal k =
    ((∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧ ShrinkingTrials k) := rfl

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1OpeningWord =====
section

/-! Node 27.1 (board draft, igc-c2): the opening word of a single-mark circle word is ready.

The real boundary of the opening chart is read off in closed form: with `α = arg z`,
`o.inv (cis (o.a.w + y)) = ‖z‖ · sin (y/2) / sin (α + y/2)` (`inv_cis`). The pivot is
`2π − 2α` (`pivot_eq`). So a mark of gap `t ∈ [0, 2π]` lands at a location `≥ 0` when
`t < pivot` and `≤ 0` when `pivot < t` (`location_nonneg`, `location_nonpos`): this is
exactly the side the word puts it on. For circle words with at most one entry, all of whose
weights exceed `−2`, the opening word is therefore ready (`word_ready`). The lifted words
`e.lifted ρ s` qualify when `−2 < ρ` (`word_ready_lifted`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace OpeningWord

theorem star_exp_mul_I (t : ℝ) :
    star (Complex.exp (t * Complex.I)) = (Complex.exp (t * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_neg]

theorem ofReal_sin_eq (t : ℝ) :
    (Real.sin t : ℂ) = (Complex.exp (-(t : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)) *
      Complex.I / 2 := by
  rw [Complex.ofReal_sin, eq_div_iff two_ne_zero, mul_comm, Complex.two_sin]

theorem arg_mem {z : ℂ} (hz : 0 < z.im) : Complex.arg z ∈ Ioo 0 π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le) fun h => ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩
  have := (Complex.arg_eq_zero_iff.1 h.symm).2
  linarith

/-- The algebra behind `inv_cis`, in free variables. -/
theorem inv_formula (cw r c u : ℂ) (hcw : cw ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0) :
    (cw * (u * u) * (r * c⁻¹) - cw * (r * c⁻¹) / (r * c) * (r * c)) /
        (cw * (u * u) - cw * (r * c⁻¹) / (r * c)) =
      r * ((u⁻¹ - u) * Complex.I / 2) / (((c * u)⁻¹ - c * u) * Complex.I / 2) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hD1 : cw * (u * u) - cw * (r * c⁻¹) / (r * c) =
      cw * c⁻¹ * c⁻¹ * (c * u * (c * u) - 1) := by
    field_simp
    try ring
  have hD2 : ((c * u)⁻¹ - c * u) * Complex.I / 2 =
      (c * u)⁻¹ * Complex.I / 2 * (1 - c * u * (c * u)) := by
    field_simp
    try ring
  by_cases hd : c * u * (c * u) = 1
  · rw [hD1, hD2, hd, sub_self, mul_zero, mul_zero, div_zero, div_zero]
  · have hk1 : cw * c⁻¹ * c⁻¹ ≠ 0 := by simp [hcw, hc]
    have hk2 : (c * u)⁻¹ * Complex.I / 2 ≠ 0 := by simp [hc, hu, hI]
    have h1 : c * u * (c * u) - 1 ≠ 0 := sub_ne_zero.2 hd
    have h2 : 1 - c * u * (c * u) ≠ 0 := sub_ne_zero.2 (Ne.symm hd)
    have hden1 : cw * (u * u) - cw * (r * c⁻¹) / (r * c) ≠ 0 := by
      rw [hD1]; exact mul_ne_zero hk1 h1
    have hden2 : ((c * u)⁻¹ - c * u) * Complex.I / 2 ≠ 0 := by
      rw [hD2]; exact mul_ne_zero hk2 h2
    rw [div_eq_div_iff hden1 hden2]
    field_simp
    try ring

/-- **The opening chart's inverse on the unit circle, in closed form.** -/
theorem inv_cis (o : Opening) (hz : 0 < o.z.im) (y : ℝ) :
    o.inv (cis (o.a.w + y)) =
      ((‖o.z‖ * Real.sin (y / 2) / Real.sin (Complex.arg o.z + y / 2) : ℝ) : ℂ) := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (‖o.z‖ : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = Complex.exp ((Complex.arg o.z : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = Complex.exp (((y / 2 : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨cw, hcw⟩ : ∃ cw : ℂ, cw = cis o.a.w := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by rw [hr]; exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  have hc0 : c ≠ 0 := by rw [hc]; exact Complex.exp_ne_zero _
  have hu0 : u ≠ 0 := by rw [hu]; exact Complex.exp_ne_zero _
  have hcw0 : cw ≠ 0 := by rw [hcw]; exact Complex.exp_ne_zero _
  have hzrc : o.z = r * c := by rw [hr, hc]; exact (Complex.norm_mul_exp_arg_mul_I o.z).symm
  have hsz : star o.z = r * c⁻¹ := by
    rw [hr, hc]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I o.z]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_exp_mul_I]
  have hv : cis (o.a.w + y) = cw * (u * u) := by
    rw [hcw, hu]
    unfold cis
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hP : o.poleImage = cw * (r * c⁻¹) / (r * c) := by
    show cis o.a.w * star o.z / o.z = _
    rw [hsz, ← hcw]
    exact congrArg (fun t => cw * (r * c⁻¹) / t) hzrc
  have hPz : o.poleImage * o.z = cw * (r * c⁻¹) / (r * c) * (r * c) := by
    rw [hP]
    exact congrArg (fun t => cw * (r * c⁻¹) / (r * c) * t) hzrc
  have hs1 : ((Real.sin (y / 2) : ℝ) : ℂ) = (u⁻¹ - u) * Complex.I / 2 := by
    rw [ofReal_sin_eq, hu, ← Complex.exp_neg, neg_mul]
  have hs2 : ((Real.sin (Complex.arg o.z + y / 2) : ℝ) : ℂ) =
      ((c * u)⁻¹ - c * u) * Complex.I / 2 := by
    have e1 : ((Complex.arg o.z + y / 2 : ℝ) : ℂ) * Complex.I =
        (Complex.arg o.z : ℂ) * Complex.I + ((y / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ofReal_sin_eq, neg_mul, e1, neg_add, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
      Complex.exp_neg, ← hc, ← hu, mul_inv]
  show (cis (o.a.w + y) * star o.z - o.poleImage * o.z) / (cis (o.a.w + y) - o.poleImage) = _
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← hr, hs1, hs2, hPz, hv, hsz, hP]
  exact inv_formula cw r c u hcw0 hr0 hc0 hu0

/-- `cis` sees the gap modulo full turns. -/
theorem cis_v (a : CircleWord) (i : a.Idx) : cis (a.v i) = cis (a.w + a.gap i) := by
  unfold cis
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(a.turns i), ?_⟩
  simp only [CircleWord.gap, CircleWord.offset]
  push_cast
  ring

theorem location_eq (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx) :
    o.location i = ‖o.z‖ * Real.sin (o.a.gap i / 2) /
      Real.sin (Complex.arg o.z + o.a.gap i / 2) := by
  show (o.inv (cis (o.a.v i))).re = _
  rw [cis_v, inv_cis o hz, Complex.ofReal_re]

/-- The pole image in polar form. -/
theorem poleImage_eq (o : Opening) (hz : 0 < o.z.im) :
    o.poleImage = cis o.a.w * ((Complex.exp ((Complex.arg o.z : ℂ) * Complex.I))⁻¹ *
      (Complex.exp ((Complex.arg o.z : ℂ) * Complex.I))⁻¹) := by
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (‖o.z‖ : ℂ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = Complex.exp ((Complex.arg o.z : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨cw, hcw⟩ : ∃ cw : ℂ, cw = cis o.a.w := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := by rw [hr]; exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  have hc0 : c ≠ 0 := by rw [hc]; exact Complex.exp_ne_zero _
  have hzrc : o.z = r * c := by rw [hr, hc]; exact (Complex.norm_mul_exp_arg_mul_I o.z).symm
  have hsz : star o.z = r * c⁻¹ := by
    rw [hr, hc]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I o.z]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_exp_mul_I]
  show cis o.a.w * star o.z / o.z = _
  rw [← hc, ← hcw, hsz, hzrc]
  field_simp
  try ring

/-- **The pivot is `2π − 2 arg z`.** -/
theorem pivot_eq (o : Opening) (hz : 0 < o.z.im) : o.pivot = 2 * π - 2 * Complex.arg o.z := by
  have hα := arg_mem hz
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  set y₀ := 2 * π - 2 * Complex.arg o.z with hy₀
  have hmem : y₀ ∈ Ioo 0 fullTurn := by
    unfold fullTurn
    constructor <;> linarith [hα.1, hα.2]
  have hcis : cis (o.a.w + y₀) = o.poleImage := by
    rw [poleImage_eq o hz]
    unfold cis
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    rw [hy₀]
    push_cast
    ring
  have hspec : o.pivot ∈ Ioo 0 fullTurn ∧ cis (o.a.w + o.pivot) = o.poleImage :=
    Classical.epsilon_spec (p := fun y => y ∈ Ioo 0 fullTurn ∧ cis (o.a.w + y) = o.poleImage)
      ⟨y₀, hmem, hcis⟩
  have heq : cis (o.a.w + o.pivot) = cis (o.a.w + y₀) := hspec.2.trans hcis.symm
  unfold cis at heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
  have h3 : (((o.pivot - y₀ - n * (2 * π) : ℝ)) : ℂ) * Complex.I = 0 := by
    push_cast at hn ⊢
    linear_combination hn
  have h4 : o.pivot - y₀ - n * (2 * π) = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact_mod_cast h
    · exact absurd h Complex.I_ne_zero
  have hp := hspec.1
  unfold fullTurn at hp hmem
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hn1 : (n : ℝ) < 1 := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h h2π
    linarith [hp.1, hp.2, hmem.1, hmem.2]
  have hn2 : (-1 : ℝ) < n := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_right h h2π
    linarith [hp.1, hp.2, hmem.1, hmem.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn1
    have h2 : -1 < n := by exact_mod_cast hn2
    omega
  rw [hn0, Int.cast_zero, zero_mul, sub_zero, sub_eq_zero] at h4
  exact h4

theorem location_nonneg (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hg : o.a.gap i ∈ Icc 0 (2 * π)) (hlt : o.a.gap i < o.pivot) : 0 ≤ o.location i := by
  rw [location_eq o hz]
  rw [pivot_eq o hz] at hlt
  have hα := arg_mem hz
  have hs : 0 ≤ Real.sin (o.a.gap i / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hg.1]) (by linarith [hg.2])
  have hs' : 0 < Real.sin (Complex.arg o.z + o.a.gap i / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1, hα.1]) (by linarith)
  exact div_nonneg (mul_nonneg (norm_nonneg _) hs) hs'.le

theorem location_nonpos (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hg : o.a.gap i ∈ Icc 0 (2 * π)) (hlt : o.pivot < o.a.gap i) : o.location i ≤ 0 := by
  rw [location_eq o hz]
  rw [pivot_eq o hz] at hlt
  have hα := arg_mem hz
  have hs : 0 ≤ Real.sin (o.a.gap i / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hg.1]) (by linarith [hg.2])
  have hs' : Real.sin (Complex.arg o.z + o.a.gap i / 2) < 0 := by
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hg.2, hα.2]) (by linarith)
  exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) hs) hs'.le

theorem mem_left {o : Opening} {m : ℝ × ℝ} (h : m ∈ o.word.left) :
    ∃ j, o.pivot < o.a.gap j ∧ m = (o.location j, o.a.ρ j) := by
  simp only [Opening.word, List.mem_map, List.mem_filter, List.mem_reverse,
    decide_eq_true_eq] at h
  obtain ⟨j, ⟨-, hj⟩, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

theorem mem_right {o : Opening} {m : ℝ × ℝ} (h : m ∈ o.word.right) :
    ∃ j, o.a.gap j < o.pivot ∧ m = (o.location j, o.a.ρ j) := by
  simp only [Opening.word, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
  obtain ⟨j, ⟨-, hj⟩, rfl⟩ := h
  exact ⟨j, hj, rfl⟩

theorem length_left_le (o : Opening) : o.word.left.length ≤ o.a.data.length := by
  simp only [Opening.word, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem length_right_le (o : Opening) : o.word.right.length ≤ o.a.data.length := by
  simp only [Opening.word, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem sum_gt_of_subsingleton {n : ℕ} (hsub : ∀ a b : Fin n, a = b) (S : Finset (Fin n))
    (f : Fin n → ℝ) (hf : ∀ i, -2 < f i) : -2 < ∑ i ∈ S, f i := by
  by_cases hS : S = ∅
  · rw [hS, Finset.sum_empty]; norm_num
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun j _ => hsub j i⟩, Finset.sum_singleton]
    exact hf i

/-- **The opening word of a circle word with at most one entry is ready**, when its weights
exceed `−2`. -/
theorem word_ready (o : Opening) (hz : 0 < o.z.im) (hord : o.a.ordered)
    (hlen : o.a.data.length ≤ 1) (hρ : ∀ j, -2 < o.a.ρ j) : o.word.ready := by
  have hsubL : ∀ a b : Fin o.word.left.length, a = b := fun a b => by
    have := length_left_le o; have := a.isLt; have := b.isLt
    exact Fin.ext (by omega)
  have hsubR : ∀ a b : Fin o.word.right.length, a = b := fun a b => by
    have := length_right_le o; have := a.isLt; have := b.isLt
    exact Fin.ext (by omega)
  have hL : ∀ i, (o.word.left.get i).1 ≤ 0 ∧ -2 < (o.word.left.get i).2 := fun i => by
    obtain ⟨j, hj, hm⟩ := mem_left (List.get_mem o.word.left i)
    rw [hm]
    exact ⟨location_nonpos o hz j (hord.2 j) hj, hρ j⟩
  have hR : ∀ i, 0 ≤ (o.word.right.get i).1 ∧ -2 < (o.word.right.get i).2 := fun i => by
    obtain ⟨j, hj, hm⟩ := mem_right (List.get_mem o.word.right i)
    rw [hm]
    exact ⟨location_nonneg o hz j (hord.2 j) hj, hρ j⟩
  refine ⟨⟨fun a b _ => le_of_eq (congrArg o.word.xL (hsubL b a)), fun i => (hL i).1,
    fun a b _ => le_of_eq (congrArg o.word.xR (hsubR a b)), fun i => (hR i).1⟩, ?_⟩
  unfold InteractingSLE.ForceWord.ThresholdCondition
  push_neg
  exact ⟨sum_gt_of_subsingleton hsubL _ _ fun i => (hL i).2,
    sum_gt_of_subsingleton hsubR _ _ fun i => (hR i).2⟩

theorem lifted_length (e : PlaneRay) (ρ s : ℝ) : (e.lifted ρ s).data.length ≤ 1 := le_refl 1

theorem lifted_ρ (e : PlaneRay) {ρ : ℝ} (hρ : -2 < ρ) (s : ℝ) :
    ∀ j, -2 < (e.lifted ρ s).ρ j := by
  intro j
  obtain ⟨k, hk⟩ := j
  have hk1 : k < 1 := hk
  obtain rfl : k = 0 := by omega
  exact hρ

/-- **The opening word of a lifted word is ready.** -/
theorem word_ready_lifted (o : Opening) (hv : o.valid) (hz : 0 < o.z.im) {e : PlaneRay}
    {ρ s : ℝ} (hρ : -2 < ρ) (ho : o.a = e.lifted ρ s) : o.word.ready := by
  have hord : o.a.ordered := hv.1.1
  obtain ⟨a, z, R, x⟩ := o
  change a = e.lifted ρ s at ho
  subst ho
  exact word_ready _ hz hord (lifted_length e ρ s) (lifted_ρ e hρ s)

/-- A mark strictly inside the circle arc and off the pole has a nonzero location. -/
theorem location_ne_zero (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hg : o.a.gap i ∈ Ioo 0 (2 * π)) (hp : o.a.gap i ≠ o.pivot) : o.location i ≠ 0 := by
  rw [location_eq o hz]
  rw [pivot_eq o hz] at hp
  have hα := arg_mem hz
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact lt_irrefl 0 hz
  have hs : 0 < Real.sin (o.a.gap i / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1]) (by linarith [hg.2])
  have hs' : Real.sin (Complex.arg o.z + o.a.gap i / 2) ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne (show Complex.arg o.z + o.a.gap i / 2 ≠ π from fun h =>
      hp (by linarith)) with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hg.1, hα.1]) hlt).ne' h0
    · have : Real.sin (Complex.arg o.z + o.a.gap i / 2) < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hg.2, hα.2]) (by linarith)
      exact this.ne h0
  exact div_ne_zero (mul_ne_zero (norm_ne_zero_iff.2 hz0) hs.ne') hs'

/-- Word mark locations are opening locations: a flat that avoids every opening location
avoids every mark of the word. -/
theorem word_locations_outside {o : Opening} {l r : ℝ} (h : ∀ j, o.location j ∉ Ioo l r) :
    ∀ x ∈ Ioo l r, x ∉ Set.range o.word.xL ∪ Set.range o.word.xR := by
  intro x hx hmem
  rcases hmem with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨j, -, hm⟩ := mem_left (List.get_mem o.word.left i)
    change (o.word.left.get i).1 ∈ Ioo l r at hx
    rw [hm] at hx
    exact h j hx
  · obtain ⟨j, -, hm⟩ := mem_right (List.get_mem o.word.right i)
    change (o.word.right.get i).1 ∈ Ioo l r at hx
    rw [hm] at hx
    exact h j hx

/-- **The uniform ray-step decoder for lifted openings.** The bare 4.6 opening graph of the
nest decodes every tested law of a valid lifted opening whose single mark lies off the outer
flat. -/
theorem ae_decode_ray_lifted {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening}
    (hv : o.valid) {e : PlaneRay} {ρ s : ℝ} (hρ : -2 < ρ) (ho : o.a = e.lifted ρ s)
    {N : Nest} (hN : N.valid) (hfar : ∀ j, o.location j ∉ Ioo N.outer.l N.outer.r)
    {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k .bare G) :
    ∀ᵐ y ∂J, G y.2 = y.1 := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  exact ae_decode_ray_step' hk h41 hN ht (word_ready_lifted o hv hz hρ ho)
    (word_locations_outside hfar) hG

/-! ### The edge case: the mark at the tip (location `0`) -/

theorem ofFn_eq_singleton (o : Opening) (hlen : o.a.data.length = 1) (i0 : o.a.Idx) :
    (List.ofFn fun i : o.a.Idx => i) = [i0] := by
  have h : (List.ofFn fun i : o.a.Idx => i) = List.replicate 1 i0 := List.eq_replicate_iff.2
    ⟨(by simp [hlen] : (List.ofFn fun i : o.a.Idx => i).length = 1), fun b _ =>
      Fin.ext (by have := b.isLt; have := i0.isLt; omega)⟩
  simpa using h

theorem word_eq (o : Opening) : o.word =
    ⟨((List.ofFn fun i : o.a.Idx => i).reverse.filter fun i => o.pivot < o.a.gap i).map
        (fun i => (o.location i, o.a.ρ i)),
      ((List.ofFn fun i : o.a.Idx => i).filter fun i => o.a.gap i < o.pivot).map
        (fun i => (o.location i, o.a.ρ i))⟩ := rfl

theorem word_of_lt_pivot (o : Opening) (hlen : o.a.data.length = 1) (i0 : o.a.Idx)
    (h : o.a.gap i0 < o.pivot) : o.word = ⟨[], [(o.location i0, o.a.ρ i0)]⟩ := by
  have hl := ofFn_eq_singleton o hlen i0
  have hn : ¬ o.pivot < o.a.gap i0 := not_lt.2 h.le
  rw [word_eq, hl]
  simp [hn, h]

theorem word_of_pivot_lt (o : Opening) (hlen : o.a.data.length = 1) (i0 : o.a.Idx)
    (h : o.pivot < o.a.gap i0) : o.word = ⟨[(o.location i0, o.a.ρ i0)], []⟩ := by
  have hl := ofFn_eq_singleton o hlen i0
  have hn : ¬ o.a.gap i0 < o.pivot := not_lt.2 h.le
  rw [word_eq, hl]
  simp [hn, h]

theorem location_zero_of_gap (o : Opening) (hz : 0 < o.z.im) (i : o.a.Idx)
    (hg : o.a.gap i = 0 ∨ o.a.gap i = 2 * π) : o.location i = 0 := by
  rcases hg with h | h
  · rw [location_eq o hz, h, zero_div, Real.sin_zero, mul_zero, zero_div]
  · rw [location_eq o hz, h, show 2 * π / 2 = π by ring, Real.sin_pi, mul_zero, zero_div]

theorem lifted_ρ_eq (o : Opening) {e : PlaneRay} {ρ s : ℝ} (ho : o.a = e.lifted ρ s) :
    ∀ j, o.a.ρ j = ρ := by
  obtain ⟨a, z, R, x⟩ := o
  change a = e.lifted ρ s at ho
  subst ho
  intro j
  obtain ⟨k, hk⟩ := j
  have hk1 : k < 1 := hk
  obtain rfl : k = 0 := by omega
  rfl

theorem lifted_length_eq (o : Opening) {e : PlaneRay} {ρ s : ℝ} (ho : o.a = e.lifted ρ s) :
    o.a.data.length = 1 := by
  rw [ho]; rfl

/-- **Ray decoder in the edge case `gap = 0`** (force point at the tip, `X(s) = 2π`): the
opening word is the fixed word with one mark `(0, ρ)` on the right, decoded by its own fixed
4.6 opening graph. -/
theorem ae_decode_ray_lifted_right0 {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {o : Opening} (hv : o.valid) {e : PlaneRay} {ρ s : ℝ} (hρ : -2 < ρ)
    (ho : o.a = e.lifted ρ s) (hgap : ∀ j, o.a.gap j = 0) {N : Nest} (hN : N.valid)
    {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k ⟨[], [(0, ρ)]⟩ G) :
    ∀ᵐ y ∂J, G y.2 = y.1 := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hw := word_ready_lifted o hv hz hρ ho
  have hlen := lifted_length_eq o ho
  let i0 : o.a.Idx := ⟨0, by rw [hlen]; exact Nat.one_pos⟩
  have hlt : o.a.gap i0 < o.pivot := by
    rw [hgap i0, pivot_eq o hz]; linarith [(arg_mem hz).2]
  have hword : o.word = ⟨[], [(0, ρ)]⟩ := by
    rw [word_of_lt_pivot o hlen i0 hlt, location_zero_of_gap o hz i0 (Or.inl (hgap i0)),
      lifted_ρ_eq o ho i0]
  have hw0 : (⟨[], [(0, ρ)]⟩ : Word).ready := by rw [← hword]; exact hw
  have hmatch : o.model.matchesOn N k (N4_6.idLaunch ⟨[], [(0, ρ)]⟩) := by
    show (N4_6.idLaunch o.word).matchesOn N k _
    rw [hword]
    exact N4_6.idLaunch_matches N k _
  exact ae_decode_ray_step_word hk h41 hN ht (model_valid hN hw) hw0 hmatch hG

/-- **Ray decoder in the edge case `gap = 2π`** (force point at the tip, `X(s) = 0`): one mark
`(0, ρ)` on the left. -/
theorem ae_decode_ray_lifted_left0 {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k)
    {o : Opening} (hv : o.valid) {e : PlaneRay} {ρ s : ℝ} (hρ : -2 < ρ)
    (ho : o.a = e.lifted ρ s) (hgap : ∀ j, o.a.gap j = 2 * π) {N : Nest} (hN : N.valid)
    {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    {G : Fld N.middle.inside → Curve} (hG : atOpening N k ⟨[(0, ρ)], []⟩ G) :
    ∀ᵐ y ∂J, G y.2 = y.1 := by
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hw := word_ready_lifted o hv hz hρ ho
  have hlen := lifted_length_eq o ho
  let i0 : o.a.Idx := ⟨0, by rw [hlen]; exact Nat.one_pos⟩
  have hlt : o.pivot < o.a.gap i0 := by
    rw [hgap i0, pivot_eq o hz]; linarith [(arg_mem hz).1]
  have hword : o.word = ⟨[(0, ρ)], []⟩ := by
    rw [word_of_pivot_lt o hlen i0 hlt, location_zero_of_gap o hz i0 (Or.inr (hgap i0)),
      lifted_ρ_eq o ho i0]
  have hw0 : (⟨[(0, ρ)], []⟩ : Word).ready := by rw [← hword]; exact hw
  have hmatch : o.model.matchesOn N k (N4_6.idLaunch ⟨[(0, ρ)], []⟩) := by
    show (N4_6.idLaunch o.word).matchesOn N k _
    rw [hword]
    exact N4_6.idLaunch_matches N k _
  exact ae_decode_ray_step_word hk h41 hN ht (model_valid hN hw) hw0 hmatch hG

theorem gap_lifted' (o : Opening) {e : PlaneRay} {ρ s : ℝ} (ho : o.a = e.lifted ρ s)
    (j : o.a.Idx) : o.a.gap j = fullTurn - e.X s := by
  obtain ⟨a, z, R, x⟩ := o
  change a = e.lifted ρ s at ho
  subst ho
  obtain ⟨k, hk⟩ := j
  have hk1 : k < 1 := hk
  obtain rfl : k = 0 := by omega
  change -(e.U s + e.X s) + 2 * π * ((1 : ℤ) : ℝ) - (-e.U s) = _
  unfold fullTurn
  push_cast
  ring

/-- **The force-angle selector** of the three fixed graphs of a nest: `right0` at `X = 2π`,
`left0` at `X = 0`, bare otherwise. -/
def selGraph {N : Nest} (G₀ G₁ G₂ : Fld N.middle.inside → Curve) (X : ℝ)
    (h : Fld N.middle.inside) : Curve :=
  if X = fullTurn then G₁ h else if X = 0 then G₂ h else G₀ h

theorem measurable_selGraph {N : Nest} {G₀ G₁ G₂ : Fld N.middle.inside → Curve}
    (h₀ : Measurable G₀) (h₁ : Measurable G₁) (h₂ : Measurable G₂) :
    Measurable fun p : ℝ × Fld N.middle.inside => selGraph G₀ G₁ G₂ p.1 p.2 := by
  unfold selGraph
  refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (h₁.comp measurable_snd) (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (h₂.comp measurable_snd) (h₀.comp measurable_snd))

/-- **The ray-step decoder for every lifted opening.** With `X = e.X s ∈ [0, 2π]` (from
`geometricTo`), the selected fixed graph decodes every tested ray read a.s. In the generic case
`X ∈ (0, 2π)` the single mark must avoid the outer flat. -/
theorem ae_decode_ray_select {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {o : Opening}
    (hv : o.valid) {e : PlaneRay} {ρ s : ℝ} (hρ : -2 < ρ) (ho : o.a = e.lifted ρ s)
    (hX : e.X s ∈ Icc 0 fullTurn) {N : Nest} (hN : N.valid)
    (hfar : 0 < e.X s → e.X s < fullTurn → ∀ j, o.location j ∉ Ioo N.outer.l N.outer.r)
    {J : Measure (Curve × Fld N.middle.inside)} (ht : o.tested N k J)
    {G₀ G₁ G₂ : Fld N.middle.inside → Curve} (h₀ : atOpening N k .bare G₀)
    (h₁ : atOpening N k ⟨[], [(0, ρ)]⟩ G₁) (h₂ : atOpening N k ⟨[(0, ρ)], []⟩ G₂) :
    ∀ᵐ y ∂J, selGraph G₀ G₁ G₂ (e.X s) y.2 = y.1 := by
  by_cases e1 : e.X s = fullTurn
  · have hg : ∀ j, o.a.gap j = 0 := fun j => by rw [gap_lifted' o ho j, e1, sub_self]
    filter_upwards [ae_decode_ray_lifted_right0 hk h41 hv hρ ho hg hN ht h₁] with y hy
    rw [selGraph, if_pos e1]
    exact hy
  by_cases e2 : e.X s = 0
  · have hg : ∀ j, o.a.gap j = 2 * π := fun j =>
      (gap_lifted' o ho j).trans (by rw [e2]; exact sub_zero _)
    filter_upwards [ae_decode_ray_lifted_left0 hk h41 hv hρ ho hg hN ht h₂] with y hy
    rw [selGraph, if_neg e1, if_pos e2]
    exact hy
  have hlt : 0 < e.X s := lt_of_le_of_ne hX.1 (Ne.symm e2)
  have hgt : e.X s < fullTurn := lt_of_le_of_ne hX.2 e1
  filter_upwards [ae_decode_ray_lifted hk h41 hv hρ ho hN (hfar hlt hgt) ht h₀] with y hy
  rw [selGraph, if_neg e1, if_neg e2]
  exact hy

theorem ready_right0 {ρ : ℝ} (hρ : -2 < ρ) : (⟨[], [(0, ρ)]⟩ : Word).ready :=
  N4_6.ready_one Side.right hρ

theorem ready_left0 {ρ : ℝ} (hρ : -2 < ρ) : (⟨[(0, ρ)], []⟩ : Word).ready :=
  N4_6.ready_one Side.left hρ

/-- **The three fixed ray-step graphs of a nest.** For `−2 < ρ`, the bare word and the two
one-mark words at the tip each have a restriction-level opening graph (`N4_6.exists_atOpening`).
These are the only decoders the lifted ray step needs (`ae_decode_ray_lifted`,
`ae_decode_ray_lifted_right0`, `ae_decode_ray_lifted_left0`). -/
theorem exists_edge_graphs {k : ℝ} (hk : 0 < k) (h41 : N4_6.Launch41 k) {ρ : ℝ} (hρ : -2 < ρ)
    {N : Nest} (hN : N.valid) :
    ∃ G₀ G₁ G₂ : Fld N.middle.inside → Curve, atOpening N k .bare G₀ ∧
      atOpening N k ⟨[], [(0, ρ)]⟩ G₁ ∧ atOpening N k ⟨[(0, ρ)], []⟩ G₂ := by
  obtain ⟨G₀, h₀⟩ := N4_6.exists_atOpening hk h41 N4_6.ready_bare hN
  obtain ⟨G₁, h₁⟩ := N4_6.exists_atOpening hk h41 (ready_right0 hρ) hN
  obtain ⟨G₂, h₂⟩ := N4_6.exists_atOpening hk h41 (ready_left0 hρ) hN
  exact ⟨G₀, G₁, G₂, h₀, h₁, h₂⟩

end OpeningWord

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1PrefixPath =====
section

/-! Node 27.1 (board draft, igc-c2): **the prefix curve at a stop determines the stop time, the
path up to the stop, and the tip angle.** This is the prefix version of Lib `N24_5K`, which treats
the whole path.

* `image_rawPrefix`: initial pieces of the raw prefix (Lib `N22_1.rawPrefix`) are the traces
  `pt '' e.trace (s + log u)`.
* `match_time`: for equal prefix curves, every trace of the first prefix is a trace of the second,
  with matching tips (Lib `N24_5.exists_match` on curves of matching cost `0`).
* `time_eq_of_trace_eq`: equal traces have equal capacity times (Lib
  `N24_5Ray.exp_le_of_reciprocalDisk`, both ways).
* `eq_of_prefixTo`: `e.prefixTo s = e'.prefixTo s'` gives `s = s'` and `η` equal on `Iic s`.
* `lifted_w_eq_of_prefixTo`: with `TipRead`, for normalized rays and `s ≥ 0` the tip angle of the
  lifted opening, `(e.lifted ρ s).w`, is a function of the prefix curve. `cis` of it is such a
  function at every stop.

This is the deterministic uniqueness input for a Borel tip reader from the chain state through
Lib `N22_1.recovers_of_decoded_conull_fiber_unique`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

namespace PrefixPath

theorem rawPrefix_apply {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) (t : I) :
    N22_1.rawPrefix (s, e) t = N22_1.prefixFun e s t := by
  simp [N22_1.rawPrefix, he]

theorem prefixFun_pos (e : PlaneRay) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    N22_1.prefixFun e s t = pt (e.η (s + Real.log t)) := by
  unfold N22_1.prefixFun
  rw [if_neg (not_le.2 ht)]

theorem prefixFun_zero (e : PlaneRay) (s : ℝ) : N22_1.prefixFun e s ((0 : I) : ℝ) = pt 0 := by
  unfold N22_1.prefixFun
  rw [if_pos (show ((0 : I) : ℝ) ≤ 0 by simp)]

/-- **Initial pieces of the raw prefix are traces.** -/
theorem image_rawPrefix {e : PlaneRay} (he : e ∈ N22_1.PrefixRegular) (s : ℝ) {u : I}
    (hu : 0 < (u : ℝ)) :
    N22_1.rawPrefix (s, e) '' Iic u = pt '' e.trace (s + Real.log u) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [rawPrefix_apply he]
    by_cases h0 : (x : ℝ) ≤ 0
    · have hx0 : x = 0 := Subtype.ext (le_antisymm h0 x.2.1)
      rw [hx0, prefixFun_zero]
      exact ⟨0, mem_insert _ _, rfl⟩
    · have hx0 : 0 < (x : ℝ) := lt_of_not_ge h0
      rw [prefixFun_pos e s hx0]
      refine ⟨e.η (s + Real.log x), mem_insert_of_mem _ ⟨_, ?_, rfl⟩, rfl⟩
      show s + Real.log x ≤ s + Real.log u
      have hxu : (x : ℝ) ≤ u := hx
      have := Real.log_le_log hx0 hxu
      linarith
  · rintro ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · refine ⟨0, (show (0 : I) ≤ u from u.2.1), ?_⟩
      rw [rawPrefix_apply he, prefixFun_zero]
    · have hr' : r ≤ s + Real.log u := hr
      have hx0 : 0 < Real.exp (r - s) := Real.exp_pos _
      have hxu : Real.exp (r - s) ≤ u := by
        have h1 : r - s ≤ Real.log u := by linarith
        calc Real.exp (r - s) ≤ Real.exp (Real.log u) := Real.exp_le_exp.2 h1
          _ = u := Real.exp_log hu
      have hx1 : Real.exp (r - s) ≤ 1 := hxu.trans u.2.2
      refine ⟨⟨Real.exp (r - s), ⟨hx0.le, hx1⟩⟩, ?_, ?_⟩
      · show Real.exp (r - s) ≤ (u : ℝ)
        exact hxu
      · rw [rawPrefix_apply he]
        show N22_1.prefixFun e s (Real.exp (r - s)) = pt (e.η r)
        rw [prefixFun_pos e s hx0, Real.log_exp, show s + (r - s) = r by ring]

/-- **Equal traces have equal capacity times.** -/
theorem time_eq_of_trace_eq {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    {r r' : ℝ} (h : e.trace r = e'.trace r') : r = r' := by
  have h1 := (N24_5Scale.inv_spec hg r).1
  have h2 := (N24_5Scale.inv_spec hg' r').1
  rw [← h] at h2
  have hK := N24_5Ray.zero_mem_trace e r
  have a1 := N24_5Ray.exp_le_of_reciprocalDisk hK h1 h2
  have a2 := N24_5Ray.exp_le_of_reciprocalDisk hK h2 h1
  have := Real.exp_injective (le_antisymm a1 a2)
  linarith

/-- **Matching times.** For equal prefix curves, each trace of the first prefix is a trace of the
second, with the same tip. -/
theorem match_time {e e' : PlaneRay} (hg : e.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular) {s s' : ℝ}
    (h : e.prefixTo s = e'.prefixTo s') {r : ℝ} (hr : r ≤ s) :
    ∃ r' ≤ s', e.trace r = e'.trace r' ∧ e'.η r' = e.η r := by
  have hm : matchCost (N22_1.rawPrefix (s, e)) (N22_1.rawPrefix (s', e')) = 0 :=
    N24_5.matchCost_zero_of_eq (by
      show N22_1.prefixRead (s, e) = N22_1.prefixRead (s', e')
      rw [N22_1.prefixRead_eq he, N22_1.prefixRead_eq he', h])
  have hu0 : 0 < Real.exp (r - s) := Real.exp_pos _
  have hu1 : Real.exp (r - s) ≤ 1 := by
    have h1 : r - s ≤ 0 := by linarith
    calc Real.exp (r - s) ≤ Real.exp 0 := Real.exp_le_exp.2 h1
      _ = 1 := Real.exp_zero
  obtain ⟨v, hv, himg⟩ := N24_5.exists_match hm ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩
  have hlogu : s + Real.log (Real.exp (r - s)) = r := by
    rw [Real.log_exp]
    ring
  rw [image_rawPrefix he s (u := ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩) hu0] at himg
  have himg' : pt '' e.trace r = N22_1.rawPrefix (s', e') '' Iic v := by
    have hh : s + Real.log ((⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩ : I) : ℝ) = r := hlogu
    rw [hh] at himg
    exact himg
  -- the matching time is positive
  have hv0 : 0 < (v : ℝ) := by
    refine lt_of_le_of_ne v.2.1 fun h0 => ?_
    have hv0' : v = 0 := Subtype.ext h0.symm
    rw [hv0'] at himg'
    have hz : ∀ x ≤ r, e.η x = 0 := by
      intro x hx
      have hmem : pt (e.η x) ∈ N22_1.rawPrefix (s', e') '' Iic 0 := by
        rw [← himg']
        exact ⟨e.η x, mem_insert_of_mem _ ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy, hye⟩ := hmem
      have hy0 : y = 0 := le_antisymm hy (show (0 : I) ≤ y from y.2.1)
      rw [hy0, rawPrefix_apply he', prefixFun_zero] at hye
      exact (OnePoint.coe_injective hye).symm
    exact N24_5Ray.not_const_eta hg (show r - 1 < r by linarith) fun x hx => by
      rw [hz x hx.2, hz (r - 1) (by linarith)]
  refine ⟨s' + Real.log v, ?_, ?_, ?_⟩
  · have := Real.log_nonpos v.2.1 v.2.2
    linarith
  · rw [image_rawPrefix he' s' hv0] at himg'
    exact OnePoint.coe_injective.image_injective himg'
  · have hPu : N22_1.rawPrefix (s, e) ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩ = pt (e.η r) := by
      rw [rawPrefix_apply he]
      show N22_1.prefixFun e s (Real.exp (r - s)) = _
      rw [prefixFun_pos e s hu0, hlogu]
    have hPv : N22_1.rawPrefix (s', e') v = pt (e'.η (s' + Real.log v)) := by
      rw [rawPrefix_apply he', prefixFun_pos e' s' hv0]
    rw [hPu, hPv] at hv
    exact OnePoint.coe_injective hv

/-- **The prefix curve determines the stop time and the path up to it.** -/
theorem eq_of_prefixTo {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular) {s s' : ℝ}
    (h : e.prefixTo s = e'.prefixTo s') : s = s' ∧ EqOn e.η e'.η (Iic s) := by
  have key : ∀ r ≤ s, r ≤ s' ∧ e'.η r = e.η r := by
    intro r hr
    obtain ⟨r', hr', htr, hη⟩ := match_time hg he he' h hr
    have hrr := time_eq_of_trace_eq hg hg' htr
    rw [← hrr] at hr' hη
    exact ⟨hr', hη⟩
  have key' : ∀ r ≤ s', r ≤ s ∧ e.η r = e'.η r := by
    intro r hr
    obtain ⟨r', hr', htr, hη⟩ := match_time hg' he' he h.symm hr
    have hrr := time_eq_of_trace_eq hg' hg htr
    rw [← hrr] at hr' hη
    exact ⟨hr', hη⟩
  have hss : s = s' := le_antisymm (key s le_rfl).1 (key' s' le_rfl).1
  exact ⟨hss, fun r hr => ((key r hr).2).symm⟩

/-- **The lifted tip angle at a stop `s ≥ 0` is a function of the prefix curve.** -/
theorem lifted_w_eq_of_prefixTo {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular)
    (hn : e.normalized) (hn' : e'.normalized) {s s' : ℝ} (hs : 0 ≤ s)
    (h : e.prefixTo s = e'.prefixTo s') (ρ : ℝ) :
    s = s' ∧ (e.lifted ρ s).w = (e'.lifted ρ s').w := by
  obtain ⟨hss, hη⟩ := eq_of_prefixTo hg hg' he he' h
  subst hss
  exact ⟨rfl, TipRead.lifted_w_eq hg hg' hn hn' hs hη ρ⟩

/-- **`cis` of the lifted tip angle is a function of the prefix curve**, at every stop. -/
theorem cis_lifted_w_eq_of_prefixTo {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular) {s s' : ℝ}
    (h : e.prefixTo s = e'.prefixTo s') (ρ : ℝ) :
    s = s' ∧ cis (e.lifted ρ s).w = cis (e'.lifted ρ s').w := by
  obtain ⟨hss, hη⟩ := eq_of_prefixTo hg hg' he he' h
  subst hss
  exact ⟨rfl, TipRead.cis_lifted_w_eq hg hg' hη ρ⟩

end PrefixPath

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1RayStep =====
section

/-! Node 27.1, the ray-side cap step (board draft).

At a cap stop `τ` of the exit law, InteriorTests (clause 2 of 25.6) tests the continuation from
every admissible cap conditionally on the absolute prefix. With one fixed decoder per cap
(`decoder_eq_of_tested`, the paired graph of the identity launch) and a measurable choice of the
cap from the conditioning data, the decoder recovers the actual continuation almost surely under
the exit law (`ae_decoder_of_conditional`). The joint measurability of the cap reading
`fromExit` is an explicit hypothesis `hφ` (a technical interface, see DESIGN-27.1). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The conditioning data at a cap stop: the stop time and the absolute prefix. -/
def stopData {U : Window} (τ : PlaneRay → ℝ) (y : ExitPair U) : ℝ × PlaneRay :=
  (τ y.1, y.1.absolute (τ y.1))

/-- **Ray-side cap step.** -/
theorem ray_cap_step (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) {τ : PlaneRay → ℝ} (hτ : exitStop V (exitJoint p m V U) τ)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {o : ℝ × PlaneRay → Opening}
    (ho : ∀ x ∈ A, (o x).a = x.2.lifted p.ρ x.1 ∧ (o x).usable N ∧ (o x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.outer.inside)) (points V) ∧
      (o x).word.ready)
    {D : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hD : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => D z.1 z.2)
    (hDmod : ∀ x ∈ A, ∀ᵐ c ∂paired k (o x).word,
      D x ((N4_6.idLaunch (o x).word).localField N k c.2) =
        (N4_6.idLaunch (o x).word).segment N c.1)
    (hφ : Measurable fun z : (ℝ × PlaneRay) × ExitPair U => (o z.1).fromExit N p z.1.1 z.2) :
    ∀ᵐ y ∂exitJoint p m V U, stopData τ y ∈ A →
      D (stopData τ y) ((o (stopData τ y)).fromExit N p (τ y.1) y).2 =
        ((o (stopData τ y)).fromExit N p (τ y.1) y).1 := by
  haveI : IsProbabilityMeasure (exitJoint p m V U) := (exitJoint_spec h22 hp hU hV).1.1
  have hC := hIT.2 U V m hU hV p hp hpk τ hτ
  exact ae_decoder_of_conditional (F := stopData τ) (G := id)
    (φ := fun x y => (o x).fromExit N p x.1 y) (D := D) hC hA hφ hD
    fun x ν hR hx => decoder_eq_of_tested hk hN (ho x hx).2.2.2.2
      (hR (o x) N (ho x hx).1 (ho x hx).2.1 (ho x hx).2.2.1 (ho x hx).2.2.2.1)
      (hD.comp (measurable_const.prodMk measurable_id)) (hDmod x hx)

/-- **Ray-side cap step, a.e.-measurable reading.** As `ray_cap_step`, with the cap reading only
a.e.-measurable for the joint law of (stop data, exit pair). -/
theorem ray_cap_step_ae (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) {τ : PlaneRay → ℝ} (hτ : exitStop V (exitJoint p m V U) τ)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {o : ℝ × PlaneRay → Opening}
    (ho : ∀ x ∈ A, (o x).a = x.2.lifted p.ρ x.1 ∧ (o x).usable N ∧ (o x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.outer.inside)) (points V) ∧
      (o x).word.ready)
    {D : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hD : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => D z.1 z.2)
    (hDmod : ∀ x ∈ A, ∀ᵐ c ∂paired k (o x).word,
      D x ((N4_6.idLaunch (o x).word).localField N k c.2) =
        (N4_6.idLaunch (o x).word).segment N c.1)
    (hφ : AEMeasurable (fun z : (ℝ × PlaneRay) × ExitPair U => (o z.1).fromExit N p z.1.1 z.2)
      ((exitJoint p m V U).map fun y => (stopData τ y, id y))) :
    ∀ᵐ y ∂exitJoint p m V U, stopData τ y ∈ A →
      D (stopData τ y) ((o (stopData τ y)).fromExit N p (τ y.1) y).2 =
        ((o (stopData τ y)).fromExit N p (τ y.1) y).1 := by
  haveI : IsProbabilityMeasure (exitJoint p m V U) := (exitJoint_spec h22 hp hU hV).1.1
  have hC := hIT.2 U V m hU hV p hp hpk τ hτ
  exact ae_decoder_of_conditional_ae (F := stopData τ) (G := id)
    (φ := fun x y => (o x).fromExit N p x.1 y) (D := D) hC hA hφ hD
    fun x ν hR hx => decoder_eq_of_tested hk hN (ho x hx).2.2.2.2
      (hR (o x) N (ho x hx).1 (ho x hx).2.1 (ho x hx).2.2.1 (ho x hx).2.2.2.1)
      (hD.comp (measurable_const.prodMk measurable_id)) (hDmod x hx)

/-- **Ray-side cap step for a countable cap family.** The decoders come from proven 4.1
(`exists_cap_decoders`). The same decoders decode every matching chordal launch
(`chordal_decoder_eq`). -/
theorem ray_cap_step_family (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) {τ : PlaneRay → ℝ} (hτ : exitStop V (exitJoint p m V U) τ)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι) {O : ℕ → Opening} (hO : ∀ i, (O i).word.ready)
    (ho : ∀ x ∈ A, (O (ι x)).a = x.2.lifted p.ρ x.1 ∧ (O (ι x)).usable N ∧ (O (ι x)).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (O (ι x)).f) (closure (points N.outer.inside)) (points V))
    (hφ : Measurable fun z : (ℝ × PlaneRay) × ExitPair U => (O (ι z.1)).fromExit N p z.1.1 z.2) :
    ∃ D : ℕ → Fld N.middle.inside → Curve, (∀ i, Measurable (D i)) ∧
      (∀ i, ∀ᵐ c ∂paired k (O i).word, D i ((N4_6.idLaunch (O i).word).localField N k c.2) =
        (N4_6.idLaunch (O i).word).segment N c.1) ∧
      ∀ᵐ y ∂exitJoint p m V U, stopData τ y ∈ A →
        D (ι (stopData τ y)) ((O (ι (stopData τ y))).fromExit N p (τ y.1) y).2 =
          ((O (ι (stopData τ y))).fromExit N p (τ y.1) y).1 := by
  obtain ⟨D, hD, hDa⟩ := exists_cap_decoders hk hN (fun i => (O i).word) hO
  refine ⟨D, hD, hDa, ?_⟩
  exact ray_cap_step h22 hk hIT hU hV hp hpk hτ hN hA (o := fun x => O (ι x))
    (fun x hx => ⟨(ho x hx).1, (ho x hx).2.1, (ho x hx).2.2.1, (ho x hx).2.2.2, hO (ι x)⟩)
    (D := fun x => D (ι x)) (measurable_decoder_choice hι hD) (fun x _ => hDa (ι x)) hφ

/-- An almost sure statement under the `i`-th exit law holds for the `i`-th coordinate of a
maximal law (its exit marginals). -/
theorem ae_maximal_of_exit {p : Seed} {U : Window} {m : ℂ → ℝ} {V : ℕ → Window}
    {J : Measure (MaxPair U)} (hJ : Maximal p U m V J) (i : ℕ) {P : ExitPair U → Prop}
    (h : ∀ᵐ y ∂exitJoint p m (V i) U, P y) : ∀ᵐ x ∂J, P (x.1 i, x.2) := by
  rw [← (hJ.2.2 i).2] at h
  exact ae_of_ae_map (hJ.2.2 i).1 h

/-- **Ray-side cap step under the maximal law.** At a cap stop of the `i`-th exit law, the decoder
recovers the continuation of the `i`-th stopped coordinate, almost surely under the maximal law. -/
theorem ray_cap_step_maximal (h22 : H22) {k : ℝ} (hk : flowing k) (hIT : InteriorTests k)
    {U : Window} {m : ℂ → ℝ} (hU : properData U m) {V : ℕ → Window}
    {J : Measure (MaxPair U)} (hJ : Maximal (.flow k 0 0) U m V J) (i : ℕ)
    (hV : exitWindow (V i) U) {τ : PlaneRay → ℝ}
    (hτ : exitStop (V i) (exitJoint (.flow k 0 0) m (V i) U) τ)
    {N : Nest} (hN : N.valid) {A : Set (ℝ × PlaneRay)} (hA : MeasurableSet A)
    {o : ℝ × PlaneRay → Opening}
    (ho : ∀ x ∈ A, (o x).a = x.2.lifted (Seed.flow k 0 0).ρ x.1 ∧ (o x).usable N ∧
      (o x).unforced ∧
      MapsTo (localCoord (x.2.inv x.1) ∘ (o x).f) (closure (points N.outer.inside))
        (points (V i)) ∧ (o x).word.ready)
    {D : ℝ × PlaneRay → Fld N.middle.inside → Curve}
    (hD : Measurable fun z : (ℝ × PlaneRay) × Fld N.middle.inside => D z.1 z.2)
    (hDmod : ∀ x ∈ A, ∀ᵐ c ∂paired k (o x).word,
      D x ((N4_6.idLaunch (o x).word).localField N k c.2) =
        (N4_6.idLaunch (o x).word).segment N c.1)
    (hφ : AEMeasurable
      (fun z : (ℝ × PlaneRay) × ExitPair U => (o z.1).fromExit N (.flow k 0 0) z.1.1 z.2)
      ((exitJoint (.flow k 0 0) m (V i) U).map fun y => (stopData τ y, id y))) :
    ∀ᵐ x ∂J, stopData τ (x.1 i, x.2) ∈ A →
      D (stopData τ (x.1 i, x.2))
          ((o (stopData τ (x.1 i, x.2))).fromExit N (.flow k 0 0) (τ (x.1 i)) (x.1 i, x.2)).2 =
        ((o (stopData τ (x.1 i, x.2))).fromExit N (.flow k 0 0) (τ (x.1 i)) (x.1 i, x.2)).1 :=
  ae_maximal_of_exit hJ i (P := fun y => stopData τ y ∈ A →
      D (stopData τ y) ((o (stopData τ y)).fromExit N (.flow k 0 0) (τ y.1) y).2 =
        ((o (stopData τ y)).fromExit N (.flow k 0 0) (τ y.1) y).1)
    (ray_cap_step_ae h22 hk.1 hIT hU hV (flow_good' hk) rfl hτ hN hA ho hD hDmod hφ)

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1TotalField =====
section

/-! Node 27.1 (board draft, igc-c2): pulling back a field plus a regular function.

A conformal pull-back of `h + regular U g` is the pull-back of `h` with `g ∘ f` moved into the
additive term (`pullAdd_add_regular`). This is how the ray read (pull-back through
`F = chart ∘ o.f` with the term `−A·θ − b·log‖F‖ − σ·φ + c`) becomes the pure flow-line read of
the total field `h + (−A·arg − b·log|·|)`. Here `θ` is a lift of `arg F`: on the slit window the
term `−A·θ − b·log‖F‖` is `g ∘ F` for the total-field correction `g` (continuous branch). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TotalField

theorem integrable_mul_test' {V : Window} {c : ℂ → ℝ} (hc : ContinuousOn c (points V))
    (φ : Test V) : Integrable fun x => c x * φ x := by
  have hI : IntegrableOn (fun x => c x * φ x) (tsupport φ) :=
    ((hc.mono φ.tsupport_subset).mul φ.continuous.continuousOn).integrableOn_compact
      φ.hasCompactSupport.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 hI
  by_contra hns
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport hns, mul_zero])

/-- **Pulling back `h + regular U g` moves `g ∘ f` into the additive term.** -/
theorem pullAdd_add_regular {U V : Window} {f : ℂ → ℂ} {b g : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V))
    (hgc : ContinuousOn (fun z => g (f z)) (points V)) (hgU : LocallyIntegrableOn g (points U))
    (h : Fld U) :
    pullAdd V f b (h + regular U g) = pullAdd V f (fun z => b z + g (f z)) h := by
  obtain ⟨P, hPs, hPe, hPi, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q, hQs, hQe, -, hQj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm (hb.add hgc)
  have hd0 (z : ℂ) (hz : z ∈ points V) : deriv f z ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  refine ContinuousLinearMap.ext fun φ => ?_
  have hPQ : P φ = Q φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ hn ((hPj φ z hz).trans (hQj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hPs φ h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hQs φ h'))]
  have hi1 := integrable_mul_test' hb φ
  have hi2 := integrable_mul_test' hgc φ
  calc pullAdd V f b (h + regular U g) φ
      = (h + regular U g) (P φ) + ∫ z, b z * φ z := hPe _ φ
    _ = h (P φ) + (∫ z, g (f z) * φ z) + ∫ z, b z * φ z := by
        rw [show (h + regular U g) (P φ) = h (P φ) + regular U g (P φ) from rfl,
          N25_2.regular_apply hgU, hPi g φ]
    _ = h (Q φ) + ∫ z, (b z + g (f z)) * φ z := by
        rw [hPQ, add_assoc, add_comm (∫ z, g (f z) * φ z), ← integral_add hi1 hi2]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    _ = _ := (hQe h φ).symm

/-- **The ray read is the pure read of the total field.** If the additive term of a pull-back
through `F` is `g ∘ F + t` on the source window, then it reads `h + regular U g` with the term
`t` alone. -/
theorem pullAdd_total {U V : Window} {F : ℂ → ℂ} {t g : ℂ → ℝ} {T : ℂ → ℝ}
    (hd : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) (ht : ContinuousOn t (points V))
    (hgc : ContinuousOn (fun z => g (F z)) (points V)) (hgU : LocallyIntegrableOn g (points U))
    (hT : EqOn T (fun z => t z + g (F z)) (points V)) (h : Fld U) :
    pullAdd V F T h = pullAdd V F t (h + regular U g) := by
  rw [pullAdd_add_regular hd hi hm ht hgc hgU h]
  exact N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) hT

end TotalField

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1RayTotal =====
section

/-! Node 27.1 (board draft, igc-c2): the ray read is the pure read of the total field.

`ray_read_eq` gives the ray read as a pull-back through `F = chart ∘ o.f` with the term
`−A·θ − b·log‖F‖ − σ·φ + c`. For any continuous argument branch `ψ` on the field window
(for instance the slit-window branch of the total-field insertion), `θ = ψ ∘ F + const` on the
middle cap (`lift_shift_const`). Then `pullAdd_total` moves `−A·ψ − b·log|·|` into the field:
the read is the pull-back of `h + regular U (−A·ψ − b·log|·|)` with the coordinate term
`−σ·φ + c'` alone (`ray_read_total`). `F` is conformal on the middle cap (`differentiableOn_F`,
`injOn_F`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- Two continuous lifts of the same argument on a preconnected set differ by a constant. -/
theorem lift_shift_const {S : Set ℂ} (hS : IsPreconnected S) {F : ℂ → ℂ} {θ ψ : ℂ → ℝ}
    (hθ : ContinuousOn θ S) (hψ : ContinuousOn (fun z => ψ (F z)) S)
    (hθa : ∀ z ∈ S, ArgOf (θ z) (F z)) (hψa : ∀ z ∈ S, ArgOf (ψ (F z)) (F z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ S) : ∀ z ∈ S, θ z = ψ (F z) + (θ z₀ - ψ (F z₀)) := by
  intro z hz
  have h := turn_const hS (hθ.sub hψ)
    (fun y hy => ArcTurn.argOf_sub (hθa y hy) (hψa y hy)) hz hz₀
  have h' : θ z - ψ (F z) = θ z₀ - ψ (F z₀) := h
  linarith

namespace OpeningLift

theorem injOn_f (o : Opening) (hz : 0 < o.z.im) : InjOn o.f {w : ℂ | 0 < w.im} := by
  intro w₁ hw₁ w₂ hw₂ h
  have hne : ∀ w : ℂ, 0 < w.im → w - star o.z ≠ 0 := fun w hw h0 => by
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  have hP : o.poleImage ≠ 0 := by
    have h1 := z_ne_zero o hz
    have h2 := star_z_ne_zero o hz
    show IGBlueprint.cis o.a.w * star o.z / o.z ≠ 0
    exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) h2) h1
  have hzz : o.z - star o.z ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h1 := hne w₁ hw₁
  have h2 := hne w₂ hw₂
  change o.poleImage * (w₁ - o.z) / (w₁ - star o.z) =
    o.poleImage * (w₂ - o.z) / (w₂ - star o.z) at h
  rw [div_eq_div_iff h1 h2] at h
  have h3 : o.poleImage * ((w₁ - w₂) * (o.z - star o.z)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hP
  · exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hzz)

end OpeningLift

variable {e : PlaneRay} {s : ℝ}

theorem differentiableOn_F (hf : reciprocalDisk (e.trace s) s (e.inv s)) (o : Opening)
    (hz : 0 < o.z.im) {S : Set ℂ} (hS : ∀ w ∈ S, 0 < w.im) (hSz : o.z ∉ S) :
    DifferentiableOn ℂ (fun z => N21_3.chart (e.inv s) (o.f z)) S := by
  have hc := (N21_3.isConformalBijection_chart hf).1
  have hfd : DifferentiableOn ℂ o.f S := fun w hw => by
    have hne : w ≠ star o.z := fun h => by
      have := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith [hS w hw]
    exact (OpeningLift.hasDerivAt_f o hne).differentiableAt.differentiableWithinAt
  exact hc.comp hfd fun w hw =>
    OpeningLift.f_mem_puncDisc o hz (hS w hw) (fun h => hSz (h ▸ hw))

theorem injOn_F (hf : reciprocalDisk (e.trace s) s (e.inv s)) (o : Opening)
    (hz : 0 < o.z.im) {S : Set ℂ} (hS : ∀ w ∈ S, 0 < w.im) (hSz : o.z ∉ S) :
    InjOn (fun z => N21_3.chart (e.inv s) (o.f z)) S := by
  have hc := (N21_3.isConformalBijection_chart hf).2.injOn
  have hmaps : MapsTo o.f S (N21_3.puncDisc : Set ℂ) := fun w hw =>
    OpeningLift.f_mem_puncDisc o hz (hS w hw) (fun h => hSz (h ▸ hw))
  exact hc.comp ((OpeningLift.injOn_f o hz).mono fun w hw => hS w hw) hmaps

/-- **The ray read is the pure read of the total field.** For a continuous argument branch `ψ`
on the field window, the ray read is the pull-back through `F` of `h + regular U g`, with
`g = −A·ψ − b·log|·|`, carrying only the coordinate term `−σ·φ + c'`. -/
theorem ray_read_total {U : Window} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
    (hq : 0 < p.q) (o : Opening) (N : Nest) (hu : o.usable N)
    (ho : o.a = e.lifted p.ρ s)
    (hsmall : closure (points N.outer.inside) ⊆ closedBall 0 (3 * o.R))
    (x : ExitPair U) (hx : x.1 = e) {ψ : ℂ → ℝ} (hψc : ContinuousOn ψ (points U))
    (hψa : ∀ w ∈ points U, ArgOf (ψ w) w)
    (hmaps : MapsTo (fun z => N21_3.chart (e.inv s) (o.f z)) (points N.middle.inside) (points U))
    (hgU : LocallyIntegrableOn (fun w => -p.A * ψ w - p.b * Real.log ‖w‖) (points U)) :
    ∃ (φ : ℂ → ℝ) (c : ℝ), ContinuousOn φ (points N.outer.inside) ∧
      (∀ z ∈ points N.outer.inside,
        ArgOf (φ z) (deriv (N21_3.chart (e.inv s)) (o.f z) * deriv o.f z)) ∧
      (o.fromExit N p s x).2 = pullAdd N.middle.inside (fun z => N21_3.chart (e.inv s) (o.f z))
        (fun z => -p.σ * φ z + c)
        (x.2 + regular U (fun w => -p.A * ψ w - p.b * Real.log ‖w‖)) := by
  obtain ⟨θ, φ, c, hθc, hθa, hφc, hφa, hread⟩ := ray_read_eq hf p hq o N hu ho hsmall x hx
  obtain ⟨hv, hN, hzo⟩ := hu
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  have hmo : points N.middle.inside ⊆ points N.outer.inside := points_subset_of_within hN.2.2.2.2
  have hS : ∀ w ∈ points N.middle.inside, 0 < w.im := fun w hw => im_pos_of_mem hN.2.1 hw
  have hSz : o.z ∉ points N.middle.inside := fun h => hzo (subset_closure (hmo h))
  have hdF : DifferentiableOn ℂ (fun z => N21_3.chart (e.inv s) (o.f z)) (points N.middle.inside) := differentiableOn_F hf o hz hS hSz
  have hiF : InjOn (fun z => N21_3.chart (e.inv s) (o.f z)) (points N.middle.inside) := injOn_F hf o hz hS hSz
  have hψF : ContinuousOn (fun z => ψ (N21_3.chart (e.inv s) (o.f z))) (points N.middle.inside) :=
    hψc.comp hdF.continuousOn hmaps
  have hconn := isConnected_points' hN.2.1
  obtain ⟨z₀, hz₀⟩ := hconn.1
  have hshift := lift_shift_const hconn.2 (hθc.mono hmo) hψF (fun z hz => hθa z (hmo hz))
    (fun z hz => hψa (N21_3.chart (e.inv s) (o.f z)) (hmaps hz)) hz₀
  have hlog : ContinuousOn (fun z => Real.log ‖N21_3.chart (e.inv s) (o.f z)‖) (points N.middle.inside) :=
    ContinuousOn.log (continuous_norm.comp_continuousOn hdF.continuousOn)
      fun z hz => norm_ne_zero_iff.2 (hψa (N21_3.chart (e.inv s) (o.f z)) (hmaps hz)).1
  have hgc : ContinuousOn (fun z => -p.A * ψ (N21_3.chart (e.inv s) (o.f z)) - p.b * Real.log ‖N21_3.chart (e.inv s) (o.f z)‖)
      (points N.middle.inside) :=
    (continuousOn_const.mul hψF).sub (continuousOn_const.mul hlog)
  refine ⟨φ, c - p.A * (θ z₀ - ψ (N21_3.chart (e.inv s) (o.f z₀))), hφc, hφa, ?_⟩
  rw [hread]
  refine TotalField.pullAdd_total hdF hiF hmaps
    (continuousOn_const.mul (hφc.mono hmo) |>.add continuousOn_const) hgc hgU
    (fun z hz => ?_) x.2
  try beta_reduce
  rw [hshift z hz]
  try simp only [Pi.add_apply, Pi.mul_apply]
  ring

end IGBlueprint.Lib.N27_1
end

-- ===== N27_1TipReader =====
section

/-! Node 27.1 (board draft, igc-c2): **Borel readers of the stop data from the prefix curve.**

Lib `N22_1.recovers_of_decoded_conull_fiber_unique` turns pointwise uniqueness on a conull set
into a Borel reader, given a standard Borel realization of the law. With `PrefixPath` as the
uniqueness input, the prefix read `N22_1.prefixRead (S, R)` (the prefix curve at the stop)
recovers almost surely:
* the stop time `S` (`recovers_time`);
* `cis` of the lifted tip angle, at every stop (`recovers_cis_lifted_w`);
* the lifted tip angle itself, for normalized rays at stops `S ≥ 0` (`recovers_lifted_w`).

This is the tip half of the (G2-class) stop-data interface. The force-angle half stays open
(DESIGN-27.1, (G2-class) refinement). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TipReader

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {d : Ξ → Ω} {S : Ω → ℝ} {R : Ω → PlaneRay}

/-- The good set: generated, prefix regular rays. -/
def Good (S : Ω → ℝ) (R : Ω → PlaneRay) : Set Ω :=
  {ω | (R ω).generated ∧ R ω ∈ N22_1.PrefixRegular ∧ (R ω).normalized ∧ 0 ≤ S ω}

/-- The weaker good set, for readers that need no normalization. -/
def Good' (R : Ω → PlaneRay) : Set Ω :=
  {ω | (R ω).generated ∧ R ω ∈ N22_1.PrefixRegular}

theorem prefixRead_eq_of {ω : Ω} (h : R ω ∈ N22_1.PrefixRegular) :
    N22_1.prefixRead (S ω, R ω) = (R ω).prefixTo (S ω) :=
  N22_1.prefixRead_eq h (S ω)

theorem measurable_read (hSR : Measurable fun ω => (S ω, R ω)) :
    Measurable fun ω => N22_1.prefixRead (S ω, R ω) :=
  N22_1.measurable_prefixRead.comp hSR

/-- **The stop time is read from the prefix curve.** -/
theorem recovers_time (hd : Measurable d) (hLaw : Q.map d = P)
    (hSR : Measurable fun ω => (S ω, R ω)) (hS : Measurable S) (hE : ∀ᵐ ω ∂P, ω ∈ Good' R) :
    Recovers P (fun ω => N22_1.prefixRead (S ω, R ω)) S :=
  N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw (measurable_read hSR) hS hE
    (fun x hx y hy h => by
      obtain ⟨hgx, hrx⟩ := hx
      obtain ⟨hgy, hry⟩ := hy
      rw [N22_1.prefixRead_eq hrx (S x), N22_1.prefixRead_eq hry (S y)] at h
      exact (PrefixPath.eq_of_prefixTo hgx hgy hrx hry h).1)

/-- **`cis` of the lifted tip angle is read from the prefix curve**, at every stop. -/
theorem recovers_cis_lifted_w (hd : Measurable d) (hLaw : Q.map d = P)
    (hSR : Measurable fun ω => (S ω, R ω)) (ρ : ℝ)
    (hX : Measurable fun ω => cis ((R ω).lifted ρ (S ω)).w) (hE : ∀ᵐ ω ∂P, ω ∈ Good' R) :
    Recovers P (fun ω => N22_1.prefixRead (S ω, R ω)) (fun ω => cis ((R ω).lifted ρ (S ω)).w) :=
  N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw (measurable_read hSR) hX hE
    (fun x hx y hy h => by
      obtain ⟨hgx, hrx⟩ := hx
      obtain ⟨hgy, hry⟩ := hy
      rw [N22_1.prefixRead_eq hrx (S x), N22_1.prefixRead_eq hry (S y)] at h
      obtain ⟨-, hw⟩ := PrefixPath.cis_lifted_w_eq_of_prefixTo hgx hgy hrx hry h ρ
      exact hw)

/-- **The lifted tip angle is read from the prefix curve**, for normalized rays at stops `≥ 0`. -/
theorem recovers_lifted_w (hd : Measurable d) (hLaw : Q.map d = P)
    (hSR : Measurable fun ω => (S ω, R ω)) (ρ : ℝ)
    (hX : Measurable fun ω => ((R ω).lifted ρ (S ω)).w) (hE : ∀ᵐ ω ∂P, ω ∈ Good S R) :
    Recovers P (fun ω => N22_1.prefixRead (S ω, R ω)) (fun ω => ((R ω).lifted ρ (S ω)).w) :=
  N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw (measurable_read hSR) hX hE
    (fun x hx y hy h => by
      obtain ⟨hgx, hrx, hnx, hsx⟩ := hx
      obtain ⟨hgy, hry, hny, -⟩ := hy
      rw [N22_1.prefixRead_eq hrx (S x), N22_1.prefixRead_eq hry (S y)] at h
      exact (PrefixPath.lifted_w_eq_of_prefixTo hgx hgy hrx hry hnx hny hsx h ρ).2)

end TipReader

end IGBlueprint.Lib.N27_1
end
#print axioms IGBlueprint.Lib.N27_1.wallTrial_mono
#print axioms IGBlueprint.Lib.N27_1.exists_Ioo_subset
#print axioms IGBlueprint.Lib.N27_1.wallTrial_of_small
#print axioms IGBlueprint.Lib.N27_1.flow_good'
#print axioms IGBlueprint.Lib.N27_1.exhausts_exhauster
#print axioms IGBlueprint.Lib.N27_1.maximal_spec
#print axioms IGBlueprint.Lib.N27_1.isProb_maximal
#print axioms IGBlueprint.Lib.N27_1.hasLawOn_maximal
#print axioms IGBlueprint.Lib.N27_1.hWin_ne_top
#print axioms IGBlueprint.Lib.N27_1.points_aroundI
#print axioms IGBlueprint.Lib.N27_1.mem_aroundI
#print axioms IGBlueprint.Lib.N27_1.properData_aroundI
#print axioms IGBlueprint.Lib.N27_1.wallLaw_spec
#print axioms IGBlueprint.Lib.N27_1.positive_of_nullMeasurable
#print axioms IGBlueprint.Lib.N27_1.positive_of_equivalent
#print axioms IGBlueprint.Lib.N27_1.positive_preimage
#print axioms IGBlueprint.Lib.N27_1.positive_of_hasLawOn
#print axioms IGBlueprint.Lib.N27_1.positive_of_given
#print axioms IGBlueprint.Lib.N27_1.period_pos'
#print axioms IGBlueprint.Lib.N27_1.ray_offset
#print axioms IGBlueprint.Lib.N27_1.wallGap_ray_iff
#print axioms IGBlueprint.Lib.N27_1.n27_1_of_parts
#print axioms IGBlueprint.Lib.N27_1.le_measure_limsup
#print axioms IGBlueprint.Lib.N27_1.positive_frequently
#print axioms IGBlueprint.Lib.N27_1.measure_limsup_coord_eq_one
#print axioms IGBlueprint.Lib.N27_1.measure_preimage_graph
#print axioms IGBlueprint.Lib.N27_1.positive_of_graph
#print axioms IGBlueprint.Lib.N27_1.chain_zero
#print axioms IGBlueprint.Lib.N27_1.chain_succ
#print axioms IGBlueprint.Lib.N27_1.measurable_chain
#print axioms IGBlueprint.Lib.N27_1.ae_eq_chain
#print axioms IGBlueprint.Lib.N27_1.positive_of_chain
#print axioms IGBlueprint.Lib.N27_1.positive_of_same_kernel
#print axioms IGBlueprint.Lib.N27_1.map_eq_gffLaw_of
#print axioms IGBlueprint.Lib.N27_1.exitJoint_spec
#print axioms IGBlueprint.Lib.N27_1.exitJoint_field
#print axioms IGBlueprint.Lib.N27_1.maximal_field
#print axioms IGBlueprint.Lib.N27_1.wall_field
#print axioms IGBlueprint.Lib.N27_1.wallTrial_iff
#print axioms IGBlueprint.Lib.N27_1.obs_le_hWin
#print axioms IGBlueprint.Lib.N27_1.positive_of_corridor
#print axioms IGBlueprint.Lib.N27_1.pos_of_positive
#print axioms IGBlueprint.Lib.N27_1.wallTrial_of_slices
#print axioms IGBlueprint.Lib.N27_1.wallTrial_of_condRoute
#print axioms IGBlueprint.Lib.N27_1.trial_mono
#print axioms IGBlueprint.Lib.N27_1.forall_nhds_frequently
#print axioms IGBlueprint.Lib.N27_1.ae_forall_nhds_frequently
#print axioms IGBlueprint.Lib.N27_1.iIndepFun_coord_map
#print axioms IGBlueprint.Lib.N27_1.ae_frequently_fibre
#print axioms IGBlueprint.Lib.N27_1.shrinkingTrials_of_ballTrials
#print axioms IGBlueprint.Lib.N27_1.ae_frequently_of_independentOver
#print axioms IGBlueprint.Lib.N27_1.pairedKernel
#print axioms IGBlueprint.Lib.N27_1.pairedKernel_markov
#print axioms IGBlueprint.Lib.N27_1.pairedKernel_spec
#print axioms IGBlueprint.Lib.N27_1.exists_measurable_graph
#print axioms IGBlueprint.Lib.N27_1.exists_measurable_fieldGraph
#print axioms IGBlueprint.Lib.N27_1.fieldGraph_ae_eq
#print axioms IGBlueprint.Lib.N27_1.exists_measurable_decoder
#print axioms IGBlueprint.Lib.N27_1.ae_restart_decoded
#print axioms IGBlueprint.Lib.N27_1.exists_measurable_capDecoder
#print axioms IGBlueprint.Lib.N27_1.exists_borel_segment
#print axioms IGBlueprint.Lib.N27_1.exists_measurable_capDecoder_of_valid
#print axioms IGBlueprint.Lib.N27_1.TrialBound
#print axioms IGBlueprint.Lib.N27_1.ballTrials_of_trialBound
#print axioms IGBlueprint.Lib.N27_1.shrinkingTrials_of_trialBound
#print axioms IGBlueprint.Lib.N27_1.measure_limsup_coord_eq_one'
#print axioms IGBlueprint.Lib.N27_1.half_le_measure_tsum_eq_top
#print axioms IGBlueprint.Lib.N27_1.ae_tsum_eq_top
#print axioms IGBlueprint.Lib.N27_1.ae_tsum_eq_top_of_lower
#print axioms IGBlueprint.Lib.N27_1.map_head_tail
#print axioms IGBlueprint.Lib.N27_1.lintegral_head_trial
#print axioms IGBlueprint.Lib.N27_1.setLIntegral_trial_eq
#print axioms IGBlueprint.Lib.N27_1.iInf_rat_ite_eq
#print axioms IGBlueprint.Lib.N27_1.exists_factor_of_recordStop
#print axioms IGBlueprint.Lib.N27_1.wallTrial_of_fieldRoute
#print axioms IGBlueprint.Lib.N27_1.ae_map_fst_eq_condDistrib
#print axioms IGBlueprint.Lib.N27_1.ae_slice_gffLaw
#print axioms IGBlueprint.Lib.N27_1.half_le_measure_tsum_eq_top_of_eventually
#print axioms IGBlueprint.Lib.N27_1.measurable_eval_index
#print axioms IGBlueprint.Lib.N27_1.measurable_trialProb
#print axioms IGBlueprint.Lib.N27_1.measurableSet_goodSet
#print axioms IGBlueprint.Lib.N27_1.measurableSet_goodEvent
#print axioms IGBlueprint.Lib.N27_1.ae_mem_goodSet
#print axioms IGBlueprint.Lib.N27_1.trialBound_of_eventLower
#print axioms IGBlueprint.Lib.N27_1.shrinkingTrials_of_eventLower
#print axioms IGBlueprint.Lib.N27_1.setLIntegral_trialProb_eq
#print axioms IGBlueprint.Lib.N27_1.le_setLIntegral_ite
#print axioms IGBlueprint.Lib.N27_1.exists_markov_of_independentOver
#print axioms IGBlueprint.Lib.N27_1.exists_factor_of_recovers
#print axioms IGBlueprint.Lib.N27_1.mul_le_measure_of_indepFun
#print axioms IGBlueprint.Lib.N27_1.eventually_half_le_lintegral
#print axioms IGBlueprint.Lib.N27_1.measure_eq_setLIntegral_section
#print axioms IGBlueprint.Lib.N27_1.eventually_half_mul_le_measure
#print axioms IGBlueprint.Lib.N27_1.measurableSet_labelGood
#print axioms IGBlueprint.Lib.N27_1.measurable_safeLabels
#print axioms IGBlueprint.Lib.N27_1.safeLabels_ne_zero
#print axioms IGBlueprint.Lib.N27_1.safeLabels_injective
#print axioms IGBlueprint.Lib.N27_1.safeLabels_eq
#print axioms IGBlueprint.Lib.N27_1.planeRay_addIndex_zero
#print axioms IGBlueprint.Lib.N27_1.measurable_historyRead
#print axioms IGBlueprint.Lib.N27_1.history_eq_historyRead
#print axioms IGBlueprint.Lib.N27_1.absolute_mem_planeCont
#print axioms IGBlueprint.Lib.N27_1.measurable_historyShift
#print axioms IGBlueprint.Lib.N27_1.measurable_historyReadW
#print axioms IGBlueprint.Lib.N27_1.history_eq_historyReadW
#print axioms IGBlueprint.Lib.N27_1.n27_1_of_eventLower
#print axioms IGBlueprint.Lib.N27_1.planeContinuous_eq_of_mem
#print axioms IGBlueprint.Lib.N27_1.ae_planeCont_of_exitLaws
#print axioms IGBlueprint.Lib.N27_1.eventually_not_mem_of_leftInv
#print axioms IGBlueprint.Lib.N27_1.ofReal_mem_ball_of_mem_Ioo
#print axioms IGBlueprint.Lib.N27_1.corridor_escape
#print axioms IGBlueprint.Lib.N27_1.ofReal_mem_closure_H
#print axioms IGBlueprint.Lib.N27_1.mem_interior_contacts
#print axioms IGBlueprint.Lib.N27_1.exists_lift_H
#print axioms IGBlueprint.Lib.N27_1.fits_of_halfPlane
#print axioms IGBlueprint.Lib.N27_1.eventually_not_mem_of_tendsto
#print axioms IGBlueprint.Lib.N27_1.obs_of_crosscut
#print axioms IGBlueprint.Lib.N27_1.tendsto_sqrt_exp_sub_one
#print axioms IGBlueprint.Lib.N27_1.eventually_half_le_of_tv
#print axioms IGBlueprint.Lib.N27_1.eventually_half_le_of_shift
#print axioms IGBlueprint.Lib.N27_1.eventually_ofReal_half_le_of_tv
#print axioms IGBlueprint.Lib.N27_1.measurableSet_eventually_le
#print axioms IGBlueprint.Lib.N27_1.measurable_sectionProb
#print axioms IGBlueprint.Lib.N27_1.eventually_half_mul_le_measure_H0
#print axioms IGBlueprint.Lib.N27_1.eventually_le_of_H0
#print axioms IGBlueprint.Lib.N27_1.comapFiltration
#print axioms IGBlueprint.Lib.N27_1.comap_le_of_factor
#print axioms IGBlueprint.Lib.N27_1.measurable_trialProb_iSup
#print axioms IGBlueprint.Lib.N27_1.tendsto_localCoord_of_continuousWithinAt
#print axioms IGBlueprint.Lib.N27_1.fits_of_conformal
#print axioms IGBlueprint.Lib.N27_1.dirichletEnergyOn_nonneg
#print axioms IGBlueprint.Lib.N27_1.tendsto_energy_of_osc
#print axioms IGBlueprint.Lib.N27_1.exists_cut_seq
#print axioms IGBlueprint.Lib.N27_1.restrictDist_regular_congr
#print axioms IGBlueprint.Lib.N27_1.exists_const_shift
#print axioms IGBlueprint.Lib.N27_1.measurableSet_finiteTrace_subset_ball
#print axioms IGBlueprint.Lib.N27_1.rangeAt_subset_ball
#print axioms IGBlueprint.Lib.N27_1.measurableSet_prefixes_in_ball
#print axioms IGBlueprint.Lib.N27_1.period_pos_flowing
#print axioms IGBlueprint.Lib.N27_1.offset_ray
#print axioms IGBlueprint.Lib.N27_1.select_sub_sign
#print axioms IGBlueprint.Lib.N27_1.wallGap_iff
#print axioms IGBlueprint.Lib.N27_1.ray_wallGap_iff
#print axioms IGBlueprint.Lib.N27_1.wallTrial_of_fieldRoute_ae
#print axioms IGBlueprint.Lib.N27_1.pos_of_equivalent
#print axioms IGBlueprint.Lib.N27_1.model_eq_idLaunch
#print axioms IGBlueprint.Lib.N27_1.hitSet
#print axioms IGBlueprint.Lib.N27_1.pos_of_tested
#print axioms IGBlueprint.Lib.N27_1.confinedLanding_mem_hitSet
#print axioms IGBlueprint.Lib.N27_1.pos_hitSet_of_positive
#print axioms IGBlueprint.Lib.N27_1.tested_decoder
#print axioms IGBlueprint.Lib.N27_1.exists_index_decoder
#print axioms IGBlueprint.Lib.N27_1.mem_wallSet_of
#print axioms IGBlueprint.Lib.N27_1.lands_of_traces
#print axioms IGBlueprint.Lib.N27_1.geometry_finiteTrace
#print axioms IGBlueprint.Lib.N27_1.front_mem
#print axioms IGBlueprint.Lib.N27_1.atPoint_eq_eta
#print axioms IGBlueprint.Lib.N27_1.eta_agree_of_step
#print axioms IGBlueprint.Lib.N27_1.atPoint_agree
#print axioms IGBlueprint.Lib.N27_1.atPoint_agree_clock
#print axioms IGBlueprint.Lib.N27_1.step_of_consistent
#print axioms IGBlueprint.Lib.N27_1.exitTime_mono_of_consistent
#print axioms IGBlueprint.Lib.N27_1.mono_step_of_consistent
#print axioms IGBlueprint.Lib.N27_1.lands_of_decoded
#print axioms IGBlueprint.Lib.N27_1.prefixRegular_of_stopped
#print axioms IGBlueprint.Lib.N27_1.absolute_mem_prefixRegular
#print axioms IGBlueprint.Lib.N27_1.ae_prefixRegular_of_exitLaws
#print axioms IGBlueprint.Lib.N27_1.lands_of_regular
#print axioms IGBlueprint.Lib.N27_1.ae_lands_of_decoded
#print axioms IGBlueprint.Lib.N27_1.matched_of_limits
#print axioms IGBlueprint.Lib.N27_1.contact_turn
#print axioms IGBlueprint.Lib.N27_1.wall_reading_mem
#print axioms IGBlueprint.Lib.N27_1.lam_one_add_wall
#print axioms IGBlueprint.Lib.N27_1.decoder_eq_of_tested
#print axioms IGBlueprint.Lib.N27_1.cap_field_factor
#print axioms IGBlueprint.Lib.N27_1.measurable_pullAdd_fixed
#print axioms IGBlueprint.Lib.N27_1.measurable_capStep
#print axioms IGBlueprint.Lib.N27_1.ae_decoder_of_conditional
#print axioms IGBlueprint.Lib.N27_1.pullAdd_restrict_input
#print axioms IGBlueprint.Lib.N27_1.chordal_step
#print axioms IGBlueprint.Lib.N27_1.stopData
#print axioms IGBlueprint.Lib.N27_1.ray_cap_step
#print axioms IGBlueprint.Lib.N27_1.exists_cap_decoders
#print axioms IGBlueprint.Lib.N27_1.measurable_decoder_choice
#print axioms IGBlueprint.Lib.N27_1.chordal_decoder_eq
#print axioms IGBlueprint.Lib.N27_1.ray_cap_step_family
#print axioms IGBlueprint.Lib.N27_1.ae_decoder_of_conditional_ae
#print axioms IGBlueprint.Lib.N27_1.ray_cap_step_ae
#print axioms IGBlueprint.Lib.N27_1.ae_maximal_of_exit
#print axioms IGBlueprint.Lib.N27_1.ray_cap_step_maximal
#print axioms IGBlueprint.Lib.N27_1.capacity_eq_of_reciprocalDisk
#print axioms IGBlueprint.Lib.N27_1.hullCapacity_eq
#print axioms IGBlueprint.Lib.N27_1.hullChart_eq
#print axioms IGBlueprint.Lib.N27_1.exists_hull_chart
#print axioms IGBlueprint.Lib.N27_1.measurable_curveDriver
#print axioms IGBlueprint.Lib.N27_1.measurable_curveHull
#print axioms IGBlueprint.Lib.N27_1.coe_curveHull
#print axioms IGBlueprint.Lib.N27_1.exists_prefix_chart_read
#print axioms IGBlueprint.Lib.N27_1.curveHull_prefixTo
#print axioms IGBlueprint.Lib.N27_1.launch41_of
#print axioms IGBlueprint.Lib.N27_1.markovInt_all
#print axioms IGBlueprint.Lib.N27_1.exists_restart_graph
#print axioms IGBlueprint.Lib.N27_1.exists_restart_graphs
#print axioms IGBlueprint.Lib.N27_1.positive_of_corridor_coupled
#print axioms IGBlueprint.Lib.N27_1.capStepDecoder
#print axioms IGBlueprint.Lib.N27_1.measurable_capStepDecoder
#print axioms IGBlueprint.Lib.N27_1.measurable_indexed
#print axioms IGBlueprint.Lib.N27_1.argOf_inv_ci
#print axioms IGBlueprint.Lib.N27_1.argOf_neg_one
#print axioms IGBlueprint.Lib.N27_1.argOf_re_of_exp_eq
#print axioms IGBlueprint.Lib.N27_1.strength_lifted
#print axioms IGBlueprint.Lib.N27_1.chart_mem_exterior
#print axioms IGBlueprint.Lib.N27_1.chartTerm_phase
#print axioms IGBlueprint.Lib.N27_1.turn_const
#print axioms IGBlueprint.Lib.N27_1.exists_window_chart_const
#print axioms IGBlueprint.Lib.N27_1.fromExit_read_eq
#print axioms IGBlueprint.Lib.N27_1.argOf_cis'
#print axioms IGBlueprint.Lib.N27_1.argOf_arg'
#print axioms IGBlueprint.Lib.N27_1.re_ratio_pos
#print axioms IGBlueprint.Lib.N27_1.re_inv_sq_pos
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.z_ne_zero
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.star_z_ne_zero
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.norm_div_lt
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.ne_star_of_small
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.f_eq_ratio
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.hasDerivAt_f
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.deriv_f_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.argOf_deriv_f_zero
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.exists_lift_f
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.exists_lift_df
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.sameBranch_f_spec
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.sameBranch_df_spec
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.f_mem_puncDisc
#print axioms IGBlueprint.Lib.N27_1.exists_lifts_F
#print axioms IGBlueprint.Lib.N27_1.isConnected_points'
#print axioms IGBlueprint.Lib.N27_1.im_pos_of_mem
#print axioms IGBlueprint.Lib.N27_1.points_subset_of_within
#print axioms IGBlueprint.Lib.N27_1.continuousOn_f_of_im
#print axioms IGBlueprint.Lib.N27_1.ray_read_eq
#print axioms IGBlueprint.Lib.N27_1.ae_decode_of_equivalent
#print axioms IGBlueprint.Lib.N27_1.ae_decode_experiment
#print axioms IGBlueprint.Lib.N27_1.ae_decoders_eq
#print axioms IGBlueprint.Lib.N27_1.ae_decode_model_of_launch41
#print axioms IGBlueprint.Lib.N27_1.ae_decode_of_tested
#print axioms IGBlueprint.Lib.N27_1.ae_decode_idLaunch
#print axioms IGBlueprint.Lib.N27_1.ae_decode_ray_step
#print axioms IGBlueprint.Lib.N27_1.factTwoPi
#print axioms IGBlueprint.Lib.N27_1.gridArg
#print axioms IGBlueprint.Lib.N27_1.measurable_gridArg
#print axioms IGBlueprint.Lib.N27_1.coe_eq_of_argOf
#print axioms IGBlueprint.Lib.N27_1.eventually_gridArg_eq
#print axioms IGBlueprint.Lib.N27_1.tendsto_chart_zero
#print axioms IGBlueprint.Lib.N27_1.logQ
#print axioms IGBlueprint.Lib.N27_1.gQ
#print axioms IGBlueprint.Lib.N27_1.continuousAt_logQ_zero
#print axioms IGBlueprint.Lib.N27_1.continuousOn_logQ
#print axioms IGBlueprint.Lib.N27_1.exp_logQ
#print axioms IGBlueprint.Lib.N27_1.mapsTo_segment
#print axioms IGBlueprint.Lib.N27_1.eventually_gridArg_Q
#print axioms IGBlueprint.Lib.N27_1.logL
#print axioms IGBlueprint.Lib.N27_1.gL
#print axioms IGBlueprint.Lib.N27_1.continuousAt_logL_zero
#print axioms IGBlueprint.Lib.N27_1.continuousOn_logL
#print axioms IGBlueprint.Lib.N27_1.exp_logL
#print axioms IGBlueprint.Lib.N27_1.eventually_gridArg_L
#print axioms IGBlueprint.Lib.N27_1.eventually_chartTerm_grid
#print axioms IGBlueprint.Lib.N27_1.chartRd
#print axioms IGBlueprint.Lib.N27_1.uSeq
#print axioms IGBlueprint.Lib.N27_1.capRead
#print axioms IGBlueprint.Lib.N27_1.derivRead
#print axioms IGBlueprint.Lib.N27_1.gQr
#print axioms IGBlueprint.Lib.N27_1.gLr
#print axioms IGBlueprint.Lib.N27_1.chartTermSeq
#print axioms IGBlueprint.Lib.N27_1.chartTermRead
#print axioms IGBlueprint.Lib.N27_1.measurable_chartRd
#print axioms IGBlueprint.Lib.N27_1.measurable_capRead
#print axioms IGBlueprint.Lib.N27_1.measurable_derivRead
#print axioms IGBlueprint.Lib.N27_1.measurable_gQr
#print axioms IGBlueprint.Lib.N27_1.measurable_gLr
#print axioms IGBlueprint.Lib.N27_1.measurable_chartTermRead
#print axioms IGBlueprint.Lib.N27_1.tendsto_uSeq
#print axioms IGBlueprint.Lib.N27_1.norm_uSeq_le
#print axioms IGBlueprint.Lib.N27_1.chartRd_eq
#print axioms IGBlueprint.Lib.N27_1.tendsto_mul_chart
#print axioms IGBlueprint.Lib.N27_1.capRead_eq
#print axioms IGBlueprint.Lib.N27_1.derivRead_eq
#print axioms IGBlueprint.Lib.N27_1.gridArg_congr
#print axioms IGBlueprint.Lib.N27_1.chartTermRead_eq
#print axioms IGBlueprint.Lib.N27_1.zero_mem_closure_points
#print axioms IGBlueprint.Lib.N27_1.sameBranch_f_eq
#print axioms IGBlueprint.Lib.N27_1.sameBranch_df_eq
#print axioms IGBlueprint.Lib.N27_1.windowTerm_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.liftF
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.liftDF
#print axioms IGBlueprint.Lib.N27_1.wall_id
#print axioms IGBlueprint.Lib.N27_1.model_valid
#print axioms IGBlueprint.Lib.N27_1.model_matches_bare
#print axioms IGBlueprint.Lib.N27_1.ae_decode_ray_step'
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.star_exp_mul_I
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.ofReal_sin_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.arg_mem
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.inv_formula
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.inv_cis
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.cis_v
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.location_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.poleImage_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.pivot_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.location_nonneg
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.location_nonpos
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.mem_left
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.mem_right
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.length_left_le
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.length_right_le
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.sum_gt_of_subsingleton
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.word_ready
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.lifted_length
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.lifted_ρ
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.word_ready_lifted
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.location_ne_zero
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.word_locations_outside
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.ae_decode_ray_lifted
#print axioms IGBlueprint.Lib.N27_1.TotalField.integrable_mul_test'
#print axioms IGBlueprint.Lib.N27_1.TotalField.pullAdd_add_regular
#print axioms IGBlueprint.Lib.N27_1.TotalField.pullAdd_total
#print axioms IGBlueprint.Lib.N27_1.lift_shift_const
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.injOn_f
#print axioms IGBlueprint.Lib.N27_1.differentiableOn_F
#print axioms IGBlueprint.Lib.N27_1.injOn_F
#print axioms IGBlueprint.Lib.N27_1.ray_read_total
#print axioms IGBlueprint.Lib.N27_1.AdmissibleMeas.exists_countable_dense_subset
#print axioms IGBlueprint.Lib.N27_1.AdmissibleMeas.mapsTo_of_dense
#print axioms IGBlueprint.Lib.N27_1.AdmissibleMeas.exists_margin
#print axioms IGBlueprint.Lib.N27_1.AdmissibleMeas.measurableSet_mapsTo
#print axioms IGBlueprint.Lib.N27_1.CapEnergy.contDiff_one_of_mem
#print axioms IGBlueprint.Lib.N27_1.CapEnergy.energy_add_le
#print axioms IGBlueprint.Lib.N27_1.CapEnergy.tendsto_energy_combined
#print axioms IGBlueprint.Lib.N27_1.CapEnergy.combined_mem
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.ofFn_eq_singleton
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.word_of_lt_pivot
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.word_of_pivot_lt
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.location_zero_of_gap
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.lifted_ρ_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.lifted_length_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.ae_decode_ray_lifted_right0
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.ae_decode_ray_lifted_left0
#print axioms IGBlueprint.Lib.N27_1.ae_decode_idLaunch_word
#print axioms IGBlueprint.Lib.N27_1.ae_decode_ray_step_word
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.word_eq
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.ready_right0
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.ready_left0
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.exists_edge_graphs
#print axioms IGBlueprint.Lib.N27_1.positive_of_corridor_coupled_state
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.gap_lifted'
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.selGraph
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.measurable_selGraph
#print axioms IGBlueprint.Lib.N27_1.OpeningWord.ae_decode_ray_select
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.ofFun_congr_I
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.run_of_mem
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.run_part0
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.part_suffix_prefix
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.joinC_prefix_split
#print axioms IGBlueprint.Lib.N27_1.idLaunch_matches_bare
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.firstTime_ofRaw_set
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.continuous_Phi
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.part_ofRaw_Phi
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.mem_suffix
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.suffixRaw
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.part_suffix_eq
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.exists_first_raw
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.through_suffix
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.firstTime_eq_suffix
#print axioms IGBlueprint.Lib.N27_1.CurveSplit.through_join
#print axioms IGBlueprint.Lib.N27_1.capStepDecoderX
#print axioms IGBlueprint.Lib.N27_1.measurable_capStepDecoderX
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.poleImage_ne_zero
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.f_inv
#print axioms IGBlueprint.Lib.N27_1.MapBack.trace_ofRaw_subset
#print axioms IGBlueprint.Lib.N27_1.MapBack.imageRaw
#print axioms IGBlueprint.Lib.N27_1.MapBack.ofRaw_rawImage
#print axioms IGBlueprint.Lib.N27_1.MapBack.ofRaw_rawImage_ofFun
#print axioms IGBlueprint.Lib.N27_1.MapBack.mapBack_tip
#print axioms IGBlueprint.Lib.N27_1.MapBack.inward_good_at
#print axioms IGBlueprint.Lib.N27_1.MapBack.continuous_inward_tip
#print axioms IGBlueprint.Lib.N27_1.MapBack.continuous_edgeFun
#print axioms IGBlueprint.Lib.N27_1.MapBack.edgeRaw
#print axioms IGBlueprint.Lib.N27_1.MapBack.toEdge_eq_ofRaw
#print axioms IGBlueprint.Lib.N27_1.MapBack.mapped_toEdge
#print axioms IGBlueprint.Lib.N27_1.PrefixState.trace_joinC
#print axioms IGBlueprint.Lib.N27_1.PrefixState.start_joinC
#print axioms IGBlueprint.Lib.N27_1.PrefixState.finish_joinC
#print axioms IGBlueprint.Lib.N27_1.PrefixState.continuousOn_portionFun
#print axioms IGBlueprint.Lib.N27_1.PrefixState.trace_portion
#print axioms IGBlueprint.Lib.N27_1.PrefixState.start_portion
#print axioms IGBlueprint.Lib.N27_1.PrefixState.finish_portion
#print axioms IGBlueprint.Lib.N27_1.PrefixState.continuousOn_prefixFun
#print axioms IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo
#print axioms IGBlueprint.Lib.N27_1.PrefixState.start_prefixTo
#print axioms IGBlueprint.Lib.N27_1.PrefixState.finish_prefixTo
#print axioms IGBlueprint.Lib.N27_1.PrefixState.Inv
#print axioms IGBlueprint.Lib.N27_1.PrefixState.inv_prefixTo
#print axioms IGBlueprint.Lib.N27_1.PrefixState.state_step
#print axioms IGBlueprint.Lib.N27_1.PrefixState.inv_read
#print axioms IGBlueprint.Lib.N27_1.MapBack.ofFun_tip_eq_portion
#print axioms IGBlueprint.Lib.N27_1.MapBack.mapped_toEdge_portion
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.norm_f_le_one
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.continuousAt_f
#print axioms IGBlueprint.Lib.N27_1.MapBack.continuousOn_fvalue
#print axioms IGBlueprint.Lib.N27_1.MapBack.exists_mapBack_code
#print axioms IGBlueprint.Lib.N27_1.MapBack.mapBack_code_portion
#print axioms IGBlueprint.Lib.N27_1.CapStepState.capStep_valid
#print axioms IGBlueprint.Lib.N27_1.CapStepState.chainState
#print axioms IGBlueprint.Lib.N27_1.CapStepState.inv_chainState
#print axioms IGBlueprint.Lib.N27_1.CapStepState.chainState_succ
#print axioms IGBlueprint.Lib.N27_1.CapRead.capChart
#print axioms IGBlueprint.Lib.N27_1.CapRead.capTerm
#print axioms IGBlueprint.Lib.N27_1.CapRead.capRead_eq_fromExit
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.one_lt_norm_f
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.im_inv_nonneg
#print axioms IGBlueprint.Lib.N27_1.MapBack.tip_norm_le_one
#print axioms IGBlueprint.Lib.N27_1.MapBack.edge_mem_upper
#print axioms IGBlueprint.Lib.N27_1.CapTrap.im_pos_of_mem
#print axioms IGBlueprint.Lib.N27_1.CapTrap.local_mem_closure
#print axioms IGBlueprint.Lib.N27_1.CapTrap.mem_closure_of_isPreconnected
#print axioms IGBlueprint.Lib.N27_1.CapTrap.exists_norm_le_of_pole
#print axioms IGBlueprint.Lib.N27_1.CapTrap.tendsto_norm_inv
#print axioms IGBlueprint.Lib.N27_1.CapTrap.trap
#print axioms IGBlueprint.Lib.N27_1.CapTrap.continuous_tip
#print axioms IGBlueprint.Lib.N27_1.CapTrap.before_exit
#print axioms IGBlueprint.Lib.N27_1.CapTrap.bound_before_exit
#print axioms IGBlueprint.Lib.N27_1.CapTrap.inv_cis_w
#print axioms IGBlueprint.Lib.N27_1.CapTrap.cis_w_ne_poleImage
#print axioms IGBlueprint.Lib.N27_1.CapTrap.bound_before_exit_of_start
#print axioms IGBlueprint.Lib.N27_1.CapTrap.tip_zero
#print axioms IGBlueprint.Lib.N27_1.CapTrap.edgeRaw_mem
#print axioms IGBlueprint.Lib.N27_1.MapBack.toNNReal_mul_le
#print axioms IGBlueprint.Lib.N27_1.OpeningLift.continuousAt_inv
#print axioms IGBlueprint.Lib.N27_1.CapExit.exists_tip_lt
#print axioms IGBlueprint.Lib.N27_1.CapExit.zero_not_mem_edge
#print axioms IGBlueprint.Lib.N27_1.CapExit.exit_mem
#print axioms IGBlueprint.Lib.N27_1.CapExit.edge_clock_pos
#print axioms IGBlueprint.Lib.N27_1.CapExit.cis_neg_fracTurn
#print axioms IGBlueprint.Lib.N27_1.CapExit.inward_tip_zero
#print axioms IGBlueprint.Lib.N27_1.CapExit.stop_side_conditions
#print axioms IGBlueprint.Lib.N27_1.CapChain.isCompact_halfBox
#print axioms IGBlueprint.Lib.N27_1.CapChain.exists_capBox_code
#print axioms IGBlueprint.Lib.N27_1.CapChain.side_of_bound
#print axioms IGBlueprint.Lib.N27_1.CapChain.chainState_succ_of_stop
#print axioms IGBlueprint.Lib.N27_1.TipRead.trace_congr
#print axioms IGBlueprint.Lib.N27_1.TipRead.inv_congr
#print axioms IGBlueprint.Lib.N27_1.TipRead.radialInv_eq
#print axioms IGBlueprint.Lib.N27_1.TipRead.cis_eq_of_radialInv
#print axioms IGBlueprint.Lib.N27_1.TipRead.cis_U_eq_of_lt
#print axioms IGBlueprint.Lib.N27_1.TipRead.cis_U_eq_of_le
#print axioms IGBlueprint.Lib.N27_1.TipRead.U_eq_of_prefix
#print axioms IGBlueprint.Lib.N27_1.TipRead.lifted_w_eq
#print axioms IGBlueprint.Lib.N27_1.TipRead.cis_lifted_w_eq
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.rawPrefix_apply
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.prefixFun_pos
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.prefixFun_zero
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.image_rawPrefix
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.time_eq_of_trace_eq
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.match_time
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.eq_of_prefixTo
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.lifted_w_eq_of_prefixTo
#print axioms IGBlueprint.Lib.N27_1.PrefixPath.cis_lifted_w_eq_of_prefixTo
#print axioms IGBlueprint.Lib.N27_1.TipReader.prefixRead_eq_of
#print axioms IGBlueprint.Lib.N27_1.TipReader.measurable_read
#print axioms IGBlueprint.Lib.N27_1.TipReader.recovers_time
#print axioms IGBlueprint.Lib.N27_1.TipReader.recovers_cis_lifted_w
#print axioms IGBlueprint.Lib.N27_1.TipReader.recovers_lifted_w
#print axioms IGBlueprint.Lib.N27_1.ForceUnique.cot_half_anti
#print axioms IGBlueprint.Lib.N27_1.ForceUnique.V_le_of_interior
#print axioms IGBlueprint.Lib.N27_1.ForceUnique.V_eq_of_interior
#print axioms IGBlueprint.Lib.N27_1.ForceUnique.X_eq_of_prefix_interior
#print axioms IGBlueprint.Lib.N27_1.ForceUniqueAE.cotX
#print axioms IGBlueprint.Lib.N27_1.ForceUniqueAE.V_sub_eq
#print axioms IGBlueprint.Lib.N27_1.ForceUniqueAE.intervalIntegrable_cotX
#print axioms IGBlueprint.Lib.N27_1.ForceUniqueAE.mem_uIcc_T
#print axioms IGBlueprint.Lib.N27_1.ForceUniqueAE.V_le_of_integral
#print axioms IGBlueprint.Lib.N27_1.ForceUniqueAE.V_eq_of_integral
#print axioms IGBlueprint.Lib.N27_1.ForceUniqueAE.X_eq_of_prefix_integral
