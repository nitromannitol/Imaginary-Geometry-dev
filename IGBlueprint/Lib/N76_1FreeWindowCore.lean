import IGBlueprint.Lib.N76_1FreeWindowPotential
import IGBlueprint.S76QuantumData
import IGBlueprint.Lib.N76_1VagueLocal
import QuantumZipper.Proofs.Zipper.AreaVarWin
import Mathlib.Topology.PartitionOfUnity

/-!
# Node 76.1 Free-Field Window-Limit Core (Deterministic)

Unified deterministic framework over a proper second-countable metric space `X` with Borel
measure `vol` (covering both planar area `X = ℂ`, `a = γ`, `b = γ^2 / 2` and real boundary
length `X = ℝ`, `a = γ / 2`, `b = γ^2 / 4`):

1. `HasWindowProperty vol D a b c c' Z μ`: continuity of `Z` on `D × (0, ∞)`, local dyadic vague
   limit `μ` on `D`, `diffuseSupport D μ`, and normalized two-step window sup/inf envelope limits
   with constants `c N, c' N → 1`.
2. `hasWindowProperty_of_add_continuous`: deterministic preservation under adding (or subtracting)
   any continuous function `h` on `D` for radii `r ∈ (0, R(x)]` (with `R > 0` continuous on `D`),
   multiplying the limit measure by `exp (a * h)` and preserving `diffuseSupport`.
3. `tendsto_varScale_of_hasWindowProperty`: deterministic variable-radius squeeze
   `lim_{ε ↓ 0} ∫ x in D, f x * qDens a b Z (ε * u x) x ∂vol = ∫ x, f x ∂μ` simultaneously for
   every `f ∈ C_c(D)` and every continuous positive `u` on `D`, plus corollaries `vagueLocal` and
   `dyadicVague`.
4. `coarseRad D x := (1/2) * min 1 (Metric.infDist x Dᶜ)` and its continuity/containment lemmas.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N76_1FreeWindowCore

open N76_1VagueLocal QuantumZipper.E6

section Core

variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Exponential quantum density `M_r(Z, x) = r^b * exp (a * Z x r)`. -/
def qDens (a b : ℝ) (Z : X → ℝ → ℝ) (r : ℝ) (x : X) : ℝ :=
  r ^ b * Real.exp (a * Z x r)

/-- Weighted approximating measure `qMeasure vol D a b Z r` on `D`. -/
def qMeasure (vol : Measure X) (D : Set X) (a b : ℝ) (Z : X → ℝ → ℝ) (r : ℝ) : Measure X :=
  weight (vol.restrict D) (qDens a b Z r)

/-- Supremum of `ofReal (qDens a b Z ρ x)` over the two-step window `[winLo N j, winHi N j]`. -/
def qSupWinENN (a b : ℝ) (Z : X → ℝ → ℝ) (N j : ℕ) (x : X) : ℝ≥0∞ :=
  ⨆ ρ ∈ Icc (winLo N j) (winHi N j), ENNReal.ofReal (qDens a b Z ρ x)

/-- Infimum of `ofReal (qDens a b Z ρ x)` over the two-step window `[winLo N j, winHi N j]`. -/
def qInfWinENN (a b : ℝ) (Z : X → ℝ → ℝ) (N j : ℕ) (x : X) : ℝ≥0∞ :=
  ⨅ ρ ∈ Icc (winLo N j) (winHi N j), ENNReal.ofReal (qDens a b Z ρ x)

theorem winLo_pos (N j : ℕ) : 0 < winLo N j :=
  Real.rpow_pos_of_pos two_pos _

theorem winHi_pos (N j : ℕ) : 0 < winHi N j :=
  Real.rpow_pos_of_pos two_pos _

theorem winLo_lt_winHi {N : ℕ} (hN : 1 ≤ N) (j : ℕ) : winLo N j < winHi N j := by
  unfold winLo winHi
  refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_lt_div_iff_of_pos_right hNpos]
  linarith

theorem tendsto_winHi_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun j : ℕ => winHi N j) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : Tendsto (fun j : ℕ => Real.log 2 * (-(j : ℝ) / N)) atTop atBot := by
    have h1 : Tendsto (fun j : ℕ => (j : ℝ) / N) atTop atTop :=
      Tendsto.atTop_div_const hNpos tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun j : ℕ => -(j : ℝ) / N) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp h1).congr fun j => by simp [neg_div]
    exact Tendsto.const_mul_atBot hlog h2
  exact (Real.tendsto_exp_atBot.comp hexp).congr fun j => by
    simp [winHi, Real.rpow_def_of_pos two_pos]

theorem qDens_nonneg (a b : ℝ) (Z : X → ℝ → ℝ) {r : ℝ} (hr : 0 < r) (x : X) :
    0 ≤ qDens a b Z r x :=
  mul_nonneg (Real.rpow_pos_of_pos hr b).le (Real.exp_pos _).le

theorem continuousOn_qDens {D : Set X} {a b : ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0)) :
    ContinuousOn (fun p : X × ℝ => qDens a b Z p.2 p.1) (D ×ˢ Ioi 0) := by
  unfold qDens
  have hr : ContinuousOn (fun p : X × ℝ => p.2 ^ b) (D ×ˢ Ioi 0) :=
    continuousOn_snd.rpow_const fun p hp => Or.inl (ne_of_gt hp.2)
  exact hr.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hZc))

theorem continuousOn_qDens_fixed {D : Set X} {a b : ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0)) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (qDens a b Z r) D :=
  (continuousOn_qDens hZc).comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, hr⟩

theorem qDens_add_eq (a b : ℝ) {Z Z' : X → ℝ → ℝ} {h : X → ℝ} {x : X} {r : ℝ}
    (heq : Z' x r = Z x r + h x) :
    qDens a b Z' r x = Real.exp (a * h x) * qDens a b Z r x := by
  unfold qDens
  rw [heq, mul_add, Real.exp_add]
  ring

theorem qMeasure_compact_lt_top {vol : Measure X} [IsFiniteMeasureOnCompacts vol]
    {D : Set X} (hDo : IsOpen D) {a b : ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0))
    {K : Set X} (hKc : IsCompact K) (hKD : K ⊆ D) {r : ℝ} (hr : 0 < r) :
    qMeasure vol D a b Z r K < ⊤ := by
  unfold qMeasure weight
  rw [withDensity_apply _ hKc.measurableSet]
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (continuousOn_qDens_fixed hZc hr |>.mono hKD)
  have hle : ∫⁻ x in K, ENNReal.ofReal (qDens a b Z r x) ∂vol.restrict D ≤
      ENNReal.ofReal (max M 0) * vol K := by
    calc ∫⁻ x in K, ENNReal.ofReal (qDens a b Z r x) ∂vol.restrict D
        ≤ ∫⁻ _ in K, ENNReal.ofReal (max M 0) ∂vol.restrict D := by
          refine setLIntegral_mono' hKc.measurableSet fun x hx => ENNReal.ofReal_le_ofReal ?_
          have h1 := hM x hx
          rw [Real.norm_eq_abs] at h1
          exact (le_abs_self _).trans (h1.trans (le_max_left M 0))
      _ = ENNReal.ofReal (max M 0) * (vol.restrict D) K := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (max M 0) * vol K :=
          mul_le_mul_of_nonneg_left (Measure.restrict_le_self K) zero_le
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top)

/-- The unified window-limit / diffuse-support property for a continuous process `Z` on `D × (0, ∞)`. -/
def HasWindowProperty (vol : Measure X) (D : Set X) (a b : ℝ) (c c' : ℕ → ℝ)
    (Z : X → ℝ → ℝ) (μ : Measure X) : Prop :=
  ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0) ∧
  LocalVague D (fun n => qMeasure vol D a b Z ((2 : ℝ) ^ n)⁻¹) μ ∧
  diffuseSupport D μ ∧
  ∀ N : ℕ, 1 ≤ N → ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ D →
    (∀ x, 0 ≤ f x) →
    Tendsto (fun j => ENNReal.ofReal (c N) *
        ∫⁻ x in D, qSupWinENN a b Z N j x * ENNReal.ofReal (f x) ∂vol)
      atTop (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ))) ∧
    Tendsto (fun j => ENNReal.ofReal (c' N) *
        ∫⁻ x in D, qInfWinENN a b Z N j x * ENNReal.ofReal (f x) ∂vol)
      atTop (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ)))

/-- Helper: extending `f * exp (a * h)` by `0` outside `D` produces a test function on `D`. -/
private theorem continuous_mul_exp_extend {D : Set X} (hDo : IsOpen D)
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfD : tsupport f ⊆ D)
    {h : X → ℝ} (hh : ContinuousOn h D) (a : ℝ) :
    let g : X → ℝ := fun x => if x ∈ D then f x * Real.exp (a * h x) else 0
    Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ D ∧
    (∀ x ∈ D, g x = f x * Real.exp (a * h x)) ∧
    (∀ x, 0 ≤ f x → 0 ≤ g x) := by
  intro g
  have hsupp_sub : Function.support g ⊆ tsupport f := by
    intro x hx
    by_contra hnot
    have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport hnot
    apply hx
    by_cases hxD : x ∈ D <;> simp [g, hxD, hfz]
  have htsupp_sub : tsupport g ⊆ tsupport f :=
    closure_minimal hsupp_sub (isClosed_tsupport f)
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ D
    · have h1 : ContinuousOn (fun y => f y * Real.exp (a * h y)) D :=
        hf.continuousOn.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh))
      have h2 : ContinuousAt (fun y => f y * Real.exp (a * h y)) x :=
        h1.continuousAt (hDo.mem_nhds hx)
      refine h2.congr ?_
      filter_upwards [hDo.mem_nhds hx] with y hy
      simp [g, hy]
    · have hnot : x ∉ tsupport f := fun hmem => hx (hfD hmem)
      have hU : (tsupport f)ᶜ ∈ 𝓝 x := (isClosed_tsupport f).isOpen_compl.mem_nhds hnot
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hU] with y hy
      have hfz : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      by_cases hyD : y ∈ D <;> simp [g, hyD, hfz]
  refine ⟨hgc, hfc.of_isClosed_subset (isClosed_tsupport g) htsupp_sub, htsupp_sub.trans hfD,
    fun x hx => by simp [g, hx], fun x hf0 => ?_⟩
  by_cases hxD : x ∈ D
  · simp only [g, hxD, ↓reduceIte]; exact mul_nonneg hf0 (Real.exp_pos _).le
  · simp [g, hxD]

/-- Helper: extending a function continuous on an open set `D` by `0` outside `D` is measurable. -/
private theorem measurable_ite_of_continuousOn {D : Set X} (hDo : IsOpen D) {g : X → ℝ}
    (hg : ContinuousOn g D) : Measurable (fun x => if x ∈ D then g x else 0) := by
  refine measurable_of_isOpen fun s hs => ?_
  have heq : (fun x => if x ∈ D then g x else 0) ⁻¹' s =
      (D ∩ g ⁻¹' s) ∪ (if (0 : ℝ) ∈ s then Dᶜ else ∅) := by
    ext x; by_cases hx : x ∈ D <;> by_cases h0 : (0 : ℝ) ∈ s <;> simp [hx, h0]
  rw [heq]
  refine (hg.isOpen_inter_preimage hDo hs).measurableSet.union ?_
  split_ifs
  · exact hDo.measurableSet.compl
  · exact MeasurableSet.empty

/-- Helper: `∫ x, f x ∂(qMeasure vol D a b Z r) = ∫ x in D, qDens a b Z r x * f x ∂vol`. -/
theorem integral_qMeasure {vol : Measure X} [SFinite vol] {D : Set X} (hDo : IsOpen D)
    {a b : ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0))
    {r : ℝ} (hr : 0 < r) (f : X → ℝ) :
    ∫ x, f x ∂qMeasure vol D a b Z r = ∫ x in D, qDens a b Z r x * f x ∂vol := by
  have hm : Measurable (fun x => if x ∈ D then qDens a b Z r x else 0) :=
    measurable_ite_of_continuousOn hDo (continuousOn_qDens_fixed hZc hr)
  have heq : qMeasure vol D a b Z r =
      (vol.restrict D).withDensity (fun x => ENNReal.ofReal (if x ∈ D then qDens a b Z r x else 0)) := by
    unfold qMeasure weight
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hDo.measurableSet] with x hx
    simp [hx]
  rw [heq, QuantumZipper.GoodSample.integral_withDensity_ofReal hm
    (fun x => by split_ifs; exact qDens_nonneg a b Z hr x; exact le_rfl)]
  refine setIntegral_congr_fun hDo.measurableSet fun x hx => ?_
  simp [hx]

/-- **Deterministic continuous-correction preservation (`008.md` §4).**
If `Z` satisfies `HasWindowProperty` with limit `μ`, `h` is continuous on `D`, `R > 0` is
continuous on `D`, and `Z'` is continuous on `D × (0, ∞)` agreeing with `Z + h` for `r ∈ (0, R x]`,
then `Z'` satisfies `HasWindowProperty` with limit `weight μ (fun x => Real.exp (a * h x))`. -/
theorem hasWindowProperty_of_add_continuous {vol : Measure X} [IsFiniteMeasureOnCompacts vol]
    {D : Set X} (hDo : IsOpen D) {a b : ℝ} {c c' : ℕ → ℝ} {Z Z' : X → ℝ → ℝ} {μ : Measure X}
    (hW : HasWindowProperty vol D a b c c' Z μ)
    (hZ'c : ContinuousOn (fun p : X × ℝ => Z' p.1 p.2) (D ×ˢ Ioi 0))
    {h R : X → ℝ} (hh : ContinuousOn h D) (hRc : ContinuousOn R D) (hRpos : ∀ x ∈ D, 0 < R x)
    (heq : ∀ x ∈ D, ∀ r : ℝ, 0 < r → r ≤ R x → Z' x r = Z x r + h x) :
    HasWindowProperty vol D a b c c' Z' (weight μ (fun x => Real.exp (a * h x))) := by
  rcases hW with ⟨hZc, ⟨hμDc, hμK, hμfin, hμlim⟩, ⟨hμatom, hμpos⟩, hwin⟩
  set w : X → ℝ := fun x => if x ∈ D then Real.exp (a * h x) else 0
  have hwm : Measurable w :=
    measurable_ite_of_continuousOn hDo
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh))
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x => by
    by_cases hx : x ∈ D <;> simp [w, hx, (Real.exp_pos _).le]
  have hwt_eq : weight μ (fun x => Real.exp (a * h x)) = μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
    unfold weight
    refine withDensity_congr_ae ?_
    have hae : ∀ᵐ x ∂μ, x ∈ D := by rw [ae_iff]; exact hμDc
    filter_upwards [hae] with x hx
    simp [w, hx]
  -- Helper: positive lower bound of `R` on any compact `K ⊆ D`
  have hR_min : ∀ K ⊆ D, IsCompact K → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ R x := by
    intro K hKD hKc
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun _ hx => hx.elim⟩
    · obtain ⟨x₀, hx₀K, hx₀min⟩ := hKc.exists_isMinOn hne (hRc.mono hKD)
      exact ⟨R x₀, hRpos x₀ (hKD hx₀K), fun x hx => hx₀min hx⟩
  -- Helper: `∫ f ∂(weight μ ...) = ∫ g ∂μ`
  have hint_wt : ∀ f : X → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ D →
      ∫ x, f x ∂weight μ (fun x => Real.exp (a * h x)) =
        ∫ x, (if x ∈ D then f x * Real.exp (a * h x) else 0) ∂μ := by
    intro f _ _ hfD
    rw [hwt_eq, QuantumZipper.GoodSample.integral_withDensity_ofReal hwm hw_nonneg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ D <;> simp [w, hx, mul_comm]
  refine ⟨hZ'c, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- `μ' Dᶜ = 0`
    rw [hwt_eq, withDensity_apply _ hDo.measurableSet.compl]
    exact setLIntegral_measure_zero Dᶜ _ hμDc
  · -- compact finiteness of `μ'`
    intro K hKD hKc
    rw [hwt_eq, withDensity_apply _ hKc.measurableSet]
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh)).mono hKD)
    have hle : ∫⁻ x in K, ENNReal.ofReal (w x) ∂μ ≤ ENNReal.ofReal (max M 0) * μ K := by
      calc ∫⁻ x in K, ENNReal.ofReal (w x) ∂μ
          ≤ ∫⁻ _ in K, ENNReal.ofReal (max M 0) ∂μ := by
            refine setLIntegral_mono' hKc.measurableSet fun x hx => ENNReal.ofReal_le_ofReal ?_
            simp only [w, hKD hx, ↓reduceIte]
            have h1 := hM x hx; rw [Real.norm_eq_abs] at h1
            exact (le_abs_self _).trans (h1.trans (le_max_left M 0))
        _ = ENNReal.ofReal (max M 0) * μ K := by rw [setLIntegral_const]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hμK K hKD hKc))
  · -- eventual compact finiteness of dyadic `qMeasure` for `Z'`
    intro K hKD hKc
    exact Eventually.of_forall fun n =>
      qMeasure_compact_lt_top hDo hZ'c hKc hKD (inv_pos.2 (pow_pos two_pos n))
  · -- dyadic vague convergence for `Z'`
    intro f hf hfc hfD
    rw [hint_wt f hf hfc hfD]
    obtain ⟨hgc, hgs, hgD, hgval, -⟩ := continuous_mul_exp_extend hDo hf hfc hfD hh a
    set g : X → ℝ := fun x => if x ∈ D then f x * Real.exp (a * h x) else 0
    obtain ⟨δ, hδ, hRδ⟩ := hR_min (tsupport f) hfD hfc
    have hev : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ n)⁻¹ ≤ δ :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually
        (Iic_mem_nhds hδ)
    refine (hμlim g hgc hgs hgD).congr' ?_
    filter_upwards [hev] with n hn
    have hr : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := inv_pos.2 (pow_pos two_pos n)
    rw [integral_qMeasure hDo hZ'c hr, integral_qMeasure hDo hZc hr]
    refine setIntegral_congr_fun hDo.measurableSet fun x hx => ?_
    by_cases hxf : x ∈ tsupport f
    · rw [qDens_add_eq a b (heq x hx _ hr (hn.trans (hRδ x hxf))), hgval x hx]
      ring
    · have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport hxf
      simp [g, hx, hfz]
  · -- atomlessness of `μ'`
    intro x
    rw [hwt_eq, withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero {x} _ (hμatom x)
  · -- positivity on nonempty open subsets of `D`
    intro B hBD hBo hBne
    obtain ⟨x₀, hx₀B⟩ := hBne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hBo x₀ hx₀B
    set r₀ := ε / 2
    have hr₀ : 0 < r₀ := by positivity
    have hclB : Metric.closedBall x₀ r₀ ⊆ B := fun y hy =>
      hball (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by dsimp [r₀]; linarith))
    have hclD : Metric.closedBall x₀ r₀ ⊆ D := hclB.trans hBD
    have hcomp : IsCompact (Metric.closedBall x₀ r₀) := isCompact_closedBall x₀ r₀
    obtain ⟨xm, hxm, hxmin⟩ := hcomp.exists_isMinOn ⟨x₀, Metric.mem_closedBall_self hr₀.le⟩
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hh)).mono hclD)
    set m := Real.exp (a * h xm)
    have hmpos : 0 < m := Real.exp_pos _
    have hball_pos : 0 < μ (Metric.ball x₀ r₀) :=
      hμpos _ (Metric.ball_subset_closedBall.trans hclD) Metric.isOpen_ball
        ⟨x₀, Metric.mem_ball_self hr₀⟩
    have hle : ENNReal.ofReal m * μ (Metric.ball x₀ r₀) ≤
        weight μ (fun x => Real.exp (a * h x)) B := by
      rw [hwt_eq, withDensity_apply _ hBo.measurableSet]
      calc ENNReal.ofReal m * μ (Metric.ball x₀ r₀)
          = ∫⁻ _ in Metric.ball x₀ r₀, ENNReal.ofReal m ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Metric.ball x₀ r₀, ENNReal.ofReal (w x) ∂μ := by
            refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx => ?_
            have hxcl : x ∈ Metric.closedBall x₀ r₀ := Metric.ball_subset_closedBall hx
            simp only [w, hclD hxcl, ↓reduceIte]
            exact ENNReal.ofReal_le_ofReal (hxmin hxcl)
        _ ≤ ∫⁻ x in B, ENNReal.ofReal (w x) ∂μ :=
            lintegral_mono_set (Metric.ball_subset_closedBall.trans hclB)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hmpos).ne' hball_pos.ne') hle
  · -- window sup/inf envelope limits for `Z'`
    intro N hN f hf hfc hfD hf0
    rw [hint_wt f hf hfc hfD]
    obtain ⟨hgc, hgs, hgD, hgval, hg0⟩ := continuous_mul_exp_extend hDo hf hfc hfD hh a
    set g : X → ℝ := fun x => if x ∈ D then f x * Real.exp (a * h x) else 0
    obtain ⟨δ, hδ, hRδ⟩ := hR_min (tsupport f) hfD hfc
    have hev : ∀ᶠ j : ℕ in atTop, winHi N j ≤ δ :=
      (tendsto_winHi_zero hN).eventually (Iic_mem_nhds hδ)
    have hsup_eq : ∀ᶠ j : ℕ in atTop,
        ∫⁻ x in D, qSupWinENN a b Z' N j x * ENNReal.ofReal (f x) ∂vol =
        ∫⁻ x in D, qSupWinENN a b Z N j x * ENNReal.ofReal (g x) ∂vol := by
      filter_upwards [hev] with j hj
      refine setLIntegral_congr_fun hDo.measurableSet fun x hx => ?_
      by_cases hxf : x ∈ tsupport f
      · rw [hgval x hx, ENNReal.ofReal_mul (hf0 x)]
        have hq : qSupWinENN a b Z' N j x =
            ENNReal.ofReal (Real.exp (a * h x)) * qSupWinENN a b Z N j x := by
          unfold qSupWinENN
          rw [ENNReal.mul_iSup]
          refine iSup_congr fun ρ => ?_
          rw [ENNReal.mul_iSup]
          refine iSup_congr fun hρ => ?_
          have hρpos : 0 < ρ := lt_of_lt_of_le (winLo_pos N j) hρ.1
          have hρR : ρ ≤ R x := hρ.2.trans (hj.trans (hRδ x hxf))
          rw [qDens_add_eq a b (heq x hx ρ hρpos hρR), ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [hq]; ring
      · have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport hxf
        simp [g, hx, hfz]
    have hinf_eq : ∀ᶠ j : ℕ in atTop,
        ∫⁻ x in D, qInfWinENN a b Z' N j x * ENNReal.ofReal (f x) ∂vol =
        ∫⁻ x in D, qInfWinENN a b Z N j x * ENNReal.ofReal (g x) ∂vol := by
      filter_upwards [hev] with j hj
      refine setLIntegral_congr_fun hDo.measurableSet fun x hx => ?_
      by_cases hxf : x ∈ tsupport f
      · rw [hgval x hx, ENNReal.ofReal_mul (hf0 x)]
        have hq : qInfWinENN a b Z' N j x =
            ENNReal.ofReal (Real.exp (a * h x)) * qInfWinENN a b Z N j x := by
          unfold qInfWinENN
          have hpos : ENNReal.ofReal (Real.exp (a * h x)) ≠ 0 :=
            (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          have htop : ENNReal.ofReal (Real.exp (a * h x)) ≠ ⊤ := ENNReal.ofReal_ne_top
          have hmul_iInf : ∀ {ι : Type} (hι : Nonempty ι) (f : ι → ℝ≥0∞),
              ENNReal.ofReal (Real.exp (a * h x)) * (⨅ i, f i) =
                ⨅ i, ENNReal.ofReal (Real.exp (a * h x)) * f i := by
            intro ι _ f
            refine le_antisymm (le_iInf fun i => mul_le_mul_of_nonneg_left (iInf_le f i) zero_le) ?_
            rw [mul_comm (ENNReal.ofReal (Real.exp (a * h x))),
                ← ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl htop)]
            refine le_iInf fun i => ?_
            rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl htop), mul_comm (f i)]
            exact iInf_le (fun j => ENNReal.ofReal (Real.exp (a * h x)) * f j) i
          have hne_Icc : Nonempty ↥(Icc (winLo N j) (winHi N j)) :=
            ⟨⟨winLo N j, le_rfl, (winLo_lt_winHi hN j).le⟩⟩
          rw [iInf_subtype', iInf_subtype',
              hmul_iInf hne_Icc (fun ρ : ↥(Icc (winLo N j) (winHi N j)) => ENNReal.ofReal (qDens a b Z (↑ρ) x))]
          refine iInf_congr fun ρ => ?_
          have hρpos : 0 < ρ.1 := lt_of_lt_of_le (winLo_pos N j) ρ.2.1
          have hρR : ρ.1 ≤ R x := ρ.2.2.trans (hj.trans (hRδ x hxf))
          rw [qDens_add_eq a b (heq x hx ρ.1 hρpos hρR), ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [hq]; ring
      · have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport hxf
        simp [g, hx, hfz]
    obtain ⟨hws, hwi⟩ := hwin N hN g hgc hgs hgD (fun x => hg0 x (hf0 x))
    exact ⟨hws.congr' (hsup_eq.mono fun j hj => by dsimp only; rw [← hj]),
      hwi.congr' (hinf_eq.mono fun j hj => by dsimp only; rw [← hj])⟩

/-- **Deterministic variable-radius squeeze for nonnegative tests (`008.md` §6 (5)).**
On a single sample satisfying `HasWindowProperty`, for EVERY nonnegative `f ∈ C_c(D)` and EVERY
continuous positive `u` on `D`,
`lim_{ε ↓ 0} ∫ x in D, f x * qDens a b Z (ε * u x) x ∂vol = ∫ x, f x ∂μ`. -/
theorem tendsto_varScale_nonneg_of_hasWindowProperty {vol : Measure X} [IsFiniteMeasureOnCompacts vol]
    {D : Set X} (hDo : IsOpen D) {a b : ℝ} {c c' : ℕ → ℝ} {Z : X → ℝ → ℝ} {μ : Measure X}
    (hW : HasWindowProperty vol D a b c c' Z μ)
    (hc : Tendsto c atTop (𝓝 1)) (hc' : Tendsto c' atTop (𝓝 1))
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfD : tsupport f ⊆ D)
    (hf0 : ∀ x, 0 ≤ f x)
    {u : X → ℝ} (hu : ContinuousOn u D) (hupos : ∀ x ∈ D, 0 < u x) :
    Tendsto (fun ε : ℝ => ∫ x in D, f x * qDens a b Z (ε * u x) x ∂vol)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  rcases hW with ⟨hZc, ⟨hμDc, hμK, -, -⟩, -, hwin⟩
  set L : ℝ := ∫ x, f x ∂μ
  have hL0 : 0 ≤ L := integral_nonneg hf0
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Choose `N ≥ 1` with `c N > 0`, `c' N > 0` and `(L + η/4) / c N < L + η` and `(L - η/4) / c' N > L - η`
  have hN_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ 0 < c N ∧ 0 < c' N ∧
      L / c N < L + η / 2 ∧ L - η / 2 < L / c' N := by
    have h1 : Tendsto (fun N => L / c N) atTop (𝓝 L) := by
      have h : Tendsto (fun N => L / c N) atTop (𝓝 (L / 1)) :=
        Tendsto.div (f := fun _ => L) tendsto_const_nhds hc one_ne_zero
      rwa [div_one] at h
    have h2 : Tendsto (fun N => L / c' N) atTop (𝓝 L) := by
      have h : Tendsto (fun N => L / c' N) atTop (𝓝 (L / 1)) :=
        Tendsto.div (f := fun _ => L) tendsto_const_nhds hc' one_ne_zero
      rwa [div_one] at h
    filter_upwards [eventually_ge_atTop 1, hc.eventually (Ioi_mem_nhds zero_lt_one),
      hc'.eventually (Ioi_mem_nhds zero_lt_one),
      h1.eventually (gt_mem_nhds (by linarith : L < L + η / 2)),
      h2.eventually (lt_mem_nhds (by linarith : L - η / 2 < L))] with N h1' h2' h3' h4' h5'
    exact ⟨h1', h2', h3', h4', h5'⟩
  obtain ⟨N, hN, hcN, hc'N, hLhi, hLlo⟩ := hN_ev.exists
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- Cover `K := tsupport f` by the open bands `O_l := {x ∈ D | 2^{-l/(2N)} < u x < 2^{-(l-2)/(2N)}}`
  set K : Set X := tsupport f
  let O : ℤ → Set X := fun l =>
    {x ∈ D | (2 : ℝ) ^ (-(l : ℝ) / (2 * N)) < u x ∧ u x < (2 : ℝ) ^ (-((l : ℝ) - 2) / (2 * N))}
  have hOo : ∀ l : ℤ, IsOpen (O l) := fun l => by
    have h1 : IsOpen {x ∈ D | (2 : ℝ) ^ (-(l : ℝ) / (2 * N)) < u x} :=
      hu.isOpen_inter_preimage hDo isOpen_Ioi
    have h2 : IsOpen {x ∈ D | u x < (2 : ℝ) ^ (-((l : ℝ) - 2) / (2 * N))} :=
      hu.isOpen_inter_preimage hDo isOpen_Iio
    have heq : O l = {x ∈ D | (2 : ℝ) ^ (-(l : ℝ) / (2 * N)) < u x} ∩
        {x ∈ D | u x < (2 : ℝ) ^ (-((l : ℝ) - 2) / (2 * N))} := by
      ext x; simp only [O, mem_inter_iff, mem_setOf_eq]; tauto
    rw [heq]; exact h1.inter h2
  have hOcov : K ⊆ ⋃ l : ℤ, O l := by
    intro x hx
    have hxD : x ∈ D := hfD hx
    have hux : 0 < u x := hupos x hxD
    set a0 : ℝ := -(2 * N : ℝ) * Real.logb 2 (u x)
    let l : ℤ := ⌊a0⌋ + 1
    refine mem_iUnion.2 ⟨l, hxD, ?_, ?_⟩
    · have hl : a0 < (l : ℝ) := by exact_mod_cast Int.lt_floor_add_one a0
      have hlog : -(l : ℝ) / (2 * N) < Real.logb 2 (u x) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
        have : -(l : ℝ) < -a0 := by linarith
        simpa [a0, mul_comm] using this
      calc (2 : ℝ) ^ (-(l : ℝ) / (2 * N))
          < (2 : ℝ) ^ (Real.logb 2 (u x)) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog
        _ = u x := Real.rpow_logb two_pos (by norm_num) hux
    · have hl : (l : ℝ) - 1 ≤ a0 := by
        have := Int.floor_le a0
        push_cast [l]; linarith
      have hlog : Real.logb 2 (u x) < -((l : ℝ) - 2) / (2 * N) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
        have : -a0 < -((l : ℝ) - 2) := by linarith
        simpa [a0, mul_comm] using this
      calc u x = (2 : ℝ) ^ (Real.logb 2 (u x)) := (Real.rpow_logb two_pos (by norm_num) hux).symm
        _ < (2 : ℝ) ^ (-((l : ℝ) - 2) / (2 * N)) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog
  -- Finite subcover of compact `K` and continuous partition of unity subordinate to it!
  obtain ⟨S, hSK⟩ := hfc.elim_finite_subcover O hOo hOcov
  let eS := S.equivFin
  have hSK' : K ⊆ ⋃ i : Fin S.card, O (eS.symm i).1 := fun x hx => by
    obtain ⟨l, hlS, hxl⟩ := mem_iUnion₂.1 (hSK hx)
    exact mem_iUnion.2 ⟨eS ⟨l, hlS⟩, by simpa [eS] using hxl⟩
  obtain ⟨ρfin, hρfin_sub, hρfin_sum, hρfin_Icc, -⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun i : Fin S.card => hOo (eS.symm i).1) hfc hSK'
  let ρ : S → C(X, ℝ) := fun l => ρfin (eS l)
  have hρsub : ∀ l : S, tsupport (ρ l) ⊆ O l.1 := fun l => by
    have h := hρfin_sub (eS l); simpa [ρ, eS] using h
  have hρsum : ∀ {x}, x ∈ K → ∑ l : S, ρ l x = 1 := fun {x} hx => by
    have h := hρfin_sum hx
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, Pi.one_apply] at h
    simpa [ρ] using (Equiv.sum_comp eS (fun i : Fin S.card => ρfin i x)).trans h
  have hρnonneg : ∀ (l : S) (x : X), 0 ≤ ρ l x := fun l x => (hρfin_Icc (eS l) x).1
  -- For each piece `l : S`, define `f_l x := ρ l x * f x`
  let fi : S → X → ℝ := fun l x => ρ l x * f x
  have hfi : ∀ l : S, Continuous (fi l) ∧ HasCompactSupport (fi l) ∧ tsupport (fi l) ⊆ O l.1 ∧
      (∀ x, 0 ≤ fi l x) := fun l => by
    have h1 : Continuous (fi l) := (ρ l).continuous.mul hf
    have h2 : HasCompactSupport (fi l) := hfc.mul_left
    have h3 : tsupport (fi l) ⊆ O l.1 :=
      (tsupport_mul_subset_left (f := ρ l) (g := f)).trans (hρsub l)
    have h4 : ∀ x, 0 ≤ fi l x := fun x => mul_nonneg (hρnonneg l x) (hf0 x)
    exact ⟨h1, h2, h3, h4⟩
  have hfi_sum : ∀ x, ∑ l : S, fi l x = f x := fun x => by
    by_cases hx : x ∈ K
    · simp only [fi, ← Finset.sum_mul, hρsum hx, one_mul]
    · have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [fi, hfz]
  have hL_sum : ∑ l : S, ∫ x, fi l x ∂μ = L := by
    rw [← integral_finset_sum]
    · simp only [hfi_sum]; rfl
    · intro l _
      exact integrable_of_testFun (hfi l).1 (hfi l).2.1
        (hμK _ ((hfi l).2.2.1.trans fun _ hx => hx.1) (hfi l).2.1)
  -- Per-piece window convergence gives uniform thresholds `J₀`
  have hpiece : ∀ l : S,
      Tendsto (fun j => ENNReal.ofReal (c N) *
          ∫⁻ x in D, qSupWinENN a b Z N j x * ENNReal.ofReal (fi l x) ∂vol)
        atTop (𝓝 (ENNReal.ofReal (∫ x, fi l x ∂μ))) ∧
      Tendsto (fun j => ENNReal.ofReal (c' N) *
          ∫⁻ x in D, qInfWinENN a b Z N j x * ENNReal.ofReal (fi l x) ∂vol)
        atTop (𝓝 (ENNReal.ofReal (∫ x, fi l x ∂μ))) := fun l =>
    hwin N hN (fi l) (hfi l).1 (hfi l).2.1 ((hfi l).2.2.1.trans fun _ hx => hx.1) (hfi l).2.2.2
  -- Extract a single `J₀ : ℕ` so that for all `l : S` and `j ≥ J₀`, both upper and lower bounds hold
  set mS : ℕ := max 1 S.card
  have hmSpos : (0 : ℝ) < mS := by positivity
  set δu : ℝ := (η / 2 * c N) / (2 * mS)
  set δl : ℝ := (η / 2 * c' N) / (2 * mS)
  have hδu : 0 < δu := by positivity
  have hδl : 0 < δl := by positivity
  have hJ_each : ∀ l : S, ∃ J : ℕ, ∀ j ≥ J,
      ENNReal.ofReal (c N) * ∫⁻ x in D, qSupWinENN a b Z N j x * ENNReal.ofReal (fi l x) ∂vol ≤
        ENNReal.ofReal (∫ x, fi l x ∂μ + δu) ∧
      ENNReal.ofReal (∫ x, fi l x ∂μ - δl) ≤
        ENNReal.ofReal (c' N) * ∫⁻ x in D, qInfWinENN a b Z N j x * ENNReal.ofReal (fi l x) ∂vol := by
    intro l
    have h1 := (hpiece l).1.eventually (Iic_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff (show 0 < ∫ x, fi l x ∂μ + δu by
      have hnn : 0 ≤ ∫ x, fi l x ∂μ := integral_nonneg fun x => (hfi l).2.2.2 x
      linarith)).2 (by linarith)))
    have h2 : ∀ᶠ j in atTop, ENNReal.ofReal (∫ x, fi l x ∂μ - δl) ≤
        ENNReal.ofReal (c' N) * ∫⁻ x in D, qInfWinENN a b Z N j x * ENNReal.ofReal (fi l x) ∂vol := by
      by_cases hneg : ∫ x, fi l x ∂μ - δl ≤ 0
      · exact Eventually.of_forall fun _ => by rw [ENNReal.ofReal_of_nonpos hneg]; exact zero_le
      · push_neg at hneg
        exact (hpiece l).2.eventually (Ici_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff
          (show 0 < ∫ x, fi l x ∂μ by linarith)).2 (by linarith)))
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (h1.and h2)
    exact ⟨J, hJ⟩
  choose Jf hJf using hJ_each
  set J₀ : ℕ := Finset.univ.sup Jf
  set B : ℕ := (∑ l : S, l.1.natAbs) + 2 * J₀ + 4
  have hl_bound : ∀ l : S, -(B : ℤ) ≤ l.1 - 2 * J₀ - 2 := fun l => by
    have h1 : l.1.natAbs ≤ ∑ l' : S, l'.1.natAbs :=
      Finset.single_le_sum (f := fun l' : S => l'.1.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : -(l.1.natAbs : ℤ) ≤ l.1 := by cases l.1 <;> simp <;> omega
    omega
  -- Choose `ε₀ = 2^{-B / (2N)} ∈ (0, 1]`
  set ε₀ : ℝ := (2 : ℝ) ^ (-(B : ℝ) / (2 * N))
  have hε₀pos : 0 < ε₀ := Real.rpow_pos_of_pos two_pos _
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨ε₀, hε₀pos, fun ε hεd hεpos => ?_⟩)
  have hεlt : ε < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos] at hεd; exact hεd
  have hεle1 : ε ≤ 1 := by
    refine hεlt.le.trans ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg B)) (by positivity))
  -- Define `n := ⌊-(2N) log₂ ε⌋₊`; then `B ≤ n` and `2^{-(n+1)/(2N)} < ε ≤ 2^{-n/(2N)}`
  have hlog_ge : (B : ℝ) ≤ -(2 * N : ℝ) * Real.logb 2 ε := by
    have h1 : Real.logb 2 ε < -(B : ℝ) / (2 * N) := by
      calc Real.logb 2 ε < Real.logb 2 ε₀ := Real.logb_lt_logb one_lt_two hεpos hεlt
        _ = -(B : ℝ) / (2 * N) := Real.logb_rpow two_pos (by norm_num)
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)).1 h1
    linarith
  set n : ℕ := ⌊-(2 * N : ℝ) * Real.logb 2 ε⌋₊
  have hBn : B ≤ n := Nat.le_floor hlog_ge
  have hn_le : (n : ℝ) ≤ -(2 * N : ℝ) * Real.logb 2 ε := Nat.floor_le (by linarith)
  have hn_lt : -(2 * N : ℝ) * Real.logb 2 ε < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hε_lo : (2 : ℝ) ^ (-((n : ℝ) + 1) / (2 * N)) < ε := by
    have hlog : -((n : ℝ) + 1) / (2 * N) < Real.logb 2 ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * N)]; linarith
    calc (2 : ℝ) ^ (-((n : ℝ) + 1) / (2 * N))
        < (2 : ℝ) ^ (Real.logb 2 ε) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog
      _ = ε := Real.rpow_logb two_pos (by norm_num) hεpos
  have hε_hi : ε ≤ (2 : ℝ) ^ (-(n : ℝ) / (2 * N)) := by
    have hlog : Real.logb 2 ε ≤ -(n : ℝ) / (2 * N) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)]; linarith
    calc ε = (2 : ℝ) ^ (Real.logb 2 ε) := (Real.rpow_logb two_pos (by norm_num) hεpos).symm
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / (2 * N)) := Real.rpow_le_rpow_of_exponent_le one_le_two hlog
  -- For each `l : S`, set `j_l := ((n + l - 2) / 2).toNat ≥ J₀` and sandwich `ε * u x ∈ [winLo, winHi]`
  have hpiece_sand : ∀ l : S,
      let j : ℕ := (((n : ℤ) + l.1 - 2) / 2).toNat
      J₀ ≤ j ∧ ∀ x ∈ O l.1, ε * u x ∈ Icc (winLo N j) (winHi N j) := by
    intro l
    set m : ℤ := (n : ℤ) + l.1 - 2
    have hm_ge : (2 * J₀ : ℤ) ≤ m := by
      have h1 := hl_bound l
      have h2 : (B : ℤ) ≤ (n : ℤ) := by exact_mod_cast hBn
      omega
    set j : ℕ := (m / 2).toNat
    have hj_eq : (j : ℤ) = m / 2 := Int.toNat_of_nonneg (by omega)
    have hj_ge : J₀ ≤ j := by omega
    have h2j_le : (2 * j : ℤ) ≤ m := by omega
    have hm_le : m ≤ (2 * j + 1 : ℤ) := by omega
    refine ⟨hj_ge, fun x hx => ?_⟩
    have hux : 0 < u x := hupos x hx.1
    constructor
    · -- `winLo N j ≤ ε * u x`
      have h1 : (2 : ℝ) ^ (-((j : ℝ) + 2) / N) ≤ (2 : ℝ) ^ (-((n : ℝ) + 1) / (2 * N)) *
          (2 : ℝ) ^ (-(l.1 : ℝ) / (2 * N)) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hle_R : (m : ℝ) + 3 ≤ 2 * (j : ℝ) + 4 := by
          have : m + 3 ≤ 2 * (j : ℤ) + 4 := by omega
          exact_mod_cast this
        have hsum : -((n : ℝ) + 1) / (2 * N) + -(l.1 : ℝ) / (2 * N) = -((m : ℝ) + 3) / (2 * N) := by
          have hmR : (m : ℝ) = (n : ℝ) + (l.1 : ℝ) - 2 := by exact_mod_cast (rfl : m = (n : ℤ) + l.1 - 2)
          rw [hmR]; ring
        rw [hsum]
        have hrew : -((j : ℝ) + 2) / N = -(2 * (j : ℝ) + 4) / (2 * N) := by field_simp [hNpos.ne']; ring
        rw [hrew, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * N)]
        linarith
      exact h1.trans (mul_le_mul hε_lo.le hx.2.1.le (Real.rpow_pos_of_pos two_pos _).le hεpos.le)
    · -- `ε * u x ≤ winHi N j`
      have h1 : (2 : ℝ) ^ (-(n : ℝ) / (2 * N)) * (2 : ℝ) ^ (-((l.1 : ℝ) - 2) / (2 * N)) ≤
          (2 : ℝ) ^ (-(j : ℝ) / N) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hle_R : 2 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2j_le
        have hsum : -(n : ℝ) / (2 * N) + -((l.1 : ℝ) - 2) / (2 * N) = -(m : ℝ) / (2 * N) := by
          have hmR : (m : ℝ) = (n : ℝ) + (l.1 : ℝ) - 2 := by exact_mod_cast (rfl : m = (n : ℤ) + l.1 - 2)
          rw [hmR]; ring
        rw [hsum]
        have hrew : -(j : ℝ) / N = -(2 * (j : ℝ)) / (2 * N) := by field_simp [hNpos.ne']
        rw [hrew, div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * N)]
        linarith
      exact (mul_le_mul hε_hi hx.2.2.le hux.le (Real.rpow_pos_of_pos two_pos _).le).trans h1
  -- Convert the real integral `∫ x in D, f x * qDens a b Z (ε * u x) x ∂vol` to `ENNReal`!
  have hcont_prod : ContinuousOn (fun x => f x * qDens a b Z (ε * u x) x) D := by
    have hq : ContinuousOn (fun x => qDens a b Z (ε * u x) x) D :=
      (continuousOn_qDens hZc).comp (continuousOn_id.prodMk (continuousOn_const.mul hu))
        fun x hx => ⟨hx, mul_pos hεpos (hupos x hx)⟩
    exact hf.continuousOn.mul hq
  have hint_f : IntegrableOn (fun x => f x * qDens a b Z (ε * u x) x) D vol := by
    have hK_int : IntegrableOn (fun x => f x * qDens a b Z (ε * u x) x) K vol :=
      (hcont_prod.mono hfD).integrableOn_compact hfc
    have hsub : Function.support (fun x => f x * qDens a b Z (ε * u x) x) ⊆ K := fun x hx =>
      subset_tsupport f fun hfz => hx (by simp [hfz])
    have heq_set : IntegrableOn (fun x => f x * qDens a b Z (ε * u x) x) D vol ↔
        IntegrableOn (fun x => f x * qDens a b Z (ε * u x) x) K vol := by
      refine ⟨fun h => h.mono_set hfD, fun h => ?_⟩
      have h1 : Integrable (K.indicator (fun x => f x * qDens a b Z (ε * u x) x)) vol :=
        (integrable_indicator_iff hfc.measurableSet).2 h
      have h2 : Integrable (D.indicator (fun x => f x * qDens a b Z (ε * u x) x)) vol := by
        refine h1.congr (Eventually.of_forall fun x => ?_)
        by_cases hxK : x ∈ K
        · simp [hxK, hfD hxK]
        · have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport hxK
          by_cases hxD : x ∈ D <;> simp [hxK, hxD, hfz]
      exact (integrable_indicator_iff hDo.measurableSet).1 h2
    exact heq_set.mpr hK_int
  have hnonneg_f : ∀ x ∈ D, 0 ≤ f x * qDens a b Z (ε * u x) x := fun x hx =>
    mul_nonneg (hf0 x) (qDens_nonneg a b Z (mul_pos hεpos (hupos x hx)) x)
  set Iε : ℝ := ∫ x in D, f x * qDens a b Z (ε * u x) x ∂vol
  have hIε_nonneg : 0 ≤ Iε := setIntegral_nonneg hDo.measurableSet hnonneg_f
  have hIε_ofReal : ENNReal.ofReal Iε =
      ∫⁻ x in D, ENNReal.ofReal (f x * qDens a b Z (ε * u x) x) ∂vol :=
    ofReal_integral_eq_lintegral_ofReal hint_f
      ((ae_restrict_iff' hDo.measurableSet).2 (Eventually.of_forall hnonneg_f))
  -- Split `ENNReal.ofReal Iε` into the finite sum over `l : S`
  have hsum_lint : ∫⁻ x in D, ENNReal.ofReal (f x * qDens a b Z (ε * u x) x) ∂vol =
      ∑ l : S, ∫⁻ x in D, ENNReal.ofReal (fi l x * qDens a b Z (ε * u x) x) ∂vol := by
    have hpt : ∀ x ∈ D, ENNReal.ofReal (f x * qDens a b Z (ε * u x) x) =
        ∑ l : S, ENNReal.ofReal (fi l x * qDens a b Z (ε * u x) x) := fun x hx => by
      rw [← hfi_sum x, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun l _ =>
        mul_nonneg ((hfi l).2.2.2 x) (qDens_nonneg a b Z (mul_pos hεpos (hupos x hx)) x)]
    rw [setLIntegral_congr_fun hDo.measurableSet hpt, lintegral_finsetSum']
    intro l _
    have hc_l : ContinuousOn (fun x => fi l x * qDens a b Z (ε * u x) x) D :=
      (hfi l).1.continuousOn.mul ((continuousOn_qDens hZc).comp
        (continuousOn_id.prodMk (continuousOn_const.mul hu)) fun x hx => ⟨hx, mul_pos hεpos (hupos x hx)⟩)
    exact (ENNReal.continuous_ofReal.comp_continuousOn hc_l).aemeasurable hDo.measurableSet
  -- Upper bound via `qSupWinENN`
  have hup_ENN : ENNReal.ofReal (c N) * ENNReal.ofReal Iε ≤
      ENNReal.ofReal (L + S.card * δu) := by
    rw [hIε_ofReal, hsum_lint, Finset.mul_sum]
    have hle_sum : ∑ l : S, ENNReal.ofReal (c N) *
        ∫⁻ x in D, ENNReal.ofReal (fi l x * qDens a b Z (ε * u x) x) ∂vol ≤
        ∑ l : S, ENNReal.ofReal (∫ x, fi l x ∂μ + δu) := by
      refine Finset.sum_le_sum fun l _ => ?_
      obtain ⟨hj_ge, hmem⟩ := hpiece_sand l
      set j := (((n : ℤ) + l.1 - 2) / 2).toNat
      have hj_le : Jf l ≤ j := (Finset.le_sup (Finset.mem_univ l)).trans hj_ge
      have hmono : ∫⁻ x in D, ENNReal.ofReal (fi l x * qDens a b Z (ε * u x) x) ∂vol ≤
          ∫⁻ x in D, qSupWinENN a b Z N j x * ENNReal.ofReal (fi l x) ∂vol := by
        refine setLIntegral_mono' hDo.measurableSet fun x hx => ?_
        by_cases hxl : x ∈ O l.1
        · rw [mul_comm, ENNReal.ofReal_mul (qDens_nonneg a b Z (mul_pos hεpos (hupos x hx)) x)]
          exact mul_le_mul_of_nonneg_right (le_iSup₂_of_le (ε * u x) (hmem x hxl) le_rfl) zero_le
        · have hfz : fi l x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxl ((hfi l).2.2.1 hm)
          simp [hfz]
      exact (mul_le_mul_of_nonneg_left hmono zero_le).trans (hJf l j hj_le).1
    refine hle_sum.trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => by
      have hnn : 0 ≤ ∫ x, fi l x ∂μ := integral_nonneg fun x => (hfi l).2.2.2 x
      linarith]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, hL_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  -- Lower bound via `qInfWinENN`
  have hlo_ENN : ENNReal.ofReal (L - S.card * δl) ≤
      ENNReal.ofReal (c' N) * ENNReal.ofReal Iε := by
    rw [hIε_ofReal, hsum_lint, Finset.mul_sum]
    have hge_sum : ∑ l : S, ENNReal.ofReal (∫ x, fi l x ∂μ - δl) ≤
        ∑ l : S, ENNReal.ofReal (c' N) *
          ∫⁻ x in D, ENNReal.ofReal (fi l x * qDens a b Z (ε * u x) x) ∂vol := by
      refine Finset.sum_le_sum fun l _ => ?_
      obtain ⟨hj_ge, hmem⟩ := hpiece_sand l
      set j := (((n : ℤ) + l.1 - 2) / 2).toNat
      have hj_le : Jf l ≤ j := (Finset.le_sup (Finset.mem_univ l)).trans hj_ge
      have hmono : ∫⁻ x in D, qInfWinENN a b Z N j x * ENNReal.ofReal (fi l x) ∂vol ≤
          ∫⁻ x in D, ENNReal.ofReal (fi l x * qDens a b Z (ε * u x) x) ∂vol := by
        refine setLIntegral_mono' hDo.measurableSet fun x hx => ?_
        by_cases hxl : x ∈ O l.1
        · rw [mul_comm (fi l x), ENNReal.ofReal_mul (qDens_nonneg a b Z (mul_pos hεpos (hupos x hx)) x)]
          exact mul_le_mul_of_nonneg_right (iInf₂_le (ε * u x) (hmem x hxl)) zero_le
        · have hfz : fi l x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxl ((hfi l).2.2.1 hm)
          simp [hfz]
      exact (hJf l j hj_le).2.trans (mul_le_mul_of_nonneg_left hmono zero_le)
    refine le_trans ?_ hge_sum
    have hsum_le : ENNReal.ofReal (L - S.card * δl) =
        ENNReal.ofReal (∑ l : S, (∫ x, fi l x ∂μ - δl)) := by
      congr 1
      rw [Finset.sum_sub_distrib, hL_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [hsum_le]
    have hofReal_sum : ∀ (t : Finset S) (g : S → ℝ),
        ENNReal.ofReal (∑ l ∈ t, g l) ≤ ∑ l ∈ t, ENNReal.ofReal (g l) := by
      intro t g
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
    exact hofReal_sum Finset.univ _
  -- Convert back to `ℝ` and conclude `|Iε - L| < η`!
  rw [← ENNReal.ofReal_mul hcN.le] at hup_ENN
  rw [← ENNReal.ofReal_mul hc'N.le] at hlo_ENN
  have hup_R : c N * Iε ≤ L + S.card * δu :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hup_ENN
  have hlo_R : L - S.card * δl ≤ c' N * Iε := by
    by_cases hneg : L - S.card * δl ≤ 0
    · linarith [mul_nonneg hc'N.le hIε_nonneg]
    · push_neg at hneg
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc'N.le hIε_nonneg)).1 hlo_ENN
  have hcard_le : (S.card : ℝ) ≤ mS := by exact_mod_cast le_max_right 1 S.card
  have hSdu : S.card * δu < η / 2 * c N := by
    calc (S.card : ℝ) * δu ≤ mS * δu := mul_le_mul_of_nonneg_right hcard_le hδu.le
      _ = η / 2 * c N / 2 := by simp only [δu]; field_simp [hmSpos.ne']
      _ < η / 2 * c N := by linarith [mul_pos (half_pos hη) hcN]
  have hSdl : S.card * δl < η / 2 * c' N := by
    calc (S.card : ℝ) * δl ≤ mS * δl := mul_le_mul_of_nonneg_right hcard_le hδl.le
      _ = η / 2 * c' N / 2 := by simp only [δl]; field_simp [hmSpos.ne']
      _ < η / 2 * c' N := by linarith [mul_pos (half_pos hη) hc'N]
  have hIε_lt : Iε < L + η := by
    have h1 : Iε ≤ (L + S.card * δu) / c N := (le_div_iff₀ hcN).2 (by linarith)
    have h2 : (L + S.card * δu) / c N = L / c N + S.card * δu / c N := add_div _ _ _
    have h3 : S.card * δu / c N < η / 2 := (div_lt_iff₀ hcN).2 hSdu
    linarith
  have hIε_gt : L - η < Iε := by
    have h1 : (L - S.card * δl) / c' N ≤ Iε := (div_le_iff₀ hc'N).2 (by linarith)
    have h2 : (L - S.card * δl) / c' N = L / c' N - S.card * δl / c' N := sub_div _ _ _
    have h3 : S.card * δl / c' N < η / 2 := (div_lt_iff₀ hc'N).2 hSdl
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Deterministic variable-radius squeeze for arbitrary signed tests `f ∈ C_c(D)` (`008.md` §6 (5)).** -/
theorem tendsto_varScale_of_hasWindowProperty {vol : Measure X} [IsFiniteMeasureOnCompacts vol]
    {D : Set X} (hDo : IsOpen D) {a b : ℝ} {c c' : ℕ → ℝ} {Z : X → ℝ → ℝ} {μ : Measure X}
    (hW : HasWindowProperty vol D a b c c' Z μ)
    (hc : Tendsto c atTop (𝓝 1)) (hc' : Tendsto c' atTop (𝓝 1))
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfD : tsupport f ⊆ D)
    {u : X → ℝ} (hu : ContinuousOn u D) (hupos : ∀ x ∈ D, 0 < u x) :
    Tendsto (fun ε : ℝ => ∫ x in D, f x * qDens a b Z (ε * u x) x ∂vol)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  let fp : X → ℝ := fun x => max (f x) 0
  let fm : X → ℝ := fun x => max (-f x) 0
  have hfpc : Continuous fp := hf.max continuous_const
  have hfmc : Continuous fm := hf.neg.max continuous_const
  have hfps : HasCompactSupport fp :=
    hfc.of_isClosed_subset (isClosed_tsupport fp)
      (closure_minimal (fun x hx => subset_tsupport f fun h0 => (Function.mem_support.1 hx) (by simp [fp, h0]))
        (isClosed_tsupport f))
  have hfms : HasCompactSupport fm :=
    hfc.of_isClosed_subset (isClosed_tsupport fm)
      (closure_minimal (fun x hx => subset_tsupport f fun h0 => (Function.mem_support.1 hx) (by simp [fm, h0]))
        (isClosed_tsupport f))
  have hfpD : tsupport fp ⊆ D :=
    (closure_minimal (fun x hx => subset_tsupport f fun h0 => (Function.mem_support.1 hx) (by simp [fp, h0]))
      (isClosed_tsupport f)).trans hfD
  have hfmD : tsupport fm ⊆ D :=
    (closure_minimal (fun x hx => subset_tsupport f fun h0 => (Function.mem_support.1 hx) (by simp [fm, h0]))
      (isClosed_tsupport f)).trans hfD
  have hsplit : ∀ x, f x = fp x - fm x := fun x => by
    simp only [fp, fm]; rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have h1 := tendsto_varScale_nonneg_of_hasWindowProperty hDo hW hc hc' hfpc hfps hfpD
    (fun _ => le_max_right _ _) hu hupos
  have h2 := tendsto_varScale_nonneg_of_hasWindowProperty hDo hW hc hc' hfmc hfms hfmD
    (fun _ => le_max_right _ _) hu hupos
  have hμp : Integrable fp μ := integrable_of_testFun hfpc hfps (hW.2.1.2.1 _ hfpD hfps)
  have hμm : Integrable fm μ := integrable_of_testFun hfmc hfms (hW.2.1.2.1 _ hfmD hfms)
  have hμ_sub : ∫ x, f x ∂μ = ∫ x, fp x ∂μ - ∫ x, fm x ∂μ := by
    rw [← integral_sub hμp hμm]; exact integral_congr_ae (Eventually.of_forall hsplit)
  rw [hμ_sub]
  refine (h1.sub h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hq : ContinuousOn (fun x => qDens a b Z (ε * u x) x) D :=
    (continuousOn_qDens hW.1).comp (continuousOn_id.prodMk (continuousOn_const.mul hu))
      fun x hx => ⟨hx, mul_pos hε (hupos x hx)⟩
  have hint : ∀ g : X → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ D →
      IntegrableOn (fun x => g x * qDens a b Z (ε * u x) x) D vol := fun g hgc hgs hgD => by
    have hK : IntegrableOn (fun x => g x * qDens a b Z (ε * u x) x) (tsupport g) vol :=
      ((hgc.continuousOn.mul hq).mono hgD).integrableOn_compact hgs
    have h1 := (integrable_indicator_iff hgs.measurableSet).2 hK
    refine (integrable_indicator_iff hDo.measurableSet).1 (h1.congr (Eventually.of_forall fun x => ?_))
    by_cases hxg : x ∈ tsupport g
    · simp [Set.indicator, hxg, hgD hxg]
    · have hgz : g x = 0 := image_eq_zero_of_notMem_tsupport hxg
      by_cases hxD : x ∈ D <;> simp [Set.indicator, hxg, hxD, hgz]
  rw [← integral_sub (hint fp hfpc hfps hfpD) (hint fm hfmc hfms hfmD)]
  refine setIntegral_congr_fun hDo.measurableSet fun x _ => ?_
  rw [hsplit x]; ring

/-- Corollary: `HasWindowProperty` implies full `vagueLocal D (qMeasure vol D a b Z) μ` (`u = 1`). -/
theorem vagueLocal_of_hasWindowProperty {vol : Measure X} [IsFiniteMeasureOnCompacts vol]
    {D : Set X} (hDo : IsOpen D) {a b : ℝ} {c c' : ℕ → ℝ} {Z : X → ℝ → ℝ} {μ : Measure X}
    (hW : HasWindowProperty vol D a b c c' Z μ)
    (hc : Tendsto c atTop (𝓝 1)) (hc' : Tendsto c' atTop (𝓝 1)) :
    vagueLocal D (qMeasure vol D a b Z) μ := by
  refine ⟨hW.2.1.1, hW.2.1.2.1, fun f hf hfc hfD => ?_⟩
  have h1 := tendsto_varScale_of_hasWindowProperty hDo hW hc hc' hf hfc hfD
    (u := fun _ => 1) continuousOn_const (fun _ _ => one_pos)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [integral_qMeasure hDo hW.1 hε]
  refine setIntegral_congr_fun hDo.measurableSet fun x _ => by rw [mul_one, mul_comm]

/-- Corollary: `HasWindowProperty` implies `dyadicVague D (qMeasure vol D a b Z) μ`. -/
theorem dyadicVague_of_hasWindowProperty {vol : Measure X}
    {D : Set X} {a b : ℝ} {c c' : ℕ → ℝ} {Z : X → ℝ → ℝ} {μ : Measure X}
    (hW : HasWindowProperty vol D a b c c' Z μ) :
    dyadicVague D (qMeasure vol D a b Z) μ :=
  hW.2.1

/-- **Deterministic variable-radius perturbation stability (`008.md` §6).**
On a sample satisfying `HasWindowProperty`, if `W ε x` agrees asymptotically with `Z x (ε * u x)`
uniformly on `tsupport f` as `ε ↓ 0` (and is continuous on `tsupport f` for small `ε`), then the
perturbed integral converges to the same limit `∫ x, f x ∂μ`. -/
theorem tendsto_varScale_perturb_of_hasWindowProperty {vol : Measure X}
    [IsFiniteMeasureOnCompacts vol] {D : Set X} (hDo : IsOpen D) {a b : ℝ} {c c' : ℕ → ℝ}
    {Z : X → ℝ → ℝ} {μ : Measure X} (hW : HasWindowProperty vol D a b c c' Z μ)
    (hc : Tendsto c atTop (𝓝 1)) (hc' : Tendsto c' atTop (𝓝 1))
    {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hfD : tsupport f ⊆ D)
    {u : X → ℝ} (hu : ContinuousOn u D) (hupos : ∀ x ∈ D, 0 < u x)
    {W : ℝ → X → ℝ}
    (hWc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (W ε) (tsupport f))
    (hWunif : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ tsupport f, |W ε x - Z x (ε * u x)| ≤ δ) :
    Tendsto (fun ε : ℝ => ∫ x in D, f x * qDens a b (fun x _ => W ε x) (ε * u x) x ∂vol)
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
  have hmain := tendsto_varScale_of_hasWindowProperty hDo hW hc hc' hf hfc hfD hu hupos
  have hfabs : Continuous (fun x => |f x|) := hf.abs
  have hfabs_s : HasCompactSupport (fun x => |f x|) := by
    have heq : Function.support (fun x => |f x|) = Function.support f := by ext x; simp
    simpa [HasCompactSupport, tsupport, heq] using hfc
  have hfabs_D : tsupport (fun x => |f x|) ⊆ D := by
    have heq : Function.support (fun x => |f x|) = Function.support f := by ext x; simp
    simpa [tsupport, heq] using hfD
  have habs_lim := tendsto_varScale_nonneg_of_hasWindowProperty hDo hW hc hc' hfabs hfabs_s hfabs_D
    (fun _ => abs_nonneg _) hu hupos
  set M := ∫ x, |f x| ∂μ + 1
  have hMpos : 0 < M := by
    have hnn : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun x => abs_nonneg (f x)
    linarith
  -- Show the difference tends to `0` along `𝓝[>] 0`
  have hdiff0 : Tendsto (fun ε : ℝ =>
      (∫ x in D, f x * qDens a b (fun x _ => W ε x) (ε * u x) x ∂vol) -
        (∫ x in D, f x * qDens a b Z (ε * u x) x ∂vol)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set θ : ℝ := η / (2 * M)
    have hθpos : 0 < θ := by positivity
    -- Pick `δ > 0` so `|t| ≤ δ → |exp (a * t) - 1| ≤ θ`
    have hcont_exp : ContinuousAt (fun t : ℝ => Real.exp (a * t)) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 hcont_exp θ hθpos
    have hbd_M : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ x in D, |f x| * qDens a b Z (ε * u x) x ∂vol < M :=
      habs_lim.eventually (gt_mem_nhds (by linarith : ∫ x, |f x| ∂μ < M))
    filter_upwards [self_mem_nhdsWithin, hWc, hWunif (δ / 2) (half_pos hδpos), hbd_M] with
      ε (hε : 0 < ε) hWεc hWεu hMε
    have hqZ : ContinuousOn (fun x => qDens a b Z (ε * u x) x) D :=
      (continuousOn_qDens hW.1).comp (continuousOn_id.prodMk (continuousOn_const.mul hu))
        fun x hx => ⟨hx, mul_pos hε (hupos x hx)⟩
    have hqW : ContinuousOn (fun x => qDens a b (fun x _ => W ε x) (ε * u x) x) (tsupport f) := by
      unfold qDens
      have hr : ContinuousOn (fun x => (ε * u x) ^ b) (tsupport f) :=
        (continuousOn_const.mul (hu.mono hfD)).rpow_const
          fun x hx => Or.inl (mul_pos hε (hupos x (hfD hx))).ne'
      exact hr.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hWεc))
    have hint_on : ∀ g : X → ℝ, ContinuousOn g (tsupport f) →
        (∀ x ∉ tsupport f, g x = 0) → IntegrableOn g D vol := fun g hgc hg0 => by
      have hK : IntegrableOn g (tsupport f) vol := hgc.integrableOn_compact hfc
      have h1 := (integrable_indicator_iff hfc.measurableSet).2 hK
      refine (integrable_indicator_iff hDo.measurableSet).1 (h1.congr (Eventually.of_forall fun x => ?_))
      by_cases hx : x ∈ tsupport f
      · simp [Set.indicator, hx, hfD hx]
      · by_cases hxD : x ∈ D <;> simp [Set.indicator, hx, hxD, hg0 x hx]
    have hintW : IntegrableOn (fun x => f x * qDens a b (fun x _ => W ε x) (ε * u x) x) D vol :=
      hint_on _ (hf.continuousOn.mono hfD |>.mul hqW) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]
    have hintZ : IntegrableOn (fun x => f x * qDens a b Z (ε * u x) x) D vol :=
      hint_on _ ((hf.continuousOn.mul hqZ).mono hfD) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]
    have hintA : IntegrableOn (fun x => |f x| * qDens a b Z (ε * u x) x) D vol :=
      hint_on _ ((hfabs.continuousOn.mul hqZ).mono hfD) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx]
    rw [Real.dist_eq, sub_zero, ← integral_sub hintW hintZ]
    have hpt : ∀ x ∈ D,
        ‖f x * qDens a b (fun x _ => W ε x) (ε * u x) x - f x * qDens a b Z (ε * u x) x‖ ≤
          θ * (|f x| * qDens a b Z (ε * u x) x) := fun x hx => by
      by_cases hxf : x ∈ tsupport f
      · have hdiff : W ε x - Z x (ε * u x) ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          exact (hWεu x hxf).trans_lt (half_lt_self hδpos)
        have hexp_le : |Real.exp (a * (W ε x - Z x (ε * u x))) - 1| ≤ θ := by
          have h1 := hδ hdiff
          simpa [Real.dist_eq, mul_zero, Real.exp_zero] using h1.le
        have hqeq : qDens a b (fun x _ => W ε x) (ε * u x) x =
            Real.exp (a * (W ε x - Z x (ε * u x))) * qDens a b Z (ε * u x) x :=
          qDens_add_eq a b (Z := Z) (Z' := fun x _ => W ε x) (h := fun x => W ε x - Z x (ε * u x))
            (by ring : W ε x = Z x (ε * u x) + (W ε x - Z x (ε * u x)))
        rw [hqeq, Real.norm_eq_abs]
        have hfac : f x * (Real.exp (a * (W ε x - Z x (ε * u x))) * qDens a b Z (ε * u x) x) -
            f x * qDens a b Z (ε * u x) x =
            (Real.exp (a * (W ε x - Z x (ε * u x))) - 1) * (f x * qDens a b Z (ε * u x) x) := by ring
        rw [hfac, abs_mul, abs_mul,
          abs_of_nonneg (qDens_nonneg a b Z (mul_pos hε (hupos x hx)) x)]
        exact mul_le_mul_of_nonneg_right hexp_le
          (mul_nonneg (abs_nonneg _) (qDens_nonneg a b Z (mul_pos hε (hupos x hx)) x))
      · have hfz : f x = 0 := image_eq_zero_of_notMem_tsupport hxf
        simp [hfz]
    have hnorm_le := norm_integral_le_of_norm_le (hintA.const_mul θ)
      ((ae_restrict_iff' hDo.measurableSet).2 (Eventually.of_forall hpt))
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm_le
    calc |∫ x in D, (f x * qDens a b (fun x _ => W ε x) (ε * u x) x -
            f x * qDens a b Z (ε * u x) x) ∂vol|
        ≤ θ * ∫ x in D, |f x| * qDens a b Z (ε * u x) x ∂vol := hnorm_le
      _ ≤ θ * M := mul_le_mul_of_nonneg_left hMε.le hθpos.le
      _ = η / 2 := by simp only [θ]; field_simp [hMpos.ne']
      _ < η := half_lt_self hη
  have hsum := hdiff0.add hmain
  simpa only [zero_add, sub_add_cancel] using hsum

/-- On a continuous function `r ↦ qDens a b Z r x`, `qSupWinENN` equals the countable supremum
over rational `ρ ∈ [winLo N j, winHi N j]`. -/
theorem qSupWinENN_eq_iSup_rat {D : Set X} {a b : ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0))
    {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {x : X} (hx : x ∈ D) :
    qSupWinENN a b Z N j x =
      ⨆ (q : ℚ) (_ : (q : ℝ) ∈ Icc (winLo N j) (winHi N j)),
        ENNReal.ofReal (qDens a b Z (q : ℝ) x) := by
  refine le_antisymm ?_ (iSup₂_le fun q hq => le_iSup₂_of_le (q : ℝ) hq le_rfl)
  refine iSup₂_le fun ρ hρ => ?_
  have hcont : ContinuousOn (fun r : ℝ => ENNReal.ofReal (qDens a b Z r x))
      (Icc (winLo N j) (winHi N j)) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_qDens hZc).comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr => ⟨hx, lt_of_lt_of_le (winLo_pos N j) hr.1⟩)
  -- Approximate `ρ ∈ [winLo, winHi]` by rationals inside `[winLo, winHi]`
  have hlt := winLo_lt_winHi hN j
  have hseq : ∃ q : ℕ → ℚ, (∀ k, (q k : ℝ) ∈ Icc (winLo N j) (winHi N j)) ∧
      Tendsto (fun k => (q k : ℝ)) atTop (𝓝 ρ) := by
    have hall : ∀ k : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc (winLo N j) (winHi N j) ∧ |(q : ℝ) - ρ| < 1 / ((k : ℝ) + 1) := by
      intro k
      set δ := 1 / ((k : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      set lo := max (winLo N j) (ρ - δ)
      set hi := min (winHi N j) (ρ + δ)
      have hlohi : lo < hi := by
        simp only [lo, hi, lt_min_iff, max_lt_iff]
        exact ⟨⟨hlt, by linarith [hρ.2]⟩, ⟨by linarith [hρ.1], by linarith⟩⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
      refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
      rw [abs_lt]
      exact ⟨by linarith [le_max_right (winLo N j) (ρ - δ)],
        by linarith [min_le_right (winHi N j) (ρ + δ)]⟩
    choose q hq using hall
    refine ⟨q, fun k => (hq k).1, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq]
    exact (hq k).2.trans ((one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (K : ℝ) + 1)
      (by gcongr)).trans_lt hK)
  obtain ⟨q, hqI, hqlim⟩ := hseq
  have hlim : Tendsto (fun k => ENNReal.ofReal (qDens a b Z (q k : ℝ) x)) atTop
      (𝓝 (ENNReal.ofReal (qDens a b Z ρ x))) :=
    (hcont ρ hρ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqlim
      (Eventually.of_forall hqI))
  exact le_of_tendsto hlim (Eventually.of_forall fun k => le_iSup₂_of_le (q k) (hqI k) le_rfl)

/-- Dual identity for `qInfWinENN` as countable infimum over rational `ρ ∈ [winLo N j, winHi N j]`. -/
theorem qInfWinENN_eq_iInf_rat {D : Set X} {a b : ℝ} {Z : X → ℝ → ℝ}
    (hZc : ContinuousOn (fun p : X × ℝ => Z p.1 p.2) (D ×ˢ Ioi 0))
    {N : ℕ} (hN : 1 ≤ N) (j : ℕ) {x : X} (hx : x ∈ D) :
    qInfWinENN a b Z N j x =
      ⨅ (q : ℚ) (_ : (q : ℝ) ∈ Icc (winLo N j) (winHi N j)),
        ENNReal.ofReal (qDens a b Z (q : ℝ) x) := by
  refine le_antisymm (le_iInf₂ fun q hq => iInf₂_le (q : ℝ) hq) ?_
  refine le_iInf₂ fun ρ hρ => ?_
  have hcont : ContinuousOn (fun r : ℝ => ENNReal.ofReal (qDens a b Z r x))
      (Icc (winLo N j) (winHi N j)) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_qDens hZc).comp (continuousOn_const.prodMk continuousOn_id)
        fun r hr => ⟨hx, lt_of_lt_of_le (winLo_pos N j) hr.1⟩)
  have hlt := winLo_lt_winHi hN j
  have hall : ∀ k : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc (winLo N j) (winHi N j) ∧ |(q : ℝ) - ρ| < 1 / ((k : ℝ) + 1) := by
    intro k
    set δ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    set lo := max (winLo N j) (ρ - δ)
    set hi := min (winHi N j) (ρ + δ)
    have hlohi : lo < hi := by
      simp only [lo, hi, lt_min_iff, max_lt_iff]
      exact ⟨⟨hlt, by linarith [hρ.2]⟩, ⟨by linarith [hρ.1], by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
    refine ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
    rw [abs_lt]
    exact ⟨by linarith [le_max_right (winLo N j) (ρ - δ)],
      by linarith [min_le_right (winHi N j) (ρ + δ)]⟩
  choose q hq using hall
  have hqlim : Tendsto (fun k => (q k : ℝ)) atTop (𝓝 ρ) :=
    Metric.tendsto_atTop.2 fun ε hε => by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      exact ⟨K, fun k hk => by
        rw [Real.dist_eq]
        exact (hq k).2.trans ((one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (K : ℝ) + 1)
          (by gcongr)).trans_lt hK)⟩
  have hlim : Tendsto (fun k => ENNReal.ofReal (qDens a b Z (q k : ℝ) x)) atTop
      (𝓝 (ENNReal.ofReal (qDens a b Z ρ x))) :=
    (hcont ρ hρ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hqlim
      (Eventually.of_forall fun k => (hq k).1))
  exact ge_of_tendsto hlim (Eventually.of_forall fun k => iInf₂_le (q k) (hq k).1)

end Core

end IGBlueprint.Lib.N76_1FreeWindowCore
