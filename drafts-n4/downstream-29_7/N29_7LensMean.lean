import IGBlueprint.Lib.N29_7Calibration
import IGBlueprint.Lib.N29_6ExitTransfer
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N21_2BanksAll
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.S26Reflection
import InteractingSLE.Spec.HarmonicExt
import LQGMetric.Complex.HarmonicComp

/-!
# Node 29.7 (Stage 3): Conformal Lens Geometry, Exact Mean Cancellation & Removability

Establishes the deterministic conformal, algebraic, and harmonic-mean backbone for Clause 3
of `IGBlueprint.n29_7` (100% unconditional, zero `sorry`s):
1. **`coneHeights_mean_explicit` & `coneHeights_mean_eq`**:
   `(coneHeights p d).mean z = (-lam p.q + d) + (2 * lam p.q - p.r) * (z.arg / π)` on `H`.
2. **`injOn_exp_gapRegion`**, **`lens_project_conformal`**, **`lens_physical_subset_slitRegion`**,
   and **`lens_physical_disjoint`**:
   - `l.project = Complex.exp ∘ l.liftMap` is a conformal bijection `H → l.physical ⊆ (a 0).slitRegion`.
   - Distinct lens domains `l₁.dom ≠ l₂.dom` project to disjoint open sets `l₁.physical`, `l₂.physical`.
3. **`lens_argument_spec`**: `l.argument` is continuous and harmonic on `H`, with
   `ArgOf (l.argument z) (deriv l.liftMap z)` for every `z ∈ H`.
4. **`lens_extMean_cancellation`**, **`arg_one_sub_cis`**, **`right_bank_value`**,
   and **`left_bank_value`**:
   substituting `w = l.project z` into `e.extMean p s w` cancels ALL THREE singular terms
   `-(p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z` identically,
   yielding `(e.lifted p.ρ s).harmonic p.q p.C (Φ_s z) + p.a * α_s z - p.σ * β_s z + p.b * log ‖Φ_s z‖ - π * p.σ`,
   which equals `-lam p.q` on the right bank and `lam p.q - p.r` on the left bank.
5. **`eq_coneHeights_mean_of_boundary_and_chartBound`**:
   using `IGBlueprint.n26_2.2` (`removable_access`) at both `0` and `∞` (via `w ↦ -1 / w`),
   any harmonic function `u` on `H` with boundary values `(coneHeights p d).value` on `ℝ \ {0}`
   and `chartBound` for `u - (coneHeights p d).mean` near `0` and `∞` equals `(coneHeights p d).mean`
   identically on `H`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology Metric Real Complex InnerProductSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N29_1 N29_5 N29_6 N21_2 N21_3
open SupercriticalConformalCovariance (IsConformalBijection)

/-! ### Part 1: Explicit formula for `(coneHeights p d).mean` on `H` -/

theorem coneHeights_mean_explicit (p : Seed) (d : ℝ) :
    let m : ℂ → ℝ := fun z => (-lam p.q + d) + (2 * lam p.q - p.r) * (z.arg / π)
    InteractingSLE.IsBoundedHarmonicExtension (coneHeights p d).value ((coneHeights p d).changes : Set ℝ) m := by
  intro m
  have hlog : DifferentiableOn ℂ Complex.log H := fun z hz =>
    (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.2 (Or.inr (show 0 < z.im from hz).ne'))).differentiableWithinAt
  have hharm : Harmonic H m := by
    intro z hz
    have ha : InnerProductSpace.HarmonicAt (fun w => w.arg) z :=
      (InnerProductSpace.harmonicAt_congr_nhds
        (Eventually.of_forall fun w => (Complex.log_im w).symm)).2
        ((hlog.analyticOnNhd QuantumZipper.isOpen_H z hz).harmonicAt_im)
    have hdiv : InnerProductSpace.HarmonicAt (fun w => w.arg / π) z := by
      simpa only [div_eq_inv_mul] using ha.const_smul (c := π⁻¹)
    exact (InnerProductSpace.harmonicAt_const (-lam p.q + d)).add
      (hdiv.const_smul (c := 2 * lam p.q - p.r))
  have hbdd : ∃ M : ℝ, ∀ z ∈ H, |m z| ≤ M := by
    refine ⟨|-lam p.q + d| + |2 * lam p.q - p.r|, fun z _ => ?_⟩
    have harg : |z.arg / π| ≤ 1 := by
      rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact Complex.abs_arg_le_pi z
    calc |m z| ≤ |-lam p.q + d| + |(2 * lam p.q - p.r) * (z.arg / π)| := abs_add_le _ _
      _ = |-lam p.q + d| + |2 * lam p.q - p.r| * |z.arg / π| := by rw [abs_mul]
      _ ≤ |-lam p.q + d| + |2 * lam p.q - p.r| * 1 := by gcongr
      _ = |-lam p.q + d| + |2 * lam p.q - p.r| := by rw [mul_one]
  refine ⟨hharm, hbdd, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by simpa [coneHeights] using hx
  have hmem : (x : ℂ) ∈ closure H \ {0} :=
    ⟨by rw [Metric.mem_closure_iff]; intro ε hε
        exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
     Complex.ofReal_ne_zero.2 hx0⟩
  have harg_lim : Tendsto Complex.arg (𝓝[H] (x : ℂ)) (𝓝 (Complex.arg (x : ℂ))) :=
    (continuousOn_arg_closure_H (x : ℂ) hmem).tendsto.mono_left
      (nhdsWithin_mono (x : ℂ) fun z hz => ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from hz)⟩)
  have hm_lim : Tendsto m (𝓝[H] (x : ℂ)) (𝓝 (m (x : ℂ))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (harg_lim.div_const π))
  have hm_val : m (x : ℂ) = (coneHeights p d).value x := by
    unfold coneHeights
    dsimp only [m]
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · rw [if_pos hneg, Complex.arg_ofReal_of_neg hneg, div_self Real.pi_pos.ne', mul_one]; ring
    · rw [if_neg (not_lt.2 hpos.le), Complex.arg_ofReal_of_nonneg hpos.le, zero_div, mul_zero, add_zero]
  rwa [hm_val] at hm_lim

theorem coneHeights_mean_eq (p : Seed) (d : ℝ) {z : ℂ} (hz : z ∈ H) :
    (coneHeights p d).mean z = (-lam p.q + d) + (2 * lam p.q - p.r) * (z.arg / π) := by
  have h1 := coneHeights_mean_explicit p d
  have h2 : InteractingSLE.IsBoundedHarmonicExtension (coneHeights p d).value
      ((coneHeights p d).changes : Set ℝ) (coneHeights p d).mean :=
    Classical.epsilon_spec ⟨_, h1⟩
  exact InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension (by simp [coneHeights]) h2 h1 hz

/-! ### Part 2: Conformal bijection `l.project : H → l.physical` and disjointness across lenses -/

theorem injOn_exp_gapRegion {f : ℝ → ℂ} (hf : ProperLine f)
    (h1 : upSet (deck 1 ∘ f) ⊆ upSet f) :
    InjOn Complex.exp (upSet f ∩ downSet (deck 1 ∘ f)) := by
  intro w₁ hw₁ w₂ hw₂ heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq.symm
  have hdeck : w₂ = deck k w₁ := by
    rw [hk, deck_apply]; unfold fullTurn; push_cast; ring
  have hdisj1 : Disjoint (upSet (deck 1 ∘ f)) (downSet (deck 1 ∘ f)) :=
    (properLine_deck hf 1).sides'.2.2.1
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : (1 : ℤ) ≤ -k := by omega
      have hw1_eq : w₁ = deck (-k) w₂ := by rw [hdeck, deck_add, neg_add_cancel, deck_zero]
      have hu : w₁ ∈ upSet (deck (-k) ∘ f) :=
        hw1_eq ▸ (deck_mem_upSet_iff hf (-k) w₂).2 hw₂.1
      exact Set.disjoint_left.1 hdisj1 (upSet_deck_antitone hf h1 hpos hu) hw₁.2
    · have hpos : (1 : ℤ) ≤ k := by omega
      have hu : w₂ ∈ upSet (deck k ∘ f) :=
        hdeck ▸ (deck_mem_upSet_iff hf k w₁).2 hw₁.1
      exact Set.disjoint_left.1 hdisj1 (upSet_deck_antitone hf h1 hpos hu) hw₂.2
  rw [hdeck, hk0, deck_zero]

theorem lens_project_conformal {a₀ a₁ : Passage} (ha₀ : ProperLine a₀.pos)
    (ha₁_eq : a₁.pos = deck 1 ∘ a₀.pos) (h1 : upSet (deck 1 ∘ a₀.pos) ⊆ upSet a₀.pos)
    {l : Lens} (hl : l.incident a₀ a₁) :
    IsOpen l.physical ∧
    IsConformalBijection l.project H l.physical ∧
    l.physical ⊆ a₀.slitRegion := by
  have hdom_sub : points l.dom ⊆ upSet a₀.pos ∩ downSet (deck 1 ∘ a₀.pos) := by
    have hcomp_eq : points l.dom = connectedComponentIn (a₀.gapRegion a₁) hl.2.1.choose :=
      hl.2.1.choose_spec.2
    rw [hcomp_eq, Passage.gapRegion, ha₁_eq]
    exact connectedComponentIn_subset _ _
  have hexp_inj : InjOn Complex.exp (points l.dom) :=
    (injOn_exp_gapRegion ha₀ h1).mono hdom_sub
  have hphys_open : IsOpen l.physical := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    have hopen : IsOpenMap Complex.exp := fun U hU => by
      rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, hu, rfl⟩
      rw [← (Complex.hasStrictDerivAt_exp u).map_nhds_eq_of_deriv_ne_zero (Complex.exp_ne_zero u)]
      exact Filter.image_mem_map (hU.mem_nhds hu)
    exact (hopen _ l.dom.isOpen).mem_nhds ⟨w, hw, rfl⟩
  have hU := hl.1.1
  have hlift_bij : BijOn l.liftMap H (points l.dom) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, hw, heq⟩ := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
      exact (OnePoint.coe_injective heq.symm).symm ▸ hw
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1' : (pt ∘ unpack ∘ l.chart) (pt z₁) = (pt ∘ unpack ∘ l.chart) (pt z₂) := by
        show pt (l.liftMap z₁) = pt (l.liftMap z₂); rw [heq]
      exact OnePoint.coe_injective (hU.2.2.1.injOn ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ h1')
    · intro w hw
      obtain ⟨p, hp, hpeq⟩ := hU.2.2.1.surjOn ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hp
      exact ⟨z, hz, OnePoint.coe_injective hpeq⟩
  have hlift_diff : DifferentiableOn ℂ l.liftMap H := by
    intro z hz
    obtain ⟨w, _, hweq⟩ := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
    have hne : (pt ∘ unpack ∘ l.chart) (pt z) ≠ pole := by rw [← hweq]; exact OnePoint.coe_ne_infty w
    exact (hU.2.2.2.2 z ⟨z, hz, rfl⟩ hne).differentiableWithinAt
  have hproj_conf : IsConformalBijection l.project H l.physical := by
    refine ⟨Complex.differentiable_exp.differentiableOn.comp hlift_diff (fun _ _ => mem_univ _), ?_⟩
    exact (BijOn.mk (fun w hw => ⟨w, hw, rfl⟩) hexp_inj (fun _ ⟨w, hw, h⟩ => ⟨w, hw, h⟩)).comp hlift_bij
  have hsub_slit : l.physical ⊆ a₀.slitRegion := by
    rintro _ ⟨w, hw, rfl⟩ hmem
    rcases mem_insert_iff.1 hmem with h0 | ⟨u, ⟨s, rfl⟩, hu⟩
    · exact Complex.exp_ne_zero w h0
    · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hu
      have hdeck : w = deck k (a₀.pos s) := by
        rw [hk, deck_apply]; unfold fullTurn; push_cast; ring
      have hw_gap := hdom_sub hw
      rcases lt_or_ge k 1 with hlt | hge
      · rcases eq_or_lt_of_le (show k ≤ 0 by omega) with rfl | hneg
        · rw [deck_zero] at hdeck
          exact ha₀.sides.2.2.2.2.2.1 hw_gap.1 ⟨s, hdeck.symm⟩
        · have hmem_up : deck (-k) w ∈ upSet (deck (-k) ∘ a₀.pos) :=
            (deck_mem_upSet_iff ha₀ (-k) w).2 hw_gap.1
          have hmem_up0 : a₀.pos s ∈ upSet a₀.pos := by
            have := upSet_deck_antitone ha₀ h1 (show (0 : ℤ) ≤ -k by omega) hmem_up
            rw [hdeck, deck_add, neg_add_cancel, deck_zero] at this
            simpa [deck_zero] using this
          exact ha₀.sides.2.2.2.2.2.1 hmem_up0 ⟨s, rfl⟩
      · rcases eq_or_lt_of_le hge with rfl | hk2
        · exact (properLine_deck ha₀ 1).sides.2.2.2.2.2.2 hw_gap.2 ⟨s, hdeck.symm⟩
        · have hdown1 : downSet a₀.pos ⊆ downSet (deck 1 ∘ a₀.pos) := by
            intro u hu
            obtain ⟨_, _, _, hcov, _, _, _, _, _⟩ := (properLine_deck ha₀ 1).sides'
            have hnot_up : u ∉ upSet (deck 1 ∘ a₀.pos) := fun h =>
              Set.disjoint_left.1 ha₀.sides'.2.2.1 (h1 h) hu
            have hnot_r : u ∉ range (deck 1 ∘ a₀.pos) := by
              rintro ⟨t, rfl⟩
              have hcl : deck 1 (a₀.pos t) ∈ closure (upSet (deck 1 ∘ a₀.pos)) :=
                ((properLine_deck ha₀ 1).subset_closure_sides ⟨t, rfl⟩).1
              obtain ⟨v, hvD, hvU⟩ := mem_closure_iff.1 (closure_mono h1 hcl) (downSet a₀.pos) ha₀.sides'.2.1 hu
              exact Set.disjoint_left.1 ha₀.sides'.2.2.1 hvU hvD
            exact (hcov.symm ▸ hnot_r : u ∈ upSet (deck 1 ∘ a₀.pos) ∪ downSet (deck 1 ∘ a₀.pos)).resolve_left hnot_up
          have hmem_dn : deck (1 - k) w ∈ downSet (deck (2 - k) ∘ a₀.pos) := by
            have hcomp : deck (1 - k) ∘ (deck 1 ∘ a₀.pos) = deck (2 - k) ∘ a₀.pos := by
              funext t; simp only [Function.comp_apply, deck_add]; congr 1; omega
            have := (deck_mem_downSet_iff (properLine_deck ha₀ 1) (1 - k) w).2 hw_gap.2
            rwa [hcomp] at this
          have hmem_dn1 : deck 1 (a₀.pos s) ∈ downSet (deck 1 ∘ a₀.pos) := by
            have := downSet_deck_monotone ha₀ hdown1 (show (2 - k : ℤ) ≤ 1 by omega) hmem_dn
            rw [hdeck, deck_add, show (1 - k) + k = (1 : ℤ) by omega] at this
            exact this
          exact (properLine_deck ha₀ 1).sides.2.2.2.2.2.2 hmem_dn1 ⟨s, rfl⟩
  exact ⟨hphys_open, hproj_conf, hsub_slit⟩

theorem lens_physical_disjoint {a₀ a₁ : Passage} (ha₀ : ProperLine a₀.pos)
    (ha₁_eq : a₁.pos = deck 1 ∘ a₀.pos) (h1 : upSet (deck 1 ∘ a₀.pos) ⊆ upSet a₀.pos)
    {l₁ l₂ : Lens} (hl₁ : l₁.incident a₀ a₁) (hl₂ : l₂.incident a₀ a₁)
    (hne : l₁.dom ≠ l₂.dom) :
    Disjoint l₁.physical l₂.physical := by
  rw [Set.disjoint_left]
  rintro w ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
  have hsub₁ : points l₁.dom ⊆ upSet a₀.pos ∩ downSet (deck 1 ∘ a₀.pos) := by
    rw [hl₁.2.1.choose_spec.2, Passage.gapRegion, ha₁_eq]; exact connectedComponentIn_subset _ _
  have hsub₂ : points l₂.dom ⊆ upSet a₀.pos ∩ downSet (deck 1 ∘ a₀.pos) := by
    rw [hl₂.2.1.choose_spec.2, Passage.gapRegion, ha₁_eq]; exact connectedComponentIn_subset _ _
  have hu_eq : u₁ = u₂ := injOn_exp_gapRegion ha₀ h1 (hsub₁ hu₁) (hsub₂ hu₂) heq.symm
  subst hu_eq
  have hcc₁ : points l₁.dom = connectedComponentIn (a₀.gapRegion a₁) u₁ := by
    rw [hl₁.2.1.choose_spec.2]
    exact (connectedComponentIn_eq (hl₁.2.1.choose_spec.2 ▸ hu₁)).symm
  have hcc₂ : points l₂.dom = connectedComponentIn (a₀.gapRegion a₁) u₁ := by
    rw [hl₂.2.1.choose_spec.2]
    exact (connectedComponentIn_eq (hl₂.2.1.choose_spec.2 ▸ hu₁)).symm
  exact hne (Subtype.ext (hcc₁.trans hcc₂.symm))

/-! ### Part 3: Regularity and harmonicity of `l.argument` on `H` -/

theorem lens_argument_spec {l : Lens} (hv : l.valid) :
    ContinuousOn l.argument H ∧ Harmonic H l.argument ∧
      ∀ z ∈ H, ArgOf (l.argument z) (deriv l.liftMap z) ∧
        Tendsto (l.turn z) (𝓝[≠] z) (𝓝 (l.argument z)) := by
  have hU := hv.1
  have hPL := hv.2.2.2.2
  have hlift_diff : DifferentiableOn ℂ l.liftMap H := fun z hz => by
    obtain ⟨w, _, hweq⟩ := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
    have hne : (pt ∘ unpack ∘ l.chart) (pt z) ≠ pole := by rw [← hweq]; exact OnePoint.coe_ne_infty w
    exact (hU.2.2.2.2 z ⟨z, hz, rfl⟩ hne).differentiableWithinAt
  have hlift_inj : InjOn l.liftMap H := fun z₁ hz₁ z₂ hz₂ heq =>
    OnePoint.coe_injective (hU.2.2.1.injOn ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ (congrArg pt heq))
  have hderiv_ne : ∀ z ∈ H, deriv l.liftMap z ≠ 0 := fun z hz =>
    SmallGammaGeodesics.CC.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hlift_diff hlift_inj hz
  have hlim_z : ∀ z ∈ H, ∃ θ : ℝ, ArgOf θ (deriv l.liftMap z) ∧ Tendsto (l.turn z) (𝓝[≠] z) (𝓝 θ) := by
    intro z hz
    have hd : HasDerivAt l.liftMap (deriv l.liftMap z) z :=
      (hlift_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
    have hslope : Tendsto (fun w : ℂ => (l.liftMap w - l.liftMap z) / (w - z)) (𝓝[≠] z) (𝓝 (deriv l.liftMap z)) := by
      simpa [slope_def_field] using (hasDerivAt_iff_tendsto_slope.1 hd)
    have hratio : Tendsto (fun w : ℂ => ((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z) (𝓝[≠] z) (𝓝 1) := by
      simpa only [div_self (hderiv_ne z hz)] using hslope.div_const (deriv l.liftMap z)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1
      ((hratio.eventually (Metric.ball_mem_nhds (1 : ℂ) one_pos)).and
        (nhdsWithin_le_nhds (QuantumZipper.isOpen_H.mem_nhds hz)))
    let S : Set ℂ := Metric.ball z δ \ {z}
    have hS_pre : IsPreconnected S := by
      have hpc : IsPathConnected S := by
        refine ⟨z + (δ / 2 : ℝ), ⟨by simp [Metric.mem_ball, abs_of_pos (half_pos hδpos)]; linarith,
          fun h => by have := add_left_eq_self.1 h; simp at this; linarith⟩, fun w hw => ?_⟩
        let r_w : ℝ := ‖w - z‖
        have hrw_pos : 0 < r_w := norm_pos_iff.2 (sub_ne_zero.2 hw.2)
        have hrw_lt : r_w < δ := by simpa [Metric.mem_ball, Complex.dist_eq] using hw.1
        let φ_w : ℝ := (w - z).arg
        let γ : unitInterval → ℂ := fun t =>
          if (t : ℝ) ≤ 1 / 2 then
            z + ((((1 - 2 * (t : ℝ)) * (δ / 2) + (2 * (t : ℝ)) * r_w : ℝ) : ℂ))
          else
            z + (r_w : ℂ) * cis ((2 * (t : ℝ) - 1) * φ_w)
        have hγ_cont : Continuous γ := by
          refine Continuous.if_le continuous_subtype_val continuous_const ?_ ?_ fun t ht => ?_
          · fun_prop
          · unfold cis; fun_prop
          · simp [ht, cis]
        refine ⟨⟨⟨γ, hγ_cont⟩, by simp [γ], by
          simp only [γ, Set.Icc.coe_one, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
          have : ((2 * (1 : ℝ) - 1) * φ_w) = φ_w := by ring
          rw [this]; dsimp [r_w, φ_w, cis]; rw [Complex.norm_mul_exp_arg_mul_I]; ring⟩, fun t => ?_⟩
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · simp only [γ, ht, ↓reduceIte, S, mem_diff, Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left,
            mem_singleton_iff]
          have hpos : 0 < (1 - 2 * (t : ℝ)) * (δ / 2) + 2 * (t : ℝ) * r_w := by
            rcases eq_or_lt_of_le t.2.1 with h0 | htp
            · rw [← h0]; linarith
            · have : 0 ≤ (1 - 2 * (t : ℝ)) * (δ / 2) := mul_nonneg (by linarith) (by positivity)
              linarith [mul_pos (show 0 < 2 * (t : ℝ) by linarith) hrw_pos]
          have hlt' : (1 - 2 * (t : ℝ)) * (δ / 2) + 2 * (t : ℝ) * r_w < δ := by nlinarith [t.2.1]
          refine ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]; exact hlt',
            fun h => by exact Complex.ofReal_ne_zero.2 hpos.ne' (add_left_eq_self.1 h)⟩
        · simp only [γ, ht, ↓reduceIte, S, mem_diff, Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left,
            mem_singleton_iff]
          refine ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrw_pos.le, norm_cis, mul_one]; exact hrw_lt,
            fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 hrw_pos.ne') (Complex.exp_ne_zero _) (add_left_eq_self.1 h)⟩
      exact hpc.isPreconnected
    let g : ℂ → ℝ := fun w => l.turn z w - (((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z).arg
    have hz_cl : z ∈ closure H \ {0} :=
      ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from hz)⟩
    have hS_sub : ∀ w ∈ S, w ∈ closure H \ {0} ∧ z ≠ w := fun w hw =>
      ⟨⟨subset_closure (hδ ⟨hw.1, hw.2⟩).2, fun h => by have := (hδ ⟨hw.1, hw.2⟩).2; rw [h] at this; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from this)⟩,
       hw.2.symm⟩
    have hgc : ContinuousOn g S := by
      have h1 : ContinuousOn (l.turn z) S :=
        hPL.1.comp (continuous_const.prodMk continuous_id).continuousOn fun w hw => ⟨hz_cl, (hS_sub w hw).1, (hS_sub w hw).2⟩
      have h2 : ContinuousOn (fun w => (((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z).arg) S := by
        refine Complex.continuousOn_arg.comp ?_ fun w hw => ?_
        · exact (((hlift_diff.continuousOn.mono fun w hw => (hδ ⟨hw.1, hw.2⟩).2).sub continuousOn_const).div
            (continuousOn_id.sub continuousOn_const) (fun w hw => sub_ne_zero.2 hw.2)).div_const _
        · have hb : ‖((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z - 1‖ < 1 := by
            simpa [Metric.mem_ball, Complex.dist_eq] using (hδ ⟨hw.1, hw.2⟩).1
          exact Complex.mem_slitPlane_iff.2 (Or.inl (by
            have := (Complex.abs_re_le_norm _).trans_lt hb
            rw [Complex.sub_re, Complex.one_re, abs_lt] at this; linarith))
      exact h1.sub h2
    have hg_arg : ∀ w ∈ S, ArgOf (g w) (deriv l.liftMap z) := fun w hw => by
      have hne_q : (l.liftMap w - l.liftMap z) / (w - z) ≠ 0 := by
        have hb : ‖((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z - 1‖ < 1 := by
          simpa [Metric.mem_ball, Complex.dist_eq] using (hδ ⟨hw.1, hw.2⟩).1
        intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hb; exact lt_irrefl 1 hb
      have hAq := (hPL.2 z hz_cl w (hS_sub w hw).1 (hS_sub w hw).2).1
      have hAr : ArgOf (((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z).arg
          (((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z) :=
        ⟨div_ne_zero hne_q (hderiv_ne z hz), (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have hdiv : ((l.liftMap w - l.liftMap z) / (w - z)) / (((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z) =
          deriv l.liftMap z := by field_simp [hne_q, hderiv_ne z hz]
      rw [← hdiv]
      exact argOf_div hAq hAr
    let w₀ : ℂ := z + (δ / 2 : ℝ)
    have hw₀S : w₀ ∈ S := ⟨by simp [w₀, Metric.mem_ball, abs_of_pos (half_pos hδpos)]; linarith,
      fun h => by have := add_left_eq_self.1 h; simp at this; linarith⟩
    refine ⟨g w₀, hg_arg w₀ hw₀S, ?_⟩
    have hg_eq : ∀ w ∈ S, l.turn z w = g w₀ + (((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z).arg := by
      intro w hw
      have hconst := arg_lifts_sub_const hS_pre hgc continuousOn_const
        (fun u hu => ⟨hg_arg u hu, hg_arg w₀ hw₀S⟩) hw hw₀S
      rw [sub_self] at hconst
      have : g w = g w₀ := by linarith
      dsimp only [g] at this; linarith
    have hlim_arg : Tendsto (fun w => (((l.liftMap w - l.liftMap z) / (w - z)) / deriv l.liftMap z).arg) (𝓝[≠] z) (𝓝 0) := by
      simpa only [Complex.arg_one] using
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl zero_lt_one))).tendsto.comp hratio
    refine (tendsto_const_nhds.add hlim_arg |> fun h => by simpa only [add_zero] using h).congr' ?_
    filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδpos)) self_mem_nhdsWithin] with w hw
    exact (hg_eq w hw).symm
  have harg_spec : ∀ z ∈ H, ArgOf (l.argument z) (deriv l.liftMap z) ∧
      Tendsto (l.turn z) (𝓝[≠] z) (𝓝 (l.argument z)) := fun z hz => by
    obtain ⟨θ, hθA, hθlim⟩ := hlim_z z hz
    have heq : l.argument z = θ := hθlim.limUnder_eq
    rw [heq]; exact ⟨hθA, hθlim⟩
  -- Local harmonicity: on a small ball `ball z r ⊆ H` where `‖deriv l.liftMap w / deriv l.liftMap z - 1‖ < 1/3`,
  -- for every `w ∈ ball z r`, `l.argument w = l.argument z + (Complex.log (deriv l.liftMap w / deriv l.liftMap z)).im`!
  have hharm : Harmonic H l.argument := by
    intro z hz
    have hdiff_d : DifferentiableOn ℂ (deriv l.liftMap) H := hlift_diff.deriv QuantumZipper.isOpen_H
    have hc := (hdiff_d.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hz)).div_const (deriv l.liftMap z)
    rw [div_self (hderiv_ne z hz)] at hc
    obtain ⟨r₁, hr₁, h1⟩ := Metric.isOpen_iff.1 QuantumZipper.isOpen_H z hz
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff.1 (hc.tendsto.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 3)))
    let r : ℝ := min r₁ r₂
    have hrpos : 0 < r := lt_min hr₁ hr₂
    have hr_sub : Metric.ball z r ⊆ H := (Metric.ball_subset_ball (min_le_left _ _)).trans h1
    have hr_ball : ∀ w ∈ Metric.ball z r, ‖deriv l.liftMap w / deriv l.liftMap z - 1‖ < 1 / 3 := fun w hw => by
      simpa [Metric.mem_ball, Complex.dist_eq] using h2 (lt_of_lt_of_le (Metric.mem_ball.1 hw) (min_le_right _ _))
    -- By FTC on the line segment `[w₁, w₂] ⊆ ball z r`, any chord slope lies within `1/3` of `deriv l.liftMap z` (hence within `1` of `deriv l.liftMap w₁` too!):
    have hconv_slope : ∀ w₁ ∈ Metric.ball z r, ∀ w₂ ∈ Metric.ball z r, w₁ ≠ w₂ →
        ‖((l.liftMap w₂ - l.liftMap w₁) / (w₂ - w₁)) / deriv l.liftMap z - 1‖ < 1 / 3 := by
      intro w₁ hw₁ w₂ hw₂ hne
      let γ : ℝ → ℂ := fun t => l.liftMap (w₁ + (t : ℂ) * (w₂ - w₁))
      let h_int : ℝ → ℂ := fun t => deriv l.liftMap (w₁ + (t : ℂ) * (w₂ - w₁)) / deriv l.liftMap z - 1
      have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, w₁ + (t : ℂ) * (w₂ - w₁) ∈ Metric.ball z r := fun t ht => by
        have := (convex_ball z r) hw₁ hw₂ (sub_nonneg.2 ht.2) ht.1 (by ring)
        simpa [smul_eq_mul, sub_mul, add_mul] using by convert this using 1; ring
      have hderiv_γ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv l.liftMap (w₁ + (t : ℂ) * (w₂ - w₁)) * (w₂ - w₁)) t := fun t ht => by
        have hd1 := (hlift_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hr_sub (hseg_mem t ht)))).hasDerivAt
        have hd2 : HasDerivAt (fun s : ℝ => w₁ + (s : ℂ) * (w₂ - w₁)) (w₂ - w₁) t := by
          simpa using (hasDerivAt_const t w₁).add ((Complex.ofRealCLM.hasDerivAt).mul_const (w₂ - w₁))
        exact hd1.comp t hd2
      have hint_γ : IntervalIntegrable (fun t : ℝ => deriv l.liftMap (w₁ + (t : ℂ) * (w₂ - w₁)) * (w₂ - w₁)) volume 0 1 :=
        (((hdiff_d.continuousOn.comp (by fun_prop) fun t ht => hr_sub (hseg_mem t (by simpa [uIcc_of_le zero_le_one] using ht)))).mul
          continuousOn_const).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv_γ t (by simpa [uIcc_of_le zero_le_one] using ht)) hint_γ
      have hγ0 : γ 0 = l.liftMap w₁ := by simp [γ]
      have hγ1 : γ 1 = l.liftMap w₂ := by simp [γ]
      rw [hγ0, hγ1] at hftc
      have hdiff_eq : ((l.liftMap w₂ - l.liftMap w₁) / (w₂ - w₁)) / deriv l.liftMap z - 1 =
          ∫ t in (0 : ℝ)..1, h_int t := by
        have h1' : (l.liftMap w₂ - l.liftMap w₁) / (w₂ - w₁) = ∫ t in (0 : ℝ)..1, deriv l.liftMap (w₁ + (t : ℂ) * (w₂ - w₁)) := by
          rw [← hftc, intervalIntegral.integral_mul_const, mul_div_cancel_right₀ _ (sub_ne_zero.2 hne.symm)]
        rw [h1', ← intervalIntegral.integral_div]
        have h2' : (1 : ℂ) = ∫ _ in (0 : ℝ)..1, (1 : ℂ) := by simp
        rw [h2', ← intervalIntegral.integral_sub]
        · exact (((hdiff_d.continuousOn.comp (by fun_prop) fun t ht => hr_sub (hseg_mem t (by simpa [uIcc_of_le zero_le_one] using ht)))).div_const _).intervalIntegrable
        · exact intervalIntegrable_const
      rw [hdiff_eq]
      have hcont_n : ContinuousOn (fun t : ℝ => ‖h_int t‖) (Icc 0 1) :=
        ((((hdiff_d.continuousOn.comp (by fun_prop) fun t ht => hr_sub (hseg_mem t ht)).div_const _).sub continuousOn_const)).norm
      obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hcont_n
      calc ‖∫ t in (0 : ℝ)..1, h_int t‖ ≤ ‖h_int t₀‖ * |(1 : ℝ) - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
              hmax ⟨(by simpa [uIoc_of_le zero_le_one] using ht).1.le, (by simpa [uIoc_of_le zero_le_one] using ht).2⟩
        _ = ‖h_int t₀‖ := by simp
        _ < 1 / 3 := hr_ball _ (hseg_mem t₀ ht₀)
    -- Helper: for any `a, b ∈ ball z r` with `a ≠ b`, `l.turn a b = l.argument a + (((l.liftMap b - l.liftMap a) / (b - a)) / deriv l.liftMap a).arg`!
    have hturn_seg : ∀ a ∈ Metric.ball z r, ∀ b ∈ Metric.ball z r, a ≠ b →
        l.turn a b = l.argument a + (((l.liftMap b - l.liftMap a) / (b - a)) / deriv l.liftMap a).arg := by
      intro a ha b hb hab
      let seg : ℝ → ℂ := fun t => a + (t : ℂ) * (b - a)
      have hseg_B : ∀ t ∈ Ioc (0 : ℝ) 1, seg t ∈ Metric.ball z r ∧ seg t ≠ a := fun t ht => by
        refine ⟨by have := (convex_ball z r) ha hb (sub_nonneg.2 ht.2) ht.1.le (by ring)
                   simpa [seg, smul_eq_mul, sub_mul, add_mul] using by convert this using 1; ring,
                fun h => mul_ne_zero (Complex.ofReal_ne_zero.2 ht.1.ne') (sub_ne_zero.2 hab.symm) (add_left_eq_self.1 h)⟩
      -- For every `t ∈ (0, 1]`, `((l.liftMap (seg t) - l.liftMap a)/(seg t - a)) / deriv l.liftMap a` lies in `ball 1 1`!
      have hrat_ball : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap a - 1‖ < 1 := fun t ht => by
        have h1' := hconv_slope a ha (seg t) (hseg_B t ht).1 (hseg_B t ht).2.symm
        have h2' := hr_ball a ha
        set u := ((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap z
        set v := deriv l.liftMap a / deriv l.liftMap z
        have hv_norm : 2 / 3 < ‖v‖ := by
          have := norm_sub_norm_le v 1
          rw [norm_one] at this; linarith [abs_sub_le_iff.1 (abs_norm_sub_norm_le v 1) |>.2]
        have hdiv : ((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap a - 1 = (u - v) / v := by
          dsimp only [u, v]; field_simp [hderiv_ne z hz, hderiv_ne a (hr_sub ha)]
        rw [hdiv, norm_div, div_lt_one (by linarith)]
        have huv : ‖u - v‖ ≤ ‖u - 1‖ + ‖v - 1‖ := by
          have : u - v = (u - 1) - (v - 1) := by ring
          rw [this]; exact norm_sub_le _ _
        linarith
      let φ : ℝ → ℝ := fun t => l.turn a (seg t) - (((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap a).arg
      have ha_cl : a ∈ closure H \ {0} :=
        ⟨subset_closure (hr_sub ha), fun h => by have := hr_sub ha; rw [h] at this; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from this)⟩
      have hφ_cont : ContinuousOn φ (Ioc 0 1) := by
        have h1' : ContinuousOn (fun t => l.turn a (seg t)) (Ioc 0 1) :=
          hPL.1.comp (continuous_const.prodMk (by unfold seg; fun_prop)).continuousOn fun t ht =>
            ⟨ha_cl, ⟨subset_closure (hr_sub (hseg_B t ht).1), fun h => by
              have := hr_sub (hseg_B t ht).1; rw [h] at this; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from this)⟩,
             (hseg_B t ht).2.symm⟩
        have h2' : ContinuousOn (fun t => (((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap a).arg) (Ioc 0 1) := by
          refine Complex.continuousOn_arg.comp ?_ fun t ht => Complex.mem_slitPlane_iff.2 (Or.inl (by
            have := (Complex.abs_re_le_norm _).trans_lt (hrat_ball t ht)
            rw [Complex.sub_re, Complex.one_re, abs_lt] at this; linarith))
          exact (((hlift_diff.continuousOn.comp (by unfold seg; fun_prop) fun t ht => hr_sub (hseg_B t ht).1).sub continuousOn_const).div
            ((by unfold seg; fun_prop : Continuous seg).continuousOn.sub continuousOn_const)
            fun t ht => sub_ne_zero.2 (hseg_B t ht).2).div_const _
        exact h1'.sub h2'
      have hφ_arg : ∀ t ∈ Ioc (0 : ℝ) 1, ArgOf (φ t) (deriv l.liftMap a) := fun t ht => by
        have hne_q : (l.liftMap (seg t) - l.liftMap a) / (seg t - a) ≠ 0 := by
          intro h0; have := hrat_ball t ht; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this; exact lt_irrefl 1 this
        have hAq := (hPL.2 a ha_cl (seg t) ⟨subset_closure (hr_sub (hseg_B t ht).1), fun h => by
          have := hr_sub (hseg_B t ht).1; rw [h] at this; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from this)⟩
          (hseg_B t ht).2.symm).1
        have hAr : ArgOf (((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap a).arg
            (((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap a) :=
          ⟨div_ne_zero hne_q (hderiv_ne a (hr_sub ha)), (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        have hdiv : ((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) /
            (((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap a) = deriv l.liftMap a := by
          field_simp [hne_q, hderiv_ne a (hr_sub ha)]
        rw [← hdiv]; exact argOf_div hAq hAr
      have hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 (l.argument a)) := by
        have hseg_lim : Tendsto seg (𝓝[>] 0) (𝓝[≠] a) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [seg] using (tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)))
            (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) h =>
              mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') (sub_ne_zero.2 hab.symm) (add_left_eq_self.1 h))
        have h1' : Tendsto (fun t => l.turn a (seg t)) (𝓝[>] 0) (𝓝 (l.argument a)) :=
          (harg_spec a (hr_sub ha)).2.comp hseg_lim
        have hd_a : HasDerivAt l.liftMap (deriv l.liftMap a) a :=
          (hlift_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hr_sub ha))).hasDerivAt
        have hslope_a : Tendsto (fun w => ((l.liftMap w - l.liftMap a) / (w - a)) / deriv l.liftMap a) (𝓝[≠] a) (𝓝 1) := by
          simpa [slope_def_field, div_self (hderiv_ne a (hr_sub ha))] using (hasDerivAt_iff_tendsto_slope.1 hd_a).div_const (deriv l.liftMap a)
        have h2' : Tendsto (fun t => (((l.liftMap (seg t) - l.liftMap a) / (seg t - a)) / deriv l.liftMap a).arg) (𝓝[>] 0) (𝓝 0) := by
          simpa only [Complex.arg_one] using
            ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl zero_lt_one))).tendsto.comp hslope_a).comp hseg_lim
        simpa only [sub_zero] using h1'.sub h2'
      -- `φ` is constant on `Ioc 0 1`, hence equals `φ 1` on all of `Ioc 0 1`, so `φ 1 = l.argument a`!
      have hφ_const : ∀ t ∈ Ioc (0 : ℝ) 1, φ t = φ 1 := fun t ht => by
        have := arg_lifts_sub_const isPreconnected_Ioc hφ_cont continuousOn_const
          (fun u hu => ⟨hφ_arg u hu, hφ_arg 1 ⟨zero_lt_one, le_rfl⟩⟩) ht ⟨zero_lt_one, le_rfl⟩
        rw [sub_self] at this; linarith
      have hφ1_eq : φ 1 = l.argument a := by
        have hlim2 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 1)) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun t ht => (hφ_const t ht).symm)
        exact tendsto_nhds_unique hlim2 hφ_lim
      have hseg1 : seg 1 = b := by simp [seg]
      dsimp only [φ] at hφ1_eq; rw [hseg1] at hφ1_eq; linarith
    have harg_eq_ball : ∀ w ∈ Metric.ball z r,
        l.argument w = l.argument z + (Complex.log (deriv l.liftMap w / deriv l.liftMap z)).im := by
      intro w hw
      by_cases hwz : w = z
      · subst hwz; simp [div_self (hderiv_ne z hz)]
      · have h1' := hturn_seg z (mem_ball_self hrpos) w hw (Ne.symm hwz)
        have h2' := hturn_seg w hw z (mem_ball_self hrpos) hwz
        have hsym : l.turn z w = l.turn w z :=
          (hPL.2 z ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from hz)⟩
            w ⟨subset_closure (hr_sub hw), fun h => by have := hr_sub hw; rw [h] at this; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from this)⟩
            (Ne.symm hwz)).2
        have hslope_eq : (l.liftMap z - l.liftMap w) / (z - w) = (l.liftMap w - l.liftMap z) / (w - z) := by
          have : z - w = -(w - z) := by ring
          have : l.liftMap z - l.liftMap w = -(l.liftMap w - l.liftMap z) := by ring
          rw [‹z - w = _›, ‹l.liftMap z - l.liftMap w = _›, neg_div_neg_eq]
        rw [hslope_eq] at h2'
        set q := (l.liftMap w - l.liftMap z) / (w - z)
        have hqz : ‖q / deriv l.liftMap z - 1‖ < 1 / 3 := hconv_slope z (mem_ball_self hrpos) w hw (Ne.symm hwz)
        have hdz : ‖deriv l.liftMap w / deriv l.liftMap z - 1‖ < 1 / 3 := hr_ball w hw
        have hqw : ‖q / deriv l.liftMap w - 1‖ < 1 := by
          have hv : 2 / 3 < ‖deriv l.liftMap w / deriv l.liftMap z‖ := by
            have := abs_norm_sub_norm_le (deriv l.liftMap w / deriv l.liftMap z) 1
            rw [norm_one, abs_le] at this; linarith
          have hdiv : q / deriv l.liftMap w - 1 =
              (q / deriv l.liftMap z - deriv l.liftMap w / deriv l.liftMap z) / (deriv l.liftMap w / deriv l.liftMap z) := by
            field_simp [hderiv_ne z hz, hderiv_ne w (hr_sub hw)]
          rw [hdiv, norm_div, div_lt_one (by linarith)]
          have : q / deriv l.liftMap z - deriv l.liftMap w / deriv l.liftMap z =
              (q / deriv l.liftMap z - 1) - (deriv l.liftMap w / deriv l.liftMap z - 1) := by ring
          rw [this]; linarith [norm_sub_le (q / deriv l.liftMap z - 1) (deriv l.liftMap w / deriv l.liftMap z - 1)]
        have hre_pos {u : ℂ} (hu : ‖u - 1‖ < 1) : 0 < u.re := by
          have := (Complex.abs_re_le_norm _).trans_lt hu
          rw [Complex.sub_re, Complex.one_re, abs_lt] at this; linarith
        have ha1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre_pos (hqz.trans (by norm_num))))
        have ha2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre_pos hqw))
        have ha3 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre_pos (hdz.trans (by norm_num))))
        have hne_q : q ≠ 0 := fun h0 => by rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hqz; linarith
        have hA_diff : ArgOf ((q / deriv l.liftMap z).arg - (q / deriv l.liftMap w).arg)
            (deriv l.liftMap w / deriv l.liftMap z) := by
          have hdiv : (q / deriv l.liftMap z) / (q / deriv l.liftMap w) = deriv l.liftMap w / deriv l.liftMap z := by
            field_simp [hne_q, hderiv_ne z hz, hderiv_ne w (hr_sub hw)]
          rw [← hdiv]
          exact argOf_div ⟨div_ne_zero hne_q (hderiv_ne z hz), (Complex.norm_mul_exp_arg_mul_I _).symm⟩
            ⟨div_ne_zero hne_q (hderiv_ne w (hr_sub hw)), (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        have hA_dw : ArgOf (deriv l.liftMap w / deriv l.liftMap z).arg (deriv l.liftMap w / deriv l.liftMap z) :=
          ⟨div_ne_zero (hderiv_ne w (hr_sub hw)) (hderiv_ne z hz), (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        have harg_eq := arg_close_eq hA_diff hA_dw (by
          rw [abs_lt] at ha1 ha2 ha3 ⊢; unfold fullTurn; constructor <;> linarith [Real.pi_pos])
        rw [Complex.log_im]; linarith
    have hlog_diff : DifferentiableOn ℂ (fun w => Complex.log (deriv l.liftMap w / deriv l.liftMap z)) (Metric.ball z r) :=
      fun w hw => ((Complex.differentiableAt_log (Complex.mem_slitPlane_iff.2 (Or.inl (by
        have := (Complex.abs_re_le_norm _).trans_lt ((hr_ball w hw).trans (by norm_num : (1 : ℝ) / 3 < 1))
        rw [Complex.sub_re, Complex.one_re, abs_lt] at this; linarith)))).comp w
        ((hdiff_d.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hr_sub hw))).div_const _)).differentiableWithinAt
    have hharm_loc : InnerProductSpace.HarmonicAt
        (fun w => l.argument z + (Complex.log (deriv l.liftMap w / deriv l.liftMap z)).im) z :=
      (InnerProductSpace.harmonicAt_const _).add ((hlog_diff.analyticOnNhd isOpen_ball z (mem_ball_self hrpos)).harmonicAt_im)
    exact (InnerProductSpace.harmonicAt_congr_nhds
      (Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hrpos)) fun w hw => (harg_eq_ball w hw).symm)).1 hharm_loc
  exact ⟨hharm.continuousOn, hharm, harg_spec⟩

/-! ### Part 4: Exact algebraic cancellation of `e.extMean` and exact bank values -/

/-- Exact cancellation of all three singular terms in `Lens.field` against `e.chartTerm`. -/
theorem lens_extMean_cancellation {e : PlaneRay} {p : Seed} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {l : Lens} (hv : l.valid) (hsub : l.physical ⊆ e.exterior s)
    {z : ℂ} (hz : z ∈ H) :
    let F := l.liftMap
    let Φ := fun u => e.jCoord s (l.project u)
    let Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s)
    let L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s)
    let α := (Q (l.project z)).im - (F z).im
    let β := (L (l.project z)).im - (F z).im + l.argument z
    ArgOf α (Φ z) ∧ ArgOf β (-deriv Φ z) ∧
      e.extMean p s (l.project z) - (p.A + p.σ) * (F z).im - p.b * (F z).re - p.σ * l.argument z =
        (e.lifted p.ρ s).harmonic p.q p.C (Φ z) + p.a * α - p.σ * β + p.b * Real.log ‖Φ z‖ - π * p.σ := by
  intro F Φ Q L α β
  have hU := hv.1
  have hlift_diff : DifferentiableOn ℂ F H := fun u hu => by
    obtain ⟨w, _, hweq⟩ := hU.2.2.1.mapsTo ⟨u, hu, rfl⟩
    have hne : (pt ∘ unpack ∘ l.chart) (pt u) ≠ pole := by rw [← hweq]; exact OnePoint.coe_ne_infty w
    exact (hU.2.2.2.2 u ⟨u, hu, rfl⟩ hne).differentiableWithinAt
  have hlift_inj : InjOn F H := fun z₁ hz₁ z₂ hz₂ heq =>
    OnePoint.coe_injective (hU.2.2.1.injOn ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ (congrArg pt heq))
  have hw_ext : l.project z ∈ e.exterior s := hsub ⟨F z, by
    obtain ⟨w, hw, hweq⟩ := hU.2.2.1.mapsTo ⟨z, hz, rfl⟩
    exact (OnePoint.coe_injective hweq.symm).symm ▸ hw, rfl⟩
  have hQ := extLog_Q_spec hf
  have hL := extLog_L_spec hf
  have hQ_exp : Complex.exp (Q (l.project z)) = l.project z * Φ z / Real.exp s := hQ.2.2 _ hw_ext
  have hL_exp : Complex.exp (L (l.project z)) = -(l.project z) ^ 2 * deriv (e.jCoord s) (l.project z) / Real.exp s := hL.2.2 _ hw_ext
  have hΦ_ne : Φ z ≠ 0 := (jCoord_mem hf hw_ext).2
  have hexp_F : l.project z = Complex.exp (F z) := rfl
  -- 1. `Real.log ‖Φ z‖ = (Q (l.project z)).re + s - (F z).re` and `ArgOf α (Φ z)`:
  have hQ_re : (Q (l.project z)).re + s - (F z).re = Real.log ‖Φ z‖ := by
    have hnorm := congrArg norm hQ_exp
    rw [Complex.norm_exp, hexp_F, norm_div, norm_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le] at hnorm
    have h1 : Real.exp ((Q (l.project z)).re + s - (F z).re) = ‖Φ z‖ := by
      rw [Real.exp_sub, Real.exp_add, hnorm]
      field_simp [(Real.exp_pos _).ne']
    rw [← h1, Real.log_exp]
  have hα : ArgOf α (Φ z) := by
    refine ⟨hΦ_ne, ?_⟩
    have h1 : Complex.exp (Q (l.project z) - (F z - (s : ℂ))) = Φ z := by
      rw [Complex.exp_sub, Complex.exp_sub, hQ_exp, ← hexp_F, Complex.ofReal_exp]
      field_simp [Complex.exp_ne_zero]
    have hre : (Q (l.project z) - (F z - (s : ℂ))).re = Real.log ‖Φ z‖ := by
      simp [← hQ_re]; ring
    have him : (Q (l.project z) - (F z - (s : ℂ))).im = α := by simp [α]
    rw [← h1, ← Complex.re_add_im (Q (l.project z) - (F z - (s : ℂ))), hre, him, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hΦ_ne), cis]
  -- 2. Derivative chain rule for `Φ = e.jCoord s ∘ Complex.exp ∘ F` and `ArgOf β (-deriv Φ z)`:
  have hd_F : HasDerivAt F (deriv F z) z :=
    (hlift_diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).hasDerivAt
  have hd_proj : HasDerivAt l.project (l.project z * deriv F z) z := by
    simpa [mul_comm] using hd_F.cexp
  have hd_j : HasDerivAt (e.jCoord s) (deriv (e.jCoord s) (l.project z)) (l.project z) :=
    ((differentiableOn_jCoord hf).differentiableAt
      ((points_physicalExterior_of_reciprocal hf) ▸ (win (e.exterior s)).isOpen.mem_nhds hw_ext
        |> fun _ => by exact (isConformalBijection_chart hf).1 |> fun _ =>
          ((isOpen_iff_mem_nhds.1 (SmallGammaGeodesics.CC.isOpen_image_conf puncDisc.isOpen
            (isConformalBijection_chart hf).1 (isConformalBijection_chart hf).2.injOn)) _ (exterior_eq hf ▸ hw_ext)))).hasDerivAt
  have hd_Φ : deriv Φ z = deriv (e.jCoord s) (l.project z) * (l.project z * deriv F z) :=
    (hd_j.comp z hd_proj).deriv
  have hdF_ne : deriv F z ≠ 0 := SmallGammaGeodesics.CC.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hlift_diff hlift_inj hz
  have hdj_ne : deriv (e.jCoord s) (l.project z) ≠ 0 := by
    have h1 := hasDerivAt_jCoord hf hw_ext
    rw [h1.deriv]
    exact inv_ne_zero (SmallGammaGeodesics.CC.deriv_ne_zero_of_injOn puncDisc.isOpen
      (isConformalBijection_chart hf).1 (isConformalBijection_chart hf).2.injOn (jCoord_mem hf hw_ext))
  have hdΦ_ne : -deriv Φ z ≠ 0 := neg_ne_zero.2 (by rw [hd_Φ]; exact mul_ne_zero hdj_ne (mul_ne_zero (Complex.exp_ne_zero _) hdF_ne))
  have hL_ratio : Complex.exp (L (l.project z) - (F z - (s : ℂ))) = (-deriv Φ z) / deriv F z := by
    rw [Complex.exp_sub, Complex.exp_sub, hL_exp, hd_Φ, ← hexp_F, Complex.ofReal_exp]
    field_simp [Complex.exp_ne_zero, hdF_ne]; ring
  have hA_ratio : ArgOf ((L (l.project z)).im - (F z).im) ((-deriv Φ z) / deriv F z) := by
    have hne : (-deriv Φ z) / deriv F z ≠ 0 := div_ne_zero hdΦ_ne hdF_ne
    refine ⟨hne, ?_⟩
    have hnorm := congrArg norm hL_ratio
    rw [Complex.norm_exp] at hnorm
    have hre : (L (l.project z) - (F z - (s : ℂ))).re = Real.log ‖(-deriv Φ z) / deriv F z‖ := by
      rw [← hnorm, Real.log_exp]
    have him : (L (l.project z) - (F z - (s : ℂ))).im = (L (l.project z)).im - (F z).im := by simp
    rw [← hL_ratio, ← Complex.re_add_im (L (l.project z) - (F z - (s : ℂ))), hre, him, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hne), cis]
  have hβ : ArgOf β (-deriv Φ z) := by
    have hmul : ((-deriv Φ z) / deriv F z) * deriv F z = -deriv Φ z := div_mul_cancel₀ _ hdF_ne
    rw [← hmul]
    exact argOf_product hA_ratio ((lens_argument_spec hv).2.2 z hz).1
  -- 3. Pure algebraic identity: `p.a = 2 * p.σ + p.A` cancels ALL singular terms!
  refine ⟨hα, hβ, ?_⟩
  unfold PlaneRay.extMean PlaneRay.chartTerm
  have ha_eq : p.a = 2 * p.σ + p.A := rfl
  dsimp only [Q, L, Φ, α, β]
  rw [← hQ_re, ha_eq]
  ring

/-- For `φ ∈ (0, 2π)`, `(1 - cis φ).arg = (φ - π) / 2`. -/
theorem arg_one_sub_cis {φ : ℝ} (h0 : 0 < φ) (h2 : φ < fullTurn) :
    (1 - cis φ).arg = (φ - π) / 2 := by
  have hsin_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by unfold fullTurn at h2; linarith)
  have heq : 1 - cis φ = ((2 * Real.sin (φ / 2) : ℝ) : ℂ) * cis ((φ - π) / 2) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, cis, Complex.exp_mul_I, Complex.add_re,
        Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
        Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul]
      rw [show (φ - π) / 2 = φ / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
      have hcos := Real.cos_two_mul' (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at hcos
      nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]
    · simp only [Complex.sub_im, Complex.one_im, cis, Complex.exp_mul_I, Complex.add_im,
        Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
        Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, Complex.cos_ofReal_re, zero_sub]
      rw [show (φ - π) / 2 = φ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
      have hsin := Real.sin_two_mul (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at hsin
      linarith
  have hne : 1 - cis φ ≠ 0 := by
    rw [heq]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _)
  have hA1 : ArgOf (1 - cis φ).arg (1 - cis φ) := ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hA2 : ArgOf ((φ - π) / 2) (1 - cis φ) := by
    refine ⟨hne, ?_⟩
    have hnorm : ‖1 - cis φ‖ = 2 * Real.sin (φ / 2) := by
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_cis, mul_one]
    rw [hnorm]; exact heq.symm
  exact arg_close_eq hA1 hA2 (by
    have h1 := Complex.arg_mem_Ioc (1 - cis φ)
    unfold fullTurn at h2 ⊢; rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, Real.pi_pos])

/-- Exact right-bank boundary value: `-lam p.q`. -/
theorem right_bank_value (p : Seed) (hp : p.good) (u X θ : ℝ)
    (hX : X ∈ Ioo 0 fullTurn) (hθ : θ ∈ Ioo (-(u + X)) (-u)) :
    (CircleWord.reciprocal (-u) (-(u + X)) p.ρ).harmonic p.q p.C (cis θ) +
      p.a * θ - p.σ * (θ - π / 2) - π * p.σ = -lam p.q := by
  have hsq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  have h1 : cis θ * cis u = cis (θ + u + fullTurn) := by
    rw [← N21_2.cis_add, add_assoc, N21_2.cis_add]
    have : cis fullTurn = 1 := by unfold fullTurn; simpa using N21_2.cis_int 1
    rw [this, mul_one]
  have h2 : cis θ * cis (u + X) = cis (θ + u + X) := by
    rw [← N21_2.cis_add]; ring_nf
  have harg1 : (1 - cis θ * cis u).arg = (θ + u + fullTurn - π) / 2 := by
    rw [h1]; exact arg_one_sub_cis (by linarith [hθ.1, hX.2]) (by linarith [hθ.2])
  have harg2 : (1 - cis θ * cis (u + X)).arg = (θ + u + X - π) / 2 := by
    rw [h2]; exact arg_one_sub_cis (by linarith [hθ.1]) (by linarith [hθ.2, hX.2])
  unfold CircleWord.harmonic CircleWord.reciprocal Seed.a Seed.A Seed.r Seed.C lam
  simp only [CircleWord.Idx, List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, CircleWord.v, CircleWord.ρ, List.get_eq_getElem, List.getElem_cons_zero,
    neg_neg]
  rw [harg1, harg2]
  unfold fullTurn
  field_simp [hsq, Real.pi_pos.ne']
  ring

/-- Exact left-bank boundary value: `lam p.q - p.r`. -/
theorem left_bank_value (p : Seed) (hp : p.good) (u X θ : ℝ)
    (hX : X ∈ Ioo 0 fullTurn) (hθ : θ ∈ Ioo (-u) (fullTurn - (u + X))) :
    (CircleWord.reciprocal (-u) (-(u + X)) p.ρ).harmonic p.q p.C (cis θ) +
      p.a * (θ - fullTurn) - p.σ * (θ - fullTurn - π / 2) - π * p.σ = lam p.q - p.r := by
  have hsq : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  have h1 : cis θ * cis u = cis (θ + u) := (N21_2.cis_add θ u).symm
  have h2 : cis θ * cis (u + X) = cis (θ + u + X) := by
    rw [← N21_2.cis_add]; ring_nf
  have harg1 : (1 - cis θ * cis u).arg = (θ + u - π) / 2 := by
    rw [h1]; exact arg_one_sub_cis (by linarith [hθ.1]) (by linarith [hθ.2, hX.1])
  have harg2 : (1 - cis θ * cis (u + X)).arg = (θ + u + X - π) / 2 := by
    rw [h2]; exact arg_one_sub_cis (by linarith [hθ.1, hX.1]) (by linarith [hθ.2])
  unfold CircleWord.harmonic CircleWord.reciprocal Seed.a Seed.A Seed.r Seed.C lam
  simp only [CircleWord.Idx, List.length_singleton, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, CircleWord.v, CircleWord.ρ, List.get_eq_getElem, List.getElem_cons_zero,
    neg_neg]
  rw [harg1, harg2]
  unfold fullTurn
  field_simp [hsq, Real.pi_pos.ne']
  ring

/-! ### Part 5: Identification of the harmonic lens mean via `n26_2.2` removability at `0` and `∞` -/

/-- Any harmonic function `u` on `H` with boundary values `(coneHeights p d).value` on `ℝ \ {0}`
whose difference from `(coneHeights p d).mean` satisfies `chartBound` near `0` and `∞` (under `w ↦ -1/w`)
equals `(coneHeights p d).mean` identically on `H`. -/
theorem eq_coneHeights_mean_of_boundary_and_chartBound (p : Seed) (d : ℝ) {u : ℂ → ℝ}
    (hu : Harmonic H u)
    (hbdry : ∀ x : ℝ, x ≠ 0 → Tendsto u (𝓝[H] (x : ℂ)) (𝓝 ((coneHeights p d).value x)))
    (hb0 : ∃ r > 0, chartBound (fun z => u z - (coneHeights p d).mean z) r)
    (hbInf : ∃ r > 0, chartBound (fun w => u (-1 / w) - (coneHeights p d).mean (-1 / w)) r) :
    ∀ z ∈ H, u z = (coneHeights p d).mean z := by
  let m := (coneHeights p d).mean
  have hm : InteractingSLE.IsBoundedHarmonicExtension (coneHeights p d).value
      ((coneHeights p d).changes : Set ℝ) m :=
    Classical.epsilon_spec ⟨_, coneHeights_mean_explicit p d⟩
  let f : ℂ → ℝ := fun z => u z - m z
  have hf_harm : Harmonic H f := fun z hz => (hu z hz).sub (hm.1 z hz)
  have hf_real : ∀ x : ℝ, x ≠ 0 → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx => by
    have h1 := hbdry x hx
    have h2 := hm.2.2 x (by simpa [coneHeights] using hx)
    simpa only [sub_self] using h1.sub h2
  -- 1. Remove `0` using `IGBlueprint.n26_2.2`:
  obtain ⟨r₁, hr₁, hcb₁⟩ := hb0
  have hf0 : Tendsto f (𝓝[H] (0 : ℂ)) (𝓝 0) :=
    (n26_2.2 r₁ hr₁ f (hf_harm.mono fun z hz => hz.1) hcb₁ 0 ⟨neg_lt_zero.2 hr₁, hr₁⟩
      fun x _ hne => hf_real x hne).1
  -- 2. Remove `∞` via `w ↦ -1 / w` using `IGBlueprint.n26_2.2`:
  let g : ℂ → ℝ := fun w => f (-1 / w)
  have hinv_H : ∀ w ∈ H, -1 / w ∈ H := fun w hw => by
    show 0 < (-1 / w).im
    have hne : w ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from hw)
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos hw (Complex.normSq_pos.2 hne)
  have hinv_diff : DifferentiableOn ℂ (fun w : ℂ => -1 / w) H := fun w hw => by
    have hne : w ≠ 0 := fun h => by rw [h] at hw; exact lt_irrefl 0 (show 0 < (0 : ℂ).im from hw)
    exact (differentiableAt_const (-1 : ℂ) |>.div differentiableAt_id hne).differentiableWithinAt
  have hg_harm : Harmonic H g :=
    LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hf_harm hinv_diff hinv_H
  have hg_real : ∀ x : ℝ, x ≠ 0 → Tendsto g (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx => by
    have hlim_inv : Tendsto (fun w : ℂ => -1 / w) (𝓝[H] (x : ℂ)) (𝓝[H] (((-1 / x : ℝ) : ℂ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.eventually_of_mem self_mem_nhdsWithin fun w hw => hinv_H w hw)
      have h1 : Tendsto (fun w : ℂ => -1 / w) (𝓝 (x : ℂ)) (𝓝 (-1 / (x : ℂ))) :=
        (tendsto_const_nhds.div tendsto_id (Complex.ofReal_ne_zero.2 hx))
      have h2 : (-1 / (x : ℂ)) = ((-1 / x : ℝ) : ℂ) := by push_cast; rfl
      rw [h2] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact (hf_real (-1 / x) (div_ne_zero (by norm_num) hx)).comp hlim_inv
  obtain ⟨r₂, hr₂, hcb₂⟩ := hbInf
  have hg0 : Tendsto g (𝓝[H] (0 : ℂ)) (𝓝 0) :=
    (n26_2.2 r₂ hr₂ g (hg_harm.mono fun w hw => hw.1) hcb₂ 0 ⟨neg_lt_zero.2 hr₂, hr₂⟩
      fun x _ hne => hg_real x hne).1
  -- 3. Global boundedness of `f` on `H` by splitting into `‖z‖ < δ₁`, `‖z‖ > δ₂⁻¹`, and the compact half-annulus:
  obtain ⟨δ₁, hδ₁, hsmall⟩ := Metric.mem_nhdsWithin_iff.1 (hf0 (Metric.ball_mem_nhds 0 one_pos))
  obtain ⟨δ₂, hδ₂, hbig⟩ := Metric.mem_nhdsWithin_iff.1 (hg0 (Metric.ball_mem_nhds 0 one_pos))
  let K : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ δ₁ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 / δ₂}
  have hK_comp : IsCompact K := by
    have hcl : IsClosed K :=
      (isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    exact (isCompact_closedBall (0 : ℂ) (2 / δ₂)).of_isClosed_subset hcl fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.2
  let F_ext : ℂ → ℝ := fun z => if 0 < z.im then f z else 0
  have hF_cont : ContinuousOn F_ext K := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with him0 | himpos
    · have hre_ne : z.re ≠ 0 := fun h0 => by
        have hz0 : z = 0 := Complex.ext h0 him0.symm
        rw [hz0, norm_zero] at hz; linarith [hz.2.1]
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him0.symm)
      have hF0 : F_ext z = 0 := by simp [F_ext, ← him0]
      rw [ContinuousWithinAt, hF0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hf_real z.re hre_ne (Metric.ball_mem_nhds 0 hε))
      refine ⟨δ, hδ, fun w _ hwdist => ?_⟩
      by_cases hwH : 0 < w.im
      · simp only [F_ext, hwH, ↓reduceIte]
        exact hball ⟨by simpa [← hz_eq] using hwdist, hwH⟩
      · simp [F_ext, hwH, hε]
    · have hcont_at : ContinuousAt F_ext z :=
        (hf_harm.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds himpos)).congr
          (Filter.eventually_of_mem (QuantumZipper.isOpen_H.mem_nhds himpos) fun w hw => (if_pos hw).symm)
      exact hcont_at.continuousWithinAt
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hF_cont
  have hf_bdd : ∃ B : ℝ, ∀ z ∈ H, |f z| ≤ B := by
    refine ⟨max 1 M, fun z hz => ?_⟩
    by_cases h1 : ‖z‖ < δ₁
    · have := hsmall ⟨by simpa [Metric.mem_ball, dist_zero_right] using h1, hz⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at this
      exact this.le.trans (le_max_left 1 M)
    · by_cases h2 : 2 / δ₂ < ‖z‖
      · have hne : z ≠ 0 := fun h => by rw [h, norm_zero] at h2; linarith [div_pos (two_pos) hδ₂]
        have hw_H : -1 / z ∈ H := hinv_H z hz
        have hw_norm : ‖-1 / z‖ < δ₂ := by
          rw [norm_div, norm_neg, norm_one, div_lt_iff₀ (norm_pos_iff.2 hne)]
          have : 2 < δ₂ * ‖z‖ := (div_lt_iff₀ hδ₂).1 h2 |> by linarith
          linarith
        have hinv_inv : -1 / (-1 / z) = z := by field_simp [hne]
        have := hbig ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw_norm, hw_H⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at this
        dsimp only [g] at this; rw [hinv_inv] at this
        exact this.le.trans (le_max_left 1 M)
      · push_neg at h1 h2
        have hzK : z ∈ K := ⟨(show 0 < z.im from hz).le, by linarith, h2⟩
        have hle := hM z hzK
        simp only [F_ext, show 0 < z.im from hz, ↓reduceIte, Real.norm_eq_abs] at hle
        exact hle.trans (le_max_right 1 M)
  -- 4. Uniqueness of bounded harmonic extension on `H` gives `f ≡ 0`!
  have hf_ext : InteractingSLE.IsBoundedHarmonicExtension (fun _ => (0 : ℝ)) ∅ f :=
    ⟨hf_harm, hf_bdd, fun x _ => by
      by_cases hx : x = 0
      · subst hx; simpa using hf0
      · exact hf_real x hx⟩
  have h0_ext : InteractingSLE.IsBoundedHarmonicExtension (fun _ => (0 : ℝ)) ∅ (fun _ => 0) :=
    ⟨fun z _ => InnerProductSpace.harmonicAt_const 0, ⟨0, fun _ _ => by simp⟩,
      fun _ _ => tendsto_const_nhds⟩
  intro z hz
  have hfz0 : f z = 0 :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension Set.finite_empty hf_ext h0_ext hz
  linarith

/-! ### Part 6: Slit-region openness, sheet identities, and clopen lens complements -/

/-- For any ray with `TipProps` (`e.η` continuous, `→ 0` at `atBot`, `→ ∞` at `atTop`),
`e.slitRegion = (insert 0 (range e.η))ᶜ` is open. -/
theorem isOpen_slitRegion_of_tipProps {e : PlaneRay} (he : N29_1.TipProps e) :
    IsOpen e.slitRegion := by
  unfold PlaneRay.slitRegion
  refine IsClosed.isOpen_compl ?_
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · right
    -- Eventually `u k ≠ 0`, so `u k = e.η (s k)` with `‖e.η (s k)‖` bounded away from `0` and `∞`:
    have hev_ne : ∀ᶠ k in atTop, u k ≠ 0 :=
      hlim.eventually (isOpen_ne.mem_nhds hz0)
    have hev_lb : ∀ᶠ k in atTop, ‖z‖ / 2 < ‖u k‖ :=
      hlim.norm.eventually (Ioi_mem_nhds (half_lt_self (norm_pos_iff.2 hz0)))
    have hev_ub : ∀ᶠ k in atTop, ‖u k‖ < ‖z‖ + 1 :=
      hlim.norm.eventually (Iio_mem_nhds (lt_add_one ‖z‖))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_ne.and (hev_lb.and hev_ub))
    have hex (k : ℕ) : ∃ s : ℝ, e.η s = u (k + N) := by
      rcases hu (k + N) with h0 | ⟨s, hs⟩
      · exact ((hN (k + N) (Nat.le_add_left N k)).1 h0).elim
      · exact ⟨s, hs⟩
    choose s hs using hex
    obtain ⟨S_lo, hS_lo⟩ := he.eventually_mem_atBot
      (Metric.ball_mem_nhds 0 (half_pos (norm_pos_iff.2 hz0)))
    obtain ⟨S_hi, hS_hi⟩ := eventually_atTop.1
      ((tendsto_norm_atTop_iff_cobounded.2 he.infty).eventually_gt_atTop (‖z‖ + 1))
    have hs_mem (k : ℕ) : s k ∈ Icc S_lo S_hi := by
      constructor
      · by_contra hlt
        have h1 := hS_lo (s k) (le_of_not_ge hlt)
        rw [Metric.mem_ball, dist_zero_right, hs k] at h1
        linarith [(hN (k + N) (Nat.le_add_left N k)).2.1]
      · by_contra hgt
        have h1 := hS_hi (s k) (le_of_not_ge hgt)
        rw [hs k] at h1
        linarith [(hN (k + N) (Nat.le_add_left N k)).2.2]
    obtain ⟨t₀, -, φ, hφ, hts⟩ := isCompact_Icc.tendsto_subseq hs_mem
    have hηlim : Tendsto (fun k => u (φ k + N)) atTop (𝓝 (e.η t₀)) :=
      ((he.cont.tendsto t₀).comp hts).congr fun k => hs (φ k)
    have hulim : Tendsto (fun k => u (φ k + N)) atTop (𝓝 z) :=
      hlim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
    exact ⟨t₀, tendsto_nhds_unique hηlim hulim⟩

/-- Shift identity between adjacent sheets: `(sheets p θ γ 1).pos s = deck 1 ((sheets p θ γ 0).pos s)`. -/
theorem sheets_succ_pos (γ : Ray) (p : Seed) (θ s : ℝ) :
    (sheets p θ γ 1).pos s = deck 1 ((sheets p θ γ 0).pos s) := by
  simp only [sheets, Passage.logLine, Function.comp_apply, deck_zero]

/-- For a ray with `LogProps e`, `Complex.exp '' range (sheets p θ e.sequence 0).pos = range e.η`. -/
theorem exp_image_range_sheets_zero {e : PlaneRay} (he : N29_1.LogProps e) (p : Seed) (θ : ℝ) :
    Complex.exp '' range (sheets p θ e.sequence 0).pos = range e.η := by
  ext z
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨s, ?_⟩
    have h0 : e.addIndex 0 = e := by simp [PlaneRay.addIndex]
    have h1 := N29_1.exp_logLine he 0 0 p θ s
    rw [h0] at h1
    have h2 := N29_1.atPoint_sequence he.toTipProps 0 s
    rw [h0] at h2
    exact (h1.trans h2).symm
  · rintro ⟨s, rfl⟩
    refine ⟨(sheets p θ e.sequence 0).pos s, ⟨s, rfl⟩, ?_⟩
    have h0 : e.addIndex 0 = e := by simp [PlaneRay.addIndex]
    have h1 := N29_1.exp_logLine he 0 0 p θ s
    rw [h0] at h1
    have h2 := N29_1.atPoint_sequence he.toTipProps 0 s
    rw [h0] at h2
    exact h1.trans h2

/-- `Complex.exp` maps `a₀.gapRegion a₁` bijectively onto `a₀.slitRegion` whenever `a₀.pos` is a
`ProperLine`, `a₁.pos = deck 1 ∘ a₀.pos`, and `upSet (deck 1 ∘ a₀.pos) ⊆ upSet a₀.pos`. -/
theorem bijOn_exp_gapRegion_of_upSet {a₀ a₁ : Passage}
    (ha₀ : ProperLine a₀.pos) (ha₁_eq : a₁.pos = deck 1 ∘ a₀.pos)
    (hUU1 : upSet (deck 1 ∘ a₀.pos) ⊆ upSet a₀.pos) :
    BijOn Complex.exp (a₀.gapRegion a₁) a₀.slitRegion := by
  have hDD1 : downSet a₀.pos ⊆ downSet (deck 1 ∘ a₀.pos) := by
    intro u hu
    obtain ⟨_, _, _, hcov, _, _, _, _, _⟩ := (properLine_deck ha₀ 1).sides'
    have hnot_up : u ∉ upSet (deck 1 ∘ a₀.pos) := fun h =>
      Set.disjoint_left.1 ha₀.sides'.2.2.1 (hUU1 h) hu
    have hnot_r : u ∉ range (deck 1 ∘ a₀.pos) := by
      rintro ⟨t, rfl⟩
      have hcl : deck 1 (a₀.pos t) ∈ closure (upSet (deck 1 ∘ a₀.pos)) :=
        ((properLine_deck ha₀ 1).subset_closure_sides ⟨t, rfl⟩).1
      obtain ⟨v, hvD, hvU⟩ := mem_closure_iff.1 (closure_mono hUU1 hcl) (downSet a₀.pos) ha₀.sides'.2.1 hu
      exact Set.disjoint_left.1 ha₀.sides'.2.2.1 hvU hvD
    exact (hcov.symm ▸ hnot_r : u ∈ upSet (deck 1 ∘ a₀.pos) ∪ downSet (deck 1 ∘ a₀.pos)).resolve_left hnot_up
  have hgap : a₀.gapRegion a₁ = upSet a₀.pos ∩ downSet (deck 1 ∘ a₀.pos) := by
    unfold Passage.gapRegion Passage.above Passage.below; rw [ha₁_eq]; rfl
  rw [hgap]
  refine ⟨?_, injOn_exp_gapRegion ha₀ hUU1, ?_⟩
  · intro z ⟨hzu, hzd⟩
    rw [Passage.slitRegion, mem_compl_iff, mem_insert_iff]
    rintro (h0 | ⟨w, ⟨t, rfl⟩, hexp⟩)
    · exact Complex.exp_ne_zero z h0.symm
    · rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hzk : z = deck (-k) (a₀.pos t) := by
        simp only [deck_apply, fullTurn]
        have : z = a₀.pos t - (k : ℂ) * (2 * ↑π * Complex.I) := by linear_combination -hk
        rw [this]; push_cast; ring
      have hmem_k : z ∈ range (deck (-k) ∘ a₀.pos) := ⟨t, hzk.symm⟩
      rcases lt_trichotomy (-k) 0 with hneg | hzero | hpos
      · have hcl : z ∈ closure (downSet (deck (-k) ∘ a₀.pos)) :=
          ((properLine_deck ha₀ (-k)).subset_closure_sides hmem_k).2
        have hcl0 : z ∈ closure (downSet a₀.pos) :=
          closure_mono (downSet_deck_monotone ha₀ hDD1 hneg.le) hcl
        exact ha₀.sides'.2.2.1.closure_right.le_bot ⟨hzu, hcl0⟩
      · rw [hzero] at hmem_k
        have hmem0 : z ∈ range a₀.pos := by simpa [deck_zero] using hmem_k
        exact (ha₀.sides'.2.2.2.1 ▸ Or.inl hzu : z ∉ range a₀.pos) hmem0
      · have hcl : z ∈ closure (upSet (deck (-k) ∘ a₀.pos)) :=
          ((properLine_deck ha₀ (-k)).subset_closure_sides hmem_k).1
        have hcl1 : z ∈ closure (upSet (deck 1 ∘ a₀.pos)) :=
          closure_mono (upSet_deck_antitone ha₀ hUU1 (by omega : (1 : ℤ) ≤ -k)) hcl
        exact (properLine_deck ha₀ 1).sides'.2.2.1.symm.closure_right.le_bot ⟨hzd, hcl1⟩
  · intro w hw
    rw [Passage.slitRegion, mem_compl_iff, mem_insert_iff] at hw
    push_neg at hw
    obtain ⟨hw0, hwnot⟩ := hw
    let z₀ : ℂ := Complex.log w
    have hexp0 : Complex.exp z₀ = w := Complex.exp_log hw0
    have hnot_range : ∀ k : ℤ, deck k z₀ ∉ range a₀.pos := by
      rintro k ⟨t, ht⟩
      apply hwnot
      refine ⟨a₀.pos t, mem_range_self t, ?_⟩
      rw [ht, deck_apply, fullTurn, Complex.exp_add, mul_assoc,
        show (2 * ↑π : ℂ) * ((k : ℂ) * Complex.I) = (k : ℂ) * (2 * ↑π * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp0]
    obtain ⟨M, hM⟩ := ha₀.exists_im_bound (z₀.re - 1) (z₀.re + 1)
    have hfar_up : ∃ K : ℤ, ∀ k : ℤ, K ≤ k → deck k z₀ ∈ upSet a₀.pos := by
      obtain ⟨K, hK⟩ := exists_int_gt ((M + 1 - z₀.im) / fullTurn)
      refine ⟨K, fun k hk => ?_⟩
      refine ha₀.mem_upSet_of_ray (z := deck k z₀) fun s hs t ht => ?_
      have hre : (a₀.pos t).re = z₀.re := by
        have := congrArg Complex.re ht; simp [deck_apply, fullTurn] at this; exact this
      have him : (a₀.pos t).im = z₀.im + fullTurn * (k : ℝ) + s := by
        have := congrArg Complex.im ht; simp [deck_apply, fullTurn] at this; linarith
      have hbd := hM t ⟨by linarith, by linarith⟩
      have hft : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have hk' : (M + 1 - z₀.im) / fullTurn < (k : ℝ) := hK.trans_le (by exact_mod_cast hk)
      have hmul : M + 1 - z₀.im < fullTurn * (k : ℝ) := by
        have := (div_lt_iff₀ hft).1 hk'; linarith
      linarith [le_abs_self (a₀.pos t).im]
    have hfar_dn : ∃ K : ℤ, ∀ k : ℤ, k ≤ K → deck k z₀ ∈ downSet a₀.pos := by
      obtain ⟨K, hK⟩ := exists_int_lt ((-(M + 1) - z₀.im) / fullTurn)
      refine ⟨K, fun k hk => ?_⟩
      refine ha₀.mem_downSet_of_ray (z := deck k z₀) fun s hs t ht => ?_
      have hre : (a₀.pos t).re = z₀.re := by
        have := congrArg Complex.re ht; simp [deck_apply, fullTurn] at this; exact this
      have him : (a₀.pos t).im = z₀.im + fullTurn * (k : ℝ) - s := by
        have := congrArg Complex.im ht; simp [deck_apply, fullTurn] at this; linarith
      have hbd := hM t ⟨by linarith, by linarith⟩
      have hft : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have hk' : (k : ℝ) < (-(M + 1) - z₀.im) / fullTurn := (by exact_mod_cast hk : (k : ℝ) ≤ K).trans_lt hK
      have hmul : fullTurn * (k : ℝ) < -(M + 1) - z₀.im := by
        have := (lt_div_iff₀ hft).1 hk'; linarith
      linarith [neg_abs_le (a₀.pos t).im]
    obtain ⟨Ku, hKu⟩ := hfar_up
    obtain ⟨Kd, hKd⟩ := hfar_dn
    have hex_n : ∃ n : ℕ, deck (Kd + (n : ℤ)) z₀ ∈ upSet a₀.pos := by
      refine ⟨(max (Ku - Kd) 0).toNat, hKu _ ?_⟩
      have : (0 : ℤ) ≤ max (Ku - Kd) 0 := le_max_right _ _
      have hcoe : ((max (Ku - Kd) 0).toNat : ℤ) = max (Ku - Kd) 0 := Int.toNat_of_nonneg this
      rw [hcoe]; linarith [le_max_left (Ku - Kd) 0]
    let n₀ : ℕ := Nat.find hex_n
    have hn₀ : deck (Kd + (n₀ : ℤ)) z₀ ∈ upSet a₀.pos := Nat.find_spec hex_n
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have h0' : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Int.ofNat_zero, add_zero] at hn₀
      exact Set.disjoint_left.1 ha₀.sides'.2.2.1 hn₀ (hKd Kd le_rfl)
    have hprev_not : deck (Kd + ((n₀ - 1 : ℕ) : ℤ)) z₀ ∉ upSet a₀.pos :=
      Nat.find_min hex_n (Nat.sub_lt hn₀_pos one_pos)
    have hprev_dn : deck (Kd + ((n₀ - 1 : ℕ) : ℤ)) z₀ ∈ downSet a₀.pos :=
      (ha₀.sides'.2.2.2.1.symm ▸ hnot_range _ : _ ∈ upSet a₀.pos ∪ downSet a₀.pos).resolve_left hprev_not
    have hstep : deck (Kd + (n₀ : ℤ)) z₀ = deck 1 (deck (Kd + ((n₀ - 1 : ℕ) : ℤ)) z₀) := by
      rw [deck_add]; congr 1; omega
    have hzd : deck (Kd + (n₀ : ℤ)) z₀ ∈ downSet (deck 1 ∘ a₀.pos) :=
      hstep ▸ (deck_mem_downSet_iff ha₀ 1 _).2 hprev_dn
    refine ⟨deck (Kd + (n₀ : ℤ)) z₀, ⟨hn₀, hzd⟩, ?_⟩
    rw [deck_apply, fullTurn, Complex.exp_add, mul_assoc,
      show (2 * ↑π : ℂ) * (((Kd + (n₀ : ℤ) : ℤ) : ℂ) * Complex.I) =
        ((Kd + (n₀ : ℤ) : ℤ) : ℂ) * (2 * ↑π * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, hexp0]

/-- For an incident lens `l` between `a₀` and `a₁ = deck 1 ∘ a₀` with `upSet (deck 1 ∘ a₀.pos) ⊆ upSet a₀.pos`,
the complement `a₀.slitRegion \ l.physical` is open (so `l.physical` is clopen in `a₀.slitRegion`). -/
theorem isOpen_slitRegion_diff_lens_physical {a₀ a₁ : Passage}
    (ha₀ : ProperLine a₀.pos) (ha₁_eq : a₁.pos = deck 1 ∘ a₀.pos)
    (hUU1 : upSet (deck 1 ∘ a₀.pos) ⊆ upSet a₀.pos)
    {l : Lens} (hl : l.incident a₀ a₁) :
    IsOpen (a₀.slitRegion \ l.physical) := by
  have hbij := bijOn_exp_gapRegion_of_upSet ha₀ ha₁_eq hUU1
  have ha₁ : ProperLine a₁.pos := ha₁_eq ▸ properLine_deck ha₀ 1
  have hG_open : IsOpen (a₀.gapRegion a₁) := ha₀.sides'.1.inter ha₁.sides'.2.1
  obtain ⟨z₀, hz₀G, hdom_eq⟩ := hl.2.1
  have hRest_open : IsOpen (a₀.gapRegion a₁ \ connectedComponentIn (a₀.gapRegion a₁) z₀) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzG, hznot⟩
    refine mem_of_superset (hG_open.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzG)) ?_
    intro w hw
    refine ⟨connectedComponentIn_subset _ _ hw, fun hwin => hznot ?_⟩
    have heq := connectedComponentIn_eq hw
    have heq2 := connectedComponentIn_eq hwin
    rw [heq] at heq2
    exact heq2 ▸ mem_connectedComponentIn hzG
  have hdiff_eq : a₀.slitRegion \ l.physical =
      Complex.exp '' (a₀.gapRegion a₁ \ connectedComponentIn (a₀.gapRegion a₁) z₀) := by
    have hphys_eq : l.physical = Complex.exp '' connectedComponentIn (a₀.gapRegion a₁) z₀ := by
      unfold Lens.physical; rw [hdom_eq]
    rw [hphys_eq, ← hbij.image_eq]
    ext w
    constructor
    · rintro ⟨⟨u, huG, rfl⟩, hnot⟩
      exact ⟨u, ⟨huG, fun huC => hnot ⟨u, huC, rfl⟩⟩, rfl⟩
    · rintro ⟨u, ⟨huG, huNot⟩, rfl⟩
      refine ⟨⟨u, huG, rfl⟩, ?_⟩
      rintro ⟨v, hvC, heq⟩
      exact huNot (hbij.injOn (connectedComponentIn_subset _ _ hvC) huG heq ▸ hvC)
  rw [hdiff_eq]
  exact Complex.isOpenMap_exp _ hRest_open

end IGBlueprint.Lib.N29_7
