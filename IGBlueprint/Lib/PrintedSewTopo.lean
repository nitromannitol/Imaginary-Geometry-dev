import Mathlib
import IGBlueprint.Lib.N76_4SewDefs
import IGBlueprint.Lib.PrintedSewKernel

/-! # Sewing a sphere: the two sides of the curve

The image of the unit circle under a map injective on an annulus has at most two complementary
components, and the winding number is one on the inner side and zero on the outer side. Only the
open mapping property and the continuity of the sewing kernel are used. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Interval

namespace IGBlueprint.PrintedIV.Sew

/-! ## Cauchy transforms along a circle -/

theorem circleIntegral_cauchy_eq (q m : ℂ → ℂ) (s : ℝ) (u : ℂ) (k : ℕ) :
    (∮ z in C(0, s), m z / (q z - u) ^ k) =
      ∫ θ in (0:ℝ)..2 * π,
        (deriv (circleMap 0 s) θ * m (circleMap 0 s θ)) / (q (circleMap 0 s θ) - u) ^ k := by
  simp only [circleIntegral, smul_eq_mul, mul_div_assoc]

theorem hasDerivAt_circle_cauchy {q m : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hq : ContinuousOn q (sphere 0 s)) (hm : ContinuousOn m (sphere 0 s)) {u : ℂ}
    (hu : u ∉ q '' sphere 0 s) :
    HasDerivAt (fun v => ∮ z in C(0, s), m z / (q z - v))
      (∮ z in C(0, s), m z / (q z - u) ^ 2) u := by
  have hmem : ∀ θ, circleMap 0 s θ ∈ sphere (0:ℂ) s := fun θ => circleMap_mem_sphere 0 hs θ
  have hqc : Continuous fun θ => q (circleMap 0 s θ) :=
    hq.comp_continuous (continuous_circleMap 0 s) hmem
  have hmc : Continuous fun θ => m (circleMap 0 s θ) :=
    hm.comp_continuous (continuous_circleMap 0 s) hmem
  have hdc : Continuous fun θ => deriv (circleMap 0 s) θ := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 s).mul continuous_const
  set h : ℝ → ℂ := fun θ => deriv (circleMap 0 s) θ * m (circleMap 0 s θ) with hh
  have hhc : Continuous h := hdc.mul hmc
  have hK : IsCompact (q '' sphere 0 s) := (isCompact_sphere _ _).image_of_continuousOn hq
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl u hu
  have hfar : ∀ θ, ∀ v ∈ ball u (δ / 2), δ / 2 ≤ ‖q (circleMap 0 s θ) - v‖ := by
    intro θ v hv
    have h1 : δ ≤ ‖q (circleMap 0 s θ) - u‖ := by
      by_contra hc
      exact hb (mem_ball_iff_norm.2 (not_le.1 hc)) (mem_image_of_mem q (hmem θ))
    have h2 : ‖v - u‖ < δ / 2 := mem_ball_iff_norm.1 hv
    have h3 := norm_sub_le_norm_sub_add_norm_sub (q (circleMap 0 s θ)) v u
    linarith
  have hne : ∀ θ, ∀ v ∈ ball u (δ / 2), q (circleMap 0 s θ) - v ≠ 0 := by
    intro θ v hv h0
    have h1 := hfar θ v hv
    rw [h0, norm_zero] at h1
    linarith
  have hself : u ∈ ball u (δ / 2) := mem_ball_self (by linarith)
  have hcont : ∀ v ∈ ball u (δ / 2), ∀ k : ℕ,
      Continuous fun θ => h θ / (q (circleMap 0 s θ) - v) ^ k := fun v hv k =>
    hhc.div ((hqc.sub continuous_const).pow k) fun θ => pow_ne_zero _ (hne θ v hv)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := volume) (a := 0) (b := 2 * π) (x₀ := u) (s := ball u (δ / 2))
    (F := fun v θ => h θ / (q (circleMap 0 s θ) - v))
    (F' := fun v θ => h θ / (q (circleMap 0 s θ) - v) ^ 2)
    (bound := fun θ => ‖h θ‖ / (δ / 2) ^ 2)
    (ball_mem_nhds u (by linarith))
    (by
      filter_upwards [ball_mem_nhds u (half_pos hδ)] with v hv
      have := hcont v hv 1
      simp only [pow_one] at this
      exact this.aestronglyMeasurable)
    (by
      have := hcont u hself 1
      simp only [pow_one] at this
      exact this.intervalIntegrable _ _)
    (hcont u hself 2).aestronglyMeasurable
    (Eventually.of_forall fun θ _ v hv => by
      rw [norm_div, norm_pow]
      have h1 := hfar θ v hv
      gcongr)
    ((hhc.norm.div_const _).intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ v hv => by
      have h0 : HasDerivAt (fun x => q (circleMap 0 s θ) - x) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (q (circleMap 0 s θ))
      have h1 := (h0.inv (hne θ v hv)).const_mul (h θ)
      simpa only [neg_neg, one_div, Pi.inv_apply, ← div_eq_mul_inv] using h1)
  have e1 : (fun v => ∮ z in C(0, s), m z / (q z - v)) =
      fun v => ∫ θ in (0:ℝ)..2 * π, h θ / (q (circleMap 0 s θ) - v) := by
    funext v
    simpa only [pow_one] using circleIntegral_cauchy_eq q m s v 1
  rw [e1, circleIntegral_cauchy_eq]
  exact key.2

theorem tendsto_circle_cauchy {q m : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hq : ContinuousOn q (sphere 0 s)) (hm : ContinuousOn m (sphere 0 s)) :
    Tendsto (fun v => ∮ z in C(0, s), m z / (q z - v)) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R, hR⟩ := (isCompact_sphere (0:ℂ) s).exists_bound_of_continuousOn hq
  obtain ⟨M, hM⟩ := (isCompact_sphere (0:ℂ) s).exists_bound_of_continuousOn hm
  have hlim : Tendsto (fun v : ℂ => 2 * π * s * (|M| / (‖v‖ - R))) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun v : ℂ => ‖v‖ - R) (cocompact ℂ) atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right _ (-R) (tendsto_norm_cocompact_atTop (E := ℂ))
    have h2 := (tendsto_const_nhds (x := |M|)).div_atTop h1
    simpa only [mul_zero] using h2.const_mul (2 * π * s)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R] with v hv
  refine circleIntegral.norm_integral_le_of_norm_le_const hs fun z hz => ?_
  rw [norm_div]
  have h1 : ‖v‖ - R ≤ ‖q z - v‖ := by
    have h2 := norm_sub_norm_le v (q z)
    rw [norm_sub_rev] at h2
    have h3 := hR z hz
    linarith
  exact div_le_div₀ (abs_nonneg _) ((hM z hz).trans (le_abs_self _)) (by linarith) h1

/-! ## Annuli -/

theorem isPreconnected_norm_mem {S : Set ℝ} (hS : IsPreconnected S) (h0 : S ⊆ Ici 0) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ S} := by
  have e : {z : ℂ | ‖z‖ ∈ S} = (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (S ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z‖, arg z), ⟨hz, mem_univ _⟩, ?_⟩
      simp only [circleMap, zero_add]
      exact norm_mul_exp_arg_mul_I z
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      show ‖circleMap 0 r θ‖ ∈ S
      rw [norm_circleMap_zero, abs_of_nonneg (mem_Ici.1 (h0 hr))]
      exact hr
  rw [e]
  refine (hS.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  unfold circleMap
  fun_prop

/-! ## The curve -/

/-- The standing assumptions: `phi` is holomorphic and injective on an annulus around the unit
circle. -/
structure Annular (phi : ℂ → ℂ) (a b : ℝ) : Prop where
  ha : a < 1
  hb : 1 < b
  hd : DifferentiableOn ℂ phi {z | a < ‖z‖ ∧ ‖z‖ < b}
  hi : InjOn phi {z | a < ‖z‖ ∧ ‖z‖ < b}

def ann (s t : ℝ) : Set ℂ := {z | s < ‖z‖ ∧ ‖z‖ < t}

theorem isOpen_ann (s t : ℝ) : IsOpen (ann s t) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isPreconnected_ann {s t : ℝ} (hs : 0 ≤ s) : IsPreconnected (ann s t) :=
  isPreconnected_norm_mem (S := Ioo s t) isPreconnected_Ioo fun _ hx => hs.trans hx.1.le

/-- The image of the unit circle. -/
def curve (phi : ℂ → ℂ) : Set ℂ := phi '' sphere 0 1

/-- The winding number of the curve about `u`. -/
def wind (phi : ℂ → ℂ) (u : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(0, 1), deriv phi z / (phi z - u)

theorem mem_inside_iff (phi : ℂ → ℂ) (u : ℂ) :
    u ∈ inside phi ↔ u ∉ curve phi ∧ wind phi u = 1 := by
  have h : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  unfold wind
  rw [inv_mul_eq_iff_eq_mul₀ h, mul_one]
  rfl

namespace Annular

variable {phi : ℂ → ℂ} {a b : ℝ} (A : Annular phi a b)
include A

theorem sphere_subset {s t : ℝ} (hs : s < 1) (ht : 1 < t) : sphere (0:ℂ) 1 ⊆ ann s t := by
  intro z hz
  have h : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  exact ⟨h ▸ hs, h ▸ ht⟩

theorem continuousOn : ContinuousOn phi (ann a b) := A.hd.continuousOn

theorem continuousOn_deriv : ContinuousOn (deriv phi) (ann a b) :=
  (A.hd.analyticOnNhd (isOpen_ann a b)).deriv.continuousOn

theorem isCompact_curve : IsCompact (curve phi) :=
  (isCompact_sphere _ _).image_of_continuousOn
    (A.continuousOn.mono (A.sphere_subset A.ha A.hb))

theorem isOpen_image {W : Set ℂ} (hW : IsOpen W) (hWU : W ⊆ ann a b) : IsOpen (phi '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have ha : AnalyticAt ℂ phi z := A.hd.analyticAt ((isOpen_ann a b).mem_nhds (hWU hz))
  have hs : HasStrictDerivAt phi (deriv phi z) z := ha.hasStrictFDerivAt.hasStrictDerivAt
  have h := hs.map_nhds_eq
    (IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn (isOpen_ann a b) A.hd A.hi (hWU hz))
  rw [← h]
  exact image_mem_map (hW.mem_nhds hz)

theorem image_subset_compl {W : Set ℂ} (hWU : W ⊆ ann a b) (hW : ∀ z ∈ W, ‖z‖ ≠ 1) :
    phi '' W ⊆ (curve phi)ᶜ := by
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
  have : w = z := A.hi (A.sphere_subset A.ha A.hb hw) (hWU hz) he
  exact hW z hz (this ▸ mem_sphere_zero_iff_norm.1 hw)

/-- Every complementary component contains the image of one of the two half annuli. -/
theorem two_sides {r1 r2 : ℝ} (h0 : 0 ≤ r1) (ha1 : a ≤ r1) (h1 : r1 < 1) (h2 : 1 < r2)
    (hb2 : r2 ≤ b) {u : ℂ} (hu : u ∉ curve phi) :
    phi '' ann r1 1 ⊆ connectedComponentIn (curve phi)ᶜ u ∨
      phi '' ann 1 r2 ⊆ connectedComponentIn (curve phi)ᶜ u := by
  have hO : IsOpen (curve phi)ᶜ := A.isCompact_curve.isClosed.isOpen_compl
  set C := connectedComponentIn (curve phi)ᶜ u with hC
  have hCo : IsOpen C := hO.connectedComponentIn
  have huC : u ∈ C := mem_connectedComponentIn hu
  have hCne : C ≠ univ := by
    intro h
    have h1mem : phi 1 ∈ curve phi := mem_image_of_mem _ (by simp)
    have h2mem : phi 1 ∈ C := h ▸ mem_univ _
    exact connectedComponentIn_subset _ _ h2mem h1mem
  obtain ⟨p, hpc, hpC⟩ : ∃ p, p ∈ closure C ∧ p ∉ C := by
    by_contra h
    push Not at h
    have hcl : IsClosed C := closure_subset_iff_isClosed.1 h
    exact hCne (IsClopen.eq_univ ⟨hcl, hCo⟩ ⟨u, huC⟩)
  have hpcurve : p ∈ curve phi := by
    by_contra hp
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hpc _ (hO.connectedComponentIn (x := p))
      (mem_connectedComponentIn hp)
    have e1 := connectedComponentIn_eq hq1
    have e2 := connectedComponentIn_eq hq2
    apply hpC
    rw [hC, e2, ← e1]
    exact mem_connectedComponentIn hp
  obtain ⟨z0, hz0, rfl⟩ := hpcurve
  have hsub : ann r1 r2 ⊆ ann a b := fun z hz => ⟨ha1.trans_lt hz.1, hz.2.trans_le hb2⟩
  have hopen := A.isOpen_image (isOpen_ann r1 r2) hsub
  have hz0m : phi z0 ∈ phi '' ann r1 r2 := mem_image_of_mem _ (A.sphere_subset h1 h2 hz0)
  obtain ⟨q, ⟨z, hz, rfl⟩, hqC⟩ := mem_closure_iff.1 hpc _ hopen hz0m
  have hz1 : ‖z‖ ≠ 1 := by
    intro h
    exact connectedComponentIn_subset _ _ hqC
      (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))
  have key : ∀ s t : ℝ, 0 ≤ s → ann s t ⊆ ann a b → (∀ w ∈ ann s t, ‖w‖ ≠ 1) → z ∈ ann s t →
      phi '' ann s t ⊆ C := by
    intro s t hs hst hne hzm
    have hpre : IsPreconnected (phi '' ann s t) :=
      (isPreconnected_ann hs).image _ (A.continuousOn.mono hst)
    have := hpre.subset_connectedComponentIn (mem_image_of_mem phi hzm)
      (A.image_subset_compl hst hne)
    rwa [← connectedComponentIn_eq hqC] at this
  rcases hz1.lt_or_gt with h | h
  · exact Or.inl (key r1 1 h0 (fun w hw => ⟨ha1.trans_lt hw.1, hw.2.trans A.hb⟩)
      (fun w hw => hw.2.ne) ⟨hz.1, h⟩)
  · exact Or.inr (key 1 r2 zero_le_one (fun w hw => ⟨A.ha.trans hw.1, hw.2.trans_le hb2⟩)
      (fun w hw => hw.1.ne') ⟨h, hz.2⟩)

/-! ## The winding number -/

theorem hasDerivAt_wind {u : ℂ} (hu : u ∉ curve phi) : HasDerivAt (wind phi) 0 u := by
  have hS := A.sphere_subset A.ha A.hb
  have h := (hasDerivAt_circle_cauchy (q := phi) (m := deriv phi) zero_le_one
    (A.continuousOn.mono hS) (A.continuousOn_deriv.mono hS) hu).const_mul (2 * π * I)⁻¹
  have h0 : (∮ z in C(0, 1), deriv phi z / (phi z - u) ^ 2) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => -(phi z - u)⁻¹)
      zero_le_one fun z hz => ?_
    have hzU := hS hz
    have hne : phi z - u ≠ 0 := sub_ne_zero.2 fun he => hu (he ▸ mem_image_of_mem phi hz)
    have h1 : HasDerivAt phi (deriv phi z) z :=
      (A.hd.differentiableAt ((isOpen_ann a b).mem_nhds hzU)).hasDerivAt
    have h2 := ((h1.sub_const u).inv hne).neg
    have h3 : HasDerivAt (fun z => -(phi z - u)⁻¹) (deriv phi z / (phi z - u) ^ 2) z := by
      refine h2.congr_deriv ?_
      rw [neg_div, neg_neg]
    exact h3.hasDerivWithinAt
  rw [h0, mul_zero] at h
  exact h

theorem wind_const {W : Set ℂ} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWs : W ⊆ (curve phi)ᶜ) {u v : ℂ} (hu : u ∈ W) (hv : v ∈ W) : wind phi u = wind phi v :=
  hW.is_const_of_deriv_eq_zero hWc
    (fun x hx => (A.hasDerivAt_wind (hWs hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (A.hasDerivAt_wind (hWs hx)).deriv) hu hv

theorem tendsto_wind : Tendsto (wind phi) (cocompact ℂ) (𝓝 0) := by
  have hS := A.sphere_subset A.ha A.hb
  have h := (tendsto_circle_cauchy (q := phi) (m := deriv phi) zero_le_one
    (A.continuousOn.mono hS) (A.continuousOn_deriv.mono hS)).const_mul (2 * π * I)⁻¹
  rwa [mul_zero] at h

/-- Far from the origin the winding number vanishes. -/
theorem exists_far : ∃ R : ℝ, 0 ≤ R ∧ ∀ u : ℂ, R < ‖u‖ → u ∉ curve phi ∧ wind phi u = 0 := by
  obtain ⟨R0, hR0⟩ := A.isCompact_curve.isBounded.exists_norm_le
  set R := max R0 0 with hR
  have hR' : 0 ≤ R := le_max_right _ _
  set W : Set ℂ := {z | ‖z‖ ∈ Ioi R} with hW
  have hWo : IsOpen W := isOpen_lt continuous_const continuous_norm
  have hWc : IsPreconnected W :=
    isPreconnected_norm_mem isPreconnected_Ioi fun x hx => hR'.trans (le_of_lt hx)
  have hWs : W ⊆ (curve phi)ᶜ := fun z hz hc =>
    (lt_irrefl ‖z‖) (((hR0 z hc).trans (le_max_left _ _)).trans_lt hz)
  refine ⟨R, hR', fun u hu => ⟨hWs hu, ?_⟩⟩
  have hev : ∀ᶠ v in cocompact ℂ, wind phi u = wind phi v := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop R] with v hv
    exact A.wind_const hWo hWc hWs hu hv
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev) A.tendsto_wind

/-- The winding number jumps by one across the curve. -/
theorem wind_jump {r1 r2 : ℝ} (h0 : 0 ≤ r1) (ha1 : a ≤ r1) (h1 : r1 < 1) (h2 : 1 < r2)
    (hb2 : r2 ≤ b) {z1 z2 : ℂ} (hz1 : z1 ∈ ann r1 1) (hz2 : z2 ∈ ann 1 r2) :
    wind phi (phi z1) = wind phi (phi z2) + 1 := by
  set c : ℂ := (2 * π * I)⁻¹ with hc
  set J : ℂ → ℂ := fun z => c * ∮ w in C(0, 1), kernel phi z w with hJ
  have hsubr : ann r1 r2 ⊆ ann a b := fun z hz => ⟨ha1.trans_lt hz.1, hz.2.trans_le hb2⟩
  have hsub1 : ann r1 1 ⊆ ann a b := fun w hw => ⟨ha1.trans_lt hw.1, hw.2.trans A.hb⟩
  have hsub2 : ann 1 r2 ⊆ ann a b := fun w hw => ⟨A.ha.trans hw.1, hw.2.trans_le hb2⟩
  have hker := continuousOn_kernel (phi := phi) (isOpen_ann a b) A.hd A.hi
  have hS := A.sphere_subset A.ha A.hb
  -- `J` is continuous on the annulus
  have hJc : ContinuousAt J 1 := by
    have h1m : (1:ℂ) ∈ ann a b := hS (by simp)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_ann a b) 1 h1m
    have hcl : closedBall (1:ℂ) (ε / 2) ⊆ ann a b :=
      (closedBall_subset_ball (by linarith)).trans hb
    have hF : ContinuousOn (fun p : ℂ × ℝ =>
        deriv (circleMap 0 1) p.2 * kernel phi p.1 (circleMap 0 1 p.2))
        (closedBall 1 (ε / 2) ×ˢ univ) := by
      refine ContinuousOn.mul ?_ ?_
      · simp only [deriv_circleMap]
        exact (((continuous_circleMap 0 1).comp continuous_snd).mul
          continuous_const).continuousOn
      · refine hker.comp (continuousOn_fst.prodMk
          ((continuous_circleMap 0 1).comp continuous_snd).continuousOn) fun p hp => ?_
        exact ⟨hcl hp.1, hS (circleMap_mem_sphere 0 zero_le_one p.2)⟩
    have hres : Continuous fun p : closedBall (1:ℂ) (ε / 2) × ℝ =>
        deriv (circleMap 0 1) p.2 * kernel phi p.1.1 (circleMap 0 1 p.2) :=
      hF.comp_continuous (f := fun p : closedBall (1:ℂ) (ε / 2) × ℝ => (p.1.1, p.2))
        (by fun_prop) fun p => ⟨p.1.2, mem_univ _⟩
    have hint : Continuous fun z : closedBall (1:ℂ) (ε / 2) =>
        ∫ θ in (0:ℝ)..2 * π,
          deriv (circleMap 0 1) θ * kernel phi z.1 (circleMap 0 1 θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hres 0 (2 * π)
    have hon : ContinuousOn J (closedBall 1 (ε / 2)) := by
      rw [continuousOn_iff_continuous_restrict]
      have e : (closedBall (1:ℂ) (ε / 2)).domRestrict J = fun z =>
          c * ∫ θ in (0:ℝ)..2 * π,
            deriv (circleMap 0 1) θ * kernel phi z.1 (circleMap 0 1 θ) := by
        funext z
        simp only [domRestrict_apply, hJ, circleIntegral, smul_eq_mul]
      rw [e]
      exact continuous_const.mul hint
    exact hon.continuousAt (closedBall_mem_nhds 1 (by linarith))
  -- the value of `J` off the circle
  have hval : ∀ z ∈ ann a b, ‖z‖ ≠ 1 →
      J z = wind phi (phi z) - c * ∮ w in C(0, 1), (w - z)⁻¹ := by
    intro z hz hz1
    have hne : ∀ w ∈ sphere (0:ℂ) 1, w ≠ z := fun w hw h =>
      hz1 (h ▸ mem_sphere_zero_iff_norm.1 hw)
    have hne' : ∀ w ∈ sphere (0:ℂ) 1, phi w - phi z ≠ 0 := fun w hw h =>
      hne w hw (A.hi (hS hw) hz (sub_eq_zero.1 h))
    have e : EqOn (fun w => kernel phi z w)
        (fun w => deriv phi w / (phi w - phi z) - (w - z)⁻¹) (sphere 0 1) := by
      intro w hw
      simp only [kernel, if_neg (hne w hw), one_div]
    have i1 : CircleIntegrable (fun w => deriv phi w / (phi w - phi z)) 0 1 :=
      (ContinuousOn.div (A.continuousOn_deriv.mono hS)
        ((A.continuousOn.mono hS).sub continuousOn_const) hne').circleIntegrable zero_le_one
    have i2 : CircleIntegrable (fun w => (w - z)⁻¹) 0 1 :=
      ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw =>
        sub_ne_zero.2 (hne w hw)).circleIntegrable zero_le_one
    simp only [hJ, wind, ← hc]
    rw [circleIntegral.integral_congr zero_le_one e, circleIntegral.integral_sub i1 i2, mul_sub]
  have hin : ∀ z ∈ ann r1 1, J z = wind phi (phi z1) - 1 := by
    intro z hz
    rw [hval z (hsub1 hz) hz.2.ne,
      circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 hz.2), hc,
      inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
    congr 1
    exact A.wind_const (A.isOpen_image (isOpen_ann r1 1) hsub1)
      ((isPreconnected_ann h0).image _ (A.continuousOn.mono hsub1))
      (A.image_subset_compl hsub1 fun w hw => hw.2.ne)
      (mem_image_of_mem phi hz) (mem_image_of_mem phi hz1)
  have hout : ∀ z ∈ ann 1 r2, J z = wind phi (phi z2) := by
    intro z hz
    have h00 : (∮ w in C(0, 1), (w - z)⁻¹) = 0 := by
      refine DiffContOnCl.circleIntegral_eq_zero zero_le_one (DifferentiableOn.diffContOnCl ?_)
      refine (differentiableOn_id.sub_const z).inv fun w hw => sub_ne_zero.2 fun h => ?_
      have h3 : w ∈ closedBall (0:ℂ) 1 := closure_ball_subset_closedBall hw
      rw [mem_closedBall_zero_iff] at h3
      have h4 : w = z := h
      exact absurd hz.1 (not_lt.2 (h4 ▸ h3))
    rw [hval z (hsub2 hz) hz.1.ne', h00, mul_zero, sub_zero]
    exact A.wind_const (A.isOpen_image (isOpen_ann 1 r2) hsub2)
      ((isPreconnected_ann zero_le_one).image _ (A.continuousOn.mono hsub2))
      (A.image_subset_compl hsub2 fun w hw => hw.1.ne')
      (mem_image_of_mem phi hz) (mem_image_of_mem phi hz2)
  -- the two one-sided limits at `1`
  have hlim : Tendsto (fun t : ℝ => J t) (𝓝 1) (𝓝 (J 1)) := by
    have h := hJc.tendsto.comp (continuous_ofReal.tendsto (1:ℝ))
    simpa only [Function.comp_def, ofReal_one] using h
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t:ℂ)‖ = t := fun t ht => by
    rw [norm_real, Real.norm_of_nonneg ht]
  have e1 : J 1 = wind phi (phi z1) - 1 := by
    refine tendsto_nhds_unique (hlim.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT h1] with t ht
    refine (hin _ ?_).symm
    have h := hnorm t (h0.trans ht.1.le)
    exact ⟨h.symm ▸ ht.1, h.symm ▸ ht.2⟩
  have e2 : J 1 = wind phi (phi z2) := by
    refine tendsto_nhds_unique (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT h2] with t ht
    refine (hout _ ?_).symm
    have h := hnorm t (zero_le_one.trans ht.1.le)
    exact ⟨h.symm ▸ ht.1, h.symm ▸ ht.2⟩
  rw [e1] at e2
  rw [← e2]
  ring

/-- The two sides: the inner half annulus lands in `inside phi`, the outer one where the winding
number vanishes, and there is nothing else. -/
theorem sides (hor : (inside phi).Nonempty) :
    (∀ z, a < ‖z‖ → 0 ≤ ‖z‖ → ‖z‖ < 1 → phi z ∈ inside phi) ∧
    (∀ z, 1 < ‖z‖ → ‖z‖ < b → phi z ∉ curve phi ∧ wind phi (phi z) = 0) ∧
    (∀ u, u ∉ curve phi → wind phi u = 1 ∨ wind phi u = 0) := by
  have key : ∀ r1 r2 : ℝ, 0 ≤ r1 → a ≤ r1 → r1 < 1 → 1 < r2 → r2 ≤ b →
      ∀ z1 ∈ ann r1 1, ∀ z2 ∈ ann 1 r2,
        wind phi (phi z1) = 1 ∧ wind phi (phi z2) = 0 ∧
        ∀ u, u ∉ curve phi → wind phi u = 1 ∨ wind phi u = 0 := by
    intro r1 r2 h0 ha1 h1 h2 hb2 z1 hz1 z2 hz2
    have hsub1 : ann r1 1 ⊆ ann a b := fun w hw => ⟨ha1.trans_lt hw.1, hw.2.trans A.hb⟩
    have hsub2 : ann 1 r2 ⊆ ann a b := fun w hw => ⟨A.ha.trans hw.1, hw.2.trans_le hb2⟩
    have hjump := A.wind_jump h0 ha1 h1 h2 hb2 hz1 hz2
    -- every complementary point has the winding number of one of the two sides
    have hval : ∀ u, u ∉ curve phi →
        wind phi u = wind phi (phi z1) ∨ wind phi u = wind phi (phi z2) := by
      intro u hu
      have hO : IsOpen (curve phi)ᶜ := A.isCompact_curve.isClosed.isOpen_compl
      have hC := hO.connectedComponentIn (x := u)
      have hCc : IsPreconnected (connectedComponentIn (curve phi)ᶜ u) :=
        isPreconnected_connectedComponentIn
      have hCs := connectedComponentIn_subset (curve phi)ᶜ u
      have huC : u ∈ connectedComponentIn (curve phi)ᶜ u := mem_connectedComponentIn hu
      rcases A.two_sides h0 ha1 h1 h2 hb2 hu with h | h
      · exact Or.inl (A.wind_const hC hCc hCs huC (h (mem_image_of_mem phi hz1)))
      · exact Or.inr (A.wind_const hC hCc hCs huC (h (mem_image_of_mem phi hz2)))
    obtain ⟨u0, hu0⟩ := hor
    rw [mem_inside_iff] at hu0
    obtain ⟨R, hR0, hR⟩ := A.exists_far
    have hfar : R < ‖((R + 1 : ℝ) : ℂ)‖ := by
      rw [norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨hu1, hw1⟩ := hR _ hfar
    have ha0 := hval u0 hu0.1
    have hb0 := hval _ hu1
    rw [hu0.2] at ha0
    rw [hw1] at hb0
    have hz2v : wind phi (phi z2) = 0 := by
      rcases hb0 with h | h
      · rcases ha0 with h' | h'
        · exact absurd (h'.trans h.symm) one_ne_zero
        · rw [← h, ← h'] at hjump
          norm_num at hjump
      · exact h.symm
    have hz1v : wind phi (phi z1) = 1 := by rw [hjump, hz2v, zero_add]
    refine ⟨hz1v, hz2v, fun u hu => ?_⟩
    rcases hval u hu with h | h
    · exact Or.inl (h.trans hz1v)
    · exact Or.inr (h.trans hz2v)
  have hmid : ∀ s : ℝ, max a 0 < s → s < 1 → ((s:ℝ):ℂ) ∈ ann (max a 0) 1 := by
    intro s hs hs1
    have h : ‖(s:ℂ)‖ = s := by
      rw [norm_real, Real.norm_of_nonneg ((le_max_right _ _).trans hs.le)]
    exact ⟨h.symm ▸ hs, h.symm ▸ hs1⟩
  have hmax : max a 0 < 1 := max_lt A.ha one_pos
  have hz10 := hmid ((max a 0 + 1) / 2) (by linarith) (by linarith)
  have hz20 : ((((1 + b) / 2 : ℝ)) : ℂ) ∈ ann 1 b := by
    have h : ‖((((1 + b) / 2 : ℝ)) : ℂ)‖ = (1 + b) / 2 := by
      rw [norm_real, Real.norm_of_nonneg (by linarith [A.hb])]
    exact ⟨h.symm ▸ (by linarith [A.hb]), h.symm ▸ (by linarith [A.hb])⟩
  have K := fun z1 hz1 z2 hz2 => key (max a 0) b (le_max_right _ _) (le_max_left _ _) hmax A.hb
    le_rfl z1 hz1 z2 hz2
  refine ⟨fun z hz hz0 hz1 => ?_, fun z hz hzb => ?_, (K _ hz10 _ hz20).2.2⟩
  · rcases hz0.lt_or_eq with h0 | h0
    · have hzm : z ∈ ann (max a 0) 1 := ⟨max_lt hz h0, hz1⟩
      rw [mem_inside_iff]
      have hsub : ann (max a 0) 1 ⊆ ann a b := fun w hw =>
        ⟨(le_max_left _ _).trans_lt hw.1, hw.2.trans A.hb⟩
      exact ⟨A.image_subset_compl hsub (fun w hw => hw.2.ne) (mem_image_of_mem phi hzm),
        (K _ hzm _ hz20).1⟩
    · -- the origin lies in the annulus only if `a < 0`
      have hz00 : z = 0 := norm_eq_zero.1 h0.symm
      have han : a < 0 := h0 ▸ hz
      have hsub : ball (0:ℂ) 1 ⊆ ann a b := fun w hw =>
        ⟨han.trans_le (norm_nonneg w), (mem_ball_zero_iff.1 hw).trans A.hb⟩
      have hcurve : phi '' ball (0:ℂ) 1 ⊆ (curve phi)ᶜ :=
        A.image_subset_compl hsub fun w hw => (mem_ball_zero_iff.1 hw).ne
      have hzb : z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 hz1
      have h10b : ((((max a 0 + 1) / 2 : ℝ)) : ℂ) ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 hz10.2
      rw [mem_inside_iff]
      refine ⟨hcurve (mem_image_of_mem phi hzb), ?_⟩
      rw [A.wind_const (A.isOpen_image isOpen_ball hsub)
        ((convex_ball (0:ℂ) 1).isPreconnected.image _ (A.continuousOn.mono hsub)) hcurve
        (mem_image_of_mem phi hzb) (mem_image_of_mem phi h10b)]
      exact (K _ hz10 _ hz20).1
  · have hzm : z ∈ ann 1 b := ⟨hz, hzb⟩
    have hsub : ann 1 b ⊆ ann a b := fun w hw => ⟨A.ha.trans hw.1, hw.2⟩
    exact ⟨A.image_subset_compl hsub (fun w hw => hw.1.ne') (mem_image_of_mem phi hzm),
      (K _ hz10 _ hzm).2.1⟩

end Annular

end IGBlueprint.PrintedIV.Sew
