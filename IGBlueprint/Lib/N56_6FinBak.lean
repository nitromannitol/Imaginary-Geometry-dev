import IGBlueprint.Lib.N56_6FinDim
import IGBlueprint.Lib.N56_6FinDefs
import IGBlueprint.Lib.N56_4FinCht
import IGBlueprint.Lib.N38_6FinBack
import IGBlueprint.Lib.N52_1FinLawDim
import IGBlueprint.Lib.N56_3FinBank
import InteractingSLE.Spec.Supplement.R6RefPhase

/-!
# Node 56.6: the local dimensions pass from early restarts to the whole path (`BackStep`)

A circle point off the past path has a neighborhood which is the image of a circle arc in the chart at the restart. The chart maps the arc to the
circle, so it extends by reflection to a univalent map (`exists_arc`), which keeps dimensions.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis cis_mul tip_zero tip_split pull exists_miss)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadSew (shiftW)
open IGBlueprint.Lib.N56_4Fin (An an_real an_norm an_D an_cl an_cont an_diff an_inj closure_H)

variable {W : Angle} {τ : ℝ≥0} {z z' : ℂ} {j : ℕ}

/-- The chart maps circle points over points off the past path to the circle. -/
theorem inv_circle (hA : AllGen W) (hz' : z' ∈ circle) (hm : radialInv W τ z' ∉ radialTip W '' Icc 0 τ) : radialInv W τ z' ∈ circle :=
  (N23_1Fin.frontier_subset_traceSet (hA.gen0 τ) hA.tip0.continuousOn
    (N23_1.radialInv_circle_mem_frontier hA.cont (hA.gen0 τ) hz')).resolve_right hm

/-- One access. -/
theorem acc_uniq (hA : AllGen W) {a b : ℂ} (ha : a ∈ circle) (hb : b ∈ circle) (he : radialInv W τ a = radialInv W τ b)
    (hm : radialInv W τ b ∉ radialTip W '' Icc 0 τ) : a = b := by
  refine N23_1.radial_access_subsingleton hA.cont (hA.gen0 τ) (isCompact_Icc.image hA.tip0) ?_ ?_ (hA.gen0 τ).2.2.2.2.2 (inv_circle hA hb hm) hm
    ⟨ha, he⟩ ⟨hb, rfl⟩
  · exact (isConnected_Icc bot_le).image _ hA.tip0.continuousOn
  · refine ⟨radialTip W 0, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩, ?_⟩
    rw [tip_zero hA]
    exact mem_sphere_zero_iff_norm.2 (norm_cis _)

/-- **Visits in the chart.** -/
theorem lv_chart (hA : AllGen W) (hz' : z' ∈ circle) (hm : radialInv W τ z' ∉ radialTip W '' Icc 0 τ) :
    z' ∈ Lv (shiftW W τ) j ↔ radialInv W τ z' ∈ Lv W j := by
  have hc := inv_circle hA hz' hm
  have hA' := N28_1Fin.allGen_shift hA τ
  have hm' : ∀ s ≤ τ, radialTip W s ≠ radialInv W τ z' := fun s hs he => hm ⟨s, ⟨bot_le, hs⟩, he⟩
  constructor
  · rintro ⟨-, -, t, ht, htz⟩
    refine ⟨hc, fun h => hm' 0 bot_le ((tip_zero hA).trans h.symm), fun i => τ + t i, fun i i' h => by simpa using ht h, fun i => ?_⟩
    rw [tip_split hA le_self_add, add_tsub_cancel_left, htz i]
  · rintro ⟨-, -, t, ht, htz⟩
    have hle : ∀ i, τ ≤ t i := fun i => by
      by_contra h
      exact hm' _ (not_le.1 h).le (htz i)
    have key : ∀ i, radialTip (shiftW W τ) (t i - τ) = z' := fun i =>
      acc_uniq hA ((pull hA hm' (htz i) (htz i)).2.2 hc) hz' (by rw [← tip_split hA (hle i), htz i]) hm
    refine ⟨hz', fun h => hm' τ le_rfl ?_, fun i => t i - τ, fun i i' h => tsub_lt_tsub_right_of_le (hle i) (ht h), key⟩
    rw [h]
    simp [radialTip, shiftW]

/-- **An arc in the chart.** -/
theorem exists_arc (hA : AllGen W) {x₀ θ₀ : ℝ} (hx : radialInv W τ (cis x₀) = cis θ₀) (hm : cis θ₀ ∉ radialTip W '' Icc 0 τ) :
    ∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (x₀:ℂ) r) ∧ InjOn F (ball (x₀:ℂ) r) ∧ F x₀ = θ₀ ∧
      (∀ w ∈ ball (x₀:ℂ) r, (F w).im = 0 ↔ w.im = 0) ∧
      ∀ x : ℝ, (x:ℂ) ∈ ball (x₀:ℂ) r → radialInv W τ (cis x) = cis (F x).re ∧ radialInv W τ (cis x) ∉ radialTip W '' Icc 0 τ := by
  obtain ⟨hc, hd, hb, -, -, -⟩ := hA.gen0 τ
  have hK : IsClosed (radialTip W '' Icc 0 τ) := (isCompact_Icc.image hA.tip0).isClosed
  have h1 : cis θ₀ * cis (-θ₀) = 1 := by rw [← cis_mul, add_neg_cancel, N56_1Fin.cis_zero']
  have hcir : ∀ x : ℝ, cis x ∈ circle := fun x => mem_sphere_zero_iff_norm.2 (norm_cis x)
  set f : ℂ → ℂ := fun w => radialInv W τ (An w) with hf
  have hfc : ContinuousOn f (closure H) := hc.comp an_cont.continuousOn fun w hw => an_cl (closure_H.1 hw)
  have hx0 : (x₀:ℂ) ∈ closure H := closure_H.2 (by simp)
  have hf0 : f x₀ = cis θ₀ := by rw [hf]; beta_reduce; rw [an_real, hx]
  -- a small half disk
  have hev : ∀ᶠ w in 𝓝[closure H] (x₀:ℂ), f w ∉ radialTip W '' Icc 0 τ ∧ f w * cis (-θ₀) ∈ Complex.slitPlane := by
    have h2 : Tendsto f (𝓝[closure H] (x₀:ℂ)) (𝓝 (cis θ₀)) := by have := hfc _ hx0; rwa [ContinuousWithinAt, hf0] at this
    refine (h2.eventually_mem (hK.isOpen_compl.mem_nhds hm)).and ((h2.mul_const (cis (-θ₀))).eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_))
    rw [h1]; exact Complex.one_mem_slitPlane
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  set r := min r₀ (1/2) with hrd
  have hrp : 0 < r := lt_min hr₀ (by norm_num)
  have hbr : ∀ w ∈ ball (x₀:ℂ) r, w ∈ closure H → f w ∉ radialTip W '' Icc 0 τ ∧ f w * cis (-θ₀) ∈ Complex.slitPlane := fun w hw =>
    hr (lt_of_lt_of_le hw (min_le_left _ _))
  have hdist : ∀ {v w : ℂ}, v ∈ ball (x₀:ℂ) r → w ∈ ball (x₀:ℂ) r → dist v w < 1 := fun {v w} hv hw => by
    have h6 := dist_triangle_right v w (x₀:ℂ)
    have h7 : r ≤ 1/2 := min_le_right _ _
    rw [mem_ball] at hv hw; linarith
  set G : ℂ → ℂ := fun w => θ₀ - Complex.I * Complex.log (f w * cis (-θ₀)) with hG
  have hexp : ∀ w ∈ ball (x₀:ℂ) r, w ∈ closure H → An (G w) = f w := fun w hw hwc => by
    have h2 := Complex.slitPlane_ne_zero (hbr w hw hwc).2
    unfold An
    rw [hG]; beta_reduce
    rw [show Complex.I * (θ₀ - Complex.I * Complex.log (f w * cis (-θ₀))) = Complex.I * θ₀ + Complex.log (f w * cis (-θ₀)) by
      linear_combination (-Complex.log (f w * cis (-θ₀))) * Complex.I_sq, Complex.exp_add, Complex.exp_log h2, N45_1Fin.cis_eq]
    rw [mul_left_comm, h1, mul_one]
  have hreal : ∀ w ∈ closure H, w ∉ H → An w ∈ circle := fun w hw hn => by
    have h6 : w.im = 0 := le_antisymm (not_lt.1 hn) (closure_H.1 hw)
    exact mem_sphere_zero_iff_norm.2 (by rw [an_norm, h6]; simp)
  have hHc : ∀ {w : ℂ}, w ∈ H → w ∈ closure H := fun h => subset_closure h
  have him : ∀ w ∈ ball (x₀:ℂ) r, w ∈ closure H → w ∉ H → (G w).im = 0 := fun w hw hwc hn => by
    have h2 := inv_circle hA (hreal w hwc hn) (hbr w hw hwc).1
    have h3 : ‖An (G w)‖ = 1 := by rw [hexp w hw hwc]; exact mem_sphere_zero_iff_norm.1 h2
    rw [an_norm, Real.exp_eq_one_iff, neg_eq_zero] at h3; exact h3
  have hpos : ∀ w ∈ ball (x₀:ℂ) r, w ∈ H → 0 < (G w).im := fun w hw hwH => by
    refine an_D.1 ?_
    rw [hexp w hw (hHc hwH)]
    exact RadSew.radialDomain_subset_D (hb.mapsTo (an_D.2 hwH))
  have hR : InteractingSLE.R16.IsRealBoundaryConformal G x₀ r := by
    refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw h0 => ?_, fun w hw => hpos w hw.2 hw.1, fun v hv w hw he => ?_⟩
    · have h2 := (hbr w hw.2 (hHc hw.1)).2
      have h3 : DifferentiableAt ℂ f w := (hd.differentiableAt (isOpen_ball.mem_nhds (an_D.2 hw.1))).comp w an_diff.differentiableAt
      exact (DifferentiableAt.const_sub ((DifferentiableAt.clog (h3.mul_const _) h2).const_mul _) _).differentiableWithinAt
    · have hwc : w ∈ closure H := closure_H.2 hw.1
      refine (continuousWithinAt_const.sub (continuousWithinAt_const.mul (ContinuousWithinAt.clog ?_ (hbr w hw.2 hwc).2)))
      exact ((hfc w hwc).mono fun v hv => closure_H.2 hv.1).mul continuousWithinAt_const
    · exact him w hw (closure_H.2 h0.ge) fun h => (show 0 < w.im from h).ne' h0
    · have h4 : f v = f w := by rw [← hexp v hv.2 (hHc hv.1), ← hexp w hw.2 (hHc hw.1), he]
      exact an_inj (hb.injOn (an_D.2 hv.1) (an_D.2 hw.1) h4) (hdist hv.2 hw.2)
  have hR0 : ∀ x : ℝ, QuantumZipper.CA.schwarzReflect G (x:ℂ) = G x := fun x => by simp [QuantumZipper.CA.schwarzReflect]
  refine ⟨r, hrp, QuantumZipper.CA.schwarzReflect G, hR.differentiableOn_schwarzReflect, hR.injOn_schwarzReflect, ?_, fun w hw => ?_, fun x hxr => ?_⟩
  · rw [hR0, hG]; beta_reduce
    rw [hf0, h1, Complex.log_one, mul_zero, sub_zero]
  · obtain ⟨g1, g2, g3⟩ := hR.im_schwarzReflect hw
    refine ⟨fun h0 => ?_, g2⟩
    rcases lt_trichotomy w.im 0 with h | h | h
    · exact absurd h0 (g3 h).ne
    · exact h
    · exact absurd h0 (g1 h).ne'
  · have hxc : (x:ℂ) ∈ closure H := closure_H.2 (by simp)
    have h0 := him x hxr hxc fun h => lt_irrefl _ (show (0:ℝ) < 0 by simpa using (show 0 < ((x:ℝ):ℂ).im from h))
    have h2 := hexp x hxr hxc
    have h3 : G x = ((G x).re : ℂ) := Complex.ext (by simp) (by simpa using h0)
    refine ⟨?_, by have := (hbr x hxr hxc).1; rw [hf] at this; beta_reduce at this; rwa [an_real] at this⟩
    rw [hR0, ← an_real (G x).re, ← h3, h2, hf]; beta_reduce; rw [an_real]

theorem an_open : IsOpenMap An := by
  have : An = Complex.exp ∘ (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero) := rfl
  rw [this]; exact Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ _).isOpenMap

/-- The local dimensions in the angle. -/
theorem dm_angle {k ρ : ℝ} (h : Dm k ρ W) (h1 : 1 ≤ j) (h2 : j < Mx k ρ) {J : Set ℝ} (hJ : IsOpen J) :
    dimH {x ∈ J | cis x ∈ Lv W j} ≤ ENNReal.ofReal (circleDimension k ρ j) ∧
      ({x ∈ J | cis x ∈ Lv W j}.Nonempty → dimH {x ∈ J | cis x ∈ Lv W j} = ENNReal.ofReal (circleDimension k ρ j)) := by
  have hpi := Real.pi_gt_three
  have key : ∀ p q : ℝ, q - p ≤ 1 → {x ∈ Ioo p q | cis x ∈ Lv W j}.Nonempty →
      dimH {x ∈ Ioo p q | cis x ∈ Lv W j} = ENNReal.ofReal (circleDimension k ρ j) := fun p q hpq hne => by
    have hO : IsOpen (An '' (Complex.re ⁻¹' Ioo p q)) := an_open _ (isOpen_Ioo.preimage Complex.continuous_re)
    have e : cis '' {x ∈ Ioo p q | cis x ∈ Lv W j} = Lv W j ∩ An '' (Complex.re ⁻¹' Ioo p q) := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨hy, x, hx, an_real x⟩
      · rintro ⟨hy, w, hw, rfl⟩
        have h3 := mem_sphere_zero_iff_norm.1 hy.1
        rw [an_norm, Real.exp_eq_one_iff, neg_eq_zero] at h3
        have h4 : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using h3)
        rw [h4, an_real] at hy ⊢
        exact ⟨w.re, ⟨hw, hy⟩, rfl⟩
    rw [← dim_cis (p := p) (q := q) (fun x hx => hx.1) (by linarith), e]
    exact h j h1 h2 _ hO (e ▸ hne.image cis)
  have hloc : ∀ x ∈ J, ∃ p q : ℚ, x ∈ Ioo (p:ℝ) q ∧ Ioo (p:ℝ) q ⊆ J ∧ (q:ℝ) - p ≤ 1 := fun x hx => by
    obtain ⟨l, u, h3, h4⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (hJ.mem_nhds hx) (Ioo_mem_nhds (a := x - 1/2) (b := x + 1/2) (by linarith) (by linarith)))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn h3.1
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h3.2
    have h5 : ∀ y ∈ Ioo (p:ℝ) q, y ∈ J ∩ Ioo (x - 1/2) (x + 1/2) := fun y hy => h4 ⟨hp1.trans hy.1, hy.2.trans hq2⟩
    refine ⟨p, q, ⟨hp2, hq1⟩, fun y hy => (h5 y hy).1, ?_⟩
    by_contra hc
    have hc := not_le.1 hc
    have h6 := (h5 (p + (q - p - 1) / 4) ⟨by linarith, by linarith⟩).2.1
    have h7 := (h5 (q - (q - p - 1) / 4) ⟨by linarith, by linarith⟩).2.2
    linarith
  have hup : dimH {x ∈ J | cis x ∈ Lv W j} ≤ ENNReal.ofReal (circleDimension k ρ j) := by
    have h3 : {x ∈ J | cis x ∈ Lv W j} ⊆ ⋃ i ∈ {i : ℚ × ℚ | dimH {x ∈ Ioo (i.1:ℝ) i.2 | cis x ∈ Lv W j} ≤ ENNReal.ofReal (circleDimension k ρ j)},
        {x ∈ Ioo (i.1:ℝ) i.2 | cis x ∈ Lv W j} := fun x hx => by
      obtain ⟨p, q, h4, -, h5⟩ := hloc x hx.1
      exact mem_iUnion₂.2 ⟨(p, q), (key p q h5 ⟨x, h4, hx.2⟩).le, h4, hx.2⟩
    refine (dimH_mono h3).trans ?_
    rw [dimH_bUnion (to_countable _)]
    exact iSup₂_le fun i hi => hi
  refine ⟨hup, fun ⟨x, hx⟩ => le_antisymm hup ?_⟩
  obtain ⟨p, q, h4, h6, h5⟩ := hloc x hx.1
  exact (key p q h5 ⟨x, h4, hx.2⟩) ▸ dimH_mono fun y hy => ⟨h6 hy.1, hy.2⟩

/-- **`BackStep` holds.** -/
theorem backStep : BackStep := by
  intro k ρ W hA h j h1 h2 U hU hne
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  refine dim_of (fun z hz => ?_) hU hne
  obtain ⟨ε, hε, hmiss⟩ := exists_miss hA hz.2.1
  obtain ⟨τ, hτ, hD⟩ := h ε hε
  obtain ⟨z', hz', -, hc', -⟩ := N38_6Fin.vis_pull hA (fun s hs => hmiss s (hs.trans_lt hτ)) hz.2.2
  have a1 : cis z.arg = z := (N45_1Fin.eq_cis_arg (mem_sphere_zero_iff_norm.1 hz.1)).symm
  have a2 : cis z'.arg = z' := (N45_1Fin.eq_cis_arg (mem_sphere_zero_iff_norm.1 (hc' hz.1))).symm
  have hm : cis z.arg ∉ radialTip W '' Icc 0 τ := by
    rw [a1]; rintro ⟨s, hs, he⟩; exact hmiss s (hs.2.trans_lt hτ) he
  obtain ⟨r, hr, F, hFd, hFi, hF0, hFr, hF⟩ := exists_arc hA (x₀ := z'.arg) (θ₀ := z.arg) (by rw [a1, a2, hz']) hm
  have hFo : IsOpen (F '' ball (z'.arg:ℂ) r) := (QuantumZipper.CA.univalentOPH isOpen_ball hFd hFi).open_target
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hFo z.arg ⟨_, mem_ball_self hr, hF0⟩
  refine ⟨z.arg, Ioo (z.arg - ρ') (z.arg + ρ'), isOpen_Ioo, ⟨by linarith, by linarith⟩, a1, fun I' hI' hIo => ?_⟩
  let J : Set ℝ := {y | (y:ℂ) ∈ ball (z'.arg:ℂ) r ∩ F ⁻¹' (Complex.re ⁻¹' I')}
  have hJ : IsOpen J := (hFd.continuousOn.isOpen_inter_preimage isOpen_ball (hIo.preimage Complex.continuous_re)).preimage Complex.continuous_ofReal
  have hreal : ∀ y : ℝ, (y:ℂ) ∈ ball (z'.arg:ℂ) r → F y = ((F y).re : ℂ) := fun y hy =>
    Complex.ext (by simp) (by simpa using (hFr y hy).2 (Complex.ofReal_im y))
  have e : F '' ((fun x : ℝ => (x:ℂ)) '' {y ∈ J | cis y ∈ Lv (shiftW W τ) (i + 1)}) = (fun x : ℝ => (x:ℂ)) '' {x ∈ I' | cis x ∈ Lv W (i + 1)} := by
    have hiff : ∀ y : ℝ, (y:ℂ) ∈ ball (z'.arg:ℂ) r → (cis y ∈ Lv (shiftW W τ) (i + 1) ↔ cis (F y).re ∈ Lv W (i + 1)) := fun y hy => by
      rw [← (hF y hy).1]; exact lv_chart hA (mem_sphere_zero_iff_norm.2 (norm_cis y)) (hF y hy).2
    ext v
    constructor
    · rintro ⟨_, ⟨y, ⟨hy, hyL⟩, rfl⟩, rfl⟩
      exact ⟨(F y).re, ⟨hy.2, (hiff y hy.1).1 hyL⟩, (hreal y hy.1).symm⟩
    · rintro ⟨x, ⟨hx, hxL⟩, rfl⟩
      have h3 := hI' hx
      obtain ⟨w, hw, he⟩ := hball (show (x:ℂ) ∈ ball (z.arg:ℂ) ρ' by
        rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt]; constructor <;> simp <;> linarith [h3.1, h3.2])
      have h4 : w.im = 0 := (hFr w hw).1 (by rw [he]; exact Complex.ofReal_im x)
      have h5 : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using h4)
      rw [h5] at hw he
      have h6 : (F w.re).re = x := by rw [he]; exact Complex.ofReal_re x
      exact ⟨_, ⟨w.re, ⟨⟨hw, by show (F w.re).re ∈ I'; rw [h6]; exact hx⟩, (hiff _ hw).2 (by rw [h6]; exact hxL)⟩, rfl⟩, he⟩
  have hsub : (fun x : ℝ => (x:ℂ)) '' {y ∈ J | cis y ∈ Lv (shiftW W τ) (i + 1)} ⊆ ball (z'.arg:ℂ) r := by
    rintro _ ⟨y, hy, rfl⟩; exact hy.1.1
  have hdim : dimH {x ∈ I' | cis x ∈ Lv W (i + 1)} = dimH {y ∈ J | cis y ∈ Lv (shiftW W τ) (i + 1)} := by
    rw [← N56_3Fin.dimH_real, ← N56_3Fin.dimH_real {y ∈ J | cis y ∈ Lv (shiftW W τ) (i + 1)}, ← e]
    exact le_antisymm (InteractingSLE.Dimension.dimH_image_le_of_differentiableOn isOpen_ball hFd hsub) (N52_1Fin.le_dimH_image isOpen_ball hFd hFi hsub)
  obtain ⟨h5, h6⟩ := dm_angle hD h1 h2 hJ
  rw [hdim]
  refine ⟨h5, fun hn => h6 ?_⟩
  have h7 := hn.image (fun x : ℝ => (x:ℂ))
  rw [← e] at h7
  exact h7.of_image.of_image

end IGBlueprint.Lib.N56_6Fin
