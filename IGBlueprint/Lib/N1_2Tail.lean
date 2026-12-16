import IGBlueprint.Lib.N1_2Chart

/-!
# Clause 1 of node 1.2: one slit chart per prefix

For `t < 1` the prefix `axisCurve.part 0 t` traces the segment `[0, i y]` with
`y = tipH t`, so the slit domain is `pt '' (H \ slit y)`. The slit chart `atInfinity (slitF y)`
maps the axis onto the remaining tail `axisCurve.part t 1`; in clock coordinates this is the
order iso `tailE`. This gives `chart_at`, the remaining input of `clause1_of_chart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

/-! ### Clock coordinates -/

/-- `s ↦ s/(1+s)`, the inverse of `w ↦ w/(1-w)`. -/
def psi (s : ℝ) : ℝ := s / (1 + s)

theorem psi_lt_one {s : ℝ} (hs : 0 ≤ s) : psi s < 1 := (div_lt_one (by linarith)).2 (by linarith)

theorem psi_mem {s : ℝ} (hs : 0 ≤ s) : psi s ∈ unitInterval :=
  ⟨div_nonneg hs (by linarith), (psi_lt_one hs).le⟩

theorem psi_ratio {s : ℝ} (hs : 0 ≤ s) : psi s / (1 - psi s) = s := by
  have h : (1 + s) ≠ 0 := (by linarith : (0 : ℝ) < 1 + s).ne'
  have h1 : 1 - s / (1 + s) = 1 / (1 + s) := by
    rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
    ring
  rw [psi, h1, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h]

theorem psi_of_ratio {w : ℝ} (hw : w < 1) : psi (w / (1 - w)) = w := by
  have h : (1 - w) ≠ 0 := (by linarith : (0 : ℝ) < 1 - w).ne'
  have h1 : 1 + w / (1 - w) = 1 / (1 - w) := by
    rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
    ring
  rw [psi, h1, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h]

theorem psi_le {s s' : ℝ} (hs : 0 ≤ s) (h : s ≤ s') : psi s ≤ psi s' := by
  unfold psi
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem psi_lt {s s' : ℝ} (hs : 0 ≤ s) (h : s < s') : psi s < psi s' := by
  unfold psi
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem axisFun_lt {w : ℝ} (hw : w < 1) :
    axisFun w = pt (((w / (1 - w) : ℝ) : ℂ) * Complex.I) :=
  if_pos hw

/-! ### The tip and the trace of a prefix -/

/-- The height of the tip of `axisCurve.part 0 t`. -/
def tipH (t : unitInterval) : ℝ := (axE.symm t : ℝ) / (1 - axE.symm t)

theorem tip_lt_one {t : unitInterval} (ht : (t : ℝ) < 1) : ((axE.symm t : unitInterval) : ℝ) < 1 := by
  have h := axE.symm.strictMono (show t < 1 from ht)
  rw [orderIso_one] at h
  exact h

theorem tipH_nonneg {t : unitInterval} (ht : (t : ℝ) < 1) : 0 ≤ tipH t :=
  div_nonneg (axE.symm t).2.1 (by linarith [tip_lt_one ht])

theorem part_finish_tip {t : unitInterval} (ht : (t : ℝ) < 1) :
    (axisCurve.part 0 t).finish = pt ((tipH t : ℂ) * Complex.I) := by
  rw [part_finish, run_axis t.2]
  exact axisFun_lt (tip_lt_one ht)

theorem part_run' (t : unitInterval) {u : ℝ} (hu : u ∈ unitInterval) :
    (axisCurve.part 0 t).run u =
      axisFun (axE.symm ⟨(t : ℝ) * u, unitInterval.mul_mem t.2 hu⟩) := by
  rw [show (axisCurve.part 0 t).run u = (axisCurve.part 0 t).rep ⟨u, hu⟩ from
    run_eq_rep _ ⟨u, hu⟩, part_rep, preRaw_apply, axisRep_eq]

theorem part_trace {t : unitInterval} (ht : (t : ℝ) < 1) :
    (axisCurve.part 0 t).trace = pt '' slit (tipH t) := by
  have hw1 := tip_lt_one ht
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [part_run' t hu]
    have hle : ((axE.symm ⟨(t : ℝ) * u, unitInterval.mul_mem t.2 hu⟩ : unitInterval) : ℝ) ≤
        axE.symm t :=
      axE.symm.monotone (show (t : ℝ) * u ≤ t from mul_le_of_le_one_right t.2.1 hu.2)
    have hw := (axE.symm ⟨(t : ℝ) * u, unitInterval.mul_mem t.2 hu⟩).2
    rw [axisFun_lt (lt_of_le_of_lt hle hw1)]
    refine ⟨_, ⟨axis_re _, ?_, ?_⟩, rfl⟩
    · rw [axis_im]
      exact div_nonneg hw.1 (by linarith)
    · rw [axis_im]
      exact ratio_le hw.1 hle hw1
  · rintro ⟨z, ⟨hre, him0, him⟩, rfl⟩
    have hW : psi z.im ∈ unitInterval := psi_mem him0
    have hWle : psi z.im ≤ (axE.symm t : ℝ) := by
      rw [← psi_of_ratio hw1]
      exact psi_le him0 him
    have hu' : axE ⟨psi z.im, hW⟩ ≤ t := by
      have := axE.monotone (show (⟨psi z.im, hW⟩ : unitInterval) ≤ axE.symm t from hWle)
      rwa [OrderIso.apply_symm_apply] at this
    have hu'' : ((axE ⟨psi z.im, hW⟩ : unitInterval) : ℝ) ≤ t := hu'
    obtain ⟨u, hu, hut⟩ : ∃ u ∈ unitInterval, (t : ℝ) * u = axE ⟨psi z.im, hW⟩ := by
      rcases (t.2.1 : (0 : ℝ) ≤ t).lt_or_eq with htp | htz
      · refine ⟨((axE ⟨psi z.im, hW⟩ : unitInterval) : ℝ) / t,
          ⟨div_nonneg (axE _).2.1 htp.le, (div_le_one htp).2 hu''⟩, ?_⟩
        rw [mul_comm]
        exact div_mul_cancel₀ _ htp.ne'
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [mul_zero]
        have h2 := (axE ⟨psi z.im, hW⟩).2.1
        linarith
    refine ⟨u, hu, ?_⟩
    rw [part_run' t hu]
    have he : (⟨(t : ℝ) * u, unitInterval.mul_mem t.2 hu⟩ : unitInterval) = axE ⟨psi z.im, hW⟩ :=
      Subtype.ext hut
    rw [he, OrderIso.symm_apply_apply]
    show axisFun (psi z.im) = pt z
    rw [axisFun_lt (psi_lt_one him0)]
    congr 1
    apply Complex.ext
    · rw [axis_re, hre]
    · rw [axis_im]
      exact psi_ratio him0

theorem half_diff_part {t : unitInterval} (ht : (t : ℝ) < 1) :
    half \ (axisCurve.part 0 t).trace = pt '' (H \ slit (tipH t)) := by
  rw [part_trace ht, half, ← Set.image_diff pt_inj]

theorem isComp_part {t : unitInterval} (ht : (t : ℝ) < 1) :
    IsComp (half \ (axisCurve.part 0 t).trace) (pt '' (H \ slit (tipH t))) := by
  rw [half_diff_part ht]
  have hy := tipH_nonneg ht
  have hz : pt (((tipH t + 1 : ℝ) : ℂ) * Complex.I) ∈ pt '' (H \ slit (tipH t)) :=
    ⟨_, mem_dom_top hy, rfl⟩
  exact ⟨_, hz,
    (((isPreconnected_dom hy).image _ continuous_pt.continuousOn).connectedComponentIn hz).symm⟩

/-! ### The slit chart along the axis -/

/-- The slit chart on the axis, in clock coordinates. -/
def phiT (y w : ℝ) : ℝ := if w < 1 then psi (Real.sqrt ((w / (1 - w)) ^ 2 + y ^ 2)) else 1

theorem phiT_mem (y w : ℝ) : phiT y w ∈ unitInterval := by
  unfold phiT
  split_ifs
  · exact psi_mem (Real.sqrt_nonneg _)
  · exact ⟨zero_le_one, le_rfl⟩

theorem chart_axisFun {y : ℝ} {w : ℝ} (hw : w ∈ unitInterval) :
    atInfinity (slitF y) (axisFun w) = axisFun (phiT y w) := by
  by_cases h1 : w < 1
  · have hs := Real.sqrt_nonneg ((w / (1 - w)) ^ 2 + y ^ 2)
    rw [axisFun_lt h1, phiT, if_pos h1, axisFun_lt (psi_lt_one hs), psi_ratio hs, chart_pt,
      slitF_axis y (div_nonneg hw.1 (by linarith))]
  · have e1 : axisFun w = pole := if_neg h1
    have e2 : axisFun (phiT y w) = pole := by
      rw [phiT, if_neg h1]
      exact if_neg (lt_irrefl (1 : ℝ))
    rw [e1, e2, chart_pole]

theorem phiT_lt {y u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : phiT y u < phiT y v := by
  have hu1 : u < 1 := lt_of_lt_of_le huv hv
  have hsu := Real.sqrt_nonneg ((u / (1 - u)) ^ 2 + y ^ 2)
  unfold phiT
  rw [if_pos hu1]
  split_ifs with hv1
  · have h1 := ratio_lt hu huv hv1
    have h2 := div_nonneg hu (by linarith : (0 : ℝ) ≤ 1 - u)
    exact psi_lt hsu (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))
  · exact psi_lt_one hsu

theorem tip_le_phiT {w0 : ℝ} (h0 : 0 ≤ w0) (h1 : w0 < 1) {w : ℝ} :
    w0 ≤ phiT (w0 / (1 - w0)) w := by
  have hy : 0 ≤ w0 / (1 - w0) := div_nonneg h0 (by linarith)
  unfold phiT
  split_ifs with hw1
  · calc w0 = psi (w0 / (1 - w0)) := (psi_of_ratio h1).symm
      _ ≤ _ := psi_le hy (by
        calc w0 / (1 - w0) = Real.sqrt ((w0 / (1 - w0)) ^ 2) := (Real.sqrt_sq hy).symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  · exact h1.le

theorem exists_phiT {w0 : ℝ} (h0 : 0 ≤ w0) (h1 : w0 < 1) {w' : ℝ} (hw' : w' ∈ unitInterval)
    (hle : w0 ≤ w') : ∃ w ∈ unitInterval, phiT (w0 / (1 - w0)) w = w' := by
  have hy : 0 ≤ w0 / (1 - w0) := div_nonneg h0 (by linarith)
  by_cases hw1 : w' < 1
  · have hs : w0 / (1 - w0) ≤ w' / (1 - w') := ratio_le h0 hle hw1
    have hr0 := Real.sqrt_nonneg ((w' / (1 - w')) ^ 2 - (w0 / (1 - w0)) ^ 2)
    refine ⟨psi (Real.sqrt ((w' / (1 - w')) ^ 2 - (w0 / (1 - w0)) ^ 2)), psi_mem hr0, ?_⟩
    rw [phiT, if_pos (psi_lt_one hr0), psi_ratio hr0, Real.sq_sqrt (by nlinarith), sub_add_cancel,
      Real.sqrt_sq (le_trans hy hs), psi_of_ratio hw1]
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [phiT, if_neg (lt_irrefl (1 : ℝ))]
    exact (le_antisymm hw'.2 (not_lt.1 hw1)).symm

/-! ### The tail clock change -/

/-- The clock of the tail reached by the chart image of the axis at clock `u`. -/
def tailA (t u : unitInterval) : unitInterval := axE ⟨phiT (tipH t) (axE.symm u), phiT_mem _ _⟩

def tailG (t u : unitInterval) : ℝ := ((tailA t u : ℝ) - t) / (1 - t)

theorem tailA_ge {t : unitInterval} (ht : (t : ℝ) < 1) (u : unitInterval) :
    (t : ℝ) ≤ tailA t u := by
  have h := tip_le_phiT (axE.symm t).2.1 (tip_lt_one ht) (w := axE.symm u)
  have h2 := axE.monotone
    (show axE.symm t ≤ ⟨phiT (tipH t) (axE.symm u), phiT_mem _ _⟩ from h)
  rw [OrderIso.apply_symm_apply] at h2
  exact h2

theorem tailG_mem {t : unitInterval} (ht : (t : ℝ) < 1) (u : unitInterval) :
    tailG t u ∈ unitInterval := by
  have h1 := tailA_ge ht u
  have h2 := (tailA t u).2.2
  have hp : 0 < 1 - (t : ℝ) := by linarith
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩

def tailI {t : unitInterval} (ht : (t : ℝ) < 1) (u : unitInterval) : unitInterval :=
  ⟨tailG t u, tailG_mem ht u⟩

theorem tailI_strictMono {t : unitInterval} (ht : (t : ℝ) < 1) : StrictMono (tailI ht) := by
  intro u v huv
  have h1 : ((axE.symm u : unitInterval) : ℝ) < axE.symm v := axE.symm.strictMono huv
  have h2 : phiT (tipH t) (axE.symm u) < phiT (tipH t) (axE.symm v) :=
    phiT_lt (axE.symm u).2.1 h1 (axE.symm v).2.2
  have h3 : ((tailA t u : unitInterval) : ℝ) < tailA t v :=
    axE.strictMono (show (⟨phiT (tipH t) (axE.symm u), phiT_mem _ _⟩ : unitInterval) <
      ⟨phiT (tipH t) (axE.symm v), phiT_mem _ _⟩ from h2)
  have hp : 0 < 1 - (t : ℝ) := by linarith
  show tailG t u < tailG t v
  unfold tailG
  rw [div_lt_div_iff₀ hp hp]
  exact mul_lt_mul_of_pos_right (by linarith) hp

theorem tailI_surjective {t : unitInterval} (ht : (t : ℝ) < 1) :
    Function.Surjective (tailI ht) := by
  intro s
  have hp : 0 < 1 - (t : ℝ) := by linarith
  have hs0 := s.2.1
  have hs1 := s.2.2
  have hv : (t : ℝ) + (1 - t) * s ∈ unitInterval := ⟨by nlinarith [t.2.1], by nlinarith⟩
  obtain ⟨V, hVdef⟩ : ∃ V : unitInterval, (V : ℝ) = t + (1 - t) * s := ⟨⟨_, hv⟩, rfl⟩
  have hV : axE.symm t ≤ axE.symm V := axE.symm.monotone
    (show (t : ℝ) ≤ V by rw [hVdef]; nlinarith)
  obtain ⟨w, hw, hphi⟩ := exists_phiT (axE.symm t).2.1 (tip_lt_one ht) (axE.symm V).2 hV
  refine ⟨axE ⟨w, hw⟩, Subtype.ext ?_⟩
  have hX : (⟨phiT (tipH t) (axE.symm (axE ⟨w, hw⟩)), phiT_mem _ _⟩ : unitInterval) =
      axE.symm V := by
    apply Subtype.ext
    show phiT (tipH t) ((axE.symm (axE ⟨w, hw⟩) : unitInterval) : ℝ) = (axE.symm V : ℝ)
    rw [OrderIso.symm_apply_apply]
    exact hphi
  have hA : tailA t (axE ⟨w, hw⟩) = V := by
    show axE ⟨phiT (tipH t) (axE.symm (axE ⟨w, hw⟩)), phiT_mem _ _⟩ = V
    rw [hX, OrderIso.apply_symm_apply]
  show ((tailA t (axE ⟨w, hw⟩) : unitInterval) - (t : ℝ)) / (1 - t) = s
  rw [hA, hVdef, add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ hp.ne'

/-- The tail clock change, an order iso of `[0,1]`. -/
def tailE {t : unitInterval} (ht : (t : ℝ) < 1) : unitInterval ≃o unitInterval :=
  StrictMono.orderIsoOfSurjective (tailI ht) (tailI_strictMono ht) (tailI_surjective ht)

theorem tailE_apply {t : unitInterval} (ht : (t : ℝ) < 1) (u : unitInterval) :
    ((tailE ht u : unitInterval) : ℝ) = tailG t u := by
  rw [show tailE ht u = tailI ht u from
    congrFun (StrictMono.coe_orderIsoOfSurjective (tailI ht) (tailI_strictMono ht)
      (tailI_surjective ht)) u]
  rfl

/-- **The chart maps the axis onto the tail.** -/
theorem tail_map {t : unitInterval} (ht : (t : ℝ) < 1) :
    axisCurve.map (atInfinity (slitF (tipH t))) = axisCurve.part t 1 := by
  have hp : 0 < 1 - (t : ℝ) := by linarith
  have hmem : ∀ s : unitInterval, (t : ℝ) + (1 - t) * s ∈ unitInterval := fun s => by
    have hs0 := s.2.1
    have hs1 := s.2.2
    exact ⟨by nlinarith [t.2.1], by nlinarith⟩
  let q1 : RawCurve := ⟨atInfinity (slitF (tipH t)) ∘ axisCurve.rep,
    (continuous_chart _).comp axisCurve.rep.continuous⟩
  let q2 : RawCurve := axisCurve.rep.comp ⟨fun s => ⟨(t : ℝ) + (1 - t) * s, hmem s⟩,
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩
  have h1 : axisCurve.map (atInfinity (slitF (tipH t))) = Curve.ofRaw q1 :=
    ofFun_eq_ofRaw fun u => by
      show atInfinity (slitF (tipH t)) (axisCurve.rep u) =
        atInfinity (slitF (tipH t)) (axisCurve.run u)
      rw [run_eq_rep]
  have h2 : axisCurve.part t 1 = Curve.ofRaw q2 :=
    ofFun_eq_ofRaw fun u => by
      show axisCurve.rep ⟨(t : ℝ) + (1 - t) * u, hmem u⟩ = axisCurve.run (t + (1 - t) * u)
      exact (run_eq_rep _ ⟨_, hmem u⟩).symm
  rw [h1, h2]
  refine Quot.sound (r := fun f g : RawCurve => matchCost f g = 0)
    (matchCost_eq_zero_of (tailE ht) fun u => ?_)
  show atInfinity (slitF (tipH t)) (axisCurve.rep u) =
    axisCurve.rep ⟨(t : ℝ) + (1 - t) * (tailE ht u : ℝ), hmem _⟩
  have hX : (⟨(t : ℝ) + (1 - t) * (tailE ht u : ℝ), hmem _⟩ : unitInterval) = tailA t u := by
    apply Subtype.ext
    show (t : ℝ) + (1 - t) * (tailE ht u : ℝ) = tailA t u
    rw [tailE_apply, tailG, mul_comm (1 - (t : ℝ)), div_mul_cancel₀ _ hp.ne']
    ring
  rw [hX, axisRep_eq, axisRep_eq, tailA, OrderIso.symm_apply_apply]
  exact chart_axisFun (axE.symm u).2

/-! ### The chart at each prefix -/

/-- **One slit chart per prefix** (the input of `clause1_of_chart`). -/
theorem chart_at (x : ℝ) (hx : 0 ≤ x) (t : unitInterval) (ht : (t : ℝ) < 1) : ChartAt t x := by
  have hy := tipH_nonneg ht
  refine ⟨pt '' (H \ slit (tipH t)), atInfinity (slitF (tipH t)), isComp_part ht, ?_,
    chart_mark hy hx, tail_map ht⟩
  rw [part_finish_tip ht]
  exact chordChart_slit hy

end IGBlueprint.Lib.N1_2
