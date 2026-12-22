import IGBlueprint.Lib.N21_1DiskSurvivorCont
import IGBlueprint.Lib.N21_1DiskCovariance

/-!
# Limits of the radial data as the time decreases

A compact set of survivors at a time keeps surviving for a short later time,
and the tested survivor mean and Green energy are continuous from the right.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

open IGBlueprint.Lib IGBlueprint.Lib.RadSew IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_3 (diskSol_restrict continuousOn_radialMap2)

/-- Forward solutions from a smaller disk exist for a uniform time. -/
theorem forward_step {W : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    {ρ₀ : ℝ} (hρ1 : ρ₀ < 1) :
    ∃ h > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ h → ∀ ζ : ℂ, ‖ζ‖ ≤ ρ₀ →
      ∃ y : ℝ → ℂ, y a = ζ ∧ SolOn W a b y := by
  obtain ⟨ρ₁, hρ₁e⟩ : ∃ ρ₁ : ℝ, ρ₁ = (1 + ρ₀) / 2 := ⟨_, rfl⟩
  obtain ⟨arad, harade⟩ : ∃ r : ℝ, r = (1 - ρ₀) / 2 := ⟨_, rfl⟩
  have hρ₁ : ρ₁ < 1 := by rw [hρ₁e]; linarith
  have harad : 0 < arad := by rw [harade]; linarith
  have hsum : ρ₀ + arad = ρ₁ := by rw [hρ₁e, harade]; ring
  obtain ⟨Lv, hLve⟩ : ∃ L : ℝ, L = 2 / (1 - ρ₁) := ⟨_, rfl⟩
  have hLv : 0 < Lv := by rw [hLve]; exact div_pos two_pos (by linarith)
  refine ⟨arad / Lv, div_pos harad hLv, ?_⟩
  intro a b ha hab hb hba ζ hζ
  have hsub : Icc a b ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc ha hb
  have hball : ∀ x ∈ closedBall ζ arad, ‖x‖ ≤ ρ₁ := fun x hx => by
    have := norm_sub_norm_le x ζ
    rw [mem_closedBall, dist_eq_norm] at hx
    linarith
  have hne : ∀ t : ℝ, ∀ x ∈ closedBall ζ arad, (1 : ℂ) - x * cis (-W t.toNNReal) ≠ 0 := by
    intro t x hx h
    have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, norm_cis, mul_one] at this
    linarith [hball x hx]
  have hcis : ContinuousOn (fun t : ℝ => cis (-W t.toNNReal)) (Icc a b) := by
    unfold cis
    exact Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (hW.mono hsub).neg).mul continuousOn_const)
  have hPL : IsPicardLindelof (radField W) (tmin := a) (tmax := b) ⟨a, le_rfl, hab⟩ ζ
      ⟨arad, harad.le⟩ 0 ⟨Lv, hLv.le⟩ (Real.toNNReal (1 + 2 / ((1 - ρ₁) * (1 - ρ₁)))) :=
    { lipschitzOnWith := fun t _ =>
        (radQ_field_lipschitz (cis (-W t.toNNReal)) (norm_cis _) hρ₁).mono
          (fun x hx => mem_closedBall_zero_iff.2 (hball x hx))
      continuousOn := fun x hx => by
        show ContinuousOn (fun t : ℝ => x * ((1 + x * cis (-W t.toNNReal)) /
          (1 - x * cis (-W t.toNNReal)))) (Icc a b)
        exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.mul hcis)).div
          (continuousOn_const.sub (continuousOn_const.mul hcis)) (fun t _ => hne t x hx))
      norm_le := fun t _ x hx => by
        show ‖x * ((1 + x * cis (-W t.toNNReal)) / (1 - x * cis (-W t.toNNReal)))‖ ≤ Lv
        rw [norm_mul, norm_div]
        have h1 : ‖x‖ ≤ 1 := (hball x hx).trans hρ₁.le
        have h2 : ‖1 + x * cis (-W t.toNNReal)‖ ≤ 2 := by
          calc ‖1 + x * cis (-W t.toNNReal)‖ ≤ ‖(1 : ℂ)‖ + ‖x * cis (-W t.toNNReal)‖ :=
                norm_add_le _ _
            _ ≤ 2 := by rw [norm_one, norm_mul, norm_cis, mul_one]; linarith
        have h3 : 1 - ρ₁ ≤ ‖1 - x * cis (-W t.toNNReal)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (x * cis (-W t.toNNReal))
          rw [norm_one, norm_mul, norm_cis, mul_one] at this
          linarith [hball x hx]
        have hq := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 2) h2 (by linarith) h3
        rw [hLve]
        calc ‖x‖ * (‖1 + x * cis (-W t.toNNReal)‖ / ‖1 - x * cis (-W t.toNNReal)‖)
            ≤ 1 * (2 / (1 - ρ₁)) :=
              mul_le_mul h1 hq (div_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
          _ = 2 / (1 - ρ₁) := one_mul _
      mul_max_le := by
        show Lv * max (b - a) (a - a) ≤ arad - 0
        rw [sub_self, max_eq_left (by linarith : (0 : ℝ) ≤ b - a), sub_zero]
        calc Lv * (b - a) ≤ Lv * (arad / Lv) := mul_le_mul_of_nonneg_left hba hLv.le
          _ = arad := by field_simp }
  obtain ⟨α, hα0, hαball, hαder⟩ := pl_exists_mem hPL (mem_closedBall_self (NNReal.coe_nonneg _))
  refine ⟨α, hα0, fun r hr => ⟨?_, hαder r hr⟩⟩
  have := hball _ (hαball r)
  show α r ∈ Metric.ball (0 : ℂ) 1
  exact mem_ball_zero_iff.2 (by linarith)

/-- A compact set of survivors keeps surviving a little longer. -/
theorem radial_persist {W : Angle} (hW : Continuous W) {K : Set ℂ} (hK : IsCompact K) {t : ℝ≥0}
    (h : K ⊆ radialDomain W t) : ∃ T : ℝ≥0, t < T ∧ K ⊆ radialDomain W T := by
  have hWt := contW hW t
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨t + 1, lt_add_of_pos_right t one_pos, empty_subset _⟩
  have hg : ContinuousOn (fun z => ‖radialMap W t z‖) K :=
    ((RadGen.continuousOn_radialMap hWt).mono h).norm
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hg
  have hρ : ‖radialMap W t z₀‖ < 1 := mem_ball_zero_iff.1 (radialMap_mem (h hz₀))
  obtain ⟨d, hd, hstep⟩ := forward_step (T := t + 1) (contW hW (t + 1)) hρ
  obtain ⟨e, he, he1, hed⟩ : ∃ e : ℝ≥0, 0 < e ∧ e ≤ 1 ∧ (e : ℝ) ≤ d := by
    refine ⟨min 1 d.toNNReal, lt_min one_pos (Real.toNNReal_pos.2 hd), min_le_left _ _, ?_⟩
    rw [NNReal.coe_min, Real.coe_toNNReal d hd.le]
    exact min_le_right _ _
  refine ⟨t + e, lt_add_of_pos_right t he, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := h hz
  have hyt : y t = radialMap W t z := (radialMap_eq hy).symm
  have hζ : ‖y t‖ ≤ ‖radialMap W t z₀‖ := by
    rw [hyt]
    exact hmax hz
  have htb : (t : ℝ) ≤ ((t + e : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 le_self_add
  obtain ⟨y', hy'0, hy'⟩ := hstep t ((t + e : ℝ≥0) : ℝ) t.2 htb
    (NNReal.coe_le_coe.2 (add_le_add le_rfl he1))
    (by rw [NNReal.coe_add]; linarith) (y t) hζ
  have h0t : (0 : ℝ) ≤ t := t.2
  refine ⟨fun r => if r ≤ (t : ℝ) then y r else y' r, ?_, ?_, ?_⟩
  · show (if (0 : ℝ) ≤ (t : ℝ) then y 0 else y' 0) = z
    rw [if_pos h0t]
    exact hy.1
  · intro r hr
    by_cases hrt : r ≤ (t : ℝ)
    · show (if r ≤ (t : ℝ) then y r else y' r) ∈ D
      rw [if_pos hrt]
      exact hy.2.1 ⟨hr.1, hrt⟩
    · show (if r ≤ (t : ℝ) then y r else y' r) ∈ D
      rw [if_neg hrt]
      exact (hy' r ⟨(not_le.1 hrt).le, hr.2⟩).1
  · intro u hu
    have hcross : (t : ℝ) ≤ u → (if u ≤ (t : ℝ) then y u else y' u) = y' u := by
      intro htu
      by_cases hut : u ≤ (t : ℝ)
      · rw [if_pos hut, le_antisymm hut htu, hy'0]
      · rw [if_neg hut]
    refine hasDerivWithinAt_glue hu h0t htb (fun hut => ?_) (fun htu => ?_) hy'0.symm
    · have := hy.2.2 u ⟨hu.1, hut⟩
      show HasDerivWithinAt y ((if u ≤ (t : ℝ) then y u else y' u) *
        radQ ((if u ≤ (t : ℝ) then y u else y' u) * cis (-W u.toNNReal))) (Icc 0 (t : ℝ)) u
      rw [if_pos hut]
      exact this
    · have := (hy' u ⟨htu, hu.2⟩).2
      show HasDerivWithinAt y' ((if u ≤ (t : ℝ) then y u else y' u) *
        radQ ((if u ≤ (t : ℝ) then y u else y' u) * cis (-W u.toNNReal)))
        (Icc (t : ℝ) ((t + e : ℝ≥0) : ℝ)) u
      rw [hcross htu]
      exact this

/-- The Green energy of a surviving test is continuous in time. -/
theorem continuousOn_greenCov_dom {r : Radial} (hc : Continuous r.W) (a : DiskTest) {T : ℝ≥0}
    (ha : tsupport a ⊆ r.dom T) :
    ContinuousOn (fun t : ℝ≥0 => greenCov (r.dom t) a a) (Icc 0 T) := by
  have hW := contW hc T
  let P : ℝ → ℝ := fun t => ∫ x, IGBlueprint.Lib.N21_3.hadF r.W a (x, t)
  have hPc : ContinuousOn P (Icc 0 (T : ℝ)) := by
    refine continuousOn_integral_of_compact_support a.hasCompactSupport.isCompact ?_
      (fun t x _ hx => by simp [IGBlueprint.Lib.N21_3.hadF, image_eq_zero_of_notMem_tsupport hx])
    have h := IGBlueprint.Lib.N21_3.continuousOn_hadF hW (RadGen.isOpen_radialDomain hW)
      (RadGen.continuousOn_radialMap hW) a.continuous ha
    exact h.comp continuous_swap.continuousOn (fun p hp => ⟨mem_univ _, hp.1⟩)
  have hPa (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) : against (r.poisson t.toNNReal) a = P t := by
    unfold against
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport a
    · have hx' : x ∈ r.dom t.toNNReal := by
        obtain ⟨y, hy⟩ := ha hx
        exact ⟨y, diskSol_restrict hy (Real.toNNReal_le_iff_le_coe.2 ht.2)⟩
      simp only [IGBlueprint.Lib.N21_3.hadF, IGBlueprint.Lib.N21_3.hadK, Radial.poisson,
        if_pos hx', Radial.g]
      ring
    · change r.poisson t.toNNReal x * a x = IGBlueprint.Lib.N21_3.hadF r.W a (x, t)
      simp [IGBlueprint.Lib.N21_3.hadF, image_eq_zero_of_notMem_tsupport hx]
  have h0T : (0 : ℝ) ≤ T := T.2
  have hF : ContinuousOn (fun u : ℝ => ∫ s in (0 : ℝ)..u, (P s) ^ 2) (Icc 0 (T : ℝ)) := by
    have hi : IntervalIntegrable (fun s => (P s) ^ 2) volume 0 (T : ℝ) :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h0T]; exact hPc.pow 2)
    simpa only [uIcc_of_le h0T] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have heq (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      greenCov (r.dom t) a a = greenCov D a a - ∫ s in (0 : ℝ)..(t : ℝ), (P s) ^ 2 := by
    have hat : tsupport a ⊆ r.dom t := ha.trans (radial_dom_subset_before ht.2)
    have h := radial_survivor_variance hc t a hat
    have hI : (∫ s in (0 : ℝ)..(t : ℝ), (against (r.poisson s.toNNReal) a) ^ 2) =
        ∫ s in (0 : ℝ)..(t : ℝ), (P s) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (show (0 : ℝ) ≤ t from t.2)] at hs
      show (against (r.poisson s.toNNReal) a) ^ 2 = (P s) ^ 2
      rw [hPa s ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.2 ht.2)⟩]
    rw [hI] at h
    linarith
  refine ((continuousOn_const (c := greenCov D a a)).sub
    (hF.comp NNReal.continuous_coe.continuousOn (fun t ht => ⟨t.2, ht.2⟩))).congr ?_
  intro t ht
  exact heq t ht

/-- The tested survivor mean is continuous in time. -/
theorem continuousOn_against_survivorMean (r : Radial) (a : CircleWord) (q b C : ℝ)
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (φ : DiskTest) {T : ℝ≥0}
    (hφ : tsupport φ ⊆ r.dom T) :
    ContinuousOn (fun t : ℝ≥0 => against (r.survivorMean a q b C t) φ) (Icc 0 T) := by
  have hW := contW hc.1 T
  have hU : IsOpen (r.dom T) := RadGen.isOpen_radialDomain hW
  have h0T : (0 : ℝ) ≤ T := T.2
  set S : Set (ℝ × ℂ) := Icc (0 : ℝ) T ×ˢ r.dom T with hS
  have hg : ContinuousOn (fun p : ℝ × ℂ => r.g p.1.toNNReal p.2) S :=
    continuousOn_radialMap2 hU (RadGen.continuousOn_radialMap hW)
  have hmem (p : ℝ × ℂ) (hp : p ∈ S) : ‖r.g p.1.toNNReal p.2‖ < 1 :=
    mem_ball_zero_iff.1 (radialMap_mem ((radial_dom_subset_before
      (Real.toNNReal_le_iff_le_coe.2 hp.1.2)) hp.2))
  have hangle (ρ : ℝ) (v : Angle) (hv : Continuous v) :
      ContinuousOn (fun p : ℝ × ℂ => diskAngleTerm q ρ (v p.1.toNNReal) (r.g p.1.toNNReal p.2))
        S := by
    have hv' : ContinuousOn (fun p : ℝ × ℂ => v p.1.toNNReal) S :=
      (hv.comp (continuous_real_toNNReal.comp continuous_fst)).continuousOn
    have hx : ContinuousOn (fun p : ℝ × ℂ => cis (-(v p.1.toNNReal))) S :=
      continuous_exp.comp_continuousOn
        ((continuous_ofReal.comp_continuousOn hv'.neg).mul_const I)
    have hlog := (continuousOn_const.sub (hg.mul hx)).clog
      (fun p hp => IGBlueprint.Lib.N21_3.mem_slitPlane_one_sub (norm_cis _) (hmem p hp))
    unfold diskAngleTerm
    exact (continuousOn_const.mul (continuous_ofReal.comp_continuousOn hv')).sub
      (continuousOn_const.mul hlog)
  have hA (f : ℂ → ℂ) (hf : ContinuousOn f D) :
      ContinuousOn (fun p : ℝ × ℂ => ∫ v in (0 : ℝ)..p.1, f (radialImageFactor r.W v p.2)) S := by
    let pr (u : ℝ) : ℝ := projIcc 0 (T : ℝ) h0T u
    have hpr : Continuous pr := continuous_subtype_val.comp continuous_projIcc
    have hprI (u : ℝ) : pr u ∈ Icc 0 (T : ℝ) := (projIcc 0 (T : ℝ) h0T u).2
    have hF : ContinuousOn (fun p : ℝ × ℂ => radialImageFactor r.W p.1 p.2) S :=
      hg.mul ((cis_continuousOn hW).comp continuous_fst.continuousOn (fun p hp => hp.1))
    have hG : Continuous (fun p : r.dom T × ℝ => f (radialImageFactor r.W (pr p.2) p.1.1)) := by
      have h1 : Continuous fun p : r.dom T × ℝ => ((pr p.2, p.1.1) : ℝ × ℂ) :=
        (hpr.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst)
      exact (hf.comp hF (fun p hp => radialImageFactor_mem hp.1 hp.2)).comp_continuous h1
        (fun p => ⟨hprI p.2, p.1.2⟩)
    have hP := intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := (0 : ℝ))
      (f := fun (z : r.dom T) (u : ℝ) => f (radialImageFactor r.W (pr u) z.1)) hG
    rw [continuousOn_iff_continuous_restrict]
    have h2 : Continuous fun p : S => ((⟨p.1.2, p.2.2⟩ : r.dom T), p.1.1) :=
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_fst.comp continuous_subtype_val)
    refine (hP.comp h2).congr fun p => ?_
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le p.2.1.1] at hv
    have hv' : v ∈ Icc 0 (T : ℝ) := ⟨hv.1, hv.2.trans p.2.1.2⟩
    show f (radialImageFactor r.W (pr v) p.1.2) = f (radialImageFactor r.W v p.1.2)
    rw [show pr v = v from congrArg Subtype.val (projIcc_of_mem h0T hv')]
  let H (p : ℝ × ℂ) : ℝ := C +
    (diskAngleTerm q 2 (r.W p.1.toNNReal) (r.g p.1.toNNReal p.2) +
      ∑ i : a.Idx, diskAngleTerm q (a.ρ i) (r.V i.val p.1.toNNReal) (r.g p.1.toNNReal p.2) +
      ((a.strength q : ℂ) + (b : ℂ) * I) *
        (∫ v in (0 : ℝ)..p.1, radQ (radialImageFactor r.W v p.2)) -
      (chi q : ℂ) * (∫ v in (0 : ℝ)..p.1, radialDerivFactor (radialImageFactor r.W v p.2))).im
  have hHc : ContinuousOn H S := continuousOn_const.add (continuous_im.comp_continuousOn
    ((((hangle 2 r.W hc.1).add (continuousOn_finset_sum _ fun i _ =>
        hangle (a.ρ i) (r.V i.val) (hc.2 i.val))).add
      (continuousOn_const.mul (hA radQ continuousOn_radialQ))).sub
      (continuousOn_const.mul (hA radialDerivFactor continuousOn_radialDerivFactor))))
  have hHm (t : ℝ≥0) (ht : t ∈ Icc 0 T) (z : ℂ) (hz : z ∈ r.dom T) :
      r.survivorMean a q b C t z = H ((t : ℝ), z) := by
    have hz' := radial_dom_subset_before ht.2 hz
    rw [radial_survivorMean_complex]
    have hR := radialMap_logRatio_integral (contW hc.1 t) hz'
    have hDe := radialMap_logDeriv_integral (contW hc.1 t) hz'
    change logRatio (r.dom t) (r.g t) t z = _ at hR
    change logDeriv (r.dom t) (r.g t) t z = _ at hDe
    rw [hR, hDe]
    simp [H]
  unfold against
  refine continuousOn_integral_of_compact_support (s := Icc (0 : ℝ≥0) T)
    (f := fun t z => r.survivorMean a q b C t z * φ z) φ.hasCompactSupport.isCompact ?_
    (fun t z _ hz => by simp [image_eq_zero_of_notMem_tsupport hz])
  refine continuousOn_of_locally_continuousOn fun p hp => ?_
  by_cases hz : p.2 ∈ tsupport φ
  · refine ⟨univ ×ˢ r.dom T, isOpen_univ.prod hU, ⟨mem_univ _, hφ hz⟩, ?_⟩
    have h1 : ContinuousOn (fun p : ℝ≥0 × ℂ => H ((p.1 : ℝ), p.2) * φ p.2)
        ((Icc 0 T ×ˢ univ) ∩ (univ ×ˢ r.dom T)) := by
      refine ContinuousOn.mul (hHc.comp
        ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd).continuousOn ?_)
        (φ.continuous.comp continuous_snd).continuousOn
      intro p hp
      exact ⟨⟨p.1.2, NNReal.coe_le_coe.2 hp.1.1.2⟩, hp.2.2⟩
    refine h1.congr fun p hp => ?_
    show r.survivorMean a q b C p.1 p.2 * φ p.2 = H ((p.1 : ℝ), p.2) * φ p.2
    rw [hHm p.1 hp.1.1 p.2 hp.2.2]
  · refine ⟨univ ×ˢ (tsupport φ)ᶜ, isOpen_univ.prod (isClosed_tsupport _).isOpen_compl,
      ⟨mem_univ _, hz⟩, ?_⟩
    refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp => ?_
    show r.survivorMean a q b C p.1 p.2 * φ p.2 = 0
    rw [image_eq_zero_of_notMem_tsupport hp.2.2, mul_zero]

/-- Right limits of the survival event, the tested mean and the Green energy. -/
theorem radial_right_limits (r : Radial) (a : CircleWord) (q b C : ℝ)
    (hc : Continuous r.W ∧ ∀ i, Continuous (r.V i)) (φ : DiskTest) {t : ℝ≥0}
    (hφ : tsupport φ ⊆ r.dom t) {s : ℕ → ℝ≥0} (hs : Tendsto s atTop (𝓝 t))
    (hts : ∀ n, t ≤ s n) :
    (∀ᶠ n in atTop, tsupport φ ⊆ r.dom (s n)) ∧
      Tendsto (fun n => against (r.survivorMean a q b C (s n)) φ) atTop
        (𝓝 (against (r.survivorMean a q b C t) φ)) ∧
      Tendsto (fun n => greenCov (r.dom (s n)) φ φ) atTop (𝓝 (greenCov (r.dom t) φ φ)) := by
  obtain ⟨T, htT, hT⟩ := radial_persist hc.1 φ.hasCompactSupport.isCompact hφ
  have hev : ∀ᶠ n in atTop, s n ≤ T := by
    filter_upwards [hs.eventually (eventually_lt_nhds htT)] with n hn
    exact hn.le
  have htI : t ∈ Icc 0 T := ⟨bot_le, htT.le⟩
  have hs' : Tendsto s atTop (𝓝[Icc 0 T] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hs, ?_⟩
    filter_upwards [hev] with n hn
    exact ⟨bot_le, hn⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hev] with n hn
    exact hT.trans (radial_dom_subset_before hn)
  · exact (continuousOn_against_survivorMean r a q b C hc φ hT t htI).tendsto.comp hs'
  · exact (continuousOn_greenCov_dom hc.1 φ hT t htI).tendsto.comp hs'

end IGBlueprint.Lib.N34_2
