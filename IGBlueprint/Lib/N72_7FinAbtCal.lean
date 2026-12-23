import IGBlueprint.Lib.N72_7FinAbtChd
import IGBlueprint.Lib.N72_6FinCarClk
import IGBlueprint.Lib.N72_5FinSec

/-!
# Node 72.7, `AbvTurn`: the calibration

`calibrate`: `R` is a simple chord from `0`, `B` a simple chord which comes through the access path `ω` to the real point `s < 0` of the chart
`z ↦ -1/F (y + ρ mu z)`. If the image of a piece of `R` is a piece of `B` through this point, then the turn between the secants of `R` and those of `B` is `tn z z`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N4_2 (dd)
open IGBlueprint.Lib.N72_6Fin (up_sub plate_ne)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_argOf ar0_mem ar0_cont argMul argDiv argInv vl path01_of pt_vl)
open IGBlueprint.Lib.N72_5Fin (SecantLift Calibrated chord_sec)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_real)
open QuantumZipper (Hbar)

variable {F : ℂ → ℂ} {θ : ℂ → ℝ} {J : ℂ → ℂ → ℝ} {y ρ : ℝ}

/-- **The secants of a chord to a negative point.** -/
theorem real_end {R : Curve} (hs : R.Simple) (hh : halfChord R) {β : ℝ → ℝ → ℝ} (hβ : SecantLift R β) {s u : ℝ} (hs0 : s < 0) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : vl R u = s) : ∀ o ∈ Ico 0 u, β o u = ar0 (vl R o - s) + π := by
  obtain ⟨hW, h0, -, -⟩ := path01_of hs hh
  have hdom : ∀ o ∈ Ico 0 u, (o, u) ∈ secantDomain (Ico (0:ℝ) 1) := fun o ho => ⟨⟨ho.1, ho.2.trans hu.2⟩, ⟨hu.1.le, hu.2⟩, ho.2⟩
  have m0 : (0:ℝ) ∈ Ico 0 u := ⟨le_rfl, hu.1⟩
  have hne : ∀ o ∈ Ico 0 u, vl R o - s ≠ 0 := fun o ho e => by
    have h1 := (hβ.1.2 _ (hdom o ho)).1
    rw [← he] at e
    exact h1 (sub_eq_zero.2 (sub_eq_zero.1 e).symm)
  have him : ∀ o ∈ Ico 0 u, 0 ≤ (vl R o - s).im := fun o ho => by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hW.up o ⟨ho.1, ho.2.trans hu.2⟩
  have hb : ∀ o ∈ Ico 0 u, ArgOf (ar0 (vl R o - s) + π) (vl R u - vl R o) := fun o ho => by
    have := arg_neg (ar0_argOf (hne o ho))
    rwa [neg_sub, show (s : ℂ) - vl R o = vl R u - vl R o by rw [he]] at this
  have ha : ∀ o ∈ Ico 0 u, ArgOf (β o u) (vl R u - vl R o) := fun o ho => hβ.1.2 _ (hdom o ho)
  refine fun o ho => N5_3LiftBase.arg_lifts_eqOn (D := Ico 0 u) isPreconnected_Ico (f := fun o => vl R u - vl R o) (a := fun o => β o u)
    (hβ.1.1.comp (f := fun o : ℝ => (o, u)) (by fun_prop) hdom) (fun o ho => ?_) ha hb m0 ?_ ho
  · have c : ContinuousWithinAt (fun o => vl R o - s) (Ico 0 u) o := (hW.cont.mono (fun o ho => ⟨ho.1, ho.2.trans hu.2⟩) o ho).sub continuousWithinAt_const
    exact (ContinuousAt.comp_continuousWithinAt (g := ar0) (f := fun o => vl R o - s) (ar0_cont (him o ho) (hne o ho)) c).add continuousWithinAt_const
  · refine N29_1.arg_close_eq (ha 0 m0) (hb 0 m0) ?_
    have h1 := hβ.2.1 hh.1 u hu
    have h2 : ar0 (vl R 0 - s) = 0 := by
      rw [h0, zero_sub, ← Complex.ofReal_neg]; exact N47_2FinLaw.ar0_pos (neg_pos.2 hs0)
    rw [h2]; unfold fullTurn
    have := Real.pi_pos
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]

/-- **The calibration.** -/
theorem calibrate (h : Cov F θ) (j1 : ContinuousOn (Function.uncurry J) (Hbar ×ˢ H)) (j2 : ∀ z ∈ Hbar, ∀ w ∈ H, ArgOf (J z w) (dd F z w))
    (j3 : ∀ w ∈ H, J w w = θ w) (hρ : 0 < ρ) {f : SphereMap} (hfc : ContinuousOn f (closure half))
    (hf : ∀ z : ℂ, 0 ≤ z.im → F (yy y ρ z) ∈ H ∧ f (pt z) = pt (-(F (yy y ρ z))⁻¹)) {B : Curve} (hB : B.Simple) (hB' : halfChord B) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) {ω : ℝ → ℂ} (w1 : ContinuousOn ω (Ioc 0 t)) (w2 : ∀ u ∈ Ioc 0 t, ω u ∈ Hbar)
    (w3 : ∀ u ∈ Ioc 0 t, F (ω u) ≠ 0 ∧ B.run u = pt (-(F (ω u))⁻¹)) (w4 : ∀ R : ℝ, ∃ δ > 0, ∀ u ∈ Ioo 0 δ, R < (ω u).im)
    {s : ℝ} (hs : s ∈ Ioo (-(1 / 2) : ℝ) 0) (w5 : ω t = yy y ρ s) (w6 : ∀ u ∈ Ioo 0 t, ∃ u' ∈ Ioo u t, ω u' ∈ H)
    {R : Curve} (hR : R.Simple) (hR' : halfChord R) {l r q w : ℝ} (hl : l ∈ Ioo 0 t) (hr : r ∈ Ioo t 1) (hq : 0 ≤ q) (hqw : q < w) (hw : w ≤ 1)
    (e : (R.part q w).map f = B.part l r) : Calibrated f (fun z => tn F J y ρ z z) B R (Ioo l r) (Ioo q w) := by
  obtain ⟨hW, z0, -, -⟩ := path01_of hR hR'
  obtain ⟨β, hβ, -⟩ := chord_sec hR hR'
  obtain ⟨α, hα, -⟩ := chord_sec hB hB'
  have hRs : (R.part q w).trace ⊆ closure half := fun x hx => by
    rw [N15_1.trace_part R hq hqw.le hw] at hx
    exact hR'.2.2 (image_mono (Icc_subset_Icc hq hw) hx)
  have hl0 : 0 < l := hl.1
  have hr1 : r < 1 := hr.2
  obtain ⟨-, κ, k1, k2, k3, k4, k5⟩ := N72_6Fin.Car.exists_clock hR hB hq hqw.le hw hl0.le (hl.2.trans hr.1) hr1.le (hfc.mono hRs) e
  have hκm : ∀ o ∈ Icc q w, κ o ∈ Icc l r := fun o ho => ⟨k3 ▸ k2 ⟨le_rfl, hqw.le⟩ ho ho.1, k4 ▸ k2 ho ⟨hqw.le, le_rfl⟩ ho.2⟩
  -- the first time at the point
  set S := {o ∈ Icc q w | κ o = t} with hSd
  have hSc : IsCompact S := by
    have : S = Icc q w ∩ κ ⁻¹' {t} := rfl
    rw [this]; exact isCompact_Icc.of_isClosed_subset (k1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hSn : S.Nonempty := by
    obtain ⟨o, ho, h1⟩ := intermediate_value_Icc hqw.le k1 (show t ∈ Icc (κ q) (κ w) by rw [k3, k4]; exact ⟨hl.2.le, hr.1.le⟩)
    exact ⟨o, ho, h1⟩
  obtain ⟨u, ⟨hu, hut⟩, hmin⟩ := hSc.exists_isLeast hSn
  have hqu : q < u := lt_of_le_of_ne hu.1 fun h => by rw [← h, k3] at hut; exact hl.2.ne hut
  have huw : u < w := lt_of_le_of_ne hu.2 fun h => by rw [h, k4] at hut; exact hr.1.ne' hut
  have hu01 : u ∈ Ioo (0:ℝ) 1 := ⟨hq.trans_lt hqu, huw.trans_le hw⟩
  have hbef : ∀ o ∈ Ico q u, κ o < t := fun o ho => lt_of_le_of_ne (hut ▸ k2 ⟨ho.1, ho.2.le.trans hu.2⟩ hu ho.2.le) fun h =>
    (hmin ⟨⟨ho.1, ho.2.le.trans hu.2⟩, h⟩).not_gt ho.2
  have hpos : ∀ o ∈ Icc q w, 0 < κ o := fun o ho => hl0.trans_le (hκm o ho).1
  -- the points
  have hZ : ∀ o ∈ Ico (0:ℝ) 1, 0 ≤ (vl R o).im ∧ R.run o = pt (vl R o) := fun o ho => ⟨hW.up o ho, (pt_vl hR hR' ho).symm⟩
  have hqI : ∀ o ∈ Icc q u, o ∈ Ico (0:ℝ) 1 := fun o ho => ⟨hq.trans ho.1, ho.2.trans_lt hu01.2⟩
  have hqW : ∀ o ∈ Icc q u, o ∈ Icc q w := fun o ho => ⟨ho.1, ho.2.trans hu.2⟩
  have hFe : ∀ o ∈ Icc q u, F (yy y ρ (vl R o)) = F (ω (κ o)) := fun o ho => by
    have h1 := k5 o (hqW o ho)
    have h2 : κ o ∈ Ioc 0 t := ⟨hpos o (hqW o ho), by rcases ho.2.eq_or_lt with h | h; exacts [by rw [h, hut], (hbef o ⟨ho.1, h⟩).le]⟩
    rw [(hZ o (hqI o ho)).2, (hf _ (hZ o (hqI o ho)).1).2, (w3 _ h2).2] at h1
    exact (inv_injective (neg_injective (OnePoint.coe_injective h1))).symm
  have hYe : ∀ o ∈ Icc q u, ω (κ o) ∈ H → yy y ρ (vl R o) = ω (κ o) := fun o ho hH => by
    by_contra hne
    exact plate_ne h.plate (yy_up hρ (hZ o (hqI o ho)).1) hH hne (hFe o ho)
  have cZ : ContinuousOn (vl R) (Icc q u) := hW.cont.mono hqI
  have cY : ContinuousOn (fun o => yy y ρ (vl R o)) (Icc q u) := yy_cont.comp cZ fun o ho => (hZ o (hqI o ho)).1
  have c0 : ContinuousOn (fun o => ω (κ o)) (Icc q u) := w1.comp (k1.mono hqW) fun o ho =>
    ⟨hpos o (hqW o ho), by rcases ho.2.eq_or_lt with h | h; exacts [by rw [h, hut], (hbef o ⟨ho.1, h⟩).le]⟩
  -- good times near `u`
  have good : ∀ o ∈ Ico q u, ∃ o' ∈ Ioo o u, ω (κ o') ∈ H := fun o ho => by
    obtain ⟨v, hv, hvH⟩ := w6 (κ o) ⟨hpos o (hqW o ⟨ho.1, ho.2.le⟩), hbef o ho⟩
    obtain ⟨o', ho', h1⟩ := intermediate_value_Ioo ho.2.le (k1.mono fun x hx => ⟨ho.1.trans hx.1, hx.2.trans hu.2⟩) (show v ∈ Ioo (κ o) (κ u) by rw [hut]; exact hv)
    exact ⟨o', ho', by rw [h1]; exact hvH⟩
  have mu' : u ∈ Icc q u := ⟨hqu.le, le_rfl⟩
  have hYu : yy y ρ (vl R u) = yy y ρ s := by
    have h1 : {o ∈ Icc q u | yy y ρ (vl R o) = ω (κ o)} = Icc q u ∩ (fun o => yy y ρ (vl R o) - ω (κ o)) ⁻¹' {0} := by
      ext o; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero]; rfl
    have h2 : IsClosed {o ∈ Icc q u | yy y ρ (vl R o) = ω (κ o)} := by
      rw [h1]; exact (cY.sub c0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h3 : u ∈ closure {o ∈ Icc q u | yy y ρ (vl R o) = ω (κ o)} := Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨o', ho', hH⟩ := good (max q (u - ε)) ⟨le_max_left _ _, max_lt hqu (by linarith)⟩
      have ho2 : o' ∈ Icc q u := ⟨(le_max_left _ _).trans ho'.1.le, ho'.2.le⟩
      refine ⟨o', ⟨ho2, hYe o' ho2 hH⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right q (u - ε)).trans_lt ho'.1, ho'.2]
    rw [h2.closure_eq] at h3
    rw [h3.2, hut, w5]
  have hs' : |s| < 1 / 2 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs0 : 0 ≤ (s : ℂ).im := by simp
  have hZu : vl R u = s := yy_inj hρ (hZ u (hqI u mu')).1 hs0 hYu
  -- the time of the calibration
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, ∀ o ∈ Icc q u, |o - u| < η → ‖vl R o‖ < 1 / 2 := by
    have h1 : ‖vl R u‖ < 1 / 2 := by rw [hZu, Complex.norm_real]; exact hs'
    obtain ⟨η, hη, h2⟩ := Metric.continuousWithinAt_iff.1 (cZ u mu').norm (1 / 2 - ‖vl R u‖) (by linarith)
    exact ⟨η, hη, fun o ho hd => by
      have := h2 ho (by rw [Real.dist_eq]; exact hd)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2]⟩
  obtain ⟨v, hv, hvH⟩ := good (max q (u - η)) ⟨le_max_left _ _, max_lt hqu (by linarith)⟩
  have hvq : q < v := (le_max_left _ _).trans_lt hv.1
  have hvI : v ∈ Icc q u := ⟨hvq.le, hv.2.le⟩
  have hzv : vl R v ∈ H := by
    have h1 := hYe v hvI hvH
    refine lt_of_le_of_ne (hZ v (hqI v hvI)).1 fun h2 => ?_
    have h3 : vl R v = ((vl R v).re : ℂ) := Complex.ext rfl (by simp [← h2])
    have h4 : ‖vl R v‖ < 1 / 2 := hηb v hvI (by
      rw [abs_lt]; constructor <;> linarith [(le_max_right q (u - η)).trans_lt hv.1, hv.2])
    have h5 : |(vl R v).re| < 1 / 2 := (Complex.abs_re_le_norm _).trans_lt h4
    have h6 : 0 < (yy y ρ (vl R v)).im := by rw [h1]; exact hvH
    rw [yy_im, h3, (mu_real h5).1, mul_zero] at h6
    exact lt_irrefl _ h6
  have cR : ContinuousOn (vl R) (Ico 0 1) := hW.cont
  have hv01 : v ∈ Ioo (0:ℝ) 1 := ⟨hq.trans_lt hvq, hv.2.trans hu01.2⟩
  obtain ⟨δ₀, hδ₀, hδ₀b⟩ : ∃ δ > 0, ∀ o ∈ Ioo (v - δ) (v + δ), o ∈ Ioo q u ∧ vl R o ∈ H := by
    have h1 : ContinuousAt (vl R) v := cR.continuousAt (Ico_mem_nhds hv01.1 hv01.2)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((show ∀ᶠ o in 𝓝 v, o ∈ Ioo q u from Ioo_mem_nhds hvq hv.2).and
      (h1.eventually (N59_2Fin.isOpen_uh.mem_nhds hzv)))
    exact ⟨δ, hδ, fun o ho => h2 o (by rw [Real.ball_eq_Ioo]; exact ho)⟩
  -- the secants
  have hvB : ∀ o ∈ Icc q u, vl B (κ o) = -(F (yy y ρ (vl R o)))⁻¹ := fun o ho => by
    show value (B.run (κ o)) = _
    rw [k5 o (hqW o ho), (hZ o (hqI o ho)).2, (hf _ (hZ o (hqI o ho)).1).2]; rfl
  have hκI : ∀ o ∈ Icc q u, κ o ∈ Ico (0:ℝ) 1 := fun o ho => ⟨(hpos o (hqW o ho)).le, (hκm o (hqW o ho)).2.trans_lt hr1⟩
  have hstr : ∀ o ∈ Icc q u, ∀ o' ∈ Icc q u, vl R o ∈ H → o < o' → κ o < κ o' := fun o ho o' ho' hH hlt => by
    refine lt_of_le_of_ne (k2 (hqW o ho) (hqW o' ho') hlt.le) fun h1 => ?_
    have h2 : F (yy y ρ (vl R o')) = F (yy y ρ (vl R o)) := by rw [hFe o ho, hFe o' ho', h1]
    have h3 : yy y ρ (vl R o') = yy y ρ (vl R o) := by
      by_contra hne; exact plate_ne h.plate (yy_up hρ (hZ o' (hqI o' ho')).1) (yy_H hρ hH) hne h2
    exact hlt.ne' (hW.inj (hqI o' ho') (hqI o ho) (yy_inj hρ (hZ o' (hqI o' ho')).1 (hZ o (hqI o ho)).1 h3))
  have start : α (κ v) t = tn F J y ρ (vl R u) (vl R v) + β v u := by
    have h1 := track h j1 j2 j3 (b := vl B) hα.1 (path01_of hB hB').2.1 ht (hα.2.1 hB'.1 t ht) w1 w2
      (fun u hu => ⟨(w3 u hu).1, by show value (B.run u) = _; rw [(w3 u hu).2]; rfl⟩) w4 (by rw [w5, yy_im, (mu_real hs').1, mul_zero])
      (by rw [w5]; exact (hf s hs0).1) (κ v) ⟨hpos v (hqW v hvI), hbef v ⟨hvq.le, hv.2⟩⟩ hvH
    rw [h1, w5, ← hYe v hvI hvH, kap_tn hρ hs' hzv, real_end hR hR' hβ hs.2 hu01 hZu v ⟨hv01.1.le, hv.2⟩, hZu]
  set S₂ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (v - δ₀) (v + δ₀) ∧ p.1 < p.2 ∧ p.2 ≤ u} with hS₂
  have hS₂c : IsPreconnected S₂ := by
    refine Convex.isPreconnected fun p hp p' hp' a b ha hb hab => ⟨convex_Ioo _ _ hp.1 hp'.1 ha hb hab, ?_, ?_⟩
    · show a * p.1 + b * p'.1 < a * p.2 + b * p'.2
      rcases ha.eq_or_lt with h0 | h0
      · have : b = 1 := by linarith
        rw [← h0, this]; linarith [hp'.2.1]
      · nlinarith [mul_lt_mul_of_pos_left hp.2.1 h0, mul_le_mul_of_nonneg_left hp'.2.1.le hb]
    · show a * p.2 + b * p'.2 ≤ u
      calc a * p.2 + b * p'.2 ≤ a * u + b * u := add_le_add (mul_le_mul_of_nonneg_left hp.2.2 ha) (mul_le_mul_of_nonneg_left hp'.2.2 hb)
        _ = u := by rw [← add_mul, hab, one_mul]
  have m1 : ∀ p ∈ S₂, p.1 ∈ Icc q u ∧ vl R p.1 ∈ H := fun p hp => ⟨Ioo_subset_Icc_self (hδ₀b _ hp.1).1, (hδ₀b _ hp.1).2⟩
  have m2 : ∀ p ∈ S₂, p.2 ∈ Icc q u := fun p hp => ⟨(m1 p hp).1.1.trans hp.2.1.le, hp.2.2⟩
  have key : ∀ p ∈ S₂, α (κ p.1) (κ p.2) = tn F J y ρ (vl R p.2) (vl R p.1) + β p.1 p.2 := by
    have d1 : ContinuousOn (fun p : ℝ × ℝ => (κ p.1, κ p.2)) S₂ :=
      (k1.comp continuousOn_fst fun p hp => hqW _ (m1 p hp).1).prodMk (k1.comp continuousOn_snd fun p hp => hqW _ (m2 p hp))
    have d2 : ContinuousOn (fun p : ℝ × ℝ => (vl R p.2, vl R p.1)) S₂ :=
      (cZ.comp continuousOn_snd fun p hp => m2 p hp).prodMk (cZ.comp continuousOn_fst fun p hp => (m1 p hp).1)
    have d3 : ∀ p ∈ S₂, (κ p.1, κ p.2) ∈ secantDomain (Ico (0:ℝ) 1) := fun p hp =>
      ⟨hκI _ (m1 p hp).1, hκI _ (m2 p hp), hstr _ (m1 p hp).1 _ (m2 p hp) (m1 p hp).2 hp.2.1⟩
    have d4 : ∀ p ∈ S₂, p ∈ secantDomain (Ico (0:ℝ) 1) := fun p hp => ⟨hqI _ (m1 p hp).1, hqI _ (m2 p hp), hp.2.1⟩
    refine fun p hp => N5_3LiftBase.arg_lifts_eqOn hS₂c (f := fun p : ℝ × ℝ => vl B (κ p.2) - vl B (κ p.1)) (a := fun p => α (κ p.1) (κ p.2))
      (b := fun p => tn F J y ρ (vl R p.2) (vl R p.1) + β p.1 p.2) (hα.1.1.comp d1 d3) ?_ (fun p hp => hα.1.2 _ (d3 p hp)) (fun p hp => ?_)
      (z₀ := (v, u)) ⟨⟨by linarith, by linarith⟩, hv.2, le_rfl⟩ (by dsimp only; rw [hut]; exact start) hp
    · exact ((tn_cont h.plate j1 hρ fun z hz => (hf z hz).1).comp d2 fun p hp => ⟨(hZ _ (hqI _ (m2 p hp))).1, (m1 p hp).2⟩).add (hβ.1.1.mono d4)
    · rw [hvB _ (m1 p hp).1, hvB _ (m2 p hp)]
      exact tn_lift j2 hρ (hZ _ (hqI _ (m2 p hp))).1 (m1 p hp).2 (ne_of_H (hf _ (hZ _ (hqI _ (m2 p hp))).1).1) (ne_of_H (hf _ (up_sub (m1 p hp).2)).1)
        (hβ.1.2 _ (d4 p hp))
  -- the end
  have hκv0 : 0 < κ v := hpos v (hqW v hvI)
  have hκvt : κ v < t := hbef v ⟨hvq.le, hv.2⟩
  have hlv : l < κ v := by
    have h1 : v - δ₀ / 2 ∈ Ioo (v - δ₀) (v + δ₀) := ⟨by linarith, by linarith⟩
    obtain ⟨h2, h3⟩ := hδ₀b _ h1
    have h4 := hstr _ (Ioo_subset_Icc_self h2) v hvI h3 (by linarith)
    exact (k3 ▸ k2 ⟨le_rfl, hqw.le⟩ (hqW _ (Ioo_subset_Icc_self h2)) h2.1.le).trans_lt h4
  refine ⟨α, β, hα, hβ, κ v, ⟨hlv, hκvt.trans hr.1⟩, v, ⟨hvq, hv.2.trans huw⟩, (k5 v (hqW v hvI)).symm, fun ε hε => ?_⟩
  have cT : ContinuousAt (fun p : ℂ × ℂ => tn F J y ρ p.1 p.2) (vl R v, vl R v) := (tn_cont h.plate j1 hρ fun z hz => (hf z hz).1).continuousAt
    (mem_of_superset ((N59_2Fin.isOpen_uh.prod N59_2Fin.isOpen_uh).mem_nhds ⟨hzv, hzv⟩) fun p hp => ⟨up_sub hp.1, hp.2⟩)
  obtain ⟨η₂, hη₂, h1⟩ := Metric.continuousAt_iff.1 cT (ε / 2) (half_pos hε)
  obtain ⟨δ₁, hδ₁, h2⟩ := Metric.continuousAt_iff.1 (cR.continuousAt (Ico_mem_nhds hv01.1 hv01.2)) η₂ hη₂
  set δ := min (min δ₀ (min δ₁ η₂)) (min (κ v) (1 - κ v)) with hδ
  have hδp : 0 < δ := lt_min (lt_min hδ₀ (lt_min hδ₁ hη₂)) (lt_min hκv0 (by linarith [ht.2]))
  have e1 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : δ ≤ δ₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : δ ≤ η₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e4 : δ ≤ κ v := (min_le_right _ _).trans (min_le_left _ _)
  have e5 : δ ≤ 1 - κ v := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδp, fun a ha a' ha' o ho o' ho' g1 g2 z hz hzd => ?_⟩
  have ho2 : o' ∈ Ioo (v - δ) (v + δ) := ⟨ho.1.trans ho'.1, ho'.2⟩
  have ha2 : a' ∈ Ioo (κ v - δ) (κ v + δ) := ⟨ha.1.trans ha'.1, ha'.2⟩
  have hin : ∀ {o}, o ∈ Ioo (v - δ) (v + δ) → o ∈ Ioo (v - δ₀) (v + δ₀) := fun ho => ⟨by linarith [ho.1], by linarith [ho.2]⟩
  have same : ∀ {a o}, a ∈ Ioo (κ v - δ) (κ v + δ) → o ∈ Ioo (v - δ) (v + δ) → f (R.run o) = B.run a → a = κ o := fun {a o} ha ho g => by
    have h3 := Ioo_subset_Icc_self (hδ₀b o (hin ho)).1
    have h4 := hκI o h3
    exact hB ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨h4.1, h4.2.le⟩ (g.symm.trans (k5 o (hqW o h3)).symm)
  have hd : ∀ {o}, o ∈ Ioo (v - δ) (v + δ) → dist (vl R o) (vl R v) < η₂ := fun {o} ho => h2 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ho.1, ho.2])
  have g3 := key (o, o') ⟨hin ho, ho'.1, (hδ₀b o' (hin ho2)).1.2.le⟩
  dsimp only at g3
  rw [same ha ho g1, same ha2 ho2 g2, g3]
  have g4 := h1 (x := (vl R o', vl R o)) (by rw [Prod.dist_eq]; exact max_lt (hd ho2) (hd ho))
  have hzd' : dist z (vl R v) < η₂ := by rw [dist_eq_norm]; exact lt_of_lt_of_le hzd e3
  have g5 := h1 (x := (z, z)) (by rw [Prod.dist_eq]; exact max_lt hzd' hzd')
  dsimp only at g4 g5 ⊢
  rw [Real.dist_eq, abs_lt] at g4 g5
  rw [abs_lt]; constructor <;> linarith [g4.1, g4.2, g5.1, g5.2]

end IGBlueprint.Lib.N72_7Fin.Abt
