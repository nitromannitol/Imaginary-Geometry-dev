import IGBlueprint.Lib.N62_6FinQETrc
import IGBlueprint.Lib.N62_6FinGlu
import IGBlueprint.Lib.N27_1Q9

/-!
# Node 62.6, east: a stage launched from the corner and the line from the corner

`sector_pt`: what an eastern end chart does near its corner. `germ_step`: a good sample whose field, read in such a chart `E`, is the field of the line `Y`, follows `Y` near
the corner. The chart is chosen after the sample (`Marked`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Sym Follow hd lft)
open IGBlueprint.Lib.N65_1Fin (ctr ctrT ctr_sym)

variable {E : EndChart} {r : ℝ}

theorem closure_H : closure (H : Set ℂ) = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0

theorem base_pts {z : ℂ} (h : 0 ≤ z.im) (hz : ‖z‖ < r) : pt z ∈ EndChart.base r := mem_base (by rw [closure_H]; exact h) hz

/-- An eastern chart near its corner. -/
theorem sector_pt (h : E.sector r .right (pt 0)) {z : ℂ} (hz : 0 ≤ z.im) (hr : ‖z‖ < r) :
    E.f (pt z) = pt (E.coord z) ∧ (0 < z.im → 0 < (E.coord z).im) ∧ (z.im = 0 → (E.coord z).im = 0) := by
  have key : ∀ w : ℂ, E.f (pt z) = pt w → E.coord z = w := fun w hw => by
    show value (E.f (pt z)) = w
    rw [hw]; rfl
  rcases hz.eq_or_lt with h0 | h0
  · have hzr : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0.symm)
    have hreal : ∃ x : ℝ, E.f (pt z) = realPt x := by
      have hp : ¬ (pt 0 : Sph) = pole := OnePoint.coe_ne_infty _
      have h9 := h.2.2.2.2.2.2.2.2
      simp only [hp, ite_false] at h9
      rcases lt_trichotomy z.re 0 with h1 | h1 | h1
      · have h2 : -z.re < r := by
          have h3 := (Complex.abs_re_le_norm z).trans_lt hr
          linarith [neg_abs_le z.re]
        obtain ⟨x, -, h3⟩ := (h9 (-z.re) ⟨by linarith, h2⟩).2.1
        refine ⟨x, ?_⟩
        rw [h3, hzr]
        show E.f (pt ((z.re : ℝ):ℂ)) = E.f (pt (((-Side.right.sign * -z.re : ℝ)) : ℂ))
        rw [show -Side.right.sign * -z.re = z.re by simp [Side.sign]]
      · refine ⟨0, ?_⟩
        rw [hzr, h1]; exact h.2.1
      · have h2 : z.re < r := by
          have h3 := (Complex.abs_re_le_norm z).trans_lt hr
          linarith [le_abs_self z.re]
        obtain ⟨x, -, h3⟩ := (h9 z.re ⟨h1, h2⟩).1
        refine ⟨x, ?_⟩
        rw [h3, hzr]
        show E.f (pt ((z.re : ℝ):ℂ)) = E.f (pt (((Side.right.sign * z.re : ℝ)) : ℂ))
        rw [show Side.right.sign * z.re = z.re by simp [Side.sign]]
    obtain ⟨x, hx⟩ := hreal
    have h4 := key _ hx
    exact ⟨by rw [h4]; exact hx, fun h5 => absurd h5 (by rw [← h0]; exact lt_irrefl _), fun _ => by rw [h4, Complex.ofReal_im]⟩
  · obtain ⟨w, hw, h1⟩ := h.2.2.2.2.2.2.1 ⟨z, ⟨h0, by rwa [mem_ball_zero_iff]⟩, rfl⟩
    have h2 := key w h1.symm
    refine ⟨by rw [h2]; exact h1.symm, fun _ => by rw [h2]; exact hw, fun h3 => absurd h3 h0.ne'⟩

/-- The chart seen through a centred scaling, as a symmetric chart. -/
theorem sector_sym (h : E.sector r .right (pt 0)) {l : ℝ} (hl : 0 < l) (hlr : 4 * l < r) :
    ∃ L θ, Sym L θ ∧ (∀ w : ℂ, 0 ≤ w.im → ‖w‖ < 1 → L w = E.coord (l * w)) ∧ ∀ w ∈ halfDisk 1, (θ w).im = E.arg (l * w) := by
  have hr0 := h.1
  -- a ball around `l` which contains the corner
  have hsub : ball ((l:ℝ):ℂ) (2*l) ⊆ {z : ℂ | ‖z‖ < r} := fun z hz => by
    have h1 := norm_sub_norm_le z (l:ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hl.le] at h1
    have h2 := mem_ball_iff_norm.1 hz
    show ‖z‖ < r; linarith
  have hsubH : H ∩ ball ((l:ℝ):ℂ) (2*l) ⊆ halfDisk r := fun z hz => ⟨hz.1, mem_ball_zero_iff.2 (hsub hz.2)⟩
  have hf := fun z (hz : z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball ((l:ℝ):ℂ) (2*l)) => sector_pt h hz.1 (hsub hz.2)
  have hc : ContinuousOn E.coord ({z | 0 ≤ z.im} ∩ ball ((l:ℝ):ℂ) (2*l)) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z => E.f (pt z)) ({z | 0 ≤ z.im} ∩ ball ((l:ℝ):ℂ) (2*l)) z :=
      (h.2.2.1 _ (base_pts hz.1 (hsub hz.2))).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => base_pts hw.1 (hsub hw.2)
    exact (N4_5.continuousAt_value (by show E.f (pt z) ≠ pole; rw [(hf z hz).1]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt h1
  have hi : InjOn E.coord ({z | 0 ≤ z.im} ∩ ball ((l:ℝ):ℂ) (2*l)) := fun z hz w hw e =>
    OnePoint.coe_injective (h.2.2.2.1 (base_pts hz.1 (hsub hz.2)) (base_pts hw.1 (hsub hw.2)) ((hf z hz).1.trans ((congrArg pt e).trans (hf w hw).1.symm)))
  have hlift := h.2.2.2.2.2.2.2.1
  have hA0 := (h.2.2.2.2.2.2.2.2 l ⟨hl, by linarith⟩).2.2
  rw [show Side.right.sign * l = l by simp [Side.sign]] at hA0
  obtain ⟨L, θ, S, h1, h2⟩ := exists_sym (F := E.coord) (y := l) (R := 2*l) (A := E.arg) (by linarith) (h.2.2.2.2.2.1.mono hsubH) hc
    (fun z hz h0 => (sector_pt h h0.ge (hsub hz)).2.2 h0) (fun z hz h0 => (sector_pt h h0.le (hsub hz)).2.1 h0) hi
    ⟨hlift.1.mono hsubH, fun z hz => hlift.2 z (hsubH hz)⟩ (hA0.mono_left (nhdsWithin_mono _ hsubH))
  have hu : (-1/2 : ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hab : 1 - |(-1/2 : ℝ)| = 1/2 := by rw [abs_of_neg (by norm_num)]; norm_num
  have e : ∀ w : ℂ, ((l:ℝ):ℂ) + ((2*l : ℝ):ℂ) * (((-1/2 : ℝ):ℂ) + ((1 - |(-1/2 : ℝ)| : ℝ):ℂ)*w) = l * w := fun w => by rw [hab]; push_cast; ring
  have e0 : E.coord 0 = 0 := by show value (E.f (pt 0)) = 0; rw [h.2.1]; rfl
  have hin : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < 1 → 0 ≤ (((-1/2 : ℝ):ℂ) + ((1 - |(-1/2 : ℝ)| : ℝ):ℂ)*w).im ∧ ‖((-1/2 : ℝ):ℂ) + ((1 - |(-1/2 : ℝ)| : ℝ):ℂ)*w‖ < 1 := fun w hw hw1 =>
    ⟨by rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]; exact mul_nonneg (N65_1Fin.gap_pos hu).le hw,
      mem_ball_zero_iff.1 (N65_1Fin.gap_maps hu (mem_ball_zero_iff.2 hw1))⟩
  refine ⟨ctr L (-1/2), ctrT θ (-1/2), ctr_sym S hu, fun w hw hw1 => ?_, fun w hw => ?_⟩
  · have a1 := h1 _ (hin w hw hw1).1 (hin w hw hw1).2
    have a2 := h1 _ (hin 0 le_rfl (by simp)).1 (hin 0 le_rfl (by simp)).2
    rw [e] at a1 a2
    rw [show ((l:ℝ):ℂ) * 0 = 0 from mul_zero _, e0, show ((-1/2 : ℝ):ℂ) + ((1 - |(-1/2 : ℝ)| : ℝ):ℂ)*0 = ((-1/2 : ℝ):ℂ) by rw [mul_zero, add_zero]] at a2
    show L _ - L _ = _
    rw [← a1, eq_neg_of_add_eq_zero_right a2]; ring
  · have a1 := h2 (((-1/2 : ℝ):ℂ) + ((1 - |(-1/2 : ℝ)| : ℝ):ℂ)*w) ⟨by
      show 0 < (((-1/2 : ℝ):ℂ) + ((1 - |(-1/2 : ℝ)| : ℝ):ℂ)*w).im
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]; exact mul_pos (N65_1Fin.gap_pos hu) hw.1, N65_1Fin.gap_maps hu hw.2⟩
    rw [e] at a1
    show (θ _ + ((Real.log _ : ℝ):ℂ)).im = _
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact a1

variable {k : ℝ} {U : Set (Word × (Curve × HField))} {w w' : Word} {B Y : Curve} {g g' : HField} {R : ℝ}

/-- **A stage from the corner follows the line from the corner.** -/
theorem germ_step (hU : Marked k U) (h : E.sector r .right (pt 0)) (hB : (w, (B, g)) ∈ U) (hY : (w', (Y, g')) ∈ U) (hY1 : Y.run 1 = pole) (hR : 0 < R)
    (hf : ∀ l > 0, l < R → l < r → pullAdd (hCap 1) (fun z => (l:ℂ) * z) (fun _ => 0) (E.pull k r g) = pullAdd (hCap 1) (fun z => (l:ℂ) * z) (fun _ => 0) g')
    {T : ℝ} (hT : 0 < T) :
    ∃ u ∈ Ioo (0:ℝ) 1, u < T ∧ B.run '' Icc 0 u ⊆ E.f '' (pt '' hdat 0 R) ∩ E.f '' EndChart.base r ∧ ∃ t < 1, 0 < t ∧ Lk (E.inv r ∘ B.run) Y.run 0 0 u t := by
  have gB := (hU.2.1 _ hB).1
  have gY := (hU.2.1 _ hY).1
  have hr0 := h.1
  set l := min (r/8) (R/2) with hl
  have hl0 : 0 < l := lt_min (by linarith) (by linarith)
  have hlr : 4 * l < r := by linarith [min_le_left (r/8) (R/2)]
  have hlR : l < R := by linarith [min_le_right (r/8) (R/2)]
  obtain ⟨L, θ, S, h1, h2⟩ := sector_sym h hl0 hlr
  have S' := N63_6Fin.scale_sym hl0
  have hcap : ∀ ρ, points (hCap ρ) = halfDisk ρ := fun ρ => cap_pts' ρ
  have hj : Differentiable ℂ fun z : ℂ => (l:ℂ) * z := by fun_prop
  have hji : InjOn (fun z : ℂ => (l:ℂ) * z) (points (hCap 1)) := fun a _ b _ e => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hl0.ne') e
  have hln : ∀ z : ℂ, ‖z‖ < 1 → ‖(l:ℂ) * z‖ < r := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]; nlinarith [norm_nonneg z]
  have him : ∀ z : ℂ, ((l:ℂ) * z).im = l * z.im := fun z => Complex.im_ofReal_mul _ _
  have hjm : MapsTo (fun z : ℂ => (l:ℂ) * z) (points (hCap 1)) (points (hCap r)) := by
    rw [hcap, hcap]
    exact fun z hz => ⟨by show 0 < ((l:ℂ) * z).im; rw [him]; exact mul_pos hl0 hz.1, mem_ball_zero_iff.2 (hln z (mem_ball_zero_iff.1 hz.2))⟩
  have hsec := h.2.2.2.2.2
  -- the two fields in the two charts
  have e1 : coordField (hCap 1) L (fun u => (θ u).im) (chi k) g = pullAdd (hCap 1) (fun z => (l:ℂ) * z) (fun _ => 0) (E.pull k r g) := by
    have hEi : InjOn E.coord (points (hCap r)) := by
      rw [hcap]
      intro z hz z' hz' e
      have b1 := sector_pt h (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2)
      have b2 := sector_pt h (le_of_lt hz'.1) (mem_ball_zero_iff.1 hz'.2)
      exact OnePoint.coe_injective (h.2.2.2.1 (base_pts (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2)) (base_pts (le_of_lt hz'.1) (mem_ball_zero_iff.1 hz'.2)) (b1.1.trans ((congrArg pt e).trans b2.1.symm)))
    unfold EndChart.pull coordField
    rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hCap r) (W := hCap 1) (by rw [hcap]; exact hsec.1) hEi (by
        rw [hcap]; exact fun z hz => (sector_pt h (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2)).2.1 hz.1) (by rw [hcap]; exact continuousOn_const.mul hsec.2.2.1.1)
        hj.differentiableOn hji hjm continuousOn_const]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) fun z hz => ?_
    · rw [hcap] at hz; exact h1 z (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2)
    · rw [hcap] at hz
      show -chi k * (θ z).im = -chi k * E.arg (l * z) + 0
      rw [h2 z hz, add_zero]
  have e2 : coordField (hCap 1) (fun z => (l:ℂ) * z) (fun _ => ((Real.log l : ℂ)).im) (chi k) g' = pullAdd (hCap 1) (fun z => (l:ℂ) * z) (fun _ => 0) g' := by
    unfold coordField
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z _ => rfl) fun z _ => ?_
    show -chi k * ((Real.log l : ℝ):ℂ).im = 0
    rw [Complex.ofReal_im, mul_zero]
  have hfol := (hU.2.2 _ hB _ hY L θ _ _ 0 S S' (by
    rw [N25_2Pin.shift_zero]
    show coordField _ _ _ _ g = coordField _ _ _ _ g'
    rw [e1, e2, hf l hl0 hlR (by linarith)])).2 rfl (1/2) ⟨by norm_num, by norm_num⟩
  -- the chart back
  have hψ : ∀ z ∈ hd (1/2), E.inv r (pt (L z)) = pt ((l:ℂ) * z) := fun z hz => by
    have hz1 : ‖z‖ < 1 := hz.2.trans_lt (by norm_num)
    have hz0 : 0 ≤ ((l:ℂ) * z).im := by rw [him]; exact mul_nonneg hl0.le hz.1
    rw [h1 z hz.1 hz1, ← (sector_pt h hz0 (hln z hz1)).1]
    exact inv_of h.2.2.2.1 (base_pts hz0 (hln z hz1))
  -- a neighbourhood of the corner
  set O : Set Sph := (fun u => pt (L u)) '' hd (1/2) with hO
  have hON : O ∈ 𝓝[closure half] (pt 0) := by
    have hc := cont_inv h.2.2.1 h.2.2.2.1
    have hm0 : pt 0 ∈ E.f '' EndChart.base r := ⟨pt 0, zero_base hr0, h.2.1⟩
    have hi0 : E.inv r (pt 0) = pt 0 := by
      have := inv_of h.2.2.2.1 (zero_base hr0)
      rwa [h.2.1] at this
    have h3 : pt '' ball (0:ℂ) (l/2) ∈ 𝓝 (E.inv r (pt 0)) := by
      rw [hi0]
      exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (by linarith), rfl⟩
    have h4 := hc _ hm0 h3
    have h5 : 𝓝[closure half] (pt 0) ≤ 𝓝[E.f '' EndChart.base r] (pt 0) := le_inf nhdsWithin_le_nhds (le_principal_iff.2 h.2.2.2.2.1)
    filter_upwards [h5 h4, h.2.2.2.2.1] with p hp hp'
    obtain ⟨q, hq, rfl⟩ := hp'
    have hp2 : E.inv r (E.f q) ∈ pt '' ball (0:ℂ) (l/2) := hp
    rw [inv_of h.2.2.2.1 hq] at hp2
    obtain ⟨z, hz, rfl⟩ := hp2
    have hz' : 0 ≤ z.im := by
      obtain ⟨z', hz', e⟩ := hq
      have hcl : z' ∈ closure (H : Set ℂ) := closure_mono inter_subset_left hz'
      rw [closure_H] at hcl
      rw [← OnePoint.coe_injective e]; exact hcl
    have hlC : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
    have hzn : ‖z‖ < l/2 := mem_ball_zero_iff.1 hz
    have q1 : 0 ≤ (z/(l:ℂ)).im := by rw [Complex.div_ofReal_im]; exact div_nonneg hz' hl0.le
    have q2 : ‖z/(l:ℂ)‖ ≤ 1/2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl0.le, div_le_iff₀ hl0]; linarith
    refine ⟨z/(l:ℂ), ⟨q1, q2⟩, ?_⟩
    show pt (L (z/(l:ℂ))) = E.f (pt z)
    rw [h1 _ q1 (q2.trans_lt (by norm_num)), mul_div_cancel₀ _ hlC]
    exact (sector_pt h hz' (by linarith)).1.symm
  -- a time up to which the stage stays there
  obtain ⟨u, hu, huT, huO⟩ : ∃ u ∈ Ioo (0:ℝ) 1, u < T ∧ B.run '' Icc 0 u ⊆ O := by
    have h3 : B.run 0 = pt 0 := gB.start
    have h4 : Tendsto B.run (𝓝[Icc 0 1] 0) (𝓝[closure half] (B.run 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨(run_c B).continuousAt.continuousWithinAt, eventually_mem_nhdsWithin.mono fun s hs => gB.upper ⟨s, hs, rfl⟩⟩
    rw [← h3] at hON
    obtain ⟨ε, hε, h5⟩ := Metric.mem_nhdsWithin_iff.1 (h4 hON)
    have m1 : 0 < min (min ε 1) T := lt_min (lt_min hε one_pos) hT
    refine ⟨min (min ε 1) T / 2, ⟨by linarith, ?_⟩, by linarith [min_le_right (min ε 1) T], ?_⟩
    · linarith [min_le_left (min ε 1) T, min_le_right ε 1]
    · rintro _ ⟨s, hs, rfl⟩
      refine h5 ⟨?_, hs.1, ?_⟩
      · rw [mem_ball_zero_iff, Real.norm_of_nonneg hs.1]; linarith [hs.2, min_le_left (min ε 1) T, min_le_left ε 1]
      · linarith [hs.2, min_le_left (min ε 1) T, min_le_right ε 1]
  obtain ⟨t, ht, hl'⟩ := follow_lk S S' (by norm_num) hfol hψ ⟨hu.1.le, hu.2.le⟩ huO
  have hbase : ∀ z ∈ hd (1/2), pt (L z) = E.f (pt ((l:ℂ) * z)) ∧ pt ((l:ℂ) * z) ∈ EndChart.base r ∧ (l:ℂ) * z ∈ hdat 0 R := fun z hz => by
    have hz1 : ‖z‖ < 1 := hz.2.trans_lt (by norm_num)
    have hz0 : 0 ≤ ((l:ℂ) * z).im := by rw [him]; exact mul_nonneg hl0.le hz.1
    refine ⟨by rw [h1 z hz.1 hz1]; exact (sector_pt h hz0 (hln z hz1)).1.symm, base_pts hz0 (hln z hz1), hz0, ?_⟩
    rw [Complex.ofReal_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]; nlinarith [norm_nonneg z]
  refine ⟨u, hu, huT, ?_, t, ?_, ?_, hl'⟩
  · rintro _ hp
    obtain ⟨z, hz, rfl⟩ := huO hp
    obtain ⟨b1, b2, b3⟩ := hbase z hz
    show pt (L z) ∈ _
    rw [b1]
    exact ⟨⟨_, ⟨_, b3, rfl⟩, rfl⟩, ⟨_, b2, rfl⟩⟩
  · refine lt_of_le_of_ne ht.2 fun h3 => ?_
    obtain ⟨z, hz, e⟩ := huO ⟨u, ⟨hu.1.le, le_rfl⟩, rfl⟩
    have h4 := hl'.top
    rw [h3, hY1, Function.comp_apply, ← e, hψ z hz] at h4
    exact OnePoint.coe_ne_infty _ h4
  · refine lt_of_le_of_ne ht.1 fun h3 => hu.1.ne' ?_
    have h4 : E.inv r (B.run u) = E.inv r (B.run 0) := hl'.top.trans ((congrArg Y.run h3.symm).trans hl'.bot.symm)
    obtain ⟨z, hz, e⟩ := huO ⟨u, ⟨hu.1.le, le_rfl⟩, rfl⟩
    obtain ⟨z', hz', e'⟩ := huO ⟨0, ⟨le_rfl, hu.1.le⟩, rfl⟩
    rw [← e, ← e', hψ z hz, hψ z' hz'] at h4
    refine gB.simple ⟨hu.1.le, hu.2.le⟩ ⟨le_rfl, zero_le_one⟩ ?_
    rw [← e, ← e']
    show pt (L z) = pt (L z')
    rw [(hbase z hz).1, (hbase z' hz').1, h4]

end IGBlueprint.Lib.N62_6Fin
