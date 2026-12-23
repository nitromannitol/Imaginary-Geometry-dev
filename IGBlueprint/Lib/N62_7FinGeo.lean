import IGBlueprint.Lib.N62_7FinDefs
import IGBlueprint.Lib.N59_2FinStem
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N31_6

/-!
# Node 62.7: the slit chart of a landed curve

`Slit.hy`: the slit chart is the hydrodynamic chart of a hull. `Slit.surj_real`: every genuine point is a value at a real
point. `Slit.bank_mem`: the values on the two banks lie on the curve. `Slit.out_real`: beyond the corners the values are real.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin
open InteractingSLE (IsHPHull fillH)
open InteractingSLE.HalfPlaneSep

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ}

namespace Slit

theorem run_half (S : Slit A z x e p) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : A.run s ∈ half := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, show A.run 0 = pt z from S.start]; exact ⟨z, S.seed, rfl⟩
  · exact S.inner ⟨s, ⟨h, hs.2⟩, rfl⟩

theorem run_one (S : Slit A z x e p) : A.run 1 = realPt x := S.finish

theorem real_notMem_half (y : ℝ) : realPt y ∉ half := fun h => by
  have := mem_half.1 h; simp at this

theorem run_real (S : Slit A z x e p) {s : ℝ} (hs : s ∈ unitInterval) {y : ℝ} (h : A.run s = realPt y) :
    s = 1 ∧ y = x := by
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1, S.run_one] at h; exact ⟨h1, (N43_3Fin.realPt_injective h).symm⟩
  · exact absurd (h ▸ S.run_half ⟨hs.1, h1⟩) (real_notMem_half y)

theorem trace_sub (S : Slit A z x e p) : A.trace ⊆ closure half \ {pole} := by
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1, S.run_one]
    exact ⟨pt_mem_closure (by simp), fun h => OnePoint.coe_ne_infty _ h⟩
  · have h2 := S.run_half ⟨hs.1, h1⟩
    refine ⟨subset_closure h2, ?_⟩
    intro h
    obtain ⟨w, -, hw⟩ := h2
    rw [mem_singleton_iff] at h
    rw [h] at hw
    exact OnePoint.coe_ne_infty _ hw

theorem hy (S : Slit A z x e p) : HydroAt A.halfCut 1 := by
  have h := S.trace_sub
  have hr : A.rev.trace ⊆ closure half \ {pole} := by rw [N14_1.trace_rev_eq]; exact h
  have h0 : (value A.rev.start).im = 0 := by
    rw [N31_6.start_rev, S.finish]; show ((x : ℂ)).im = 0; simp
  have hK := (hydroAt_of hr h0).hull
  have e1 : A.rev.finiteTrace = A.finiteTrace := by unfold Curve.finiteTrace; rw [N14_1.trace_rev_eq]
  rw [Kf_eq hr, e1, ← Kf_eq h] at hK
  have hext : A.halfCut.exterior 1 = QuantumZipper.H \ N29_4Fin.Kf A.halfCut 1 := by
    unfold HalfPath.exterior HalfPath.track
    exact Hydro.diff_epsilon_isFilling (N29_3.isCompact_image (continuous_eta h) 1)
  refine ⟨hK, hext, ?_⟩
  have h2 : Hydro.IsHydro (A.halfCut.exterior 1) (A.halfCut.cap 1) (A.halfCut.f 1) := S.hydro
  rwa [hext] at h2

theorem f_pole (S : Slit A z x e p) : A.hydroChart pole = pole := S.hy.hydro.2.1

theorem f_pt (S : Slit A z x e p) {v : ℂ} (hv : 0 ≤ v.im) : A.hydroChart (pt v) = pt (hf A v) := hydroChart_pt S.hy hv

theorem f_real (S : Slit A z x e p) (v : ℝ) : A.hydroChart (realPt v) = pt (hf A v) := S.f_pt (by simp)

theorem cont (S : Slit A z x e p) : ContinuousOn (hf A) Hc := cont_at S.hy

theorem contF (S : Slit A z x e p) : ContinuousOn A.hydroChart (closure half) := S.hy.hydro.1.2

theorem bij (S : Slit A z x e p) : BijOn (hf A) H (ext A) := by
  rw [← ext_eq S.trace_sub]; exact (conf_at S.hy).2

theorem bdd (S : Slit A z x e p) : ∃ M : ℝ, ∀ v ∈ Hc, ‖hf A v - v‖ ≤ M := by
  obtain ⟨M, hM⟩ := bdd_at S.hy
  refine ⟨M, fun v hv => ?_⟩
  have : (𝓝[H] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh hv)
  have h1 : Tendsto (fun w => ‖hf A w - w‖) (𝓝[H] v) (𝓝 ‖hf A v - v‖) :=
    (((S.cont v hv).tendsto.mono_left (nhdsWithin_mono _ H_sub)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with w hw using hM w hw

theorem ext_sub_H (S : Slit A z x e p) : ext A ⊆ H \ A.finiteTrace := ext_sub S.trace_sub

theorem real_notMem (S : Slit A z x e p) (y : ℝ) : hf A y ∉ ext A := by
  intro h
  have hK := S.hy.hull
  rw [← ext_eq S.trace_sub] at h
  have hc : ContinuousAt (N29_4Fin.Gf A.halfCut 1) (hf A y) :=
    ((mapOut_at S.hy).1.1.continuousOn).continuousAt (hK.isOpen.mem_nhds h)
  have h0 : Tendsto (hf A) (𝓝[H] (y : ℂ)) (𝓝 (hf A y)) :=
    (S.cont y (ofReal_mem_Hc y)).tendsto.mono_left (nhdsWithin_mono _ H_sub)
  have h1 := hc.tendsto.comp h0
  have h2 : Tendsto (fun w => N29_4Fin.Gf A.halfCut 1 (hf A w)) (𝓝[H] (y : ℂ)) (𝓝 (y : ℂ)) := by
    refine Tendsto.congr' ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with w hw using (Gf_f S.hy hw).symm
  have := neBot_uh y
  have h3 := tendsto_nhds_unique h1 h2
  obtain ⟨w, hw, hw'⟩ := (conf_at S.hy).2.surjOn h
  have h4 : N29_4Fin.Gf A.halfCut 1 (hf A y) = w := by
    rw [← hw']; exact Gf_f S.hy hw
  rw [h4] at h3
  have h5 : (0 : ℝ) < w.im := hw
  rw [h3] at h5; simp at h5

theorem trace_real (S : Slit A z x e p) {w : ℂ} (hw : w ∈ A.finiteTrace) (h : w.im = 0) : w = x := by
  obtain ⟨s, hs, h1⟩ := hw
  have e1 : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
  rw [e1] at h1 ⊢
  rw [(S.run_real hs h1).2]

/-- Every genuine point is a limit of the exterior. -/
theorem real_closure (S : Slit A z x e p) {w : ℝ} (hw : w ≠ x) : (w : ℂ) ∈ closure (ext A) := by
  have hT := isCompact_slit S.trace_sub
  obtain ⟨σ, hσ, hσw⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * w < σ * x := by
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨1, by simp, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  set C : Set ℂ := {v | σ * v.re ≤ σ * w ∧ v.im = 0}
  have hC : IsClosed C := (isClosed_le (continuous_const.mul Complex.continuous_re) continuous_const).inter
    (isClosed_eq Complex.continuous_im continuous_const)
  have hdis : Disjoint A.finiteTrace C := by
    rw [Set.disjoint_left]
    rintro v hv ⟨h1, h2⟩
    rw [S.trace_real hv h2] at h1
    simp only [Complex.ofReal_re] at h1
    linarith
  obtain ⟨δ, hδ, hD⟩ := hdis.exists_thickenings hT hC
  set X : Set ℂ := {v | σ * v.re ≤ σ * w ∧ 0 < v.im ∧ v.im < δ}
  have hX : X ⊆ H \ A.finiteTrace := by
    rintro v ⟨h1, h2, h3⟩
    refine ⟨h2, fun hv => Set.disjoint_left.1 hD (self_subset_thickening hδ _ hv) ?_⟩
    refine mem_thickening_iff.2 ⟨(v.re : ℂ), ⟨by simpa using h1, by simp⟩, ?_⟩
    rw [Complex.dist_eq]
    have : v - v.re = ((v.im : ℝ) : ℂ) * Complex.I := Complex.ext (by simp) (by simp)
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
    exact h3
  have hXp : IsPreconnected X := by
    refine Convex.isPreconnected ?_
    rintro a ⟨a1, a2, a3⟩ b ⟨b1, b2, b3⟩ s t hs ht hst
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      have : σ * (s * a.re + t * b.re) = s * (σ * a.re) + t * (σ * b.re) := by ring
      rw [this]
      calc _ ≤ s * (σ * w) + t * (σ * w) := add_le_add (mul_le_mul_of_nonneg_left a1 hs) (mul_le_mul_of_nonneg_left b1 ht)
        _ = σ * w := by rw [← add_mul, hst, one_mul]
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      rcases hs.eq_or_lt with h | h
      · rw [← h] at hst ⊢; rw [show t = 1 by linarith]; simpa using b2
      · nlinarith
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      rcases hs.eq_or_lt with h | h
      · rw [← h] at hst ⊢; rw [show t = 1 by linarith]; simpa using b3
      · nlinarith
  have hXu : ¬ Bornology.IsBounded X := by
    intro hb
    obtain ⟨R, hR⟩ := hb.exists_norm_le
    set v : ℂ := ⟨w - σ * (|w| + |R| + 1), δ / 2⟩
    have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    have hv : v ∈ X := by
      refine ⟨?_, by show 0 < δ / 2; linarith, by show δ / 2 < δ; linarith⟩
      show σ * (w - σ * (|w| + |R| + 1)) ≤ σ * w
      have : σ * (w - σ * (|w| + |R| + 1)) = σ * w - (σ * σ) * (|w| + |R| + 1) := by ring
      rw [this, hσ2]
      have := abs_nonneg w; have := abs_nonneg R; linarith
    have h1 := (Complex.abs_re_le_norm v).trans (hR v hv)
    have h2 : |σ * (|w| + |R| + 1)| - |w| ≤ |v.re| := by
      show _ ≤ |w - σ * (|w| + |R| + 1)|
      have := abs_sub_abs_le_abs_sub (σ * (|w| + |R| + 1)) w
      rwa [abs_sub_comm] at this
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)] at h2
    have := le_abs_self R
    linarith
  have hXe : X ⊆ ext A := subset_H_diff_fillH_of_not_isBounded hT.isClosed hXp hXu hX
  refine closure_mono hXe (Metric.mem_closure_iff.2 fun ε hε => ?_)
  refine ⟨⟨w, min (δ / 2) (ε / 2)⟩, ⟨le_rfl, by show 0 < min _ _; positivity, ?_⟩, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith)
  · rw [Complex.dist_eq]
    have : (w : ℂ) - ⟨w, min (δ / 2) (ε / 2)⟩ = ((-min (δ / 2) (ε / 2) : ℝ) : ℂ) * Complex.I :=
      Complex.ext (by simp) (by simp)
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    exact (min_le_right _ _).trans_lt (by linarith)

/-- **Every genuine point is a value at a real point.** -/
theorem surj_real (S : Slit A z x e p) {w : ℝ} (hw : w ≠ x) : ∃ v : ℝ, hf A v = w := by
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (S.real_closure hw)
  choose v hv hvu using fun n => S.bij.surjOn (hu n)
  obtain ⟨M, hM⟩ := S.bdd
  obtain ⟨R, hR⟩ := hut.norm.bddAbove_range
  have hb : ∀ n, v n ∈ closedBall (0 : ℂ) (R + M) ∩ Hc := fun n => by
    refine ⟨?_, H_sub (hv n)⟩
    rw [mem_closedBall_zero_iff]
    have h1 := hM _ (H_sub (hv n))
    rw [hvu] at h1
    have h2 : ‖u n‖ ≤ R := hR ⟨n, rfl⟩
    calc ‖v n‖ = ‖u n - (u n - v n)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 h1)
  have hK : IsCompact (closedBall (0 : ℂ) (R + M) ∩ Hc) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq hb
  have h1 : Tendsto (fun n => hf A (v (φ n))) atTop (𝓝 (hf A a)) :=
    (S.cont a ha.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => (hb _).2⟩)
  have h2 : hf A a = w := by
    refine tendsto_nhds_unique h1 ?_
    simp only [hvu]
    exact hut.comp hφ.tendsto_atTop
  rcases (show 0 ≤ a.im from ha.2).eq_or_lt with h3 | h3
  · refine ⟨a.re, ?_⟩
    rw [show ((a.re : ℝ) : ℂ) = a from Complex.ext (by simp) (by simp [← h3])]
    exact h2
  · have h4 := (S.ext_sub_H (S.bij.mapsTo h3)).1
    rw [h2] at h4
    have h5 : (0 : ℝ) < ((w : ℂ)).im := h4
    simp at h5

theorem line_trace (a b : ℝ) : (linePiece a b).trace = realPt '' uIcc a b := by
  obtain ⟨q, hq, hqu⟩ := N43_3Fin.line_eq a b
  rw [hq, N19_2.trace_ofRaw]
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    rw [hqu]
    refine ⟨_, ?_, rfl⟩
    have h1 := (convex_uIcc a b) left_mem_uIcc right_mem_uIcc (sub_nonneg.2 u.2.2) u.2.1 (by ring)
    have e : a + (u : ℝ) * (b - a) = (1 - (u : ℝ)) • a + (u : ℝ) • b := by simp only [smul_eq_mul]; ring
    rw [e]; exact h1
  · rintro ⟨r, hr, rfl⟩
    rw [← segment_eq_uIcc, segment_eq_image'] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    exact ⟨⟨t, ht⟩, by rw [hqu]; simp⟩

theorem realPt_closure (v : ℝ) : realPt v ∈ closure half := pt_mem_closure (by simp)

/-- The values on a bank lie on the curve. -/
theorem bank_mem (S : Slit A z x e p) (s : Side) {v : ℝ} (hv : v ∈ uIcc p (e s)) : A.hydroChart (realPt v) ∈ A.trace := by
  obtain ⟨t, ht, h⟩ := S.bank s
  have hK : IsCompact (realPt '' uIcc p (e s)) := isCompact_uIcc.image N43_3Fin.continuous_realPt
  obtain ⟨-, -, h1⟩ := map_facts' hK (c := linePiece p (e s)) (f := A.hydroChart) (line_trace _ _).subset
    (S.contF.mono (by rintro _ ⟨r, -, rfl⟩; exact realPt_closure r))
  have h2 : A.hydroChart (realPt v) ∈ ((linePiece p (e s)).map A.hydroChart).trace := by
    rw [h1, line_trace]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  rw [← h, N15_1.trace_part A ht.1 ht.2 le_rfl] at h2
  exact image_mono (Icc_subset_Icc ht.1 le_rfl) h2

theorem corner (S : Slit A z x e p) (v : ℝ) : A.hydroChart (realPt v) = realPt x ↔ v = e .left ∨ v = e .right := by
  have := Set.ext_iff.1 S.tip v
  simpa using this

theorem mem_inner (S : Slit A z x e p) {v : ℝ} (hv : v ∈ Icc (e .left) (e .right)) : ∃ s, v ∈ uIcc p (e s) := by
  rcases le_total v p with h | h
  · exact ⟨.left, by rw [uIcc_of_ge S.mid.1.le]; exact ⟨hv.1, h⟩⟩
  · exact ⟨.right, by rw [uIcc_of_le S.mid.2.le]; exact ⟨h, hv.2⟩⟩

theorem inner_mem (S : Slit A z x e p) {v : ℝ} (hv : v ∈ Icc (e .left) (e .right)) : A.hydroChart (realPt v) ∈ A.trace := by
  obtain ⟨s, h⟩ := S.mem_inner hv
  exact S.bank_mem s h

theorem re_out (S : Slit A z x e p) {v : ℝ} : (v < e .left → (hf A v).re < x) ∧ (e .right < v → x < (hf A v).re) := by
  have h (v : ℝ) : (value (A.hydroChart (realPt v))).re = (hf A v).re := by rw [S.f_real, value_pt]
  exact ⟨fun hv => by rw [← h]; exact S.outL.mapsTo hv, fun hv => by rw [← h]; exact S.outR.mapsTo hv⟩

theorem re_inj (S : Slit A z x e p) {v v' : ℝ} (hv : v ∉ Icc (e .left) (e .right)) (hv' : v' ∉ Icc (e .left) (e .right))
    (h : (hf A v).re = (hf A v').re) : v = v' := by
  have h0 (v : ℝ) : (value (A.hydroChart (realPt v))).re = (hf A v).re := by rw [S.f_real, value_pt]
  have key : ∀ v ∉ Icc (e .left) (e .right), v < e .left ∨ e .right < v := fun v hv => by
    by_contra hn; push Not at hn; exact hv hn
  rcases key v hv with h1 | h1 <;> rcases key v' hv' with h2 | h2
  · exact S.outL.injOn h1 h2 (by simp only [h0]; exact h)
  · have := S.re_out.1 h1; have := S.re_out.2 h2; linarith
  · have := S.re_out.2 h1; have := S.re_out.1 h2; linarith
  · exact S.outR.injOn h1 h2 (by simp only [h0]; exact h)

/-- **Beyond the corners the values are real.** -/
theorem out_real (S : Slit A z x e p) {v : ℝ} (hv : v ∉ Icc (e .left) (e .right)) :
    (hf A v).re ≠ x ∧ hf A v = ((hf A v).re : ℝ) := by
  have h1 : (hf A v).re ≠ x := by
    by_cases h : v < e .left
    · exact (S.re_out.1 h).ne
    · refine (S.re_out.2 ?_).ne'
      by_contra hn; exact hv ⟨not_lt.1 h, not_lt.1 hn⟩
  refine ⟨h1, ?_⟩
  obtain ⟨v', hv'⟩ := S.surj_real h1
  by_cases h2 : v' ∈ Icc (e .left) (e .right)
  · exfalso
    have h3 := S.inner_mem h2
    rw [S.f_real, hv'] at h3
    have := S.trace_real (w := ((hf A v).re : ℂ)) h3 (by simp)
    exact h1 (by exact_mod_cast this)
  · have h3 : v = v' := S.re_inj hv h2 (by rw [hv']; simp)
    rw [← h3] at hv'; exact hv'

end Slit

end IGBlueprint.Lib.N62_7Fin
