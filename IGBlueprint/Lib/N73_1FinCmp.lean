import IGBlueprint.Lib.N73_1FinNear

/-! The curves of the two-switch rays, seen from the middle and from the two
switches, are asymptotically dominated by fixed laws. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N73_1Fin

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N20_0 RadSew

attribute [-instance] curveTopology

theorem viewedAt_η (r : PlaneRay) (s t : ℝ) : (r.viewedAt s).η t = (Real.exp (-s) : ℂ) * r.η (t + s) := rfl

theorem norm_viewedAt_η (r : PlaneRay) (s t : ℝ) : ‖(r.viewedAt s).η t‖ = Real.exp (-s) * ‖r.η (t + s)‖ := by
  rw [viewedAt_η, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The regular triples. -/
def Trip (b b' : Prop) (n : ℕ) (x : (PlaneRay × PlaneRay) × PlaneRay) : Prop :=
  Pair b b' (-(n : ℝ)) x.1.1 x.1.2 ∧ Good b x.2 ∧ st (2 * n) x.1.2 = st 0 x.2 ∧ Good b (ray2 n x) ∧
    Good b' (join x.1.2 (2 * n) x.2)

section Det
variable {b b' : Prop} {n : ℕ} {x : (PlaneRay × PlaneRay) × PlaneRay} (h : Trip b b' n x)
include h

theorem Trip.last : (join x.1.2 (2 * n) x.2).generated := join_generated h.1.snd.gen h.2.1.gen h.2.2.1

theorem Trip.near (t : ℝ) :
    ‖(ray2 n x).η t - (Real.exp (-(n : ℝ)) : ℂ) * (join x.1.2 (2 * n) x.2).η (t + n)‖ ≤ 10 * Real.exp (-(n : ℝ)) := by
  have hn : (0 : ℝ) ≤ 2 * n := by positivity
  have e1 : ray2 n x = join x.1.1 (-(n : ℝ)) (join x.1.2 (2 * n) x.2) := by
    unfold ray2
    have := join_assoc x.1.1 x.1.2 x.2 (-(n : ℝ)) hn
    rwa [show -(n : ℝ) + 2 * n = n by ring] at this
  have h1 := join_η_dist h.1.fst.gen h.last (h.1.state.trans (st_join_of_le hn).symm) t
  rw [e1]
  rwa [neg_neg] at h1

theorem Trip.late {m : ℝ} (hm : ∀ u, 0 ≤ u → m ≤ ‖((join x.1.2 (2 * n) x.2).viewedAt (2 * n)).η u‖)
    {t : ℝ} (ht : (n : ℝ) ≤ t) : Real.exp n * m - 10 ≤ ‖(ray2 n x).η t‖ := by
  have h1 := h.near t
  have h2 := hm (t - n) (sub_nonneg.2 ht)
  rw [norm_viewedAt_η, show t - n + 2 * n = t + n by ring] at h2
  have h3 := norm_sub_norm_le ((Real.exp (-(n : ℝ)) : ℂ) * (join x.1.2 (2 * n) x.2).η (t + n)) ((ray2 n x).η t)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h3
  have h4 : Real.exp n * m ≤ Real.exp (-(n : ℝ)) * ‖(join x.1.2 (2 * n) x.2).η (t + n)‖ := by
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h5 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n))
  linarith

end Det

theorem exp_neg_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, π * (10 * Real.exp (-(n : ℝ))) ≤ δ := by
  have h1 : Tendsto (fun n : ℕ => π * (10 * Real.exp (-(n : ℝ)))) atTop (𝓝 (π * (10 * 0))) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 10).const_mul π
  rw [mul_zero, mul_zero] at h1
  exact h1.eventually (Iic_mem_nhds hδ)

theorem exp_mul_large {m : ℝ} (hm : 0 < m) (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ Real.exp (n : ℝ) * m - 10 := by
  have h1 : Tendsto (fun n : ℕ => Real.exp (n : ℝ) * m) atTop atTop :=
    (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hm
  filter_upwards [h1.eventually (eventually_ge_atTop (M + 10))] with n hn
  linarith

variable {q ρ₀ μ₀ ρ₁ μ₁ : ℝ} {K₀ K₁ : Kernel (ℂ × ℝ) PlaneRay}

namespace Data
variable (D : Data q ρ₀ μ₀ ρ₁ μ₁ K₀ K₁) (hq4 : q < 4) (hb : avoid q ≤ ρ₀ ↔ avoid q ≤ ρ₁)
include D hq4 hb

theorem ae_trip (n : ℕ) : ∀ᵐ x ∂two (wpLaw q ρ₀ μ₀) K₁ K₀ n, Trip (avoid q ≤ ρ₀) (avoid q ≤ ρ₁) n x :=
  D.two_good hq4 hb n

theorem jl_good : ∀ᵐ r ∂jl (wpLaw q ρ₀ μ₀) K₁, Good (avoid q ≤ ρ₀) r := by
  letI := D.p₀; letI := D.m₁
  have H := D.swit_one 0
  exact ae_map_ray (D.one_std 0) H.aemeasurable_join
    (H.ae_join.mono fun x h => ⟨continuous_of_generated h.1, h.2⟩)
    ((D.one_good hq4 hb 0).mono fun x h => h.joined)

/-- Late times: the two-switch ray is large after the last switch. -/
theorem ray2_far (M : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    two (wpLaw q ρ₀ μ₀) K₁ K₀ n {x | ¬ ∀ t, (n : ℝ) ≤ t → M ≤ ‖(ray2 n x).η t‖} ≤ ε := by
  haveI := D.symm.jl_prob
  obtain ⟨m, hm, h⟩ := tail_pos D.udom_in D.in_aemeasurable (D.symm.jl_good hq4 hb.symm)
    (fun n => (D.ae_trip hq4 hb n).mono fun x hx => generated_viewedAt hx.last _) hε
  filter_upwards [exp_mul_large hm M] with n hn
  refine (measure_mono_ae ?_).trans (h n)
  filter_upwards [D.ae_trip hq4 hb n] with x hx h1 h2
  exact h1 fun t ht => hn.trans (hx.late h2 ht)

theorem good_view (n : ℕ) (s : ℝ) :
    ∀ᵐ x ∂two (wpLaw q ρ₀ μ₀) K₁ K₀ n, Good (avoid q ≤ ρ₀) ((ray2 n x).viewedAt s) :=
  (D.ae_trip hq4 hb n).mono fun _ hx => hx.2.2.2.1.viewedAt s

/-- Seen from the last switch. -/
theorem asDom_in : AsDom (fun n => (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map fun x => ((ray2 n x).viewedAt n).path)
    ((jl (wpLaw q ρ₁ μ₁) K₀).map PlaneRay.path) := by
  haveI := D.symm.jl_prob
  haveI := D.two_prob
  refine asDom_rays (b' := avoid q ≤ ρ₁) (fun n => (N24_5.measurable_viewedAt _).comp_aemeasurable (D.aemeasurable_ray2 n))
    (fun n => D.good_view hq4 hb n n) (fun n => ?_) (D.symm.jl_good hq4 hb.symm) D.udom_in fun δ hδ ε hε => ?_
  · exact (D.ae_trip hq4 hb n).mono fun x hx => hx.2.2.2.2.viewedAt _
  · filter_upwards [exp_neg_small hδ] with n hn
    refine le_trans (le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)) zero_le
    filter_upwards [D.ae_trip hq4 hb n] with x hx h1
    refine h1 fun t => (N24_5.sdist_pt_le _ _).trans (le_trans ?_ hn)
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h2 := hx.near (t + n)
    rw [viewedAt_η, viewedAt_η, norm_sub_rev]
    have e : (Real.exp (-(n : ℝ)) : ℂ) * (ray2 n x).η (t + n) -
        (Real.exp (-(2 * n : ℝ)) : ℂ) * (join x.1.2 (2 * n) x.2).η (t + 2 * n) =
        (Real.exp (-(n : ℝ)) : ℂ) * ((ray2 n x).η (t + n) -
          (Real.exp (-(n : ℝ)) : ℂ) * (join x.1.2 (2 * n) x.2).η (t + n + n)) := by
      rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show -(n : ℝ) + -(n : ℝ) = -(2 * n) by ring,
        show t + (n : ℝ) + n = t + 2 * n by ring]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h5 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg n))
    exact (mul_le_of_le_one_left (norm_nonneg _) h5).trans h2

/-- Two sizes at once. -/
theorem pick_M {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, 0 < M ∧ 2 * π / M ≤ δ := by
  refine ⟨2 * π / δ, by positivity, le_of_eq ?_⟩
  field_simp

/-- Seen from the middle. -/
theorem asDom_mid : AsDom (fun n => (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map fun x => (ray2 n x).path)
    ((wpLaw q ρ₁ μ₁).map PlaneRay.path) := by
  haveI := D.p₁
  haveI := D.two_prob
  have hZ (n : ℕ) : AEMeasurable (fun x : (PlaneRay × PlaneRay) × PlaneRay => x.1.2.viewedAt n)
      (two (wpLaw q ρ₀ μ₀) K₁ K₀ n) :=
    ((N24_5.measurable_viewedAt _).comp (measurable_snd.comp measurable_fst)).aemeasurable
  have hg₁ : ∀ᵐ r ∂wpLaw q ρ₁ μ₁, Good (avoid q ≤ ρ₁) r := (wp_good μ₁ ⟨D.hq, hq4⟩ D.h₁).mono fun _ h => h.1
  refine asDom_rays (b' := avoid q ≤ ρ₁) D.aemeasurable_ray2 (fun n => (D.ae_trip hq4 hb n).mono fun x hx => hx.2.2.2.1)
    (fun n => (D.ae_trip hq4 hb n).mono fun x hx => hx.1.snd.viewedAt _) hg₁ D.udom_mid fun δ hδ ε hε => ?_
  obtain ⟨M, hM, hMδ⟩ := D.pick_M hq4 hb hδ
  have hε2 := ENNReal.half_pos hε.ne'
  filter_upwards [exp_neg_small hδ, D.ray2_far hq4 hb M hε2,
    tail_far D.udom_mid hZ hg₁ (fun n => (D.ae_trip hq4 hb n).mono fun x hx => generated_viewedAt hx.1.snd.gen _)
      M hε2] with n h1 h2 h3
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans ((add_le_add h2 h3).trans (ENNReal.add_halves ε).le))
  filter_upwards [D.ae_trip hq4 hb n] with x hx hbad
  by_contra hh
  simp only [Set.mem_union, not_or, mem_ofPred_eq, not_not] at hh
  refine hbad fun t => ?_
  rcases le_or_gt t n with ht | ht
  · refine (N24_5.sdist_pt_le _ _).trans (le_trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le) h1)
    have h4 := hx.near t
    rw [join_η_of_le hx.1.snd.gen hx.2.1.gen (by linarith)] at h4
    rwa [viewedAt_η, norm_sub_rev]
  · exact (sdist_far hM (hh.2 t ht.le) (hh.1 t ht.le)).trans hMδ

/-- Seen from the first switch. -/
theorem asDom_out : AsDom (fun n => (two (wpLaw q ρ₀ μ₀) K₁ K₀ n).map
    fun x => ((ray2 n x).viewedAt (-(n : ℝ))).path) ((jl (wpLaw q ρ₀ μ₀) K₁).map PlaneRay.path) := by
  haveI := D.jl_prob
  haveI := D.two_prob
  have hgΛ := D.jl_good hq4 hb
  refine asDom_rays (b' := avoid q ≤ ρ₀) (fun n => (N24_5.measurable_viewedAt _).comp_aemeasurable (D.aemeasurable_ray2 n))
    (fun n => D.good_view hq4 hb n _) (fun n => (D.ae_trip hq4 hb n).mono fun x hx => hx.1.joined.viewedAt _)
    hgΛ D.udom_out fun δ hδ ε hε => ?_
  obtain ⟨M, hM, hMδ⟩ := D.pick_M hq4 hb hδ
  have hε2 := ENNReal.half_pos hε.ne'
  filter_upwards [D.ray2_far hq4 hb M hε2,
    tail_far D.udom_out D.out_aemeasurable hgΛ
      (fun n => (D.ae_trip hq4 hb n).mono fun x hx => generated_viewedAt hx.1.joined.gen _) M hε2] with n h2 h3
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans ((add_le_add h2 h3).trans (ENNReal.add_halves ε).le))
  filter_upwards [D.ae_trip hq4 hb n] with x hx hbad
  by_contra hh
  simp only [Set.mem_union, not_or, mem_ofPred_eq, not_not] at hh
  refine hbad fun t => ?_
  rcases le_or_gt t (2 * n) with ht | ht
  · have e : (ray2 n x).η (t + -(n : ℝ)) = (join x.1.1 (-(n : ℝ)) x.1.2).η (t + -(n : ℝ)) :=
      join_η_of_le hx.1.joined.gen hx.2.1.gen (by linarith)
    rw [viewedAt_η, viewedAt_η, e, sdist_self]
    exact hδ.le
  · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine (sdist_far hM (hh.2 t (by linarith)) ?_).trans hMδ
    rw [norm_viewedAt_η, neg_neg]
    refine (hh.1 (t + -(n : ℝ)) (by linarith)).trans ?_
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp hn)

end Data

end IGBlueprint.Lib.N73_1Fin
