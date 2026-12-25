import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import IGBlueprint.Lib.G19Offset

/-! Imaginary Geometry IV, node G19, bounded components: a finite set of points removed from a
simply connected complementary component is seen not to be there. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.G19

set_option quotPrecheck false in
local notation "U" => {z : ℂ | 0 < z.im}

lemma punctured_preconnected (p : ℂ) (δ : ℝ) : IsPreconnected (ball p δ \ {p}) := by
  have e : ball p δ \ {p} =
      (fun x : ℝ × ℝ => p + (x.1:ℂ) * exp ((x.2:ℂ) * I)) '' (Ioo 0 δ ×ˢ univ) := by
    ext q
    constructor
    · rintro ⟨hq, hne⟩
      refine ⟨(‖q - p‖, arg (q - p)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hne),
        mem_ball_iff_norm.1 hq⟩, mem_univ _⟩, ?_⟩
      simp [norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨r, θ⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩
      have hn : ‖(r:ℂ) * exp ((θ:ℂ) * I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg h0.le]
      refine ⟨by rw [mem_ball_iff_norm, add_sub_cancel_left, hn]; exact h1, fun h => ?_⟩
      rw [mem_singleton_iff, add_eq_left] at h
      rw [h, norm_zero] at hn
      exact h0.ne hn
  rw [e]
  exact ((convex_Ioo 0 δ).isPreconnected.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

/-- `comp_eq`: if the component `V` of the complement of `K` at `z` is a conformal image of the half
plane and is bounded, and near it `K` is `K'` and finitely many points, then `V` is also the
component at `z` of a large disc minus `K'`. -/
theorem comp_eq {K K' Z0 : Set ℂ} {R0 R : ℝ} {z : ℂ} (hK : IsClosed K) (hK' : IsClosed K')
    (hK'K : K' ⊆ K) (hZ0 : Z0.Finite) (hloc : K ∩ ball 0 (R0 + 1) ⊆ K' ∪ Z0)
    (hV : connectedComponentIn Kᶜ z ⊆ ball 0 R0) (hz : z ∉ K) (hR : R0 + 1 ≤ R) {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f U) (hfi : InjOn f U) (hfim : f '' U = connectedComponentIn Kᶜ z) :
    connectedComponentIn (ball 0 R \ K') z = connectedComponentIn Kᶜ z := by
  obtain ⟨V, hVdef⟩ : ∃ V, V = connectedComponentIn Kᶜ z := ⟨_, rfl⟩
  rw [← hVdef] at hV hfim ⊢
  have hVo : IsOpen V := hVdef ▸ hK.isOpen_compl.connectedComponentIn
  have hzV : z ∈ V := hVdef ▸ mem_connectedComponentIn hz
  have hVK : V ⊆ Kᶜ := hVdef ▸ connectedComponentIn_subset _ _
  have hVc : IsPreconnected V := hVdef ▸ isPreconnected_connectedComponentIn
  have hVA : V ⊆ connectedComponentIn (ball 0 R \ K') z :=
    hVc.subset_connectedComponentIn hzV fun w hw =>
      ⟨ball_subset_ball (by linarith) (hV hw), fun h => hVK hw (hK'K h)⟩
  have hbig : IsOpen (ball (0:ℂ) R \ K') := isOpen_ball.sdiff hK'
  have hAo : IsOpen (connectedComponentIn (ball 0 R \ K') z) := hbig.connectedComponentIn
  have hAs : connectedComponentIn (ball 0 R \ K') z ⊆ ball 0 R \ K' :=
    connectedComponentIn_subset _ _
  have hcl : closure V ⊆ closedBall 0 R0 := (closure_mono hV).trans closure_ball_subset_closedBall
  have key : ∀ q ∈ connectedComponentIn (ball 0 R \ K') z, q ∈ closure V →
      ∃ δ > (0:ℝ), ball q δ \ {q} ⊆ V := by
    intro q hqA hqc
    obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hAo q hqA
    have hfin : (Z0 \ {q}).Finite := hZ0.subset diff_subset
    obtain ⟨ε', hε', hεZ⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl q (by simp)
    set δ := min (min ε ε') (1/2) with hδdef
    have hδ : 0 < δ := lt_min (lt_min hε hε') (by norm_num)
    have h1 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ ε' := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : δ ≤ 1/2 := min_le_right _ _
    refine ⟨δ, hδ, ?_⟩
    have hsub : ball q δ \ {q} ⊆ Kᶜ := by
      rintro w ⟨hw, hwq⟩ hwK
      have hwA : w ∈ connectedComponentIn (ball 0 R \ K') z := hεA (ball_subset_ball h1 hw)
      have hwb : w ∈ ball (0:ℂ) (R0 + 1) := by
        have a1 := mem_closedBall.1 (hcl hqc)
        have a2 := mem_ball.1 hw
        exact mem_ball.2 (lt_of_le_of_lt (dist_triangle w q 0) (by linarith))
      rcases hloc ⟨hwK, hwb⟩ with h | h
      · exact (hAs hwA).2 h
      · exact hεZ (ball_subset_ball h2 hw) ⟨h, hwq⟩
    obtain ⟨v, hvV, hvd, hvq⟩ : ∃ v ∈ V, v ∈ ball q δ ∧ v ≠ q := by
      by_cases hqV : q ∈ V
      · obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hVo q hqV
        have hm : 0 < min ρ δ := lt_min hρ hδ
        have hd : dist (q + ((min ρ δ / 2 : ℝ) : ℂ)) q = min ρ δ / 2 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]
        refine ⟨q + ((min ρ δ / 2 : ℝ) : ℂ),
          hρV (mem_ball.2 (by rw [hd]; linarith [min_le_left ρ δ])),
          mem_ball.2 (by rw [hd]; linarith [min_le_right ρ δ]), fun h => ?_⟩
        rw [h, dist_self] at hd
        linarith
      · obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.1 hqc δ hδ
        exact ⟨v, hv, mem_ball'.2 hd, fun h => hqV (h ▸ hv)⟩
    have hVp : ball q δ \ {q} ⊆ connectedComponentIn Kᶜ v :=
      (punctured_preconnected q δ).subset_connectedComponentIn ⟨hvd, hvq⟩ hsub
    have hvV' : v ∈ connectedComponentIn Kᶜ z := hVdef ▸ hvV
    rw [← connectedComponentIn_eq hvV', ← hVdef] at hVp
    exact hVp
  have hAcl : connectedComponentIn (ball 0 R \ K') z ⊆ interior (closure V) := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior
      ⟨z, hVA hzV, interior_maximal subset_closure hVo hzV⟩ ?_
    rintro q ⟨hq1, hqA⟩
    have hqc : q ∈ closure V := closure_minimal interior_subset isClosed_closure hq1
    obtain ⟨δ, hδ, hp⟩ := key q hqA hqc
    refine mem_interior.2 ⟨ball q δ, fun w hw => ?_, isOpen_ball, mem_ball_self hδ⟩
    by_cases h : w = q
    · exact h ▸ hqc
    · exact subset_closure (hp ⟨hw, h⟩)
  refine Subset.antisymm (fun q hqA => ?_) hVA
  by_contra hqV
  obtain ⟨δ, hδ, hp⟩ := key q hqA (interior_subset (hAcl hqA))
  have hUo : IsOpen U := isOpen_upper
  obtain ⟨hinv, hhinv⟩ : ∃ h : ℂ → ℂ, h = (QuantumZipper.CA.univalentOPH hUo hfd hfi).symm :=
    ⟨_, rfl⟩
  have hinvd : DifferentiableOn ℂ hinv V := by
    rw [← hfim, hhinv]
    exact QuantumZipper.CA.differentiableOn_univalentOPH_symm hUo hfd hfi
  have hinvm : ∀ y ∈ V, hinv y ∈ U ∧ f (hinv y) = y := by
    intro y hy
    rw [← hfim] at hy
    refine ⟨?_, hhinv ▸ QuantumZipper.CA.univalentOPH_apply_symm_apply hUo hfd hfi hy⟩
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hhinv, QuantumZipper.CA.univalentOPH_symm_apply_apply hUo hfd hfi hx]
    exact hx
  have hden : ∀ w ∈ U, w + I ≠ 0 := by
    intro w hw h
    have h' := congrArg Complex.im h
    simp at h'
    have : 0 < w.im := hw
    linarith
  have hclt : ∀ w ∈ U, ‖(w - I) / (w + I)‖ < 1 := by
    intro w hw
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hden w hw)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    have : 0 < w.im := hw
    simp
    nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun y => (hinv y - I) / (hinv y + I) := ⟨_, rfl⟩
  have hg1 : ∀ y ∈ ball q δ \ {q}, ‖g y‖ < 1 := fun y hy => by
    rw [hg]
    exact hclt _ (hinvm y (hp hy)).1
  have hgd : DifferentiableOn ℂ g (ball q δ \ {q}) := by
    intro y hy
    have hyV := hp hy
    have h1 : DifferentiableAt ℂ hinv y := hinvd.differentiableAt (hVo.mem_nhds hyV)
    have h2 : hinv y + I ≠ 0 := hden _ (hinvm y hyV).1
    rw [hg]
    exact ((h1.sub_const I).div (h1.add_const I) h2).differentiableWithinAt
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = Function.update g q (limUnder (𝓝[≠] q) g) := ⟨_, rfl⟩
  have hGd : DifferentiableOn ℂ G (ball q δ) := by
    rw [hGdef]
    refine Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds q hδ) hgd ⟨1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hg1 y hy).le
  have hGe : ∀ y ∈ ball q δ \ {q}, G y = g y := fun y hy => by
    rw [hGdef]
    exact Function.update_of_ne hy.2 _ _
  have hGc : ContinuousAt G q := (hGd.differentiableAt (ball_mem_nhds q hδ)).continuousAt
  have hGt : Tendsto G (𝓝[≠] q) (𝓝 (G q)) := hGc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ y in 𝓝[≠] q, y ∈ ball q δ \ {q} := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds q hδ), self_mem_nhdsWithin] with y h1 h2
      using ⟨h1, h2⟩
  have hle : ‖G q‖ ≤ 1 :=
    le_of_tendsto hGt.norm (hev.mono fun y hy => by rw [hGe y hy]; exact (hg1 y hy).le)
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨a, ha⟩ : ∃ a, a = G q := ⟨_, rfl⟩
    rw [← ha] at hlt hGt
    have h1a : 1 - a ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨w, hw⟩ : ∃ w, w = I * (1 + a) / (1 - a) := ⟨_, rfl⟩
    have hwU : w ∈ U := by
      show 0 < w.im
      have hns : 0 < normSq (1 - a) := normSq_pos.2 h1a
      have ha1 : normSq a < 1 := by
        rw [← Complex.sq_norm]
        nlinarith [norm_nonneg a]
      rw [normSq_apply] at ha1
      rw [hw, div_im, ← sub_div]
      refine div_pos ?_ hns
      simp
      nlinarith
    have hcy : Tendsto hinv (𝓝[≠] q) (𝓝 w) := by
      have h1 : Tendsto (fun y => I * (1 + G y) / (1 - G y)) (𝓝[≠] q) (𝓝 w) := by
        rw [hw]
        exact (tendsto_const_nhds.mul (tendsto_const_nhds.add hGt)).div
          (tendsto_const_nhds.sub hGt) h1a
      refine h1.congr' (hev.mono fun y hy => ?_)
      have h2 := hden _ (hinvm y (hp hy)).1
      have e1 : 1 + (hinv y - I) / (hinv y + I) = 2 * hinv y / (hinv y + I) := by
        rw [eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]
        ring
      have e2 : 1 - (hinv y - I) / (hinv y + I) = 2 * I / (hinv y + I) := by
        rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
        ring
      simp only [hGe y hy, hg]
      rw [e1, e2, div_eq_iff (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h2)]
      ring
    have hfw : Tendsto (fun y => f (hinv y)) (𝓝[≠] q) (𝓝 (f w)) :=
      ((hfd.differentiableAt (hUo.mem_nhds hwU)).continuousAt).tendsto.comp hcy
    have hfq : Tendsto (fun y => f (hinv y)) (𝓝[≠] q) (𝓝 q) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (hev.mono fun y hy => ((hinvm y (hp hy)).2).symm)
    exact hqV (by rw [tendsto_nhds_unique hfq hfw, ← hfim]; exact mem_image_of_mem f hwU)
  · have hmax : IsMaxOn (norm ∘ G) (ball q δ) q := by
      refine isMaxOn_iff.2 fun y hy => ?_
      show ‖G y‖ ≤ ‖G q‖
      rw [heq]
      by_cases h : y = q
      · rw [h, heq]
      · rw [hGe y ⟨hy, h⟩]
        exact (hg1 y ⟨hy, h⟩).le
    have hcst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball q δ).isPreconnected
      isOpen_ball hGd (mem_ball_self hδ) hmax
    have hpt : ∀ t : ℝ, 0 < t → t < δ → q + (t:ℂ) ∈ ball q δ \ {q} := by
      intro t h0 h1
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg h0.le]
        exact h1
      · rw [mem_singleton_iff, add_eq_left, ofReal_eq_zero] at h
        exact h0.ne' h
    have hx1 := hpt (δ/2) (by positivity) (by linarith)
    have hx2 := hpt (δ/3) (by positivity) (by linarith)
    have hgg : g (q + ((δ/2 : ℝ) : ℂ)) = g (q + ((δ/3 : ℝ) : ℂ)) := by
      rw [← hGe _ hx1, ← hGe _ hx2]
      exact (hcst hx1.1).trans (hcst hx2.1).symm
    have hcinj : hinv (q + ((δ/2 : ℝ) : ℂ)) = hinv (q + ((δ/3 : ℝ) : ℂ)) := by
      have h1 := hden _ (hinvm _ (hp hx1)).1
      have h2 := hden _ (hinvm _ (hp hx2)).1
      simp only [hg] at hgg
      rw [div_eq_div_iff h1 h2] at hgg
      have h3 : 2 * I * (hinv (q + ((δ/2 : ℝ) : ℂ)) - hinv (q + ((δ/3 : ℝ) : ℂ))) = 0 := by
        linear_combination hgg
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
    have h4 := congrArg f hcinj
    rw [(hinvm _ (hp hx1)).2, (hinvm _ (hp hx2)).2, add_right_inj, ofReal_inj] at h4
    linarith

end IGBlueprint.Lib.G19
