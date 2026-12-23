import IGBlueprint.Lib.N63_4FinDefs
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.DefectA03Arc

/-!
# Node 63.4: the slit chart does not decrease dimensions

`chartStep : ChartStep`. Near a genuine real point the inverse of the slit chart is Lipschitz (Koebe), and the slit chart is a bounded
displacement, so points near `-∞` go to points near `-∞`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin
open IGBlueprint.Lib.N62_7Fin (Slit)
open InteractingSLE (fillH IsHPHull)
open InteractingSLE.HalfPlaneSep

variable {A : Curve} {z : ℂ} {x : ℝ} {e : Side → ℝ} {p : ℝ}

/-- A ball around a genuine real point avoids the hull. -/
theorem ball_free (S : Slit A z x e p) {w : ℝ} (hw : w ≠ x) :
    ∃ ρ > 0, Disjoint (ball (w : ℂ) ρ) (N29_4Fin.Kf A.halfCut 1) := by
  have hT := isCompact_slit S.trace_sub
  have h1 : (w : ℂ) ∉ A.finiteTrace := fun h => hw (by exact_mod_cast S.trace_real h (by simp))
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl _ h1
  refine ⟨ρ, hρ, ?_⟩
  rw [Kf_eq S.trace_sub, Set.disjoint_left]
  rintro u hu hf
  obtain ⟨huH, h2⟩ := hf
  set U := ball (w : ℂ) ρ ∩ H with hU
  have hUp : IsPreconnected U := (InteractingSLE.convex_ball_inter_H _ _).isPreconnected
  have hUs : U ⊆ H \ closure A.finiteTrace := fun v hv => ⟨hv.2, by rw [hT.isClosed.closure_eq]; exact hb hv.1⟩
  have huU : u ∈ U := ⟨hu, huH⟩
  obtain ⟨v, hv, hv2⟩ := Metric.mem_closure_iff.1 (S.real_closure hw) ρ hρ
  have hvU : v ∈ U := ⟨by rw [mem_ball, dist_comm]; exact hv2, hv.1⟩
  refine hv.2 ⟨hv.1, Or.inr ?_⟩
  have h3 := h2.resolve_left (hUs huU).2
  have h4 := hUp.subset_connectedComponentIn huU hUs hvU
  have h5 := connectedComponentIn_eq h4
  exact h5 ▸ h3

theorem hreal (t : ℝ) : (t : ℂ) ∈ Hc := by show 0 ≤ ((t : ℂ)).im; simp

/-- **The inverse of the slit chart is Lipschitz near a genuine real point.** -/
theorem inv_lip (S : Slit A z x e p) {w : ℝ} (hw : w ≠ x) :
    ∃ ρ > 0, ∀ t₁ t₂ : ℝ, hf A t₁ ∈ ball (w : ℂ) ρ → hf A t₂ ∈ ball (w : ℂ) ρ →
      |t₂ - t₁| ≤ 48 * ‖hf A t₂ - hf A t₁‖ := by
  obtain ⟨ρ, hρ, hd⟩ := ball_free S hw
  refine ⟨ρ/2, half_pos hρ, fun t₁ t₂ h1 h2 => ?_⟩
  have hne : ∀ t : ℝ, (𝓝[H] (t : ℂ)).NeBot := fun t =>
    mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_uh (by simp))
  have := hne t₁
  have := hne t₂
  have hc : ∀ t : ℝ, Tendsto (hf A) (𝓝[H] (t : ℂ)) (𝓝 (hf A t)) := fun t =>
    (S.cont _ (hreal t)).tendsto.mono_left (nhdsWithin_mono _ H_sub)
  have hi : ∀ t : ℝ, Tendsto (fun v : ℂ => v) (𝓝[H] (t : ℂ)) (𝓝 (t : ℂ)) := fun t => tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun q : ℂ × ℂ => ‖q.2 - q.1‖) (𝓝[H] (t₁ : ℂ) ×ˢ 𝓝[H] (t₂ : ℂ)) (𝓝 ‖(t₂ : ℂ) - t₁‖) :=
    (((hi t₂).comp tendsto_snd).sub ((hi t₁).comp tendsto_fst)).norm
  have hr : Tendsto (fun q : ℂ × ℂ => 48 * ‖hf A q.2 - hf A q.1‖) (𝓝[H] (t₁ : ℂ) ×ˢ 𝓝[H] (t₂ : ℂ))
      (𝓝 (48 * ‖hf A t₂ - hf A t₁‖)) :=
    ((((hc t₂).comp tendsto_snd).sub ((hc t₁).comp tendsto_fst)).norm).const_mul _
  have hle := le_of_tendsto_of_tendsto hl hr ?_
  · rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hle
  have e1 : ∀ t : ℝ, hf A t ∈ ball (w : ℂ) (ρ/2) → ∀ᶠ v in 𝓝[H] (t : ℂ), v ∈ H ∧ hf A v ∈ ball (w : ℂ) (ρ/2) := fun t ht =>
    eventually_mem_nhdsWithin.and ((hc t).eventually_mem (isOpen_ball.mem_nhds ht))
  filter_upwards [(e1 t₁ h1).prod_mk (e1 t₂ h2)] with q ⟨⟨a1, a2⟩, b1, b2⟩
  have hK := S.hy.hull
  have hm : ∀ v ∈ H, hf A v ∈ H := fun v hv => (S.ext_sub_H (S.bij.mapsTo hv)).1
  have h3 := (mapOut_at S.hy).norm_sub_le_of_disjoint hK hd (w₁ := hf A q.1) (w₂ := hf A q.2) ⟨a2, hm _ a1⟩ ⟨b2, hm _ b1⟩
  rwa [show hf A q.1 = localCoord (A.halfCut.f 1) q.1 from rfl, show hf A q.2 = localCoord (A.halfCut.f 1) q.2 from rfl,
    Gf_f S.hy a1, Gf_f S.hy b1] at h3

/-- **The slit chart does not decrease dimensions** beyond the western corner. -/
theorem chartStep : ChartStep := by
  intro A z x e p S d R hR ε hε
  obtain ⟨M, hM⟩ := S.bdd
  set φ : ℝ → ℝ := fun t => (hf A (e .right + t : ℝ)).re with hφ
  set N : ℝ := |e .left - e .right| + |e .right| + |M| + |x| + ε⁻¹ + 1 with hN
  set T := R ∩ Iio (-N) with hT
  have hε' := inv_pos.2 hε
  have hb : ∀ t ∈ T, e .right + t < e .left := fun t ht => by
    have h1 : t < -N := ht.2
    have := neg_abs_le (e .left - e .right)
    linarith [abs_nonneg (e .right), abs_nonneg M, abs_nonneg x]
  have hre : ∀ t ∈ T, hf A (e .right + t : ℝ) = (φ t : ℂ) := fun t ht =>
    (S.out_real fun h => (h.1.trans_lt (hb t ht)).false).2
  have hneg : ∀ t ∈ T, φ t < -ε⁻¹ ∧ φ t < x := fun t ht => by
    have h1 : t < -N := ht.2
    have h2 := (Complex.abs_re_le_norm _).trans (hM ((e .right + t : ℝ) : ℂ) (hreal _))
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    have h3 := (abs_le.1 h2).2
    have : φ t - (e .right + t) ≤ M := h3
    have := le_abs_self M; have := le_abs_self (e .right); have := neg_abs_le x
    constructor <;> linarith [abs_nonneg (e .left - e .right), abs_nonneg x]
  -- the inverse of the chart
  have hinj : InjOn φ T := fun s hs t ht h => by
    have h0 : ∀ r ∈ T, (e .right + r) ∉ Icc (e .left) (e .right) := fun r hr h => (h.1.trans_lt (hb r hr)).false
    have := S.re_inj (h0 s hs) (h0 t ht) h
    linarith
  have h1 : dimH T ≤ dimH (φ '' T) := by
    set ψ := Function.invFunOn φ T with hψ
    have h2 : ψ '' (φ '' T) = T := by
      rw [image_image]
      exact (image_congr fun t ht => hinj.leftInvOn_invFunOn ht).trans (image_id' T)
    conv_lhs => rw [← h2]
    refine dimH_image_le_of_locally_lipschitzOn ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨ρ, hρ, hl⟩ := inv_lip S (hneg t ht).2.ne
    refine ⟨48, φ '' T ∩ ball (φ t) ρ, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ)), ?_⟩
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨⟨a, ha, rfl⟩, ha'⟩ _ ⟨⟨b, hb', rfl⟩, hb2⟩
    rw [show ψ (φ a) = a from hinj.leftInvOn_invFunOn ha, show ψ (φ b) = b from hinj.leftInvOn_invFunOn hb']
    have hball : ∀ r ∈ T, φ r ∈ ball (φ t) ρ → hf A (e .right + r : ℝ) ∈ ball (φ t : ℂ) ρ := fun r hr h => by
      rw [hre r hr, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact h
    have h3 := hl _ _ (hball b hb' hb2) (hball a ha ha')
    rw [hre a ha, hre b hb', ← Complex.ofReal_sub, Complex.norm_real] at h3
    rw [add_sub_add_left_eq_sub, Real.norm_eq_abs] at h3
    rw [Real.dist_eq, Real.dist_eq]
    exact_mod_cast h3
  have h2 : dimH (φ '' T) ≤ dimH ((fun t => -(φ t)⁻¹) '' T) := by
    have e1 : φ '' T = (fun y : ℝ => -y⁻¹) '' ((fun t => -(φ t)⁻¹) '' T) := by
      rw [image_image]; exact image_congr fun t _ => by simp
    rw [e1]
    refine DifferentiableOn.dimH_image_le (𝕜 := ℝ) (((differentiableOn_id (𝕜 := ℝ)).inv ?_).neg)
    rintro _ ⟨t, ht, rfl⟩
    have h3 := (hneg t ht).1
    exact neg_ne_zero.2 (inv_ne_zero (by linarith : φ t < 0).ne)
  refine ((hR N).trans h1).trans (h2.trans (dimH_mono ?_))
  rintro _ ⟨t, ht, rfl⟩
  have h3 := (hneg t ht).1
  have h4 : φ t < 0 := by linarith
  refine ⟨⟨by have : (φ t)⁻¹ < 0 := inv_lt_zero.2 h4; linarith, ?_⟩, t, ht.1, ?_⟩
  · show -(φ t)⁻¹ < ε
    rw [← inv_neg]
    exact (inv_lt_comm₀ hε (by linarith)).1 (by linarith)
  · rw [S.f_real, hre t ht]
    exact DefectA03.exchange_realPt h4.ne

end IGBlueprint.Lib.N63_4Fin
