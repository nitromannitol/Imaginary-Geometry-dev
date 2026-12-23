import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N38_3FinTop
import IGBlueprint.Lib.N56_7FinRad
import IGBlueprint.Lib.N66_2FinMir
import IGBlueprint.Lib.N38_6FinDC
import IGBlueprint.S20

/-!
# Node 56.1: the first visits for both sided starts

`ae_reflect_gap`: the reflection of the angle for a property of the driver and the gap. `first_neg`: the reflection carries the first visits to
the circle to their conjugates, with the same gap test. `mirStep`: 38.3 at the gap `2π`, and its reflection at the gap `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N56_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_6Fin (Vis le_visits_disk)
open IGBlueprint.Lib.N23_1Fin (AllGen)

open IGBlueprint.Lib.LbFin IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw in
/-- **Reflection of the angle, with the gap.** -/
theorem ae_reflect_gap {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) {p : Angle → Angle → Prop}
    (h : ∀ᵐ r ∂OneRadial q ρ (-μ) (-w) (2 * π - x), p r.W r.oneGap) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, p (fun t => -r.W t) fun t => 2 * π - r.oneGap t := by
  have hx' : 2 * π - x ∈ Icc 0 (2 * π) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨P, hP, hB, hP0⟩ := RadTransfer.exists_wiener
  have := hP
  refine RadTransfer.ae_radial_of_ae (p := fun r => p (fun t => -r.W t) fun t => 2 * π - r.oneGap t) hq hρ hx hB hP0 ?_
  have hBm := RadTransfer.measurable_canonBM0
  have hBc := RadTransfer.continuous_canonBM0
  obtain ⟨B', hB'def⟩ : ∃ B' : ℝ≥0 → QuantumZipper.RS.CPath → ℝ,
      B' = fun t f => -RadTransfer.canonBM0 t f := ⟨_, rfl⟩
  have hB' : IsBrownianReal B' P := by rw [hB'def]; exact hB.neg
  have hBm' : ∀ r, Measurable (B' r) := fun r => by rw [hB'def]; exact (hBm r).neg
  have hBc' : ∀ f, Continuous (B' · f) := fun f => by rw [hB'def]; exact (hBc f).neg
  have hB0' : ∀ f, B' 0 f = 0 := fun f => by
    rw [hB'def]; simp only [RadTransfer.canonBM0_zero, neg_zero]
  have hv2 : ∀ᵐ f ∂P, p (radProc q ρ (-μ) (-w) (2 * π - x) B' f).W (radProc q ρ (-μ) (-w) (2 * π - x) B' f).oneGap := by
    have h1 := h
    rw [show OneRadial q ρ (-μ) (-w) (2 * π - x) = _ from OneUnique.radial_eq_map hρ hx' hB' hBm' hBc' hB0'] at h1
    exact ae_of_ae_map (measurable_radProc hBm' hBc' hρ).aemeasurable h1
  have hG1 : ∀ᵐ f ∂P, f ∈ Gd q ρ μ x RadTransfer.canonBM0 P := by
    rw [ae_iff]; exact measure_compl_Gd hB hBm hBc hρ hx
  have hG2 : ∀ᵐ f ∂P, f ∈ Gd q ρ (-μ) (2 * π - x) B' P := by
    rw [ae_iff]; exact measure_compl_Gd hB' hBm' hBc' hρ hx'
  filter_upwards [hv2, hG1, hG2] with f h2 hf1 hf2
  have g1 := goodGap_of_mem (P := P) (μ := μ) hBc hρ hf1
  have g2 := goodGap_of_mem (P := P) (μ := -μ) hBc' hρ hf2
  have g1' := N20_2.goodGap_reflect g1
  have e1 := gapEq_of_goodGap g1' (by simp only [RadTransfer.canonBM0_zero, neg_zero])
  have e2 := gapEq_of_goodGap g2 (hB0' f)
  subst hB'def
  have hcon := GapContraction.gapContraction q ρ (-μ) hρ.le _ _ _ e1 e2
  have z1 := goodGap_zero g1' (by simp only [RadTransfer.canonBM0_zero, neg_zero])
  have z2 := goodGap_zero g2 (hB0' f)
  have hGeq : gapPath q ρ (-μ) (2 * π - x) (fun t f => -RadTransfer.canonBM0 t f) f =
      fun t => 2 * π - gapPath q ρ μ x RadTransfer.canonBM0 f t := by
    funext t
    have := hcon 0 t bot_le
    rw [z1, z2, sub_self, abs_zero, mul_zero] at this
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 this)).symm
  rw [radProc_of_mem hf2, hGeq] at h2
  rw [radProc_of_mem hf1]
  convert h2 using 1
  · funext t
    show -(w + x + cotInt (gapPath q ρ μ x RadTransfer.canonBM0 f) t - gapPath q ρ μ x RadTransfer.canonBM0 f t) =
      -w + (2 * π - x) + cotInt (fun s => 2 * π - gapPath q ρ μ x RadTransfer.canonBM0 f s) t -
        (2 * π - gapPath q ρ μ x RadTransfer.canonBM0 f t)
    rw [N20_2.cotInt_reflect]
    ring
  · funext t
    simp only [LbFin.oneGap_build]

/-- The path with given driver and gap. -/
def mk (W X : Angle) : Radial := ⟨W, fun _ t => X t + W t, ⊤⟩

theorem mk_gap (W X : Angle) : (mk W X).oneGap = X := funext fun t => by simp [mk, Radial.oneGap]

theorem first_mk {K ρ : ℝ} {r : Radial} : First K ρ (mk r.W r.oneGap) ↔ First K ρ r := by
  have h : ∀ b, (mk r.W r.oneGap).firstCircle b = r.firstCircle b := fun b => by
    unfold Radial.firstCircle; rw [mk_gap]; rfl
  unfold First
  rw [h, h]; exact Iff.rfl

theorem conj_circle {z : ℂ} : conj z ∈ circle ↔ z ∈ circle := by
  rw [show circle = Metric.sphere (0 : ℂ) 1 from rfl, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, N20_2.norm_conj']

/-- **The first visits after the reflection.** -/
theorem first_neg {K ρ : ℝ} {r : Radial} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0))
    (h : First K ρ (mk (fun t => -r.W t) fun t => 2 * π - r.oneGap t)) : First K ρ r := by
  set s := mk (fun t => -r.W t) fun t => 2 * π - r.oneGap t with hs
  have hA' : AllGen s.W := N66_2Fin.allGen_neg hA
  have ht : ∀ t, s.tip t = conj (r.tip t) := fun t => N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t)
  have hl' : Tendsto s.tip atTop (𝓝 0) := by
    rw [show s.tip = fun t => conj (r.tip t) from funext ht]
    have h1 := (Complex.continuous_conj.tendsto 0).comp hl
    rw [map_zero] at h1; exact h1
  have hgap : ∀ t, s.oneGap t = 2 * π - r.oneGap t := fun t => congrFun (mk_gap _ _) t
  have hinj : Function.Injective (conj : ℂ → ℂ) := (starRingEnd ℂ).injective
  have hf : ∀ b, r.firstCircle b = conj '' s.firstCircle b := fun b => by
    ext z
    rw [show z ∈ conj '' s.firstCircle b ↔ conj z ∈ s.firstCircle b from
      ⟨by rintro ⟨u, hu, rfl⟩; rwa [Complex.conj_conj], fun h => ⟨_, h, Complex.conj_conj z⟩⟩]
    unfold Radial.firstCircle
    refine and_congr conj_circle.symm (and_congr ?_ (exists_congr fun t => and_congr ?_ (and_congr ?_ ?_)))
    · show _ ↔ conj z ≠ cis (-r.W 0)
      rw [N20_2.cis_neg_eq_conj]; exact hinj.ne_iff.symm
    · rw [ht]; exact hinj.eq_iff.symm
    · exact forall₂_congr fun u _ => by rw [ht]; exact hinj.ne_iff.symm
    · rw [hgap, show fullTurn = 2 * π from rfl]
      refine iff_congr Iff.rfl ⟨fun h => h.symm.imp (fun h => by rw [h, sub_self]) fun h => by rw [h, sub_zero],
        fun h => h.symm.imp (fun h => by linarith) fun h => by linarith⟩
  have hd : ∀ A : Set ℂ, dimH (conj '' A) = dimH A := fun A => Complex.isometry_conj.dimH_image A
  obtain ⟨h1, h2, ⟨x, y, h3, h4, h5⟩, z, h6, h7⟩ := h
  refine ⟨fun h => by rw [hf, h1 h, image_empty], fun h => by rw [hf, hd, h2 h], ⟨-y, -x, by linarith, by linarith, ?_⟩, conj z, ?_, ?_⟩
  · rw [hf]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨cis (-t), h5 ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, by rw [← N20_2.cis_neg_eq_conj, neg_neg]⟩
  · rw [hf]; exact ⟨z, h6, rfl⟩
  · have hz : z ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.1 h6.1
      rw [h, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨u, hu, hu'⟩ := (le_visits_disk hA' hl' hz 2).1 h7
    refine (le_visits_disk hA hl (by rwa [Ne, map_eq_zero]) 2).2 ⟨u, hu, fun i => ?_⟩
    rw [← hu' i]
    exact (by rw [ht (u i), Complex.conj_conj] : r.tip (u i) = conj (s.tip (u i)))

/-- **Step 8.** -/
theorem mirStep : MirStep := by
  intro K ρ μ w v hK hr hv
  have hK4 : 4 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at hr; linarith
  have full : ∀ μ w, ∀ᵐ r ∂OneRadial K ρ μ w fullTurn, First K ρ r := fun μ w => by
    filter_upwards [N38_3Fin.n38_3 K ρ μ w hK4 hr] with r h
    exact ⟨h.1, h.2.1, (h.2.2.2 hK).1, (h.2.2.2 hK).2⟩
  rcases hv with rfl | rfl
  · exact full μ w
  · have hx : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
    have h1 : ∀ᵐ r ∂OneRadial K ρ (-μ) (-w) (2 * π - 0), First K ρ (mk r.W r.oneGap) := by
      rw [sub_zero]; exact (full (-μ) (-w)).mono fun r h => first_mk.2 h
    filter_upwards [ae_reflect_gap (p := fun W X => First K ρ (mk W X)) hK0 hρ hx h1, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ hx,
      (n20_1 K ρ μ hK0 hρ).1 w 0 hx] with r a1 a2 a3
    exact first_neg a2 a3.1 a1

end IGBlueprint.Lib.N56_1Fin
