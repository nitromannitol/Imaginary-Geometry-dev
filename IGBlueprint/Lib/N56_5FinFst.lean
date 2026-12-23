import IGBlueprint.Lib.N56_5FinDefs
import IGBlueprint.Lib.N56_1FinMir

/-!
# Node 56.5: the first visits at both sided starts

`circle_neg`: the reflection of the angle carries the first visits to the circle to their conjugates. `firstStep`: 38.3 at the gap `2π`, and its
reflection at the gap `0`, for all `K > 4` (`N56_1FinMir` has `8 ≤ K`, `N56_4FinMir` has `K < 8` and `ρ < 0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N56_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N56_1Fin (ae_reflect_gap mk mk_gap conj_circle)

variable {K ρ : ℝ}

theorem forced_pos (hK : 4 < K) (hr : crit K < ρ) (h : ρ < avoid K) : 0 < forcedDim K ρ := by
  unfold crit at hr
  unfold avoid at h
  unfold forcedDim
  have h0 : 0 < K := by linarith
  rw [sub_pos, div_lt_one h0]
  nlinarith

/-- **The first visits after the reflection.** -/
theorem circle_neg {r : Radial} (hA : AllGen r.W) (b : Bool) :
    r.firstCircle b = conj '' (mk (fun t => -r.W t) fun t => 2 * π - r.oneGap t).firstCircle b := by
  set s := mk (fun t => -r.W t) fun t => 2 * π - r.oneGap t with hs
  have hA' : AllGen s.W := N66_2Fin.allGen_neg hA
  have ht : ∀ t, s.tip t = conj (r.tip t) := fun t => N20_2.radialTip_neg (hA.gen0 t) (hA'.gen0 t)
  have hgap : ∀ t, s.oneGap t = 2 * π - r.oneGap t := fun t => congrFun (mk_gap _ _) t
  have hinj : Function.Injective (conj : ℂ → ℂ) := (starRingEnd ℂ).injective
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

theorem arc_conj {A : Set ℂ} (h : hasArc A) : hasArc (conj '' A) := by
  obtain ⟨x, y, h3, h4, h5⟩ := h
  refine ⟨-y, -x, by linarith, by linarith, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨cis (-t), h5 ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, by rw [← N20_2.cis_neg_eq_conj, neg_neg]⟩

theorem first_mk {r : Radial} : First K ρ (mk r.W r.oneGap) ↔ First K ρ r := by
  have h : ∀ b, (mk r.W r.oneGap).firstCircle b = r.firstCircle b := fun b => by
    unfold Radial.firstCircle; rw [mk_gap]; rfl
  unfold First certainFirst
  rw [h, h]

theorem first_neg {r : Radial} (hA : AllGen r.W) (h : First K ρ (mk (fun t => -r.W t) fun t => 2 * π - r.oneGap t)) : First K ρ r := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hd : ∀ A : Set ℂ, dimH (conj '' A) = dimH A := fun A => Complex.isometry_conj.dimH_image A
  unfold First certainFirst
  rw [circle_neg hA true, circle_neg hA false, hd, hd]
  exact ⟨⟨fun h => by rw [h1 h, image_empty], fun h => ⟨(h2 h).1.image _, (h2 h).2⟩⟩, h3, fun h => arc_conj (h4 h)⟩

/-- **Step 4.** -/
theorem firstStep : FirstStep := by
  intro K ρ μ w v hK hr hv
  have hK0 : 0 < K := by linarith
  have hρ : -2 < ρ := by unfold crit at hr; linarith
  have full : ∀ μ w, ∀ᵐ r ∂OneRadial K ρ μ w fullTurn, First K ρ r := fun μ w => by
    filter_upwards [N38_3Fin.n38_3 K ρ μ w hK hr] with r h
    refine ⟨⟨h.1, fun h' => ⟨nonempty_iff_ne_empty.2 fun he => ?_, h.2.1 h'⟩⟩, h.2.2.1, fun h' => (h.2.2.2 h').1⟩
    have h1 := h.2.1 h'
    rw [he, dimH_empty] at h1
    exact (ENNReal.ofReal_pos.2 (forced_pos hK hr h')).ne h1
  rcases hv with rfl | rfl
  · exact full μ w
  · have hx : (0 : ℝ) ∈ Icc 0 (2 * π) := ⟨le_rfl, by positivity⟩
    have h1 : ∀ᵐ r ∂OneRadial K ρ (-μ) (-w) (2 * π - 0), First K ρ (mk r.W r.oneGap) := by
      rw [sub_zero]; exact (full (-μ) (-w)).mono fun r h => first_mk.2 h
    filter_upwards [ae_reflect_gap (p := fun W X => First K ρ (mk W X)) hK0 hρ hx h1, N23_1Fin.ae_allGen (w := w) (μ := μ) hK0 hρ hx] with r a1 a2
    exact first_neg a2 a1

end IGBlueprint.Lib.N56_5Fin
