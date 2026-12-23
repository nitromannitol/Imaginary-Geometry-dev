import IGBlueprint.Lib.N72_8FinLjpMea
import IGBlueprint.Lib.N72_8FinLjpCut
import IGBlueprint.Lib.N72_8FinLjnDefs
import IGBlueprint.Lib.N72_8FinOryAt

/-!
# Node 72.8: `CutPick`, from node 42.2

`over_disc`: each interval of the lap has a smaller one over the open disc. `cutPick_of`: the cuts are the last points before a rational `b` of the lap in the image of a rational
ball by one of the countably many charts of `old_list`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good T Rec used72)
open IGBlueprint.Lib.N72_4Fin (rcd)
open IGBlueprint.Lib.N72_5Fin (harmonicNullIn)

variable {p : ConeProfile} {x : DiskPair} {d : IGBlueprint.ConeCollision}

theorem cone_chart (hd : d.record p x) (y : ℝ) : coneProjection (d.embed (realPt y)) = d.chart (cpt (fullTurn * y)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2, -, -, -, h3, -⟩ := hd.1
  have := h3 (N9_8.realPt_mem_closure_half y)
  rw [h2] at this
  refine this.trans ?_
  show d.chart (IGBlueprint.ConeCollision.raw (realPt y)) = _
  rw [N72_4Fin.raw_cpt]

theorem cpt_mem (a : ℝ) : cpt a ∈ closure disc := by
  rw [N77_2Fin.closure_disc_eq]
  exact ⟨cis a, mem_closedBall_zero_iff.2 (by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]), rfl⟩

/-- **A piece of the lap over the open disc.** -/
theorem over_disc (hd : d.record p x) (hN : harmonicNullIn d.chart (frontier disc)) {y₀ y₁ : ℝ} (h : y₀ < y₁) :
    ∃ a b, y₀ < a ∧ a < b ∧ b < y₁ ∧ ∀ y ∈ Icc a b, coneProjection (d.embed (realPt y)) ∈ disc := by
  have h5 := hd.1
  obtain ⟨-, -, -, -, -, h5, -⟩ := h5
  have hU : d.chart '' disc ⊆ disc := by
    rw [h5.1.2.2.1.image_eq]; rintro _ ⟨z, hz, rfl⟩; exact ⟨z, RadSew.radialDomain_subset_D hz, rfl⟩
  have hcl : ∀ y : ℝ, d.chart (cpt (fullTurn * y)) ∈ closure disc := fun y =>
    closure_mono hU (h5.2.image_closure (mem_image_of_mem _ (cpt_mem _)))
  have hc : Continuous fun y : ℝ => d.chart (cpt (fullTurn * y)) := by
    have h1 : Continuous fun y : ℝ => cpt (fullTurn * y) := OnePoint.continuous_coe.comp (by unfold cis; fun_prop)
    exact h5.2.comp_continuous h1 fun y => cpt_mem _
  obtain ⟨y, hy, h1⟩ : ∃ y ∈ Ioo y₀ y₁, d.chart (cpt (fullTurn * y)) ∉ frontier disc := by
    by_contra hn
    push Not at hn
    have h2 := N72_4Fin.null_turns hN
    have h3 : volume (Ioo y₀ y₁) = 0 := measure_mono_null (fun y hy => by
      show d.chart (IGBlueprint.ConeCollision.raw (realPt y)) ∈ frontier disc
      rw [N72_4Fin.raw_cpt]; exact hn y hy) h2
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h3
    linarith
  have h2 : d.chart (cpt (fullTurn * y)) ∈ disc := by
    by_contra hn
    exact h1 (by rw [frontier, N72_5Fin.isOpen_disc'.interior_eq]; exact ⟨hcl y, hn⟩)
  obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1 ((N72_5Fin.isOpen_disc'.preimage hc).inter isOpen_Ioo) y ⟨h2, hy⟩
  have h4 : ∀ z ∈ Icc (y - δ / 2) (y + δ / 2), z ∈ ball y δ := fun z hz => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
  refine ⟨y - δ / 2, y + δ / 2, (h3 (h4 _ ⟨le_rfl, by linarith⟩)).2.1, by linarith, (h3 (h4 _ ⟨by linarith, le_rfl⟩)).2.2, fun z hz => ?_⟩
  rw [cone_chart hd]; exact (h3 (h4 z hz)).1

theorem cone_fin (y : Sph) : ∃ w : ℂ, coneProjection y = pt w := by
  by_cases h : y = pt 0
  · exact ⟨0, by rw [h, N72_5Fin.cone_zero]⟩
  · exact ⟨_, N72_5Fin.cone_cu h⟩

/-- **`CutPick`, from node 42.2.** -/
theorem cutPick_of : N72_2Fin.Open42_2L → Ljn.CutPick := by
  intro h42 p hp
  obtain ⟨F, hF, h⟩ := old_list h42 hp
  have := hF.to_subtype
  let A : F × (ℚ × ℚ × ℚ) × ℚ → Set ℂ := fun j => {w | pt w ∈ (fun z => coneProjection (j.1.1 (pt z))) '' qb j.2.1}
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (F × (ℚ × ℚ × ℚ) × ℚ))
  let Y : Option (F × (ℚ × ℚ × ℚ) × ℚ) → Rec → ℝ := fun o => o.elim (fun _ => 0) fun j => lastP (A j) j.2.2
  have hY : ∀ o, Measurable (Y o) := fun o => by
    cases o with
    | none => exact measurable_const
    | some j => exact lastP_meas _ _
  refine ⟨fun n => Y (e n), fun n => hY _, fun S hS => ?_⟩
  filter_upwards [h S hS, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good used72 hp)] with x k1 k2 hf hs d hd y₀ y₁ a0 a1 a2
  have hg := k2 hf
  have hdr := hd.rcd
  obtain ⟨ν, v1, v2, v3, v4⟩ := Lst.old_clock hg hdr
  obtain ⟨-, hBs, -, -, -, -, -, -, hN, -⟩ := hd.lap
  obtain ⟨b0, b1, c0, c1, c2, hD⟩ := over_disc hdr hN a1
  have hI : Icc b0 b1 ⊆ Ioo (-1) 0 := fun y hy => ⟨(a0.trans c0).trans_le hy.1, hy.2.trans_lt (c2.trans a2)⟩
  have hne : ∀ y ∈ Icc b0 b1, d.embed (realPt y) ≠ pt 0 := fun y hy => by
    refine N72_7Fin.old_ne hg hdr .right ?_
    rw [v4 y (hI hy)]; exact ⟨_, Ioo_subset_Icc_self (v3 (hI hy)), rfl⟩
  have m0 := hI ⟨le_rfl, c1.le⟩
  have m1 := hI ⟨c1.le, le_rfl⟩
  obtain ⟨f, hfF, i, b, hb, hK, ζ, hζ, hG, hC⟩ := cut_exists (E := fun y => d.embed (realPt y)) c1 hBs (v1.mono hI) (v2.mono hI) (fun y hy => v4 y (hI hy))
    (fun y hy => Ory.half_of_disc (hne y hy) (hD y hy)) (v3 m1).1 (v3 m0).2
    (k1 hg d hdr .right (ν b1) (v3 m1) (ν b0) ⟨v2 m0 m1 c1, (v3 m0).2⟩)
  obtain ⟨n, hn⟩ := he (some (⟨f, hfF⟩, i, b))
  have mζ : ζ ∈ Icc b0 b1 := ⟨hζ.1.le, (hζ.2.trans hb.2).le⟩
  have key : Y (e n) (rcd p x) = ζ := by
    rw [hn]
    refine lastP_eq hg hdr (hK.isClosed.preimage OnePoint.continuous_coe) ⟨(hI mζ).1, hζ.2⟩ ⟨⟨⟨(hI mζ).1.le, hG.1.1⟩, ?_⟩, fun y hy => hG.2 ⟨hy.1.2, ?_⟩⟩
    · obtain ⟨w, hw⟩ := cone_fin (d.embed (realPt ζ))
      exact ⟨w, by show pt w ∈ (fun z => coneProjection (f (pt z))) '' qb i; rw [← hw]; exact hG.1.2, hw.symm⟩
    · obtain ⟨w, hw, e1⟩ := hy.2
      show coneProjection (d.embed (realPt y)) ∈ (fun z => coneProjection (f (pt z))) '' qb i
      rw [← e1]; exact hw
  show ∃ n, Y (e n) (rcd p x) ∈ _ ∧ _
  refine ⟨n, ?_⟩
  simp only [key]
  refine ⟨⟨c0.trans hζ.1, (hζ.2.trans hb.2).trans c2⟩, fun j => ?_, fun τ hτ e1 => ?_⟩
  · have h1 : coneProjection (d.embed (realPt (ζ + j))) ∈ disc := by rw [Lst.cone_int hdr]; exact hD ζ mζ
    have h2 : d.embed (realPt (ζ + j)) ≠ pt 0 := fun h0 => by
      have h3 := Lst.cone_int hdr ζ j
      rw [h0, N72_5Fin.cone_zero, N72_5Fin.cone_cu (hne ζ mζ)] at h3
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective h3).symm
    exact Ory.half_of_disc h2 h1
  · have h1 : τ = ν ζ := hBs (Ioo_subset_Icc_self hτ) (Ioo_subset_Icc_self (v3 (hI mζ))) (e1.trans (v4 ζ (hI mζ)))
    rw [h1]; exact hC

end IGBlueprint.Lib.N72_8Fin.Ljp
