import IGBlueprint.Lib.N37_4FinBnkRadB
import IGBlueprint.Lib.N21_1DiskLog

/-!
# Node 37.4, parts of `BankPath`: the radius at the first visit of a ball

`radiusStep : RadiusStep`. At the first visit of the closed ball of radius `ε` the open ball is in the domain, so `RadCht.radius` applies. Points of
the ball which tend to the tip have images which tend to the driver point, because the tip has one preimage (`tipOnce`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {W : Angle}

/-- The ball which the path has not entered is in the domain. -/
theorem ball_dom (hA : AllGen W) {S : ℝ≥0} {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hS : ∀ t ≤ S, ε ≤ ‖radialTip W t‖) : ball (0 : ℂ) ε ⊆ radialDomain W S := by
  rw [(hA.gen0 S).2.2.2.2.2]
  refine (convex_ball (0 : ℂ) ε).isPreconnected.subset_connectedComponentIn (mem_ball_self h0) fun z hz => ⟨ball_subset_ball h1.le hz, ?_⟩
  rintro ⟨t, ht, rfl⟩
  exact absurd (mem_ball_zero_iff.1 hz) (not_lt.2 (hS t ht.2))

theorem rad_chart (hA : AllGen W) {S : ℝ≥0} {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hS : ∀ t ≤ S, ε ≤ ‖radialTip W t‖) :
    RadCht (radialInv W S) (radialMap W S) (radialDomain W S) ε := by
  have hc := RadSew.contW hA.cont S
  have hb := RadGen.bijOn_radialInv hc
  have hi := RadGen.invOn_radial hc
  exact ⟨RadGen.isOpen_radialDomain hc, radialInv_differentiableOn hc,
    fun z hz => (N21_1Pair.radialMap_deriv_inverse hc hz).differentiableAt.differentiableWithinAt, hb.mapsTo, fun z hz => radialMap_mem hz,
    fun z hz => hi.1 hz, fun z hz => hi.2 hz, radialInv_zero hc, ball_dom hA h0 h1 hS⟩

/-- **The radius at the first visit of a ball.** -/
theorem radiusStep : RadiusStep := by
  intro hT W hA S ε h0 h1 hSε hlt s hs
  have hge : ∀ t ≤ S, ε ≤ ‖radialTip W t‖ := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · exact hSε.ge
    · exact (hlt t h).le
  have H := rad_chart hA h0 h1 hge
  set p := radialTip W S with hp
  have hpD : p ∈ D := rad_mem_D.2 (hSε.trans_lt h1)
  have hcont := (hA.gen0 S).1
  have hcomp : IsCompact (closure D) := by
    rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact isCompact_closedBall _ _
  let c : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hc0 : ∀ n, 0 ≤ c n := fun n => sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
  have hc1 : ∀ n, c n < 1 := fun n => sub_lt_self _ (by positivity)
  have hcl : Tendsto c atTop (𝓝 1) := by simpa [c] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  let z : ℕ → ℂ := fun n => (c n : ℂ) * p
  have hzn : ∀ n, ‖z n‖ < ε := fun n => by
    simp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 n), hSε]
    nlinarith [hc1 n]
  have hzl : Tendsto z atTop (𝓝 p) := by
    have := (Complex.continuous_ofReal.tendsto 1).comp hcl
    simpa [z] using this.mul_const p
  have hzU : ∀ n, z n ∈ radialDomain W S := fun n => H.sub (mem_ball_zero_iff.2 (hzn n))
  let v : ℕ → ℂ := fun n => radialMap W S (z n)
  have hvD : ∀ n, v n ∈ D := fun n => H.gD (hzU n)
  have hfv : ∀ n, radialInv W S (v n) = z n := fun n => H.fg _ (hzU n)
  obtain ⟨u, hu, φ, hφ, hul⟩ := hcomp.tendsto_subseq fun n => subset_closure (hvD n)
  have hzl' := hzl.comp hφ.tendsto_atTop
  have hup : radialInv W S u = p := by
    have h2 : Tendsto (fun n => radialInv W S (v (φ n))) atTop (𝓝 (radialInv W S u)) :=
      (hcont u hu).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hul, Eventually.of_forall fun n => subset_closure (hvD _)⟩)
    refine tendsto_nhds_unique h2 (hzl'.congr fun n => ?_)
    exact (hfv _).symm
  have huD : u ∉ D := fun h => by
    have h2 := H.fU h
    rw [hup, (hA.gen0 S).2.2.2.2.2] at h2
    exact (connectedComponentIn_subset _ _ h2).2 ⟨S, ⟨bot_le, le_rfl⟩, rfl⟩
  have hu1 : u ∈ circle := by
    rw [circle, mem_sphere_zero_iff_norm]
    exact le_antisymm (rad_mem_cl.1 hu) (not_lt.1 fun h => huD (rad_mem_D.2 h))
  have hcis : u = cis (W S) := hT W hA S hpD (fun t ht he => (hlt t ht).ne' (by rw [he, hSε])) u hu1 hup
  rw [← hcis]
  have hsc : ∀ x ∈ closure D, (s : ℂ) * x ∈ closure D := fun x hx => by
    rw [rad_mem_cl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    have := rad_mem_cl.1 hx
    nlinarith [norm_nonneg x, hs.1, hs.2]
  have h3 : Tendsto (fun n => ‖radialInv W S ((s : ℂ) * v (φ n))‖) atTop (𝓝 ‖radialInv W S ((s : ℂ) * u)‖) :=
    ((hcont _ (hsc u hu)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hul.const_mul _, Eventually.of_forall fun n => hsc _ (subset_closure (hvD _))⟩)).norm
  refine le_of_tendsto h3 (Eventually.of_forall fun n => ?_)
  have h4 := H.radius (hvD (φ n)) (by rw [hfv]; exact hzn _) hs
  rw [hfv] at h4
  exact h4.trans (hzn _).le

theorem radiusOut : RadiusOut := radiusStep tipOnce

end IGBlueprint.Lib.N37_4Fin
