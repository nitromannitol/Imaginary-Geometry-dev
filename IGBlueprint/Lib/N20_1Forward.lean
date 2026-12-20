import IGBlueprint.Lib.N20_1J
import IGBlueprint.Lib.N20_1Transport

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_1

open N20_1J

variable {W : Angle} {T : ℝ≥0}

/-- The forward Loewner flow at a separated circle trajectory varies continuously
with its starting point inside the surviving domain. -/
theorem radialMap_near_circle {c : ℝ → ℂ}
    (hc : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt c (radField W r (c r)) (Icc 0 (T : ℝ)) r)
    {κ : ℝ} (hκ : 0 < κ) (hsep : ∀ r ∈ Icc 0 (T : ℝ), κ ≤ ‖1 - c r * cis (-W r.toNNReal)‖)
    {z : ℂ} (hz : z ∈ radialDomain W T)
    (hzc : ‖z - c 0‖ * Real.exp ((1 + 8 / κ ^ 2) * T) < κ / 2) :
    ‖radialMap W T z - c T‖ ≤ ‖z - c 0‖ * Real.exp ((1 + 8 / κ ^ 2) * T) := by
  obtain ⟨y, hy⟩ := hz
  rw [radialMap_eq hy]
  let K : ℝ := 1 + 8 / κ ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let M := ‖z - c 0‖ * Real.exp (K * T)
  let S (s : ℝ) : Set ℂ := {ζ | κ / 2 ≤ ‖1 - ζ * cis (-W s.toNNReal)‖}
  have hylip (s : ℝ) : LipschitzOnWith K.toNNReal (radField W s) (S s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK]
    have h := field_lip (half_pos hκ) ha hb
    have h₂ : 2 / (κ / 2) ^ 2 = 8 / κ ^ 2 := by field_simp; ring
    simpa only [h₂, radField, K] using h
  have hyc := diskSol_continuousOn hy
  have hcc : ContinuousOn c (Icc 0 (T : ℝ)) := fun s hs => (hc s hs).continuousWithinAt
  have key := stay (hyc.sub hcc).norm (show M < κ / 2 from hzc) fun t ht hbelow => by
    have hD := dist_le_of_trajectories_ODE_of_mem (v := radField W) (s := S) (K := K.toNNReal)
      (a := 0) (b := t) (fun s _ => hylip s)
      (hyc.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => diskSol_hasDerivWithinAt_Ici hy s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (fun s hs => ?_)
      (hcc.mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => (hc s ⟨hs.1, hs.2.le.trans ht.2⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le ht.2)) (Icc_subset_Icc hs.1 le_rfl)))
      (fun s hs => (half_le_self hκ.le).trans (hsep s ⟨hs.1, hs.2.le.trans ht.2⟩))
      (δ := ‖z - c 0‖) (by rw [dist_eq_norm, hy.1])
      t (right_mem_Icc.2 ht.1)
    · rw [dist_eq_norm, Real.coe_toNNReal _ hK, sub_zero] at hD
      exact hD.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK)) (norm_nonneg _))
    · let a := cis (-W s.toNNReal)
      have h := norm_sub_norm_le (1 - c s * a) ((y s - c s) * a)
      rw [show 1 - c s * a - (y s - c s) * a = 1 - y s * a by ring,
        norm_mul, show ‖a‖ = 1 from norm_cis _, mul_one] at h
      have hsep' := hsep s ⟨hs.1, hs.2.le.trans ht.2⟩
      have hsmall := hbelow s hs
      change ‖y s - c s‖ < κ / 2 at hsmall
      change κ / 2 ≤ ‖1 - y s * a‖
      change κ ≤ ‖1 - c s * a‖ at hsep'
      linarith
  exact key T (right_mem_Icc.2 T.2)

theorem tendsto_radialMap_near_circle {c : ℝ → ℂ}
    (hc : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt c (radField W r (c r)) (Icc 0 (T : ℝ)) r)
    {κ : ℝ} (hκ : 0 < κ) (hsep : ∀ r ∈ Icc 0 (T : ℝ), κ ≤ ‖1 - c r * cis (-W r.toNNReal)‖) :
    Tendsto (radialMap W T) (𝓝[radialDomain W T] (c 0)) (𝓝 (c T)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let f (z : ℂ) := ‖z - c 0‖ * Real.exp ((1 + 8 / κ ^ 2) * T)
  have hC : Continuous f := (continuous_id.sub continuous_const).norm.mul continuous_const
  have h₀ : f (c 0) = 0 := by simp [f]
  have hev : ∀ᶠ z in 𝓝[radialDomain W T] (c 0), f z < min (κ / 2) ε :=
    eventually_nhdsWithin_of_eventually_nhds ((hC.continuousAt).eventually
      (by rw [h₀]; exact Iio_mem_nhds (lt_min (half_pos hκ) hε)))
  filter_upwards [self_mem_nhdsWithin, hev] with z hz hsmall
  rw [dist_eq_norm]
  exact (radialMap_near_circle hc hκ hsep hz (hsmall.trans_le (min_le_left _ _))).trans_lt
    (hsmall.trans_le (min_le_right _ _))

/-- A separated initial circle point has only one access in the final chart. -/
theorem eq_terminal_of_radialInv_eq {c : ℝ → ℂ} (hW : Continuous W)
    (hcont : ContinuousOn (radialInv W T) (closure D))
    (hc : ∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt c (radField W r (c r)) (Icc 0 (T : ℝ)) r)
    {κ : ℝ} (hκ : 0 < κ) (hsep : ∀ r ∈ Icc 0 (T : ℝ), κ ≤ ‖1 - c r * cis (-W r.toNNReal)‖)
    {v : ℂ} (hv : v ∈ closure D) (he : radialInv W T v = c 0) : v = c T := by
  have hw := RadSew.contW hW T
  have hInv := ((hcont v hv).mono subset_closure).tendsto_nhdsWithin
    (RadGen.bijOn_radialInv hw).mapsTo
  rw [he] at hInv
  have hcomp := (tendsto_radialMap_near_circle hc hκ hsep).comp hInv
  have hId : (radialMap W T ∘ radialInv W T) =ᶠ[𝓝[D] v] id :=
    eventually_nhdsWithin_of_forall fun z hz => (radialInv_spec hw hz).2
  haveI : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.1 hv
  exact tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) (hcomp.congr' hId)

/-- If every possible original-circle preimage at the start of a controlled segment
follows a separated trajectory into `N`, all original-circle preimages at the end
of that segment belong to `N`. -/
theorem preimages_after_control {W : Angle} (hW : Continuous W) {s T : ℝ≥0}
    (hgen : diskGenerated W s) (hrest : diskGenerated (RadSew.shiftW W s) T) {N : Set ℂ}
    (hpaths : ∀ z ∈ closure D, radialInv W s z ∉ D → ∃ c : ℝ → ℂ,
      c 0 = z ∧ c T ∈ N ∧
      (∀ r ∈ Icc 0 (T : ℝ), HasDerivWithinAt c
        (radField (RadSew.shiftW W s) r (c r)) (Icc 0 (T : ℝ)) r) ∧
      ∃ κ > 0, ∀ r ∈ Icc 0 (T : ℝ), κ ≤ ‖1 - c r * cis (-W (s + r.toNNReal))‖) :
    ∀ v ∈ closure D, radialInv W (s + T) v ∉ D → v ∈ N := by
  intro v hv hbad
  let z := radialInv (RadSew.shiftW W s) T v
  have hz : z ∈ closure D := RadSew.radialInv_mem_closure
    (RadSew.continuous_shiftW hW s) hrest.1 hv
  rw [RadSew.radialInv_add_closure hW hgen.1 hrest.1 hv] at hbad
  obtain ⟨c, hc0, hcT, hc, κ, hκ, hsep⟩ := hpaths z hz hbad
  have he := eq_terminal_of_radialInv_eq (RadSew.continuous_shiftW hW s) hrest.1 hc hκ hsep hv hc0.symm
  rwa [he]

end IGBlueprint.Lib.N20_1
