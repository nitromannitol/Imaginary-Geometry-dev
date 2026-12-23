import IGBlueprint.Lib.N75_0FinDefs
import IGBlueprint.Lib.N34_5FinDia
import IGBlueprint.Lib.SphereTopology
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! # Node 75.0, `AccessStep`: the straight radius to a fresh extreme tip ends at the driver

Let `T` be a first visit to the circle of radius `R = |η T|`. For `s < T` the past up to `s` lies in a smaller disk, so the whole closed segment from
`0` to `1 / η T` lies in the image of the reciprocal chart at time `s`. By `diam_small` the preimage of the last part of the segment is small, uniformly in
`s`. The one step map from `T` to `s` is close to the identity for `s` close to `T`; this carries the bound over to time `T`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N75_0Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.N29_1
open QuantumZipper.CA SphereTopology

variable {e : PlaneRay}

/-- A past inside a disk of radius `ρ` leaves the reciprocal disk free. -/
theorem ball_sub (hg : e.generated) (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ t ≤ s, ‖e.η t‖ ≤ ρ) :
    ball (0 : ℂ) ρ⁻¹ ⊆ recip (e.inv s) '' D := by
  intro y hy
  have hy1 : ‖y‖ < ρ⁻¹ := mem_ball_zero_iff.1 hy
  have hV : invert (pt y) ∈ unboundedComp (e.trace s) := by
    have h1 : IsPreconnected ((fun z => invert (pt z)) '' ball (0 : ℂ) ρ⁻¹) :=
      (convex_ball (0 : ℂ) _).isPreconnected.image _ (continuous_invert.comp OnePoint.continuous_coe).continuousOn
    refine h1.subset_connectedComponentIn ⟨0, mem_ball_self (inv_pos.2 hρ), invert_pt_zero⟩ ?_ ⟨y, hy, rfl⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxz⟩
    by_cases hz0 : z = 0
    · subst hz0
      simp only [invert_pt_zero] at hxz
      exact OnePoint.coe_ne_infty x hxz
    · simp only [invert_pt_of_ne hz0] at hxz
      have hxe : x = z⁻¹ := OnePoint.coe_injective hxz
      rcases hx with hx | ⟨t, ht, hx⟩
      · exact inv_ne_zero hz0 (hxe ▸ hx)
      · have h2 := h t ht
        rw [hx, hxe, norm_inv] at h2
        have h3 := mem_ball_zero_iff.1 hz
        have h4 := (inv_le_comm₀ (norm_pos_iff.2 hz0) hρ).1 h2
        linarith
  obtain ⟨_, ⟨z, hz, rfl⟩, hzy⟩ := (atTip_of_generated hg s).1.1.1.2.2.1.surjOn hV
  exact ⟨z, hz, by rw [recip_apply, ← value_invert, hzy, invert_invert]; rfl⟩

/-- A point of the closed disk whose image lies in the domain is interior. -/
theorem inner (hg : e.generated) (s : ℝ) {z w : ℂ} (hz : z ∈ closure D) (hw : w ∈ D) (h : e.inv s (pt z) = e.inv s (pt w)) : z ∈ D := by
  by_contra hzD
  have hz1 : ‖z‖ = 1 := by
    rw [closure_D_eq, mem_closedBall_zero_iff] at hz
    exact le_antisymm hz (not_lt.1 fun h1 => hzD (mem_ball_zero_iff.2 h1))
  have hE := (atTip_of_generated hg s).1.1
  have h1 := ArcNonconstancy.mapsTo_frontier hE (show pt z ∈ unitCircle from ⟨z, mem_sphere_zero_iff_norm.2 hz1, rfl⟩)
  rw [h, hE.1.2.1.1.frontier_eq] at h1
  exact h1.2 (hE.1.2.2.1.mapsTo ⟨w, hw, rfl⟩)

/-- The value of the reciprocal chart determines the value of the chart, when the value is not zero. -/
theorem inv_of_recip {s : ℝ} {z y : ℂ} (hy : y ≠ 0) (h : recip (e.inv s) z = y) : e.inv s (pt z) = pt y⁻¹ := by
  rw [recip_apply] at h
  have h1 : value (e.inv s (pt z)) = y⁻¹ := by rw [← h, inv_inv]
  revert h1
  generalize e.inv s (pt z) = x
  intro h1
  induction x using OnePoint.rec with
  | infty => exact absurd (show (0 : ℂ) = y⁻¹ from h1).symm (inv_ne_zero hy)
  | coe v => exact congrArg pt (show v = y⁻¹ from h1)

theorem norm_z_le {z : ℂ} : z ∈ closure D ↔ ‖z‖ ≤ 1 := by rw [closure_D_eq, mem_closedBall_zero_iff]

/-- Past strictly inside: a uniform smaller radius up to each earlier time. -/
theorem past_radius (hg : e.generated) {R s : ℝ} (hR : 0 < R) (h : ∀ t ≤ s, ‖e.η t‖ < R) : ∃ ρ, 0 < ρ ∧ ρ < R ∧ ∀ t ≤ s, ‖e.η t‖ ≤ ρ := by
  have hη := N24_5.continuous_η_of_generated hg
  have h0 : Tendsto (fun t => ‖e.η t‖) atBot (𝓝 0) := by simpa using (hg 0).1.norm
  obtain ⟨a, ha⟩ := eventually_atBot.1 (h0.eventually (gt_mem_nhds (half_pos hR)))
  obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (min_le_right a s)) hη.norm.continuousOn
  refine ⟨max (R / 2) ‖e.η t₀‖, lt_max_of_lt_left (half_pos hR), max_lt (by linarith) (h t₀ ht₀.2), fun t ht => ?_⟩
  rcases le_total t (min a s) with h1 | h1
  · exact (ha t (h1.trans (min_le_left _ _))).le.trans (le_max_left _ _)
  · exact (hm (show t ∈ Icc (min a s) s from ⟨h1, ht⟩)).trans (le_max_right _ _)

theorem accessStep : AccessStep := by
  intro e hg T hη0 hlt
  set R := ‖e.η T‖ with hRdef
  have hR : 0 < R := norm_pos_iff.2 hη0
  have hU := N24_5.continuous_U_of_generated hg
  have hle : ∀ t ≤ T, ‖e.η t‖ ≤ R := fun t ht => ht.eq_or_lt.elim (fun h => by rw [h]) fun h => (hlt t h).le
  have hsub := ball_sub hg T hR hle
  refine ⟨hsub, ?_⟩
  have hin : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) / e.η T ∈ ball (0 : ℂ) R⁻¹ := fun r hr => by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1, div_eq_mul_inv]
    exact mul_lt_of_lt_one_left (inv_pos.2 hR) hr.2
  choose! g₀ hg₀ using fun y (hy : y ∈ ball (0 : ℂ) R⁻¹) => hsub hy
  refine ⟨fun r => g₀ (r / e.η T), fun r hr => hg₀ _ (hin r hr), ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, H⟩ := diam_small (Real.exp (-(T - 1))) R⁻¹ (ε / 4) (inv_pos.2 hR) (by positivity)
  refine ⟨min 1 (ρ * R), by positivity, fun {r} hr1 hr2 => ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hr1)] at hr2
  have hr3 : 1 - r < 1 := hr2.trans_le (min_le_left _ _)
  have hr4 : 1 - r < ρ * R := hr2.trans_le (min_le_right _ _)
  have hr : r ∈ Ico (0 : ℝ) 1 := ⟨by linarith, hr1⟩
  -- a time `s` close to `T`
  set κ := min (1 / 4) (ε / 100)
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ ≤ ε / 100 := min_le_right _ _
  obtain ⟨δ, hδ, hUδ⟩ := Metric.continuousAt_iff.1 (hU.continuousAt (x := T)) (κ / 2) (by positivity)
  set c : ℝ := min (min (δ / 2) (κ ^ 2)) (1 / 2)
  have hc : 0 < c := by positivity
  have hc1 : c ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ κ ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ 1 / 2 := min_le_right _ _
  set s := T - c with hsdef
  have hsT : s < T := by linarith
  set k : ℝ≥0 := ⟨c, hc.le⟩
  have hk : (k : ℝ) = c := rfl
  have hsk : s + k = T := by rw [hk]; ring
  have hstep : e.step s k := ((hg T).2.2.2 s hsT.le).2.2.2 k hsk.le
  have hnear := inward_near (σ := s) (c := k) hU hκ hκ1 (by rw [hk]; exact hc2) (fun v hv => by
    rw [hk] at hv
    have h1 := hUδ (x := s + v) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2])
    have h2 := hUδ (x := s) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at h1 h2
    have := abs_sub_le (e.U (s + v)) (e.U T) (e.U s)
    rw [abs_sub_comm (e.U T)] at this
    linarith)
  have hW := continuous_inward_W hU s
  set φ := (e.inward s).inv k
  have hφc : ContinuousOn φ (closure D) := hstep.1.1
  have hφcl : ∀ z ∈ closure D, φ z ∈ closure D := fun z hz => RadSew.radialInv_mem_closure hW hφc hz
  have hφr : ∀ z ∈ closure D, recip (e.inv T) z = recip (e.inv s) (φ z) := fun z hz => by
    rw [recip_apply, recip_apply, ← hstep.2.2 z hz, hsk]
  have htip : ‖(e.inward s).tip k - cis (-e.U T)‖ ≤ 20 * κ := by
    have h1 := norm_tip_sub_le hW hφc hnear (RadSew.mem_closure_D_cis ((e.inward s).W k))
    have h2 := cis_inward_W e s k
    rw [hsk] at h2
    rw [← h2]
    exact h1
  -- the reciprocal chart at time `s`
  have hrd := (atTip_of_generated hg s).1
  have hK := zero_mem_trace e s
  obtain ⟨ρ₁, hρ0, hρR, hρ1⟩ := past_radius hg hR fun t (ht : t ≤ s) => hlt t (ht.trans_lt hsT)
  have hs1 := ball_sub hg s hρ0 hρ1
  have hDo : IsOpen D := isOpen_ball
  set E := univalentOPH hDo (differentiableOn_recip hrd hK) (injOn_recip hrd hK)
  have hin' : ∀ u ∈ Icc r 1, (u : ℂ) / e.η T ∈ recip (e.inv s) '' D := fun u hu => hs1 (by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr.1.trans hu.1), div_eq_mul_inv]
    calc u * R⁻¹ ≤ 1 * R⁻¹ := by gcongr; exact hu.2
      _ = R⁻¹ := one_mul _
      _ < ρ₁⁻¹ := (inv_lt_inv₀ hR hρ0).2 hρR)
  have hEs : ∀ y ∈ recip (e.inv s) '' D, E.symm y ∈ D ∧ recip (e.inv s) (E.symm y) = y := fun y hy =>
    ⟨E.map_target hy, univalentOPH_apply_symm_apply hDo (differentiableOn_recip hrd hK) (injOn_recip hrd hK) hy⟩
  have hηi : (e.η T)⁻¹ ≠ 0 := inv_ne_zero hη0
  -- reading a point of the closed disk by the value of the chart
  have hread : ∀ z ∈ closure D, ∀ u ∈ Icc r 1, 0 < u → recip (e.inv s) z = u / e.η T → z = E.symm (u / e.η T) := by
    intro z hz u hu hu0 hzu
    have hne : (u : ℂ) / e.η T ≠ 0 := div_ne_zero (by exact_mod_cast hu0.ne') hη0
    obtain ⟨h1, h2⟩ := hEs _ (hin' u hu)
    have hzD : z ∈ D := inner hg s hz h1 (by rw [inv_of_recip hne hzu, inv_of_recip hne h2])
    exact injOn_recip hrd hK hzD h1 (hzu.trans h2.symm)
  have hr0 : 0 < r := by linarith
  have hx1 : φ (g₀ (r / e.η T)) = E.symm (r / e.η T) := by
    have h1 := hg₀ _ (hin r hr)
    exact hread _ (hφcl _ (subset_closure h1.1)) r ⟨le_rfl, hr1.le⟩ hr0 (by rw [← hφr _ (subset_closure h1.1), h1.2])
  have hx2 : (e.inward s).tip k = E.symm (((1 : ℝ) : ℂ) / e.η T) := by
    refine hread _ (hφcl _ (RadSew.mem_closure_D_cis _)) 1 ⟨hr1.le, le_rfl⟩ one_pos ?_
    have h1 : e.inv s (pt (φ (cis ((e.inward s).W k)))) = pt (e.η (s + k)) := hstep.2.1
    rw [recip_apply, h1, hsk, Complex.ofReal_one, one_div]
    rfl
  have hder : deriv (recip (e.inv s)) 0 = (Real.exp (-s) : ℂ) := hrd.2.2
  have hcpt : MapsTo pt (closure D) (closure disc) := fun u hu => image_closure_subset_closure_image OnePoint.continuous_coe ⟨u, hu, rfl⟩
  have key := H (recip (e.inv s)) (fun z => invert (e.inv s (pt z))) ((fun u : ℝ => E.symm (u / e.η T)) '' Icc r 1) (e.η T)⁻¹
    (differentiableOn_recip hrd hK) (injOn_recip hrd hK) (recip_zero hrd)
    (by
      rw [hder, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (by linarith))
    (by rw [norm_inv])
    (continuous_invert.comp_continuousOn (hrd.1.2.comp OnePoint.continuous_coe.continuousOn hcpt))
    (fun z hz => by
      rw [recip_apply, ← value_invert]
      have hV := mem_of_mem_D hrd hz
      have hne : e.inv s (pt z) ≠ pt 0 := fun h => pt_zero_notMem_unboundedComp hK (h ▸ hV)
      generalize e.inv s (pt z) = x at hne ⊢
      induction x using OnePoint.rec with
      | infty => rfl
      | coe v =>
        have hv : v ≠ 0 := fun h => hne (by rw [h]; rfl)
        rw [show ((v : ℂ) : OnePoint ℂ) = pt v from rfl, invert_pt_of_ne hv]; rfl)
    (by rintro _ ⟨u, hu, rfl⟩; exact subset_closure (hEs _ (hin' u hu)).1)
    (isPreconnected_Icc.image _ (E.symm.continuousOn.comp (by fun_prop) hin'))
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨h1, h2⟩ := hEs _ (hin' u hu)
      have hne : (u : ℂ) / e.η T ≠ 0 := div_ne_zero (by exact_mod_cast (hr0.trans_le hu.1).ne') hη0
      refine ⟨u / e.η T, ?_, ?_⟩
      · show invert (e.inv s (pt (E.symm (u / e.η T)))) = _
        rw [inv_of_recip hne h2, invert_pt_of_ne (inv_ne_zero hne), inv_inv]
      · rw [show (u : ℂ) / e.η T - (e.η T)⁻¹ = ((u - 1 : ℝ) : ℂ) * (e.η T)⁻¹ by push_cast; ring, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hu.2]), ← div_eq_mul_inv, div_lt_iff₀ hR]
        linarith [hu.1])
    _ ⟨r, ⟨le_rfl, hr1.le⟩, rfl⟩ _ ⟨1, ⟨hr1.le, le_rfl⟩, rfl⟩
  simp only [← hx1, ← hx2] at key
  have h5 := hnear _ (hg₀ _ (hin r hr)).1
  rw [dist_eq_norm]
  calc ‖g₀ (r / e.η T) - cis (-e.U T)‖
      = ‖-(φ (g₀ (r / e.η T)) - g₀ (r / e.η T)) + (φ (g₀ (r / e.η T)) - (e.inward s).tip k) + ((e.inward s).tip k - cis (-e.U T))‖ := by
        congr 1; ring
    _ ≤ 20 * κ + ε / 4 + 20 * κ := (norm_add₃_le).trans (by rw [norm_neg]; exact add_le_add (add_le_add h5 key) htip)
    _ < ε := by linarith

end IGBlueprint.Lib.N75_0Fin
