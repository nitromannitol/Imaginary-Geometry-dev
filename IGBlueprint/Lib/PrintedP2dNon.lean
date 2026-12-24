import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.SphereTopology

/-!
# A set of finite logarithmic capacity is not one point
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology

namespace IGBlueprint.PrintedIV.Non

/-- A set of logarithmic capacity `t` which contains `0` is more than the point `0`. -/
theorem exists_ne_zero {K : Set ℂ} {t : ℝ} {f : SphereMap} (h : reciprocalDisk K t f)
    (h0 : (0 : ℂ) ∈ K) : ∃ z ∈ K, z ≠ 0 := by
  by_contra hK
  have hK0 : K = {0} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 h0)
    by_contra hz0
    exact hK ⟨z, hz, hz0⟩
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, hf0, hder⟩ := h
  -- the unbounded component is the whole complement of the point
  have hci : Continuous (fun w : ℂ => invert (pt w)) :=
    Lib.SphereTopology.continuous_invert.comp OnePoint.continuous_coe
  have hrange : range (fun w : ℂ => invert (pt w)) = {pt 0}ᶜ := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      change (if w = 0 then pole else pt w⁻¹) ≠ pt 0
      split
      · exact OnePoint.infty_ne_coe 0
      · rename_i hw
        exact fun he => inv_ne_zero hw (OnePoint.coe_injective he)
    · intro hy
      induction y using OnePoint.rec with
      | infty => exact ⟨0, ite_eq_left rfl⟩
      | coe v =>
        have hv : v ≠ 0 := fun he => hy (by rw [he]; rfl)
        refine ⟨v⁻¹, ?_⟩
        change (if v⁻¹ = 0 then pole else pt v⁻¹⁻¹) = pt v
        rw [ite_eq_right (inv_ne_zero hv), inv_inv]
  have hV : unboundedComp K = {pt 0}ᶜ := by
    unfold unboundedComp
    rw [hK0, image_singleton]
    refine Subset.antisymm (connectedComponentIn_subset _ _) ?_
    refine IsPreconnected.subset_connectedComponentIn ?_ ?_ Subset.rfl
    · rw [← hrange]
      exact isPreconnected_range hci
    · exact OnePoint.infty_ne_coe 0
  rw [hV] at hbij
  have hdisc (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : pt z ∈ disc := mem_image_of_mem pt hz
  set g : ℂ → ℂ := localCoord (invert ∘ f) with hg
  have hgf (z : ℂ) : g z = value (invert (f (pt z))) := rfl
  have hinv (y : Sph) : value (invert y) = (value y)⁻¹ := by
    induction y using OnePoint.rec with
    | infty =>
      change (0 : ℂ) = (0 : ℂ)⁻¹
      rw [inv_zero]
    | coe v =>
      change value (if v = 0 then pole else pt v⁻¹) = v⁻¹
      split
      · rename_i hv
        rw [hv, inv_zero]
        rfl
      · rfl
  have hgl (z : ℂ) : g z = (localCoord f z)⁻¹ := hinv _
  have hne0 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
      f (pt z) ≠ pole ∧ localCoord f z ≠ 0 := by
    have h1 : f (pt z) ≠ pole := by
      intro he
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      exact hz0 (OnePoint.coe_injective (hbij.injOn (hdisc z hz) (hdisc 0 h00) (he.trans hf0.symm)))
    refine ⟨h1, fun h2 => ?_⟩
    have h3 := hbij.mapsTo (hdisc z hz)
    apply h3
    change f (pt z) = pt 0
    unfold localCoord at h2
    change value (f (pt z)) = 0 at h2
    revert h1 h2
    induction f (pt z) using OnePoint.rec with
    | infty => exact fun h1 _ => absurd rfl h1
    | coe v =>
      intro _ h2
      change v = 0 at h2
      rw [h2]
      rfl
  have hg0 : g 0 = 0 := by
    rw [hgf, show f (pt 0) = pole from hf0]
    rfl
  have hgne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) : g z ≠ 0 := by
    rw [hgl]
    exact inv_ne_zero (hne0 z hz hz0).2
  have hd0 : deriv g 0 ≠ 0 := by
    rw [hder]
    exact_mod_cast (Real.exp_pos (-t)).ne'
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hz0 : z = 0
    · rw [hz0]
      exact differentiableAt_of_deriv_ne_zero hd0
    · have h1 := hne0 z hz hz0
      have h2 := hdiff z (hdisc z hz) h1.1
      rw [show g = fun w => (localCoord f w)⁻¹ from funext hgl]
      exact h2.inv h1.2
  set k : ℂ → ℂ := fun z => (dslope g 0 z)⁻¹ with hk
  have hkd : DifferentiableOn ℂ k (ball 0 1) := by
    refine ((Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hgd).inv fun z hz => ?_
    by_cases hz0 : z = 0
    · rw [hz0, dslope_same]
      exact hd0
    · rw [dslope_of_ne _ hz0, slope_def_field, hg0, sub_zero, sub_zero]
      exact div_ne_zero (hgne z hz hz0) hz0
  have hk0 : ‖k 0‖ = Real.exp t := by
    change ‖(dslope g 0 0)⁻¹‖ = _
    rw [dslope_same, hder, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_neg, inv_inv]
  have hkz (z : ℂ) (hz0 : z ≠ 0) : k z = z * localCoord f z := by
    change (dslope g 0 z)⁻¹ = _
    rw [dslope_of_ne _ hz0, slope_def_field, hg0, sub_zero, sub_zero, hgl, inv_div, div_inv_eq_mul]
  -- on the boundary circle the map takes the value zero
  have hpt (z : ℂ) (hz : z ∈ closure (ball (0 : ℂ) 1)) : pt z ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt hz)
  have hbd (z0 : ℂ) (hz0 : ‖z0‖ = 1) : Tendsto (localCoord f) (𝓝[ball 0 1] z0) (𝓝 0) := by
    have hz0c : z0 ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hz0]
    have hne : (𝓝[ball 0 1] z0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz0c
    have hlim : Tendsto (fun z => f (pt z)) (𝓝[ball 0 1] z0) (𝓝 (f (pt z0))) := by
      refine (hcont (pt z0) (hpt z0 hz0c)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact OnePoint.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun z hz => subset_closure (hdisc z hz)
    have hval (w : ℂ) : ContinuousAt value (pt w) :=
      (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := value) (x := w)).1 continuousAt_id
    have hy : f (pt z0) = pt 0 := by
      by_contra hy
      obtain ⟨z1, ⟨w1, hw1, rfl⟩, he1⟩ := hbij.surjOn hy
      have hia : invert (f (pt z0)) = pt (value (invert (f (pt z0)))) := by
        revert hy
        induction f (pt z0) using OnePoint.rec with
        | infty => exact fun _ => rfl
        | coe v =>
          intro hv
          have hv0 : v ≠ 0 := fun he => hv (by rw [he]; rfl)
          change (if v = 0 then pole else pt v⁻¹) = pt (value (if v = 0 then pole else pt v⁻¹))
          rw [ite_eq_right hv0]
          rfl
      have hglim : Tendsto g (𝓝[ball 0 1] z0) (𝓝 (value (invert (f (pt z0))))) := by
        have h1 : Tendsto (fun z => invert (f (pt z))) (𝓝[ball 0 1] z0)
            (𝓝 (pt (value (invert (f (pt z0)))))) := by
          have h := (Lib.SphereTopology.continuous_invert.tendsto (f (pt z0))).comp hlim
          rw [hia] at h
          exact h
        exact (hval _).tendsto.comp h1
      have hgw : g w1 = value (invert (f (pt z0))) := by
        rw [hgf]
        exact congrArg (fun y => value (invert y)) he1
      have hw10 : w1 ≠ z0 := by
        intro he
        have h1 : ‖w1‖ < 1 := mem_ball_zero_iff.1 hw1
        rw [he, hz0] at h1
        exact lt_irrefl _ h1
      set δ := min (1 - ‖w1‖) (dist w1 z0 / 2) with hδ
      have hδ0 : 0 < δ := by
        have h1 : ‖w1‖ < 1 := mem_ball_zero_iff.1 hw1
        exact lt_min (by linarith) (half_pos (dist_pos.2 hw10))
      have hsub : ball w1 δ ⊆ ball (0 : ℂ) 1 := by
        intro z hz
        rw [mem_ball] at hz
        rw [mem_ball_zero_iff]
        have h1 : ‖z‖ ≤ dist z w1 + ‖w1‖ := by
          rw [dist_eq_norm]
          exact norm_le_norm_sub_add z w1
        linarith [min_le_left (1 - ‖w1‖) (dist w1 z0 / 2)]
      have hopen : g '' ball w1 δ ∈ 𝓝 (g w1) := by
        have han : AnalyticOnNhd ℂ g (ball 0 1) := hgd.analyticOnNhd isOpen_ball
        rcases (han w1 hw1).eventually_constant_or_nhds_le_map_nhds with hc | hm
        · exfalso
          have h1 : ∀ᶠ z in 𝓝[≠] w1, g z = g w1 ∧ z ∈ ball (0 : ℂ) 1 ∧ z ≠ w1 := by
            filter_upwards [hc.filter_mono nhdsWithin_le_nhds,
              nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw1), self_mem_nhdsWithin] with z a b c
            exact ⟨a, b, c⟩
          obtain ⟨z, hz1, hz2, hz3⟩ := h1.exists
          apply hz3
          have h2 : f (pt z) = f (pt w1) := by
            have h3 : localCoord f z = localCoord f w1 := by
              rw [hgl, hgl] at hz1
              exact inv_injective hz1
            have h4 : g z = g w1 := hz1
            by_cases hz0' : z = 0
            · by_cases hw0 : w1 = 0
              · rw [hz0', hw0]
              · exact absurd (h4 ▸ hz0' ▸ hg0 : g w1 = 0) (hgne w1 hw1 hw0)
            · by_cases hw0 : w1 = 0
              · exact absurd (h4.trans (hw0 ▸ hg0)) (hgne z hz2 hz0')
              · have a := (hne0 z hz2 hz0').1
                have b := (hne0 w1 hw1 hw0).1
                unfold localCoord at h3
                change value (f (pt z)) = value (f (pt w1)) at h3
                revert a b h3
                induction f (pt z) using OnePoint.rec with
                | infty => exact fun a _ _ => absurd rfl a
                | coe v =>
                  induction f (pt w1) using OnePoint.rec with
                  | infty => exact fun _ b _ => absurd rfl b
                  | coe v' =>
                    intro _ _ h3
                    change v = v' at h3
                    rw [h3]
          exact OnePoint.coe_injective (hbij.injOn (hdisc z hz2) (hdisc w1 hw1) h2)
        · exact hm (image_mem_map (ball_mem_nhds w1 hδ0))
      rw [hgw] at hopen
      have h1 : ∀ᶠ z in 𝓝[ball 0 1] z0, g z ∈ g '' ball w1 δ ∧ z ∈ ball (0 : ℂ) 1 ∧
          dist z z0 < dist w1 z0 / 2 := by
        filter_upwards [hglim hopen, self_mem_nhdsWithin,
          nhdsWithin_le_nhds (ball_mem_nhds z0 (half_pos (dist_pos.2 hw10)))] with z a b c
        exact ⟨a, b, c⟩
      obtain ⟨z, ⟨y, hy1, hy2⟩, hz, hzd⟩ := h1.exists
      have hyz : y = z := by
        have hyb := hsub hy1
        have h2 : f (pt y) = f (pt z) := by
          by_cases hz0' : z = 0
          · by_cases hy0 : y = 0
            · rw [hy0, hz0']
            · exact absurd (hy2.trans (hz0' ▸ hg0)) (hgne y hyb hy0)
          · by_cases hy0 : y = 0
            · exact absurd (hy2.symm.trans (hy0 ▸ hg0)) (hgne z hz hz0')
            · have a := (hne0 y hyb hy0).1
              have b := (hne0 z hz hz0').1
              have h3 : localCoord f y = localCoord f z := by
                rw [hgl, hgl] at hy2
                exact inv_injective hy2
              change value (f (pt y)) = value (f (pt z)) at h3
              revert a b h3
              induction f (pt y) using OnePoint.rec with
              | infty => exact fun a _ _ => absurd rfl a
              | coe v =>
                induction f (pt z) using OnePoint.rec with
                | infty => exact fun _ b _ => absurd rfl b
                | coe v' =>
                  intro _ _ h3
                  change v = v' at h3
                  rw [h3]
        exact OnePoint.coe_injective (hbij.injOn (hdisc y hyb) (hdisc z hz) h2)
      rw [hyz, mem_ball] at hy1
      have h3 := dist_triangle w1 z z0
      rw [dist_comm w1 z] at h3
      linarith [min_le_right (1 - ‖w1‖) (dist w1 z0 / 2)]
    have h1 : Tendsto (fun z => f (pt z)) (𝓝[ball 0 1] z0) (𝓝 (pt 0)) := hy ▸ hlim
    exact (hval 0).tendsto.comp h1
  -- hence `k` is small on circles near the unit circle
  have hunif : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r, ‖localCoord f z‖ ≤ Real.exp t / 2 := by
    by_contra hc
    have hex (n : ℕ) : ∃ z : ℂ, ‖z‖ = 1 - 1 / ((n : ℝ) + 2) ∧ Real.exp t / 2 < ‖localCoord f z‖ := by
      have h1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      by_contra h3
      refine hc ⟨1 - 1 / ((n : ℝ) + 2), ⟨by linarith, by linarith⟩, fun z hz => ?_⟩
      by_contra h4
      exact h3 ⟨z, mem_sphere_zero_iff_norm.1 hz, not_le.1 h4⟩
    choose z hz1 hz2 using hex
    have hzb (n : ℕ) : z n ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hz1]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    obtain ⟨z0, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
      fun n => ball_subset_closedBall (hzb n)
    have hz0 : ‖z0‖ = 1 := by
      have h1 : Tendsto (fun n => ‖z (φ n)‖) atTop (𝓝 ‖z0‖) := hlim.norm
      have h2 : Tendsto (fun n : ℕ => ‖z n‖) atTop (𝓝 1) := by
        have h3 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
          refine tendsto_const_nhds.sub ?_
          have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h4.congr fun n => ?_
          simp only [Function.comp, Nat.cast_add, Nat.cast_one]
          ring
        rw [sub_zero] at h3
        exact h3.congr fun n => (hz1 n).symm
      exact tendsto_nhds_unique h1 (h2.comp hφ.tendsto_atTop)
    have h5 : Tendsto (fun n => z (φ n)) atTop (𝓝[ball 0 1] z0) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hzb _⟩
    have h6 := ((hbd z0 hz0).comp h5).norm
    rw [norm_zero] at h6
    obtain ⟨n, hn⟩ := (h6.eventually_lt_const (half_pos (Real.exp_pos t))).exists
    exact lt_asymm hn (hz2 _)
  obtain ⟨r, hr, hle⟩ := hunif
  have hcl : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 := by
    rw [closure_ball _ hr.1.ne']
    exact closedBall_subset_ball hr.2
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (f := k) (U := ball (0 : ℂ) r)
    (C := Real.exp t / 2) isBounded_ball
    ((hkd.mono hcl).diffContOnCl) (fun z hz => by
      rw [frontier_ball _ hr.1.ne'] at hz
      have hzn : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hz
      have hz0 : z ≠ 0 := by
        intro he
        rw [he, norm_zero] at hzn
        exact hr.1.ne hzn
      rw [hkz z hz0, norm_mul, hzn]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans (hle z hz))
    (subset_closure (mem_ball_self hr.1))
  rw [hk0] at hmax
  linarith [Real.exp_pos t]

end IGBlueprint.PrintedIV.Non
