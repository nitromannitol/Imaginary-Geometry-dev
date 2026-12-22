import IGBlueprint.CommonGate
import IGBlueprint.PlaneGrowth
import IGBlueprint.Lib.SphereTopology
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-! Node 28.2, access: a compact connected set whose unbounded complementary
component contains zero has a logarithm on a connected neighbourhood. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

theorem log_window {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (h0 : pt 0 ∈ unboundedComp K) :
    ∃ (O : Window) (l : Sheet), K ⊆ points O ∧ IsConnected (points O) ∧
      IsCompact (closure (points O)) ∧ l.z = 0 ∧ l.«over» O := by
  have hptc : Continuous pt := OnePoint.continuous_coe
  have h0K : (0 : ℂ) ∉ K := fun h =>
    connectedComponentIn_subset _ _ h0 (mem_image_of_mem pt h)
  obtain ⟨R, hR0, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  set Ω : Set ℂ := connectedComponentIn Kᶜ 0 with hΩ
  have h0Ω : (0 : ℂ) ∈ Ω := mem_connectedComponentIn h0K
  have hΩo : IsOpen Ω := hK.isClosed.isOpen_compl.connectedComponentIn
  have hΩun : ¬Bornology.IsBounded Ω := by
    intro hb
    set F : Set Sph := connectedComponentIn (pt '' K)ᶜ pole with hF
    have hFc : IsPreconnected F := isPreconnected_connectedComponentIn
    have h0F : pt 0 ∈ F := h0
    have hpF : pole ∈ F := by
      have hp : pole ∈ (pt '' K)ᶜ := by
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
      exact mem_connectedComponentIn hp
    have hclc : IsClosed (pt '' closure Ω) := (hb.isCompact_closure.image hptc).isClosed
    have hsub : F ⊆ pt '' Ω ∪ (pt '' closure Ω)ᶜ := by
      intro x hx
      by_cases h : x ∈ pt '' closure Ω
      · left
        obtain ⟨y, hy, rfl⟩ := h
        have hyK : y ∈ Kᶜ := fun hk =>
          connectedComponentIn_subset _ _ hx (mem_image_of_mem pt hk)
        have h1 : IsPreconnected (insert y Ω) :=
          (isPreconnected_connectedComponentIn (F := Kᶜ) (x := 0)).subset_closure
            (subset_insert _ _) (insert_subset hy subset_closure)
        have h2 : insert y Ω ⊆ Ω := h1.subset_connectedComponentIn
          (mem_insert_of_mem _ h0Ω) (insert_subset hyK (connectedComponentIn_subset _ _))
        exact mem_image_of_mem pt (h2 (mem_insert _ _))
      · exact Or.inr h
    obtain ⟨x, -, hx1, hx2⟩ := hFc _ _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ hΩo)
      hclc.isOpen_compl hsub ⟨pt 0, h0F, mem_image_of_mem pt h0Ω⟩
      ⟨pole, hpF, by
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz⟩
    exact hx2 (image_mono subset_closure hx1)
  obtain ⟨b, hbΩ, hbR⟩ : ∃ b ∈ Ω, R < ‖b‖ := by
    by_contra h
    push Not at h
    exact hΩun ((isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      (fun b hb => mem_closedBall_zero_iff.2 (h b hb)))
  obtain ⟨L1, hL1c, hL1⟩ := QuantumZipper.CA.Topo.hasLogOn_of_not_separates hK hbΩ
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [norm_zero] at hbR; linarith
  have hzR : ∀ z ∈ K, ‖z‖ < R := fun z hz => mem_ball_zero_iff.1 (hKR hz)
  have hre : ∀ z ∈ K, 0 < (1 - z / b).re := by
    intro z hz
    have h1 : ‖z / b‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hb0)]
      exact (hzR z hz).trans hbR
    have h2 : (z / b).re < 1 := (Complex.re_le_norm _).trans_lt h1
    simpa using h2
  set L : ℂ → ℂ := fun z => L1 z + Complex.log (-b) + Complex.log (1 - z / b) with hL
  have hLc : ContinuousOn L K := by
    refine (hL1c.add continuousOn_const).add ?_
    refine ContinuousOn.clog ?_ (fun z hz => Or.inl (hre z hz))
    exact continuousOn_const.sub (continuousOn_id.div_const _)
  have hLe : ∀ z ∈ K, Complex.exp (L z) = z := by
    intro z hz
    have hzb : z - b ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      have := hzR z hz
      rw [h] at this
      linarith
    have h1 : 1 - z / b ≠ 0 := by
      intro h
      have := hre z hz
      rw [h] at this
      simp at this
    simp only [hL, Complex.exp_add]
    rw [hL1 z hz, Complex.exp_log (neg_ne_zero.2 hb0), Complex.exp_log h1]
    change (z - 0) / (z - b) * -b * (1 - z / b) = z
    rw [sub_zero]
    field_simp
    ring
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hKc.nonempty continuous_norm.continuousOn
  set m : ℝ := ‖z0‖ with hm
  have hm0 : 0 < m := norm_pos_iff.2 (fun h => h0K (h ▸ hz0))
  have hmK : ∀ z ∈ K, m ≤ ‖z‖ := fun z hz => hmin hz
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hLc) 1 one_pos
  set ρ : ℝ := min (δ / 2) (m / 10) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρ1 : ρ ≤ δ / 2 := min_le_left _ _
  have hρ2 : ρ ≤ m / 10 := min_le_right _ _
  have hfacts : ∀ w k, k ∈ K → dist w k < ρ → ‖w / k - 1‖ < 1 / 10 ∧ w ≠ 0 ∧ k ≠ 0 := by
    intro w k hk hd
    have hk0 : k ≠ 0 := fun h => h0K (h ▸ hk)
    have hkm := hmK k hk
    rw [dist_eq_norm] at hd
    have h1 : ‖w / k - 1‖ < 1 / 10 := by
      rw [div_sub_one hk0, norm_div, div_lt_iff₀ (norm_pos_iff.2 hk0)]
      linarith
    refine ⟨h1, ?_, hk0⟩
    rintro rfl
    rw [zero_div, zero_sub, norm_neg, norm_one] at h1
    norm_num at h1
  set g : ℂ → ℂ := fun w => Classical.epsilon (fun k => k ∈ K ∧ dist w k < ρ) with hg
  set f : ℂ → ℂ → ℂ := fun k w => L k + Complex.log (w / k) with hf
  have hgs : ∀ w ∈ thickening ρ K, g w ∈ K ∧ dist w (g w) < ρ := by
    intro w hw
    exact Classical.epsilon_spec (p := fun k => k ∈ K ∧ dist w k < ρ)
      (mem_thickening_iff.1 hw)
  have hlog : ∀ w k, k ∈ K → dist w k < ρ → ‖Complex.log (w / k)‖ ≤ 3 / 20 := by
    intro w k hk hd
    obtain ⟨h1, -, -⟩ := hfacts w k hk hd
    have h2 := Complex.norm_log_one_add_half_le_self (z := w / k - 1) (by linarith)
    rw [add_sub_cancel] at h2
    linarith
  have hexpf : ∀ w k, k ∈ K → dist w k < ρ → Complex.exp (f k w) = w := by
    intro w k hk hd
    obtain ⟨-, hw0, hk0⟩ := hfacts w k hk hd
    simp only [hf, Complex.exp_add]
    rw [hLe k hk, Complex.exp_log (div_ne_zero hw0 hk0), mul_div_cancel₀ _ hk0]
  have hwell : ∀ w k k', k ∈ K → dist w k < ρ → k' ∈ K → dist w k' < ρ → f k w = f k' w := by
    intro w k k' hk hd hk' hd'
    obtain ⟨-, hw0, -⟩ := hfacts w k hk hd
    have h1 : Complex.exp (f k w - f k' w) = 1 := by
      rw [Complex.exp_sub, hexpf w k hk hd, hexpf w k' hk' hd', div_self hw0]
    have h2 : dist k k' < δ := by
      have := dist_triangle_left k k' w
      linarith
    have h3 := hu k hk k' hk' h2
    rw [dist_eq_norm] at h3
    have h4 : ‖f k w - f k' w‖ < 2 := by
      have e1 : f k w - f k' w = (L k - L k') + (Complex.log (w / k) - Complex.log (w / k')) := by
        simp only [hf]; ring
      rw [e1]
      refine (norm_add_le _ _).trans_lt ?_
      have := norm_sub_le (Complex.log (w / k)) (Complex.log (w / k'))
      linarith [hlog w k hk hd, hlog w k' hk' hd']
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    have h5 : n = 0 := by
      by_contra hne
      have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [hn, norm_mul, Complex.norm_intCast] at h4
      have h7 : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two, mul_one]
      rw [h7] at h4
      nlinarith [Real.pi_gt_three]
    rw [h5, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  set O : Window := ⟨thickening ρ K, isOpen_thickening⟩ with hO
  have hOp : points O = thickening ρ K := rfl
  refine ⟨O, ⟨0, fun w => f (g w) w⟩, self_subset_thickening hρ0 K, ?_, ?_, rfl, ?_, ?_⟩
  · have e1 : thickening ρ K = (fun p : ℂ × ℂ => p.1 + p.2) '' (K ×ˢ ball (0 : ℂ) ρ) := by
      ext w
      rw [mem_thickening_iff]
      constructor
      · rintro ⟨k, hk, hd⟩
        refine ⟨(k, w - k), ⟨hk, ?_⟩, by ring⟩
        rwa [mem_ball_zero_iff, ← dist_eq_norm]
      · rintro ⟨⟨k, v⟩, ⟨hk, hv⟩, rfl⟩
        exact ⟨k, hk, by rwa [dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff]⟩
    rw [hOp, e1]
    exact (hKc.prod ⟨⟨0, mem_ball_self hρ0⟩, (convex_ball (0 : ℂ) ρ).isPreconnected⟩).image _
      (continuous_fst.add continuous_snd).continuousOn
  · rw [hOp]
    exact hK.isBounded.thickening.isCompact_closure
  · intro w0 hw0
    obtain ⟨hk, hd⟩ := hgs w0 hw0
    have h1 : (fun w => f (g w) w) =ᶠ[𝓝 w0] f (g w0) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hd),
        isOpen_thickening.mem_nhds hw0] with w hw hwt
      obtain ⟨hk', hd'⟩ := hgs w hwt
      exact hwell w _ _ hk' hd' hk (mem_ball.1 hw)
    have h2 : w0 / g w0 ∈ slitPlane := by
      have h3 := Complex.mem_slitPlane_of_norm_lt_one (z := w0 / g w0 - 1)
        ((hfacts w0 _ hk hd).1.trans (by norm_num))
      rwa [add_sub_cancel] at h3
    have h4 : DifferentiableAt ℂ (f (g w0)) w0 :=
      (differentiableAt_const _).add ((differentiableAt_id.div_const _).clog h2)
    exact (h4.congr_of_eventuallyEq h1).differentiableWithinAt
  · intro w hw
    obtain ⟨hk, hd⟩ := hgs w hw
    change Complex.exp (f (g w) w) = w - 0
    rw [sub_zero]
    exact hexpf w _ hk hd

end IGBlueprint.Lib.N28_2
