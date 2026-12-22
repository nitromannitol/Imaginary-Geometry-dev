import IGBlueprint.Lib.N54_1FinBank
import IGBlueprint.Lib.N54_1FinHit
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Node 54.1: shores under conformal maps and changes of time

`carry`: step 4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N54_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin

/-- Nearby times are times of the path. -/
theorem time_near {τ : ℝ → ℝ} {y r : ℝ} (hr : 0 < r) (hc : ContinuousOn τ (Icc (y - r) (y + r))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ u, |u - y| < δ' → u ∈ Icc (y - r) (y + r) ∧ |τ u - τ y| < δ := by
  have h1 : Icc (y - r) (y + r) ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have h2 : ∀ᶠ u in 𝓝 y, dist (τ u) (τ y) < δ := (hc.continuousAt h1).eventually (ball_mem_nhds _ hδ)
  obtain ⟨δ', h3, h4⟩ := Metric.eventually_nhds_iff.1 (h2.and h1)
  exact ⟨δ', h3, fun u hu => ⟨(h4 hu).2, (h4 hu).1⟩⟩

/-- Times near the time of the contact are met near the contact. -/
theorem time_onto {τ : ℝ → ℝ} {y r : ℝ} (hr : 0 < r) (hm : StrictMonoOn τ (Icc (y - r) (y + r)))
    (hc : ContinuousOn τ (Icc (y - r) (y + r))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' > 0, ∀ v, |v - τ y| < δ' → ∃ u, |u - y| < δ ∧ u ∈ Icc (y - r) (y + r) ∧ τ u = v ∧ (τ y < v ↔ y < u) ∧ (v < τ y ↔ u < y) := by
  set d := min δ r / 2 with hd
  have d0 : 0 < d := half_pos (lt_min hδ hr)
  have d1 : d < δ := (half_lt_self (lt_min hδ hr)).trans_le (min_le_left _ _)
  have d2 : d < r := (half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _)
  have i0 : y ∈ Icc (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have i1 : y - d ∈ Icc (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have i2 : y + d ∈ Icc (y - r) (y + r) := ⟨by linarith, by linarith⟩
  have k1 : τ (y - d) < τ y := hm i1 i0 (by linarith)
  have k2 : τ y < τ (y + d) := hm i0 i2 (by linarith)
  refine ⟨min (τ y - τ (y - d)) (τ (y + d) - τ y), lt_min (sub_pos.2 k1) (sub_pos.2 k2), fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hv
  have h3 := (abs_lt.1 h1).1
  have h4 := (abs_lt.1 h2).2
  have hsub : Icc (y - d) (y + d) ⊆ Icc (y - r) (y + r) := Icc_subset_Icc i1.1 i2.2
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (show y - d ≤ y + d by linarith) (hc.mono hsub)
    (show v ∈ Icc (τ (y - d)) (τ (y + d)) from ⟨by linarith, by linarith⟩)
  exact ⟨u, abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, hsub hu, rfl, hm.lt_iff_lt i0 (hsub hu), hm.lt_iff_lt (hsub hu) i0⟩

theorem halfDisk_shrink {W : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hW : ContinuousOn W (closure (halfDisk R))) {U : Set ℂ} (hU : IsOpen U)
    (h0 : W 0 ∈ U) : ∃ r > 0, r < R ∧ ∀ z ∈ closure (halfDisk r), W z ∈ U := by
  have m0 : (0 : ℂ) ∈ closure (halfDisk R) := by
    refine cdisk_sub hR le_rfl ⟨le_rfl, ?_⟩
    rw [norm_zero]; exact hR.le
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 ((hW 0 m0).eventually (hU.mem_nhds h0))
  refine ⟨min r R / 2, half_pos (lt_min hr hR), (half_lt_self (lt_min hr hR)).trans_le (min_le_right _ _), fun z hz => h1 ⟨?_, ?_⟩⟩
  · have h2 : closure (halfDisk (min r R / 2)) ⊆ closedBall (0 : ℂ) (min r R / 2) :=
      closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (h2 hz)).trans_lt
      ((half_lt_self (lt_min hr hR)).trans_le (min_le_left _ _)))
  · exact closure_mono (halfDisk_mono ((half_lt_self (lt_min hr hR)).trans_le (min_le_right _ _)).le) hz

/-- **Step 4.** -/
theorem carry (k b : ℝ) : Carry k b := by
  rintro e a c a' c' x₁ x₂ y₁ y₂ G U τ σ hU hG hGi ⟨rfl, r₁, hr₁, m₁, c₁, h₁⟩ ⟨rfl, r₂, hr₂, m₂, c₂, h₂⟩ ⟨W, R, hW⟩
  have i₁ : y₁ ∈ Icc (y₁ - r₁) (y₁ + r₁) := ⟨by linarith, by linarith⟩
  have i₂ : y₂ ∈ Icc (y₂ - r₂) (y₂ + r₂) := ⟨by linarith, by linarith⟩
  have hc0 : c (σ y₂) ∈ U := (h₂ _ i₂).1
  obtain ⟨R', hR', hRR, hWU⟩ := halfDisk_shrink hW.pos hW.cont hU (by rw [hW.zero]; exact hc0)
  have hsub : closure (halfDisk R') ⊆ closure (halfDisk R) := closure_mono (halfDisk_mono hRR.le)
  have hWU' : ∀ z ∈ halfDisk R', W z ∈ U := fun z hz => hWU z (subset_closure hz)
  refine ⟨G ∘ W, R', hR', hG.continuousOn.comp (hW.cont.mono hsub) hWU, hGi.comp (hW.inj.mono hsub) hWU,
    hG.comp (hW.hol.mono (halfDisk_mono hRR.le)) hWU', ?_, ?_, ?_, fun δ hδ => ?_, fun δ hδ => ?_, fun ρ hρ δ hδ => ?_, fun δ hδ => ?_⟩
  · show G (W 0) = _
    rw [hW.zero, (h₂ _ i₂).2]
  · rw [(h₁ _ i₁).2, (h₂ _ i₂).2, hW.meet]
  · obtain ⟨δ, hδ, h3⟩ := hW.off
    obtain ⟨δ₁, hδ₁, k1⟩ := time_near hr₁ c₁ hδ
    obtain ⟨δ₂, hδ₂, k2⟩ := time_near hr₂ c₂ hδ
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => ⟨fun u hu h4 => ?_, fun u hu h4 => ?_⟩⟩
    · obtain ⟨k3, k4⟩ := k1 u (hu.trans_le (min_le_left _ _))
      rw [(h₁ u k3).2] at h4
      exact (h3 z (halfDisk_mono hRR.le hz)).1 _ k4 (hGi (h₁ u k3).1 (hWU' z hz) h4)
    · obtain ⟨k3, k4⟩ := k2 u (hu.trans_le (min_le_right _ _))
      rw [(h₂ u k3).2] at h4
      exact (h3 z (halfDisk_mono hRR.le hz)).2 _ k4 (hGi (h₂ u k3).1 (hWU' z hz) h4)
  · obtain ⟨δ', hδ', h3⟩ := time_onto hr₂ m₂ c₂ hδ
    filter_upwards [hW.fwd δ' hδ'] with x ⟨v, hv, h4⟩
    obtain ⟨u, k1, k2, rfl, k3, -⟩ := h3 v (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    refine ⟨u, ⟨k3.1 hv.1, by linarith [(abs_lt.1 k1).2]⟩, ?_⟩
    show _ = G (W _)
    rw [← h4, (h₂ u k2).2]
  · obtain ⟨δ', hδ', h3⟩ := time_onto hr₂ m₂ c₂ hδ
    filter_upwards [hW.bwd δ' hδ'] with x ⟨v, hv, h4⟩
    obtain ⟨u, k1, k2, rfl, -, k3⟩ := h3 v (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    refine ⟨u, ⟨by linarith [(abs_lt.1 k1).1], k3.1 hv.2⟩, ?_⟩
    show _ = G (W _)
    rw [← h4, (h₂ u k2).2]
  · -- the trap is pulled back
    obtain ⟨δ₁, hδ₁, k1⟩ := time_onto hr₁ m₁ c₁ hδ
    obtain ⟨δ₂, hδ₂, k2⟩ := time_onto hr₂ m₂ c₂ hδ
    obtain ⟨ε, hε, htrap⟩ := hW.trap (min ρ R') (lt_min hρ hR') (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
    set N : Set ℂ := U ∩ ball (c (σ y₂)) ε with hN
    have hNo : IsOpen N := hU.inter isOpen_ball
    have hd := hG.mono (inter_subset_left : N ⊆ U)
    have hi := hGi.mono (inter_subset_left : N ⊆ U)
    set Φ := QuantumZipper.CA.univalentOPH hNo hd hi with hΦ
    have hinv : ∀ z ∈ N, Φ.symm (G z) = z := fun z hz => QuantumZipper.CA.univalentOPH_symm_apply_apply hNo hd hi hz
    have htg : IsOpen (G '' N) := by
      have := Φ.open_target
      rwa [hΦ, QuantumZipper.CA.univalentOPH_target] at this
    have hcont : ContinuousOn Φ.symm (G '' N) := by
      have := Φ.continuousOn_symm
      rwa [hΦ, QuantumZipper.CA.univalentOPH_target] at this
    have hc' : c' y₂ = G (c (σ y₂)) := (h₂ _ i₂).2
    obtain ⟨ε', hε', h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (htg.mem_nhds (show c' y₂ ∈ G '' N from ⟨_, ⟨hc0, mem_ball_self hε⟩, hc'.symm⟩))
    refine ⟨ε', hε', fun M hM hMc hMa hMb hcl => ?_⟩
    have hMN : M ⊆ G '' N := hM.trans (ball_subset_closedBall.trans h3)
    have hclN : closure M ⊆ G '' N := (closure_minimal (hM.trans ball_subset_closedBall) isClosed_closedBall).trans h3
    have back : ∀ q ∈ Φ.symm '' M, q ∈ N ∧ G q ∈ M := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hMN hp
      rw [hinv z hz]
      exact ⟨hz, hp⟩
    have h4 := htrap (Φ.symm '' M) (fun q hq => (back q hq).1.2) (hMc.image _ (hcont.mono hMN)) (fun v hv h5 => ?_)
      (fun v hv h5 => ?_) ?_
    · intro p hp
      obtain ⟨z, hz, rfl⟩ := hMN hp
      obtain ⟨w, hw, h6⟩ := h4 ⟨_, hp, hinv z hz⟩
      exact ⟨w, ⟨hw.1, ball_subset_ball (min_le_left _ _) hw.2⟩, congrArg G h6⟩
    · obtain ⟨u, k3, k4, rfl, -⟩ := k1 v (hv.trans_le (min_le_left _ _))
      refine hMa u k3 ?_
      rw [(h₁ u k4).2]; exact (back _ h5).2
    · obtain ⟨u, k3, k4, rfl, -⟩ := k2 v (hv.trans_le (min_le_right _ _))
      refine hMb u k3 ?_
      rw [(h₂ u k4).2]; exact (back _ h5).2
    · obtain ⟨η, hη, h5⟩ := Metric.eventually_nhds_iff.1 hcl
      obtain ⟨η', hη', h6⟩ := time_onto hr₂ m₂ c₂ hη
      refine Metric.eventually_nhds_iff.2 ⟨η', hη', fun v hv => ?_⟩
      obtain ⟨u, k3, k4, rfl, -⟩ := h6 v hv
      have h7 := h5 (y := u) k3
      obtain ⟨z, hz, h8⟩ := hclN h7
      have h9 : c (σ u) = Φ.symm (c' u) := by
        rw [← h8, hinv z hz]
        refine hGi (h₂ u k4).1 hz.1 ?_
        rw [h8, (h₂ u k4).2]
      rw [h9]
      exact ((hcont.continuousWithinAt (hclN h7)).mono hMN).mem_closure_image h7
  · obtain ⟨δ', hδ', h3⟩ := time_onto hr₁ m₁ c₁ hδ
    refine (hW.dense δ' hδ').near one_pos fun x ⟨hx, v, hv, h4⟩ _ => ⟨hx, ?_⟩
    obtain ⟨u, k1, k2, rfl, k3, -⟩ := h3 v (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    refine ⟨u, ⟨k3.1 hv.1, by linarith [(abs_lt.1 k1).2]⟩, ?_⟩
    show _ = G (W _)
    rw [← h4, (h₁ u k2).2]

end IGBlueprint.Lib.N54_1Fin
