import IGBlueprint.Lib.N13_2FinSA
import InteractingSLE.Foundations.Loewner.TraceClose

/-!
# Node 13.2: steering along a simple arc

`steer_arc`: for a simple arc `γ` from `0` into the half-plane, an open set `O` around it and a radius `ρ`, there
are a time `s`, a driver `U` and a tolerance such that for every driver within the tolerance the points outside `O`
are alive at time `s`, uniformly, and some point of the ball of radius `ρ` around the end of `γ` is not.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N13_2Fin

open QuantumZipper (H Hbar IsForwardSol fwdHull fwdMap fwdMapInv)
open InteractingSLE (fillH IsLoewnerTraceLT)
open IGBlueprint.Lib.N5_4Fin

/-- **Uniform stability** of the points of a set. -/
theorem keep {U : ℝ → ℝ} (hU : Continuous U) {τ : ℝ} (hτ : 0 ≤ τ) {Z : Set ℂ} (hZ : ∀ z ∈ Z, 0 ≤ z.im) {m : ℝ}
    (hm : 0 < m) (hl : ∀ z ∈ Z, Alive U z τ ∧ ∀ t ∈ Icc 0 τ, m ≤ ‖fwdMap U t z‖) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ W : ℝ → ℝ, Continuous W → (∀ t ∈ Icc 0 τ, |U t - W t| ≤ ε) → ∀ z ∈ Z, Alive W z τ ∧
      ∀ t ∈ Icc 0 τ, ‖fwdMap U t z - fwdMap W t z‖ ≤ r ∧ m / 2 ≤ ‖fwdMap W t z‖ := by
  set δ := m / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨ε, hε, hεδ, hcmp, hcmp'⟩ : ∃ ε > 0, ε ≤ δ ∧ cmpErr δ τ 0 ε < 2 * δ ∧ cmpErr δ τ 0 ε ≤ r := by
    have hc : Continuous fun e : ℝ => cmpErr δ τ 0 e := by unfold cmpErr; fun_prop
    have h0 : cmpErr δ τ 0 0 = 0 := by simp [cmpErr]
    have hpos : 0 < min (2 * δ) r := by positivity
    obtain ⟨q, hq, hball⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually (gt_mem_nhds (h0.trans_lt hpos)))
    have hh := hball (show dist (min (q / 2) δ) 0 < q by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith))
    exact ⟨min (q / 2) δ, by positivity, min_le_right _ _, hh.trans_le (min_le_left _ _),
      (hh.trans_le (min_le_right _ _)).le⟩
  refine ⟨ε, hε, fun W hW hWU z hz => ?_⟩
  obtain ⟨⟨u, hu⟩, hlz⟩ := hl z hz
  have hl' : ∀ t ∈ Icc (0 : ℝ) τ, 4 * δ ≤ ‖u t‖ := fun t ht => by
    rw [← InteractingSLE.fwdMap_eq_of_isForwardSol hU hu ht]
    exact (by linarith : 4 * δ ≤ m).trans (hlz t ht)
  obtain ⟨v, hv, hclose⟩ := transfer hU hW (hZ z hz) hu hτ hδ0 hl' hWU hεδ hcmp
  refine ⟨⟨v, hv⟩, fun t ht => ?_⟩
  have h1 := hclose t ht
  have h2 := hlz t ht
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hU hu ht] at h2 ⊢
  rw [InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ht]
  refine ⟨h1.trans hcmp', ?_⟩
  have h3 := norm_sub_norm_le (u t) (v t)
  linarith

namespace Drv

variable {U : ℝ → ℝ} {τ : ℝ} {η : ℝ → ℂ} (S : Drv U τ η)
include S

theorem zero_mem : (0 : ℂ) ∈ η '' Icc 0 τ := ⟨0, ⟨le_rfl, S.hτ.le⟩, S.zero⟩

theorem alive_out {z : ℂ} (hz : 0 ≤ z.im) (hη : z ∉ η '' Icc 0 τ) : Alive U z τ := by
  rcases mem_H_or_real hz with hH | hr
  · exact QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull S.hτ.le hH fun h => hη (S.hull_end h)
  · rw [hr] at hη ⊢
    refine Alive.of_real S.hU ?_ S.hτ.le fun h => hη ?_
    · rw [S.hU0]
      intro h0
      rw [h0] at hη
      exact hη (by simpa using S.zero_mem)
    · exact closure_minimal S.hull_end (isCompact_Icc.image_of_continuousOn S.cont).isClosed h

/-- Outside an open set around the arc, all points are alive at the end, uniformly. -/
theorem outer_lower {O : Set ℂ} (hO : IsOpen O) (hsub : η '' Icc 0 τ ⊆ O) :
    ∃ c > 0, ∀ z : ℂ, 0 ≤ z.im → z ∉ O → Alive U z τ ∧ ∀ t ∈ Icc 0 τ, c ≤ ‖fwdMap U t z‖ := by
  obtain ⟨M, -, hM⟩ := InteractingSLE.exists_abs_le_of_continuous S.hU τ
  set C := 24 * M + 8 * Real.sqrt τ with hC
  have hal : ∀ z : ℂ, 0 ≤ z.im → z ∉ O → Alive U z τ := fun z hz hz' =>
    S.alive_out hz fun h => hz' (hsub h)
  set K : Set ℂ := {z | 0 ≤ z.im} ∩ Oᶜ ∩ closedBall 0 (C + 1) with hK
  have hKc : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_left ?_
    exact (isClosed_le continuous_const continuous_im).inter hO.isClosed_compl
  obtain ⟨m, hm, hl⟩ := lower_of_compact S.hU S.hτ.le hKc fun z hz => hal z hz.1.1 hz.1.2
  refine ⟨min m 1, lt_min hm one_pos, fun z hz hz' => ⟨hal z hz hz', fun t ht => ?_⟩⟩
  by_cases hzC : ‖z‖ ≤ C + 1
  · exact (min_le_left _ _).trans (hl z ⟨⟨hz, hz'⟩, mem_closedBall_zero_iff.2 hzC⟩ t ht)
  · have h1 := norm_sub_le_alive S.hU S.hU0 S.hτ.le hM hz (hal z hz hz') ht
    have h2 := norm_sub_norm_le z (fwdMap U t z)
    rw [norm_sub_rev] at h2
    exact (min_le_right _ _).trans (by linarith [not_le.1 hzC])

/-- The points of the axis over the end of the arc. -/
theorem tip_lim : Tendsto (fun y : ℝ => fwdMapInv U τ (y * I)) (𝓝[>] 0) (𝓝 (η τ)) := by
  have ht : IsLoewnerTraceLT U τ η := ⟨S.zero, S.cont.mono Ico_subset_Icc_self,
    fun t h0 h1 => S.hull t ⟨h0, h1.le⟩⟩
  refine (InteractingSLE.TraceClose.tendsto_fwdMapInv_tip_of_isLoewnerTraceLT ht S.hU S.hU0 S.hτ S.cont).comp ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun y : ℝ => (y : ℂ) * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    show 0 < ((y : ℂ) * I).im
    simpa using hy

end Drv

/-- **Steering along a simple arc.** -/
theorem steer_arc {γ : ℝ → ℂ} (h : SArc γ) {O : Set ℂ} (hO : IsOpen O) (hsub : γ '' Icc 0 1 ⊆ O) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ s : ℝ, 0 < s ∧ ∃ U : ℝ → ℝ, Continuous U ∧ U 0 = 0 ∧ ∃ m > 0, ∃ ε > 0,
      ∀ W : ℝ → ℝ, Continuous W → (∀ t ∈ Icc 0 s, |U t - W t| ≤ ε) →
        (∀ z : ℂ, 0 ≤ z.im → z ∉ O → Alive W z s ∧ ∀ t ∈ Icc 0 s, m ≤ ‖fwdMap W t z‖) ∧
        ∃ z ∈ ball (γ 1) ρ, z ∈ fwdHull W s := by
  obtain ⟨U, τ, η, S, himg, htip⟩ := h.exists_drive
  have h1H : 0 < (γ 1).im := h.mem ⟨zero_lt_one, le_rfl⟩
  set R := min ρ (γ 1).im with hR
  have hR0 : 0 < R := lt_min hρ h1H
  have hballH : ball (γ 1) R ⊆ H := fun z hz => by
    have h1 := abs_im_le_norm (z - γ 1)
    have h2 : ‖z - γ 1‖ < R := by rwa [mem_ball_iff_norm] at hz
    rw [sub_im] at h1
    have h3 := (abs_lt.1 (h1.trans_lt h2)).1
    have h4 : R ≤ (γ 1).im := min_le_right _ _
    show 0 < z.im
    linarith
  -- two points near the end, seen at different heights
  have hev := (Metric.tendsto_nhds.1 S.tip_lim (R / 6) (by positivity))
  rw [htip] at hev
  obtain ⟨q, hq, hqs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hq0 : (0 : ℝ) < q := hq
  set y₁ := q / 2 with hy₁
  set y₂ := q / 200 with hy₂
  set z₁ := fwdMapInv U τ (y₁ * I) with hz₁
  set z₂ := fwdMapInv U τ (y₂ * I) with hz₂
  have d1 : dist z₁ (γ 1) < R / 6 := hqs ⟨by positivity, by rw [hy₁]; linarith⟩
  have d2 : dist z₂ (γ 1) < R / 6 := hqs ⟨by positivity, by rw [hy₂]; linarith⟩
  have m1 : ((y₁ : ℂ) * I) ∈ H := by show 0 < ((y₁ : ℂ) * I).im; simpa using by positivity
  have m2 : ((y₂ : ℂ) * I) ∈ H := by show 0 < ((y₂ : ℂ) * I).im; simpa using by positivity
  have c1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.hU S.hU0 S.hτ.le m1
  have c2 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.hU S.hU0 S.hτ.le m2
  have f1 : fwdMap U τ z₁ = y₁ * I := QuantumZipper.RS.fwdMap_fwdMapInv S.hU S.hU0 S.hτ.le m1
  have f2 : fwdMap U τ z₂ = y₂ * I := QuantumZipper.RS.fwdMap_fwdMapInv S.hU S.hU0 S.hτ.le m2
  have a1 : Alive U z₁ τ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull S.hτ.le c1.1 c1.2
  have a2 : Alive U z₂ τ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull S.hτ.le c2.1 c2.2
  obtain ⟨c, hc, hout⟩ := S.outer_lower hO (by rw [himg]; exact hsub)
  obtain ⟨m, hm, hlow⟩ := lower_of_compact S.hU S.hτ.le (K := {z₁, z₂}) (by simp) (by
    rintro z (rfl | rfl)
    · exact a1
    · exact a2)
  obtain ⟨ε, hε, hk⟩ := keep S.hU S.hτ.le (Z := {z | 0 ≤ z.im ∧ z ∉ O} ∪ {z₁, z₂}) (m := min m c) (by
      rintro z (hz | rfl | rfl)
      · exact hz.1
      · exact (show 0 < z₁.im from c1.1).le
      · exact (show 0 < z₂.im from c2.1).le) (lt_min hm hc) (by
      rintro z (hz | hz)
      · exact ⟨(hout z hz.1 hz.2).1, fun t ht => (min_le_right _ _).trans ((hout z hz.1 hz.2).2 t ht)⟩
      · refine ⟨?_, fun t ht => (min_le_left _ _).trans (hlow z hz t ht)⟩
        rcases hz with rfl | rfl
        · exact a1
        · exact a2) (r := q / 200) (by positivity)
  refine ⟨τ, S.hτ, U, S.hU, S.hU0, min m c / 2, by positivity, ε, hε, fun W hW hWU => ⟨fun z hz hzO => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hk W hW hWU z (Or.inl ⟨hz, hzO⟩)
    exact ⟨h1, fun t ht => (h2 t ht).2⟩
  by_contra hcon
  push Not at hcon
  have hτI : τ ∈ Icc 0 τ := ⟨S.hτ.le, le_rfl⟩
  have hball : ball z₁ (5 / 6 * R) ⊆ H \ fwdHull W τ := fun z hz => by
    have h1 : z ∈ ball (γ 1) R := by
      rw [mem_ball] at hz ⊢
      have := dist_triangle z z₁ (γ 1)
      linarith
    exact ⟨hballH h1, hcon z (ball_subset_ball (min_le_left _ _) h1)⟩
  have hH := harnack (φ := fwdMap W τ) (c := z₁) (z := z₂) (R := 5 / 6 * R) (by positivity)
    ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hW S.hτ.le).mono hball)
    ((QuantumZipper.FwdHolo.mapsTo_fwdMap hW S.hτ.le).mono_left hball) (by
      rw [← dist_eq_norm]
      have := dist_triangle_right z₂ z₁ (γ 1)
      linarith)
  have g1 := ((hk W hW hWU z₁ (Or.inr (Or.inl rfl))).2 τ hτI).1
  have g2 := ((hk W hW hWU z₂ (Or.inr (Or.inr rfl))).2 τ hτI).1
  have g1' := (abs_le.1 ((abs_im_le_norm _).trans g1)).2
  have g2' := (abs_le.1 ((abs_im_le_norm _).trans g2)).1
  rw [f1, sub_im] at g1'
  rw [f2, sub_im] at g2'
  have e1 : ((y₁ : ℂ) * I).im = y₁ := by simp
  have e2 : ((y₂ : ℂ) * I).im = y₂ := by simp
  rw [e1] at g1'
  rw [e2] at g2'
  rw [hy₁] at g1'
  rw [hy₂] at g2'
  linarith

end IGBlueprint.Lib.N13_2Fin
