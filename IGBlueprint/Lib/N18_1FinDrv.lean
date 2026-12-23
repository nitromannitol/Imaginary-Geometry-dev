import IGBlueprint.Lib.N18_1FinPar

/-!
# Node 18.1: convergence of paths gives convergence of traces and drivers, second part

`time_seq`: the capacities of matched initial pieces converge. `appr_of_fd`: the main statement.
-/

set_option autoImplicit false

noncomputable section

open Complex Set Metric Filter Topology
open scoped Real NNReal ENNReal
open QuantumZipper (H Hbar fwdHull)
open InteractingSLE InteractingSLE.YuanCharacterisation

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.N4_5ZF
open IGBlueprint.Lib.StrongMarkov (GoodSt hull_eq_fillH continuous_realDriver realDriver_zero)

theorem hcap_stage {c : Stage} (hc : c ∈ GoodSt) (s : ℝ≥0) (hK : IsHPHull (fillH (c.η '' Icc 0 s))) :
    HPHull.hcap ⟨fillH (c.η '' Icc 0 s), hK⟩ = 2 * s := by
  exact (InteractingSLE.HPHull.hcap_congr (B := ⟨_, isHPHull_fwdHull (continuous_realDriver hc) s.2⟩)
    (hull_eq_fillH hc s).symm).trans
    (InteractingSLE.Theorem14.GW4Ident.hcap_fwdHull_eq (continuous_realDriver hc) s.2)

theorem hull_stage {c : Stage} (hc : c ∈ GoodSt) (s : ℝ≥0) : IsHPHull (fillH (c.η '' Icc 0 s)) := by
  rw [← hull_eq_fillH hc s]; exact isHPHull_fwdHull (continuous_realDriver hc) s.2

theorem eta_cont {c : Stage} (hc : c ∈ GoodSt) : Continuous c.η := N2_5.continuous_eta_of_generated hc.1

theorem cont_tm : ContinuousOn (fun u : unitInterval => tm u) {u | (u : ℝ) < 1} := by
  refine continuous_real_toNNReal.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_)
  have : (u : ℝ) < 1 := hu
  linarith

section

attribute [local instance] CurveBorel.sphMetric

variable {a : Stage} (ha : a ∈ GoodSt) {b : ℕ → Stage} (hb : ∀ n, b n ∈ GoodSt)
  {E : ℕ → unitInterval ≃o unitInterval} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
  (hE : ∀ k u, sdist (raw (b k) u) (raw a (E k u)) ≤ ε k)
include ha hb hε hE

/-- **The capacities of matched initial pieces converge.** -/
theorem time_seq {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {x : ℕ → unitInterval} {x₀ : unitInterval}
    (hx1 : ∀ k, (x k : ℝ) < 1) (hx0 : (x₀ : ℝ) < 1) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => ((tm ((E (φ k)).symm (x k)) : ℝ≥0) : ℝ)) atTop (𝓝 (tm x₀)) := by
  set γ : ℝ → ℂ := fun u => a.η (tm (projIcc 0 1 zero_le_one (u * x₀) : unitInterval)) with hγ
  set γn : ℕ → ℝ → ℂ := fun k u =>
    (b (φ k)).η (tm ((E (φ k)).symm (projIcc 0 1 zero_le_one (u * x k)) : unitInterval)) with hγn
  have hproj : ∀ (v : unitInterval), (v : ℝ) < 1 → ∀ u ∈ Icc (0 : ℝ) 1,
      ((projIcc 0 1 zero_le_one (u * v) : unitInterval) : ℝ) < 1 := by
    intro v hv u hu
    have h1 : u * v ≤ v := mul_le_of_le_one_left v.2.1 hu.2
    rw [projIcc_of_mem zero_le_one ⟨mul_nonneg hu.1 v.2.1, h1.trans v.2.2⟩]
    exact h1.trans_lt hv
  have hcontg : ∀ {c : Stage}, c ∈ GoodSt → ∀ e : unitInterval ≃o unitInterval, ∀ v : unitInterval, (v : ℝ) < 1 →
      ContinuousOn (fun u : ℝ => c.η (tm ((e.symm (projIcc 0 1 zero_le_one (u * v)) : unitInterval) : ℝ))) (Icc 0 1) := by
    intro c hc e v hv
    refine (eta_cont hc).comp_continuousOn (cont_tm.comp (Continuous.continuousOn ?_) fun u hu => ?_)
    · exact e.symm.continuous.comp (continuous_projIcc.comp (by fun_prop))
    · exact symm_lt e (hproj v hv u hu)
  have hγc : ContinuousOn γ (Icc 0 1) := hcontg ha (OrderIso.refl _) x₀ hx0
  have hγnc : ∀ k, ContinuousOn (γn k) (Icc 0 1) := fun k => hcontg (hb _) _ _ (hx1 k)
  have hconv : TendstoUniformlyOn γn γ atTop (Icc 0 1) := by
    refine unif_of_seq hγc fun χ hχ t ht t₀ ht₀ hlim => ⟨id, tendsto_id, ?_⟩
    refine eta_seq ha hb hε hE (φ := φ ∘ χ) (hφ.comp hχ.tendsto_atTop)
      (x := fun k => projIcc 0 1 zero_le_one (t k * x (χ k))) (x₀ := projIcc 0 1 zero_le_one (t₀ * x₀))
      (fun k => hproj _ (hx1 _) _ (ht k)) (hproj _ hx0 _ ht₀) ?_
    refine (continuous_projIcc.tendsto _).comp (hlim.mul ?_)
    exact (continuous_subtype_val.tendsto x₀).comp (hx.comp hχ.tendsto_atTop)
  -- bounds
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hconv 1 one_pos)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hR : 0 < M + 1 := by linarith
  have hbd : ∀ u ∈ Icc (0 : ℝ) 1, ‖γ u‖ < M + 1 := fun u hu => by linarith [hM u hu]
  have hbdn : ∀ n, ∀ u ∈ Icc (0 : ℝ) 1, ‖γn (n + N) u‖ < M + 1 := fun n u hu => by
    have h1 := hN (n + N) (Nat.le_add_left _ _) u hu
    rw [dist_comm, dist_eq_norm] at h1
    linarith [hM u hu, norm_sub_norm_le (γn (n + N) u) (γ u)]
  have hker := kernelConvergesTo_fillH hR hγc hbd (fun n => hγnc (n + N)) hbdn
    ((tendstoUniformlyOn_iff_seq_tendstoUniformlyOn.1 hconv) _ (tendsto_add_atTop_nat N))
  have e1 : γ '' Icc 0 1 = a.η '' Icc 0 (tm x₀) := piece (OrderIso.refl _) hx0
  have e2 : ∀ n, γn n '' Icc 0 1 = (b (φ n)).η '' Icc 0 (tm ((E (φ n)).symm (x n) : unitInterval)) := fun n =>
    piece _ (hx1 n)
  simp only [e1, e2] at hker
  have hsub : ∀ n, fillH ((b (φ (n + N))).η '' Icc 0 (tm ((E (φ (n + N))).symm (x (n + N)) : unitInterval))) ⊆
      ball 0 (M + 1) := fun n => by
    refine fillH_subset_ball hR ?_
    rw [(isCompact_Icc.image (eta_cont (hb _))).isClosed.closure_eq, ← e2]
    rintro _ ⟨u, hu, rfl⟩
    exact mem_ball_zero_iff.2 (hbdn n u hu)
  have hlim := tendsto_hcap_of_kernelConvergesTo_H
    (A := fun n => ⟨_, hull_stage (hb (φ (n + N))) (tm ((E (φ (n + N))).symm (x (n + N)) : unitInterval))⟩)
    (B := ⟨_, hull_stage ha (tm x₀)⟩) hsub hker
  simp only [hcap_stage (hb _), hcap_stage ha] at hlim
  have h2 := hlim.div_const 2
  simp only [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ))] at h2
  exact (tendsto_add_atTop_iff_nat (f := fun k => ((tm ((E (φ k)).symm (x k) : unitInterval) : ℝ≥0) : ℝ)) N).1 h2

end

end IGBlueprint.Lib.N18_1Fin
