import IGBlueprint.Lib.N3_2ZhanUniform

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace IGBlueprint.Lib.N3_2

/-- The log ratio of the two positive gaps has nonpositive drift
(Zhan 3.10–3.11). -/
theorem intermediate_log_ratio_drift_nonpos {k ρ X₁ X₂ : ℝ} (hk : 0<k) (hk4 : k<4)
    (hρ : 0≤ρ) (h₁ : 0<X₁) (h₂ : X₁<X₂) :
    -((2-k/2)/X₁^2-(2-k/2)/X₂^2)+(1/X₁-1/X₂)*intermediateJ k ρ X₁ X₂≤0 := by
  have hΔ := sub_nonneg.mpr (one_div_le_one_div_of_le h₁ h₂.le)
  have hJ := intermediateJ_upper hk hk4 hρ h₁ h₂
  have he : (1/X₁-1/X₂)*((2-k/2)/X₁+(2-k/2)/X₂) = (2-k/2)/X₁^2-(2-k/2)/X₂^2 := by
    field_simp [h₁.ne',(h₁.trans h₂).ne']
    ring
  linarith only [mul_le_mul_of_nonneg_left hJ hΔ,he]

/-- The exact drift of log X₁ (equation 3.12). -/
theorem intermediate_log_first_drift {k ρ X₁ X₂ : ℝ} (h₁ : X₁≠0) (h₂ : X₂≠0) :
    (2-k/2)/X₁^2-intermediateJ k ρ X₁ X₂/X₁ =
      (2-k/2+(1-X₁/X₂)*intermediateG k ρ (X₁/X₂))/X₁^2 := by
  unfold intermediateJ
  field_simp [h₁,h₂]
  ring

/-- As the positive gap ratio approaches one, the log X₁ drift coefficient
is bounded below by a strictly positive constant. -/
theorem intermediate_log_first_eventually_pos {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    ∀ᶠ x in 𝓝[<] (1:ℝ),0<2-k/2+(1-x)*intermediateG k ρ x := by
  have hg := intermediateG_limit hk hk4 hρ
  have hm : Tendsto (fun x : ℝ=>1-x) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ=>1-x) (𝓝 (1:ℝ)) (𝓝 (1-1)) := tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ=>2-k/2) (𝓝[<] (1:ℝ)) (𝓝 (2-k/2)) := tendsto_const_nhds
  have h := hc.add (hm.mul hg)
  simp only [zero_mul,add_zero] at h
  exact h.eventually (Ioi_mem_nhds (by linarith : 0<2-k/2))

end IGBlueprint.Lib.N3_2
