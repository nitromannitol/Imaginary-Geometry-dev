import IGBlueprint.Lib.N3_2ZhanEndpoint

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Topology

namespace IGBlueprint.Lib.N3_2

/-- The positive-force intermediate drift of Zhan (3.5), with the zero
force solution U₀=1 included as a separate value. -/
def intermediateG (k ρ x : ℝ) : ℝ :=
  if ρ=0 then 0 else ρ+k*x*eulerLogDerivative (2*ρ/k) (4/k-1) x

def intermediateJ (k ρ p₁ p₂ : ℝ) : ℝ := -(1/p₁-1/p₂)*intermediateG k ρ (p₁/p₂)

theorem intermediateG_lower {k ρ x : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (hx : x∈Ico (0:ℝ) 1) : ρ+(k-4)*x/(1-x) ≤ intermediateG k ρ x := by
  by_cases h : ρ=0
  · rw [intermediateG,if_pos h,h,zero_add]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.1) (by linarith [hx.2])
  · have ha : 0<2*ρ/k := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
    have hq : 0<4/k-1 := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
    have hB := (eulerLogDerivative_bounds ha hq hx).1
    rw [intermediateG,if_neg h]
    have he : k*x*(-(4/k-1)/(1-x))=(k-4)*x/(1-x) := by field_simp [hk.ne',ne_of_gt (sub_pos.mpr hx.2)]; ring
    rw [←he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hB (mul_nonneg hk.le hx.1)) _

theorem intermediateG_limit {k ρ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ) :
    Tendsto (intermediateG k ρ) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  change Tendsto (fun x=>intermediateG k ρ x) (𝓝[<] (1:ℝ)) (𝓝 0)
  by_cases h : ρ=0
  · simpa [intermediateG,h] using (tendsto_const_nhds : Tendsto (fun _ : ℝ=>0) (𝓝[<] (1:ℝ)) (𝓝 (0:ℝ)))
  · have ha : 0<2*ρ/k := div_pos (mul_pos (by norm_num) (lt_of_le_of_ne hρ (Ne.symm h))) hk
    have hq : 0<4/k-1 := sub_pos.mpr ((lt_div_iff₀ hk).2 (by linarith))
    simp only [intermediateG,if_neg h]
    have hL := eulerLogDerivative_limit ha hq
    have hc : Tendsto (fun _ : ℝ=>k) (𝓝[<] (1:ℝ)) (𝓝 k) := tendsto_const_nhds
    have hr : Tendsto (fun _ : ℝ=>ρ) (𝓝[<] (1:ℝ)) (𝓝 ρ) := tendsto_const_nhds
    have h' := hr.add ((hc.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul hL)
    have e : ρ+k*1*(-(2*ρ/k)/2)=0 := by field_simp [hk.ne']; ring
    rw [←e]
    exact h'

/-- The upper drift comparison (3.8), sufficient for the positive-force
noncollision part of the intermediate SLE construction. -/
theorem intermediateJ_upper {k ρ p₁ p₂ : ℝ} (hk : 0<k) (hk4 : k<4) (hρ : 0≤ρ)
    (h₁ : 0<p₁) (h₂ : p₁<p₂) :
    intermediateJ k ρ p₁ p₂ ≤ (2-k/2)/p₁+(2-k/2)/p₂ := by
  have hp₂ := h₁.trans h₂
  have hratio : p₁/p₂∈Ico (0:ℝ) 1 := ⟨div_nonneg h₁.le hp₂.le,(div_lt_one hp₂).2 h₂⟩
  have hΔ : 0≤1/p₁-1/p₂ := sub_nonneg.mpr (one_div_le_one_div_of_le h₁ h₂.le)
  have hG := intermediateG_lower hk hk4 hρ hratio
  have he : -(1/p₁-1/p₂)*(ρ+(k-4)*(p₁/p₂)/(1-p₁/p₂)) =
      -ρ*(1/p₁-1/p₂)+(4-k)/p₂ := by
    have hne : 1-p₁/p₂≠0 := (sub_pos.mpr hratio.2).ne'
    field_simp [h₁.ne',hp₂.ne',hne,ne_of_gt (sub_pos.mpr h₂)]
    ring
  calc
    intermediateJ k ρ p₁ p₂ ≤ -(1/p₁-1/p₂)*(ρ+(k-4)*(p₁/p₂)/(1-p₁/p₂)) :=
      mul_le_mul_of_nonpos_left hG (neg_nonpos.mpr hΔ)
    _ = -ρ*(1/p₁-1/p₂)+(4-k)/p₂ := he
    _ ≤ (4-k)/p₂ := by linarith [mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ) hΔ]
    _ = (2-k/2)/p₂+(2-k/2)/p₂ := by ring
    _ ≤ _ := by linarith only [div_le_div_of_nonneg_left (a:=2-k/2) (by linarith) h₁ h₂.le]

end IGBlueprint.Lib.N3_2
