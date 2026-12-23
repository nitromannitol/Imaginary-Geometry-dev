import IGBlueprint.Lib.N77_4FinChtDefs
import IGBlueprint.Lib.ExtWangWuLevelAut
import InteractingSLE.Foundations.Complex.RiemannMap
import InteractingSLE.Foundations.Complex.ExtremalLengthStrip
import InteractingSLE.Foundations.Loewner.HullKernel
import InteractingSLE.Foundations.Loewner.Capacity

/-!
# Node 77.4, chart: automorphisms of the half-plane without fixed points, and `StepNorm`

* `aut_affine`: such an automorphism is, in a suitable coordinate of the half-plane, `z ↦ α z + β`;
* `aut_norm`: it is `z ↦ α z` with `α ≠ 1` or `z ↦ z + β` with `β ≠ 0`;
* `stepNorm`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Function
open scoped Real

namespace IGBlueprint.Lib.N77_4Cht

open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE (isConformalBijection_comp isConformalBijection_invFunOn)

local notation "HH" => QuantumZipper.H

theorem mem_HH {z : ℂ} : z ∈ HH ↔ 0 < z.im := Iff.rfl

theorem conf_affine {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsConformalBijection (fun z : ℂ => (α : ℂ) * z + β) HH HH := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  refine ⟨by fun_prop, fun z hz => ?_, fun z _ w _ h => ?_, fun w hw => ⟨(w - β) / α, ?_, ?_⟩⟩
  · rw [mem_HH] at *
    simpa using mul_pos hα hz
  · simpa [hα'] using h
  · rw [mem_HH] at *
    rw [div_ofReal_im]
    simpa using div_pos hw hα
  · field_simp; ring

/-- An automorphism of the half-plane without fixed points is affine in a suitable coordinate. -/
theorem aut_affine {φ : ℂ → ℂ} (hφ : IsConformalBijection φ HH HH) (hf : ∀ z ∈ HH, φ z ≠ z) :
    ∃ (μ : ℂ → ℂ) (α β : ℝ), IsConformalBijection μ HH HH ∧ 0 < α ∧ ∀ z ∈ HH, μ (φ z) = α * μ z + β := by
  rcases ExtWangWuLevel.aut_cases hφ with ⟨a, b, ha, h⟩ | ⟨x₀, a, b, ha, h⟩
  · exact ⟨id, a, b, ⟨differentiableOn_id, bijOn_id _⟩, ha, h⟩
  have hneg : ∀ z : ℂ, InteractingSLE.WangWu.negInv z = -z⁻¹ := fun z => rfl
  have hne : ∀ (z : ℂ) (x : ℝ), z ∈ HH → z - x ≠ 0 := fun z x hz h0 => by
    have := congrArg Complex.im h0
    simp at this
    rw [mem_HH, this] at hz
    exact lt_irrefl _ hz
  by_cases hd : (x₀ - b) ^ 2 - 4 * a < 0
  · exfalso
    set s := Real.sqrt (4 * a - (x₀ - b) ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = 4 * a - (x₀ - b) ^ 2 := Real.sq_sqrt (by linarith)
    set z : ℂ := ((x₀ + b) / 2 : ℝ) + ((s / 2 : ℝ) : ℂ) * I with hz
    have hzH : z ∈ HH := by rw [mem_HH, hz]; simp [hs0]
    refine hf z hzH ?_
    have hz0 := hne z x₀ hzH
    rw [h z hzH, hneg]
    have hs2' : (s : ℂ) ^ 2 = 4 * a - (x₀ - b) ^ 2 := by exact_mod_cast hs2
    have key : (z - x₀) * (z - b) = -a := by
      rw [hz]; push_cast
      linear_combination (norm := ring_nf) (-1 / 4 : ℂ) * hs2'
      rw [I_sq]; ring
    field_simp
    linear_combination -key
  · push Not at hd
    set s := Real.sqrt ((x₀ - b) ^ 2 - 4 * a) with hs
    have hs2 : s ^ 2 = (x₀ - b) ^ 2 - 4 * a := Real.sq_sqrt hd
    set p : ℝ := (x₀ + b + s) / 2 with hp
    have key : (p - x₀) * (p - b) = -a := by rw [hp]; nlinarith
    have hpx : p - x₀ ≠ 0 := fun h0 => by rw [h0, zero_mul] at key; linarith
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hpx' : (p : ℂ) - x₀ ≠ 0 := by exact_mod_cast hpx
    have key' : ((p : ℂ) - x₀) * (p - b) = -a := by exact_mod_cast key
    refine ⟨fun z => InteractingSLE.WangWu.negInv (((1 : ℝ) : ℂ) * z + ((-p : ℝ) : ℂ)), (p - x₀) ^ 2 / a, -(p - x₀) / a,
      isConformalBijection_comp (g := InteractingSLE.WangWu.negInv) InteractingSLE.Sec7.PocketJordan.isConformalBijection_negInv_H
        (conf_affine one_pos _), by positivity, fun z hz => ?_⟩
    have h1 := hne z x₀ hz
    have h2 := hne z p hz
    have h3 := hne _ p (hφ.2.mapsTo hz)
    have e : φ z - p = a * (z - p) / ((z - x₀) * (p - x₀)) := by
      rw [h z hz, hneg]
      field_simp
      linear_combination (-(z - x₀)) * key'
    simp only [hneg]
    push_cast
    rw [show (1 : ℂ) * φ z + -p = φ z - p by ring, show (1 : ℂ) * z + -p = z - p by ring, e]
    field_simp
    ring

/-- The two normal forms. -/
theorem aut_norm {φ : ℂ → ℂ} (hφ : IsConformalBijection φ HH HH) (hf : ∀ z ∈ HH, φ z ≠ z) :
    ∃ μ : ℂ → ℂ, IsConformalBijection μ HH HH ∧
      ((∃ L : ℝ, L ≠ 0 ∧ ∀ z ∈ HH, μ (φ z) = Real.exp L * μ z) ∨
        ∃ β : ℝ, β ≠ 0 ∧ ∀ z ∈ HH, μ (φ z) = μ z + β) := by
  obtain ⟨μ, α, β, hμ, hα, h⟩ := aut_affine hφ hf
  by_cases h1 : α = 1
  · refine ⟨μ, hμ, Or.inr ⟨β, fun h0 => ?_, fun z hz => by rw [h z hz, h1]; simp⟩⟩
    have hI : I ∈ HH := by simp [mem_HH]
    refine hf I hI (hμ.2.injOn (hφ.2.mapsTo hI) hI ?_)
    rw [h I hI, h1, h0]; simp
  · have h1' : (α : ℂ) - 1 ≠ 0 := by
      intro h0; apply h1; exact_mod_cast sub_eq_zero.1 h0
    refine ⟨fun z => ((1 : ℝ) : ℂ) * μ z + ((β / (α - 1) : ℝ) : ℂ), isConformalBijection_comp (conf_affine one_pos _) hμ,
      Or.inl ⟨Real.log α, fun h0 => ?_, fun z hz => ?_⟩⟩
    · rcases Real.log_eq_zero.1 h0 with h2 | h2 | h2 <;> [linarith; exact h1 h2; linarith]
    · simp only [Real.exp_log hα, h z hz]
      push_cast
      field_simp
      ring

/-- The strip over the half-plane with a dilation. -/
theorem strip_model {L : ℝ} (hL : L ≠ 0) :
    ∃ (m : ℝ) (K : ℂ → ℂ), 0 < m ∧ IsConformalBijection K (openStrip m) HH ∧
      ∀ z, K (z + period) = Real.exp L * K z := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  set s : ℝ := if 0 < L then 2 * π ^ 2 / L else 0 with hs
  have hP := period_ne
  have hPi : ∀ z : ℂ, ((z - s) * L / period).im = -(z.re - s) * L / (2 * π) := by
    intro z
    have : (z - s) * L / period = ((-I * (z - s)) * ((L / (2 * π) : ℝ) : ℂ)) := by
      rw [period, fullTurn]
      push_cast
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      rw [I_sq]; ring
    rw [this, im_mul_ofReal]
    simp
    ring
  have hpi := Real.pi_pos
  set m : ℝ := 2 * π ^ 2 / |L| with hm
  have hm0 : 0 < m := by have := abs_pos.2 hL; positivity
  have hmem : ∀ z : ℂ, z ∈ openStrip m ↔ ((z - s) * L / period).im ∈ Ioo 0 π := by
    intro z
    rw [hPi]
    show z.re ∈ Ioo 0 m ↔ _
    rcases lt_or_gt_of_ne hL with h | h
    · rw [hs, hm, ite_eq_right h.not_gt, abs_of_neg h]
      constructor
      · rintro ⟨h1, h2⟩
        rw [lt_div_iff₀ (by linarith)] at h2
        constructor
        · apply div_pos _ (by positivity); nlinarith
        · rw [div_lt_iff₀ (by positivity)]; nlinarith
      · rintro ⟨h1, h2⟩
        rw [div_pos_iff_of_pos_right (by positivity)] at h1
        rw [div_lt_iff₀ (by positivity)] at h2
        constructor
        · by_contra h3; push Not at h3; nlinarith
        · rw [lt_div_iff₀ (by linarith)]; nlinarith
    · rw [hs, hm, ite_eq_left h, abs_of_pos h]
      have e : (2 * π ^ 2 / L) * L = 2 * π ^ 2 := by field_simp
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · apply div_pos _ (by positivity); nlinarith
        · rw [div_lt_iff₀ (by positivity)]; nlinarith
      · rintro ⟨h1, h2⟩
        rw [div_pos_iff_of_pos_right (by positivity)] at h1
        rw [div_lt_iff₀ (by positivity)] at h2
        constructor
        · by_contra h3; push Not at h3; nlinarith
        · rw [lt_div_iff₀ h]; nlinarith
  refine ⟨m, fun z => exp ((z - s) * L / period), hm0, ⟨by fun_prop, fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩, fun z => ?_⟩
  · have h := (hmem z).1 hz
    rw [mem_HH, exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)
  · have h1 := (hmem z).1 hz
    have h2 := (hmem w).1 hw
    have e := congrArg log h
    simp only at e
    rw [log_exp (by linarith [h1.1]) h1.2.le, log_exp (by linarith [h2.1]) h2.2.le] at e
    field_simp at e
    linear_combination e
  · have hw0 : w ≠ 0 := by rintro rfl; simp [mem_HH] at hw
    have e : ((s + period * log w / L : ℂ) - s) * L / period = log w := by field_simp; ring
    refine ⟨s + period * log w / L, (hmem _).2 ?_, ?_⟩
    · rw [e]; exact InteractingSLE.ExtremalLength.im_log_mem_of_im_pos hw
    · simp only [e]; exact exp_log hw0
  · simp only
    rw [show (z + period - s) * L / period = L + (z - s) * L / period by field_simp; ring, exp_add, ofReal_exp]

/-- The half-plane over the half-plane with a translation. -/
theorem half_model {β : ℝ} (hβ : β ≠ 0) :
    ∃ (Q : Set ℂ) (K : ℂ → ℂ), (Q = rightHalf ∨ Q = leftHalf) ∧ IsConformalBijection K Q HH ∧
      ∀ z, K (z + period) = K z + β := by
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have hP := period_ne
  have hpi := Real.pi_pos
  have hPi : ∀ z : ℂ, (β * z / period).im = -(β * z.re) / (2 * π) := by
    intro z
    have : β * z / period = ((-I * z) * ((β / (2 * π) : ℝ) : ℂ)) := by
      rw [period, fullTurn]
      push_cast
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      rw [I_sq]; ring
    rw [this, im_mul_ofReal]
    simp
    ring
  have main : ∀ Q : Set ℂ, (∀ z, z ∈ Q ↔ β * z.re < 0) → IsConformalBijection (fun z => β * z / period) Q HH := by
    intro Q hQ
    refine ⟨by fun_prop, fun z hz => ?_, fun z _ w _ h => ?_, fun w hw => ⟨period * w / β, (hQ _).2 ?_, ?_⟩⟩
    · rw [mem_HH, hPi]; exact div_pos (by linarith [(hQ z).1 hz]) (by positivity)
    · simp only at h; field_simp at h; exact h
    · have h1 := hPi (period * w / β)
      rw [show β * (period * w / β) / period = w by field_simp] at h1
      rw [mem_HH, h1, div_pos_iff_of_pos_right (by positivity)] at hw
      linarith
    · field_simp
  have htr : ∀ z : ℂ, (fun z => β * z / period) (z + period) = (fun z => β * z / period) z + β := fun z => by
    simp only; field_simp
  rcases lt_or_gt_of_ne hβ with h | h
  · refine ⟨rightHalf, _, Or.inl rfl, main _ fun z => ?_, htr⟩
    show 0 < z.re ↔ _
    exact ⟨fun h1 => by nlinarith, fun h1 => by by_contra h2; push Not at h2; nlinarith⟩
  · refine ⟨leftHalf, _, Or.inr rfl, main _ fun z => ?_, htr⟩
    show z.re < 0 ↔ _
    exact ⟨fun h1 => by nlinarith, fun h1 => by by_contra h2; push Not at h2; nlinarith⟩

theorem stepNorm : StepNorm := by
  intro W hWo hWc hWs hW hinv
  obtain ⟨z₀, hz₀⟩ := hWc.nonempty
  obtain ⟨R₀, hR₀, -⟩ := InteractingSLE.exists_isConformalBijection_ball hWo hWc hWs hW hz₀
  have hR := isConformalBijection_comp InteractingSLE.isConformalBijection_cayleyInv hR₀
  set R := QuantumZipper.CA.cayleyInv ∘ R₀ with hRd
  have hRi := isConformalBijection_invFunOn hWo hR
  have hT : IsConformalBijection (fun z : ℂ => z + period) W W :=
    ⟨by fun_prop, fun z hz => (hinv z).2 hz, fun z _ w _ h => add_right_cancel h,
      fun w hw => ⟨w - period, (hinv _).1 (by simpa using hw), by simp⟩⟩
  have hφ := isConformalBijection_comp hR (isConformalBijection_comp hT hRi)
  have hleft : ∀ w ∈ W, invFunOn R W (R w) = w := fun w hw => hR.2.injOn.leftInvOn_invFunOn hw
  obtain ⟨μ, hμ, hc⟩ := aut_norm hφ (fun z hz h => by
    have h1 := hRi.2.mapsTo hz
    have h2 := congrArg (invFunOn R W) h
    simp only [Function.comp_apply] at h2
    rw [hleft _ (hT.2.mapsTo h1)] at h2
    exact period_ne (by simpa using h2))
  have hS := isConformalBijection_comp hμ hR
  have hSi := isConformalBijection_invFunOn hWo hS
  have hSl : ∀ w ∈ W, invFunOn (μ ∘ R) W (μ (R w)) = w := fun w hw => hS.2.injOn.leftInvOn_invFunOn hw
  have hSr : ∀ z ∈ HH, μ (R (invFunOn (μ ∘ R) W z)) = z := fun z hz =>
    (hS.2.surjOn.rightInvOn_invFunOn hz)
  -- equivariance passes to the inverse
  have pass : ∀ (Q : Set ℂ) (K : ℂ → ℂ) (T : ℂ → ℂ), IsConformalBijection K Q HH → (∀ z, K (z + period) = T (K z)) →
      (∀ z ∈ HH, μ ((R ∘ (fun z : ℂ => z + period) ∘ invFunOn R W) z) = T (μ z)) →
      IsConformalBijection (invFunOn (μ ∘ R) W ∘ K) Q W ∧ Equiv' (invFunOn (μ ∘ R) W ∘ K) Q := by
    intro Q K T hK hKT hμT
    refine ⟨isConformalBijection_comp hSi hK, fun z hz => ?_⟩
    have h1 := hK.2.mapsTo hz
    have h2 := hSi.2.mapsTo h1
    have h3 := hμT _ (hR.2.mapsTo h2)
    simp only [Function.comp_apply] at h3 ⊢
    rw [hleft _ h2, hSr _ h1] at h3
    rw [hKT, ← h3, hSl _ (hT.2.mapsTo h2)]
  rcases hc with ⟨L, hL, h⟩ | ⟨β, hβ, h⟩
  · obtain ⟨m, K, hm, hK, hKT⟩ := strip_model hL
    obtain ⟨h1, h2⟩ := pass _ K (fun z => Real.exp L * z) hK hKT h
    exact ⟨_, _, h1, h2, Or.inl ⟨m, hm, rfl⟩⟩
  · obtain ⟨Q, K, hQ, hK, hKT⟩ := half_model hβ
    obtain ⟨h1, h2⟩ := pass _ K (fun z => z + β) hK hKT h
    exact ⟨_, _, h1, h2, Or.inr hQ⟩

end IGBlueprint.Lib.N77_4Cht
