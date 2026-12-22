import IGBlueprint.Lib.Stm62_2
import IGBlueprint.Lib.Stm62_1
import IGBlueprint.Lib.N62_2FinDefs
import IGBlueprint.Lib.N43_3FinAsm

/-!
# Node 62.2: the assembly

`n62_2_of_steps`: the frozen statement from `LandStep`, `EndStep`, `IndexStep`, node 62.1 and the repaired third clause of 25.6.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The real number of a real point. -/
theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

/-- **The first clause**: for a constant height the ray lands at a real point. -/
theorem level_landed (h25_6 : N43_2Fin.R25.Repaired25_6) {k θ : ℝ} {z : ℂ} {b : Steps} (hk : k ∈ Ioo 2 4) (hz : z ∈ H)
    (hb : b.valid) (hE : EndStep) (hl : b.level) : ∀ᵐ h ∂b.law, (⟨k, θ, b, z, h⟩ : Arrival).landed := by
  have hk' : flowing k := ⟨by linarith [hk.1], hk.2⟩
  obtain ⟨-, -, -, h1⟩ := N43_2Fin.n43_2 h25_6 k θ b z hk' hb hz
  filter_upwards [h1 hk.1 hl, hE k θ b z hk' hb hz, N43_2Fin.ae_fine_half (θ := θ) hk' hb hz,
    N43_2Fin.landStep N31_2Fin.n31_2 k θ b z hk' hb hz] with h a1 a2 hf ⟨q, hq, hq'⟩
  have a3 := (N43_2Fin.closeStep z _ q hz hf hq hq').2.1
  have a1' : (halfPath k θ b z h).finish ≠ pole := a1
  rw [show (halfPath k θ b z h).finish = q from a3] at a1'
  have hreal : ∃ y : ℝ, q = realPt y := by
    rcases N43_3Fin.real_or_pole hq with h4 | ⟨y, hy⟩
    · exact absurd h4 a1'
    · exact ⟨y, hy⟩
  obtain ⟨y, rfl⟩ := hreal
  refine (a2 y ?_).1
  have h5 := N43_2Fin.lands_iff.1 hq'
  have h6 := (N4_5.continuousAt_value (p := realPt y) (OnePoint.coe_ne_infty _)).tendsto.comp h5
  refine h6.congr' ?_
  refine (N43_2Fin.mem_late (N43_2Fin.path_of_fine hf).ne).2 ?_
  obtain ⟨a, ha⟩ := (N43_2Fin.path_of_fine hf).ne
  exact ⟨a, ha, fun t ht => (N43_1Fin.ray_pos_eq (k := k) (θ := θ) hf ht.1).symm⟩

/-- **The frozen statement from the steps.** -/
theorem n62_2_of_steps (h62_1 : IGBlueprint.Lib.Stm.n62_1) (h25_6 : N43_2Fin.R25.Repaired25_6)
    (hL : LandStep) (hE : EndStep) (hI : IndexStep) : IGBlueprint.Lib.Stm.n62_2 := by
  intro k θ z b hk hz hb
  have hk' : flowing k := ⟨by linarith [hk.1], hk.2⟩
  have hk0 : 0 < k := hk'.1
  refine ⟨level_landed h25_6 hk hz hb hE, fun l r c n hlr hd hv hw => ?_⟩
  have hK : narrow (16 / k) := by
    constructor
    · rw [lt_div_iff₀ hk0]; linarith [hk.2]
    · rw [div_lt_iff₀ hk0]; linarith [hk.1]
  have hdk : dual (16 / k) = k := by unfold dual; field_simp
  have h1 := (h62_1 (16 / k) hK).2 b hb z hz θ
  rw [hdk] at h1
  refine (pos_iff_ne_zero.2 (hL k θ b z l r c n hk' hb hz hlr hd hv hw)).trans_le (measure_mono_ae ?_)
  filter_upwards [h1, hE k θ b z hk' hb hz, hI k θ b z hk' hb hz] with h a1 a2 a3
  rintro ⟨x, hx, hj⟩
  obtain ⟨b1, b2⟩ := a2 x hj.1
  have hreg : (⟨k, θ, b, z, h⟩ : Arrival).regularHit := ⟨b1, by
    rw [b2]; exact fun hc => (disjoint_left.1 hd hx) (by exact_mod_cast hc)⟩
  have hm := (a1 hreg).1
  have hj' : (pas ⟨k, θ, b, z, h⟩).terminalIndex (⟨k, θ, b, z, h⟩ : Arrival).x n := by rw [b2]; exact hj
  have he := a3 _ n hm hj'
  rw [he] at hm
  exact ⟨by rw [b2]; exact hx, hm⟩

end IGBlueprint.Lib.N62_2Fin
