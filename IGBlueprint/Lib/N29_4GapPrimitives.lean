import IGBlueprint.Lib.N29_4StoppedForcePrimitive

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Finset
open scoped NNReal Classical

namespace IGBlueprint.Lib.N29_4

/-- Linear combinations of the stopped force-coordinate primitives give
both gap and drift primitives, with integrable derivative densities. -/
theorem gap_primitives {ι κ : Type} [Fintype ι] [Fintype κ] (i₀ : ι) (j₀ : κ)
    (ρL : ι → ℝ) (ρR : κ → ℝ) (xL : ι → ℝ) (xR : κ → ℝ)
    (VL : ι → ℝ≥0 → ℝ) (VR : κ → ℝ≥0 → ℝ) (gL : ι → ℝ → ℝ) (gR : κ → ℝ → ℝ)
    (hL : ∀ i, Integrable (gL i) ∧ ∀ t, VL i t = xL i+∫ r in (0:ℝ)..(t:ℝ), gL i r)
    (hR : ∀ j, Integrable (gR j) ∧ ∀ t, VR j t = xR j+∫ r in (0:ℝ)..(t:ℝ), gR j r) :
    let D := fun t => VR j₀ t-VL i₀ t
    let H := fun t => -(1/2:ℝ)*((∑ i, ρL i*(VL i t-xL i))+
      ∑ j, ρR j*(VR j t-xR j))-VL i₀ t
    let d := fun r => gR j₀ r-gL i₀ r
    let h := fun r => -(1/2:ℝ)*((∑ i, ρL i*gL i r)+∑ j, ρR j*gR j r)-gL i₀ r
    Integrable d ∧ Integrable h ∧
      (∀ u v : ℝ≥0, D v-D u = ∫ r in (u:ℝ)..(v:ℝ), d r) ∧
      (∀ u v : ℝ≥0, H v-H u = ∫ r in (u:ℝ)..(v:ℝ), h r) := by
  dsimp only
  have hdi := (hR j₀).1.sub (hL i₀).1
  have hli (i : ι) : Integrable (fun r => ρL i*gL i r) := (hL i).1.const_mul _
  have hri (j : κ) : Integrable (fun r => ρR j*gR j r) := (hR j).1.const_mul _
  have hls := integrable_finset_sum univ (fun i _ => hli i)
  have hrs := integrable_finset_sum univ (fun j _ => hri j)
  have hhi := ((hls.add hrs).const_mul (-(1/2:ℝ))).sub (hL i₀).1
  have hD (t : ℝ≥0) : VR j₀ t - VL i₀ t = xR j₀-xL i₀ + ∫ r in (0:ℝ)..(t:ℝ), (gR j₀ r-gL i₀ r) := by
    rw [(hR j₀).2 t,(hL i₀).2 t,intervalIntegral.integral_sub (hR j₀).1.intervalIntegrable (hL i₀).1.intervalIntegrable]
    ring
  have hH (t : ℝ≥0) : -(1/2:ℝ)*((∑ i, ρL i*(VL i t-xL i))+
      ∑ j, ρR j*(VR j t-xR j))-VL i₀ t = -xL i₀ + ∫ r in (0:ℝ)..(t:ℝ),
        (-(1/2:ℝ)*((∑ i, ρL i*gL i r)+∑ j, ρR j*gR j r)-gL i₀ r) := by
    simp_rw [show ∀ i, VL i t = xL i+∫ r in (0:ℝ)..(t:ℝ), gL i r from fun i => (hL i).2 t,
      show ∀ j, VR j t = xR j+∫ r in (0:ℝ)..(t:ℝ), gR j r from fun j => (hR j).2 t,add_sub_cancel_left]
    have hsub := intervalIntegral.integral_sub (a := (0:ℝ)) (b := (t:ℝ))
      ((hls.add hrs).const_mul (-(1/2:ℝ))).intervalIntegrable (hL i₀).1.intervalIntegrable
    simp only [Pi.add_apply,Pi.sub_apply] at hsub
    rw [hsub,intervalIntegral.integral_const_mul]
    have hadd := intervalIntegral.integral_add (a := (0:ℝ)) (b := (t:ℝ)) hls.intervalIntegrable hrs.intervalIntegrable
    rw [hadd,intervalIntegral.integral_finset_sum (fun i _ => (hli i).intervalIntegrable),
      intervalIntegral.integral_finset_sum (fun j _ => (hri j).intervalIntegrable)]
    simp only [intervalIntegral.integral_const_mul]
    ring
  refine ⟨hdi,hhi,fun u v => ?_,fun u v => ?_⟩
  · rw [hD u,hD v]
    have he := intervalIntegral.integral_interval_sub_left (a := (0:ℝ)) (b := (v:ℝ)) (c := (u:ℝ)) hdi.intervalIntegrable hdi.intervalIntegrable
    simp only [Pi.sub_apply] at he
    rw [←he]
    ring
  · rw [hH u,hH v]
    have he := intervalIntegral.integral_interval_sub_left (a := (0:ℝ)) (b := (v:ℝ)) (c := (u:ℝ)) hhi.intervalIntegrable hhi.intervalIntegrable
    simp only [Pi.add_apply,Pi.sub_apply] at he
    rw [←he]
    ring

end IGBlueprint.Lib.N29_4
