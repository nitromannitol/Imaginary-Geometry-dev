import IGBlueprint.Lib.N4_1AmbientDiscrepancy
import IGBlueprint.Lib.N4_1AmbientRealClock

/-! At a common protected stop the two genuine point coefficients are
exactly the full discrepancy cut at that stop, except at its endpoint. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Adapt Classical
variable {Ω : Type} [MeasurableSpace Ω] {W V D : ℝ≥0 → Ω → ℝ}
    {s : ℝ≥0 → Ω → ℝ≥0} {σ ρ : Ω → ℝ≥0} {ζ ζ' : Ω → ℝ≥0∞}
    {G G' : Set Ω} {J : Set ℂ} {ψ : ℂ → ℂ}

theorem ambient_local_discrepancy_read (ω : Ω) (z : ℂ) (hz : z∈J)
    (hsm : StrictMono (s · ω)) (hρ : ρ ω≤σ ω)
    (hG : ω∈G) (hG' : ω∈G')
    (hζ : (ρ ω:ℝ≥0∞)<ζ ω) (hζ' : (s (ρ ω) ω:ℝ≥0∞)<ζ' ω) :
    (fun u => if u<(ρ ω:ℝ) then ambientDiscrepancy W V D s σ J ψ ω z u else 0)
      =ᵐ[volume.restrict (Ioi 0)] (fun u =>
        -ambientProtectedCoeff W ζ ρ G z ω u+
        ambientProtectedCoeff V ζ' (fun ω => s (ρ ω) ω) G' (ψ z) ω
          (ambientRealClock (s · ω) u)*D u.toNNReal ω) := by
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  dsimp only []
  rw [ambientRealClock_nonneg _ hu.le]
  by_cases ht : u<(ρ ω:ℝ)
  · have hlt : u.toNNReal<ρ ω := (Real.toNNReal_lt_iff_lt_coe hu.le).2 ht
    have h1 : ENNReal.ofReal u<(ρ ω:ℝ≥0∞) := by
      rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
      exact hlt
    have h2 : ENNReal.ofReal (s u.toNNReal ω:ℝ)<(s (ρ ω) ω:ℝ≥0∞) := by
      rw [ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_coe]
      exact hsm hlt
    have h3 := h1.trans_le (ENNReal.coe_le_coe.2 hρ)
    have h4 := h2.trans_le (ENNReal.coe_le_coe.2 (hsm.monotone hρ))
    simp only [if_pos ht,ambientDiscrepancy,hz,ite_true,ambientProtectedCoeff,hG,hG',
      mem_univ,h1,h2,h3,h4,true_and,pkW,h1.trans hζ,h2.trans hζ',ENNReal.ofReal_lt_top]
  · have hlt : ρ ω≤u.toNNReal := NNReal.le_toNNReal_of_coe_le (le_of_not_gt ht)
    have h1 : ¬ ENNReal.ofReal u<(ρ ω:ℝ≥0∞) := by
      rw [ENNReal.ofReal,ENNReal.coe_lt_coe]
      exact not_lt_of_ge hlt
    have h2 : ¬ ENNReal.ofReal (s u.toNNReal ω:ℝ)<(s (ρ ω) ω:ℝ≥0∞) := by
      rw [ENNReal.ofReal_coe_nnreal,ENNReal.coe_lt_coe]
      exact not_lt_of_ge (hsm.monotone hlt)
    simp [ambientProtectedCoeff,ht,h1,h2,not_lt_of_ge (hsm.monotone hlt)]

theorem ambient_local_clip_read (ω : Ω) (z : ℂ) {L : ℝ} (hL : 0≤L)
    (hEq : (fun u => ambientClip L (ambientDiscrepancy W V D s σ J ψ ω z u))
      =ᵐ[volume.restrict (Ioi 0)] (fun u => ambientDiscrepancy W V D s σ J ψ ω z u))
    (hz : z∈J) (hsm : StrictMono (s · ω)) (hρ : ρ ω≤σ ω) (hG : ω∈G) (hG' : ω∈G')
    (hζ : (ρ ω:ℝ≥0∞)<ζ ω) (hζ' : (s (ρ ω) ω:ℝ≥0∞)<ζ' ω) :
    (fun u => if u≤(ρ ω:ℝ) then ambientClip L (ambientDiscrepancy W V D s σ J ψ ω z u) else 0)
      =ᵐ[volume.restrict (Ioi 0)] (fun u =>
        -ambientProtectedCoeff W ζ ρ G z ω u+
        ambientProtectedCoeff V ζ' (fun ω => s (ρ ω) ω) G' (ψ z) ω
          (ambientRealClock (s · ω) u)*D u.toNNReal ω) := by
  have hne : ∀ᵐ u ∂volume.restrict (Ioi 0), u≠(ρ ω:ℝ) :=
    ae_restrict_of_ae (ae_iff.2 (by simpa using (measure_singleton (ρ ω:ℝ) (μ:=volume))))
  filter_upwards [hEq,hne,ambient_local_discrepancy_read ω z hz hsm hρ hG hG' hζ hζ'] with u he hn hr
  rw [he,← hr]
  by_cases h : u<(ρ ω:ℝ)
  · simp [h,h.le]
  · have hnle : ¬u≤(ρ ω:ℝ) := fun hle => h (lt_of_le_of_ne hle hn)
    simp [h,hnle]

end IGBlueprint.Lib.N4_1
