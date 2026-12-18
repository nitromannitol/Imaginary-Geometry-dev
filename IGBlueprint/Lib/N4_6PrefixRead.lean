import IGBlueprint.Lib.N4_6Stop
import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N4_5CapacityRead

/-! The segment at a time strictly before the lifetime is a function of the killed
past. All finite and infinite lifetimes are allowed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_6PrefixRead

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.PathMeasurable
local notation "I" => unitInterval

/-- Reconstruction at a strictly pre-lifetime time uses only that alive part of the
killed driver. The final reparametrization is the one in `StrongMarkov.dseg_eq`. -/
theorem dseg_eq_before {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hw0 : a.W 0 = 0) {t : ℝ≥0} (ht : 0 < t) (htL : (t : ℝ≥0∞) < a.life) :
    dseg t (N6_3.kpath a) = a.segment t := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
  have hd : N6_3.dTrace t (N6_3.kpath a) = fun s => a.η (min s t) := by
    unfold N6_3.dTrace
    have he (s : ℝ≥0) : LP.traceAt (min s t) (N6_3.kpath a) = a.η (min s t) := by
      have hlt : ((min s t : ℝ≥0) : ℝ≥0∞) < a.life :=
        (ENNReal.coe_le_coe.2 (min_le_right s t)).trans_lt htL
      rw [LP.traceAt_congr (w' := a.W) (fun r hr => by
        simp [N6_3.kpath, (ENNReal.coe_le_coe.2 hr).trans_lt hlt])]
      exact LP.traceAt_eq_of_isGeneratingTrace hg.1 hW.continuousOn hw0 hlt
    simp_rw [he]
    exact StageLaw.creg_eq (hη.comp (continuous_id.min continuous_const))
  rw [dseg, hd]
  let R : RawCurve := ⟨fun u => pt (a.η ((t : ℝ) * (u : ℝ)).toNNReal),
    OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)))⟩
  have hseg : a.segment t = Curve.ofRaw R := N1_2.ofFun_eq_ofRaw (q := R) fun _ => rfl
  rw [hseg]
  have htp : (0 : ℝ) < t := ht
  have htt : (0 : ℝ) ≤ t := htp.le
  have h1t : (0 : ℝ) < 1 + t := by positivity
  have hct : (t : ℝ) * (1 / (1 + t)) = 1 - 1 / (1 + t) := by field_simp; ring
  have hc0 : (0 : ℝ) < 1 / (1 + t) := by positivity
  set m : ℝ → ℝ := fun u => min (u / (t * max (1 - u) (1 / (1 + t)))) 1 with hm
  have hden : ∀ u : ℝ, 0 < (t : ℝ) * max (1 - u) (1 / (1 + t)) := fun u =>
    mul_pos htp (lt_max_of_lt_right hc0)
  have hm_mem : ∀ u : I, m u ∈ I := fun u =>
    ⟨le_min (div_nonneg u.2.1 (hden u).le) zero_le_one, min_le_right _ _⟩
  let ψ : I → I := fun u => ⟨m u, hm_mem u⟩
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.div (continuous_const.mul
      ((continuous_const.sub continuous_subtype_val).max continuous_const))
      fun u => (hden u).ne').min continuous_const
  have hψm : Monotone ψ := fun u v huv => by
    show m u ≤ m v
    have huv' : (u : ℝ) ≤ v := huv
    exact min_le_min_right _ (div_le_div₀ v.2.1 huv' (hden v)
      (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) htt))
  have hψ0 : ψ 0 = 0 := Subtype.ext (by simp [ψ, hm])
  have hm1 : m 1 = 1 := by
    simp only [hm]
    rw [sub_self, max_eq_right hc0.le, min_eq_right]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hψ1 : ψ 1 = 1 := Subtype.ext hm1
  refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 fun u => ?_
  show PathMeasurable.raw (N6_3.frz t fun s => a.η (min s t)) u =
    pt (a.η ((t : ℝ) * m u).toNNReal)
  rcases u.2.2.lt_or_eq with hu | hu
  · rw [N6_3.raw_frz hη hu]
    have hu0 := u.2.1
    have h1u : 0 < 1 - (u : ℝ) := by linarith
    set r : ℝ := (u : ℝ) / (1 - u) with hr
    have hr0 : 0 ≤ r := div_nonneg hu0 h1u.le
    have key : (t : ℝ) * m u = min r t := by
      simp only [hm]
      rcases le_total (1 / (1 + (t : ℝ))) (1 - u) with hc | hc
      · rw [max_eq_left hc, mul_min_of_nonneg _ _ htt, mul_one]
        have e : (t : ℝ) * ((u : ℝ) / (t * (1 - u))) = r := by
          rw [hr]
          field_simp
        rw [e]
      · rw [max_eq_right hc]
        have hgt : 1 ≤ (u : ℝ) / (t * (1 / (1 + t))) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hrt : (t : ℝ) ≤ r := by
          rw [hr, le_div_iff₀ h1u]
          have h2 : (t : ℝ) * (1 - u) ≤ t * (1 / (1 + t)) := mul_le_mul_of_nonneg_left hc htt
          linarith
        rw [min_eq_right hgt, mul_one, min_eq_right hrt]
    rw [key]
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_min, Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (le_min hr0 htt)]
  · have hu1 : u = 1 := Subtype.ext hu
    subst hu1
    have e1 : m ((1 : I) : ℝ) = 1 := hm1
    rw [e1, mul_one, Real.toNNReal_coe, PathMeasurable.raw_apply, if_pos (N6_3.frz_good hη)]
    show (if ((1 : I) : ℝ) < 1 then _ else (N6_3.frz t fun s => a.η (min s t)).endPoint) = _
    rw [if_neg (by simp)]
    simp [Stage.endPoint, N6_3.frz]

end IGBlueprint.Lib.N4_6PrefixRead
