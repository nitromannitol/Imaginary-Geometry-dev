import IGBlueprint.Lib.N4_6PathTip

/-! Equality of the future curve with the zipped restarted curve at every
strictly pre-lifetime time, including finite lifetime. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6Future

open IGBlueprint InteractingSLE IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6Zip IGBlueprint.Lib.N4_6PathTip
open IGBlueprint.Lib.PathMeasurable
local notation "I" => unitInterval

/-- The future after an alive segment is the time-shifted trace with the original
terminal value. The proof uses the usual raw tail reparametrization, valid at
finite as well as infinite lifetimes. -/
theorem future_eq_alive {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : 0 < t) (htL : (t : ℝ≥0∞) < a.life) :
    a.future t = Curve.ofFun (fun u => if u < 1 then pt (a.η (t+(u/(1-u)).toNNReal)) else a.endPoint) := by
  have hgood := good_of_generated hg
  set P := raw a
  have hL := clock_raw_pos_alive hg hW hW0 (zero_le.trans_lt htL)
  have htr : (0 : ℝ) < t := ht
  set σ : ℝ := t / (1+t) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ < 1 := by rw [hσ,div_lt_one (by positivity)]; linarith
  have h1σ : 1-σ = 1/(1+t) := by rw [hσ]; field_simp; ring
  have hpath : a.path = Curve.ofRaw P := path_eq_raw hgood
  show a.path.after (a.segment t) = _
  rw [segment_eq_raw hg t,hpath,after_ofRaw hL ⟨hσ0,hσ1.le⟩]
  set φ : ℝ → ℝ := fun u => u / (1 + t - t * u) with hφ
  have hpos : ∀ u ∈ I, 0 < 1 + (t : ℝ) - t * u := fun u hu => by nlinarith [hu.2]
  have hmap : ∀ u ∈ I, φ u ∈ I := fun u hu => by
    have := hpos u hu
    refine ⟨by simp only [hφ]; exact div_nonneg hu.1 this.le, ?_⟩
    simp only [hφ]
    rw [div_le_one this]
    nlinarith [hu.2]
  have hcont : ContinuousOn φ I := fun u hu =>
    (continuous_id.continuousAt.div
      ((continuous_const.sub (continuous_const.mul continuous_id))).continuousAt
      (hpos u hu).ne').continuousWithinAt
  have hmono : MonotoneOn φ I := fun x hx y hy hxy => by
    simp only [hφ]
    rw [div_le_div_iff₀ (hpos x hx) (hpos y hy)]
    nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 1 + t) (sub_nonneg.2 hxy)]
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = 1 := by simp only [hφ, mul_one, add_sub_cancel_right]; exact div_one 1
  have hF : ContinuousOn (fun s => P (projIcc 0 1 zero_le_one (σ + (1 - σ) * s))) I :=
    (P.continuous.comp (continuous_projIcc.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
  rw [← ofFun_comp' hF hmap hcont hmono hφ0 hφ1]
  refine N6_3.ofFun_congr fun u hu => ?_
  show P (projIcc 0 1 zero_le_one (σ + (1 - σ) * φ u)) = (if u < 1 then pt (a.η (t + (u / (1-u)).toNNReal)) else a.endPoint)
  rcases hu.2.lt_or_eq with hu1 | hu1
  · rw [if_pos hu1]
    have hp := hpos u hu
    have h1u : 0 < 1 - u := sub_pos.2 hu1
    have hv1 : σ + (1 - σ) * φ u < 1 := by
      rw [h1σ]
      simp only [hσ, hφ]
      rw [← sub_pos]
      field_simp
      nlinarith
    have hv0 : 0 ≤ σ + (1 - σ) * φ u := add_nonneg hσ0 (mul_nonneg (by linarith) (hmap u hu).1)
    rw [raw_of_lt hgood hv0 hv1]
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (div_nonneg hv0 (by linarith)),
      Real.coe_toNNReal _ (div_nonneg hu.1 h1u.le)]
    rw [h1σ]
    simp only [hσ, hφ]
    exact key_tail t u htr hu.1 hu1
  · rw [hu1, if_neg (lt_irrefl _), hφ1, mul_one, add_sub_cancel]
    rw [PathMeasurable.raw_apply,if_pos hgood,projIcc_right,Stage.fromTime]
    simp

end IGBlueprint.Lib.N4_6Future
