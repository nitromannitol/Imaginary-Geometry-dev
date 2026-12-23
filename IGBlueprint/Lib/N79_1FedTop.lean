import IGBlueprint.Lib.N79_1FedFre

/-!
# `follows_edge` of node 79.1: `FreshStep`

`near_at`: a fresh contact belongs to a rational window. `fresh_of`: `FreshStep` from `ContactStep` and `ChartStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Edge (rot)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)

variable {p : PairParameters} {I : AnnularCut} {x r₁ κ₀ : ℝ} {G : Radial → Curve} {α : ℝ → ℝ} {y : DiskPair} {u₀ : ℝ≥0}

/-- **A rational window** about a positive time. -/
theorem near_at (hr : Rn p I y.1) (hκ : 0 < κ₀) (h0 : 0 < u₀) {t : ℝ} (htt : t ∈ Ioo (0:ℝ) 1) (hb : (G y.1).run t ∈ I.base)
    (hT : radialCoverTip y.1.W u₀ = α (hgt G y t))
    (hoff : ∀ u < u₀, Complex.exp (Complex.I * radialCoverTip y.1.W u) ≠ Complex.exp (Complex.I * radialCoverTip y.1.W u₀)) :
    ∃ s d : ℚ≥0, 0 < d ∧ (2 * d : ℝ) ≤ κ₀^2 ∧ Short κ₀ s d y.1 ∧ Near (I := I) α G s d y t := by
  have hA := hr.run.gen
  obtain ⟨ρ, hρ, hW⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := u₀)) (κ₀ / 2) (by linarith)
  -- the length
  obtain ⟨d, d1, d2⟩ := N24_1Fin.exists_nnrat_btwn' (show (0 : ℝ≥0) < min ⟨κ₀^2 / 2, by positivity⟩ ⟨ρ / 4, by linarith⟩ from
    lt_min (show (0:ℝ) < κ₀^2/2 by positivity) (show (0:ℝ) < ρ/4 by linarith))
  have e1 : ((d : ℝ≥0) : ℝ) < κ₀^2 / 2 := NNReal.coe_lt_coe.2 (d2.trans_le (min_le_left _ _))
  have e2 : ((d : ℝ≥0) : ℝ) < ρ / 4 := NNReal.coe_lt_coe.2 (d2.trans_le (min_le_right _ _))
  have e3 : (0:ℝ) < ((d : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 d1
  -- the time
  obtain ⟨s, s1, s2⟩ := N24_1Fin.exists_nnrat_btwn' (show u₀ - d < u₀ from tsub_lt_self h0 d1)
  have e4 : ((s : ℝ≥0) : ℝ) < u₀ := NNReal.coe_lt_coe.2 s2
  have e5 : (u₀ : ℝ) < ((s : ℝ≥0) : ℝ) + ((d : ℝ≥0) : ℝ) := by
    have h1 : u₀ < s + d := by
      by_contra h
      exact absurd (le_tsub_of_add_le_right (not_lt.1 h)) (not_le.2 s1)
    exact_mod_cast h1
  refine ⟨s, d, by exact_mod_cast d1, ?_, fun u hu => ?_, htt, hb, fun n => ?_, ?_⟩
  · have : ((d : ℝ≥0) : ℝ) = (d : ℝ) := rfl
    rw [← this]; linarith
  · have f1 : ((u : ℝ≥0) : ℝ) ≤ 2 * ((d : ℝ≥0) : ℝ) := by exact_mod_cast hu
    have f0 : (0:ℝ) ≤ ((u : ℝ≥0) : ℝ) := (u : ℝ≥0).2
    have g1 := hW (x := (s : ℝ≥0) + u) (by rw [NNReal.dist_eq, NNReal.coe_add, abs_lt]; constructor <;> linarith)
    have g2 := hW (x := (s : ℝ≥0)) (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at g1 g2
    have := abs_sub_le (y.1.W ((s : ℝ≥0) + u)) (y.1.W u₀) (y.1.W s)
    rw [abs_sub_comm (y.1.W u₀)] at this
    linarith
  · obtain ⟨ρ', hρ', hW'⟩ := Metric.continuousAt_iff.1 (hr.cont.continuousAt (x := u₀)) (1 / ((n:ℝ) + 1)) (by positivity)
    obtain ⟨u, u1, u2⟩ := N24_1Fin.exists_nnrat_btwn' (show u₀ - s < min (d : ℝ≥0) (u₀ - s + ⟨ρ', hρ'.le⟩) from
      lt_min (by rw [← NNReal.coe_lt_coe, NNReal.coe_sub s2.le]; linarith) (lt_add_of_pos_right _ (show (0:ℝ) < ρ' from hρ')))
    refine ⟨u, by exact_mod_cast (u2.trans_le (min_le_left _ _)).le, ?_⟩
    have u3 : ((u : ℝ≥0) : ℝ) < ((u₀ - s : ℝ≥0) : ℝ) + ρ' := NNReal.coe_lt_coe.2 (u2.trans_le (min_le_right _ _))
    have u4 : ((u₀ - s : ℝ≥0) : ℝ) < ((u : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 u1
    rw [NNReal.coe_sub s2.le] at u3 u4
    have := hW' (x := (s : ℝ≥0) + u) (by rw [NNReal.dist_eq, NNReal.coe_add, abs_lt]; constructor <;> linarith)
    rw [tipZ_eq hA, ← hT, ← dist_eq_norm]; exact this.le
  · have hexp : Continuous fun u : ℝ≥0 => ‖Complex.exp (Complex.I * radialCoverTip y.1.W u) - Complex.exp (Complex.I * radialCoverTip y.1.W u₀)‖ :=
      ((Complex.continuous_exp.comp (continuous_const.mul hr.cont)).sub continuous_const).norm
    obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn ⟨0, ⟨le_rfl, zero_le⟩⟩ hexp.continuousOn
    have hpos := norm_pos_iff.2 (sub_ne_zero.2 (hoff m (hm.2.trans_lt s2)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    refine ⟨n, fun u hu => ?_⟩
    rw [tipZ_eq hA, ← hT]
    exact hn.le.trans (hmin ⟨zero_le, by exact_mod_cast hu⟩)

/-- **Fresh contacts.** -/
theorem fresh_of (h1 : ContactStep) (h2 : ChartStep) : FreshStep := by
  intro p I hp hI hs ht x hx L hL r hr
  obtain ⟨α, hαc, hanti, hper, -, -, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  obtain ⟨G, hG, hGl⟩ := ref_line p I hp hI hs ht x hx
  obtain ⟨κ, hκ, hcn⟩ := cap_near
  have hmid : x < mid I x ∧ mid I x < I.modulus := by unfold mid; constructor <;> linarith [hx.2]
  have hx' : mid I x ∈ Ioo 0 I.modulus := ⟨hx.1.trans hmid.1, hmid.2⟩
  set κ₀ : ℝ := min (1/80) (κ / 62) with hκ₀
  have hκ0 : 0 < κ₀ := lt_min (by norm_num) (by positivity)
  have h80 : κ₀ ≤ 1/80 := min_le_left _ _
  have h61 : 61 * κ₀ < κ := by have := min_le_right (1/80) (κ / 62); rw [← hκ₀] at this; linarith
  set r₁ : ℝ := min r (mid I x) with hr₁
  have hr0 : 0 < r₁ := lt_min hr hx'.1
  have hall : ∀ᵐ y ∂L (refWord p I), ∀ s d : ℚ≥0, 0 < d → (2 * d : ℝ) ≤ κ₀^2 → y ∈ Sev p I r₁ κ₀ α G s d := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun d => ?_
    by_cases h : 0 < d ∧ (2 * d : ℝ) ≤ κ₀^2
    · exact (sev_ae h1 h2 hp hI hs ht hL hr0 hG hGl hαc hα hcn hκ0 h80 h61 h.1 h.2).mono fun y hy _ _ => hy
    · exact Eventually.of_forall fun y h3 h4 => absurd ⟨h3, h4⟩ h
  filter_upwards [hall, nice_ae hp hI hs ht hL hGl] with y hy hN A hA h hh t htt hb hf
  have e : A = G y.1 := line_unique hI ht hN.rn.run.gen hA hN.line
  subst e
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨hf.1, htt.2⟩
  obtain ⟨τ, Pt, u₀, hP, h3, hrun, hre, hT⟩ := contact_time hN.rn hN.line htt hb hα
  have hu0 : 0 < u₀ := by
    rw [pos_iff_ne_zero]; rintro rfl
    obtain ⟨φ, hφ⟩ := hP.clock
    have e1 := hφ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    rw [IGBlueprint.Lib.N46_1.iso_zero, Real.toNNReal_zero, zero_mul, ← hrun] at e1
    exact ht'.1.ne (hN.line.1 ⟨le_rfl, zero_le_one⟩ ⟨ht'.1.le, ht'.2.le⟩ e1)
  obtain ⟨s, d, d1, d2, d3, d4⟩ := near_at hN.rn hκ0 hu0 ht' hb hT fun u hu =>
    fresh_off hI ht hN.rn hN.line.1 hP hanti hper hα ⟨ht'.1.le, ht'.2.le⟩ hf.2 h3.le hrun hre hu
  obtain ⟨c, ε, z, a, b, k1, k2, k3, k4, k5, k6⟩ := hy s d d1 d2 d3 t d4
  exact edge_at_of hp hI hs ht hx' (min_le_right _ _) (min_le_left _ _) hN.line.1 hh k1 k2 k3 k4 k5 k6

end IGBlueprint.Lib.N79_1Fed
