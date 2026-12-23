import IGBlueprint.Lib.N79_1FedTafEvt
import IGBlueprint.Lib.N79_1FedTafMap
import IGBlueprint.Lib.N79_1FedFib

/-!
# `follows_edge` of node 79.1: the times of a contact

`line_time`: the radial time along the reference line. `strip_tip`: a point of the line is the point of the strip under the tip on the cover. `window`: a
rational window about a radial time. `between`: the times of an arc of the event contain the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed.Cha
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {I : AnnularCut} {J : ℂ → ℂ} {N : Set ℂ} {α : ℝ → ℝ} {d₀ x κ₀ ξ : ℝ} {r : Radial} {A : Curve} {τ u u₀ : ℝ≥0} {Pt : ℝ≥0 → ℂ}
  {d : ℚ≥0} {a b : ℚ} {y : DiskPair}

/-- The radial time along the line. -/
theorem line_time (hP : Rp I x r A τ Pt) : ∃ θ : ℝ → ℝ≥0, Continuous θ ∧ StrictMonoOn θ (Icc 0 1) ∧ (∀ t, θ t ≤ τ) ∧ (∀ t ∈ Ico (0:ℝ) 1, θ t < τ) ∧
    ∀ t ∈ Icc (0:ℝ) 1, A.run t = pt (Pt (θ t)) := by
  obtain ⟨φ, hφ⟩ := hP.clock
  have hτ : (0:ℝ) < τ := hP.pos
  set θ : ℝ → ℝ≥0 := fun t => (φ (projIcc 0 1 zero_le_one t) : ℝ).toNNReal * τ with hθ
  have hle : ∀ t, θ t ≤ τ := fun t => mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 (φ _).2.2)
  have hc : Continuous θ :=
    (continuous_real_toNNReal.comp (continuous_subtype_val.comp (φ.continuous.comp continuous_projIcc))).mul continuous_const
  have hmono : StrictMonoOn θ (Icc 0 1) := fun s hs t ht hst => by
    have h1 : projIcc 0 1 zero_le_one s < projIcc 0 1 zero_le_one t := by
      rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht]; exact hst
    have h2 : (φ (projIcc 0 1 zero_le_one s) : ℝ) < φ (projIcc 0 1 zero_le_one t) := φ.strictMono h1
    have h3 : (φ (projIcc 0 1 zero_le_one s) : ℝ).toNNReal < (φ (projIcc 0 1 zero_le_one t) : ℝ).toNNReal :=
      (Real.toNNReal_lt_toNNReal_iff ((φ _).2.1.trans_lt h2)).2 h2
    exact mul_lt_mul_of_pos_right h3 hP.pos
  refine ⟨θ, hc, hmono, hle, fun t ht => (hmono ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2).trans_le (hle 1), fun t ht => ?_⟩
  have := hφ ⟨t, ht⟩
  rw [← projIcc_of_mem zero_le_one ht] at this
  rw [hθ, ← this]
  simp only [projIcc_of_mem zero_le_one ht]

/-- **The point under the tip.** -/
theorem strip_tip (hI : I.marked) (ht : TipRead I) (hA : AllGen r.W) (hcov : Continuous (radialCoverTip r.W))
    (hexp : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) (E : Edge I J N α d₀) (hP : Rp I x r A τ Pt) (hu : u ≤ τ)
    (hd : (radialCoverTip r.W u).im < d₀) : Pt u = J (radialCoverTip r.W u) := by
  have h0 := N23_1.radialCoverTip_im_nonneg hA.cont (hA.gen0 u)
  rcases (hP.re u hu).1.eq_or_lt with h1 | h1
  · rw [edge_val hA hcov hexp E.alim hP hu h1.symm, (E.edge _).2]
    exact Complex.ext (by simp [← h1]) (by simp)
  · obtain ⟨h2, h3, h4⟩ := hP.ins u hu h1
    have h5 : 0 < (radialCoverTip r.W u).im := by
      refine h0.lt_of_ne fun h6 => ?_
      have h7 : ‖stubMap I (Pt u)‖ < 1 := (ref_read I hI ht).2.1 _ h2
      rw [h3, ← hexp, Complex.norm_exp] at h7
      have : (Complex.I * radialCoverTip r.W u).re = 0 := by simp [← h6]
      rw [this, Real.exp_zero] at h7
      exact lt_irrefl _ h7
    obtain ⟨h6, h7⟩ := E.inside _ (E.sub _ h0 hd) h5
    exact strip_point hI ht h2 h6 (by rw [h3, h7, hexp]) (by rw [h4, E.arg h5 hd])

/-- **A rational window** about a positive time. -/
theorem window (hW : Continuous r.W) (hκ : 0 < κ₀) (h0 : 0 < u₀) :
    ∃ s d : ℚ≥0, 0 < d ∧ (2 * d : ℝ) ≤ κ₀^2 ∧ Short κ₀ 0 d (r.rest s) ∧ (s : ℝ≥0) < u₀ ∧ u₀ < s + d := by
  obtain ⟨ρ, hρ, hW⟩ := Metric.continuousAt_iff.1 (hW.continuousAt (x := u₀)) (κ₀ / 2) (by linarith)
  obtain ⟨d, d1, d2⟩ := N24_1Fin.exists_nnrat_btwn' (show (0 : ℝ≥0) < min ⟨κ₀^2 / 2, by positivity⟩ ⟨ρ / 4, by linarith⟩ from
    lt_min (show (0:ℝ) < κ₀^2/2 by positivity) (show (0:ℝ) < ρ/4 by linarith))
  have e1 : ((d : ℝ≥0) : ℝ) < κ₀^2 / 2 := NNReal.coe_lt_coe.2 (d2.trans_le (min_le_left _ _))
  have e2 : ((d : ℝ≥0) : ℝ) < ρ / 4 := NNReal.coe_lt_coe.2 (d2.trans_le (min_le_right _ _))
  obtain ⟨s, s1, s2⟩ := N24_1Fin.exists_nnrat_btwn' (show u₀ - d < u₀ from tsub_lt_self h0 d1)
  have h1 : u₀ < s + d := by
    by_contra h
    exact absurd (le_tsub_of_add_le_right (not_lt.1 h)) (not_le.2 s1)
  have e4 : ((s : ℝ≥0) : ℝ) < u₀ := NNReal.coe_lt_coe.2 s2
  have e5 : (u₀ : ℝ) < ((s : ℝ≥0) : ℝ) + ((d : ℝ≥0) : ℝ) := by exact_mod_cast h1
  refine ⟨s, d, by exact_mod_cast d1, ?_, fun u hu => ?_, s2, h1⟩
  · have : ((d : ℝ≥0) : ℝ) = (d : ℝ) := rfl
    rw [← this]; linarith
  · have f1 : ((u : ℝ≥0) : ℝ) ≤ 2 * ((d : ℝ≥0) : ℝ) := by exact_mod_cast hu
    have f0 : (0:ℝ) ≤ ((u : ℝ≥0) : ℝ) := (u : ℝ≥0).2
    have g1 := hW (x := (s : ℝ≥0) + u) (by rw [NNReal.dist_eq, NNReal.coe_add, abs_lt]; constructor <;> linarith)
    have g2 := hW (x := (s : ℝ≥0)) (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at g1 g2
    have := abs_sub_le (r.W ((s : ℝ≥0) + u)) (r.W u₀) (r.W s)
    rw [abs_sub_comm (r.W u₀)] at this
    show |r.W ((s : ℝ≥0) + (((0 : ℚ≥0) : ℝ≥0) + u)) - r.W ((s : ℝ≥0) + ((0 : ℚ≥0) : ℝ≥0))| ≤ κ₀
    rw [show ((0 : ℚ≥0) : ℝ≥0) = 0 by norm_num, zero_add, add_zero]
    linarith

/-- The real point which the tip visits is a contact of the event. -/
theorem at_of (hA : AllGen y.1.W) (hi : Function.Injective (radialCoverTip y.1.W)) (h0 : 0 < u₀) (hu : u₀ < d) (e : radialCoverTip y.1.W u₀ = ξ) :
    At d y ξ := by
  have hcT := N23_1Fin.continuous_coverTip hA
  refine ⟨fun h => ?_, fun n => ?_⟩
  · rw [h, ← N23_1.radialCoverTip_zero hA.cont (N23_1Fin.AllGen.gen0 hA 0)] at e
    exact h0.ne' (hi e)
  · obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 (hcT.continuousAt (x := u₀)) (1 / ((n:ℝ) + 1)) (by positivity)
    obtain ⟨u, u1, u2⟩ := N24_1Fin.exists_nnrat_btwn' (show u₀ < min (d : ℝ≥0) (u₀ + ⟨ρ, hρ.le⟩) from
      lt_min hu (lt_add_of_pos_right _ (show (0:ℝ) < ρ from hρ)))
    refine ⟨u, by exact_mod_cast (u2.trans_le (min_le_left _ _)).le, ?_⟩
    have u3 : ((u : ℝ≥0) : ℝ) < u₀ + ρ := NNReal.coe_lt_coe.2 (u2.trans_le (min_le_right _ _))
    have u4 : (u₀ : ℝ) < ((u : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 u1
    rw [tipZ_eq hA, ← e, ← dist_eq_norm]
    exact (h1 (by rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)).le

/-- The times of the arc contain the contact. -/
theorem between (hA : AllGen y.1.W) (hu : u₀ < d) (h0 : 0 < u₀) (e : radialCoverTip y.1.W u₀ = ξ) (h : Off d a b y ξ) : (a : ℝ) < u₀ ∧ (u₀ : ℝ) < b := by
  have hcT := N23_1Fin.continuous_coverTip hA
  obtain ⟨n, hn⟩ := h
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 (hcT.continuousAt (x := u₀)) (1 / ((n:ℝ) + 1)) (by positivity)
  have key : ∀ u : ℚ≥0, u ≤ 2 * d → |((u : ℝ≥0) : ℝ) - u₀| < ρ → ((u : ℝ) ≤ a ∨ (b : ℝ) ≤ u) → False := fun u hu h2 h3 => by
    have h4 := hn u hu h3
    have h5 := h1 (x := (u : ℝ≥0)) (by rw [NNReal.dist_eq]; exact h2)
    rw [tipZ_eq hA, ← e, ← dist_eq_norm] at h4
    linarith
  have hud : (u₀ : ℝ) < ((d : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 hu
  constructor
  · by_contra hc
    obtain ⟨u, u1, u2⟩ := N24_1Fin.exists_nnrat_btwn' (show u₀ - ⟨ρ, hρ.le⟩ < u₀ from tsub_lt_self h0 (show (0:ℝ) < ρ from hρ))
    have u3 : ((u : ℝ≥0) : ℝ) < u₀ := NNReal.coe_lt_coe.2 u2
    have u4 : (u₀ : ℝ) < ((u : ℝ≥0) : ℝ) + ρ := by
      by_contra h
      exact absurd (le_tsub_of_add_le_right (show (u : ℝ≥0) + ⟨ρ, hρ.le⟩ ≤ u₀ from not_lt.1 h)) (not_le.2 u1)
    refine key u ?_ (by rw [abs_lt]; constructor <;> linarith) (Or.inl (u3.le.trans (not_lt.1 hc)))
    have : (u : ℝ≥0) ≤ ((2 * d : ℚ≥0) : ℝ≥0) := (u2.trans hu).le.trans (by push_cast; exact le_mul_of_one_le_left zero_le (by norm_num))
    exact_mod_cast this
  · by_contra hc
    obtain ⟨u, u1, u2⟩ := N24_1Fin.exists_nnrat_btwn' (show u₀ < min (d : ℝ≥0) (u₀ + ⟨ρ, hρ.le⟩) from
      lt_min hu (lt_add_of_pos_right _ (show (0:ℝ) < ρ from hρ)))
    have u3 : ((u : ℝ≥0) : ℝ) < u₀ + ρ := NNReal.coe_lt_coe.2 (u2.trans_le (min_le_right _ _))
    have u4 : (u₀ : ℝ) < ((u : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.2 u1
    refine key u ?_ (by rw [abs_lt]; constructor <;> linarith) (Or.inr ((not_lt.1 hc).trans u4.le))
    have : (u : ℝ≥0) ≤ ((2 * d : ℚ≥0) : ℝ≥0) := (u2.trans_le (min_le_left _ _)).le.trans (by push_cast; exact le_mul_of_one_le_left zero_le (by norm_num))
    exact_mod_cast this

end IGBlueprint.Lib.N79_1Fed.Taf
