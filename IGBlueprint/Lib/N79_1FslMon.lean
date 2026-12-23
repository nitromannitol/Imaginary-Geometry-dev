import IGBlueprint.Lib.N79_1FbiBrt

/-!
# Node 79.1, second line: the order of the births

`apart`: seen backwards two solutions of the angle equation do not come nearer. `low_info`, `high_info`: the time of the birth of a prime end of a bank, with the backward flow which
runs into the driver there (`N79_1Fbi.born_low`, `born_high`, whose proofs are kept). `low_mono`, `high_mono`: the prime ends nearer to the driver are born later.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fsl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fbi

variable {r : Radial} {w v α β : ℝ} {W : Angle} {s t : ℝ≥0}

/-- A solution on a shorter interval. -/
theorem back_mono {Θ : ℝ → ℝ} (h : Back W s t Θ) {u : ℝ≥0} (h1 : s ≤ u) (h2 : u ≤ t) : Back W u t Θ := by
  have hs : Icc (u : ℝ) t ⊆ Icc (s : ℝ) t := Icc_subset_Icc_left (NNReal.coe_le_coe.2 h1)
  exact ⟨h2, fun x hx => (h.der x (hs hx)).mono hs, fun x hx => h.gap x (hs hx)⟩

theorem back_cont {Θ : ℝ → ℝ} (h : Back W s t Θ) : ContinuousOn Θ (Icc (s : ℝ) t) := fun x hx => (h.der x hx).continuousWithinAt

/-- **Two solutions come nearer in time.** -/
theorem apart {Θ Θ' : ℝ → ℝ} (h : Back W s t Θ) (h' : Back W s t Θ') (hlt : Θ t < Θ' t) :
    ∀ u ∈ Icc (s : ℝ) t, Θ' t - Θ t ≤ Θ' u - Θ u := by
  set d : ℝ → ℝ := fun u => Θ' u - Θ u with hd
  have hst : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 h.le
  have ht : (t : ℝ) ∈ Icc (s : ℝ) t := ⟨hst, le_rfl⟩
  have dc : ContinuousOn d (Icc (s : ℝ) t) := (back_cont h').sub (back_cont h)
  have dd : ∀ u ∈ Icc (s : ℝ) t, HasDerivWithinAt (fun u => d u * d u)
      ((Real.cot ((Θ' u - W u.toNNReal) / 2) - Real.cot ((Θ u - W u.toNNReal) / 2)) * d u + d u * (Real.cot ((Θ' u - W u.toNNReal) / 2) - Real.cot ((Θ u - W u.toNNReal) / 2)))
      (Icc (s : ℝ) t) u := fun u hu => ((h'.der u hu).sub (h.der u hu)).mul ((h'.der u hu).sub (h.der u hu))
  have hneg : ∀ u ∈ Icc (s : ℝ) t, (Real.cot ((Θ' u - W u.toNNReal) / 2) - Real.cot ((Θ u - W u.toNNReal) / 2)) * d u +
      d u * (Real.cot ((Θ' u - W u.toNNReal) / 2) - Real.cot ((Θ u - W u.toNNReal) / 2)) ≤ 0 := fun u hu => by
    have g := h.gap u hu
    have g' := h'.gap u hu
    rcases le_total (Θ u) (Θ' u) with hl | hl
    · have h1 := cot_mono g' g (by linarith)
      have h2 : 0 ≤ d u := sub_nonneg.2 hl
      nlinarith
    · have h1 := cot_mono g g' (by linarith)
      have h2 : d u ≤ 0 := sub_nonpos.2 hl
      nlinarith
  have anti : AntitoneOn (fun u => d u * d u) (Icc (s : ℝ) t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (dc.mul dc) (fun u hu => (dd u (interior_subset hu)).mono interior_subset) fun u hu => hneg u (interior_subset hu)
  have hdt : 0 < d t := sub_pos.2 hlt
  have hpos : ∀ u ∈ Icc (s : ℝ) t, 0 < d u := fun u hu => by
    by_contra hn
    have hs : Icc u (t : ℝ) ⊆ Icc (s : ℝ) t := Icc_subset_Icc_left hu.1
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hu.2 (dc.mono hs) ⟨not_lt.1 hn, hdt.le⟩
    have := anti (hs hx) ht hx.2
    simp only [hx0] at this
    nlinarith
  intro u hu
  have h1 := anti hu ht hu.2
  simp only at h1
  exact le_of_not_gt fun hn => by nlinarith [hpos u hu]

theorem gap_at {Θ : ℝ → ℝ} (h : Back W s t Θ) : Θ s - W s ∈ Ioo 0 (2 * π) := by
  have := h.gap s ⟨le_rfl, NNReal.coe_le_coe.2 h.le⟩
  rwa [Real.toNNReal_coe] at this

/-- The birth on the lower bank, with the flow. -/
theorem low_info (h : Marked r (forceWord w v α β)) (hg : ∀ t, diskGenerated r.W t) {t : ℝ≥0} {θ : ℝ} (hθ : θ ∈ Ioo (r.W t) (r.V 0 t)) :
    ∃ a, 0 < a ∧ a < t ∧ radialCoverInv r.W t θ = radialCoverTip r.W a ∧
      ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back r.W s t Θ ∧ Θ t = θ ∧ |Θ s - r.W s - 0| < ε := by
  have hW : Continuous r.W := h.1.1
  obtain ⟨hF, hv⟩ := force0 h
  have hv0 : r.V 0 0 = r.W 0 := hv.trans h.2.2.1.symm
  have hle : ∀ u, r.V 0 u ≤ r.W u + 2 * π := fun u => by obtain ⟨a, b, c, d⟩ := order h u; linarith
  have he : 0 < r.V 0 t - θ := by linarith [hθ.2]
  have key : ∀ {s : ℝ≥0} {Θ : ℝ → ℝ}, Back r.W s t Θ → Θ t = θ → r.V 0 t - θ ≤ r.V 0 s - Θ s := fun {s Θ} hB hΘ => by
    have := keep_lt hW hF hB (by rw [hΘ]; linarith) s ⟨le_rfl, hB.le⟩
    rw [hΘ] at this; linarith
  rcases birth_of hW (θ := θ) (t := t) ⟨by linarith [hθ.1], by linarith [hθ.2, hle t]⟩ with ⟨Θ, hB, hΘ⟩ | ⟨a, hat, ha⟩
  · have h1 := key hB hΘ
    have h2 := (gap_at hB).1
    rw [hv0] at h1
    linarith
  have hall : ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back r.W s t Θ ∧ Θ t = θ ∧ |Θ s - r.W s - 0| < ε := fun ε hε => by
    obtain ⟨s, h1, h2, Θ, hB, hΘ, h3⟩ := ha (min ε (r.V 0 t - θ)) (lt_min hε he)
    have m1 := min_le_left ε (r.V 0 t - θ)
    have m2 := min_le_right ε (r.V 0 t - θ)
    refine ⟨s, h1, by linarith, Θ, hB, hΘ, ?_⟩
    have h4 := key hB hΘ
    have h5 := gap_at hB
    rw [sub_zero, abs_of_pos h5.1]
    rcases h3 with h3 | h3
    · linarith
    · linarith [hle s]
  refine ⟨a, pos_iff_ne_zero.2 fun h0 => ?_, hat, ?_, hall⟩
  · have hc : Continuous fun u : ℝ≥0 => r.V 0 u - r.W u := (h.1.2.1 0).sub hW
    obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) _ he
    obtain ⟨s, h1, h2, Θ, hB, hΘ, -⟩ := hall η hη
    rw [h0, NNReal.coe_zero, zero_add] at h2
    have h3 := hηc (show dist s 0 < η by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]; exact h2)
    rw [Real.dist_eq, hv0, sub_self, sub_zero] at h3
    linarith [(abs_lt.1 h3).2, key hB hΘ, (gap_at hB).1]
  · have := cover_birth hW hg hall
    rwa [add_zero] at this

/-- The birth on the upper bank, with the flow. -/
theorem high_info (h : Marked r (forceWord w v α β)) (hg : ∀ t, diskGenerated r.W t) {t : ℝ≥0} {θ : ℝ}
    (hθ : θ ∈ Ioo (r.V 2 t + 2 * π) (r.W t + 2 * π)) :
    ∃ a, 0 < a ∧ a < t ∧ radialCoverInv r.W t θ = radialCoverTip r.W a + 2 * π ∧
      ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back r.W s t Θ ∧ Θ t = θ ∧ |Θ s - r.W s - 2 * π| < ε := by
  have hW : Continuous r.W := h.1.1
  obtain ⟨hF, hv⟩ := force2 h
  have hv0 : r.V 2 0 = r.W 0 := hv.trans h.2.2.1.symm
  have hle : ∀ u, r.W u ≤ r.V 2 u + 2 * π := fun u => by obtain ⟨a, b, c, d⟩ := order h u; linarith
  have he : 0 < θ - (r.V 2 t + 2 * π) := by linarith [hθ.1]
  have key : ∀ {s : ℝ≥0} {Θ : ℝ → ℝ}, Back r.W s t Θ → Θ t = θ → θ - (r.V 2 t + 2 * π) ≤ Θ s - (r.V 2 s + 2 * π) := fun {s Θ} hB hΘ => by
    have := keep_gt hW hF hB (by rw [hΘ]; linarith) s ⟨le_rfl, hB.le⟩
    rwa [hΘ] at this
  rcases birth_of hW (θ := θ) (t := t) ⟨by linarith [hθ.1, hle t], by linarith [hθ.2]⟩ with ⟨Θ, hB, hΘ⟩ | ⟨a, hat, ha⟩
  · have h1 := key hB hΘ
    have h2 := (gap_at hB).2
    rw [hv0] at h1
    linarith
  have hall : ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back r.W s t Θ ∧ Θ t = θ ∧ |Θ s - r.W s - 2 * π| < ε := fun ε hε => by
    obtain ⟨s, h1, h2, Θ, hB, hΘ, h3⟩ := ha (min ε (θ - (r.V 2 t + 2 * π))) (lt_min hε he)
    have m1 := min_le_left ε (θ - (r.V 2 t + 2 * π))
    have m2 := min_le_right ε (θ - (r.V 2 t + 2 * π))
    refine ⟨s, h1, by linarith, Θ, hB, hΘ, ?_⟩
    have h4 := key hB hΘ
    have h5 := gap_at hB
    rw [abs_of_neg (by linarith [h5.2])]
    rcases h3 with h3 | h3
    · linarith [hle s]
    · linarith
  refine ⟨a, pos_iff_ne_zero.2 fun h0 => ?_, hat, ?_, hall⟩
  · have hc : Continuous fun u : ℝ≥0 => r.V 2 u - r.W u := (h.1.2.1 2).sub hW
    obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) _ he
    obtain ⟨s, h1, h2, Θ, hB, hΘ, -⟩ := hall η hη
    rw [h0, NNReal.coe_zero, zero_add] at h2
    have h3 := hηc (show dist s 0 < η by rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]; exact h2)
    rw [Real.dist_eq, hv0, sub_self, sub_zero] at h3
    linarith [(abs_lt.1 h3).1, key hB hΘ, (gap_at hB).2]
  · rw [cover_birth hW hg hall]
    have e := (radialCoverInv_spec hW (hg a)).2.2.2.2.2.2 (r.W a : ℂ) 1
    unfold radialCoverTip
    push_cast at e ⊢
    rw [mul_one] at e
    exact e

/-- The backward flow from `θ` runs into the driver at the time `a`, on the side `c`. -/
def Runs (W : Angle) (t : ℝ≥0) (θ c : ℝ) (a : ℝ≥0) : Prop :=
  ∀ ε > 0, ∃ s : ℝ≥0, a ≤ s ∧ (s : ℝ) < a + ε ∧ ∃ Θ, Back W s t Θ ∧ Θ t = θ ∧ |Θ s - W s - c| < ε

theorem gap_min (hW : Continuous W) {Θ : ℝ → ℝ} (h : Back W s t Θ) :
    ∃ δ > 0, ∀ u : ℝ≥0, s ≤ u → u ≤ t → δ ≤ Θ u - W u ∧ δ ≤ 2 * π - (Θ u - W u) := by
  have hc : ContinuousOn (fun u : ℝ => min (Θ u - W u.toNNReal) (2 * π - (Θ u - W u.toNNReal))) (Icc (s : ℝ) t) := by
    have h1 : ContinuousOn (fun u : ℝ => Θ u - W u.toNNReal) (Icc (s : ℝ) t) := (back_cont h).sub (hW.comp continuous_real_toNNReal).continuousOn
    exact continuous_min.comp_continuousOn (h1.prodMk (continuousOn_const.sub h1))
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (NNReal.coe_le_coe.2 h.le)) hc
  have g := h.gap x hx
  refine ⟨_, lt_min g.1 (sub_pos.2 g.2), fun u h1 h2 => ?_⟩
  have h3 := hm (show (u : ℝ) ∈ Icc (s : ℝ) t from ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 h2⟩)
  simp only [mem_ofPred_eq, Real.toNNReal_coe] at h3
  exact le_min_iff.1 h3

/-- On the lower bank the births go down in the angle. -/
theorem runs_low (hW : Continuous W) {θ θ' : ℝ} (hlt : θ < θ') {a a' : ℝ≥0} (h : Runs W t θ 0 a) (h' : Runs W t θ' 0 a') : a' ≤ a := by
  by_contra hn
  have hn : a < a' := not_le.1 hn
  obtain ⟨s, h1, h2, Θ, hB, hΘ, -⟩ := h (a' - a) (sub_pos.2 (NNReal.coe_lt_coe.2 hn))
  have hs : s < a' := NNReal.coe_lt_coe.1 (by linarith)
  obtain ⟨δ, hδ, hm⟩ := gap_min hW hB
  obtain ⟨s', h3, -, Θ', hB', hΘ', h4⟩ := h' δ hδ
  have h5 := apart (back_mono hB (hs.le.trans h3) hB'.le) hB' (by rw [hΘ, hΘ']; exact hlt) s' ⟨le_rfl, NNReal.coe_le_coe.2 hB'.le⟩
  rw [hΘ, hΘ'] at h5
  linarith [(hm s' (hs.le.trans h3) hB'.le).1, (abs_lt.1 h4).2]

/-- On the upper bank the births go up in the angle. -/
theorem runs_high (hW : Continuous W) {θ θ' : ℝ} (hlt : θ < θ') {a a' : ℝ≥0} (h : Runs W t θ (2 * π) a) (h' : Runs W t θ' (2 * π) a') : a ≤ a' := by
  by_contra hn
  have hn : a' < a := not_le.1 hn
  obtain ⟨s, h1, h2, Θ, hB, hΘ, -⟩ := h' (a - a') (sub_pos.2 (NNReal.coe_lt_coe.2 hn))
  have hs : s < a := NNReal.coe_lt_coe.1 (by linarith)
  obtain ⟨δ, hδ, hm⟩ := gap_min hW hB
  obtain ⟨s', h3, -, Θ', hB', hΘ', h4⟩ := h δ hδ
  have h5 := apart hB' (back_mono hB (hs.le.trans h3) hB'.le) (by rw [hΘ, hΘ']; exact hlt) s' ⟨le_rfl, NNReal.coe_le_coe.2 hB'.le⟩
  rw [hΘ, hΘ'] at h5
  linarith [(hm s' (hs.le.trans h3) hB'.le).2, (abs_lt.1 h4).1]

end IGBlueprint.Lib.N79_1Fsl
