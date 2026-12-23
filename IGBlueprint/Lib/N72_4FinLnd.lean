import IGBlueprint.Lib.N72_4FinLndGeo

/-!
# Node 72.4: `LandEnd` from `Merge`

`gap_zero`: the wall with gap 0 has no excursion with an end in the first interval, since it runs along the real line from its first contact. `near_off`: right of the
end of an excursion and near it the real line is off the wall. `u1`: the ends of the excursions are not in a given null set, if the probes from the rationals join
the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec hK0)

variable {p : ConeProfile} {u : DiskPair} {d : ConeCollision}

/-- **An excursion has a positive gap.** -/
theorem Lnd.gap_exc (hF : Fit p) (h : Fut p u d) {s : Side} {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (he : excursionRecord d s j t) : 0 < gap p s j := by
  refine gap_pos hF hj ?_
  rintro e rfl rfl
  obtain ⟨⟨ht, y, hy, hyt⟩, a, hat, ha, ho, -⟩ := he
  have hq := h.root.foot
  obtain ⟨t₀, h0, h1, h2⟩ := h.root.line e
  have hy' : y ∈ Ioo 0 (1 + d.foot) := by simpa using hy
  have hyI : realPt y ∈ realPt '' Icc 0 (1 + d.foot) := ⟨y, Ioo_subset_Icc_self hy', rfl⟩
  rcases lt_trichotomy t t₀ with h3 | h3 | h3
  · exact disjoint_left.1 h2 ⟨t, ⟨ht.1, h3⟩, rfl⟩ (hyt ▸ hyI)
  · have h4 : ((d.walls .left).part t₀ 1).start = (d.walls .left).run t₀ := N60_4Fin.part_start _ _ _
    have h5 : (linePiece (1 + d.foot) 0).start = realPt (1 + d.foot) := by
      show (Curve.ofFun _).run 0 = _
      obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun t : ℝ => realPt ((1 + d.foot) + t * (0 - (1 + d.foot))))
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).comp (by fun_prop)).continuousOn
      have h6 := hφ.run 0 ⟨le_rfl, zero_le_one⟩
      rw [hφ.zero] at h6
      rw [h6]; simp
    rw [h1, h5, ← h3, ← hyt] at h4
    exact hy'.2.ne' (N43_3Fin.realPt_injective h4)
  · obtain ⟨r, hr⟩ := exists_between (max_lt hat h3)
    have h4 := Lnd.open_mem (h.root.walls .left).2.1 ha.1 hat ht.2.le ho ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
    have h5 : (d.walls .left).run r ∈ ((d.walls .left).part t₀ 1).trace := by
      rw [N15_1.trace_part _ h0.1.le h0.2.le le_rfl]
      exact ⟨r, ⟨((le_max_right _ _).trans_lt hr.1).le, hr.2.le.trans ht.2.le⟩, rfl⟩
    rw [h1, N62_7Fin.Slit.line_trace] at h5
    obtain ⟨x, -, hx⟩ := h5
    exact N7_3Fin.realPt_not_half x (hx ▸ h4)

/-- **The real line right of the end of an excursion is off the wall.** -/
theorem Lnd.near_off (h : Fut p u d) {s : Side} {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (he : excursionRecord d s j t) :
    ∃ δ > 0, ∀ y ∈ Ioo (d.reading s t) (d.reading s t + δ), realPt y ∉ (d.walls s).trace := by
  obtain ⟨ht, a, hat, ha, ho, -⟩ := he
  obtain ⟨hs, hi, -⟩ := h.root.walls s
  have hxt := visit_real ht
  set x := d.reading s t with hx
  have hxI : x ∈ Ioo ((j : ℝ) - 1) (j + d.foot) := by
    obtain ⟨y, hy, e⟩ := ht.2
    rw [hxt] at e; exact N43_3Fin.realPt_injective e ▸ hy
  have htI : t ∈ unitInterval := ⟨ht.1.1.le, ht.1.2.le⟩
  have hKc : IsClosed ((d.walls s).run '' Icc 0 a) :=
    (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run _).mono (Icc_subset_Icc le_rfl ha.2.le))).isClosed
  have hxK : realPt x ∉ (d.walls s).run '' Icc 0 a := by
    rintro ⟨r, hr, e⟩
    rw [← hxt] at e
    have := hi ⟨hr.1, hr.2.trans ha.2.le⟩ htI e
    linarith [hr.2]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal : Continuous realPt)) x hxK
  refine ⟨min δ (j + d.foot - x), lt_min hδ (by linarith [hxI.2]), fun y hy => ?_⟩
  have hy1 : y < x + δ := hy.2.trans_le (by linarith [min_le_left δ (j + d.foot - x)])
  have hy2 : y < j + d.foot := hy.2.trans_le (by linarith [min_le_right δ (j + d.foot - x)])
  rintro ⟨r, hr, e⟩
  rcases le_or_gt r a with h1 | h1
  · exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith⟩) ⟨r, ⟨hr.1, h1⟩, e⟩
  rcases lt_trichotomy r t with h2 | h2 | h2
  · exact N7_3Fin.realPt_not_half y (e ▸ Lnd.open_mem hi ha.1 hat ht.1.2.le ho ⟨h1, h2⟩)
  · rw [h2, hxt] at e
    exact hy.1.ne (N43_3Fin.realPt_injective e)
  · have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun h3 => by
      obtain ⟨q, hq, hqe⟩ := wall_end h s
      rw [h3, show (d.walls s).run 1 = realPt q from hqe] at e
      have := N43_3Fin.realPt_injective e
      linarith [hy.1, visit_pos hj ht]
    have hrv : r ∈ d.trueVisits s j := ⟨⟨ht.1.1.trans h2, hr1⟩, y, ⟨hxI.1.trans hy.1, hy2⟩, e.symm⟩
    have h4 := anti h s hj ht hrv h2
    have h5 : d.reading s r = y := N43_3Fin.realPt_injective ((visit_real hrv).symm.trans e)
    rw [h5] at h4
    exact lt_asymm h4 hy.1

/-- **The ends of the excursions**, from the probes of the rationals. -/
theorem u1 (hM : Merge) : LandEnd := by
  intro p hF w N hN
  obtain ⟨z, hz⟩ := exists_surjective_nat ℚ
  have hk : 0 < dual p.K := div_pos (by norm_num) (hK0 hF)
  set M : Set ℝ := ⋃ i, (fun y : ℝ => y + (z i : ℝ)) ⁻¹' N with hMd
  have hM0 : volume M = 0 := measure_iUnion_null fun i => by rw [measure_preimage_add_right]; exact hN
  have hS : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩
  have key : ∀ (s : Side) (j : ℕ), ∀ᵐ u ∂one p w, ∀ d, Fut p u d → ∀ t, 1 ≤ j → excursionRecord d s j t → d.reading s t ∉ N := by
    intro s j
    set h := gap p s j / lam (dual p.K) - 2 with hh
    have hT : ∃ T, Full (dual p.K) T ∧ ((Word.adjacent h (-2-h)).ready → ∀ v : Curve × HField, (Word.adjacent h (-2-h), v) ∈ T → Lnd.LandsOff M v.1) := by
      by_cases hr : (Word.adjacent h (-2-h)).ready
      · obtain ⟨T, h1, h2⟩ := Lnd.full_one (Lnd.ae_lands hk hr hM0)
        exact ⟨T, h1, fun _ => h2⟩
      · exact ⟨univ, ⟨MeasurableSet.univ, fun _ _ => ae_of_all _ fun _ => mem_univ _⟩, fun a => absurd a hr⟩
    obtain ⟨T, hT, hTl⟩ := hT
    filter_upwards [hM p hF w (fun i => (z i : ℝ)) T hT] with u hu d hd t hj he
    obtain ⟨δ, hδ, hoff⟩ := Lnd.near_off hd hj he
    obtain ⟨δ', hδ', hm⟩ := hu d hd s j t hj (Lnd.gap_exc hF hd hj he) he.1 1 one_pos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show d.reading s t < d.reading s t + min δ δ' by linarith [lt_min hδ hδ'])
    obtain ⟨i, rfl⟩ := hz q
    obtain ⟨C, G, hP, hJ⟩ := hm i ⟨hq1, hq2.trans_le (by linarith [min_le_right δ δ'])⟩ (hoff _ ⟨hq1, hq2.trans_le (by linarith [min_le_left δ δ'])⟩)
    have hv := visit_real he.1
    obtain ⟨ht, a, hat, ha, ho, -⟩ := he
    have h3 := Lnd.lands_at (hd.root.walls s).2.1 (hTl hP.ready (C, G) hP.mem) ht.1.2 ha.1 hat hv hq1 ho hJ
    exact fun h4 => h3 (mem_iUnion.2 ⟨i, by show d.reading s t - z i + z i ∈ N; rwa [sub_add_cancel]⟩)
  filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 fun j => key s j] with u hu d hd s j t hj he
  exact hu s j d hd t hj he

end IGBlueprint.Lib.N72_4Fin
