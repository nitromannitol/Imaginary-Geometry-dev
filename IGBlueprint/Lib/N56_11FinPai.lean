import IGBlueprint.Lib.N56_11FinDefs

/-!
# Node 56.11: the double points of a chord in time

`moves`: the trace is constant on no interval. `many_three`, `times_two`: visits of the path and times of the trace. `early`: after a positive
time the trace keeps away from `0`. `pairStep`: `PairStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_11Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Many)
open IGBlueprint.Lib.N38_3Fin (Pair exists_stage ae_path_of_chordal)
open IGBlueprint.Lib.N15_1 (tauI tau_lt_one tau_strictMono tau_inv tau_surj)

attribute [-instance] curveTopology

variable {a : Stage} {z : ℂ}

/-- **The trace is constant on no interval.** -/
theorem moves (h : a ∈ StrongMarkov.GoodSt) {s r : ℝ≥0} (hsr : s < r) (z : ℂ) : ∃ u ∈ Ioo s r, a.η u ≠ z := by
  obtain ⟨hb, hl, hc, h0⟩ := h
  have hlt : ∀ u : ℝ≥0, (u : ℝ≥0∞) < a.life := fun u => by rw [hl]; exact ENNReal.coe_lt_top
  by_contra! hn
  obtain ⟨u, hsu, hur⟩ := exists_between hsr
  obtain ⟨v, huv, hvr⟩ := exists_between hur
  have he : a.track u = a.track v := by
    refine Subset.antisymm (image_mono (Icc_subset_Icc_right huv.le)) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases le_or_gt x u with h | h
    · exact ⟨x, ⟨hx.1, h⟩, rfl⟩
    · exact ⟨u, ⟨bot_le, le_rfl⟩, (hn u ⟨hsu, hur⟩).trans (hn x ⟨hsu.trans h, hx.2.trans_lt hvr⟩).symm⟩
  let W := fun x : ℝ => a.W x.toNNReal
  have hWc : Continuous W := hc.1.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simpa only [W, Real.toNNReal_zero] using h0
  have hA := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 (hlt u)
  have hB := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 (hlt v)
  have he' : (⟨QuantumZipper.fwdHull W u, isHPHull_fwdHull hWc u.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull W v, isHPHull_fwdHull hWc v.coe_nonneg⟩ := by
    apply Subtype.ext
    change QuantumZipper.fwdHull W u = QuantumZipper.fwdHull W v
    rw [hA, hB]
    exact congrArg fillH he
  have hcap := congrArg HPHull.hcap he'
  rw [hcap_fwdHull hWc hW0' u.coe_nonneg, hcap_fwdHull hWc hW0' v.coe_nonneg] at hcap
  exact huv.ne (Subtype.ext (show (u : ℝ) = v by linarith only [hcap]))

theorem raw_tau (h : a ∈ StrongMarkov.GoodSt) (y : ℝ≥0) : PathMeasurable.raw a (tauI y) = pt (a.η y) := by
  rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated h.1)]
  unfold Stage.fromTime
  rw [ite_eq_left (tau_lt_one y)]
  congr 2
  have h1 : (tauI y : ℝ) / (1 - tauI y) = y := tau_inv y.2
  rw [h1, Real.toNNReal_coe]

/-- **Three times are three visits.** -/
theorem many_three (h : a ∈ StrongMarkov.GoodSt) {s t u : ℝ≥0} (hst : s < t) (htu : t < u) (h1 : a.η s = z) (h2 : a.η t = z)
    (h3 : a.η u = z) : Many a.path 3 (pt z) := by
  obtain ⟨m, hm, hmz⟩ := moves h hst z
  obtain ⟨n, hn, hnz⟩ := moves h htu z
  have hne : ∀ {x : ℝ≥0}, a.η x ≠ z → 0 < sdist (pt z) (pt (a.η x)) := fun hx =>
    N38_1Fin.sdist_pos fun he => hx (OnePoint.coe_injective he).symm
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h.1), N38_1Fin.many_ofRaw]
  let f : ℕ → ℝ≥0 := fun i => if i = 0 then s else if i = 1 then m else if i = 2 then t else if i = 3 then n else u
  refine ⟨min (sdist (pt z) (pt (a.η m))) (sdist (pt z) (pt (a.η n))), lt_min (hne hmz) (hne hnz), fun i => tauI (f i),
    fun i j hij => tau_strictMono.monotone ((monotone_nat_of_le_succ (f := f) fun i => ?_) hij), fun i hi => ?_, fun i hi => ?_⟩
  · rcases i with _ | _ | _ | _ | i
    · exact hm.1.le
    · exact hm.2.le
    · exact hn.1.le
    · exact hn.2.le
    · exact le_rfl
  · rw [raw_tau h]
    interval_cases i
    · exact congrArg pt h1
    · exact congrArg pt h2
    · exact congrArg pt h3
  · rw [raw_tau h]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **Two visits are two times.** -/
theorem times_two (h : a ∈ StrongMarkov.GoodSt) (hm : Many a.path 2 (pt z)) : ∃ s t : ℝ≥0, s < t ∧ a.η s = z ∧ a.η t = z := by
  have hgood := PathMeasurable.good_of_generated h.1
  rw [PathMeasurable.path_eq_raw hgood, N38_1Fin.many_ofRaw] at hm
  obtain ⟨δ, hδ, t, h1, h2, h3⟩ := hm
  have hx : ∀ u : unitInterval, PathMeasurable.raw a u = pt z → ∃ x : ℝ≥0, tauI x = u ∧ a.η x = z := fun u hu => by
    have hu1 : (u : ℝ) < 1 := by
      by_contra hn
      rw [PathMeasurable.raw_apply, ite_eq_left hgood] at hu
      unfold Stage.fromTime Stage.endPoint at hu
      rw [ite_eq_right hn, ite_eq_left h.2.1] at hu
      exact OnePoint.coe_ne_infty z hu.symm
    obtain ⟨x, hx⟩ := tau_surj u.2.1 hu1
    have hx' : tauI x = u := Subtype.ext hx
    refine ⟨x, hx', OnePoint.coe_injective ?_⟩
    rw [← hx', raw_tau h] at hu; exact hu
  obtain ⟨x, hx1, hx2⟩ := hx _ (h2 0 (by norm_num))
  obtain ⟨y, hy1, hy2⟩ := hx _ (h2 1 (by norm_num))
  refine ⟨x, y, tau_strictMono.lt_iff_lt.1 (lt_of_le_of_ne (by rw [hx1, hy1]; exact h1 (by norm_num)) fun he => ?_), hx2, hy2⟩
  rw [hx1, hy1] at he
  have h4 : t 1 = t 0 := le_antisymm ((h1 (by norm_num : 1 ≤ 2 * 1)).trans he.ge) (h1 (by norm_num))
  have h5 := h3 0 (by norm_num)
  rw [show 2 * 0 + 1 = 1 from rfl, h4, show t 0 = t (2 * 0) from rfl, h2 0 (by norm_num), CurveBorel.sdist_self] at h5
  exact absurd h5 (not_le.2 hδ)

/-- **After a positive time the trace keeps away from `0`.** -/
theorem early (h : a ∈ StrongMarkov.GoodSt) (h0 : a.η 0 = 0) (h2 : ¬ Many a.path 2 (pt 0)) {T : ℝ≥0} (hT : 0 < T) :
    ∃ ε > 0, ∀ t, ‖a.η t‖ < ε → t ≤ T := by
  have hne : ∀ t : ℝ≥0, 0 < t → a.η t ≠ 0 := fun t ht he => h2 (by
    have := N56_7Fin.many_of_times h ht (x := 0) (by rw [h0]; simp) (by rw [he]; simp)
    rwa [N7_3Fin.realPt_zero] at this)
  have hK : IsClosed (PathMeasurable.raw a '' {u | tauI T ≤ u}) :=
    (isClosed_Ici.isCompact.image (PathMeasurable.raw a).continuous).isClosed
  have h3 : pt 0 ∉ PathMeasurable.raw a '' {u | tauI T ≤ u} := by
    rintro ⟨u, hu, he⟩
    have hu1 : (u : ℝ) < 1 := by
      by_contra hn
      rw [PathMeasurable.raw_apply, ite_eq_left (PathMeasurable.good_of_generated h.1)] at he
      unfold Stage.fromTime Stage.endPoint at he
      rw [ite_eq_right hn, ite_eq_left h.2.1] at he
      exact OnePoint.coe_ne_infty _ he.symm
    obtain ⟨x, hx⟩ := tau_surj u.2.1 hu1
    have hx' : tauI x = u := Subtype.ext hx
    rw [← hx', raw_tau h] at he
    have hu' : tauI T ≤ u := hu
    rw [← hx'] at hu'
    exact hne x (hT.trans_le (tau_strictMono.le_iff_le.1 hu')) (OnePoint.coe_injective he)
  have hO : IsOpen (pt ⁻¹' (PathMeasurable.raw a '' {u | tauI T ≤ u})ᶜ) := hK.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO 0 h3
  refine ⟨ε, hε, fun t ht => ?_⟩
  by_contra! hlt
  exact hb (mem_ball_zero_iff.2 ht) ⟨tauI t, tau_strictMono.monotone hlt.le, raw_tau h t⟩

theorem pairStep : PairStep := by
  intro K ρ hK hρ hc ν hν
  have h0 : 0 < K := by linarith [hK.1]
  have hgt := N38_4Fin.crit_gt hK
  have e : adjLaw K 0 ρ = chordal K (.one .right 0 ρ) := N14_2.one_pair h0 .right ρ
  rw [e] at hc
  obtain ⟨Y, hY, hlaw, hae⟩ := exists_stage h0 (show -2 < ρ by linarith) hν
  filter_upwards [hae, ae_path_of_chordal hY hlaw (hae.mono fun _ h => h.1) hc] with f h1 h2
  obtain ⟨hg, hW⟩ := h1
  have h5 := hg.1.1
  rw [hg.2.1, hW] at h5
  have hW0 : (Y f).η 0 = 0 := h5.1
  refine ⟨(Y f).η, h5, hW ▸ hg.2.2.1.1, fun s t u hst htu e1 e2 => ?_, fun T hT => ?_⟩
  · exact h2.three _ (many_three hg hst htu e1 rfl e2.symm)
  · obtain ⟨ε, hε, h3⟩ := early hg hW0 h2.zero hT
    obtain ⟨z, hz, hzε, hm⟩ := h2.near ε hε
    obtain ⟨s, t, hst, e1, e2⟩ := times_two hg hm
    exact ⟨s, t, hst, h3 t (by rwa [e2]), e1.trans e2.symm, by rw [e1]; exact hz⟩

end IGBlueprint.Lib.N56_11Fin
