import IGBlueprint.Lib.N10_3FinC1
import IGBlueprint.Lib.N5_1Full

/-!
# Node 10.3: the second clause

`bank_free`: a chord of `U l' r' y` almost surely misses a protected open boundary ray. `clause_two`: the
chords of words with at most one mark on each side rarely come close to a unit segment of a protected bank,
uniformly over the word and the segment.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_3Fin

open IGBlueprint
open IGBlueprint.Lib.N8_2Fin (U ordered_U legal_U)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k l r : ℝ}

/-- The weight and the position on the side `s`. -/
theorem cum_side {l' r' : ℝ} {y : ℝ × ℝ} (hy : y ∈ Qd) (s : Side) (z : ℝ) :
    (U l' r' y).cum s z = if s.select y.1 y.2 ≤ z then s.select l' r' else 0 := by
  rw [cum_U hy.1 hy.2]
  cases s <;> rfl

/-- **A protected ray is missed.** -/
theorem bank_free (hk : ordinary k) {l' r' : ℝ} (hl : -2 < l') (hr : -2 < r') {y : ℝ × ℝ} (hy : y ∈ Qd)
    (s : Side) (hp : avoid k ≤ s.select l' r') :
    ∀ᵐ c ∂chordal k (U l' r' y), ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∉ c.trace := by
  have hR : (U l' r' y).ready := ready_U hl hr hy.1 hy.2
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  set p : ℝ := s.select y.1 y.2 with hpd
  set b : ℝ := s.select l' r' with hb
  have hp0 : 0 ≤ p := by cases s; exacts [hy.1, hy.2]
  have hb2 : -2 < b := by cases s; exacts [hl, hr]
  have hc := cum_side (l' := l') (r' := r') hy s
  -- the point under the mark
  have a1 : ∀ᵐ c ∂chordal k (U l' r' y), 0 < p → realPt (s.sign * p) ∉ c.trace := by
    by_cases h : 0 < p
    · have := N10_7Fin.no_real (r := min b 0) (B := |l'| + |r'|) hk (lt_min hb2 (by norm_num))
        (by positivity) (s := s) hR (bdd_U hl hr (.inl rfl) (.inl rfl) hy).abs h fun z _ => by
          rw [hc]; split_ifs
          · exact min_le_left _ _
          · exact min_le_right _ _
      exact this.mono fun c h1 _ => h1
    · exact ae_of_all _ fun c h1 => absurd h1 h
  -- below the mark
  have a2 : ∀ᵐ c ∂chordal k (U l' r' y), ∀ x, 0 < x → x < p → realPt (s.sign * x) ∉ c.trace := by
    by_cases h : 0 < p
    · have h1 : OpenReading (U l' r' y) s ((fun x => s.sign * x) ⁻¹' Ioo 0 p) 0 := by
        refine ⟨isOpen_Ioo.preimage (by fun_prop), ?_, fun x hx => hx.1, fun x hx => ?_⟩
        · cases s
          · have : (fun x => Side.left.sign * x) ⁻¹' Ioo 0 p = Ioo (-p) 0 := by
              ext x; simp only [Side.sign, mem_preimage, mem_Ioo, neg_mul, one_mul]
              constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
            rw [this]; exact isConnected_Ioo (by linarith)
          · have : (fun x => Side.right.sign * x) ⁻¹' Ioo 0 p = Ioo 0 p := by
              ext x; simp only [Side.sign, mem_preimage, one_mul]
            rw [this]; exact isConnected_Ioo h
        · rw [hc, N8_2Fin.abs_of_side (s := s) hx.1.le]
          exact ite_eq_right (not_le.2 hx.2)
      filter_upwards [N5_1Full.n5_1_full k _ s _ 0 hk hR h1 hav] with c h2 x hx hxp h3
      refine disjoint_left.1 h2 (show s.sign * x ∈ c.realTrace from h3) ?_
      show s.sign * (s.sign * x) ∈ Ioo 0 p
      rw [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> simp [Side.sign], one_mul]
      exact ⟨hx, hxp⟩
    · exact ae_of_all _ fun c x h1 h2 => absurd (h1.trans h2) h
  -- above the mark
  have a3 : ∀ᵐ c ∂chordal k (U l' r' y), ∀ x, p < x → realPt (s.sign * x) ∉ c.trace := by
    have h1 : OpenReading (U l' r' y) s ((fun x => s.sign * x) ⁻¹' Ioi p) b := by
      refine ⟨isOpen_Ioi.preimage (by fun_prop), ?_, fun x hx => hp0.trans_lt hx, fun x hx => ?_⟩
      · cases s
        · have : (fun x => Side.left.sign * x) ⁻¹' Ioi p = Iio (-p) := by
            ext x; simp only [Side.sign, mem_preimage, mem_Ioi, mem_Iio, neg_mul, one_mul]
            constructor <;> intro h <;> linarith
          rw [this]; exact isConnected_Iio
        · have : (fun x => Side.right.sign * x) ⁻¹' Ioi p = Ioi p := by
            ext x; simp only [Side.sign, mem_preimage, one_mul]
          rw [this]; exact isConnected_Ioi
      · have hx' : p < s.sign * x := hx
        rw [hc, N8_2Fin.abs_of_side (s := s) (hp0.trans hx'.le)]
        exact ite_eq_left hx'.le
    filter_upwards [N5_1Full.n5_1_full k _ s _ b hk hR h1 hp] with c h2 x hx h3
    refine disjoint_left.1 h2 (show s.sign * x ∈ c.realTrace from h3) ?_
    show p < s.sign * (s.sign * x)
    rwa [← mul_assoc, show s.sign * s.sign = 1 by cases s <;> simp [Side.sign], one_mul]
  filter_upwards [a1, a2, a3] with c h1 h2 h3 x hx
  rcases lt_trichotomy x p with h | h | h
  · exact h2 x hx h
  · rw [h]; exact h1 (h ▸ hx)
  · exact h3 x h

/-! ### Neighbourhoods of a segment of the bank -/

theorem isOpen_miss {S : Set Sph} (hS : IsClosed S) : IsOpen {c : Curve | Disjoint c.trace S} := by
  have key : ∀ c : Curve, c.trace = range c.rep := fun c => by
    conv_lhs => rw [← N17_2Chart.ofRaw_rep c]
    exact N19_2.trace_ofRaw _
  refine Metric.isOpen_iff.2 fun c hc => ?_
  have hcc : IsCompact c.trace := by rw [key]; exact isCompact_range c.rep.continuous
  obtain ⟨δ, hδ, h1⟩ := hc.exists_thickenings hcc hS
  refine ⟨δ, hδ, fun b hb => disjoint_left.2 fun p hp hpS => ?_⟩
  obtain ⟨g, hg, hfg⟩ := CurveBorel.exists_close c.rep b δ
    (by rw [N17_2Chart.ofRaw_rep, dist_comm]; exact hb)
  rw [← hg, N19_2.trace_ofRaw] at hp
  obtain ⟨u, rfl⟩ := hp
  refine disjoint_left.1 h1 ?_ (self_subset_thickening hδ S hpS)
  refine mem_thickening_iff.2 ⟨c.rep u, by rw [key]; exact ⟨u, rfl⟩, ?_⟩
  rw [dist_comm]
  exact (CurveBorel.dist_le_sdist _ _).trans_lt (hfg u)

/-- The unit segment of the bank. -/
def Seg (s : Side) : Set ℂ := (fun t : ℝ => (t : ℂ) + (bankCoord s : ℂ) * Complex.I) '' Icc 0 1

theorem isCompact_seg (s : Side) : IsCompact (Seg s) := isCompact_Icc.image (by fun_prop)

theorem continuous_logPoint : Continuous logPoint :=
  OnePoint.continuous_coe.comp Complex.continuous_exp

/-- The curves that stay away from the `η`-neighbourhood of the segment. -/
def Away (s : Side) (η : ℝ) : Set Curve := {c | Disjoint c.trace (logPoint '' cthickening η (Seg s))}

theorem isOpen_away (s : Side) (η : ℝ) : IsOpen (Away s η) :=
  isOpen_miss ((isCompact_seg s).cthickening.image continuous_logPoint).isClosed

theorem away_anti (s : Side) {η η' : ℝ} (h : η ≤ η') : Away s η' ⊆ Away s η := fun _ hc =>
  hc.mono_right (image_mono (cthickening_mono h _))

theorem near_away {s : Side} {η : ℝ} : nearUnit s 0 η ⊆ (Away s η)ᶜ := by
  rintro c ⟨z, ⟨-, hz⟩, t, ht, hzt⟩ hc
  refine disjoint_left.1 hc hz ⟨z, ?_, rfl⟩
  refine mem_cthickening_of_dist_le z _ η _ ⟨t, by simpa using ht, rfl⟩ ?_
  rw [dist_eq_norm]
  exact hzt.le

theorem exists_away {c : Curve} {s : Side} (h : ∀ x : ℝ, 0 < x → realPt (s.sign * x) ∉ c.trace) :
    c ∈ ⋃ j : ℕ, Away s (1 / ((j : ℝ) + 1)) := by
  have hcl : IsClosed (logPoint ⁻¹' c.trace) := by
    have e : c.trace = range c.rep := by
      conv_lhs => rw [← N17_2Chart.ofRaw_rep c]
      exact N19_2.trace_ofRaw _
    rw [e]
    exact (isCompact_range c.rep.continuous).isClosed.preimage continuous_logPoint
  have hd : Disjoint (Seg s) (logPoint ⁻¹' c.trace) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, -, rfl⟩ ht
    have him : ((t : ℂ) + (bankCoord s : ℂ) * Complex.I).im = bankCoord s := by simp
    have h1 : pt (Complex.exp ((t : ℂ) + (bankCoord s : ℂ) * Complex.I)) ∈ c.trace := ht
    rw [N9_3Fin.exp_bank him] at h1
    exact h _ (Real.exp_pos _) h1
  obtain ⟨δ, hδ, h1⟩ := hd.exists_cthickenings (isCompact_seg s) hcl
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  refine mem_iUnion.2 ⟨j, disjoint_right.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hzc
  exact disjoint_left.1 h1 (cthickening_mono hj.le _ hz) (self_subset_cthickening _ hzc)

/-- Moving the segment to the origin by a dilation. -/
theorem near_shift (hk : ordinary k) {l' r' : ℝ} (hl : -2 < l') (hr : -2 < r') {y : ℝ × ℝ} (hy : y ∈ Qd)
    (s : Side) (h δ : ℝ) : chordal k (U l' r' y) (nearUnit s h δ) ≤
      chordal k (U l' r' (Real.exp (-h) * y.1, Real.exp (-h) * y.2)) (nearUnit s 0 δ) := by
  have hρ := Real.exp_pos (-h)
  rw [law_scaled hk hy.1 hy.2 hρ]
  refine le_trans (measure_mono_ae ?_)
    (Measure.le_map_apply (N8_1Fin.measurable_dil hρ.ne').aemeasurable (nearUnit s 0 δ))
  filter_upwards [ae_chord hk (legal_U hl hr hy.1 hy.2)] with c hc hcn
  obtain ⟨z, ⟨hz1, hz2⟩, t, ht, hzt⟩ := hcn
  have hdc : Continuous (dilation (Real.exp (-h))) := N61_1.continuous_dilation hρ.ne'
  have htr := (N7_3Fin.map_facts hc.1.2.2 hdc.continuousOn).2.2
  refine ⟨z - (h : ℂ), ⟨?_, ?_⟩, t - h, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  · simpa [Sclosed] using hz1
  · show logPoint (z - (h : ℂ)) ∈ (c.map (dilation (Real.exp (-h)))).trace
    rw [htr]
    refine ⟨logPoint z, hz2, ?_⟩
    rw [N17_2Chart.dilation_eq]
    show pt ((((Real.exp (-h) : ℝ)) : ℂ) * Complex.exp z + ((0 : ℝ) : ℂ)) = pt (Complex.exp (z - h))
    congr 1
    rw [Complex.ofReal_zero, add_zero, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · refine lt_of_eq_of_lt ?_ hzt
    congr 1
    push_cast
    ring

/-- **The second clause.** -/
theorem clause_two (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (w : Word) (s : Side) (h : ℝ),
      w.single l r → w.protects k s → (chordal k w).real (nearUnit s h δ) < ε := by
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  have hj : ∀ s : Side, ∃ j : ℕ, ∀ (l' r' : ℝ) (y : ℝ × ℝ), (l' = l ∨ l' = 0) → (r' = r ∨ r' = 0) →
      y ∈ Qd → avoid k ≤ s.select l' r' →
        chordal k (U l' r' y) (Away s (1 / ((j : ℝ) + 1)))ᶜ < ENNReal.ofReal ε := fun s =>
    unif hk hl hr (A := fun l' r' => avoid k ≤ s.select l' r')
      (fun {l' r' l₁ r₁} h h1 h2 => by
        cases s
        · rcases h1 with rfl | rfl
          · exact h
          · exact hav
        · rcases h2 with rfl | rfl
          · exact h
          · exact hav)
      (fun j => isOpen_away s _)
      (fun i j hij => away_anti s (one_div_le_one_div_of_le (by positivity)
        (by have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
            linarith)))
      (fun l' r' y h1 h2 h3 h4 => (bank_free hk (wt_gt hl h1) (wt_gt hr h2) h3 s h4).mono
        fun c hc => exists_away hc) (ENNReal.ofReal_pos.2 he)
  choose j hj using hj
  set δ : ℝ := min (1 / ((j .left : ℝ) + 1)) (1 / ((j .right : ℝ) + 1)) with hδ
  have hδs : ∀ s, δ ≤ 1 / ((j s : ℝ) + 1) := fun s => by
    cases s; exacts [min_le_left _ _, min_le_right _ _]
  refine ⟨δ, lt_min (by positivity) (by positivity), fun w s h hw hp => ?_⟩
  obtain ⟨l', r', y, h1, h2, hy, h3, h4⟩ := exists_U hk.1 hw
  have hp0 : 0 ≤ s.select y.1 y.2 := by cases s; exacts [hy.1, hy.2]
  have hprot : avoid k ≤ s.select l' r' := by
    have := hp _ hp0
    rwa [h4 s _ hp0, cum_side hy, ite_eq_left le_rfl] at this
  rw [h3]
  have hP := prob_U (l := l') (r := r') hk hy.1 hy.2
  have hρ := Real.exp_pos (-h)
  have hy' : (Real.exp (-h) * y.1, Real.exp (-h) * y.2) ∈ Qd :=
    ⟨mul_nonneg hρ.le hy.1, mul_nonneg hρ.le hy.2⟩
  refine real_lt (((near_shift hk (wt_gt hl h1) (wt_gt hr h2) hy s h δ).trans (measure_mono ?_)).trans_lt
    (hj s l' r' _ h1 h2 hy' hprot))
  exact near_away.trans (compl_subset_compl.2 (away_anti s (hδs s)))

end IGBlueprint.Lib.N10_3Fin
