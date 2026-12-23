import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N43_3FinMeaD

/-!
# Node 62.7: the slit chart of a random curve on the real line

`exists_real`: the values of the slit chart at real points are jointly measurable in the curve and the point.
`exists_corners`: so are the corners. `exists_old`: so are the points over a fixed genuine point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_2Fin
open InteractingSLE (IsHPHull IsMapOut fillH)
open InteractingSLE.ConformalImage (mapOut)

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {G : Set Ω} {c : Ω → Curve}

/-- The curves of a good event; empty elsewhere. -/
def trk (G : Set Ω) (c : Ω → Curve) (ω : Ω) : Set ℂ := if ω ∈ G then (c ω).finiteTrace else ∅

/-- The curve has a slit with some data. -/
def HasSlit (A : Curve) : Prop := ∃ z x e p, Slit A z x e p

theorem HasSlit.lower {A : Curve} (h : HasSlit A) : IsPreconnected (A.finiteTrace ∪ InteractingSLE.Restart.lowerHalf) := by
  obtain ⟨z, x, e, p, S⟩ := h
  have h1 : IsPreconnected A.finiteTrace := by
    have h2 : A.finiteTrace = value '' A.trace := by
      ext w
      constructor
      · intro hw; exact ⟨pt w, hw, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        show pt (value q) ∈ A.trace
        rw [pt_value (S.trace_sub hq).2]; exact hq
    rw [h2]
    refine (isPreconnected_Icc.image _ (continuous_run A).continuousOn).image _ fun q hq => ?_
    exact (continuousAt_value' (S.trace_sub hq).2).continuousWithinAt
  have h3 : IsPreconnected InteractingSLE.Restart.lowerHalf := InteractingSLE.isPreconnected_lowerHalf
  refine h1.union (x : ℂ) ⟨1, ⟨zero_le_one, le_rfl⟩, S.run_one⟩ ?_ h3
  show ((x : ℂ)).im ≤ 0
  simp

/-- **The slit chart on the real line is jointly measurable.** -/
theorem exists_real (hG : MeasurableSet G) (hc : Measurable c) (hS : ∀ ω ∈ G, HasSlit (c ω)) :
    ∃ R : Ω × ℝ → ℂ, Measurable R ∧ ∀ ω ∈ G, ∀ v : ℝ, R (ω, v) = hf (c ω) v := by
  let K' : Ω × ℂ → Set ℂ := fun p => trk G c p.1
  have e1 : ∀ ω ∈ G, trk G c ω = (c ω).finiteTrace := fun ω hω => ite_eq_left hω
  have e2 : ∀ ω ∉ G, trk G c ω = ∅ := fun ω hω => ite_eq_right hω
  have h4 : ∀ n k ω, (ω ∈ G ∧ ¬ Disjoint (c ω).trace (pt '' InteractingSLE.Restart.dyadicSquare n k)) ↔
      (InteractingSLE.Restart.dyadicSquare n k ∩ trk G c ω).Nonempty := fun n k ω => by
    by_cases hω : ω ∈ G
    · rw [e1 ω hω, Set.not_disjoint_iff]
      constructor
      · rintro ⟨-, _, h, z, hz, rfl⟩; exact ⟨z, hz, h⟩
      · rintro ⟨z, hz, h⟩; exact ⟨hω, _, h, z, hz, rfl⟩
    · rw [e2 ω hω, inter_empty]; simp [hω]
  have h1 : InteractingSLE.Restart.IsDyadicHitMeasurable K' := fun n k => by
    have h2 := N15_3P.measurableSet_disjoint ((InteractingSLE.Restart.isCompact_dyadicSquare n k).image OnePoint.continuous_coe)
    have h3 : MeasurableSet {ω | (InteractingSLE.Restart.dyadicSquare n k ∩ trk G c ω).Nonempty} := by
      refine (hG.inter (h2.compl.preimage hc)).congr ?_
      ext ω
      exact h4 n k ω
    exact h3.preimage measurable_fst
  have h2 : ∀ p, IsCompact (K' p) := fun p => by
    show IsCompact (trk G c p.1)
    by_cases hω : p.1 ∈ G
    · obtain ⟨z, x, e, p', S⟩ := hS _ hω
      rw [e1 _ hω]; exact isCompact_slit S.trace_sub
    · rw [e2 _ hω]; exact isCompact_empty
  have h3 : ∀ p, IsPreconnected (K' p ∪ InteractingSLE.Restart.lowerHalf) := fun p => by
    show IsPreconnected (trk G c p.1 ∪ _)
    by_cases hω : p.1 ∈ G
    · rw [e1 _ hω]; exact (hS _ hω).lower
    · rw [e2 _ hω, empty_union]; exact InteractingSLE.isPreconnected_lowerHalf
  have hhull : ∀ p, IsHPHull (fillH (K' p)) := fun p => by
    show IsHPHull (fillH (trk G c p.1))
    by_cases hω : p.1 ∈ G
    · obtain ⟨z, x, e, p', S⟩ := hS _ hω
      rw [e1 _ hω, ← Kf_eq S.trace_sub]; exact S.hy.hull
    · rw [e2 _ hω, InteractingSLE.isHPHull_empty.fillH_eq]
      exact InteractingSLE.isHPHull_empty
  have hD := InteractingSLE.Theorem14.SB.Nc.measurableSet_mem_H_diff_fillH_rand h1 h2 (z := Prod.snd) measurable_snd
  have hm := InteractingSLE.Theorem14.SB.Nc.measurable_indicator_mapOut_rand h1 h2 h3 (z := Prod.snd) measurable_snd
  obtain ⟨Ψ, m1, m2⟩ := N4_6ChartInverse.exists_measurable_chart_inverse
    (U := fun ω => QuantumZipper.H \ fillH (K' (ω, 0)))
    (Φ := fun ω z => {p : Ω × ℂ | p.2 ∈ QuantumZipper.H \ fillH (K' p)}.indicator (fun p => mapOut (fillH (K' p)) p.2) (ω, z))
    hD hm fun ω z hz w hw e => by
      have e1 : (ω, z) ∈ {p : Ω × ℂ | p.2 ∈ QuantumZipper.H \ fillH (K' p)} := hz
      have e2 : (ω, w) ∈ {p : Ω × ℂ | p.2 ∈ QuantumZipper.H \ fillH (K' p)} := hw
      simp only [indicator_of_mem e1, indicator_of_mem e2] at e
      exact (InteractingSLE.ConformalImage.isMapOut_mapOut (hhull (ω, 0))).1.2.injOn hz hw e
  -- the inverse of the mapping-out function is the slit chart
  have hΨ : ∀ ω ∈ G, ∀ v ∈ H, Ψ ω v = hf (c ω) v := fun ω hω v hv => by
    obtain ⟨z, x, e, p', S⟩ := hS _ hω
    have e0 : fillH (K' (ω, 0)) = N29_4Fin.Kf (c ω).halfCut 1 := by
      show fillH (trk G c ω) = _
      rw [e1 _ hω, Kf_eq S.trace_sub]
    have hz' : hf (c ω) v ∈ QuantumZipper.H \ fillH (K' (ω, 0)) := by
      rw [e0]; exact (conf_at S.hy).2.mapsTo hv
    have h4 := m2 ω _ hz'
    have e3 : (ω, hf (c ω) v) ∈ {p : Ω × ℂ | p.2 ∈ QuantumZipper.H \ fillH (K' p)} := hz'
    simp only [indicator_of_mem e3] at h4
    rw [show fillH (K' (ω, hf (c ω) v)) = N29_4Fin.Kf (c ω).halfCut 1 from e0] at h4
    have h5 : mapOut (N29_4Fin.Kf (c ω).halfCut 1) (hf (c ω) v) = v := Gf_f S.hy hv
    rw [h5] at h4; exact h4
  -- limits at the real line
  let ζ : ℕ → ℝ → ℂ := fun n v => (v : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hζ : ∀ n v, ζ n v ∈ H := fun n v => by
    show 0 < (ζ n v).im
    simp only [ζ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    positivity
  have hζl : ∀ v, Tendsto (fun n => ζ n v) atTop (𝓝 (v : ℂ)) := fun v => by
    have h4 : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * Complex.I) atTop (𝓝 (((0:ℝ):ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const _
    have h5 := h4.const_add (v : ℂ)
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h5
    exact h5
  let R : Ω × ℝ → ℂ := fun p => if p.1 ∈ G then hf (c p.1) p.2 else (p.2 : ℂ)
  refine ⟨R, ?_, fun ω hω v => ite_eq_left hω⟩
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : Ω × ℝ) => if p.1 ∈ G then Ψ p.1 (ζ n p.2) else ζ n p.2)
    (fun n => ?_) (tendsto_pi_nhds.2 fun p => ?_)
  · have h5 : Measurable fun p : Ω × ℝ => ζ n p.2 := by simp only [ζ]; fun_prop
    exact Measurable.ite (hG.preimage measurable_fst) (m1.comp (measurable_fst.prodMk h5)) h5
  · by_cases hω : p.1 ∈ G
    · simp only [R, hω, ite_true]
      obtain ⟨z, x, e, p', S⟩ := hS _ hω
      have h5 : Tendsto (fun n => hf (c p.1) (ζ n p.2)) atTop (𝓝 (hf (c p.1) p.2)) :=
        (S.cont _ (ofReal_mem_Hc p.2)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hζl p.2, Eventually.of_forall fun n => H_sub (hζ n p.2)⟩)
      exact h5.congr fun n => (hΨ _ hω _ (hζ n p.2)).symm
    · simp only [R, hω, ite_false]; exact hζl p.2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
/-- **The corners are measurable.** -/
theorem exists_corners (hG : MeasurableSet G) {R : Ω × ℝ → ℂ} (hR : Measurable R) {x : Ω → ℝ} (hx : Measurable x)
    {e : Ω → Side → ℝ} (hS : ∀ ω ∈ G, ∃ z p, Slit (c ω) z (x ω) (e ω) p) (hRe : ∀ ω ∈ G, ∀ v : ℝ, R (ω, v) = hf (c ω) v) :
    ∃ l r : Ω → ℝ, Measurable l ∧ Measurable r ∧ ∀ ω ∈ G, l ω = e ω .left ∧ r ω = e ω .right := by
  have hq : ∀ q : ℚ, Measurable fun ω => R (ω, (q : ℝ)) := fun q => hR.comp (measurable_id.prodMk measurable_const)
  have him : ∀ q : ℚ, MeasurableSet {ω | (R (ω, (q : ℝ))).im = 0} := fun q =>
    measurableSet_eq_fun (Complex.measurable_im.comp (hq q)) measurable_const
  -- a rational point is beyond a corner exactly if its value is a real point beyond the landing point
  have hchar : ∀ ω ∈ G, ∀ v : ℝ, (v < e ω .left ↔ (R (ω, v)).im = 0 ∧ (R (ω, v)).re < x ω) ∧
      (e ω .right < v ↔ (R (ω, v)).im = 0 ∧ x ω < (R (ω, v)).re) := by
    intro ω hω v
    obtain ⟨z, p, S⟩ := hS ω hω
    rw [hRe ω hω v]
    have hin : v ∈ Icc (e ω .left) (e ω .right) → (hf (c ω) v).im = 0 → (hf (c ω) v).re = x ω := fun h h1 => by
      have h2 := S.inner_mem h
      rw [S.f_real] at h2
      rw [S.trace_real (w := hf (c ω) v) h2 h1]; simp
    have hout : v ∉ Icc (e ω .left) (e ω .right) → (hf (c ω) v).im = 0 := fun h => by rw [(S.out_real h).2]; simp
    have hlr : e ω .left < e ω .right := S.mid.1.trans S.mid.2
    constructor
    · constructor
      · intro h; exact ⟨hout fun h' => absurd h'.1 (not_le.2 h), S.re_out.1 h⟩
      · rintro ⟨h1, h2⟩
        by_contra hn
        by_cases h3 : v ≤ e ω .right
        · exact h2.ne (hin ⟨not_lt.1 hn, h3⟩ h1)
        · exact absurd (S.re_out.2 (not_le.1 h3)) (not_lt.2 h2.le)
    · constructor
      · intro h; exact ⟨hout fun h' => absurd h'.2 (not_le.2 h), S.re_out.2 h⟩
      · rintro ⟨h1, h2⟩
        by_contra hn
        by_cases h3 : e ω .left ≤ v
        · exact h2.ne' (hin ⟨h3, not_lt.1 hn⟩ h1)
        · exact absurd (S.re_out.1 (not_le.1 h3)) (not_lt.2 h2.le)
  refine ⟨fun ω => if ω ∈ G then e ω .left else 0, fun ω => if ω ∈ G then e ω .right else 0, ?_, ?_,
    fun ω hω => ⟨ite_eq_left hω, ite_eq_left hω⟩⟩
  · refine measurable_of_Ioi fun a => ?_
    have he : (fun ω => if ω ∈ G then e ω .left else 0) ⁻¹' Ioi a =
        (G ∩ ⋃ q : {q : ℚ // a < q}, {ω | (R (ω, (q.1 : ℝ))).im = 0} ∩ {ω | (R (ω, (q.1 : ℝ))).re < x ω}) ∪
          (Gᶜ ∩ {_ω | a < 0}) := by
      ext ω
      by_cases hω : ω ∈ G
      · simp only [mem_preimage, hω, ite_true, mem_Ioi, mem_union, mem_inter_iff, true_and, mem_compl_iff, not_true,
          false_and, or_false, mem_iUnion, mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
          exact ⟨⟨q, h1⟩, (hchar ω hω q).1.1 h2⟩
        · rintro ⟨⟨q, h1⟩, h2⟩
          exact lt_trans h1 ((hchar ω hω q).1.2 h2)
      · simp [hω]
    rw [he]
    refine (hG.inter (MeasurableSet.iUnion fun q => (him _).inter ?_)).union (hG.compl.inter (MeasurableSet.const _))
    exact measurableSet_lt (Complex.measurable_re.comp (hq _)) hx
  · refine measurable_of_Iio fun a => ?_
    have he : (fun ω => if ω ∈ G then e ω .right else 0) ⁻¹' Iio a =
        (G ∩ ⋃ q : {q : ℚ // (q:ℝ) < a}, {ω | (R (ω, (q.1 : ℝ))).im = 0} ∩ {ω | x ω < (R (ω, (q.1 : ℝ))).re}) ∪
          (Gᶜ ∩ {_ω | 0 < a}) := by
      ext ω
      by_cases hω : ω ∈ G
      · simp only [mem_preimage, hω, ite_true, mem_Iio, mem_union, mem_inter_iff, true_and, mem_compl_iff, not_true,
          false_and, or_false, mem_iUnion, mem_ofPred_eq]
        constructor
        · intro h
          obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
          exact ⟨⟨q, h2⟩, (hchar ω hω q).2.1 h1⟩
        · rintro ⟨⟨q, h1⟩, h2⟩
          exact lt_trans ((hchar ω hω q).2.2 h2) h1
      · simp [hω]
    rw [he]
    refine (hG.inter (MeasurableSet.iUnion fun q => (him _).inter ?_)).union (hG.compl.inter (MeasurableSet.const _))
    exact measurableSet_lt hx (Complex.measurable_re.comp (hq _))

omit [Nonempty Ω] in
/-- **The point over a fixed genuine point is measurable.** -/
theorem exists_old (hG : MeasurableSet G) {R : Ω × ℝ → ℂ} (hR : Measurable R) {l r : Ω → ℝ} (hl : Measurable l)
    (hr : Measurable r) (hi : ∀ ω ∈ G, ∀ v v' : ℝ, v ∉ Icc (l ω) (r ω) → v' ∉ Icc (l ω) (r ω) →
      (R (ω, v)).re = (R (ω, v')).re → v = v') (w : ℝ) :
    ∃ t : Ω → ℝ, Measurable t ∧ ∀ ω ∈ G, ∀ v ∉ Icc (l ω) (r ω), (R (ω, v)).re = w → v = t ω := by
  have h1 : MeasurableSet {p : Ω × ℝ | p.1 ∈ G ∧ p.2 ∉ Icc (l p.1) (r p.1) ∧ (R p).re = w} := by
    refine (hG.preimage measurable_fst).inter (MeasurableSet.inter (MeasurableSet.compl ?_) ?_)
    · exact (measurableSet_le (hl.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hr.comp measurable_fst))
    · exact measurableSet_eq_fun (Complex.measurable_re.comp hR) measurable_const
  obtain ⟨t, ht, h2⟩ := N7_3Fin.exists_of_graph h1 fun ω v v' hv hv' => hi ω hv.1 v v' hv.2.1 hv'.2.1 (hv.2.2.trans hv'.2.2.symm)
  exact ⟨t, ht, fun ω hω v hv hw => h2 ω v ⟨hω, hv, hw⟩⟩

end IGBlueprint.Lib.N62_7Fin
