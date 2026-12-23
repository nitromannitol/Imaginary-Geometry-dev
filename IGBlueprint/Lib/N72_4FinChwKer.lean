import IGBlueprint.Lib.N72_4FinChwScl

/-!
# Node 72.4, part 3 (the chord world): the kernel at the exit of a pocket

`exit_kernel`: under a law of the field for which the fields in the pockets of `c` are the Gaussian fields of node 4.5, for a left pocket `p` with `p.last < 1` and exit `y₀ < -m`,
a neighbourhood `F` of `y₀`, `δ < 1` and a coset `ζ + ℚ`, some `ξ = ζ + r` on the base, near `y₀`, has the property that the line from `ξ` meets `c` for the first time off the real
line, and stays in `F` until then, with probability above `δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N62_6Fin.Qk (fla wor Bnd exists_sca wor_flank)

variable {k m h : ℝ} {p : Pocket} {c : Curve}

/-- **The estimate for one pocket.** -/
theorem exit_kernel (hk : flowing k) (h41 : Local41 k) (hm : 0 ≤ m) (h1 : -2 < h) (h2 : h < 0) (hp : p.ofChord c) (hs : p.side = .left) (hl : p.last < 1)
    {y₀ : ℝ} (he : c.run p.last = realPt y₀) (hy : y₀ < -m) (harc : ∀ q : Pocket, q.ofChord c → q.side = .left → q.last < 1 → (q.arc c).openTrace ⊆ half) {μ : Measure HField} [IsProbabilityMeasure μ]
    (hP : PocketFields k (fwc k m h) c μ) (ζ : ℝ) (Φ : ∀ r : ℚ, ζ + r < -m → Fam k (lin k m h (ζ + r)))
    (hgood : ∀ (r : ℚ) (hr : ζ + r < -m), ∀ᵐ g ∂μ, (Φ r hr).good (shiftField (ζ + r) g)) {F : Set Sph} (hF : F ∈ 𝓝 (realPt y₀)) {δ : ℝ≥0∞} (hδ : δ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℚ, realPt (ζ + r) ∈ p.base ∧ ζ + r < -m ∧ ζ + r < y₀ + ε ∧
      δ < μ {g | Nic (ζ + r) F c (graphPath k (lin k m h (ζ + r)) (shiftField (ζ + r) g))} := by
  have hk0 := hk.1
  have hfl : FlankWord .right 1 (wor .left k (fh k h)) := by
    have h3 := wor_flank (c₀ := fh k h) (φ := 0) hp hk0 (by simpa using fh_lt hk0 h1 h2)
    rwa [hs, zero_mul, add_zero] at h3
  obtain ⟨η₀, hη₀, hfar⟩ := far_prob hk hfl hδ
  obtain ⟨hF', R₁, hR₁, hF1⟩ := chart_far hp (he.symm ▸ hF)
  obtain ⟨a₀, ha₀, m1, m2, hex⟩ := exists_exit hp hs he hy ζ hε
  -- a base point far out
  obtain ⟨a, ha, haa, r, hr, hrε⟩ := hex (max (a₀ + 2 * (a₀ + 1) / η₀) (a₀ + 2 * R₁ / η₀))
  set b := a - a₀ with hb
  have hb0 : 0 < b := by linarith
  have hb1 : 2 * (a₀ + 1) / η₀ < b := by linarith [le_max_left (a₀ + 2 * (a₀ + 1) / η₀) (a₀ + 2 * R₁ / η₀)]
  have hb2 : 2 * R₁ / η₀ < b := by linarith [le_max_right (a₀ + 2 * (a₀ + 1) / η₀) (a₀ + 2 * R₁ / η₀)]
  rw [div_lt_iff₀ hη₀] at hb1 hb2
  set η := a₀ / b with hη
  have hη0 : 0 ≤ η := by positivity
  have hbη : b * η = a₀ := by rw [hη]; field_simp
  have hη1 : η < η₀ / 2 := by rw [hη, div_lt_iff₀ hb0]; linarith
  have hξm : ζ + r < -m := hr ▸ m1 (-a) (by linarith)
  obtain ⟨q, hq, hqs, hql, hqc⟩ := exists_sca hp hb0
  have hqs' : q.side = .left := hqs.trans hs
  have hsc : ∀ {x : ℝ}, x < 0 → q.atReal x = p.atReal (b * x) := fun hx => sca_real hp hs hb0 hqc hq hqs' hx
  have hq1 : q.last < 1 := hql ▸ hl
  have hy' : q.atReal (q.side.sign * (1 + η)) = (ζ + r) - 0 := by
    rw [hqs']
    show q.atReal (-1 * (1 + η)) = _
    rw [hsc (by linarith), sub_zero, ← hr]
    congr 1
    have : b * (-1 * (1 + η)) = -(b + b * η) := by ring
    rw [this, hbη, hb]; ring
  have hcum : ∀ s : Side, ∀ {x : ℝ}, 0 ≤ x → (pword hq (fwc k m h) k (1 + η)).cum s x = (wor .left k (fh k h)).cum s x := fun s x hx => by
    refine pw_cum' hk0 hm hq hqs' hη0 (fun x hx => ?_) (fun x hx hx0 => ?_) s hx
    · rw [hsc (by linarith)]
      refine m1 _ ?_
      have := mul_lt_mul_of_pos_left hx hb0
      linarith
    · rw [hsc hx0]
      refine m2 _ ?_ (mul_neg_of_pos_of_neg hb0 hx0)
      have := mul_lt_mul_of_pos_left hx hb0
      linarith
  have hwo : (pword hq (fwc k m h) k (1 + η)).ordered := N5_2.word_ordered _ _ _ _
  have hwr : (pword hq (fwc k m h) k (1 + η)).ready := ready_of_cum hwo fun s => by
    rw [hcum s le_rfl]
    cases s
    · exact hfl.opp 0 le_rfl
    · exact hfl.near 0 le_rfl one_pos
  have hch : chordal k (pword hq (fwc k m h) k (1 + η)) = chordal k (wor .left k (fh k h)) :=
    N14_1.chordal_eq_of_cum hk0 hwo hfl.ready.1 fun s x hx => hcum s hx
  have hbase : realPt (ζ + r) ∈ p.base := by rw [← hr]; exact base_atReal hp (neg_ray hs (by linarith))
  refine ⟨r, hbase, hξm, hrε, hfar.trans_le ?_⟩
  have hel : q.eligible (fwc k m h) c := ⟨hq, Or.inl hq1⟩
  obtain ⟨hme, hlaw⟩ := pocket_law hq hk0 (fwc k m h) (1 + η) (hP.1 q hel)
  have hfol := N6_3Fin.follow_kernel (b := N7_1H.stepsOf k (cw m h)) (u := 0) (v := ζ + r) (θ := 0) hq hk0 h41 (N7_1H.stepsOf_valid _ _)
    (show 0 < 1 + η by linarith) hy' (lin_ready hk0 hm h1 h2 hξm) hwr (Φ r hξm) (hP.1 q hel) (by
      filter_upwards [hgood r hξm] with g hg
      rw [sub_zero]; exact hg)
  have hHm : Measurable fun g => shiftField (q.side.sign * (1 + η)) (q.inPocket k g) := (measurable_shiftField _).comp hme
  have hg := N15_6.hasLawOn_graphPath hk0 hwo
  have hGm := (N15_6.fieldGraph_graphPath hk0 hwo).1
  rw [← hch, ← hg.2, Measure.map_apply hGm (far_meas _ _), ← hlaw, Measure.map_apply hHm (hGm (far_meas _ _))]
  refine measure_mono_ae ?_
  filter_upwards [hfol] with g ⟨a1, a2, a3⟩ a4
  rw [sub_zero] at a3
  have hos : q.side.opp = .right := by rw [hqs']; rfl
  refine exit_det (R := η₀ / 2) (η := η₀) (ρ := 1 + η) hq (by linarith) (by linarith) a1 a2 (by rw [hos]; exact a4) a3 (by linarith) (fun z hz hzR => ?_) ?_ (harc q hq hqs' hq1)
  · rw [hqc _ hz, PocketExist.dilation_pt]
    refine hF1 _ ?_ ?_
    · have := PocketExist.mapsTo_dil_closure hb0 hz
      rwa [PocketExist.dilation_pt] at this
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
      have := mul_le_mul_of_nonneg_left hzR hb0.le
      linarith
  · have hpc : pole ∈ closure half := N5_2Fin.ray_closure_half .right (N5_2Fin.pole_closure .right)
    rw [hqc _ hpc]; exact hF'

end IGBlueprint.Lib.N72_4Fin.Mg
