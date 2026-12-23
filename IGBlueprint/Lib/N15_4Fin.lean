import IGBlueprint.Lib.N15_4FinRoot
import IGBlueprint.Lib.N15_4FinLine

/-!
# Node 15.4 from node 4.1

`n15_4_of` is conditional: its only hypothesis is the frozen statement of node 4.1, written out in
full. Its conclusion is the frozen statement of node 15.4. Only the first clause of 4.1 (the
comparison of two launches in one nest) is used, at the parameter `k` of 15.4; node 5.4 is used in
its proved form `N5_4Fin.n5_4`.

Read the boundary data from `x`, so that the chord of `w` starts at `-x`. The chord from the new
origin (the holder) lands in `E - x` inside the closed disk of radius `r`, after which it does not
return to `[-x, 0]`, with positive probability (`holder_pos`). On this event it has a pocket over
`-x` whose opening is before the landing, and the chord from `-x` meets the holder just after the
opening through a thin corridor and follows it to the landing (`low_of_holder`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Fin

/-- The low visit of the moved chord is a low visit of the chord. -/
theorem hitsWithin_of_low {E : Set ℝ} {H₀ x : ℝ} {d : Curve}
    (h : LowHit ((fun e => e - x) '' E) H₀ (d.map (translate ((-x : ℝ) : ℂ)))) :
    hitsWithin E {z | z.im < H₀} d := by
  obtain ⟨t, ht, ⟨_, ⟨e, he, rfl⟩, hte⟩, hlow⟩ := h
  have hc : ContinuousOn (translate ((-x : ℝ) : ℂ) ∘ d.run) unitInterval :=
    (N5_2.continuous_translate _).comp_continuousOn (N5_2Fin.continuousOn_run d)
  obtain ⟨s, hs, hse, hsu⟩ := (fol_run hc).2 t ht
  have key : ∀ (q : Sph) (z : ℂ), translate ((-x : ℝ) : ℂ) q = pt z → q = pt (z + x) := by
    intro q z hq
    induction q using OnePoint.rec with
    | infty => exact absurd hq.symm (OnePoint.coe_ne_infty z)
    | coe z' =>
      have h1 : z' + ((-x : ℝ) : ℂ) = z := OnePoint.coe_injective hq
      show pt z' = _
      rw [← h1, Complex.ofReal_neg, neg_add_cancel_right]
  refine ⟨s, hs, ⟨e, he, ?_⟩, ?_⟩
  · rw [key (d.run s) ((e - x : ℝ) : ℂ) (hse.trans hte.symm)]
    show pt (e : ℂ) = _
    congr 1
    push_cast
    ring
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u', hu', hue⟩ := hsu u hu
    obtain ⟨z, hz, hze⟩ := hlow u' hu'
    refine ⟨z + x, ?_, (key (d.run u) z (hue.trans hze.symm)).symm⟩
    show (z + (x : ℂ)).im < H₀
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz

/-- **Node 15.4 from node 4.1.** -/
theorem n15_4_of
    (h41 : ∀ (q : ℝ) (hq : 0 < q),
      (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
        Equivalent (A.experiment N q) (B.experiment N q) ∧
        ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
      (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
        w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m))
    (k b x r : ℝ) (hk : flowing k) (hw : 0 < x) (hr : 0 < r)
    (w : Word) (hlegal : w.legal) (hb : b ∈ Ioo 0 (2 * lam k))
    (hd : Disjoint (Icc (x - r) (x + r)) (insert 0 w.marks))
    (hh : ∀ y ∈ Icc (x - r) (x + r), w.heights k y = b - lam k)
    (E : Set ℝ) (he : IsCompact E) (hs : E ⊆ Ioo x (x + r))
    (hit : 0 < inChart (translate x) (adjLaw k (-b / lam k) (b / lam k - 2))
      {c | hitsWithin E (Metric.closedBall (x : ℂ) r) c}) :
    ∀ H₀ : ℝ, r < H₀ → 0 < chordal k w {c | hitsWithin E {z | z.im < H₀} c} := by
  intro H₀ hH
  have hk0 := hk.1
  have hlam := N4_3.lam_pos hk0
  have hxr : r < x := by
    by_contra hn
    exact disjoint_left.1 hd ⟨by linarith [not_lt.1 hn], by linarith⟩ (mem_insert 0 w.marks)
  have hbv := moved_valid k w x
  -- a slightly larger interval with constant data
  have hmark : ∀ y ∈ Icc (x - r) (x + r), y ∉ (N7_1H.stepsOf k w).changes := fun y hy h =>
    disjoint_left.1 hd hy (mem_insert_of_mem _ (by
      rw [← N7_1H.coe_marksF]; exact Finset.mem_coe.2 h))
  have hev : ∀ y ∈ Icc (x - r) (x + r), ∀ᶠ z in 𝓝 y, w.heights k z = b - lam k := fun y hy =>
    (N7_1H.stepsOf_valid k w y (hmark y hy)).mono fun z hz =>
      (show w.heights k z = w.heights k y from hz).trans (hh y hy)
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 (hev (x - r) ⟨le_rfl, by linarith⟩)
  obtain ⟨ε₂, hε₂, h2⟩ := Metric.eventually_nhds_iff.1 (hev (x + r) ⟨by linarith, le_rfl⟩)
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε < ε₁ ∧ ε < ε₂ :=
    ⟨min ε₁ ε₂ / 2, by positivity, by linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂],
      by linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂]⟩
  have hc : ∀ y, |y| ≤ r + ε → (moved k w x).value y = b - lam k := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    show w.heights k (y + x) = _
    rcases lt_or_ge (y + x) (x - r) with h | h
    · refine h1 (y := y + x) ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · rcases le_or_gt (y + x) (x + r) with h' | h'
      · exact hh _ ⟨h, h'⟩
      · refine h2 (y := y + x) ?_
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
  -- the far data
  obtain ⟨M, hM⟩ := exists_within w
  have hML : ∀ y, y < -(M + x) → (moved k w x).value y = -lam k * (1 + w.total .left) := by
    intro y hy
    show w.heights k (y + x) = _
    rw [heights_left hlegal.1 hM k (by linarith)]
    ring
  have hMR : ∀ y, M + x < y → (moved k w x).value y = lam k * (1 + w.total .right) := by
    intro y hy
    exact heights_right hlegal.1 hM k (by linarith)
  have hJr : (fun e => e - x) '' E ⊆ Ioo 0 r := by
    rintro _ ⟨e, h, rfl⟩
    exact ⟨by linarith [(hs h).1], by linarith [(hs h).2]⟩
  -- the holder
  have hpos := holder_pos hk hbv hb hr (show r < r + ε by linarith) hc
    (N6_3.total_gt hlegal .left) (N6_3.total_gt hlegal .right) hML hMR
    (he.image (continuous_id.sub continuous_const)) hJr x (land_of_hit hit)
  have hq0 : 0 < b / lam k := div_pos hb.1 hlam
  have hq2 : b / lam k < 2 := by rw [div_lt_iff₀ hlam]; exact hb.2
  have e1 : lam k * (b / lam k) = b := by field_simp
  have hr0 : ((moved k w x).word k 0 0).ready := by
    refine N5_2Fin.ready_of_cum (word_ordered _ _ _ _) fun s => ?_
    cases s
    · rw [cum_left_of hk0 hbv le_rfl (c := -(b / lam k)) (by
        rw [neg_zero]
        filter_upwards [Ioo_mem_nhdsLT (show -r < 0 by linarith)] with z hz
        rw [hc z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
        linear_combination -e1)]
      linarith
    · rw [cum_right_of hk0 hbv le_rfl (c := b / lam k - 2) (by
        filter_upwards [Ioo_mem_nhdsGT hr] with z hz
        rw [hc z (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
        linear_combination -e1)]
      linarith
  -- the line from the root of `w`
  have hfin := low_of_holder hk hbv (h41 k hk0).1 hw (moved_legal hk0 x hlegal) hr0
    (hr.trans hH) (F := Metric.closedBall 0 r) (fun z hz => by
      have h1 := (le_abs_self z.im).trans (Complex.abs_im_le_norm z)
      linarith [mem_closedBall_zero_iff.1 hz]) (fun h => by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hw] at h
      linarith) hpos
  rw [moved_chordal hk0 x hlegal.1] at hfin
  exact hfin.trans_le (measure_mono fun d hd => hitsWithin_of_low hd)

end IGBlueprint.Lib.N15_4Fin
