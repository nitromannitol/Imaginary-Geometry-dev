import IGBlueprint.Lib.N79_1FedRchCor

/-!
# `ReachStep` of node 79.1 from three independent parts

`reachStep_of_parts : FieldStep → PockStep → OffStep → ReachStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1FedRch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N79_1Cov
open IGBlueprint.Lib.N62_6Fin.Qk (fla wor wor_flank mvf_shift law_mvf)

/-- The data near a point where they are constant off the changes. -/
theorem data_near {b : Steps} {x₀ w : ℝ} (h : ∀ᶠ y in 𝓝 x₀, y ∉ b.changes → b.value y = w) : ∀ᶠ y in 𝓝[≠] x₀, b.value y = w := by
  have h1 : ∀ᶠ y in 𝓝[≠] x₀, y ∉ b.changes := by
    have h2 : (((b.changes : Set ℝ) \ {x₀})ᶜ) ∈ 𝓝 x₀ :=
      (b.changes.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with y h3 h4 h5 using h3 ⟨h5, h4⟩
  filter_upwards [nhdsWithin_le_nhds h, h1] with y h2 h3 using h2 h3

theorem cornStep_of (hPk : PockStep) (hOff : OffStep) : CornStep := by
  intro k hk b hb
  have hk0 := hk.1
  have h41 : Local41 k := (N4_1Final.n4_1 k hk.1).1
  have Φ : ∀ v : {v : ℚ // (b.word k v 0).ready}, Fam k (b.word k v 0) := fun v => (nonempty_fam h41 v.2).some
  refine ⟨{G | ∀ v : {v : ℚ // (b.word k v 0).ready}, (Φ v).good (shiftField (v:ℚ) G)}, ae_all_iff.2 fun v => ?_, ?_⟩
  · have h1 := (Φ v).ae_good hk0 (N5_2.word_ordered b k v 0)
    rw [← (law_mvf hk hb ((v:ℚ):ℝ) 0).2] at h1
    filter_upwards [ae_of_ae_map (law_mvf hk hb ((v:ℚ):ℝ) 0).1 h1] with G hG
    rwa [mvf_zero] at hG
  intro Ψ α r x₀ w e hC hdata hw μ hμ hT hlaw
  obtain ⟨u, p, c, hp, hside, hpole, hch, harg, hbase⟩ := hPk Ψ α r x₀ e hC
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  -- the data near the exit
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (data_near hdata))
  obtain ⟨M₀, hM₀, hMz⟩ := atReal_exit hp (show p.exit = realPt (x₀ - u) from hpole) hδ
  set M := max M₀ 4 with hM
  have hM0 : 0 < M := hM₀.trans_le (le_max_left _ _)
  have hnear : ∀ x ∈ p.side.ray, M < |x| → ∀ᶠ y in 𝓝 (p.atReal x + u), b.value y = w := fun x hx hMx => by
    have h1 : p.atReal x + u ≠ x₀ := fun h => by
      have h2 := hbase x (hside ▸ hx)
      rw [h, sub_self] at h2
      have h3 : 0 < e.sign * 0 := h2
      rw [mul_zero] at h3; exact lt_irrefl _ h3
    have h2 : p.atReal x + u ∈ ball x₀ δ := by
      rw [mem_ball, Real.dist_eq, show p.atReal x + u - x₀ = p.atReal x - (x₀ - u) by ring]
      exact hMz x hx ((le_max_left _ _).trans_lt hMx)
    filter_upwards [isOpen_ball.mem_nhds h2, isOpen_ne.mem_nhds h1] with y h3 h4 using hball h3 h4
  have hw' : |w + 0 * chi k| < lam k := by simpa using hw
  have hne : w ≠ p.side.sign * lam k := by
    intro h; rw [h] at hw
    have hl0 : 0 < lam k := (abs_nonneg _).trans_lt hw
    have e : |p.side.sign * lam k| = lam k := by rw [abs_mul, abs_of_pos hl0]; cases p.side <;> simp [Side.sign]
    exact absurd hw (by rw [e]; exact lt_irrefl _)
  have hFl : FlankWord p.side.opp 1 (wor p.side k w) := by
    have := wor_flank (φ := 0) (c₀ := w) hp hk0 hw'
    simpa using this
  choose a ha0 han v hv using fun n : ℕ => exists_base hp u (max (n:ℝ) M)
  have hsn : ∀ n, |p.side.sign * a n| = a n := fun n => by rw [abs_mul, abs_of_pos (ha0 n)]; cases p.side <;> simp [Side.sign]
  have hsr : ∀ n, p.side.sign * a n ∈ p.side.ray := fun n => N62_6Fin.Qk.sign_mem p.side (ha0 n)
  have hvr : ∀ n, (b.word k (v n) 0).ready := fun n => by
    have h := hnear _ (hsr n) (by rw [hsn]; exact (le_max_right _ _).trans_lt (han n))
    rw [hv n, sub_add_cancel] at h
    exact ready_const hk0 hb hw' h
  have hconst : ∀ x ∈ p.side.ray, M < |x| → (pst hp (b.word k u 0) k).value x = w := fun x hx hMx => by
    have e : (pst hp (b.word k u 0) k).value x = (b.word k u 0).heights k (p.atReal x) := ite_eq_left hx
    rw [e, N79_1Cov.heights_const hk0 hb (N62_6Fin.Qk.atReal_ne hp hx) (hnear x hx hMx), zero_mul, add_zero]
  have hsm := measurable_shiftField u
  have hHm : Measurable (p.inPocket k) := ExtYu.measurable_inPocket hp k
  -- the law of the field of the pocket near the exit
  have hG : ∀ R, M < R → (μ.map (shiftField u)).map (fun h => restrictField (offW R) (p.inPocket k h)) ≪
      (fla p.side w (lam k)).law.map (restrictField (offW R)) := fun R hR => by
    have hR4 : 4 < R := (le_max_right _ _).trans_lt hR
    obtain ⟨j1, j2, j3⟩ := jou_conf e
    have hs2 : points (hCap 2) ⊆ halfDisk r := by rw [capPts]; exact fun z hz => ⟨hz.1, ball_subset_ball hC.two.le hz.2⟩
    have hsj : MapsTo (jou e) (points (offW R)) (points (hCap 2)) := fun z hz => by
      rw [capPts]; exact ⟨(j3 (offW_le R hz)).1, ball_subset_ball one_le_two (j3 (offW_le R hz)).2⟩
    have m1 : Measurable (coordField (U := hWin) (hCap 2) Ψ α (chi k)) :=
      N25_6.measurable_pullAdd_window (hC.diff.mono hs2) (hC.inj.mono (hs2.trans subset_closure)) (fun z hz => hC.up (hs2 hz))
        (continuousOn_const.mul (hC.lift.1.mono hs2))
    have m2 : Measurable (coordField (U := hCap 2) (offW R) (jou e) (joa e) (chi k)) :=
      N25_6.measurable_pullAdd_window (j1.mono (offW_le R)) (j2.mono (offW_le R)) hsj (continuousOn_const.mul ((joa_cont e).mono (offW_le R)))
    have m3 : Measurable (fun h => restrictField (offW R) (p.inPocket k h)) := (N2_3R.measurable_restrictField (offW_le R)).comp hHm
    rw [Measure.map_map m3 hsm, show (fun h => restrictField (offW R) (p.inPocket k h)) ∘ shiftField u =
      coordField (offW R) (jou e) (joa e) (chi k) ∘ coordField (hCap 2) Ψ α (chi k) from funext fun G => pocket_read hC hp hch harg R G,
      ← Measure.map_map m2 m1, hside]
    exact (hlaw.map m2).trans (hOff k hk e w hw R hR4)
  have hgood : ∀ n, ∀ᵐ h ∂μ.map (shiftField u), (Φ ⟨v n, hvr n⟩).good (shiftField (v n - u) h) := fun n => by
    refine N79_1Angle.ae_map_of_ae hsm ?_
    filter_upwards [hT] with G hG
    have h1 := hG ⟨v n, hvr n⟩
    have h2 := mvf_shift k u (v n) 0 G
    rw [mvf_zero, mvf_zero] at h2
    rw [← h2]; exact h1
  have key := corner_kernel (μ := μ.map (shiftField u)) hp hk h41 hb hM0 hne hFl hconst ha0
    (tendsto_atTop_mono (fun n => ((le_max_left _ _).trans_lt (han n)).le) tendsto_natCast_atTop_atTop) hv hvr (fun n => Φ ⟨v n, hvr n⟩) hHm.aemeasurable hG hgood
  filter_upwards [ae_of_ae_map hsm.aemeasurable key, hT] with G g1 g2 ε hε
  obtain ⟨ε', hε', -, hnr⟩ := corn_near hC hε
  obtain ⟨n, hn⟩ := g1 (max 4 ((min ε ε')⁻¹ + 3))
  have hmin : 0 < min ε ε' := lt_min hε hε'
  have hline : b.line k (v n) 0 G = (graphPath k (b.word k (v n) 0) (shiftField (v n - u) (shiftField u G))).map (translate (v n : ℝ)) := by
    have h2 := mvf_shift k u (v n) 0 G
    rw [mvf_zero k u G] at h2
    rw [N62_6Fin.line_chd, ← h2]; rfl
  refine ⟨v n, ?_, ?_, hvr n, ?_⟩
  · have := hbase _ (hside ▸ hsr n)
    rwa [← hside, hv n, sub_add_cancel] at this
  · -- the start is near the corner
    obtain ⟨s, hs, -, h2⟩ := hn
    obtain ⟨ζ, h3, h4, h5⟩ := h2 0 ⟨le_rfl, hs.1⟩
    have h0 : (graphPath k (b.word k (v n) 0) (shiftField (v n - u) (shiftField u G))).run 0 = pt 0 := by
      have h6 := mvf_shift k u (v n) 0 G
      rw [mvf_zero, mvf_zero] at h6
      rw [← h6]; exact (g2 ⟨v n, hvr n⟩).1
    have hζ : 0 ≤ ζ.im := N9_4.pt_mem_closure_half.1 h3
    rw [h0, hch ζ hζ] at h5
    have h7 : (0:ℂ) + ((((v n : ℚ) : ℝ) - u : ℝ) : ℂ) = Ψ (jou e ζ) - u := OnePoint.coe_injective h5
    have h8 : ((((v n : ℚ) : ℝ)) : ℂ) = Ψ (jou e ζ) := by push_cast at h7 ⊢; linear_combination h7
    have h9 : ‖jou e ζ‖ < ε' := by
      have := jou_small (e := e) hζ (inv_pos.2 hmin) ((le_max_right _ _).trans_lt h4)
      rw [inv_inv] at this
      exact this.trans_le (min_le_right _ _)
    have h10 := (hnr (jou e ζ) (by rw [half_cap hε']; exact ⟨h9.le, (jou_spec hζ).1.2⟩)).1
    rwa [← h8, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h10
  · rw [hline]
    obtain ⟨s, hs, h1, h2⟩ := gets_of_rch hp hside hch hmin (le_max_left _ _) (le_max_right _ _) hn
    have hεε := min_le_left ε ε'
    refine ⟨s, hs, h1.imp fun a ha => ⟨ha.1, ha.2.1.trans_le hεε, ha.2.2⟩, fun σ hσ => ?_⟩
    obtain ⟨ζ, h3, h4⟩ := h2 σ hσ
    exact ⟨ζ, closure_mono (show halfDisk (min ε ε') ⊆ halfDisk ε from fun z hz => ⟨hz.1, ball_subset_ball hεε hz.2⟩) h3, h4⟩

/-- **`ReachStep` from three independent parts.** -/
theorem reachStep_of_parts (h1 : FieldStep) (h2 : PockStep) (h3 : OffStep) : IGBlueprint.Lib.N79_1Fed.ReachStep := reachStep_of h1 (cornStep_of h2 h3)

end IGBlueprint.Lib.N79_1FedRch
