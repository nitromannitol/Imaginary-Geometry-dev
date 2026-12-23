import IGBlueprint.Lib.N59_2FinChain
import IGBlueprint.Lib.N59_2FinCalib

/-!
# Node 59.2: at an interior joint the physical reading is the reading through the cover

`joined_read`: if `A.joinedWord B Y u` and `B` has a true reading, then `A` has the same cover reading.
The two hydrodynamic charts and the cover are matched by `exists_transfer` on the domain of
`exists_domain`, with a large positive reference point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin

variable {A B Y : Curve} {u : ℂ}

/-- A curve of the closed half-plane that starts on its boundary starts at a real point. -/
theorem start_real (hB : B.trace ⊆ closure half \ {pole}) (h : B.start ∈ frontier half) :
    (value B.start).im = 0 := by
  have h2 : pt (value B.start) = B.start :=
    pt_value fun h => pole_notMem hB (h ▸ run_mem B le_rfl zero_le_one)
  refine le_antisymm ?_ (closure_half_im (by rw [h2]; exact h.1))
  by_contra h3
  have h4 : B.start ∈ half := by rw [← h2]; exact mem_half.2 (not_le.1 h3)
  refine h.2 (mem_interior_iff_mem_nhds.2 ?_)
  exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_uh).mem_nhds h4

/-- **The charts of `A` and `B` are matched by the cover.** -/
theorem joined_matched (hu : u ∈ H) (hj : A.joinedWord B Y u) (hB : B.freshChart B.driver) :
    A.freshChart A.driver ∧
      Matched A.driver B.driver (hf A) (hf B) A.hydroArg B.hydroArg (cv u) coverArgument := by
  have hA := hj.1.2.2.1
  have hA0 := start_im hj.1.2.1
  have hBe := hB.1
  have hB0 := start_real hBe.1 hj.2.2.1
  have hR := Rest.of hu hj hBe.1
  have hAf : A.freshChart A.driver := Classical.epsilon_spec (freshChart_of hA hA0 (hR.closureA hA.2.1))
  refine ⟨hAf, ?_⟩
  have cA := chart_of_curve hA.1 hA0 hAf
  have cB := chart_of_curve hBe.1 hB0 hB
  obtain ⟨⟨O, hO, hOB⟩, hinc⟩ := incoming hu hj.1.1 hj.1.2.1 hj.1.2.2.2 hBe.2.2.1 hj.2.1
  obtain ⟨K, hKo, hKc, hKA, hKB, hKi, ⟨δ, hδ, hδK⟩, R, hRK⟩ := exists_domain hu hA hA0 hBe hB0 hR hinc
  set a := value A.finish with ha
  have ha0 : 0 < a.im := tip_mem hA
  have hap : pt a = A.finish := pt_value fun h => pole_notMem hA.1 (h ▸ run_mem A zero_le_one le_rfl)
  have hbp : pt (value B.finish) = B.finish :=
    pt_value fun h => pole_notMem hBe.1 (h ▸ run_mem B zero_le_one le_rfl)
  have hab : cv u a = value B.finish := by
    refine pt_inj ?_
    rw [← cv_pt hu ha0, hap, hR.tip, hbp]
  set U : Set ℂ := {z | z ∈ H ∧ hf A z ∈ K} with hU
  have hUo : IsOpen U := cA.diff.continuousOn.isOpen_inter_preimage isOpen_uh hKo
  have hUc : IsPreconnected U := by
    have : U = A.halfCut.g 1 '' K := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨_, h2, cA.left z h1⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨cA.gmaps (hKA hw), ?_⟩
        rw [cA.right w (hKA hw)]; exact hw
    rw [this]
    exact hKc.image _ (cA.gdiff.continuousOn.mono hKA)
  -- near the driver of `A`
  obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ z ∈ ball (A.driver : ℂ) r ∩ Hc,
      hf A z ∈ ball a δ ∧ hf A z ∈ H ∧ pt (hf A z) ∈ O := by
    have e0 : hf A A.driver = a := cA.tip
    have e1 : ∀ᶠ w in 𝓝 a, w ∈ ball a δ := ball_mem_nhds _ hδ
    have e2 : ∀ᶠ w in 𝓝 a, w ∈ H := isOpen_uh.mem_nhds ha0
    have e3 : ∀ᶠ w in 𝓝 a, pt w ∈ O := OnePoint.continuous_coe.continuousAt.eventually (by
      show O ∈ 𝓝 (pt a)
      rw [hap]; exact hO)
    have h2 := (cA.cont A.driver (ofReal_mem_Hc _)).eventually
      (by rw [e0]; exact e1.and (e2.and e3))
    obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    exact ⟨r, hr, fun z hz => h3 hz⟩
  -- far to the right
  obtain ⟨MB, hMB⟩ := cB.bdd'
  obtain ⟨RB, hRB⟩ := (big_ext hBe.1).untouched
  have f1 : ∀ᶠ x : ℝ in atTop, RB ≤ ‖cv u x‖ :=
    (tendsto_norm_cocompact_atTop.comp ((tendsto_cv hu).comp tendsto_ofReal)).eventually (eventually_ge_atTop RB)
  have f2 : ∀ᶠ x : ℝ in atTop, B.driver + MB < (cv u x).re :=
    (tendsto_cv_real hu).eventually (eventually_gt_atTop _)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (f1.and f2)
  obtain ⟨N₁, hN₁⟩ := cA.far (big_ext hA.1) (σ := 1) (by simp) (max M₀ (max 1 (R + 1)))
  set q : ℝ := max N₁ A.driver + 1 with hq
  have hqN : N₁ < q - 1 / 2 := by have := le_max_left N₁ A.driver; linarith
  have hqA : A.driver < q := by have := le_max_right N₁ A.driver; linarith
  have hfr : ∀ y : ℝ, N₁ < y → hf A y = ((hf A y).re : ℝ) ∧ M₀ < (hf A y).re ∧ 1 < (hf A y).re ∧
      R + 1 < (hf A y).re ∧ ∃ r > 0, ball (hf A y) r ∩ H ⊆ ext A := by
    intro y hy
    obtain ⟨g1, g2, g3⟩ := hN₁ y (by rwa [one_mul])
    rw [one_mul] at g2
    exact ⟨Complex.ext (by simp) (by simp [g1]), (le_max_left _ _).trans_lt g2,
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt g2,
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt g2, g3⟩
  have hreal : ∀ y : ℝ, N₁ < y → (cv u (hf A y)).im = 0 := by
    intro y hy
    obtain ⟨g1, -, g3, -⟩ := hfr y hy
    rw [g1]
    exact cv_real hu (by linarith) (ec_real_ne_one g3)
  obtain ⟨g1, g2, g3, g4, g5⟩ := hfr q (by linarith)
  -- near `q`
  obtain ⟨s, hs, hs1, h2⟩ : ∃ s > 0, s ≤ 1 / 2 ∧ ∀ z ∈ ball (q : ℂ) s ∩ Hc,
      R ≤ ‖hf A z‖ ∧ hf A z ≠ 0 ∧ ec (hf A z) ≠ 1 := by
    have hq0 : hf A q ≠ 0 := by rw [g1]; exact Complex.ofReal_ne_zero.2 (by linarith)
    have hq1 : ec (hf A q) ≠ 1 := by rw [g1]; exact ec_real_ne_one g3
    have e1 : ∀ᶠ w in 𝓝 (hf A q), R < ‖w‖ := continuous_norm.continuousAt.eventually (by
      refine isOpen_Ioi.mem_nhds ?_
      show R < ‖hf A q‖
      rw [g1, Complex.norm_real]; exact lt_of_lt_of_le (by linarith) (le_abs_self _))
    have e2 : ∀ᶠ w in 𝓝 (hf A q), w ≠ 0 := isOpen_ne.mem_nhds hq0
    have e3 : ∀ᶠ w in 𝓝 (hf A q), ec w ≠ 1 := (hasDerivAt_ec hq0).continuousAt.eventually_ne hq1
    have h3 := (cA.cont q (ofReal_mem_Hc _)).eventually (e1.and (e2.and e3))
    obtain ⟨s, hs, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
    refine ⟨min s (1 / 2), lt_min hs (by norm_num), min_le_right _ _, fun z hz => ?_⟩
    have h5 := h4 ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
    exact ⟨le_of_lt h5.1, h5.2⟩
  refine exists_transfer (U := U) (r := r) (s := s) (q := q) cA cB (lift_cover hu) hUo hUc (fun z hz => hz.1)
    (fun z hz => hKB hz.2) (fun z hz z' hz' e => cA.injOn hz.1 hz'.1 (hKi hz.2 hz'.2 e)) hr ?_ ?_ hab ?_ hs ?_
    ?_ ?_ ?_ ?_ (hreal q (by linarith)) ?_ ?_
  · -- `ball ∩ H ⊆ U` at the driver
    exact fun z hz => ⟨hz.2, hδK ⟨(h1 z ⟨hz.1, H_sub hz.2⟩).1, (ext_sub hA.1 (cA.maps hz.2)).2⟩⟩
  · exact fun z hz => ContinuousAt.comp_continuousWithinAt (g := cv u) (cv_cont hu (h1 z hz).2.1)
      ((cA.cont z hz.2).mono inter_subset_right)
  · -- boundary points near the driver
    intro y hy h3
    obtain ⟨b1, b2, b3⟩ := h1 y ⟨hy, ofReal_mem_Hc y⟩
    have h4 : hf A y ∈ A.finiteTrace := by
      by_contra h5
      exact cA.real_notMem y (hKA (hδK ⟨b1, h5⟩))
    have h5 := hOB _ b3 h4
    rw [cv_pt hu b2] at h5
    exact (ext_sub hBe.1 h3).2 h5
  · exact fun z hz => ⟨hz.2, hRK _ (cA.sub (cA.maps hz.2)) (h2 z ⟨hz.1, H_sub hz.2⟩).1⟩
  · exact fun z hz => ContinuousAt.comp_continuousWithinAt (g := cv u)
      (hasDerivAt_cv hu (h2 z hz).2.1 (h2 z hz).2.2).continuousAt ((cA.cont z hz.2).mono inter_subset_right)
  · intro y hy h3
    have h4 : N₁ < y := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hy
      linarith [hy.1]
    have h5 : 0 < (cv u (hf A y)).im := cB.sub h3
    rw [hreal y h4] at h5
    exact lt_irrefl _ h5
  · exact cA.flat q (by rw [g1]; simp) g5
  · have h3 := cA.tendsto_real q
    have h4 := tendsto_coverArgument g3
    rw [← g1] at h4
    exact h4.comp h3
  · refine hRB _ ?_
    rw [g1]; exact (hM₀ _ (le_of_lt g2)).1
  · intro y hy
    refine mul_pos (by linarith) ?_
    have h3 := hMB y (ofReal_mem_Hc y)
    have h4 := (Complex.abs_re_le_norm _).trans h3
    rw [Complex.sub_re, Complex.ofReal_re, hy] at h4
    have h5 := (hM₀ _ (le_of_lt g2)).2
    rw [← g1] at h5
    linarith [le_abs_self ((cv u (hf A q)).re - y)]

/-- **59.2, part 2.** -/
theorem joined_read (hu : u ∈ H) (hj : A.joinedWord B Y u) {k : ℝ} {h : HField} {b : Side → ℝ}
    (hB : B.trueRead k h b) : A.coverRead k u h b := by
  have hB1 : B.freshChart B.driver := hB.1
  have hA := hj.1.2.2.1
  have hA0 := start_im hj.1.2.1
  obtain ⟨hAf, hM⟩ := joined_matched hu hj hB1
  have cA := chart_of_curve hA.1 hA0 hAf
  have hB0 := start_real hB1.1.1 hj.2.2.1
  obtain ⟨-, ε, hε, h1⟩ := (readsAtTip_iff hB1.1.1 hB0).1 hB
  refine (readsAtTip_iff hA.1 hA0).2 ⟨hAf, ?_⟩
  obtain ⟨ε', hε', h2⟩ := transfer_read hM (cA.maps.mono_right cA.sub) (PA := localCoord (coverOut u))
    (PB := localCoord id) (αA := coverArgument) (αB := 0) 0 (fun z _ => rfl) (fun z _ => by simp) hε h1
  refine ⟨ε', hε', ?_⟩
  have h3 : (fun s => b s - chi k * ((0 : ℤ) * (2 * π))) = b := by funext s; simp
  rw [h3] at h2
  exact h2

end IGBlueprint.Lib.N59_2Fin
