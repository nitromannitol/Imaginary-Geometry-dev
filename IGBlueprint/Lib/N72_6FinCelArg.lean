import IGBlueprint.Lib.N72_6FinCelOut
import IGBlueprint.Lib.N66_1FinRCel
import IGBlueprint.Lib.N59_1FinCol
import IGBlueprint.Lib.N28_2P2Fam
import IGBlueprint.Lib.N29_7FinPhase

/-!
# Node 72.6, the cells: the turn of the chart on the traced intervals

`Refl f y`: near the real point `y` the chart is real on the real line, so by reflection its secants are nearly positive (`secs`). `turn_of`: the turn of the chart, continued
below the line by reflection, is grounded; on a traced interval its argument is zero, with boundary values from above, and there the two sides run outward.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N50_2Fin (Gst Grd wk)
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H ar0_pos ar0_neg)
open IGBlueprint.Lib.N66_1Fin (Clk cell_clk sgn_tend sgn_sq)

variable {Z : BankPair} {X : Curve} {C : Chamber} {f : SphereMap}

theorem real_H (y : ℝ) : (y : ℂ) ∈ closure H := cl_iff.2 (by simp)

/-- **The secants near a point where the chart is real.** -/
theorem secs (G : Gst Z X C f) {y : ℝ} (h : ∀ᶠ z : ℝ in 𝓝 y, (localCoord f z).im = 0) :
    ∃ D : ℂ × ℂ → ℂ, ContinuousAt D ((y : ℂ), (y : ℂ)) ∧ (D (y, y)).im = 0 ∧ 0 < (D (y, y)).re ∧ ∃ δ > 0, ContinuousOn D (ball (y : ℂ) δ ×ˢ ball (y : ℂ) δ) ∧
      ∀ z ∈ ball (y : ℂ) δ ∩ closure H, ∀ w ∈ ball (y : ℂ) δ ∩ closure H, z ≠ w → D (z, w) = (localCoord f w - localCoord f z) / (w - z) := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hid : (fun z : ℂ => z) '' H = H := image_id' H
  have hbar : ∀ z : ℂ, z ∈ QuantumZipper.Hbar ↔ z ∈ closure H := fun z => cl_iff.symm
  obtain ⟨g, δ, hδ, -, h2, -, -, h3, h4, -⟩ := N59_1Fin.collar N28_2P2.plate_id (ψ := localCoord f) (p := y) hr
    (G.cont.mono fun z hz => (hbar z).1 hz.2) (G.diff.mono inter_subset_right) (fun z hz => by rw [hid]; exact G.mapsH hz.2)
    (G.inj.mono fun z hz => subset_closure hz.2) (fun x hx => by
      rw [hid]
      intro hn
      have h5 : 0 < (localCoord f x).im := hn
      rw [h1 x (by rwa [mem_ball, Complex.isometry_ofReal.dist_eq] at hx)] at h5
      exact lt_irrefl _ h5)
  have hy : (y : ℂ) ∈ ball (y : ℂ) δ := mem_ball_self hδ
  have hc := N29_5Fin.continuousOn_dslope isOpen_ball h2.diff
  refine ⟨fun q => dslope g q.1 q.2, hc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hy, hy⟩), ?_, ?_, δ, hδ, hc, fun z hz w hw hne => ?_⟩
  · show (dslope g y y).im = 0
    rw [dslope_same]; exact h2.deriv.real y hy
  · show 0 < (dslope g y y).re
    rw [dslope_same]; exact h4 y hy
  · show dslope g z w = _
    rw [dslope_of_ne _ (Ne.symm hne), slope_def_field, ← h3 z hz.1 (cl_iff.1 hz.2), ← h3 w hw.1 (cl_iff.1 hw.2)]

/-- The angles of the secants are constant near such a point, up to small errors. -/
theorem near_const (G : Gst Z X C f) {τ : ℂ → ℂ → ℝ} (hτ : PairLift (closure H) (localCoord f) τ) {y : ℝ} (h : ∀ᶠ z : ℝ in 𝓝 y, (localCoord f z).im = 0) :
    ∃ c : ℝ, ∃ δ > 0, (∀ ε > 0, ∃ ρ > 0, ρ ≤ δ ∧ ∀ z ∈ ball (y : ℂ) ρ ∩ closure H, ∀ w ∈ ball (y : ℂ) ρ ∩ closure H, z ≠ w → |τ z w - c| < ε) ∧
      (∀ a b : ℝ, (a : ℂ) ∈ ball (y : ℂ) δ → (b : ℂ) ∈ ball (y : ℂ) δ → a ≠ b → 0 < ((localCoord f b - localCoord f a) / (b - a)).re) ∧
      ∀ a b : ℝ, (a : ℂ) ∈ ball (y : ℂ) δ → (b : ℂ) ∈ ball (y : ℂ) δ → a ≠ b → ((localCoord f b - localCoord f a) / (b - a)).im = 0 → τ a b = c := by
  obtain ⟨D, d1, d2, d3, δ₀, hδ₀, d4, d5⟩ := secs G h
  obtain ⟨Θ, t1, t2, t3⟩ := N29_7Fin.turn_diag G.diff (G.inj.mono subset_closure) (N27_3Fin.pairLift_mono hτ subset_closure)
  have hpos : ∀ᶠ q in 𝓝 ((y : ℂ), (y : ℂ)), 0 < (D q).re := (Complex.continuous_re.continuousAt.comp d1).eventually (Ioi_mem_nhds d3)
  obtain ⟨δ₁, hδ₁, d6⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hb0 : ball (y : ℂ) δ ⊆ ball (y : ℂ) δ₀ := ball_subset_ball (min_le_left _ _)
  have hb1 : ∀ {z w : ℂ}, z ∈ ball (y : ℂ) δ → w ∈ ball (y : ℂ) δ → 0 < (D (z, w)).re := fun hz hw =>
    d6 _ (by rw [mem_ball, Prod.dist_eq]; exact (max_lt hz hw).trans_le (min_le_right _ _))
  set U : Set ℂ := ball (y : ℂ) δ ∩ H
  have hUo : IsOpen U := isOpen_ball.inter isOpen_H
  have hUc : Convex ℝ (U ×ˢ U) := ((convex_ball _ _).inter convex_H).prod ((convex_ball _ _).inter convex_H)
  have hslit : ∀ {z w : ℂ}, z ∈ ball (y : ℂ) δ → w ∈ ball (y : ℂ) δ → D (z, w) ∈ Complex.slitPlane := fun hz hw => Or.inl (hb1 hz hw)
  have hac : ContinuousOn (fun q => (D q).arg) (ball (y : ℂ) δ ×ˢ ball (y : ℂ) δ) := fun q hq =>
    (Complex.continuousAt_arg (hslit hq.1 hq.2)).comp_continuousWithinAt (d4.mono (prod_mono hb0 hb0) q hq)
  have hUb : U ×ˢ U ⊆ ball (y : ℂ) δ ×ˢ ball (y : ℂ) δ := prod_mono inter_subset_left inter_subset_left
  have hUH : U ×ˢ U ⊆ H ×ˢ H := prod_mono inter_subset_right inter_subset_right
  have cl : ∀ z ∈ ball (y : ℂ) δ ∩ closure H, z ∈ closure U := fun z hz => isOpen_ball.inter_closure hz
  -- the whole turns off the diagonal
  have hint : ∀ z ∈ ball (y : ℂ) δ ∩ closure H, ∀ w ∈ ball (y : ℂ) δ ∩ closure H, z ≠ w → ∃ j : ℤ, τ z w - (D (z, w)).arg = j * fullTurn := fun z hz w hw hne => by
    have k1 := (hτ.2 z hz.2 w hw.2 hne).1
    rw [← d5 z ⟨hb0 hz.1, hz.2⟩ w ⟨hb0 hw.1, hw.2⟩ hne] at k1
    exact N27_1Fin.argOf_diff k1 (N27_1Fin.argOf_arg k1.1)
  have hΘD : ContinuousOn (fun q => Θ q - (D q).arg) (U ×ˢ U) := (t1.mono hUH).sub (hac.mono hUb)
  -- density of the pairs off the diagonal
  have hdiag : ∀ z ∈ U, ∃ᶠ w in 𝓝 z, w ∈ U ∧ z ≠ w := fun z hz => by
    have h1 : ∃ᶠ w in 𝓝[≠] z, True := frequently_true_iff_neBot _ |>.2 inferInstance
    refine ((h1.and_eventually ((show ∀ᶠ w in 𝓝[≠] z, w ∈ U from nhdsWithin_le_nhds (hUo.mem_nhds hz)).and self_mem_nhdsWithin)).filter_mono nhdsWithin_le_nhds).mono ?_
    rintro w ⟨-, h2, h3⟩; exact ⟨h2, Ne.symm h3⟩
  have hZ : IsClosed (range fun j : ℤ => (j : ℝ) * fullTurn) := by
    have hF : fullTurn ≠ 0 := by unfold fullTurn; positivity
    have : (range fun j : ℤ => (j : ℝ) * fullTurn) = (fun x : ℝ => x / fullTurn) ⁻¹' range ((↑) : ℤ → ℝ) := by
      ext x; constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, by field_simp⟩
      · rintro ⟨j, hj⟩; exact ⟨j, by show (j : ℝ) * _ = x; rw [hj]; field_simp⟩
    rw [this]; exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_id.div_const _)
  have hintU : ∀ q ∈ U ×ˢ U, ∃ j : ℤ, Θ q - (D q).arg = j * fullTurn := fun q hq => by
    by_cases hne : q.1 = q.2
    · have hc := (hΘD q hq).tendsto
      have h1 : ∃ᶠ w in 𝓝 q.1, (q.1, w) ∈ U ×ˢ U ∧ Θ (q.1, w) - (D (q.1, w)).arg ∈ range fun j : ℤ => (j : ℝ) * fullTurn := by
        refine (hdiag q.1 hq.1).mono fun w hw => ⟨⟨hq.1, hw.1⟩, ?_⟩
        rw [← t3 (q.1, w) (hUH ⟨hq.1, hw.1⟩) hw.2]
        obtain ⟨j, hj⟩ := hint q.1 ⟨hq.1.1, subset_closure hq.1.2⟩ w ⟨hw.1.1, subset_closure hw.1.2⟩ hw.2
        exact ⟨j, hj.symm⟩
      have h2 : Tendsto (fun w : ℂ => (q.1, w)) (𝓝 q.1) (𝓝 q) := by
        have : ContinuousAt (fun w : ℂ => (q.1, w)) q.1 := by fun_prop
        have e : (q.1, q.1) = q := Prod.ext rfl hne
        rw [← e]; exact this.tendsto
      have h3 : ∃ᶠ r in 𝓝[U ×ˢ U] q, Θ r - (D r).arg ∈ range fun j : ℤ => (j : ℝ) * fullTurn := by
        rw [frequently_nhdsWithin_iff]
        exact (h2.frequently (p := fun r => r ∈ U ×ˢ U ∧ Θ r - (D r).arg ∈ range fun j : ℤ => (j : ℝ) * fullTurn) h1).mono fun r hr => ⟨hr.2, hr.1⟩
      obtain ⟨j, hj⟩ := hZ.mem_of_frequently_of_tendsto h3 hc
      exact ⟨j, hj.symm⟩
    · rw [← t3 q (hUH hq) hne]
      exact hint q.1 ⟨hq.1.1, subset_closure hq.1.2⟩ q.2 ⟨hq.2.1, subset_closure hq.2.2⟩ hne
  have hUne : U.Nonempty := by
    obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨_, cl y ⟨mem_ball_self hδ, real_H y⟩⟩
    exact ⟨z, hz⟩
  obtain ⟨u, hu⟩ := hUne
  set c := Θ (u, u) - (D (u, u)).arg
  have hcU : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → τ z w - (D (z, w)).arg = c := fun z hz w hw hne => by
    rw [t3 (z, w) (hUH ⟨hz, hw⟩) hne]
    exact N29_1.connected_turn_constant hUc.isPreconnected hΘD hintU (x := (z, w)) (y := (u, u)) ⟨hz, hw⟩ ⟨hu, hu⟩
  -- the boundary by continuity
  have hcl : ∀ z ∈ ball (y : ℂ) δ ∩ closure H, ∀ w ∈ ball (y : ℂ) δ ∩ closure H, z ≠ w → τ z w - (D (z, w)).arg = c := fun z hz w hw hne => by
    have hO : IsOpen {q : ℂ × ℂ | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
    have hS : (z, w) ∈ closure ((U ×ˢ U) ∩ {q : ℂ × ℂ | q.1 ≠ q.2}) := by
      have : (z, w) ∈ {q : ℂ × ℂ | q.1 ≠ q.2} ∩ closure (U ×ˢ U) := ⟨hne, by rw [closure_prod_eq]; exact ⟨cl z hz, cl w hw⟩⟩
      rw [inter_comm]; exact hO.inter_closure this
    have k1 : ContinuousWithinAt (fun q : ℂ × ℂ => τ q.1 q.2 - (D q).arg) ((U ×ˢ U) ∩ {q : ℂ × ℂ | q.1 ≠ q.2}) (z, w) := by
      refine ContinuousWithinAt.sub ?_ ?_
      · exact (hτ.1 (z, w) ⟨hz.2, hw.2, hne⟩).mono fun q hq => ⟨subset_closure hq.1.1.2, subset_closure hq.1.2.2, hq.2⟩
      · exact (hac (z, w) ⟨hz.1, hw.1⟩).mono fun q hq => hUb hq.1
    have : NeBot (𝓝[(U ×ˢ U) ∩ {q : ℂ × ℂ | q.1 ≠ q.2}] (z, w)) := mem_closure_iff_nhdsWithin_neBot.1 hS
    refine tendsto_nhds_unique k1.tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq using (hcU q.1 hq.1.1 q.2 hq.1.2 hq.2).symm
  have hy : (y : ℂ) ∈ ball (y : ℂ) δ := mem_ball_self hδ
  have hval : (D (y, y)).arg = 0 := by
    have : D (y, y) = (((D (y, y)).re : ℝ) : ℂ) := Complex.ext rfl (by simp [d2])
    rw [this]; exact Complex.arg_ofReal_of_nonneg d3.le
  refine ⟨c, δ, hδ, fun ε hε => ?_, fun a b ha hb hne => ?_, fun a b ha hb hne hi => ?_⟩
  · have h1 : ContinuousAt (fun q => (D q).arg) ((y : ℂ), (y : ℂ)) := hac.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hy, hy⟩)
    obtain ⟨ρ, hρ, h2⟩ := Metric.continuousAt_iff.1 h1 ε hε
    refine ⟨min ρ δ, lt_min hρ hδ, min_le_right _ _, fun z hz w hw hne => ?_⟩
    have h3 : dist (z, w) ((y : ℂ), (y : ℂ)) < ρ := by rw [Prod.dist_eq]; exact (max_lt hz.1 hw.1).trans_le (min_le_left _ _)
    have h4 := h2 h3
    simp only [hval] at h4
    rw [Real.dist_eq, sub_zero] at h4
    have h5 := hcl z ⟨ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩ w ⟨ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩ hne
    rw [show τ z w - c = (D (z, w)).arg by linarith]; exact h4
  · have hne' : (a : ℂ) ≠ b := fun e => hne (Complex.ofReal_injective e)
    rw [← d5 a ⟨hb0 ha, real_H a⟩ b ⟨hb0 hb, real_H b⟩ hne']; exact hb1 ha hb
  · have hne' : (a : ℂ) ≠ b := fun e => hne (Complex.ofReal_injective e)
    have h5 := hcl a ⟨ha, real_H a⟩ b ⟨hb, real_H b⟩ hne'
    have h6 := d5 a ⟨hb0 ha, real_H a⟩ b ⟨hb0 hb, real_H b⟩ hne'
    have h7 := hb1 ha hb
    rw [← h6] at hi
    have : D (a, b) = (((D (a, b)).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hi])
    rw [this, Complex.arg_ofReal_of_nonneg h7.le] at h5
    linarith

end IGBlueprint.Lib.N72_6Fin.Cel
