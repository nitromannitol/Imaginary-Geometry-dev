import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N78_ReadAngle

/-!
# Order of lifts (78.1): the lift of the cut map to logarithmic coordinates

`exists_logMap`: on the open strip there is a univalent `Λ` with `exp ∘ Λ` equal to the cut map, which commutes with a whole turn.
It is `diskLift` plus a logarithm of `D(z)/z`, `D` the chart of the outer region, read at the disk coordinate.
`edge_limit`: at every point of the closed strip where the cut map is not 0, `Λ` has a limit from the open strip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (E map_facts turn_facts)

variable {I : AnnularCut}

theorem E_ne (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : E I w ≠ 0 := fun e => by
  have h1 : E I w ∈ pt ⁻¹' I.region := (map_facts hI).2.2 ▸ mem_image_of_mem _ hw
  rw [e] at h1
  exact h1.2 (N78_Member.zero_mem_fill I hI)

/-- A holomorphic `h` on the unit ball with `D z = z exp (h z)`. -/
theorem exists_quot (hM : I.marked) : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧
    ∀ z ∈ ball (0 : ℂ) 1, localCoord I.outer.diskChart z = z * Complex.exp (h z) := by
  have hpole := N78_Member.pole_notMem_region I hM
  obtain ⟨-, -, h0, hext, hder, -⟩ := hM.1
  set c := I.outer.diskChart with hc
  set F := localCoord c with hF
  have hcb : BijOn c disc I.outer.region := hext.1.2.2.1
  have hcp : ∀ z ∈ ball (0:ℂ) 1, c (pt z) ≠ pole := fun z hz e => hpole (e ▸ hcb.mapsTo (mem_image_of_mem _ hz))
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun z hz => (hext.1.2.2.2.2 z (mem_image_of_mem _ hz) (hcp z hz)).differentiableWithinAt
  have hFpt : ∀ z ∈ ball (0:ℂ) 1, pt (F z) = c (pt z) := fun z hz => N78_Member.value_pt_eq (hcp z hz)
  have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hF0 : F 0 = 0 := OnePoint.coe_injective ((hFpt 0 h00).trans h0)
  have hFi : ∀ z ∈ ball (0:ℂ) 1, F z = 0 → z = 0 := fun z hz e => by
    have h1 : c (pt z) = c (pt 0) := by rw [← hFpt z hz, e, h0]
    exact OnePoint.coe_injective (hcb.injOn (mem_image_of_mem _ hz) (mem_image_of_mem _ h00) h1)
  have hq : DifferentiableOn ℂ (dslope F 0) (ball 0 1) := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hFd
  have hn : ∀ z ∈ ball (0:ℂ) 1, dslope F 0 z ≠ 0 := fun z hz e => by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same] at e
      rw [show deriv (localCoord c) 0 = 0 from e] at hder
      exact lt_irrefl _ hder
    · rw [dslope_of_ne _ hz0, slope_def_field, hF0, sub_zero, sub_zero, div_eq_zero_iff] at e
      exact hz0 (e.elim (hFi z hz) id)
  obtain ⟨h, hd, he⟩ := N78_Member.exists_holo_log isOpen_ball (convex_ball 0 1) ⟨0, h00⟩ hq hn
  refine ⟨h, hd, fun z hz => ?_⟩
  rw [he z hz]
  by_cases hz0 : z = 0
  · rw [hz0, zero_mul]; exact hF0
  · rw [dslope_of_ne _ hz0, slope_def_field, show F 0 = 0 from hF0, sub_zero, sub_zero]; field_simp

/-- **The lift of the cut map.** -/
theorem exists_logMap (hI : I.marked) : ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ I.openStrip ∧ (∀ w ∈ I.openStrip, Complex.exp (Λ w) = E I w) ∧
    (∀ w ∈ I.openStrip, Λ (deck 1 w) = deck 1 (Λ w)) ∧ InjOn Λ I.openStrip := by
  obtain ⟨h, hd, he⟩ := exists_quot hI
  obtain ⟨z1, z2, -⟩ := N78_Member.diskLift_spec I hI
  have hdl := (N78_Member.diskLog_diff I hI).1
  have hread := (I.logPoint_read hI).1
  obtain ⟨m1, m2, m3⟩ := map_facts hI
  have hb : BijOn I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1.1.2.2.1
  -- the disk coordinate is in the ball and is sent back by the chart
  have key : ∀ w ∈ I.openStrip, I.diskLog w ∈ ball (0:ℂ) 1 ∧ localCoord I.outer.diskChart (I.diskLog w) = E I w := fun w hw => by
    have h1 : E I w ∈ pt ⁻¹' I.region := m3 ▸ mem_image_of_mem _ hw
    obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hb.surjOn h1.1
    have e2 : InverseOn I.outer.diskChart disc (pt (E I w)) = pt v := by
      have h2 : ∃ x, x ∈ disc ∧ I.outer.diskChart x = pt (E I w) := ⟨_, mem_image_of_mem _ hv, e⟩
      obtain ⟨h3, h4⟩ := Classical.epsilon_spec h2
      exact hb.injOn h3 (mem_image_of_mem _ hv) (h4.trans e.symm)
    have e3 : I.diskLog w = v := by
      show value (InverseOn I.outer.diskChart disc (pt (E I w))) = v
      rw [e2]; rfl
    rw [e3]
    exact ⟨hv, by show value (I.outer.diskChart (pt v)) = _; rw [e]; rfl⟩
  have he' : ∀ w ∈ I.openStrip, Complex.exp (I.diskLift w + h (I.diskLog w)) = E I w := fun w hw => by
    rw [Complex.exp_add, z2 w hw, ← he _ (key w hw).1, (key w hw).2]
  have hdk : ∀ w ∈ I.openStrip, I.diskLift (deck 1 w) + h (I.diskLog (deck 1 w)) = deck 1 (I.diskLift w + h (I.diskLog w)) := fun w hw => by
    have e : I.diskLog (deck 1 w) = I.diskLog w := by unfold AnnularCut.diskLog; rw [I.logPoint_deck]
    rw [e, (turn_facts hI).1 w hw]; unfold deck; ring
  refine ⟨fun w => I.diskLift w + h (I.diskLog w), z1.add (hd.comp hdl fun w hw => (key w hw).1), he', hdk, fun x hx y hy e => ?_⟩
  have e1 : E I x = E I y := by rw [← he' x hx, ← he' y hy]; exact congrArg _ e
  obtain ⟨j, hj⟩ := m2 x hx y hy e1
  have hj' : y = deck j x := by rw [hj]; simp [deck, fullTurn]; ring
  have hall : ∀ n : ℤ, ∀ w ∈ I.openStrip, I.diskLift (deck n w) + h (I.diskLog (deck n w)) = deck n (I.diskLift w + h (I.diskLog w)) := by
    have step : ∀ w ∈ I.openStrip, (fun w => deck 0 (I.diskLift w + h (I.diskLog w)) - w) (deck 1 w) = (fun w => deck 0 (I.diskLift w + h (I.diskLog w)) - w) w := fun w hw => by
      show deck 0 _ - deck 1 w = deck 0 _ - w
      rw [hdk w hw]; unfold deck; push_cast; ring
    intro n w hw
    have := I.periodic_deck (f := fun w => deck 0 (I.diskLift w + h (I.diskLog w)) - w) step n hw
    simp only [AnnularCut.deck_zero'] at this
    have h2 : I.diskLift (deck n w) + h (I.diskLog (deck n w)) = I.diskLift w + h (I.diskLog w) - w + deck n w := by rw [← this]; ring
    rw [h2]; unfold deck; ring
  have h3 : I.diskLift x + h (I.diskLog x) = I.diskLift y + h (I.diskLog y) := e
  rw [hj', hall j x hx] at h3
  have h4 : ((fullTurn * j : ℝ) : ℂ) * Complex.I = 0 := by
    have := h3.symm; unfold deck at this
    push_cast; linear_combination this
  have h5 : (fullTurn * j : ℝ) = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact_mod_cast h
    · exact absurd h Complex.I_ne_zero
  rw [hj']
  unfold deck
  have h6 : ((fullTurn : ℂ) * (j : ℂ)) = 0 := by exact_mod_cast h5
  rw [h6]; ring

/-- A lift of a function with a nonzero limit has a limit. -/
theorem log_limit {S : Set ℂ} (hS : IsOpen S) (hc : Convex ℝ S) {ζ : ℂ → ℂ} (hζ : ContinuousOn ζ S) {z A : ℂ} (hz : z ∈ closure S)
    (h : Tendsto (fun w => Complex.exp (ζ w)) (𝓝[S] z) (𝓝 (Complex.exp A))) : ∃ n : ℤ, Tendsto ζ (𝓝[S] z) (𝓝 (deck n A)) := by
  have hne := Complex.exp_ne_zero A
  have h1 : Tendsto (fun w => Complex.exp (ζ w - A)) (𝓝[S] z) (𝓝 1) := by
    simp only [Complex.exp_sub]
    have := h.div_const (Complex.exp A)
    rwa [div_self hne] at this
  have h2 : ∀ᶠ w in 𝓝[S] z, Complex.exp (ζ w - A) ∈ ball (1:ℂ) 1 := h1.eventually (ball_mem_nhds _ one_pos)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h2
  have hV : IsOpen (ball z ε ∩ S) := isOpen_ball.inter hS
  have hVc : IsPreconnected (ball z ε ∩ S) := ((convex_ball z ε).inter hc).isPreconnected
  have slit : ∀ w ∈ ball z ε ∩ S, Complex.exp (ζ w - A) ∈ Complex.slitPlane := fun w hw =>
    Complex.ball_one_subset_slitPlane (hb hw)
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 hz _ (ball_mem_nhds z hε)
  have hx : x ∈ ball z ε ∩ S := ⟨hx1, hx2⟩
  set φ : ℂ → ℂ := fun w => ζ w - A - Complex.log (Complex.exp (ζ w - A)) with hφ
  have c1 : ContinuousOn (fun w => ζ w - A) (ball z ε ∩ S) := (hζ.mono inter_subset_right).sub continuousOn_const
  have hφc : ContinuousOn φ (ball z ε ∩ S) := c1.sub ((Complex.continuous_exp.comp_continuousOn c1).clog slit)
  have hφ1 : ∀ w ∈ ball z ε ∩ S, Complex.exp (φ w) = 1 := fun w _ => by
    simp only [hφ]; rw [Complex.exp_sub, Complex.exp_log (Complex.exp_ne_zero _), div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hφ1 x hx)
  refine ⟨n, ?_⟩
  have h3 : Tendsto (fun w => A + n * (2 * π * Complex.I) + Complex.log (Complex.exp (ζ w - A))) (𝓝[S] z) (𝓝 (deck n A)) := by
    have := ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1).const_add (A + n * (2 * π * Complex.I))
    rw [Complex.log_one, add_zero] at this
    have e : deck n A = A + n * (2 * π * Complex.I) := by unfold deck fullTurn; push_cast; ring
    rw [e]; exact this
  refine h3.congr' ?_
  filter_upwards [inter_mem_nhdsWithin S (ball_mem_nhds z hε)] with w hw
  have := (N78_Member.const_of_exp_eq_one hV hVc hφc hφ1 ⟨hw.2, hw.1⟩ hx).trans hn
  simp only [hφ] at this
  linear_combination -this

/-- The points of the closed strip are in the closure of the open strip. -/
theorem mem_closure_strip (hm : 0 < I.modulus) {z : ℂ} (hz : z.re ∈ Icc 0 I.modulus) : z ∈ closure I.openStrip := by
  have : closure I.openStrip = Complex.re ⁻¹' Icc 0 I.modulus := by
    show closure (Complex.re ⁻¹' Ioo 0 I.modulus) = _
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  rw [this]; exact hz

/-- The cut map is continuous up to the edges. -/
theorem logPoint_tendsto (hI : I.marked) {z : ℂ} (hz : z.re ∈ Icc 0 I.modulus) :
    Tendsto I.logPoint (𝓝[I.openStrip] z) (𝓝 (I.logPoint z)) := by
  have hc : ContinuousOn I.map (closure (pt '' ring I.modulus)) := hI.2.2.2.2.1.2
  have h1 : Continuous fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ))) :=
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const))
  have h2 : MapsTo (fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) I.openStrip (pt '' ring I.modulus) := fun w hw => by
    refine mem_image_of_mem _ ⟨?_, ?_⟩
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp]; linarith [hw.1]
    · rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_one_iff]; linarith [hw.2]
  have h3 : pt (Complex.exp (z - (I.modulus : ℂ))) ∈ closure (pt '' ring I.modulus) :=
    h2.closure h1 (mem_closure_strip hI.2.2.2.1 hz)
  exact (hc _ h3).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.mono fun w hw => subset_closure (h2 hw)⟩)

/-- **The limit of the lift at a point of the closed strip.** -/
theorem edge_limit (hI : I.marked) {Λ : ℂ → ℂ} (hd : DifferentiableOn ℂ Λ I.openStrip) (he : ∀ w ∈ I.openStrip, Complex.exp (Λ w) = E I w)
    {z A : ℂ} (hz : z.re ∈ Icc 0 I.modulus) (hA : I.logPoint z = pt (Complex.exp A)) :
    ∃ n : ℤ, Tendsto Λ (𝓝[I.openStrip] z) (𝓝 (deck n A)) := by
  refine log_limit (N78_Member.isOpen_openStrip I) (N78_Member.convex_openStrip I) hd.continuousOn (mem_closure_strip hI.2.2.2.1 hz) ?_
  have h1 := logPoint_tendsto hI hz
  rw [hA] at h1
  have h2 : Tendsto (fun w => pt (Complex.exp (Λ w))) (𝓝[I.openStrip] z) (𝓝 (pt (Complex.exp A))) :=
    h1.congr' (eventually_mem_nhdsWithin.mono fun w hw => by
      show I.logPoint w = pt (Complex.exp (Λ w))
      rw [he w hw]; exact ((I.logPoint_read hI).1 w hw).symm)
  exact (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).2 h2

end IGBlueprint.Lib.N78_OlfFin
