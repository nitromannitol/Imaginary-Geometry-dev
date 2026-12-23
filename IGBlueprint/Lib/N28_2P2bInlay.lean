import IGBlueprint.Lib.N28_2P2bMap
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.PlaneFieldChart

/-!
# Node 28.2, piece P2b: the normalized map onto the cell is an inlay

`exists_inlay`: with the lift `ω − α ∘ B − 2πj` the map `B = inv f ∘ χ` satisfies `Inlay`. `inlay_valid`: the launch of
an inlay in the half-plane is valid. `inlay_field`: the field read through `B` in the coordinate `f` is the field read
through `χ`, up to a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P2b

variable {N : Nest} {B : ℂ → ℂ}

theorem re_mem {x δ : ℝ} {w : ℂ} (hw : w ∈ ball (x : ℂ) δ) : w.re ∈ Ioo (x - δ) (x + δ) := by
  have h1 : |(w - x).re| < δ := (Complex.abs_re_le_norm _).trans_lt (by rwa [← dist_eq_norm])
  rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- A map of the half-plane into itself which is regular on the closed outer cap is flat at the base. -/
theorem flat_piece (hN : N.valid) (hd : DifferentiableOn ℂ B H) (hm : MapsTo B H H)
    (hc : ContinuousOn B (closure (points N.outer.inside))) (hi : InjOn B (closure (points N.outer.inside)))
    (hr : ∀ x ∈ N.outer.flat, (B x).im = 0) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) : ∃ δ, FlatPiece B x δ := by
  obtain ⟨ε, hε, h1, h2⟩ := base_ball hN.2.2.1 hx
  set δ := min ε (min (x - N.outer.l) (N.outer.r - x)) with hδ
  have hsub : ball (x : ℂ) δ ⊆ ball (x : ℂ) ε := ball_subset_ball (min_le_left _ _)
  have hK : ball (x : ℂ) δ ∩ {z | 0 ≤ z.im} ⊆ closure (points N.outer.inside) := fun w hw => h2 w (hsub hw.1) hw.2
  refine ⟨δ, lt_min hε (lt_min (by linarith [hx.1]) (by linarith [hx.2])), hc.mono hK, hd.mono fun w hw => hw.2,
    fun w hw h0 => ?_, fun w _ h0 => hm h0, hi.mono hK⟩
  have h3 := re_mem hw
  have h4 : δ ≤ x - N.outer.l := (min_le_right _ _).trans (min_le_left _ _)
  have h5 : δ ≤ N.outer.r - x := (min_le_right _ _).trans (min_le_right _ _)
  have h6 : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0)
  rw [h6]; exact hr _ ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The trace on the base is increasing. -/
theorem wall_mono (hN : N.valid) (hc : ContinuousOn B (closure (points N.outer.inside)))
    (hF : ∀ x ∈ Ioo N.outer.l N.outer.r, ∃ δ, FlatPiece B x δ) :
    StrictMonoOn (fun x : ℝ => (B x).re) N.outer.flat := by
  have h1 : ContinuousOn (fun x : ℝ => (B x).re) (Icc N.outer.l N.outer.r) :=
    Complex.continuous_re.comp_continuousOn
      (hc.comp Complex.continuous_ofReal.continuousOn fun x hx => N37_3.mem_closure_points hN.2.2.1 hx)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h1 fun x hx => ?_
  rw [interior_Icc] at hx
  obtain ⟨δ, h⟩ := hF x hx
  obtain ⟨g, hg, -, hgB, hgd⟩ := base_chart h
  have hx0 := mem_ball_self (x := (x : ℂ)) h.pos
  have hD : HasDerivAt g (deriv g x) (x : ℂ) := (hg.differentiableAt (isOpen_ball.mem_nhds hx0)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (g (s : ℂ)).re) (deriv g x).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hD.comp_ofReal
  have h3 : (fun s : ℝ => (B (s : ℂ)).re) =ᶠ[𝓝 x] fun s : ℝ => (g (s : ℂ)).re := by
    have h4 : ∀ᶠ s : ℝ in 𝓝 x, (s : ℂ) ∈ ball (x : ℂ) δ :=
      (Complex.continuous_ofReal.tendsto x).eventually (isOpen_ball.mem_nhds hx0)
    filter_upwards [h4] with s hs
    rw [hgB s hs (by simp)]
  rw [(h2.congr_of_eventuallyEq h3).deriv]
  exact (hgd x hx0).2

theorem closure_outer (hN : N.valid) :
    closure (onSphere N.outer.inside) = pt '' closure (points N.outer.inside) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := N4_1Chain.exists_pt hN.2.2.1 hy
    refine ⟨z, ?_, rfl⟩
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact hz
  · rintro ⟨z, hz, rfl⟩
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image] at hz
    exact hz

/-- **The launch of an inlay is valid.** -/
theorem inlay_valid (hN : N.valid) {V : Set ℂ} (hV : V ⊆ H) {z : ℂ} {β : ℂ → ℝ} (h : Inlay N V z B β) {s : Side}
    {m : ℝ} (hm : -2 < m) : (launchOf (.one s 0 m) B β).valid N := by
  have hBm : MapsTo B H H := fun w hw => hV (connectedComponentIn_subset _ _ (h.bij.mapsTo hw))
  have hO := outer_subH hN
  have hemb : ∀ w : ℂ, (launchOf (.one s 0 m) B β).embed (pt w) = pt (B w) := fun w => rfl
  have hloc : localCoord (launchOf (.one s 0 m) B β).embed = B := rfl
  have hon : onSphere N.outer.inside = pt '' points N.outer.inside := rfl
  refine ⟨N4_6.ready_one s hm, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · show pt (B 0) = pt 0
    rw [h.zero]
  · rw [closure_outer hN]
    rintro _ ⟨w, hw, rfl⟩
    have h1 : ContinuousWithinAt (fun w => pt (B w)) (closure (points N.outer.inside)) w :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (h.cont w hw)
    have h2 : map pt (𝓝[closure (points N.outer.inside)] w) = 𝓝[pt '' closure (points N.outer.inside)] (pt w) :=
      OnePoint.isOpenEmbedding_coe.isInducing.map_nhdsWithin_eq _ _
    show Tendsto _ (𝓝[pt '' _] (pt w)) (𝓝 (pt (B w)))
    rw [← h2, tendsto_map'_iff]
    exact h1
  · rw [closure_outer hN]
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ he
    rw [h.inj hw hw' (OnePoint.coe_injective he)]
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨B w, hBm (hO hw), rfl⟩
  · rw [closure_outer hN]
    rintro ⟨_, ⟨w, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _ he
  · rw [hloc]; exact h.holo.mono hO
  · exact h.lift.1.mono hO
  · intro w hw
    rw [hloc]; exact h.lift.2 w (hO hw)
  · exact wall_mono hN h.cont fun x hx => flat_piece hN h.holo hBm h.cont h.inj h.real hx
  · intro x hx
    show pt (B x) = pt (((B x).re : ℝ) : ℂ)
    congr 1
    exact Complex.ext rfl (by simpa using h.real x hx)

variable {W : Set ℂ} {p : ℝ → ℂ} {τ : ℝ} {f : ℂ → ℂ} {c : Curve} {D : Set ℂ} {u : ℂ} {e : Side} {χ : ℂ → ℂ}
  {α ω : ℂ → ℝ}

theorem argOf_diff' {a b : ℝ} {z w : ℂ} (h : ArgOf a (z * w)) (hz : ArgOf b z) : ArgOf (a - b) w := by
  have hw : w ≠ 0 := right_ne_zero_of_mul h.1
  have h1 := N4_5X.argOf_mul hz (N27_1Fin.argOf_arg hw)
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff h h1
  have h2 : a - b = w.arg - (-n : ℤ) * fullTurn := by push_cast; linarith
  rw [h2]; exact argOf_turn (N27_1Fin.argOf_arg hw) (-n)

/-- **The normalized map onto the cell in the chart is an inlay.** -/
theorem exists_inlay (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hα : Lift H f α) (hDH : D ⊆ H) (hN : N.valid)
    (hL : Lands D W u N e p τ χ) (hω : Lift H χ ω) : ∃ j : ℤ,
      Inlay N (H ∩ f ⁻¹' D) (inv f u) (inv f ∘ χ) fun z => ω z - α (inv f (χ z)) - j * fullTurn := by
  set B := inv f ∘ χ with hBd
  have hd := push_holo hτ hB hDH hL
  have hbij := push_bij hτ hB hDH hL
  have hm : MapsTo B H H := fun w hw => (push_eq hτ hB hDH hL hw).1
  have hc := push_cont hτ hB hDH hN hL
  have hi := push_inj hτ hB hDH hN hL
  have hr : ∀ x ∈ N.outer.flat, (B x).im = 0 := fun x hx => push_real hτ hB hDH hN hL hx
  have h1 : ContinuousOn (fun z => ω z - α (B z)) H := hω.1.sub (hα.1.comp hd.continuousOn hm)
  have h2 : ∀ z ∈ H, ArgOf (ω z - α (B z)) (deriv B z) := fun z hz => by
    have h3 : χ =ᶠ[𝓝 z] f ∘ B := by
      filter_upwards [N28_2FinPer.isOpen_H.mem_nhds hz] with w hw using (push_eq hτ hB hDH hL hw).2.symm
    have h4 := hω.2 z hz
    rw [h3.deriv_eq, deriv_comp z (hB.holo.differentiableAt (N28_2FinPer.isOpen_H.mem_nhds (hm hz)))
      (hd.differentiableAt (N28_2FinPer.isOpen_H.mem_nhds hz))] at h4
    exact argOf_diff' h4 (hα.2 _ (hm hz))
  obtain ⟨j, hj⟩ := base_turn (fun x hx => flat_piece hN hd hm hc hi hr hx) h1 h2
  refine ⟨j, hd, hbij, ?_, hc, hi, hr, push_zero hτ hB hN hL, ⟨h1.sub continuousOn_const, fun z hz => ?_⟩, fun x hx => ?_⟩
  · show inv f (χ Complex.I) = _
    rw [hL.base]
  · exact argOf_turn (h2 z hz) j
  · have h5 := ((hj x hx).mono_left (nhdsWithin_mono _ (outer_subH hN))).sub_const ((j : ℝ) * fullTurn)
    rw [sub_self] at h5
    exact h5

/-- **The field through the inlay.** -/
theorem inlay_field (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hα : Lift H f α) (hDH : D ⊆ H) (hN : N.valid)
    (hL : Lands D W u N e p τ χ) (hω : Lift H χ ω) (j : ℤ) (σ c₀ : ℝ) (h : HField) :
    coordField N.middle.inside (inv f ∘ χ) (fun z => ω z - α (inv f (χ z)) - j * fullTurn) σ
      (coordField hWin f α σ (shift h c₀)) =
      shift (coordField N.middle.inside χ ω σ h) (c₀ + σ * (j * fullTurn)) := by
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hd := push_holo hτ hB hDH hL
  have hbij := push_bij hτ hB hDH hL
  have hm : MapsTo (inv f ∘ χ) H H := fun w hw => (push_eq hτ hB hDH hL hw).1
  have h1 : ContinuousOn (fun z => ω z - α ((inv f ∘ χ) z) - j * fullTurn) H :=
    (hω.1.sub (hα.1.comp hd.continuousOn hm)).sub continuousOn_const
  have h2 := N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := N.middle.inside) (f := f) (g := inv f ∘ χ)
    (j := χ) (a := α) (b := fun z => ω z - α ((inv f ∘ χ) z) - j * fullTurn) (c := fun z => ω z - j * fullTurn) σ
    hB.holo (injH hB) hB.maps hα.1 (hd.mono hM) (hbij.injOn.mono hM) (fun w hw => hm (hM hw)) (h1.mono hM)
    (fun w hw => (push_eq hτ hB hDH hL (hM hw)).2) (fun w _ => by simp only; ring) (shift h c₀)
  refine h2.trans ?_
  have h3 := PlaneTurn.pullAdd_shift (U := hWin) (V := N.middle.inside) (f := χ) (hL.holo.mono hM)
    (hL.bij.injOn.mono hM) (fun w hw => hDH (connectedComponentIn_subset _ _ (hL.bij.mapsTo (hM hw))).1)
    (g := fun z => -σ * ω z) (g' := fun z => -σ * (ω z - j * fullTurn))
    (continuousOn_const.mul (hω.1.mono hM)) c₀ (-σ * (j * fullTurn)) (fun z _ => by simp only; ring) h
  refine h3.trans ?_
  congr 1; ring

end IGBlueprint.Lib.N28_2P2b
