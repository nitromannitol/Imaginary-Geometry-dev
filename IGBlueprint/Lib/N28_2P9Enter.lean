import IGBlueprint.Lib.N28_2P9Plane

/-!
# Node 28.2, piece P9: the chart ahead of a contact is a normalized chart in the room

`enter`: the chart `χ` ahead of a contact is `f ∘ B` for the chart `f` of the room behind the contact and a normalized
map `B` onto a cell of the half-plane; the first line is on the side `e.opp`; the field read through `B` in the
coordinate `f` is the field read through `χ`, up to a constant. `lands_of`: a strand in the room which is off the real
line at arbitrarily small times lands in the cell of the chart ahead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2b IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P9

variable {W : Set ℂ} {e : Side} {p a : ℝ → ℂ} {τ t : ℝ} {f : ℂ → ℂ} {F : ℂ ≃ₜ ℂ} {σ : ℝ}
  {D : Set ℂ} {u : ℂ} {N : Nest} {E : Side} {χ : ℂ → ℂ} {α ω : ℂ → ℝ}

section Push

variable (hR : Room W e p a τ t f) (hs : cellOf D W u ⊆ f '' H)

include hR hs in
/-- **The cell in the room.** -/
theorem cell_image (hu : u ∈ cellOf D W u) :
    connectedComponentIn (H ∩ f ⁻¹' D) (inv f u) = inv f '' cellOf D W u := by
  have hsc : cellOf D W u ⊆ f '' closure H := hs.trans (image_mono subset_closure)
  have hm : ∀ q ∈ cellOf D W u, inv f q ∈ H ∩ f ⁻¹' D := fun q hq => by
    refine ⟨by rw [hR.inv_back (hs hq)]; exact back_mem (hs hq), ?_⟩
    show f (inv f q) ∈ D
    rw [inv_eq (hsc hq)]; exact (cell_sub_diff hq).1
  have hz := hm u hu
  refine Subset.antisymm ?_ ?_
  · have hcs := connectedComponentIn_subset (H ∩ f ⁻¹' D) (inv f u)
    have h1 : f '' connectedComponentIn (H ∩ f ⁻¹' D) (inv f u) ⊆ cellOf D W u := by
      refine IsPreconnected.subset_connectedComponentIn ?_ ⟨_, mem_connectedComponentIn hz, inv_eq (hsc hu)⟩ ?_
      · exact isPreconnected_connectedComponentIn.image _
          (hR.cont.mono (hcs.trans (inter_subset_left.trans subset_closure)))
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨(hcs hw).2, hR.off w (hcs hw).1⟩
    exact fun w hw => ⟨f w, h1 ⟨w, hw, rfl⟩, hR.inv_map (subset_closure (hcs hw).1)⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨u, hu, rfl⟩ ?_
    · exact isPreconnected_connectedComponentIn.image _ (hR.inv_cont.mono hsc)
    · rintro _ ⟨q, hq, rfl⟩; exact hm q hq

variable (hA : Ahead D W u N E p τ χ a t)

include hR hs hA

theorem outer_image (hN : N.valid) : MapsTo χ (closure (points N.outer.inside)) (f '' closure H) := by
  intro z hz
  have h1 : χ z ∈ closure (χ '' points N.outer.inside) := (hA.cont z hz).mono subset_closure |>.mem_closure_image hz
  refine closure_minimal ?_ hR.closed_image h1
  rintro _ ⟨w, hw, rfl⟩
  exact image_mono subset_closure (hs (hA.bij.mapsTo (outer_subH hN hw)))

theorem push_eq {z : ℂ} (hz : z ∈ H) : inv f (χ z) ∈ H ∧ f (inv f (χ z)) = χ z := by
  have h1 := hs (hA.bij.mapsTo hz)
  exact ⟨by rw [hR.inv_back h1]; exact back_mem h1, inv_eq (image_mono subset_closure h1)⟩

theorem push_holo : DifferentiableOn ℂ (inv f ∘ χ) H := by
  have h1 : MapsTo χ H (f '' H) := fun z hz => hs (hA.bij.mapsTo hz)
  exact ((back_diff hR.holo hR.injH).comp hA.holo h1).congr fun z hz => hR.inv_back (h1 hz)

theorem push_bij : BijOn (inv f ∘ χ) H (connectedComponentIn (H ∩ f ⁻¹' D) (inv f u)) := by
  rw [cell_image hR hs (hA.base ▸ hA.bij.mapsTo I_mem)]
  refine ⟨fun z hz => ⟨χ z, hA.bij.mapsTo hz, rfl⟩, fun z hz w hw he => hA.bij.injOn hz hw ?_, ?_⟩
  · have h1 : f (inv f (χ z)) = f (inv f (χ w)) := congrArg f he
    rwa [(push_eq hR hs hA hz).2, (push_eq hR hs hA hw).2] at h1
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hA.bij.surjOn hq
    exact ⟨z, hz, rfl⟩

theorem push_cont (hN : N.valid) : ContinuousOn (inv f ∘ χ) (closure (points N.outer.inside)) :=
  hR.inv_cont.comp hA.cont (outer_image hR hs hA hN)

theorem push_inj (hN : N.valid) : InjOn (inv f ∘ χ) (closure (points N.outer.inside)) := fun z hz w hw he => by
  have h1 : f (inv f (χ z)) = f (inv f (χ w)) := congrArg f he
  rw [inv_eq (outer_image hR hs hA hN hz), inv_eq (outer_image hR hs hA hN hw)] at h1
  exact hA.inj hz hw h1

theorem push_real (hN : N.valid) {x : ℝ} (hx : x ∈ N.outer.flat) : ((inv f ∘ χ) x).im = 0 := by
  have h1 := outer_image hR hs hA hN (N37_3.mem_closure_points hN.2.2.1 hx)
  have h2 := mem_clH.1 (inv_mem h1)
  by_contra h
  refine hR.off _ (lt_of_le_of_ne h2 (Ne.symm h)) ?_
  show f (inv f (χ x)) ∈ W
  rw [inv_eq h1]; exact hA.wall x hx

theorem push_flat (hN : N.valid) {x : ℝ} (hx : x ∈ Ioo N.outer.l N.outer.r) : ∃ δ, FlatPiece (inv f ∘ χ) x δ :=
  flat_piece hN (push_holo hR hs hA) (fun _ hw => (push_eq hR hs hA hw).1) (push_cont hR hs hA hN)
    (push_inj hR hs hA hN) (fun _ hx => push_real hR hs hA hN hx) hx

/-- **The normalized map onto the cell in the room is an inlay.** -/
theorem exists_inlay (hN : N.valid) (h0 : (inv f ∘ χ) 0 = 0) (hα : Lift H f α) (hω : Lift H χ ω) : ∃ j : ℤ,
      Inlay N (H ∩ f ⁻¹' D) (inv f u) (inv f ∘ χ) fun z => ω z - α (inv f (χ z)) - j * fullTurn := by
  set B := inv f ∘ χ with hBd
  have hd := push_holo hR hs hA
  have hm : MapsTo B H H := fun w hw => (push_eq hR hs hA hw).1
  have h1 : ContinuousOn (fun z => ω z - α (B z)) H := hω.1.sub (hα.1.comp hd.continuousOn hm)
  have h2 : ∀ z ∈ H, ArgOf (ω z - α (B z)) (deriv B z) := fun z hz => by
    have h3 : χ =ᶠ[𝓝 z] f ∘ B := by
      filter_upwards [N28_2FinPer.isOpen_H.mem_nhds hz] with w hw using (push_eq hR hs hA hw).2.symm
    have h4 := hω.2 z hz
    rw [h3.deriv_eq, deriv_comp z (hR.holo.differentiableAt (N28_2FinPer.isOpen_H.mem_nhds (hm hz)))
      (hd.differentiableAt (N28_2FinPer.isOpen_H.mem_nhds hz))] at h4
    exact argOf_diff' h4 (hα.2 _ (hm hz))
  obtain ⟨j, hj⟩ := base_turn (fun x hx => push_flat hR hs hA hN hx) h1 h2
  refine ⟨j, hd, push_bij hR hs hA, ?_, push_cont hR hs hA hN, push_inj hR hs hA hN,
    fun x hx => push_real hR hs hA hN hx, h0, ⟨h1.sub continuousOn_const, fun z hz => ?_⟩, fun x hx => ?_⟩
  · show inv f (χ Complex.I) = _
    rw [hA.base]
  · exact argOf_turn (h2 z hz) j
  · have h5 := ((hj x hx).mono_left (nhdsWithin_mono _ (outer_subH hN))).sub_const ((j : ℝ) * fullTurn)
    rw [sub_self] at h5
    exact h5

/-- **The field through the inlay.** -/
theorem inlay_field (hDH : D ⊆ H) (hN : N.valid) (hα : Lift H f α) (hω : Lift H χ ω) (j : ℤ) (s c₀ : ℝ) (h : HField) :
    coordField N.middle.inside (inv f ∘ χ) (fun z => ω z - α (inv f (χ z)) - j * fullTurn) s
      (coordField hWin f α s (shift h c₀)) =
      shift (coordField N.middle.inside χ ω s h) (c₀ + s * (j * fullTurn)) := by
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  have hd := push_holo hR hs hA
  have hm : MapsTo (inv f ∘ χ) H H := fun w hw => (push_eq hR hs hA hw).1
  have h1 : ContinuousOn (fun z => ω z - α ((inv f ∘ χ) z) - j * fullTurn) H :=
    (hω.1.sub (hα.1.comp hd.continuousOn hm)).sub continuousOn_const
  have h2 := N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := N.middle.inside) (f := f) (g := inv f ∘ χ)
    (j := χ) (a := α) (b := fun z => ω z - α ((inv f ∘ χ) z) - j * fullTurn) (c := fun z => ω z - j * fullTurn) s
    hR.holo hR.injH hR.maps hα.1 (hd.mono hM) ((push_bij hR hs hA).injOn.mono hM) (fun w hw => hm (hM hw)) (h1.mono hM)
    (fun w hw => (push_eq hR hs hA (hM hw)).2) (fun w _ => by simp only; ring) (shift h c₀)
  refine h2.trans ?_
  have h3 := PlaneTurn.pullAdd_shift (U := hWin) (V := N.middle.inside) (f := χ) (hA.holo.mono hM)
    (hA.bij.injOn.mono hM) (fun w hw => hDH (connectedComponentIn_subset _ _ (hA.bij.mapsTo (hM hw))).1)
    (g := fun z => -s * ω z) (g' := fun z => -s * (ω z - j * fullTurn))
    (continuousOn_const.mul (hω.1.mono hM)) c₀ (-s * (j * fullTurn)) (fun z _ => by simp only; ring) h
  refine h3.trans ?_
  congr 1; ring

end Push

theorem push_zero (hR : Room W e p a τ t f) (hS : Spot W p a τ t F σ) (hN : N.valid) (hA : Ahead D W u N E p τ χ a t) :
    (inv f ∘ χ) 0 = 0 := by
  show inv f (χ 0) = 0
  rw [ahead_zero hS hN hA, ← hR.zero, hR.inv_map (mem_clH.2 (by simp))]

/-- **The first line is on the side `e.opp`.** -/
theorem side_eq (hR : Room W e p a τ t f) (hS : Spot W p a τ t F σ) (hs : cellOf D W u ⊆ f '' H) (hN : N.valid)
    (hA : Ahead D W u N E p τ χ a t) : E = e.opp := by
  have hmono := wall_mono hN (push_cont hR hs hA hN) fun x hx => push_flat hR hs hA hN hx
  have h00 := push_zero hR hS hN hA
  obtain ⟨x, hx, hx'⟩ := hA.ahead
  obtain ⟨y, hy, hy'⟩ := hR.ahead
  have h0 := zero_mem_Ioo hN.2.2.1
  obtain ⟨r, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ :=
    ((hx'.and hy').and (hx.eventually (Ioo_mem_nhds h0.1 h0.2))).exists.imp fun r h => (⟨h.1.1, h.1.2, h.2⟩ : _ ∧ _ ∧ _)
  have h6 : (inv f ∘ χ) (x r) = (y r : ℂ) := by
    show inv f (χ (x r)) = _
    rw [h2, ← h4, hR.inv_map (mem_clH.2 (by simp))]
  have h0' : (0 : ℝ) ∈ N.outer.flat := Ioo_subset_Icc_self h0
  have h5' : x r ∈ N.outer.flat := Ioo_subset_Icc_self h5
  have h00' : ((inv f ∘ χ) ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, h00]; rfl
  have h6' : ((inv f ∘ χ) (x r)).re = y r := by rw [h6]; simp
  have k1 : 0 < E.sign * x r := h1
  have k2 : 0 < e.opp.sign * y r := h3
  rcases lt_trichotomy (x r) 0 with h | h | h
  · have h7 := hmono h5' h0' h
    simp only [h6', h00'] at h7
    cases E <;> cases e <;> simp [Side.sign, Side.opp] at k1 k2 ⊢ <;> linarith
  · rw [h, mul_zero] at k1; exact absurd k1 (lt_irrefl _)
  · have h7 := hmono h0' h5' h
    simp only [h6', h00'] at h7
    cases E <;> cases e <;> simp [Side.sign, Side.opp] at k1 k2 ⊢ <;> linarith

/-- **The chart ahead is a normalized chart inside the room behind the contact.** -/
theorem enter (hR : Room W e p a τ t f) (hS : Spot W p a τ t F σ) (hD : IsOpen D) (hDH : D ⊆ H) (hN : N.valid)
    (hA : Ahead D W u N E p τ χ a t) :
    E = e.opp ∧ ∃ z ∈ H, f z = u ∧ ∃ B : ℂ → ℂ, (∀ y ∈ closure (points N.outer.inside), f (B y) = χ y) ∧
      ∀ α ω : ℂ → ℝ, Lift H f α → Lift H χ ω → ∃ β : ℂ → ℝ, Inlay N (H ∩ f ⁻¹' D) z B β ∧
        ∀ (s c₀ : ℝ) (h : HField), ∃ c : ℝ, coordField N.middle.inside B β s (coordField hWin f α s (shift h c₀)) =
          shift (coordField N.middle.inside χ ω s h) c := by
  have hs := cell_sub hR hS hD hDH hN hA
  obtain ⟨hz, hzu⟩ := push_eq hR hs hA I_mem
  rw [hA.base] at hz hzu
  refine ⟨side_eq hR hS hs hN hA, inv f u, hz, hzu, inv f ∘ χ, fun y hy => inv_eq (outer_image hR hs hA hN hy),
    fun α ω hα hω => ?_⟩
  obtain ⟨j, hI⟩ := exists_inlay hR hs hA hN (push_zero hR hS hN hA) hα hω
  exact ⟨_, hI, fun s c₀ h => ⟨_, inlay_field hR hs hA hDH hN hα hω j s c₀ h⟩⟩

/-- **A strand which leaves the real line at once lands.** -/
theorem lands_of {c : Curve} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c)
    (hc : ∃ᶠ r in 𝓝[>] (0 : ℝ), value (c.run r) ∈ H) (hR : Room W e p a τ t f) (hS : Spot W p a τ t F σ) (hD : IsOpen D)
    (hDH : D ⊆ H) (hN : N.valid) (hA : Ahead D W u N E p τ χ a t) : Lands D W u N E p τ χ := by
  have hs := cell_sub hR hS hD hDH hN hA
  have h00 := push_zero hR hS hN hA
  obtain ⟨δ, hF⟩ := push_flat hR hs hA hN (zero_mem_Ioo hN.2.2.1)
  obtain ⟨ε, hε, hK⟩ := outer_ball hN
  obtain ⟨ρ, hρ, k1, k2, k3, k5, k4⟩ := hB.clock
  have h5 : ∀ᶠ v in 𝓝[>] τ, v ∈ Ioo τ 1 := Ioo_mem_nhdsGT hτ.2
  have h6 : Tendsto ρ (𝓝[>] τ) (𝓝[>] 0) := by
    have h7 := (hρ τ ⟨le_rfl, hτ.2⟩).tendsto
    rw [k2] at h7
    refine tendsto_nhdsWithin_iff.2 ⟨h7.mono_left ?_, ?_⟩
    · rw [← nhdsWithin_Ioo_eq_nhdsGT hτ.2]
      exact nhdsWithin_mono _ Ioo_subset_Ico_self
    · filter_upwards [h5] with v hv using (clock_mem k1 k2 k3 hv).1
  have h8 : Tendsto (fun v => value (c.run (ρ v))) (𝓝[>] τ) (𝓝 0) := by
    have h9 := (N17_2Window.continuous_run c).tendsto 0 |>.comp (h6.mono_right nhdsWithin_le_nhds)
    rw [show c.run 0 = pt 0 from hB.chord.2.1] at h9
    exact (N1_1.continuousAt_value 0).tendsto.comp h9
  -- the preimages of the strand in the chart ahead
  have key : ∀ δ' > 0, ∀ᶠ v in 𝓝[>] τ, ∃ z ∈ ball (0 : ℂ) δ', 0 ≤ z.im ∧ χ z = p v ∧
      (value (c.run (ρ v)) ∈ H → 0 < z.im) := fun δ' hδ' => by
    have h9 := base_open hF (lt_min hδ' hε)
    have h10 : (inv f ∘ χ) ((0 : ℝ) : ℂ) = 0 := by rw [Complex.ofReal_zero]; exact h00
    rw [h10] at h9
    filter_upwards [h8.eventually h9, h5] with v h11 hv
    have h12 := (point hB (clock_mem k1 k2 k3 hv)).2
    obtain ⟨z, g1, g2, g3, g4⟩ := h11 (mem_clH.1 h12)
    rw [Complex.ofReal_zero] at g1
    have g5 := hK z (ball_subset_ball (min_le_right _ _) g1) g2
    refine ⟨z, ball_subset_ball (min_le_left _ _) g1, g2, ?_, g4⟩
    rw [k4 v ⟨hv.1.le, hv.2⟩, ← g3]
    exact (inv_eq (outer_image hR hs hA hN g5)).symm
  let y : ℝ → ℂ := fun v => Classical.epsilon fun z => z ∈ ball (0 : ℂ) ε ∧ 0 ≤ z.im ∧ χ z = p v
  have hy : ∀ {v : ℝ} {z : ℂ}, z ∈ ball (0 : ℂ) ε → 0 ≤ z.im → χ z = p v → y v = z := fun {v z} h1 h2 h3 => by
    have h4 : y v ∈ ball (0 : ℂ) ε ∧ 0 ≤ (y v).im ∧ χ (y v) = p v :=
      Classical.epsilon_spec (p := fun z => z ∈ ball (0 : ℂ) ε ∧ 0 ≤ z.im ∧ χ z = p v) ⟨z, h1, h2, h3⟩
    exact hA.inj (hK _ h4.1 h4.2.1) (hK _ h1 h2) (h4.2.2.trans h3.symm)
  refine ⟨hA.holo, hA.bij, hA.base, hA.cont, hA.inj, hA.maps, hA.wall, hA.back, ⟨y, ?_, ?_⟩, ?_⟩
  · refine Metric.tendsto_nhds.2 fun δ' hδ' => ?_
    filter_upwards [key _ (lt_min hδ' hε)] with v hv
    obtain ⟨z, g1, g2, g3, -⟩ := hv
    rw [hy (ball_subset_ball (min_le_right _ _) g1) g2 g3]
    exact ball_subset_ball (min_le_left _ _) g1
  · filter_upwards [key _ hε] with v hv
    obtain ⟨z, g1, g2, g3, -⟩ := hv
    rw [hy g1 g2 g3]
    exact ⟨mem_clH.2 g2, g3⟩
  · -- the strand is off the real line at arbitrarily small times
    have h9 : ∃ᶠ v in 𝓝[>] τ, value (c.run (ρ v)) ∈ H := by
      rw [frequently_iff]
      intro U hU
      obtain ⟨τ₁, h10, h11⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hτ.2).1 hU
      set τ₂ := min τ₁ ((τ + 1) / 2) with hτ₂
      have h12 : τ < τ₂ := lt_min h10 (by linarith [hτ.2])
      have h13 : τ₂ < 1 := (min_le_right _ _).trans_lt (by linarith [hτ.2])
      have h14 : 0 < ρ τ₂ := k2 ▸ k1 ⟨le_rfl, hτ.2⟩ ⟨h12.le, h13⟩ h12
      obtain ⟨r, hr, hr'⟩ := (hc.and_eventually (Ioo_mem_nhdsGT h14)).exists
      obtain ⟨v, h15, h16⟩ := intermediate_value_Ioo h12.le (hρ.mono fun v hv => ⟨hv.1, hv.2.trans_lt h13⟩)
        (show r ∈ Ioo (ρ τ) (ρ τ₂) by rw [k2]; exact hr')
      exact ⟨v, h11 ⟨h15.1, h15.2.trans_le (min_le_left _ _)⟩, by rw [h16]; exact hr⟩
    refine (h9.and_eventually (key _ hε)).mono fun v ⟨h10, z, g1, g2, g3, g4⟩ => ?_
    rw [← g3]
    exact hA.bij.mapsTo (g4 h10)

end IGBlueprint.Lib.N28_2P9
