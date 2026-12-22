import IGBlueprint.Lib.N28_2P2Def
import IGBlueprint.Lib.N28_2P2bBase
import IGBlueprint.Lib.N29_8Lens
import IGBlueprint.Lib.N4_1ChainJordan
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N37_3G1

/-!
# Node 28.2, piece P2b: the cell behind a landing, in the chart behind the landing

The chart `f` behind a landing (`Behind`) has a continuous inverse `inv f` on the closed image. The cell in which the
path enters lies in the image (`cell_sub`), and `inv f ∘ χ` is the normalized map onto the component of its preimage
(`cell_image`, `push_cont`, `push_real`, `push_zero`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P2b

variable {W : Set ℂ} {p : ℝ → ℂ} {τ : ℝ} {f : ℂ → ℂ} {c : Curve}

theorem clH : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0

/-- The chart as a map of the closed half-plane is a closed embedding. -/
theorem emb (hB : Behind W p τ f c) : IsClosedEmbedding ((closure H).domRestrict f) := by
  have hc : Continuous ((closure H).domRestrict f) := continuousOn_iff_continuous_domRestrict.1 hB.cont
  have h1 : Tendsto ((closure H).domRestrict f) (cocompact _) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
    refine hB.far.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun x => x.2)⟩)
    rw [Metric.cobounded_eq_cocompact]
    exact isClosed_closure.isClosedEmbedding_subtypeVal.tendsto_cocompact
  have h2 : IsProperMap ((closure H).domRestrict f) := isProperMap_iff_tendsto_cocompact.2 ⟨hc, h1⟩
  exact .of_continuous_injective_isClosedMap hc (injOn_iff_injective.1 hB.inj) h2.isClosedMap

theorem closed_image (hB : Behind W p τ f c) : IsClosed (f '' closure H) := by
  rw [← range_domRestrict]; exact (emb hB).isClosed_range

/-- The inverse of the chart on the closed image. -/
def inv (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f (closure H)

theorem inv_mem {q : ℂ} (hq : q ∈ f '' closure H) : inv f q ∈ closure H := Function.invFunOn_mem hq
theorem inv_eq {q : ℂ} (hq : q ∈ f '' closure H) : f (inv f q) = q := Function.invFunOn_eq hq
theorem inv_map (hB : Behind W p τ f c) {w : ℂ} (hw : w ∈ closure H) : inv f (f w) = w :=
  hB.inj (inv_mem ⟨w, hw, rfl⟩) hw (inv_eq ⟨w, hw, rfl⟩)

theorem inv_cont (hB : Behind W p τ f c) : ContinuousOn (inv f) (f '' closure H) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun q : f '' closure H => (⟨inv f q, inv_mem q.2⟩ : closure H) := by
    refine (emb hB).isInducing.continuous_iff.2 ?_
    refine continuous_subtype_val.congr fun q => ?_
    exact (inv_eq q.2).symm
  exact continuous_subtype_val.comp h1

theorem injH (hB : Behind W p τ f c) : InjOn f H := hB.inj.mono subset_closure

theorem inv_back (hB : Behind W p τ f c) {q : ℂ} (hq : q ∈ f '' H) : inv f q = back f q := by
  obtain ⟨w, hw, rfl⟩ := hq
  rw [(inv_map hB) (subset_closure hw), back_map (injH hB) hw]

/-- A point of the path after the landing. -/
theorem point (hB : Behind W p τ f c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    c.run t = pt (value (c.run t)) ∧ value (c.run t) ∈ closure H := by
  have h1 : c.run t ≠ pole := fun h => by
    have h2 : c.run t = c.run 1 := h.trans hB.chord.2.2.1.symm
    exact absurd (hB.chord.1 ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ h2) ht.2.ne
  have h2 : c.run t ∈ closure half := hB.chord.2.2.2 ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  revert h1 h2
  induction c.run t using OnePoint.rec with
  | infty => exact fun h => absurd rfl h
  | coe z =>
    refine fun _ h2 => ⟨rfl, ?_⟩
    rw [clH]; exact N1_1.mem_closure_half h2

theorem clock_mem {ρ : ℝ → ℝ} (h1 : StrictMonoOn ρ (Ico τ 1)) (h2 : ρ τ = 0) (h3 : ∀ t ∈ Ico τ 1, ρ t < 1)
    {t : ℝ} (ht : t ∈ Ioo τ 1) : ρ t ∈ Ioo (0 : ℝ) 1 :=
  ⟨h2 ▸ h1 ⟨le_rfl, ht.1.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ ht.1, h3 t ⟨ht.1.le, ht.2⟩⟩

variable {D : Set ℂ} {u : ℂ} {N : Nest} {e : Side} {χ : ℂ → ℂ}

theorem I_mem : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp

theorem cell_sub_diff : cellOf D W u ⊆ D \ W := connectedComponentIn_subset _ _

theorem open_image (hB : Behind W p τ f c) : IsOpen (f '' H) := by
  have hi := injH hB
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hne : deriv f w ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn N28_2FinPer.isOpen_H hB.holo hi hw
  have hst : HasStrictDerivAt f (deriv f w) w :=
    (hB.holo.analyticAt (N28_2FinPer.isOpen_H.mem_nhds hw)).hasStrictDerivAt
  rw [← hst.map_nhds_eq hne]
  exact image_mem_map (N28_2FinPer.isOpen_H.mem_nhds hw)

/-- **The cell which the path enters lies behind the landing.** -/
theorem cell_sub (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hL : Lands D W u N e p τ χ) :
    cellOf D W u ⊆ f '' H := by
  refine N29_8Lens.sub_of_frontier isPreconnected_connectedComponentIn ?_ ?_
  · obtain ⟨ρ, -, h1, h2, h3, -, h4⟩ := hB.clock
    have h5 : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioo τ 1 := Ioo_mem_nhdsGT hτ.2
    obtain ⟨t, h6, h7⟩ := (hL.enters.and_eventually h5).exists
    obtain ⟨-, h8⟩ := (point hB) (clock_mem h1 h2 h3 h7)
    have h9 : p t = f (value (c.run (ρ t))) := h4 t ⟨h7.1.le, h7.2⟩
    refine ⟨p t, h6, value (c.run (ρ t)), ?_, h9.symm⟩
    have h10 := cell_sub_diff h6
    rw [clH] at h8
    refine lt_of_le_of_ne (show 0 ≤ (value (c.run (ρ t))).im from h8) fun h0 => ?_
    have h11 : value (c.run (ρ t)) = ((value (c.run (ρ t))).re : ℂ) := Complex.ext rfl (by simpa using h0.symm)
    rw [h9, h11] at h10
    rcases hB.rim (value (c.run (ρ t))).re with h | h
    · exact h10.2 h
    · exact (hDH h10.1).ne' h
  · rw [disjoint_left]
    intro q hq hq'
    have h1 := cell_sub_diff hq
    rw [(open_image hB).frontier_eq] at hq'
    have h2 : q ∈ f '' closure H := closure_minimal (image_mono subset_closure) (closed_image hB) hq'.1
    obtain ⟨w, hw, rfl⟩ := h2
    rw [clH] at hw
    have h0 : w.im = 0 := by
      by_contra h
      exact hq'.2 ⟨w, lt_of_le_of_ne hw (Ne.symm h), rfl⟩
    have h11 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
    rw [h11] at h1
    rcases hB.rim w.re with h | h
    · exact h1.2 h
    · exact (hDH h1.1).ne' h

/-- **The cell in the chart.** -/
theorem cell_image (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hL : Lands D W u N e p τ χ) :
    connectedComponentIn (H ∩ f ⁻¹' D) (inv f u) = inv f '' cellOf D W u := by
  have hs := cell_sub hτ hB hDH hL
  have hu : u ∈ cellOf D W u := hL.base ▸ hL.bij.mapsTo I_mem
  have hsc : cellOf D W u ⊆ f '' closure H := hs.trans (image_mono subset_closure)
  have hm : ∀ q ∈ cellOf D W u, inv f q ∈ H ∩ f ⁻¹' D := fun q hq => by
    refine ⟨by rw [inv_back hB (hs hq)]; exact back_mem (hs hq), ?_⟩
    show f (inv f q) ∈ D
    rw [inv_eq (hsc hq)]; exact (cell_sub_diff hq).1
  have hz := hm u hu
  refine Subset.antisymm ?_ ?_
  · have hcs := connectedComponentIn_subset (H ∩ f ⁻¹' D) (inv f u)
    have h1 : f '' connectedComponentIn (H ∩ f ⁻¹' D) (inv f u) ⊆ cellOf D W u := by
      refine IsPreconnected.subset_connectedComponentIn ?_ ⟨_, mem_connectedComponentIn hz, inv_eq (hsc hu)⟩ ?_
      · exact isPreconnected_connectedComponentIn.image _
          (hB.cont.mono (hcs.trans (inter_subset_left.trans subset_closure)))
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨(hcs hw).2, hB.off w (hcs hw).1⟩
    exact fun w hw => ⟨f w, h1 ⟨w, hw, rfl⟩, (inv_map hB) (subset_closure (hcs hw).1)⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨u, hu, rfl⟩ ?_
    · exact isPreconnected_connectedComponentIn.image _ ((inv_cont hB).mono hsc)
    · rintro _ ⟨q, hq, rfl⟩; exact hm q hq

/-! ### The normalized map -/

theorem outer_subH (hN : N.valid) : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1

/-- The chart of the closed outer cap has values in the closed image. -/
theorem outer_image (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hN : N.valid)
    (hL : Lands D W u N e p τ χ) : MapsTo χ (closure (points N.outer.inside)) (f '' closure H) := by
  intro z hz
  have h1 : χ z ∈ closure (χ '' points N.outer.inside) :=
    (hL.cont z hz).mono subset_closure |>.mem_closure_image hz
  refine closure_minimal ?_ (closed_image hB) h1
  rintro _ ⟨w, hw, rfl⟩
  exact image_mono subset_closure (cell_sub hτ hB hDH hL (hL.bij.mapsTo (outer_subH hN hw)))

theorem push_eq (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hL : Lands D W u N e p τ χ) {z : ℂ}
    (hz : z ∈ H) : inv f (χ z) ∈ H ∧ f (inv f (χ z)) = χ z := by
  have h1 := cell_sub hτ hB hDH hL (hL.bij.mapsTo hz)
  exact ⟨by rw [inv_back hB h1]; exact back_mem h1, inv_eq (image_mono subset_closure h1)⟩

theorem push_holo (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hL : Lands D W u N e p τ χ) :
    DifferentiableOn ℂ (inv f ∘ χ) H := by
  have h1 : MapsTo χ H (f '' H) := fun z hz => cell_sub hτ hB hDH hL (hL.bij.mapsTo hz)
  exact ((back_diff hB.holo (injH hB)).comp hL.holo h1).congr fun z hz => inv_back hB (h1 hz)

theorem push_bij (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hL : Lands D W u N e p τ χ) :
    BijOn (inv f ∘ χ) H (connectedComponentIn (H ∩ f ⁻¹' D) (inv f u)) := by
  rw [cell_image hτ hB hDH hL]
  refine ⟨fun z hz => ⟨χ z, hL.bij.mapsTo hz, rfl⟩, fun z hz w hw he => hL.bij.injOn hz hw ?_, ?_⟩
  · have h1 : f (inv f (χ z)) = f (inv f (χ w)) := congrArg f he
    rwa [(push_eq hτ hB hDH hL hz).2, (push_eq hτ hB hDH hL hw).2] at h1
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hL.bij.surjOn hq
    exact ⟨z, hz, rfl⟩

theorem push_cont (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hN : N.valid)
    (hL : Lands D W u N e p τ χ) : ContinuousOn (inv f ∘ χ) (closure (points N.outer.inside)) :=
  (inv_cont hB).comp hL.cont (outer_image hτ hB hDH hN hL)

theorem push_inj (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hN : N.valid)
    (hL : Lands D W u N e p τ χ) : InjOn (inv f ∘ χ) (closure (points N.outer.inside)) := fun z hz w hw he => by
  have h1 : f (inv f (χ z)) = f (inv f (χ w)) := congrArg f he
  rw [inv_eq (outer_image hτ hB hDH hN hL hz), inv_eq (outer_image hτ hB hDH hN hL hw)] at h1
  exact hL.inj hz hw h1

theorem push_real (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hDH : D ⊆ H) (hN : N.valid)
    (hL : Lands D W u N e p τ χ) {x : ℝ} (hx : x ∈ N.outer.flat) : ((inv f ∘ χ) x).im = 0 := by
  have h1 := outer_image hτ hB hDH hN hL (N37_3.mem_closure_points hN.2.2.1 hx)
  have h2 := inv_mem h1
  rw [clH] at h2
  by_contra h
  refine hB.off _ (lt_of_le_of_ne h2 (Ne.symm h)) ?_
  show f (inv f (χ x)) ∈ W
  rw [inv_eq h1]; exact hL.wall x hx

/-- Near a base point the closed half-plane is contained in the closed cap. -/
theorem base_ball {A : Cap} (hA : A.valid) {x : ℝ} (hx : x ∈ Ioo A.l A.r) :
    ∃ ε > 0, (∀ w ∈ ball (x : ℂ) ε, 0 < w.im → w ∈ points A.inside) ∧
      ∀ w ∈ ball (x : ℂ) ε, 0 ≤ w.im → w ∈ closure (points A.inside) := by
  obtain ⟨ε, hε, h1, h2⟩ := N4_1.nhd_inside hA (Ioo_subset_Icc_self hx) fun h => by
    rcases N4_1Chain.real_edge hA h with h | h
    · exact hx.1.ne' h
    · exact hx.2.ne h
  refine ⟨ε, hε, fun w hw h0 => N4_1Chain.mem_onSphere.1 (h1 w hw h0), fun w hw h0 => ?_⟩
  rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
  exact h2 w hw h0

theorem zero_mem_Ioo {A : Cap} (hA : A.valid) : (0 : ℝ) ∈ Ioo A.l A.r := ⟨hA.1, hA.2.1⟩

/-- **The landing point is the root of the chord.** -/
theorem push_zero (hτ : τ ∈ Ioo (0 : ℝ) 1) (hB : Behind W p τ f c) (hN : N.valid) (hL : Lands D W u N e p τ χ) :
    (inv f ∘ χ) 0 = 0 := by
  have h0 := zero_mem_Ioo hN.2.2.1
  have h0K : (0 : ℂ) ∈ closure (points N.outer.inside) := by
    have := N37_3.mem_closure_points hN.2.2.1 (Ioo_subset_Icc_self h0); simpa using this
  have h0H : (0 : ℂ) ∈ closure H := by rw [clH]; show (0 : ℝ) ≤ (0 : ℂ).im; simp
  suffices h : χ 0 = f 0 by show inv f (χ 0) = 0; rw [h, (inv_map hB) h0H]
  -- the limit in the chart of the cell
  have h1 : Tendsto p (𝓝[>] τ) (𝓝 (χ 0)) := by
    obtain ⟨y, hy, hy'⟩ := hL.fwd
    obtain ⟨ε, hε, -, h2⟩ := base_ball hN.2.2.1 h0
    have h3 : Tendsto y (𝓝[>] τ) (𝓝[closure (points N.outer.inside)] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hy, ?_⟩
      filter_upwards [hy', hy.eventually (ball_mem_nhds 0 hε)] with t h4 h5
      refine h2 _ (by simpa using h5) ?_
      have := h4.1; rw [clH] at this; exact this
    refine ((hL.cont 0 h0K).tendsto.comp h3).congr' ?_
    filter_upwards [hy'] with t h4 using h4.2
  -- the limit in the chart behind the landing
  have h2 : Tendsto p (𝓝[>] τ) (𝓝 (f 0)) := by
    obtain ⟨ρ, hρ, k1, k2, k3, -, k4⟩ := hB.clock
    have h5 : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioo τ 1 := Ioo_mem_nhdsGT hτ.2
    have h6 : Tendsto ρ (𝓝[>] τ) (𝓝 0) := by
      have h7 := (hρ τ ⟨le_rfl, hτ.2⟩).tendsto
      rw [k2] at h7
      refine h7.mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsGT hτ.2]
      exact nhdsWithin_mono _ Ioo_subset_Ico_self
    have hs : c.run 0 = pt 0 := hB.chord.2.1
    have h7 : Tendsto (fun t => value (c.run (ρ t))) (𝓝[>] τ) (𝓝 0) := by
      have h8 := (N17_2Window.continuous_run c).tendsto 0 |>.comp h6
      rw [hs] at h8
      exact (N1_1.continuousAt_value 0).tendsto.comp h8
    have h8 : Tendsto (fun t => value (c.run (ρ t))) (𝓝[>] τ) (𝓝[closure H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h7, ?_⟩
      filter_upwards [h5] with t ht using ((point hB) (clock_mem k1 k2 k3 ht)).2
    refine ((hB.cont 0 h0H).tendsto.comp h8).congr' ?_
    filter_upwards [h5] with t ht using (k4 t ⟨ht.1.le, ht.2⟩).symm
  exact tendsto_nhds_unique h1 h2

end IGBlueprint.Lib.N28_2P2b
