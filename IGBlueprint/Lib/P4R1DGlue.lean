import IGBlueprint.Lib.P4R1DBank
import IGBlueprint.Lib.PrintedP4OneSidedMany
import IGBlueprint.Lib.PrintedR1DCollar

/-!
# Two means with the same boundary values agree off the lines

Two harmonic functions of logarithmic growth, which have the same limits in every side chart of the
lines and on the real line, agree on the complement of the lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal Real
open IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.Lib.P4R1D

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV QuantumZipper

/-! ### The components of the lines and the real line -/

/-- The real line and finitely many connected sets, each of which meets the real line or is compact
with two points, have finitely many components, and those off the real line are compact. -/
theorem components_of_traces {ι : Type*} [Finite ι] {S : ι → Set ℂ} {F : Set ℂ} (hF : IsClosed F)
    (hFS : F = (⋃ j, S j) ∪ range Complex.ofReal) (hc : ∀ j, IsPreconnected (S j))
    (h : ∀ j, (∃ x : ℝ, (x : ℂ) ∈ S j) ∨ (IsCompact (S j) ∧ (S j).Nontrivial)) :
    (connectedComponentIn F '' F).Finite ∧
      ∀ a ∈ F, a ∉ connectedComponentIn F 0 →
        IsCompact (connectedComponentIn F a) ∧ (connectedComponentIn F a).Nontrivial := by
  have hR : range Complex.ofReal ⊆ F := hFS ▸ subset_union_right
  have hSF : ∀ j, S j ⊆ F := fun j => hFS ▸ (subset_iUnion S j).trans subset_union_left
  have h0R : (0 : ℂ) ∈ range Complex.ofReal := ⟨0, Complex.ofReal_zero⟩
  have hR0 : range Complex.ofReal ⊆ connectedComponentIn F 0 :=
    (isPreconnected_range Complex.continuous_ofReal).subset_connectedComponentIn h0R hR
  have hSc : ∀ j, ∀ a ∈ S j, S j ⊆ connectedComponentIn F a := fun j a ha =>
    (hc j).subset_connectedComponentIn ha (hSF j)
  -- a set which meets the real line lies in the component of `0`
  have hreal : ∀ j, (∃ x : ℝ, (x : ℂ) ∈ S j) → ∀ a ∈ S j,
      connectedComponentIn F a = connectedComponentIn F 0 := by
    rintro j ⟨x, hx⟩ a ha
    have h1 : (x : ℂ) ∈ connectedComponentIn F a := hSc j a ha hx
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq (hR0 ⟨x, rfl⟩)]
  refine ⟨?_, fun a ha ha0 => ?_⟩
  · have hfin : (insert (connectedComponentIn F 0)
        (⋃ j, connectedComponentIn F '' S j)).Finite := by
      refine (finite_iUnion fun j => ?_).insert _
      refine Set.Subsingleton.finite ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
      exact connectedComponentIn_eq (hSc j a ha ha')
    refine hfin.subset ?_
    rintro _ ⟨a, ha, rfl⟩
    rcases (hFS ▸ ha : a ∈ (⋃ j, S j) ∪ range Complex.ofReal) with h1 | h1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      exact mem_insert_of_mem _ (mem_iUnion.2 ⟨j, a, hj, rfl⟩)
    · rw [← connectedComponentIn_eq (hR0 h1)]
      exact mem_insert _ _
  have hnot : a ∉ range Complex.ofReal := fun h1 => ha0 (hR0 h1)
  have haS : a ∈ ⋃ j, S j := (hFS ▸ ha : a ∈ (⋃ j, S j) ∪ range Complex.ofReal).resolve_right hnot
  obtain ⟨j, hj⟩ := mem_iUnion.1 haS
  have hne : ∀ i, ∀ b ∈ S i, b ∈ connectedComponentIn F a →
      IsCompact (S i) ∧ (S i).Nontrivial := by
    intro i b hb hba
    refine (h i).resolve_left fun hx => ha0 ?_
    have h1 : connectedComponentIn F a = connectedComponentIn F 0 := by
      rw [connectedComponentIn_eq hba, hreal i hx b hb]
    exact h1 ▸ mem_connectedComponentIn ha
  refine ⟨?_, (hne j a hj (mem_connectedComponentIn ha)).2.mono (hSc j a hj)⟩
  have hcl : IsClosed (connectedComponentIn F a) := by
    refine isClosed_of_closure_subset ?_
    refine (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn ha)) ?_
    exact hF.closure_subset_iff.2 (connectedComponentIn_subset _ _)
  have hK : IsCompact (⋃ i : {i // IsCompact (S i)}, S i.1) := isCompact_iUnion fun i => i.2
  refine hK.of_isClosed_subset hcl fun b hb => ?_
  have hbF : b ∈ F := connectedComponentIn_subset _ _ hb
  rcases (hFS ▸ hbF : b ∈ (⋃ j, S j) ∪ range Complex.ofReal) with h1 | h1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨⟨i, (hne i b hi hb).1⟩, hi⟩
  · exact absurd (show a ∈ connectedComponentIn F 0 by
      have h2 : connectedComponentIn F a = connectedComponentIn F 0 := by
        rw [connectedComponentIn_eq hb, ← connectedComponentIn_eq (hR0 h1)]
      exact h2 ▸ mem_connectedComponentIn ha) ha0

/-! ### One side chart -/

/-- Two means with the same chart condition along `c` have the same limit at a boundary point which
a side chart of `c` reaches. -/
theorem tendsto_sub_of_chartAt {k : ℝ} {M M' : HField} {c : Passage} {T : Set ℝ} {O V : Set ℂ}
    (hOH : O ⊆ H) (hVO : V ⊆ O) {v v' : ℂ → ℝ}
    (hv : Harmonic O v) (hr : Represents M O v)
    (hlog : ∃ C, ∀ z ∈ O, |v z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z Oᶜ)))
    (hv' : Harmonic O v') (hr' : Represents M' O v')
    (hlog' : ∃ C, ∀ z ∈ O, |v' z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z Oᶜ)))
    (hb : ∀ r ∈ T, BankedIn k M c O r ∧ BankedIn k M' c O r)
    {g : ℂ → ℂ} {D : Set ℂ} {ξ p : ℂ} {W : Set ℂ} (hc : ChartInAt c T V g D ξ p W)
    (hW : ∀ᶠ ζ in 𝓝[D] ξ, g ζ ∈ W) :
    Tendsto (fun ζ => v (g ζ) - v' (g ζ)) (𝓝[D] ξ) (𝓝 0) := by
  obtain ⟨σ, r₀, r, Φ, L, α, ρ, sc, hΦ, hr₀, -, hWΦ, hinv⟩ := hc
  have hΦO : MapsTo Φ (halfDisk r) O := hΦ.mono_right hVO
  obtain ⟨r₁, hr₁, h1⟩ := lim_side_chart hOH hv hr hlog sc hΦO (hb r₀ hr₀).1
  obtain ⟨r₂, hr₂, h2⟩ := lim_side_chart hOH hv' hr' hlog' sc hΦO (hb r₀ hr₀).2
  set m := min r₁ r₂ with hm
  have hm0 : 0 < m := lt_min hr₁.1 hr₂.1
  have hx : -(m / 2) ∈ Ioo (-m) m := ⟨by linarith, by linarith⟩
  have hy : m / 2 ∈ Ioo (-m) m := ⟨by linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ Ioo (-m) m := ⟨by linarith, hm0⟩
  have hI1 : Ioo (-m) m ⊆ Ioo (-r₁) r₁ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hI2 : Ioo (-m) m ⊆ Ioo (-r₂) r₂ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hxy : -(m / 2) < m / 2 := by linarith
  have l1 := h1 _ (hI1 hx) _ (hI1 hy) hxy _ (hI1 h0)
  have l2 := h2 _ (hI2 hx) _ (hI2 hy) hxy _ (hI2 h0)
  have hd : Tendsto (fun w => v (Φ w) - v' (Φ w)) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0) := by
    have h3 := l1.sub l2
    rw [sub_self] at h3
    exact h3.congr fun w => by ring
  have hmem : ∀ᶠ ζ in 𝓝[D] ξ, Function.invFunOn Φ (halfDisk r) (g ζ) ∈ halfDisk r ∧
      Φ (Function.invFunOn Φ (halfDisk r) (g ζ)) = g ζ := hW.mono fun ζ hζ =>
    ⟨Function.invFunOn_mem (hWΦ hζ), Function.invFunOn_eq (hWΦ hζ)⟩
  have hw : Tendsto (fun ζ => Function.invFunOn Φ (halfDisk r) (g ζ)) (𝓝[D] ξ)
      (𝓝[H] ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero]
    exact tendsto_nhdsWithin_iff.2 ⟨hinv, hmem.mono fun ζ hζ => hζ.1.1⟩
  refine (hd.comp hw).congr' (hmem.mono fun ζ hζ => ?_)
  simp only [Function.comp_apply, hζ.2]

/-! ### All the charts -/

/-- **Two means with the same boundary values agree off the lines.** -/
theorem eqOn_of_collar {p q : ℕ} {k : ℝ} {b : Steps} {A : Fin q → Passage} {TA : Fin q → Set ℝ}
    {B : Fin p → Passage} {TB : Fin p → Set ℝ} {U : Set ℂ} (hUc : IsClosed U)
    (hfin : (connectedComponentIn (U ∪ range Complex.ofReal) '' (U ∪ range Complex.ofReal)).Finite)
    (hO : ∀ a ∈ U ∪ range Complex.ofReal,
      a ∉ connectedComponentIn (U ∪ range Complex.ofReal) 0 →
      IsCompact (connectedComponentIn (U ∪ range Complex.ofReal) a) ∧
        (connectedComponentIn (U ∪ range Complex.ofReal) a).Nontrivial)
    {M M' : HField} {v v' : ℂ → ℝ}
    (hv : Harmonic (H \ U) v) (hr : Represents M (H \ U) v)
    (hlog : ∃ C, ∀ z ∈ H \ U,
      |v z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z (H \ U)ᶜ)))
    (hv' : Harmonic (H \ U) v') (hr' : Represents M' (H \ U) v')
    (hlog' : ∃ C, ∀ z ∈ H \ U,
      |v' z| ≤ C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z (H \ U)ᶜ)))
    (hA : ∀ j, ∀ r ∈ TA j, BankedIn k M (A j) (H \ U) r ∧ BankedIn k M' (A j) (H \ U) r)
    (hB : ∀ i, ∀ r ∈ TB i, BankedIn k M (B i) (H \ U) r ∧ BankedIn k M' (B i) (H \ U) r)
    (hR : ∀ y : ℝ, (y : ℂ) ∉ U → y ∉ b.changes →
      Tendsto (hvalue M) (𝓝[H \ U] (y : ℂ)) (𝓝 (b.value y)) ∧
        Tendsto (hvalue M') (𝓝[H \ U] (y : ℂ)) (𝓝 (b.value y)))
    (hC : ∀ z₀ ∈ H \ U,
      ∀ a ∈ closure (connectedComponentIn (H \ U) z₀) ∩ (U ∪ range Complex.ofReal),
        CollarOneSided A TA B TB U b.changes (connectedComponentIn (H \ U) z₀)
          (connectedComponentIn (connectedComponentIn (U ∪ range Complex.ofReal) a)ᶜ z₀)) :
    EqOn v v' (H \ U) := by
  intro z₀ hz₀
  set F := U ∪ range Complex.ofReal with hFd
  have hF : IsClosed F := hUc.union Complex.isometry_ofReal.isClosedEmbedding.isClosed_range
  have hOo : IsOpen (H \ U) := (isOpen_lt continuous_const Complex.continuous_im : IsOpen H).sdiff hUc
  have hHU : H \ U ⊆ H := sdiff_subset
  set V := connectedComponentIn (H \ U) z₀ with hVd
  have hVO : V ⊆ H \ U := connectedComponentIn_subset _ _
  have hVo : IsOpen V := hOo.connectedComponentIn
  have hzV : z₀ ∈ V := mem_connectedComponentIn hz₀
  have hVF : connectedComponentIn Fᶜ z₀ = V :=
    (connectedComponentIn_upper_diff (U := U) hz₀.1 hz₀.2).symm
  have h0O : (0 : ℂ) ∉ H \ U := fun h => by
    have h1 : (0 : ℝ) < (0 : ℂ).im := h.1
    simp at h1
  have hu : HarmonicOnNhd (fun z => v z - v' z) (connectedComponentIn Fᶜ z₀) := by
    rw [hVF]
    exact (hv.mono hVO).sub (hv'.mono hVO)
  -- the distance to the boundary of the component
  have hdist : ∀ z ∈ V, 0 < infDist z (frontier V) ∧
      infDist z (frontier V) ≤ infDist z (H \ U)ᶜ := by
    intro z hz
    have hcross : ∀ y ∈ (H \ U)ᶜ, ∃ w ∈ segment ℝ z y, w ∈ frontier V := fun y hy => by
      by_contra hcon
      push Not at hcon
      have h1 := (convex_segment (𝕜 := ℝ) z y).isPreconnected.subset_of_closure_inter_subset hVo
        ⟨z, left_mem_segment _ _ _, hz⟩ fun w hw => by
          by_contra h2
          exact hcon w hw.2 (hVo.frontier_eq ▸ ⟨hw.1, h2⟩)
      exact hy (hVO (h1 (right_mem_segment _ _ _)))
    have hne : (frontier V).Nonempty := by
      obtain ⟨w, -, hw⟩ := hcross 0 h0O
      exact ⟨w, hw⟩
    refine ⟨?_, ?_⟩
    · refine (isClosed_frontier.notMem_iff_infDist_pos hne).1 fun h => ?_
      exact (hVo.frontier_eq ▸ h : z ∈ closure V \ V).2 hz
    · refine (le_infDist ⟨0, h0O⟩).2 fun y hy => ?_
      obtain ⟨w, hws, hw⟩ := hcross y hy
      refine (infDist_le_dist_of_mem hw).trans ?_
      have h1 := dist_add_dist_of_mem_segment hws
      have h2 := dist_nonneg (x := w) (y := y)
      linarith
  have hgrowth : ∃ C : ℝ, ∀ z ∈ connectedComponentIn Fᶜ z₀, |v z - v' z| ≤
      C * (1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z
        (frontier (connectedComponentIn Fᶜ z₀)))⁻¹)) := by
    obtain ⟨C, hC1⟩ := hlog
    obtain ⟨C', hC2⟩ := hlog'
    refine ⟨max C 0 + max C' 0, fun z hz => ?_⟩
    rw [hVF] at hz ⊢
    obtain ⟨hpos, hle⟩ := hdist z hz
    set X := 1 + Real.log (1 + ‖z‖) + Real.log (1 + (infDist z (frontier V))⁻¹) with hX
    set Y := 1 + Real.log (1 + ‖z‖) + Real.log (1 + 1 / infDist z (H \ U)ᶜ) with hY
    have hd0 : 0 < infDist z (H \ U)ᶜ := hpos.trans_le hle
    have hlz : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    have hY0 : 0 ≤ Y := by
      have h1 : 0 ≤ Real.log (1 + 1 / infDist z (H \ U)ᶜ) :=
        Real.log_nonneg (by linarith [(one_div_pos.2 hd0).le])
      linarith
    have hYX : Y ≤ X := by
      have h1 : 1 / infDist z (H \ U)ᶜ ≤ (infDist z (frontier V))⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hpos hle
      have h2 := Real.log_le_log (by linarith [(one_div_pos.2 hd0).le])
        (show 1 + 1 / infDist z (H \ U)ᶜ ≤ 1 + (infDist z (frontier V))⁻¹ by linarith)
      linarith
    have key : ∀ (c x : ℝ), x ≤ c * Y → x ≤ max c 0 * X := fun c x h =>
      h.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hY0).trans
        (mul_le_mul_of_nonneg_left hYX (le_max_right _ _)))
    have h1 := key C _ (hC1 z (hVO hz))
    have h2 := key C' _ (hC2 z (hVO hz))
    have h3 := abs_sub (v z) (v' z)
    rw [add_mul]
    linarith
  have h0 := eqOn_zero_of_components (F := F) (z₀ := z₀) (u := fun z => v z - v' z) hF
    subset_union_right hfin hO ?_ hz₀.1 hu hgrowth ?_
  · have h1 := h0 (hVF.symm ▸ hzV)
    exact sub_eq_zero.1 h1
  · rintro (h | ⟨x, hx⟩)
    · exact hz₀.2 h
    · have h1 : 0 < z₀.im := hz₀.1
      simp [← hx] at h1
  intro a ha D hD g hg
  rw [hVF] at ha
  obtain ⟨Q, hQ, hQξ⟩ := hC z₀ hz₀ a ha D hD g hg
  refine ⟨Q, hQ, fun ξ hξ hξQ => ?_⟩
  obtain ⟨w, hw, δ, hδ, hsub, hcase⟩ := hQξ ξ hξ hξQ
  have hev : ∀ᶠ ζ in 𝓝[D] ξ, g ζ ∈ g '' (D ∩ ball ξ δ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ hδ)]
      with ζ h1 h2
    exact mem_image_of_mem g ⟨h1, h2⟩
  rcases hcase with ⟨y, rfl, hyU, hyJ⟩ | ⟨j, hj⟩ | ⟨i, hi⟩
  · have hgO : Tendsto g (𝓝[D] ξ) (𝓝[H \ U] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hw, hev.mono fun ζ h => hVO (hsub h)⟩
    have hUH : H \ U ⊆ points hWin := hHU
    have l1 : Tendsto (fun ζ => v (g ζ)) (𝓝[D] ξ) (𝓝 (b.value y)) := by
      refine ((hR y hyU hyJ).1.comp hgO).congr' (hev.mono fun ζ h => ?_)
      exact N26_2.hvalue_eq hOo hUH hv hr (hVO (hsub h))
    have l2 : Tendsto (fun ζ => v' (g ζ)) (𝓝[D] ξ) (𝓝 (b.value y)) := by
      refine ((hR y hyU hyJ).2.comp hgO).congr' (hev.mono fun ζ h => ?_)
      exact N26_2.hvalue_eq hOo hUH hv' hr' (hVO (hsub h))
    have h1 := l1.sub l2
    rwa [sub_self] at h1
  · exact tendsto_sub_of_chartAt hHU hVO hv hr hlog hv' hr' hlog' (hA j) hj hev
  · exact tendsto_sub_of_chartAt hHU hVO hv hr hlog hv' hr' hlog' (hB i) hi hev

end IGBlueprint.Lib.P4R1D
