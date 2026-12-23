import IGBlueprint.Lib.N5_4FinComp
import IGBlueprint.Lib.N5_4FinDirect
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 5.4: the unforced corridor

`unforcedRight`: `N5_4.UnforcedRight k` for every flowing `k`. The marks of weight sum `0` at the
origin are dropped, the crosscut is turned into an arc of the plane, the tube is chosen thin
enough to miss all marks, and `land_pos` and `confined_of_land` finish.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint QuantumZipper

local notation "I" => unitInterval

/-- A crosscut from `0` to `x₀` as an arc in the plane. -/
theorem arc_of_crosscut {a : Curve} (ha : Crosscut half a) (h0 : a.start = pt 0) {x₀ : ℝ}
    (hx₀ : 0 < x₀) (h1 : a.finish = realPt x₀) :
    ∃ γ : ℝ → ℂ, Arc γ x₀ ∧ γ '' Icc 0 1 = pt ⁻¹' a.trace := by
  have hpole := N5_4.pole_notMem_trace ha h0 h1
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, pt (value (a.run u)) = a.run u := by
    intro u hu
    have h2 : a.run u ≠ pole := fun h => hpole ⟨u, hu, h⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h2
    rw [← hz]; rfl
  refine ⟨fun u => value (a.run u), ⟨?_, ?_, ?_, ?_, hx₀, ?_⟩, ?_⟩
  · refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 ?_
    exact ((N17_2Window.continuous_run a).continuousOn).congr hpt
  · intro u hu v hv huv
    refine ha.1 hu hv ?_
    rw [← hpt u hu, ← hpt v hv]
    exact congrArg pt huv
  · have : a.run 0 = pt 0 := h0
    simp only [this]; rfl
  · have : a.run 1 = realPt x₀ := h1
    simp only [this]; rfl
  · intro u hu
    obtain ⟨z, hz, hzu⟩ := ha.2.1 ⟨u, hu, rfl⟩
    show value (a.run u) ∈ H
    rw [← hzu]; exact hz
  · ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      show pt (value (a.run u)) ∈ a.trace
      rw [hpt u hu]; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, hz⟩
      exact ⟨u, hu, by show value (a.run u) = z; rw [hz]; rfl⟩

theorem positive_of {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A S : Set Ω}
    (hA : NullMeasurableSet A μ) (hpos : 0 < μ A) (h : ∀ᵐ c ∂μ, c ∈ A → c ∈ S) :
    Positive μ S := by
  have e : (A ∩ S : Set Ω) =ᵐ[μ] A := by
    filter_upwards [h] with c hc
    exact propext ⟨fun h => h.1, fun h => ⟨h, hc h⟩⟩
  obtain ⟨B, hB, hBm, hBe⟩ := (hA.congr e.symm).exists_measurable_subset_ae_eq
  refine ⟨B, hBm, fun c hc => (hB hc).2, ?_⟩
  rw [measure_congr (hBe.trans e)]
  exact hpos

/-- **The unforced corridor.** -/
theorem unforcedRight {k : ℝ} (hk : flowing k) : N5_4.UnforcedRight k := by
  intro w hw hcum J r hJ hj hr a ha h0 hfin T U hT ht hU
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  obtain ⟨x₀, hx₀J, hx₀⟩ := hfin
  have hx₀0 : 0 < x₀ := by
    have := hJ.2.2.1 hx₀J
    simpa [Side.ray, Side.sign] using this
  obtain ⟨γ, hγ, hγA⟩ := arc_of_crosscut ha h0 hx₀0 hx₀.symm
  -- the word without marks at `0`
  have hv := ready_nz hw.1
  have hlaw : chordal k (nz w) = chordal k w :=
    N14_1.chordal_eq_of_cum hk.1 hv.1 hw.1 fun d x hx => cum_nz (hcum d) hx
  have hcr : (nz w).cum .right x₀ = r := by
    rw [cum_nz (hcum _) hx₀0.le]
    have := hJ.2.2.2 x₀ hx₀J
    rwa [abs_of_pos hx₀0] at this
  -- the marks keep a distance `c₀` from `0` and `b₁` from `x₀`
  obtain ⟨c₀, hc₀, hc₀x, hlow⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ x₀ / 2 ∧
      ∀ d, ∀ p ∈ (nz w).atSide d, c₀ ≤ |p.1| := by
    obtain ⟨c, hc, h1⟩ := exists_lower ((nz w).atSide .left) fun p hp => (mem_nz.1 hp).2
    obtain ⟨c', hc', h2⟩ := exists_lower ((nz w).atSide .right) fun p hp => (mem_nz.1 hp).2
    refine ⟨min (min c c') (x₀ / 2), lt_min (lt_min hc hc') (by positivity), min_le_right _ _,
      fun d p hp => (min_le_left _ _).trans ?_⟩
    cases d
    · exact (min_le_left _ _).trans (h1 p hp)
    · exact (min_le_right _ _).trans (h2 p hp)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hJ.1 x₀ hx₀J
  set b₁ : ℝ := min (δ₀ / 2) (x₀ / 2) with hb₁
  have hb0 : 0 < b₁ := lt_min (by positivity) (by positivity)
  have hbδ : b₁ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hbx' : b₁ ≤ x₀ / 2 := min_le_right _ _
  have hbx : b₁ < x₀ := (min_le_right _ _).trans_lt (by linarith)
  have hIJ : Icc (x₀ - b₁) (x₀ + b₁) ⊆ J := fun y hy => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2])
  have hfar : ∀ d, ∀ p ∈ (nz w).atSide d, b₁ ≤ |p.1 - x₀| := by
    intro d p hp
    by_contra hlt
    have h1 := abs_lt.1 (not_le.1 hlt)
    refine Set.disjoint_left.1 hj (hIJ ⟨by linarith, by linarith⟩) ?_
    have h2 := (mem_nz.1 hp).1
    refine (N7_1H.mem_marks w p.1).2 (Or.inr ?_)
    cases d
    · exact Or.inl ⟨p, h2, rfl⟩
    · exact Or.inr ⟨p, h2, rfl⟩
  -- the tube
  set A : Set ℂ := pt ⁻¹' a.trace with hA
  have hAc : IsCompact A := N5_4.isCompact_preimage_trace (N5_4.pole_notMem_trace ha h0 hx₀.symm)
  set E : Set ℂ := {z | z.im = 0 ∧ c₀ ≤ |z.re| ∧ b₁ ≤ |z.re - x₀|} with hE
  have hEc : IsClosed E := (isClosed_eq Complex.continuous_im continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_re.abs).inter
      (isClosed_le continuous_const (Complex.continuous_re.sub continuous_const).abs))
  have hAE : A ⊆ (pt ⁻¹' T) ∩ Eᶜ := by
    intro z hz
    refine ⟨ht hz, fun hzE => ?_⟩
    rw [← hγA] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rcases hu.1.lt_or_eq with h1 | h1
    · rcases hu.2.lt_or_eq with h2 | h2
      · exact (show 0 < (γ u).im from hγ.mem ⟨h1, h2⟩).ne' hzE.1
      · have := hzE.2.2
        rw [h2, hγ.one, Complex.ofReal_re, sub_self, abs_zero] at this
        linarith
    · have := hzE.2.1
      rw [← h1, hγ.zero, Complex.zero_re, abs_zero] at this
      linarith
  obtain ⟨δ, hδ, hδV⟩ := hAc.exists_cthickening_subset_open
    ((hT.preimage OnePoint.continuous_coe).inter hEc.isOpen_compl) hAE
  set T' : Set ℂ := thickening δ A with hT'
  have hclV : closure T' ⊆ (pt ⁻¹' T) ∩ Eᶜ :=
    (closure_thickening_subset_cthickening δ A).trans hδV
  have hnot : ∀ x : ℝ, c₀ ≤ |x| → b₁ ≤ |x - x₀| → ((x : ℝ) : ℂ) ∉ T' := fun x h1 h2 h3 =>
    (hclV (subset_closure h3)).2 ⟨by simp, by simpa using h1, by simpa using h2⟩
  have hTb : Bornology.IsBounded T' := hAc.isBounded.thickening
  have hpos := land_pos hk hr hv hγ isOpen_thickening hTb
    (hγA.subset.trans (self_subset_thickening hδ A))
    (fun d p hp => hnot _ (hlow d p hp) (hfar d p hp)) hb0 hbx
    (hnot _ (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [show x₀ - b₁ - x₀ = -b₁ by ring, abs_neg, abs_of_pos hb0]))
    (hnot _ (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [show x₀ + b₁ - x₀ = b₁ by ring, abs_of_pos hb0])) hcr
  rw [hlaw] at hpos
  have hgap := ae_gap hk hv hc₀ hlow
  rw [hlaw] at hgap
  have hroot := N4_5ZY.ae_rooted_noPole hk' hw
  refine positive_of (nullMeasurableSet_land isCompact_Icc (nonempty_Icc.2 (by linarith))
    (fun h => by linarith [h.1]) hTb.isCompact_closure (hroot.mono fun c hc => hc.1)) hpos ?_
  filter_upwards [hroot, N3_2.ae_trace hk.1 hw.1, ae_noReturn hk hw, hgap] with c h1 h2 h3 h4 hc
  refine confined_of_land h1.1 h2 h3 h4 hbx hIJ (fun z hz => (hclV hz).1) (fun z hz him => ?_) hc
  by_contra hcon
  rw [not_or, not_lt, not_lt] at hcon
  exact (hclV hz).2 ⟨him, hcon.1, hcon.2⟩

end IGBlueprint.Lib.N5_4Fin
