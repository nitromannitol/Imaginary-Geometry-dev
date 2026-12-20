import IGBlueprint.Lib.N6_4Tip

/-! Node 6.4, the almost sure continuation at real tips. For any coupling of
the two paired laws whose fields agree through a matched chart, the frozen
second clause of 4.6 applied to the countable family of rational admissible
caps continues every read prefix agreement past each real tip off the marks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N6_4
open IGBlueprint IGBlueprint.Lib

/-- **Bank agreement on all rational caps.** -/
theorem ae_bank_agree {k : ℝ} (hk : ordinary k) {v w : Word} (hv : v.legal) (hvr : v.ready)
    (hw : w.ready) (M : MatchChart v w) {J : Measure ((Curve × HField) × (Curve × HField))}
    (hJ : IsProbabilityMeasure J) (h1 : J.map Prod.fst ≪ paired k w)
    (h2 : J.map Prod.snd ≪ paired k v)
    (hrel : ∀ᵐ p ∂J, restrictField M.W p.2.2 = coordField M.W M.f M.a (chi k) p.1.2) :
    ∀ᵐ p ∂J, ∀ (s : Side) (x ρ : ℚ), CapFits M s (x : ℝ) (ρ : ℝ) →
      BankView.agreesPast stdCap (bankB M x ρ) (bankA v x ρ) p.1.1 p.2.1 := by
  have hone (s : Side) (x ρ : ℚ) : ∀ᵐ p ∂J, CapFits M s (x : ℝ) (ρ : ℝ) →
      BankView.agreesPast stdCap (bankB M x ρ) (bankA v x ρ) p.1.1 p.2.1 := by
    by_cases hc : CapFits M s (x : ℝ) (ρ : ℝ)
    · have hB := bankB_good hv.1 hw hc
      have hA := bankA_good hvr hc.pos hc.ray hc.free
      have hcum : -2 < v.cum s |(x : ℝ) - ρ| := hv.2 s _ (abs_nonneg _)
      have h46 := (IGBlueprint.n4_6 k hk s _ hcum).2 stdCap (bankB M x ρ) (bankA v x ρ)
        stdCap_valid hB hA (bank_angle hc) J hJ h1 h2
      filter_upwards [h46, hrel] with p hp hr _
      exact hp (bank_read hc hr)
    · exact Eventually.of_forall fun _ h => absurd h hc
  have hL : ∀ᵐ p ∂J, ∀ x ρ : ℚ, CapFits M .left (x : ℝ) (ρ : ℝ) →
      BankView.agreesPast stdCap (bankB M x ρ) (bankA v x ρ) p.1.1 p.2.1 := by
    rw [ae_all_iff]
    intro x
    rw [ae_all_iff]
    exact hone .left x
  have hR : ∀ᵐ p ∂J, ∀ x ρ : ℚ, CapFits M .right (x : ℝ) (ρ : ℝ) →
      BankView.agreesPast stdCap (bankB M x ρ) (bankA v x ρ) p.1.1 p.2.1 := by
    rw [ae_all_iff]
    intro x
    rw [ae_all_iff]
    exact hone .right x
  filter_upwards [hL, hR] with p hl hr s
  cases s
  · exact hl
  · exact hr

theorem isClosed_marks (w : Word) : IsClosed w.marks := by
  have hf : w.marks.Finite :=
    ((Set.finite_range w.xL).union (Set.finite_range w.xR)).insert 0
  exact hf.isClosed

theorem isOpen_ray (s : Side) : IsOpen s.ray :=
  isOpen_lt continuous_const (continuous_const.mul continuous_id)

/-- **Rational admissible caps exist** over every matched real point off the
marks and off the opening. -/
theorem exists_rat_cap {v w : Word} (M : MatchChart v w) {y0 : ℝ} (hy : y0 ∈ M.I)
    (hm : y0 ∉ v.marks) (h0 : y0 ≠ 0) :
    ∃ (s : Side) (x ρ : ℚ), CapFits M s (x : ℝ) (ρ : ℝ) ∧ |y0 - x| < ρ := by
  obtain ⟨s, hs⟩ : ∃ s : Side, y0 ∈ s.ray := by
    rcases lt_or_gt_of_ne h0 with hn | hp
    · exact ⟨.left, show 0 < (-1 : ℝ) * y0 by linarith⟩
    · exact ⟨.right, show 0 < (1 : ℝ) * y0 by linarith⟩
  have hO : IsOpen (M.I ∩ s.ray ∩ v.marksᶜ) :=
    (M.I_open.inter (isOpen_ray s)).inter (isClosed_marks v).isOpen_compl
  obtain ⟨δ1, hδ1, hball⟩ := Metric.isOpen_iff.1 hO y0 ⟨⟨hy, hs⟩, hm⟩
  obtain ⟨ε0, hε0, hcol⟩ := M.collar y0 hy
  set δ := min δ1 ε0 with hδ
  have hδ0 : 0 < δ := lt_min hδ1 hε0
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show y0 - δ / 4 < y0 + δ / 4 by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
  have hxy : |y0 - x| < δ / 4 := by rw [abs_lt]; constructor <;> linarith
  have hseg : Icc ((x : ℝ) - ρ) (x + ρ) ⊆ M.I ∩ s.ray ∩ v.marksᶜ := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, min_le_left δ1 ε0, abs_lt.1 hxy]
  refine ⟨s, x, ρ, ⟨by linarith, fun z hz => (hseg hz).1.2,
    disjoint_left.2 fun z hz hzm => (hseg hz).2 hzm, fun z hz => (hseg hz).1.1, ?_⟩, ?_⟩
  · intro z hz hz0
    apply hcol z _ hz0
    have h3 := norm_sub_le_norm_sub_add_norm_sub z (x : ℂ) (y0 : ℂ)
    have h4 : ‖((x : ℝ) : ℂ) - (y0 : ℂ)‖ = |(x : ℝ) - y0| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_sub_comm] at h4
    have h5 : ((x : ℝ) : ℂ) = ((x : ℚ) : ℂ) := by push_cast; rfl
    rw [← h5] at h3
    linarith [min_le_right δ1 ε0]
  · linarith

/-- **Continuation at every real tip, almost surely.** -/
theorem ae_real_tips {k : ℝ} (hk : ordinary k) {v w : Word} (hv : v.legal) (hvr : v.ready)
    (hw : w.ready) (M : MatchChart v w) {J : Measure ((Curve × HField) × (Curve × HField))}
    (hJ : IsProbabilityMeasure J) (h1 : J.map Prod.fst ≪ paired k w)
    (h2 : J.map Prod.snd ≪ paired k v)
    (hrel : ∀ᵐ p ∂J, restrictField M.W p.2.2 = coordField M.W M.f M.a (chi k) p.1.2) :
    ∀ᵐ p ∂J, ∀ K : Set Sph, IsCompact K → p.2.1.trace ⊆ K → ContinuousOn M.Φ K →
      InjOn M.Φ K → p.2.1.Simple → p.1.1.Simple → p.2.1.trace ⊆ closure half →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1,
        (p.2.1.part 0 t).map M.Φ = p.1.1.part 0 s' →
      ∀ y0 ∈ M.I, y0 ∉ v.marks → y0 ≠ 0 → p.2.1.run t = realPt y0 →
        ∃ b e, t < b ∧ b ≤ 1 ∧ s' < e ∧ e ≤ 1 ∧
          (p.2.1.part 0 b).map M.Φ = p.1.1.part 0 e := by
  filter_upwards [ae_bank_agree hk hv hvr hw M hJ h1 h2 hrel] with p hp
  intro K hK hXK hΦ hΦi hX hY hXh t ht s' hs hpre y0 hy hm h0 hrun
  obtain ⟨s, x, ρ, hc, hxy⟩ := exists_rat_cap M hy hm h0
  exact real_tip_next hc hvr hw hK hXK hΦ hΦi hX hY hXh (hp s x ρ hc) ht hs hpre hxy hrun

end IGBlueprint.Lib.N6_4
