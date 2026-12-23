import IGBlueprint.Lib.N72_7FinAbkPrt
import IGBlueprint.Lib.N72_7FinFnrClk
import IGBlueprint.Lib.N72_4FinGeo

/-!
# Node 72.7, `AbkNew`: the picture at the root exists

`rpt`: for a free place `η` close enough to the root there is the picture `RP`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Root)
open IGBlueprint.Lib.N72_3Fin.Roo (Nr cv)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N72_7Fin.Fnr (cv_cont root_clock)

variable {K : ℝ} {e : Prop} {r : Radial} {Y : Curve} {Z : BankPair} {q : ℝ} {V : Chamber}

theorem cv_zero (hA : N23_1Fin.AllGen r.W) : cv r 0 = 0 := by
  unfold cv; rw [N23_1.radialCoverTip_zero hA.cont (hA.gen0 0)]; simp

/-- Small positive points at small times. -/
theorem pos_small (hn : Nr r) {δ : ℝ} (hδ : 0 < δ) {s : ℝ≥0} (hs : 0 < s) : ∃ x : ℝ, 0 < x ∧ x < δ ∧ ∃ t, 0 < t ∧ t < s ∧ (∀ u ≤ t, ‖cv r u‖ < δ) ∧ cv r t = x := by
  have h1 := (cv_cont hn.gen).tendsto 0
  rw [cv_zero hn.gen] at h1
  obtain ⟨ε, hε, h2⟩ := Metric.tendsto_nhds_nhds.1 h1 δ hδ
  obtain ⟨ε', hεe⟩ : ∃ ε' : ℝ≥0, (ε' : ℝ) = ε := ⟨⟨ε, hε.le⟩, rfl⟩
  have hε' : 0 < ε' := by rw [← NNReal.coe_pos, hεe]; exact hε
  have h3 := hn.pos (min ε' s) (lt_min hε' hs)
  have h3' : {x : ℝ | 0 < x ∧ ∃ t : ℝ≥0, 0 < t ∧ t < min ε' s ∧ cv r t = x}.Nonempty :=
    nonempty_iff_ne_empty.2 fun e => h3 (by rw [e]; exact countable_empty)
  obtain ⟨x, hx, t, ht, htε, he⟩ := h3'
  have h4 : ∀ u ≤ t, ‖cv r u‖ < δ := fun u hu => by
    have h5 : (u : ℝ) < ε := by rw [← hεe]; exact NNReal.coe_lt_coe.2 (hu.trans_lt (htε.trans_le (min_le_left _ _)))
    have := h2 (x := u) (by rw [NNReal.dist_eq]; simp only [NNReal.coe_zero, sub_zero, NNReal.abs_eq]; exact h5)
    rwa [dist_zero_right] at this
  refine ⟨x, hx, ?_, t, ht, htε.trans_le (min_le_right _ _), h4, he⟩
  have := h4 t le_rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at this; exact this

/-- **Small positive points of the path are on the left wall.** -/
theorem on_wall (hw : Whole r) (hA : N23_1Fin.AllGen r.W) (hR : Root K e r Y Z q V) : ∃ δ > 0, ∀ (x : ℝ) (t : ℝ≥0), 0 < x → x < δ → cv r t = x →
    ∃ l ∈ Ioo (0 : ℝ) 1, (Z .left).run l = realPt x := by
  have hq := hR.foot
  obtain ⟨-, hY⟩ := N72_3Fin.Roo.root_cv hw hA hR
  have hR0 : realPt 0 ∉ (Z .right).trace := by
    rintro ⟨t, ht, he⟩
    rcases ht.1.eq_or_lt with h3 | h3
    · rw [← h3, show (Z .right).run 0 = pole from (hR.walls .right).1] at he
      exact OnePoint.infty_ne_coe _ he
    rcases ht.2.eq_or_lt with h4 | h4
    · rw [h4, show (Z .right).run 1 = realPt q from hR.endR] at he
      exact hq.2.ne (N43_3Fin.realPt_injective he)
    rcases hR.real .right t ⟨h3, h4⟩ ⟨0, he.symm⟩ with ⟨j, hj, z, hz, hze⟩ | ⟨-, h5, -⟩
    · have h5 : z = 0 := N43_3Fin.realPt_injective (hze.trans he)
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith [hz.1]
    · cases h5
  have hcl : IsClosed (Z .right).trace := (N62_6Fin.trace_compact _).isClosed
  have hcr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  obtain ⟨δ₀, hδ₀, hfar⟩ := Metric.isOpen_iff.1 (hcl.isOpen_compl.preimage hcr) 0 hR0
  refine ⟨δ₀, hδ₀, fun x t hx0 hx he => ?_⟩
  have hxt : realPt x ∈ Y.trace := by
    obtain ⟨v, hv, h5⟩ := hY t
    exact ⟨v, ⟨hv.1, hv.2.le⟩, by rw [h5, he]; rfl⟩
  have hAx : realPt x ∈ (Z .left).trace := by
    rcases hR.cover hxt with hc | hc | hc
    · obtain ⟨C, hC, h3⟩ := mem_iUnion₂.1 hc
      exact absurd (hR.disks C hC h3) (N7_3Fin.realPt_not_half x)
    · exact hc
    · have hl := N43_3Fin.line_facts hq.2
      rw [N72_3Fin.filled_right, N7_3Fin.trace_join (hR.endR.trans hl.2.1.symm), hl.2.2.2] at hc
      rcases hc with hc | ⟨z, hz, hze⟩
      · exact absurd hc (hfar (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hx))
      · have := N43_3Fin.realPt_injective hze
        rw [this] at hz; linarith [hz.2]
  obtain ⟨t, ht, he⟩ := hAx
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩, he⟩
  · rw [← e, show (Z .left).run 0 = pole from (hR.walls .left).1] at he; exact OnePoint.infty_ne_coe _ he
  · rw [e, show (Z .left).run 1 = realPt 0 from hR.endL] at he; exact hx0.ne (N43_3Fin.realPt_injective he)

/-- **The path visits the wall from its end.** -/
theorem wall_back (hw : Whole r) (hA : N23_1Fin.AllGen r.W) (hR : Root K e r Y Z q V) {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1) (h : u ≤ u')
    {s : ℝ≥0} (hs : (Z .left).run u = pt (cv r s)) : ∃ s' ≤ s, (Z .left).run u' = pt (cv r s') := by
  obtain ⟨-, h1, h2⟩ := hR.walls .left
  obtain ⟨β, -, b2, b3, b4, b5⟩ := root_clock hw hA hR
  have k := (h2.2 _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩).1 ⟨⟨u, hu, rfl⟩, ⟨u', hu', rfl⟩, by rw [N6_5Fin.first_run h1 hu, N6_5Fin.first_run h1 hu']; exact h⟩
  have k1 : Y.firstTime {(Z .left).run u} ≤ β s :=
    N4_1.firstTime_le ⟨(b3 s).1, (b3 s).2.le⟩ (by rw [b5, hs]; exact mem_singleton _)
  obtain ⟨s', hs'⟩ := b4 (Y.firstTime {(Z .left).run u'}) ⟨(N4_1.firstTime_mem Y _).1, (k.2.2.trans k1).trans_lt (b3 s).2⟩
  refine ⟨s', b2.le_iff_le.1 (hs' ▸ k.2.2.trans k1), ?_⟩
  rw [← b5, hs', N47_2Fin.first_run k.1]

/-- **The picture at the root exists.** -/
theorem rpt (he : ¬ e) (hw : Whole r) (hn : Nr r) (hR : Root K e r Y Z q V) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ κ > (0 : ℝ), ∀ η : ℝ, η ∈ Ioo 0 κ → (∀ t, cv r t ≠ (η : ℂ)) → ∃ (σ : ℝ≥0) (l c : ℝ), RP r (Z .left) ρ η σ l c := by
  obtain ⟨x₁, hx₁, h1, t₁, ht₁, -, h2, h3⟩ := pos_small hn (lt_min hρ (by norm_num : (0 : ℝ) < 1 / 2)) one_pos
  refine ⟨x₁, hx₁, fun η hη hfree => ?_⟩
  have hc := cv_cont hn.gen
  set F : Set ℝ≥0 := Icc 0 t₁ ∩ cv r ⁻¹' (Complex.ofReal '' Icc η (1 / 2)) with hF
  have hFc : IsCompact F := isCompact_Icc.inter_right ((isCompact_Icc.image Complex.continuous_ofReal).isClosed.preimage hc)
  obtain ⟨σ, ⟨hσ, ξ, hξ, hξe⟩, hmin⟩ := hFc.exists_isLeast ⟨t₁, ⟨bot_le, le_rfl⟩, x₁, ⟨hη.2.le, (h1.trans_le (min_le_right _ _)).le⟩, h3.symm⟩
  have hnear : ∀ u ≤ σ, ‖cv r u‖ < min ρ (1 / 2) := fun u hu => h2 u (hu.trans hσ.2)
  have hξ2 : ξ < 1 / 2 := by
    have := (hnear σ le_rfl).trans_le (min_le_right _ _)
    rw [← hξe, Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans_lt this
  have hσ0 : 0 < σ := pos_iff_ne_zero.2 fun h => by
    rw [h, cv_zero hn.gen] at hξe
    have : ξ = 0 := by exact_mod_cast hξe
    linarith [hξ.1, hη.1]
  obtain ⟨δ, hδ, hon⟩ := on_wall hw hn.gen hR
  obtain ⟨c, hc0, hc1, t, -, ht, -, hct⟩ := pos_small hn (lt_min hη.1 hδ) hσ0
  obtain ⟨l, hl, hlc⟩ := hon c t hc0 (hc1.trans_le (min_le_right _ _)) hct
  have hI : ∀ {u}, u ∈ Icc l 1 → u ∈ Icc (0 : ℝ) 1 := fun h => ⟨hl.1.le.trans h.1, h.2⟩
  have hseen : ∀ u ∈ Icc l 1, ∃ s < σ, (Z .left).run u = pt (cv r s) := fun u hu => by
    obtain ⟨s, hs, h4⟩ := wall_back hw hn.gen hR ⟨hl.1.le, hl.2.le⟩ (hI hu) hu.1 (s := t) (by rw [hlc, hct]; rfl)
    exact ⟨s, hs.trans_lt ht, h4⟩
  have hreal : ∀ u ∈ Icc l 1, ∀ ξ' : ℝ, (Z .left).run u = realPt ξ' → ξ' ∈ Ico 0 η := fun u hu ξ' h4 => by
    refine ⟨?_, ?_⟩
    · rcases hu.2.eq_or_lt with h5 | h5
      · rw [h5, show (Z .left).run 1 = realPt 0 from hR.endL] at h4
        exact (N43_3Fin.realPt_injective h4).le
      · rcases hR.real .left u ⟨hl.1.trans_le hu.1, h5⟩ ⟨ξ', h4.symm⟩ with ⟨j, hj, z, hz, hze⟩ | ⟨h6, -⟩
        · have h6 : z = ξ' := N43_3Fin.realPt_injective (hze.trans h4)
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj
          linarith [hz.1]
        · exact absurd h6 he
    · obtain ⟨s, hs, h5⟩ := hseen u hu
      have h6 : cv r s = (ξ' : ℂ) := OnePoint.coe_injective (h5.symm.trans h4)
      by_contra hno
      have h7 := (hnear s hs.le).trans_le (min_le_right _ _)
      rw [h6, Complex.norm_real, Real.norm_eq_abs] at h7
      have h8 := (le_abs_self _).trans h7.le
      exact hs.not_ge (hmin ⟨⟨bot_le, hs.le.trans hσ.2⟩, ξ', ⟨not_lt.1 hno, h8⟩, h6.symm⟩)
  refine ⟨σ, l, c, hσ0, fun u hu => (hnear u hu).trans_le (min_le_left _ _), fun u hu ξ' h' he => ?_, ⟨ξ, ⟨lt_of_le_of_ne hξ.1 fun h => ?_, hξ2⟩, hξe.symm⟩, hl,
    ⟨hc0, hc1.trans_le (min_le_left _ _)⟩, hlc, hseen, hreal, fun u hu u' hu' huu s hs => ?_⟩
  · exact hu.not_ge (hmin ⟨⟨bot_le, hu.le.trans hσ.2⟩, ξ', h', he.symm⟩)
  · exact hfree σ (by rw [h]; exact hξe.symm)
  · obtain ⟨s', hs', h4⟩ := wall_back hw hn.gen hR (hI hu) (hI hu') huu.le hs
    refine ⟨s', lt_of_le_of_ne hs' fun h => ?_, h4⟩
    rw [h, ← hs] at h4
    exact huu.ne' ((hR.walls .left).2.1 (hI hu') (hI hu) h4)

end IGBlueprint.Lib.N72_7Fin.Abk
