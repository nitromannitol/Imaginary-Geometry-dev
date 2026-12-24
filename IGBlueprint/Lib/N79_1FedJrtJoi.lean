import IGBlueprint.Lib.N79_1FedJrtHlf

/-!
# `JoinRoot` of node 79.1: the half-plane theorem

`half_join`: almost surely, at each contact `Y` with good data, the lines from all rational points near `Y` on the side of the root run along the line before and after `Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedJrt

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Cov IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N62_6Fin (chd line_chd run_c)

variable {k θ x : ℝ} {b : Steps} {h : HField}

/-- What a line from `v` and a line from `y` have. -/
structure Two (b : Steps) (k v y θ : ℝ) (h : HField) : Prop where
  left : Ln b k v θ h
  right : Ln b k y θ h
  piece : (chd b k v θ h).Simple
  zero : (chd b k v θ h).run 0 = pt 0
  compl : N5_2.CompletionData (chd b k v θ h)
  fin : ∀ u ∈ Ico (0:ℝ) 1, (chd b k v θ h).run u ≠ pole
  joins : Joins b k θ (b.line k v θ h) (b.line k y θ h)
  inside : ∀ p : Pocket, StrictBase (b.line k v θ h) p v y (b.word k y θ) → JoinsInside ((b.line k v θ h).map (translate (-v))) ((b.line k y θ h).map (translate (-v))) p

theorem ae_two (hk : flowing k) (hb : b.valid) {v y : ℝ} (hvy : v ≠ y) (hw : (b.word k v θ).ready) (hw' : (b.word k y θ).ready) : ∀ᵐ h ∂b.law, Two b k v y θ h := by
  obtain ⟨_, _, _, h1⟩ := line_facts hk hb hw
  filter_upwards [h1, ae_ln hk hb hw, ae_ln hk hb hw', pair_join hk hb hw hw', ae_inside (θ := θ) hk hb hvy] with h ⟨_, _, _, _, a1, a2, a3, a4, _⟩ g1 g2 g3 g4
  exact ⟨g1, g2, a1, a2, a3, a4, g3, g4⟩

/-- **The line from a point between the root and a near contact.** -/
theorem two_near (hk : flowing k) (hb : b.valid) {v y Y ρ σ : ℝ} (F : Two b k v y θ h) (hσ : σ ∈ Ioo (0:ℝ) 1) (hY : (b.line k v θ h).run σ = realPt Y)
    (hball : ∀ w ∈ Icc 0 σ, (b.line k v θ h).run w ∈ pt '' ball (Y:ℂ) ρ) (hG : ∀ z : ℝ, |z - Y| < ρ → Good b k θ z)
    (hs : 0 < (y - v) * (Y - v)) (hyY : |y - v| < |Y - v|) : ∃ σ' ∈ Ioo (0:ℝ) 1, Near (b.line k v θ h) (b.line k y θ h) σ σ' := by
  have hvY : |v - Y| < ρ := ball_real (F.left.start ▸ hball 0 ⟨le_rfl, hσ.1.le⟩)
  -- the points between the root and the contact
  have hbet : ∀ z : ℝ, 0 < (z - v) * (Y - v) → |z - v| < |Y - v| → |z - Y| < ρ := fun z h1 h2 => by
    rcases mul_pos_iff.1 h1 with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · rw [abs_of_pos g1, abs_of_pos g2] at h2
      rw [abs_of_neg (by linarith)] at hvY ⊢; linarith
    · rw [abs_of_neg g1, abs_of_neg g2] at h2
      rw [abs_of_pos (by linarith)] at hvY ⊢; linarith
  obtain ⟨s, hs1, r, hr, hmeet⟩ : ∃ s ∈ Ico 0 σ, ∃ r ∈ Ico (0:ℝ) 1, (b.line k v θ h).run s = (b.line k y θ h).run r := by
    by_cases hy : realPt y ∈ (b.line k v θ h).trace
    · obtain ⟨s, hsI, e⟩ := hy
      have hs1 : s < 1 := lt_of_le_of_ne hsI.2 fun e1 => by
        rw [e1] at e
        rcases F.left.last with h3 | ⟨z, h3, h4⟩
        · exact OnePoint.infty_ne_coe _ (h3.symm.trans e)
        · have : z = y := Complex.ofReal_injective (OnePoint.coe_injective (h3.symm.trans e))
          exact h4 (this ▸ hG y (hbet y hs hyY))
      refine ⟨s, ⟨hsI.1, ?_⟩, 0, ⟨le_rfl, one_pos⟩, e.trans F.right.start.symm⟩
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h1 | h1
      · have := F.left.order σ s Y y hσ.1.le h1 hs1 hY e (by rw [mul_comm]; exact hs.le)
        linarith
      · rw [← h1, hY] at e
        have : Y = y := Complex.ofReal_injective (OnePoint.coe_injective e)
        rw [this] at hyY; exact lt_irrefl _ hyY
    · exact pocket_meets hk hb F.piece F.zero F.compl F.fin F.right F.inside hσ hY hs hyY hy fun z h1 h2 => hG z (hbet z h1 h2)
  obtain ⟨ρ', hρ', hj⟩ := F.joins s r σ hs1.1 hs1.2 hσ.2 hr.1 hr.2 hmeet fun u hu z hz => hG z (ball_real (hz ▸ hball u ⟨hs1.1.trans hu.1, hu.2⟩))
  obtain ⟨r', h1, h2⟩ := exists_between hρ'.1
  obtain ⟨t', ht', e⟩ := hj r' ⟨h1, h2⟩
  obtain ⟨σ', hσ', hN, -⟩ := near_of_part F.left.simple F.right.simple hs1.1 hs1.2 h1 (h2.le.trans hρ'.2) hr.1 ht'.1 ht'.2.le e
  exact ⟨σ', ⟨hr.1.trans_lt hσ'.1, hσ'.2.trans ht'.2⟩, hN⟩

/-- What one field has for the line from `x`. -/
def Joined (b : Steps) (k x θ : ℝ) (h : HField) : Prop := ∀ τ ∈ Ioo (0:ℝ) 1, ∀ Y : ℝ, (b.line k x θ h).run τ = realPt Y → Good b k θ Y →
  ∃ δ > 0, ∀ y : ℚ, |(y:ℝ) - Y| < δ → ((y:ℝ) - Y) * (Y - x) < 0 → (b.line k y θ h).Simple ∧ ∃ σ ∈ Ioo (0:ℝ) 1, Near (b.line k x θ h) (b.line k y θ h) τ σ

/-- **The half-plane theorem.** -/
theorem half_join (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) : ∀ᵐ h ∂b.law, Joined b k x θ h := by
  have h1 : ∀ᵐ h ∂b.law, ∀ v y : ℚ, (v:ℝ) ≠ y → (b.word k v θ).ready → (b.word k y θ).ready → Two b k v y θ h := by
    refine ae_all_iff.2 fun v => ae_all_iff.2 fun y => ?_
    by_cases hc : (v:ℝ) ≠ y ∧ (b.word k v θ).ready ∧ (b.word k y θ).ready
    · filter_upwards [ae_two hk hb hc.1 hc.2.1 hc.2.2] with h g _ _ _ using g
    · exact Eventually.of_forall fun h a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [ae_all' hk hb hw, h1] with h F G τ hτ Y hY hg
  obtain ⟨ρ, hρ, hG⟩ := good_near hg
  obtain ⟨z, hz, hzs, σ, hσ, hN, hball⟩ := near_root F hτ hY hg hρ
  have hzY : (z:ℝ) - Y ≠ 0 := fun e => by rw [e, zero_mul] at hzs; exact lt_irrefl _ hzs
  refine ⟨min ρ |z - Y|, lt_min hρ (abs_pos.2 hzY), fun y hy hys => ?_⟩
  have h2 := hy.trans_le (min_le_left _ _)
  have h3 := hy.trans_le (min_le_right _ _)
  obtain ⟨C₁, c1, c2⟩ := hG y h2
  have hyr : (b.word k y θ).ready := ready_near hk.1 hb c1 c2
  have hside : 0 < ((y:ℝ) - z) * (Y - z) ∧ |(y:ℝ) - z| < |Y - z| := by
    rcases mul_neg_iff.1 hzs with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases mul_neg_iff.1 hys with ⟨g3, g4⟩ | ⟨g3, g4⟩ <;> try linarith
    · rw [abs_of_pos g3, abs_of_pos g1] at h3
      refine ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith), ?_⟩
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg g3, abs_of_neg g1] at h3
      refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  have hT := G z y (fun e => by rw [e, sub_self, zero_mul] at hside; exact lt_irrefl _ hside.1) hz hyr
  obtain ⟨σ', hσ', hN'⟩ := two_near hk hb hT hσ (hN.eq.symm.trans hY) hball hG hside.1 hside.2
  exact ⟨hT.right.simple, σ', hσ', hN.trans hT.left.simple (Ioo_subset_Icc_self hσ) hN'⟩

end IGBlueprint.Lib.N79_1FedJrt
