import IGBlueprint.Lib.N27_1_RadialSlit
import IGBlueprint.Lib.N27_1_BracketCut
import IGBlueprint.Lib.N27_1_SlitSides

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025

namespace Items

variable {U : Window} {b : PlaneRay} {T s d q : ℝ}

/-- 7.09: each side of the slit, parametrized by the old circle angle. -/
theorem slitFlanks (h : ExitReg U b T) (hc : CleanSlit b T s d q) (e : Side) :
    ∃ (a : ℝ) (p : ℝ → ℝ), Flank b q s d e a p := by
  obtain ⟨hds, hsq, hqT, -, -, -, -, -, -⟩ := id hc
  have hdq : d < q := hds.trans hsq
  have hdT : d ≤ T := (hdq.trans hqT).le
  obtain ⟨hgc, hgi, -, hgD, -⟩ := radialSlit h hc
  obtain ⟨l, r, hl0, hlr, hr2, hn, hb1, hb2, hm⟩ := slitSides h hc
  obtain ⟨y1, y2, hy1, hy1c, hy2c, hy2, hn1, hn2⟩ := bracketCut h hc
  obtain ⟨-, -, -, hstep⟩ := h.1.1.2.2.2 d hdT
  set S := (q-d).toNNReal with hSdef
  set γ := (b.inward d).tip with hγ
  set Z := fun x : ℝ => (b.inward d).inv S (cis (x-b.U q)) with hZ
  have hS : (S : ℝ) = q - d := Real.coe_toNNReal _ (by linarith)
  have hdS : d + (S : ℝ) = q := by rw [hS]; ring
  have hdST : d + (S : ℝ) ≤ T := by rw [hdS]; exact hqT.le
  obtain ⟨hg, -, hinv⟩ := hstep S hdST
  have hcisD : ∀ x : ℝ, cis x ∈ closure D := by
    intro x
    rw [show D = ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact (norm_cis x).le
  have hcisc : Continuous fun x : ℝ => cis (x - b.U q) := by unfold cis; fun_prop
  have hZc : Continuous Z := hg.1.comp_continuous hcisc fun x => hcisD _
  have hlt : ∀ t ∈ Ioc 0 S, ‖γ t‖ < 1 := by
    intro t ht
    have := hgD ht
    rwa [show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff] at this
  have hbase : ∀ x, Z x ∈ γ '' Icc 0 S → ‖Z x‖ = 1 → Z x = γ 0 := by
    rintro x ⟨t, ht, e1⟩ h1
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← e1, ← h0]
    · rw [← e1] at h1
      exact absurd h1 (hlt t ⟨h0, ht.2⟩).ne
  have hnD : ∀ x, ‖Z x‖ = 1 → x ∉ Ioo 0 l ∪ Ioo r fullTurn := by
    intro x h1 hx
    have := hm hx
    rw [show D = ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff] at this
    exact this.ne h1
  have hly : l ≤ y1 := le_of_not_gt fun h1 => hnD y1 hn1 (Or.inl ⟨hy1, h1⟩)
  have hyr : y2 ≤ r := le_of_not_gt fun h1 => hnD y2 hn2 (Or.inr ⟨h1, hy2⟩)
  have hlcut : l < b.cut q := hly.trans_lt hy1c
  have hrcut : b.cut q < r := hy2c.trans_le hyr
  have hmid : (l + r) / 2 ∈ Ioo l r := ⟨by linarith, by linarith⟩
  have hsph : ∀ x ∈ Icc l r, ‖Z x‖ = 1 := by
    have hcl : IsClosed {x | ‖Z x‖ = 1} := isClosed_eq hZc.norm continuous_const
    intro x hx
    have h1 : Icc l r ⊆ {x | ‖Z x‖ = 1} := by
      rw [← closure_Ioo hlr.ne]
      exact closure_minimal hn hcl
    exact h1 hx
  have hZl : Z l = γ 0 := hbase l (hb1.mapsTo (right_mem_Icc.2 hl0.le)) (hsph l ⟨le_rfl, hlr.le⟩)
  have hZr : Z r = γ 0 := hbase r (hb2.mapsTo (left_mem_Icc.2 hr2.le)) (hsph r ⟨hlr.le, le_rfl⟩)
  have hcisadd : ∀ x y : ℝ, cis (x + y) = cis x * cis y := by
    intro x y
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hcis2 : ∀ x : ℝ, cis (x + fullTurn) = cis x := by
    intro x
    rw [hcisadd]
    have : cis fullTurn = 1 := by
      unfold cis fullTurn
      push_cast
      rw [Complex.exp_two_pi_mul_I]
    rw [this, mul_one]
  have hcisW : cis ((b.inward d).W S) = cis (-b.U q) := by
    have h1 : cis (fracTurn (b.U d)) = cis (b.U d) := by
      have := Complex.norm_mul_exp_arg_mul_I (cis (b.U d))
      rw [norm_cis] at this
      simpa [fracTurn, cis] using this
    have h2 : cis (b.w d) * cis (b.U d) = 1 := by
      rw [← h1, ← hcisadd, PlaneRay.w, neg_add_cancel]
      simp [cis]
    have h3 : (b.inward d).W S = b.w d + b.U d + -b.U q := by
      simp only [PlaneRay.inward, hdS]
      ring
    rw [h3, hcisadd, hcisadd, h2, one_mul]
  have htip : ∀ x : ℝ, cis (x - b.U q) = cis (-b.U q) → Z x = γ S := by
    intro x hx
    change radialInv (b.inward d).W S (cis (x - b.U q)) =
      radialInv (b.inward d).W S (cis ((b.inward d).W S))
    rw [hx, hcisW]
  have hZ0 : Z 0 = γ S := htip 0 (by rw [zero_sub])
  have hZ2 : Z fullTurn = γ S := htip fullTurn (by
    rw [show fullTurn - b.U q = -b.U q + fullTurn by ring, hcis2])
  let τ : ℝ → ℝ≥0 := fun x => Function.invFunOn γ (Icc 0 S) (Z x)
  have hτ : ∀ x, Z x ∈ γ '' Icc 0 S → τ x ∈ Icc 0 S ∧ γ (τ x) = Z x := by
    intro x hx
    obtain ⟨t, ht, e1⟩ := hx
    exact ⟨Function.invFunOn_mem ⟨t, ht, e1⟩, Function.invFunOn_eq ⟨t, ht, e1⟩⟩
  have hτv : ∀ x, ∀ t ∈ Icc 0 S, Z x = γ t → τ x = t := by
    intro x t ht e1
    obtain ⟨h1, h2⟩ := hτ x ⟨t, ht, e1.symm⟩
    exact hgi h1 ht (h2.trans e1)
  have h0S : (0 : ℝ≥0) ∈ Icc 0 S := left_mem_Icc.2 (zero_le)
  have hSS : S ∈ Icc 0 S := right_mem_Icc.2 (zero_le)
  have hτc : ∀ A : Set ℝ, MapsTo Z A (γ '' Icc 0 S) → ContinuousOn τ A := by
    intro A hA
    exact continuousOn_of_injective_lift isCompact_Icc hgc hgi (fun x hx => (hτ x (hA hx)).1)
      hZc.continuousOn fun x hx => (hτ x (hA hx)).2
  have hτi : ∀ A : Set ℝ, MapsTo Z A (γ '' Icc 0 S) → InjOn Z A → InjOn τ A := by
    intro A hA hi x hx y hy e1
    refine hi hx hy ?_
    rw [← (hτ x (hA hx)).2, ← (hτ y (hA hy)).2, e1]
  set v : ℝ≥0 := ((s-d)/2).toNNReal with hv
  have hvr : (v : ℝ) = (s-d)/2 := Real.coe_toNNReal _ (by linarith)
  have hv0 : 0 < v := Real.toNNReal_pos.2 (by linarith)
  have hvS : v < S := by
    rw [← NNReal.coe_lt_coe, hvr, hS]
    linarith
  have hedge : ∀ x y : ℝ, Z y ∈ γ '' Icc 0 S → cis (y - b.U q) = cis x →
      b.inv q (cpt x) = pt (b.η (d + τ y)) := by
    intro x y hy e1
    obtain ⟨h1, h2⟩ := hτ y hy
    have hz : (b.inward d).inv S (cis x) = γ (τ y) := by rw [h2, hZ, ← e1]
    have h3 := hinv (cis x) (hcisD x)
    rw [hdS, hz] at h3
    have h4 : d + (τ y : ℝ) ≤ T :=
      (by have := NNReal.coe_le_coe.2 h1.2; linarith : d + (τ y : ℝ) ≤ d + S).trans hdST
    exact h3.trans (hstep (τ y) h4).2.1
  cases e with
  | right =>
    have hτ0 : τ 0 = S := hτv 0 S hSS hZ0
    have hτl : τ l = 0 := hτv l 0 h0S hZl
    have hanti : StrictAntiOn τ (Icc 0 l) :=
      ContinuousOn.strictAntiOn_of_injOn_Icc hl0.le (by rw [hτ0, hτl]; exact zero_le)
        (hτc _ hb1.mapsTo) (hτi _ hb1.mapsTo hb1.injOn)
    obtain ⟨x0, hx0, ex0⟩ := intermediate_value_Icc' hl0.le (hτc _ hb1.mapsTo)
      (show v ∈ Icc (τ l) (τ 0) by rw [hτl, hτ0]; exact ⟨hv0.le, hvS.le⟩)
    have hx00 : 0 < x0 := lt_of_le_of_ne hx0.1 fun h1 => by
      rw [← h1, hτ0] at ex0
      exact hvS.ne' ex0
    have hJ : ∀ x ∈ uIcc (-b.U q) (x0 - b.U q), x + b.U q ∈ Icc 0 x0 := by
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hJl : ∀ x ∈ uIcc (-b.U q) (x0 - b.U q), x + b.U q ∈ Icc 0 l :=
      fun x hx => Icc_subset_Icc_right hx0.2 (hJ x hx)
    refine ⟨x0 - b.U q, fun x => d + (τ (x + b.U q) : ℝ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact continuousOn_const.add (NNReal.continuous_coe.comp_continuousOn
        ((hτc _ hb1.mapsTo).comp (continuous_id.add continuous_const).continuousOn hJl))
    · change d + (τ (-b.U q + b.U q) : ℝ) = q
      rw [neg_add_cancel, hτ0, hdS]
    · change d + (τ (x0 - b.U q + b.U q) : ℝ) < s
      rw [sub_add_cancel, ex0, hvr]
      linarith
    · change d < d + (τ (x0 - b.U q + b.U q) : ℝ)
      rw [sub_add_cancel, ex0, hvr]
      linarith
    · intro x hx y hy
      change d + (τ (x + b.U q) : ℝ) < d + (τ (y + b.U q) : ℝ) ↔ 0 < 1 * (x - y)
      rw [add_lt_add_iff_left, NNReal.coe_lt_coe, hanti.lt_iff_gt (hJl x hx) (hJl y hy),
        one_mul, sub_pos, add_lt_add_iff_right]
    · intro x hx hne
      have hx1 := hJ x hx
      have hx2 : 0 < x + b.U q := lt_of_le_of_ne hx1.1 fun h1 => hne (by linarith)
      refine ⟨?_, hedge x _ (hb1.mapsTo (hJl x hx)) (by rw [add_sub_cancel_right])⟩
      change x + b.U q ∈ Ioo 0 (fullTurn - b.X q)
      exact ⟨hx2, (hx1.2.trans hx0.2).trans_lt hlcut⟩
  | left =>
    have hτ2 : τ fullTurn = S := hτv fullTurn S hSS hZ2
    have hτr : τ r = 0 := hτv r 0 h0S hZr
    have hmono : StrictMonoOn τ (Icc r fullTurn) :=
      ContinuousOn.strictMonoOn_of_injOn_Icc hr2.le (by rw [hτ2, hτr]; exact zero_le)
        (hτc _ hb2.mapsTo) (hτi _ hb2.mapsTo hb2.injOn)
    obtain ⟨x0, hx0, ex0⟩ := intermediate_value_Icc hr2.le (hτc _ hb2.mapsTo)
      (show v ∈ Icc (τ r) (τ fullTurn) by rw [hτr, hτ2]; exact ⟨hv0.le, hvS.le⟩)
    have hx02 : x0 < fullTurn := lt_of_le_of_ne hx0.2 fun h1 => by
      rw [h1, hτ2] at ex0
      exact hvS.ne' ex0
    have hJ : ∀ x ∈ uIcc (-b.U q) (x0 - fullTurn - b.U q),
        x + b.U q + fullTurn ∈ Icc x0 fullTurn := by
      intro x hx
      rw [uIcc_of_ge (by linarith)] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hJr : ∀ x ∈ uIcc (-b.U q) (x0 - fullTurn - b.U q),
        x + b.U q + fullTurn ∈ Icc r fullTurn :=
      fun x hx => Icc_subset_Icc_left hx0.1 (hJ x hx)
    have hend : x0 - fullTurn - b.U q + b.U q + fullTurn = x0 := by ring
    refine ⟨x0 - fullTurn - b.U q, fun x => d + (τ (x + b.U q + fullTurn) : ℝ),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact continuousOn_const.add (NNReal.continuous_coe.comp_continuousOn
        ((hτc _ hb2.mapsTo).comp
          ((continuous_id.add continuous_const).add continuous_const).continuousOn hJr))
    · change d + (τ (-b.U q + b.U q + fullTurn) : ℝ) = q
      rw [neg_add_cancel, zero_add, hτ2, hdS]
    · change d + (τ (x0 - fullTurn - b.U q + b.U q + fullTurn) : ℝ) < s
      rw [hend, ex0, hvr]
      linarith
    · change d < d + (τ (x0 - fullTurn - b.U q + b.U q + fullTurn) : ℝ)
      rw [hend, ex0, hvr]
      linarith
    · intro x hx y hy
      change d + (τ (x + b.U q + fullTurn) : ℝ) < d + (τ (y + b.U q + fullTurn) : ℝ) ↔
        0 < (-1) * (x - y)
      rw [add_lt_add_iff_left, NNReal.coe_lt_coe, hmono.lt_iff_lt (hJr x hx) (hJr y hy),
        neg_one_mul, neg_sub, sub_pos, add_lt_add_iff_right, add_lt_add_iff_right]
    · intro x hx hne
      have hx1 := hJ x hx
      have hx2 : x + b.U q + fullTurn < fullTurn :=
        lt_of_le_of_ne hx1.2 fun h1 => hne (by linarith)
      refine ⟨?_, hedge x _ (hb2.mapsTo (hJr x hx)) (by
        rw [show x + b.U q + fullTurn - b.U q = x + fullTurn by ring, hcis2])⟩
      change x + b.U q ∈ Ioo (-(b.X q)) 0
      have h1 : b.cut q < x + b.U q + fullTurn := hrcut.trans_le (hx0.1.trans hx1.1)
      unfold PlaneRay.cut at h1
      exact ⟨by linarith, by linarith⟩

end Items

end IGBlueprint.Lib.N27_1.Q025
