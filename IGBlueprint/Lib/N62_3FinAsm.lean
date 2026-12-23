import IGBlueprint.Lib.N62_3FinDefs
import IGBlueprint.Lib.N62_5FinLeg
import IGBlueprint.Lib.N62_7FinGeo
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N25_2

/-!
# Node 62.3: the assembly

`nums`: the numbers at `K = 16/3`. `text_of`: 62.3 for any attempts, bank and branch with `Core`, from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N62_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit)

theorem narrow_c : narrow (16/3) := by constructor <;> norm_num
theorem dual_c : dual (16/3) = 3 := by unfold dual; norm_num
theorem flow3 : flowing 3 := by constructor <;> norm_num

/-- The numbers: `period 3 = lam 3`, and the constant height is `lam 3`. -/
theorem nums : 0 < lam 3 ∧ period 3 = lam 3 ∧ lam (16/3) = 3/4 * lam 3 ∧ π * chi 3 = lam 3 / 2 := by
  have h1 := N62_5Fin.lam_dual narrow_c
  have h2 := N62_5Fin.period_dual narrow_c
  have h3 := N62_5Fin.lam_pos' narrow_c
  rw [dual_c] at h1 h2
  have h4 : period 3 = 2 * π * chi 3 := rfl
  have h5 : lam 3 = lam (16/3) * (4/3) := by rw [h1]; ring
  have h6 : period 3 = lam 3 := by rw [h2, h5]; ring
  exact ⟨by linarith, h6, by linarith, by linarith⟩

theorem k_eq (h : HField) : (cornerTest h).k = 3 := dual_c

theorem c_eq (h : HField) : (cornerTest h).c = lam 3 := by
  obtain ⟨-, -, h3, h4⟩ := nums
  show lam (16/3) + (-(1:ℝ) * π/2 + π) * chi (dual (16/3)) = lam 3
  rw [dual_c, h3]; linarith

theorem jump_eq (h : HField) : (cornerTest h).jump .left = ((cornerTest h).index - 1) * lam 3 ∧
    (cornerTest h).jump .right = (2 - (cornerTest h).index) * lam 3 := by
  obtain ⟨-, h2, -, -⟩ := nums
  constructor
  · show (-1:ℝ) * ((cornerTest h).c - (lam (cornerTest h).k - period (cornerTest h).k + (cornerTest h).index * period (cornerTest h).k)) = _
    rw [c_eq, k_eq, h2]; ring
  · show (1:ℝ) * ((cornerTest h).c - (-lam (cornerTest h).k + (cornerTest h).index * period (cornerTest h).k)) = _
    rw [c_eq, k_eq, h2]; ring

/-- The two integers. -/
theorem index_of {h : HField} (hj : (cornerTest h).jumpLaw) : (cornerTest h).index = 1 ∨ (cornerTest h).index = 2 := by
  obtain ⟨h1, h2, -, -⟩ := nums
  have h3 := hj.2.2.1 .right
  rw [show genuineJump (cornerTest h).k (cornerTest h).c (cornerTest h).index .right = _ from (jump_eq h).2, k_eq, h2] at h3
  have h4 : ((cornerTest h).index : ℝ) < 3 := by nlinarith [h3.1]
  have h5 : (0:ℝ) < (cornerTest h).index := by nlinarith [h3.2]
  have h6 : (cornerTest h).index < 3 := by exact_mod_cast h4
  have h7 : 0 < (cornerTest h).index := by exact_mod_cast h5
  omega

theorem jumps_one {h : HField} (hi : (cornerTest h).index = 1) : (cornerTest h).jumps = (0, lam 3) := by
  obtain ⟨h1, h2⟩ := jump_eq h
  exact Prod.ext (h1.trans (by rw [hi]; push_cast; ring)) (h2.trans (by rw [hi]; push_cast; ring))

theorem jumps_two {h : HField} (hi : (cornerTest h).index = 2) : (cornerTest h).jumps = (lam 3, 0) := by
  obtain ⟨h1, h2⟩ := jump_eq h
  exact Prod.ext (h1.trans (by rw [hi]; push_cast; ring)) (h2.trans (by rw [hi]; push_cast; ring))

theorem prob_c : IsProbabilityMeasure cornerLaw := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  exact N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locallyIntegrableOn_const _)

/-- **The two halves.** -/
theorem halves (hL : LandedStep) (hM : MirrorStep) (hK : KnownStep) : bothHalves := by
  have := prob_c
  have hl := nums.1
  set A : Set HField := {h | (cornerTest h).index = 1} with hA
  set B : Set HField := {h | (cornerTest h).index = 2} with hB
  have hj : ∀ᵐ h ∂cornerLaw, (cornerTest h).jumpLaw := by
    filter_upwards [hL, hK.1] with h a1 a2 using (a2 a1).1
  have hj' : ∀ᵐ h ∂cornerLaw, (cornerTest (turnover h)).jumpLaw := by
    have h1 := hj
    rw [← hM.1.2] at h1
    exact ae_of_ae_map hM.1.1 h1
  have hflip : ∀ᵐ h ∂cornerLaw, (cornerTest (turnover h)).index = 3 - (cornerTest h).index := by
    filter_upwards [hj, hj', hM.2] with h a1 a2 a3 using (a2.2.1 _ (a3 _ a1.1)).symm
  have hle : ∀ m : ℤ, cornerLaw {h | (cornerTest h).index = m} ≤ cornerLaw {h | (cornerTest h).index = 3 - m} := fun m => by
    have h1 : cornerLaw {h | (cornerTest h).index = m} ≤ cornerLaw (turnover ⁻¹' {h | (cornerTest h).index = 3 - m}) := by
      refine measure_mono_ae ?_
      filter_upwards [hflip] with h a1 (a2 : (cornerTest h).index = m)
      show (cornerTest (turnover h)).index = 3 - m
      rw [a1, a2]
    refine h1.trans ((Measure.le_map_apply hM.1.1 _).trans ?_)
    exact (congrArg (fun μ : Measure HField => μ {h | (cornerTest h).index = 3 - m}) hM.1.2).le
  have hAB : cornerLaw A = cornerLaw B := le_antisymm (hle 1) (hle 2)
  have hnA : NullMeasurableSet A cornerLaw := (hK.2 hL).nullMeasurableSet_preimage (measurableSet_singleton (1:ℤ))
  have hc : cornerLaw Aᶜ = cornerLaw B := measure_congr (by
    filter_upwards [hj] with h a1
    refine propext ⟨fun h2 => (index_of a1).resolve_left h2, fun (h2 : (cornerTest h).index = 2) (h3 : (cornerTest h).index = 1) => ?_⟩
    rw [h2] at h3; exact absurd h3 (by norm_num))
  have hsum : cornerLaw A + cornerLaw A = 1 := by
    have h1 := measure_add_measure_compl₀ hnA
    rwa [hc, ← hAB, measure_univ] at h1
  have hhalf : cornerLaw A = 1/2 := by
    rw [← two_mul] at hsum
    rw [one_div]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  have e1 : cornerLaw {h | (cornerTest h).jumps = (0, lam 3)} = cornerLaw A := measure_congr (by
    filter_upwards [hj] with h a1
    refine propext ⟨fun (h2 : (cornerTest h).jumps = _) => ?_, fun h2 => jumps_one h2⟩
    rcases index_of a1 with h3 | h3
    · exact h3
    · rw [jumps_two h3] at h2; exact absurd (congrArg Prod.fst h2) hl.ne')
  have e2 : cornerLaw {h | (cornerTest h).jumps = (lam 3, 0)} = cornerLaw B := measure_congr (by
    filter_upwards [hj] with h a1
    refine propext ⟨fun (h2 : (cornerTest h).jumps = _) => ?_, fun h2 => jumps_two h2⟩
    rcases index_of a1 with h3 | h3
    · rw [jumps_one h3] at h2; exact absurd (congrArg Prod.fst h2) hl.ne
    · exact h3)
  exact ⟨e1.trans hhalf, e2.trans (hAB.symm.trans hhalf)⟩

/-- **62.3 from the steps**. -/
theorem text_of (hL : LandedStep) (hM : MirrorStep) (hK : KnownStep) (hP : PointStep) (hW : WalkStep)
    {arc : HField → Side → Curve} {Y X : HField → Curve} (C : Core arc Y X) : Text arc Y X := by
  refine ⟨halves hL hM hK, ?_⟩
  obtain ⟨Y₀, hY⟩ := C.bank
  have hpt : ∀ᵐ h ∂cornerLaw, ¬ ∀ y : ℝ, realPt y ∈ Y₀.trace ↔ (cornerTest h).x ≤ y := by
    by_cases hx : ∃ x : ℝ, ∀ y : ℝ, realPt y ∈ Y₀.trace ↔ x ≤ y
    · obtain ⟨x, hx⟩ := hx
      filter_upwards [hL, hP x] with h a1 a2 a3
      refine a2 a1 (le_antisymm ?_ ?_)
      · exact (a3 x).1 ((hx x).2 le_rfl)
      · exact (hx _).1 ((a3 _).2 le_rfl)
    · exact ae_of_all _ fun h a => hx ⟨_, a⟩
  filter_upwards [hL, hK.1, C.clear, hpt] with h a1 a2 a3 a4
  obtain ⟨hj, S⟩ := a2 a1
  have hl := nums.1
  have hidx := index_of hj
  have hrun : ∀ e, (cornerTest h).jump e = 0 → (cornerTest h).forwardWeight e = -2 ∧ RunsFrom (arc h e) (cornerTest h).x e := fun e h0 => by
    have hw : (cornerTest h).forwardWeight e = -2 := by rw [hj.2.2.2.2 e, h0]; ring
    have h1 := fun f => hW (cornerTest h) e _ f rfl (by rw [k_eq]; exact flow3) S hw
    obtain ⟨f, hf⟩ := C.walk h e (h1 0).1
    exact ⟨hw, by rw [hf]; exact (h1 f).2⟩
  have hint : ∀ e, RunsFrom (arc h e) (cornerTest h).x e → ∃ l r : ℝ, l < r ∧ realPt '' Ioo l r ⊆ (arc h e).trace := fun e hr => by
    cases e
    · refine ⟨(cornerTest h).x - 1, (cornerTest h).x, by linarith, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      refine (hr.2 y).2 ?_
      show 0 ≤ (-1:ℝ) * _
      linarith [hy.2]
    · refine ⟨(cornerTest h).x, (cornerTest h).x + 1, by linarith, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      refine (hr.2 y).2 ?_
      show 0 ≤ (1:ℝ) * _
      linarith [hy.1]
  have htr : ∀ e, RunsFrom (arc h e) (cornerTest h).x e →
      ((cornerTest h).stem.join (arc h e)).trace = (cornerTest h).stem.trace ∪ (arc h e).trace := fun e hr =>
    N7_3Fin.trace_join (S.finish.trans hr.1.symm)
  have hcon : ∀ e, ((cornerTest h).stem.join (arc h e)).trace ⊆ (X h).trace → (cornerTest h).jump e = lam 3 := fun e hsub => by
    by_contra hne
    have h0 : (cornerTest h).jump e = 0 := by
      obtain ⟨j1, j2⟩ := jump_eq h
      rcases hidx with hi | hi <;> rw [hi] at j1 j2 <;> cases e
      · rw [j1]; push_cast; ring
      · exact absurd (j2.trans (by push_cast; ring)) hne
      · exact absurd (j1.trans (by push_cast; ring)) hne
      · rw [j2]; push_cast; ring
    obtain ⟨-, hr⟩ := hrun e h0
    obtain ⟨l, r, hlr, hs⟩ := hint e hr
    refine a3 l r hlr (hs.trans (Subset.trans ?_ hsub))
    rw [htr e hr]; exact subset_union_right
  refine ⟨c_eq h, hj, hidx.imp jumps_one jumps_two, fun hJ hs => ?_, fun e => ⟨fun h0 => ⟨(hrun e h0).1, hint e (hrun e h0).2⟩, hcon e⟩⟩
  have h0 : (cornerTest h).jump .right = 0 := congrArg Prod.snd hJ
  rcases hY h with h1 | h1
  · have h2 := hcon .right (by rw [hs]; exact h1)
    rw [h0] at h2; exact hl.ne h2
  · obtain ⟨-, hr⟩ := hrun .right h0
    refine a4 fun y => ?_
    rw [← h1, ← hs, htr _ hr]
    constructor
    · rintro (h2 | h2)
      · have h3 : (y : ℂ) = (cornerTest h).x := S.trace_real (w := (y : ℂ)) (show pt (y:ℂ) ∈ _ from h2) (Complex.ofReal_im y)
        exact (Complex.ofReal_injective h3).ge
      · have h3 : 0 ≤ (1:ℝ) * (y - (cornerTest h).x) := (hr.2 y).1 h2
        linarith
    · intro h2
      refine .inr ((hr.2 y).2 ?_)
      show 0 ≤ (1:ℝ) * _
      linarith

end IGBlueprint.Lib.N62_3Fin
