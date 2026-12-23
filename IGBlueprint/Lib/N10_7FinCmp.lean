import IGBlueprint.Lib.N10_6FinCmp
import IGBlueprint.Lib.N10_6FinMiss
import IGBlueprint.Lib.N10_7FinCut

/-!
# Node 10.7: the balanced cut of a stage, for any word

`rpath_word`: the restarted path does not depend on the word. `cut_compare`: at the balanced cuts the
restarted path is close to a fresh chord with two marks, for every word with the given weights.
`grid_miss`: a complete stage without a balanced scale is rare.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.StageMarkov
  IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N2_1 IGBlueprint.Lib.N10_6Fin
open InteractingSLE.LawUnique (dyadicTime upperDyadic)

/-! ### The word in the restart -/

/-- The driver of the restart before the end. -/
theorem hval_sh (w : Word) (T : Stage → ℝ≥0) (a : Stage) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life - T a) :
    (hval (cSh w T a) t).1 = cW a (T a + t) - cW a (T a) := by
  have hc : Continuous fun s : ℝ≥0 => ((cW a (T a + s) - cW a (T a),
      fun i : Fin w.left.length => cV .left i.val a (T a + s) - cW a (T a),
      fun j : Fin w.right.length => cV .right j.val a (T a + s) - cW a (T a)) :
        InteractingSLE.LawUnique.DrivingValue w.left.length w.right.length) := by
    have h1 : Continuous fun s : ℝ≥0 => T a + s := continuous_const.add continuous_id
    refine (((continuous_cW a).comp h1).sub continuous_const).prodMk
      ((continuous_pi fun i => ?_).prodMk (continuous_pi fun j => ?_))
    · exact ((continuous_cV .left i.val a).comp h1).sub continuous_const
    · exact ((continuous_cV .right j.val a).comp h1).sub continuous_const
  have hd := InteractingSLE.LawUnique.tendsto_dyadicTime_upperDyadic t
  have hev : ∀ᶠ n in atTop, (dyadicTime (upperDyadic t n) : ℝ≥0∞) < a.life - T a :=
    (tendsto_order.1 ((ENNReal.continuous_coe.tendsto t).comp hd)).2 _ ht
  have : hval (cSh w T a) t = (cW a (T a + t) - cW a (T a),
      fun i : Fin w.left.length => cV .left i.val a (T a + t) - cW a (T a),
      fun j : Fin w.right.length => cV .right j.val a (T a + t) - cW a (T a)) := by
    unfold hval
    refine Tendsto.limUnder_eq (((hc.tendsto t).comp hd).congr' (hev.mono fun n hn => ?_))
    show _ = (if (dyadicTime (upperDyadic t n) : ℝ≥0∞) < a.life - T a then _ else 0)
    rw [ite_eq_left hn]
    rfl
  rw [this]

/-- The path of a drive is read off the driver and the lifetime. -/
theorem pathOf_congr {b b' : Drive} (hW : b.W = b'.W) (hl : b.life = b'.life) :
    N61_1.pathOf b = N61_1.pathOf b' := by
  obtain ⟨W, V, l⟩ := b
  obtain ⟨W', V', l'⟩ := b'
  obtain rfl : W = W' := hW
  obtain rfl : l = l' := hl
  rfl

/-- **The restarted path does not depend on the word.** -/
theorem rpath_word (w w' : Word) (T : Stage → ℝ≥0) (a : Stage) : rpathAt w T a = rpathAt w' T a := by
  refine pathOf_congr ?_ rfl
  have h : StageLaw.frzPath 0 (a.life - T a) (fun t => (hval (cSh w T a) t).1) =
      StageLaw.frzPath 0 (a.life - T a) (fun t => (hval (cSh w' T a) t).1) := by
    have e : StageLaw.kill (a.life - T a) (fun t => (hval (cSh w T a) t).1) =
        StageLaw.kill (a.life - T a) (fun t => (hval (cSh w' T a) t).1) := by
      funext t
      unfold StageLaw.kill
      split_ifs with ht
      · exact (hval_sh w T a ht).trans (hval_sh w' T a ht).symm
      · rfl
    unfold StageLaw.frzPath
    rw [← StageLaw.frzVal_kill, e, StageLaw.frzVal_kill]
  funext t
  show (if (t : ℝ≥0∞) < a.life - T a then StageLaw.frzPath 0 (a.life - T a)
    (fun t => (hval (cSh w T a) t).1) t else 0) = if (t : ℝ≥0∞) < a.life - T a then
      StageLaw.frzPath 0 (a.life - T a) (fun t => (hval (cSh w' T a) t).1) t else 0
  rw [h]

/-! ### The comparison at a balanced cut -/

/-- The word used to read off the gaps. -/
def W0 : Word := .bare

/-- The gaps do not depend on the word. -/
theorem gaps_word (w : Word) (b : ℝ) (t : ℝ≥0) (a : Stage) : (sI w b t a).2 = (sI W0 b t a).2 := rfl

/-- **The rest after a balanced cut is close to a fresh chord with two marks.** -/
theorem cut_compare {k : ℝ} (hk : ordinary k) {l r : List ℝ} (hl : -2 < l.sum) (hr : -2 < r.sum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ w : Word, w.hasWeights l r → w.ordered → ∀ b R : ℝ, 0 < b →
      (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R → ∀ S : PrefixStop, S.Valid →
      (∀ a ∈ ES S, 0 < Tm S a ∧ (sI W0 b (Tm S a) a).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2)) →
      ∀ Γ : Curve → ℝ × ℝ, (∀ a ∈ ES S, Γ (cutM S a) = (sI W0 b (Tm S a) a).2) →
      ∀ D : Set (Curve × Curve), MeasurableSet D →
        stageLaw k w {a | a ∈ ES S ∧ (cutM S a, rpathAt W0 (Tm S) a) ∈ D} ≤
          ∫⁻ a in ES S, K2 k l.sum r.sum (Γ (cutM S a)) (Prod.mk (cutM S a) ⁻¹' D) ∂stageLaw k w +
            ENNReal.ofReal (C * R ^ (-c)) := by
  obtain ⟨C, c, hC, hc, htv⟩ := tv_two hk hl hr hε
  refine ⟨C, c, hC, hc, fun w hw hwo b R hb hmarks hR S hS hgood Γ hΓ D hD => ?_⟩
  have hprob := isProbabilityMeasure_stageLaw' hk.1 hwo
  have hESm := measurableSet_ES hS
  have hTm := measurable_Tm hS
  have hBT : ∀ a ∈ ES S, 0 < Tm S a ∧ (Tm S a : ℝ≥0∞) < a.life := fun a ha =>
    ⟨(hgood a ha).1, (ES_spec hS ha).1⟩
  have hbs : 0 < b * Real.sqrt R := mul_pos hb (Real.sqrt_pos.2 (by linarith))
  have e0 : {a | a ∈ ES S ∧ (cutM S a, rpathAt W0 (Tm S) a) ∈ D} =
      {a | a ∈ ES S ∧ (cutM S a, rpathAt w (Tm S) a) ∈ D} := by
    ext a; simp only [mem_ofPred_eq, rpath_word W0 w]
  rw [e0, joint_ES hk.1 hwo hS (fun a ha => (hBT a ha).1) hD]
  have hstep : ∀ᵐ a ∂(stageLaw k w).restrict (ES S), rker k w (Tm S) a (Prod.mk (cutM S a) ⁻¹' D) ≤
      K2 k l.sum r.sum (Γ (cutM S a)) (Prod.mk (cutM S a) ⁻¹' D) + ENNReal.ofReal (C * R ^ (-c)) := by
    refine (ae_restrict_iff' hESm).2 ?_
    filter_upwards [ae_reword hk.1 hwo hTm hESm hBT, ae_st hk.1 hwo b] with a h2 h3 ha
    obtain ⟨hg1, hg2, hg3, hg4⟩ := gaps_cut hε hbs (hgood a ha).2
    rw [hΓ a ha, K2_eq hk.1 _ _ hg1 hg2, ← h2 ha, reword_eq_wd, h3 _ (hBT a ha).2]
    exact htv _ (wd_weights hw _) (wd_ordered (sI_ordered hwo b _ a)) b R _ _ hb hR
      (hgood a ha).2.1.le hg3 hg4 (wd_left ha.1 hwo hmarks _) (wd_right ha.1 hwo hmarks _) _
      (measurable_prodMk_left hD)
  refine (lintegral_mono_ae hstep).trans ?_
  rw [lintegral_add_right _ measurable_const]
  refine add_le_add le_rfl ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le

/-- **A complete stage without a balanced scale is rare.** -/
theorem grid_miss {k : ℝ} (hk : 0 < k) {l r : List ℝ} (hl : -2 < l.sum) (hr : -2 < r.sum) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε ≤ ε₀, ∀ w : Word, w.hasWeights l r → w.ordered →
      ∀ b R : ℝ, 0 < b → (∀ x ∈ w.marks, |x| ≤ b) → 2 ≤ R →
        stageLaw k w ({a | a.life = ⊤} ∩ (someGood W0 b ε (b * Real.sqrt R) (R * b / 2))ᶜ) ≤
          ENNReal.ofReal (C * R ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨ε₀, C, hε, -, hC, h⟩ := miss_run hk hl hr
  refine ⟨ε₀, C, hε, hC, fun ε hεε w hw hwo b R hb hmarks hR => ?_⟩
  set N : Set Stage := {a | a.life = ⊤} ∩ (someGood W0 b ε (b * Real.sqrt R) (R * b / 2))ᶜ with hN
  have hNm : MeasurableSet N := (PathMeasurable.measurable_life (measurableSet_singleton _)).inter
    (measurableSet_someGood W0 b ε _ _).compl
  have hGd := ae_Gd hk hwo
  obtain ⟨e, X, hrun, -, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hwo)
  refine le_trans ?_ (h w hw b R hb hmarks hR e X hrun)
  have hGd' : ∀ᵐ ω ∂e.law, X ω ∈ Gd := by
    rw [← hlaw] at hGd
    exact ae_of_ae_map hrun.1.aemeasurable hGd
  have hbs : 0 < b * Real.sqrt R := mul_pos hb (Real.sqrt_pos.2 (by linarith))
  have hsub : GP ε₀ (b * Real.sqrt R) (R * b / 2) ⊆ GP ε (b * Real.sqrt R) (R * b / 2) := by
    rintro p ⟨h1, h2, h3, h4⟩
    have h5 : ε * (p.1 + p.2) ≤ ε₀ * (p.1 + p.2) :=
      mul_le_mul_of_nonneg_right hεε (hbs.trans h1).le
    exact ⟨h1, h2, h5.trans_lt h3, h5.trans_lt h4⟩
  rw [← hlaw, Measure.map_apply hrun.1 hNm]
  refine measure_mono_ae ?_
  filter_upwards [hGd'] with ω hω hN'
  refine ⟨hN'.1, fun t ht hG => hN'.2 ?_⟩
  have hU : IsOpen {s : ℝ | (sI W0 b s.toNNReal (X ω)).2 ∈
      GP ε (b * Real.sqrt R) (R * b / 2)} :=
    (isOpen_GP _ _ _).preimage ((continuous_gaps W0 b (X ω)).comp continuous_real_toNNReal)
  have hG' : (sI W0 b t.toNNReal (X ω)).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2) := by
    refine hsub ((good_iff (Gd.cont hω) W0 t.toNNReal).1 ?_)
    rw [Real.coe_toNNReal t ht.le]
    exact hG
  obtain ⟨q, hq, hq0⟩ : ∃ q : ℚ, (q : ℝ) ∈ {s : ℝ | (sI W0 b s.toNNReal (X ω)).2 ∈
      GP ε (b * Real.sqrt R) (R * b / 2)} ∩ Ioi (0 : ℝ) :=
    Rat.denseRange_cast.exists_mem_open (hU.inter isOpen_Ioi) ⟨t, hG', ht⟩
  exact mem_iUnion.2 ⟨⟨q, Rat.cast_pos.1 (show (0 : ℝ) < q from hq0)⟩, hq⟩

/-! ### The stop of the grid -/

/-- The stop at the first balanced scale of the grid of the number `j`. -/
def gst (b ε R : ℝ) (j : ℕ) : PrefixStop :=
  balStop W0 b ε (b * Real.sqrt R) (R * b / 2) ((1 / 2 : ℝ) ^ j)

theorem gst_valid (b ε R : ℝ) (j : ℕ) : (gst b ε R j).Valid := balStop_valid _ _ _ _ _ (by positivity)

theorem gst_good {b ε R : ℝ} {j : ℕ} {a : Stage} (ha : a ∈ ES (gst b ε R j)) :
    0 < Tm (gst b ε R j) a ∧
      (sI W0 b (Tm (gst b ε R j) a) a).2 ∈ GP ε (b * Real.sqrt R) (R * b / 2) := by
  obtain ⟨h1, h2, h3, -⟩ := ES_spec (gst_valid b ε R j) ha
  exact balStop_good (by positivity) ha.1 h1 h2 h3

/-- The gaps at the cut as a function of the cut. -/
theorem exists_gap (b ε R : ℝ) (j : ℕ) : ∃ Γ : Curve → ℝ × ℝ, Measurable Γ ∧
    ∀ a ∈ ES (gst b ε R j), Γ (cutM (gst b ε R j) a) = (sI W0 b (Tm (gst b ε R j) a) a).2 := by
  obtain ⟨Λ, hΛm, hΛ⟩ := exists_state_factor (gst_valid b ε R j) W0 b
  refine ⟨fun c => (Λ c).2, measurable_snd.comp hΛm, fun a ha => ?_⟩
  rw [cutM_eq ha.1]
  exact (congrArg Prod.snd (hΛ a ha.1 ha.2)).symm

/-- What holds at the cut. -/
theorem gst_cut {b ε R : ℝ} {j : ℕ} (hb : 0 < b) {a : Stage} (ha : a ∈ ES (gst b ε R j)) :
    (gst b ε R j).time a = Tm (gst b ε R j) a ∧ a ∈ (gst b ε R j).before (R * b) ∧
      (gst b ε R j).extremes b a =
        (cutM (gst b ε R j) a, (sI W0 b (Tm (gst b ε R j) a) a).2) := by
  obtain ⟨-, h2, -, h4, h5⟩ := at_cut (w := W0) (ε := ε) (R := R) (gst_valid b ε R j) hb
    (fun a ha t ht hp hs => balStop_good (by positivity) ha ht hp hs) ha
  exact ⟨h2, h4, h5⟩

end IGBlueprint.Lib.N10_7Fin
