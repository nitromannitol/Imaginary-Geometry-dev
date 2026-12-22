import IGBlueprint.Lib.N8_2CutMeas
import IGBlueprint.Lib.N8_2NearCover
import IGBlueprint.Lib.N8_2NearBridge
import IGBlueprint.Lib.N8_2NearRestart
import IGBlueprint.Lib.N8_2NearConv
import IGBlueprint.Lib.N8_2NearMapConv
import IGBlueprint.Lib.N1_1Stage
import IGBlueprint.Lib.N8_2Mirror
import IGBlueprint.Lib.N15_3Mirror
import InteractingSLE.Spec.Supplement.Aux4Entrance
import InteractingSLE.WangWu.SeedJacobi

/-!
Card 11 of node 8.2: the word with its right mark at the launch.  Leo's entrance bound gives the
two total variation inequalities between the law of the cut state and the law of the restart map,
the probability of failing to reach the cut level is small, and the limit law lives on states with
strictly separated marks.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_2TV (TVLe)

section Entrance
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec2.Assembly3 InteractingSLE.Sec2.TwoSeed InteractingSLE.Sec2.Jacobi
open InteractingSLE.Supp12.Aux4 InteractingSLE.Supp12.DS3Reach
open InteractingSLE.Girsanov IGBlueprint.Lib.N8_2JacobiFrom

/-! ### The angle is never degenerate -/

private theorem jacobiMoment_scale {κ : ℝ} (hκ : κ ≠ 0) (a b : ℝ) :
    ∀ n : ℕ, jacobiMoment κ a b n = jacobiMoment 2 (2 * a / κ) (2 * b / κ) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd : dcoef 2 (2 * a / κ) (n + 1) = (2 / κ) * dcoef κ a (n + 1) := by
      unfold dcoef; field_simp
    have hc : ccoef 2 (2 * a / κ) (2 * b / κ) (n + 1) = (2 / κ) * ccoef κ a b (n + 1) := by
      unfold ccoef; field_simp
    have h2 : (2 / κ : ℝ) ≠ 0 := div_ne_zero two_ne_zero hκ
    simp only [jacobiMoment]
    rw [ih, hd, hc, ← mul_neg, mul_div_mul_left _ _ h2]

private theorem ae_angle_Ioo {κ a b : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hb : 0 < b) {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : ℝ → Ω' → ℝ}
    (hU : IsJacobiMP κ a b P' U) (u : ℝ) : ∀ᵐ ω ∂P', U u ω ∈ Ioo (0:ℝ) 1 := by
  have hA : 0 < 2 * a / κ := by positivity
  have hB : 0 < 2 * b / κ := by positivity
  have : IsProbabilityMeasure (betaMeasure (2 * a / κ) (2 * b / κ)) :=
    isProbabilityMeasureBeta hA hB
  have hm : Measurable (U u) := hU.2.2.1 u
  have hmap : P'.map (U u) = betaMeasure (2 * a / κ) (2 * b / κ) := by
    have : IsProbabilityMeasure (P'.map (U u)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine InteractingSLE.WangWu.JacobiLaw.eq_of_integral_pow_eq ?_ ?_ fun n => ?_
    · exact (ae_map_iff hm.aemeasurable measurableSet_Icc).mpr (ae_of_all _ fun ω => hU.1 u ω)
    · rw [betaMeasure, ae_withDensity_iff
        (InteractingSLE.WangWu.JacobiLaw.measurable_betaPDF' _ _)]
      refine ae_of_all _ fun x hx => ?_
      by_contra hxI
      apply hx
      simp only [betaPDF, ENNReal.ofReal_eq_zero, betaPDFReal]
      rw [ite_eq_right_iff.mpr (fun h => absurd h ?_)]
      rintro ⟨h0, h1⟩
      exact hxI ⟨h0.le, h1.le⟩
    · rw [integral_map hm.aemeasurable (continuous_pow n).aestronglyMeasurable,
        hU.moment_eq hκ.le (by linarith) n u, jacobiMoment_scale hκ.ne',
        InteractingSLE.WangWu.JacobiLaw.integral_pow_betaMeasure_eq_jacobiMoment hA hB]
  have hnull : ∀ c : ℝ, ∀ᵐ ω ∂P', U u ω ≠ c := by
    intro c
    have h0 : P'.map (U u) {c} = 0 := by
      rw [hmap]
      exact (withDensity_absolutelyContinuous volume _) (measure_singleton c)
    rw [Measure.map_apply hm (measurableSet_singleton c)] at h0
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simpa using hω
  filter_upwards [hnull 0, hnull 1] with ω h0 h1
  exact ⟨lt_of_le_of_ne (hU.1 u ω).1 (Ne.symm h0), lt_of_le_of_ne (hU.1 u ω).2 h1⟩

/-! ### The restart map separates the marks -/

private theorem pic_FL_le {R : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (x : ℝ) (V : C(Icc (0 : ℝ≥0) R, ℝ))
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : pic (FL δ) x V n y ≤ x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have h : 0 ≤ ∫ z in (0 : ℝ)..y, -(coef V z * FL δ (pic (FL δ) x V n z - drv V z)) := by
      refine intervalIntegral.integral_nonneg hy fun z hz => ?_
      have hc : 0 ≤ coef V z := by
        obtain ⟨h0, h1⟩ := ang_mem V z
        exact mul_nonneg hz.1 (mul_nonneg h0 (by linarith))
      have hF : FL δ (pic (FL δ) x V n z - drv V z) ≤ 0 := by
        unfold FL
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (hδ.le.trans (le_max_right _ _))
      exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hc hF)
    rw [intervalIntegral.integral_neg] at h
    simp only [pic]
    linarith

private theorem mark_FL_lt {R : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) (hk : (R : ℝ) ^ 2 / (8 * δ ^ 2) ≤ 1 / 4)
    {x x' : ℝ} (hxx : x < x') (V : C(Icc (0 : ℝ≥0) R, ℝ)) :
    mark (FL δ) x V R < mark (FL δ) x' V R := by
  have hF := isCut_FL hδ
  have hk1 : (R : ℝ) ^ 2 / (8 * δ ^ 2) < 1 := by linarith
  set D := x' - x with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  have key : ∀ n : ℕ, ∀ y ∈ Icc (0 : ℝ) R,
      D / 2 ≤ pic (FL δ) x' V n y - pic (FL δ) x V n y ∧
        pic (FL δ) x' V n y - pic (FL δ) x V n y ≤ 2 * D := by
    intro n
    induction n with
    | zero =>
      intro y _
      simp only [pic]
      exact ⟨by rw [hD]; linarith, by rw [hD]; linarith⟩
    | succ n ih =>
      intro y hy
      have hm : ∀ x₀ : ℝ, Measurable fun z => pic (FL δ) x₀ V n z - drv V z := fun x₀ =>
        (continuous_pic hF x₀ V n).measurable.sub (measurable_drv V)
      have hM : ∀ z ∈ Icc 0 y,
          |(pic (FL δ) x' V n z - drv V z) - (pic (FL δ) x V n z - drv V z)| ≤ 2 * D := by
        intro z hz
        obtain ⟨h1, h2⟩ := ih z ⟨hz.1, hz.2.trans hy.2⟩
        rw [sub_sub_sub_cancel_right, abs_le]
        exact ⟨by linarith, h2⟩
      have hI := abs_integral_coef_sub_le hF V (hm x') (hm x) hy.1 hM
      have hq : y ^ 2 / (8 * δ ^ 2) ≤ 1 / 4 := by
        refine le_trans ?_ hk
        gcongr
        · exact hy.1
        · exact hy.2
      have hI' := hI.trans (mul_le_mul_of_nonneg_right hq (by linarith : (0:ℝ) ≤ 2 * D))
      rw [abs_le] at hI'
      simp only [pic]
      obtain ⟨h1, h2⟩ := hI'
      constructor <;> linarith
  have hRmem : (R : ℝ) ∈ Icc (0 : ℝ) R := ⟨NNReal.coe_nonneg R, le_rfl⟩
  have hlim := (tendsto_pic_mark hF hk1 x' V hRmem).sub (tendsto_pic_mark hF hk1 x V hRmem)
  have := ge_of_tendsto' hlim fun n => (key n _ hRmem).1
  linarith

private theorem restartMap_mem_Good {R : ℝ≥0} {nL : ℕ} {δ η : ℝ} (hδ : 0 < δ)
    (hk : (R : ℝ) ^ 2 / (8 * δ ^ 2) ≤ 1 / 4) (hRη : (R : ℝ) < η) (hnL : 0 < nL) {yL : Fin nL → ℝ}
    (hy0 : yL ⟨0, hnL⟩ = 0) (hy : StrictAnti yL) (hyη : ∀ i, yL i ≠ 0 → yL i ≤ -η)
    (V : C(Icc (0 : ℝ≥0) R, ℝ)) (hang : ang V R ∈ Ioo (0:ℝ) 1) :
    restartMap δ yL (fun _ : Fin 1 => (0:ℝ)) V ∈ Good nL 1 := by
  have hR0 : (0:ℝ) ≤ R := NNReal.coe_nonneg R
  have hRpos : (0:ℝ) < R := by
    rcases eq_or_lt_of_le hR0 with h | h
    · exfalso
      have : ang V R = 0 := by
        rw [← h]; unfold ang; simp [clamp01]
      linarith [hang.1]
    · exact h
  have hint : IntervalIntegrable (ang V) volume 0 R := by
    have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) R)) := by
      unfold uIoc; infer_instance
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound (measurable_ang V).aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
    obtain ⟨h0, h1⟩ := ang_mem V z
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  have hlow : -(R:ℝ) ≤ InteractingSLE.Supp12.Aux4.low V R := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := R) (C := 1)
      (f := fun z => 1 - ang V z) (fun z _ => by
        obtain ⟨h0, h1⟩ := ang_mem V z
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hR0, one_mul] at h
    unfold InteractingSLE.Supp12.Aux4.low
    exact neg_le_neg ((le_abs_self _).trans h)
  have hupp : InteractingSLE.Supp12.Aux4.upp V R = R + InteractingSLE.Supp12.Aux4.low V R := by
    unfold InteractingSLE.Supp12.Aux4.upp InteractingSLE.Supp12.Aux4.low
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const]
    simp
  have hdrv : drv V R = InteractingSLE.Supp12.Aux4.low V R + R * ang V R := rfl
  have hRa : 0 < (R:ℝ) * ang V R := mul_pos hRpos hang.1
  have hRb : (R:ℝ) * ang V R < R := by
    have := mul_lt_mul_of_pos_left hang.2 hRpos
    linarith
  have hseed : ∀ i : Fin nL, yL i = 0 → i = ⟨0, hnL⟩ := by
    intro i hi
    refine hy.injective ?_
    rw [hi, hy0]
  have hsep : ∀ i : Fin nL, yL i ≠ 0 → mark (FL δ) (yL i) V R < InteractingSLE.Supp12.Aux4.low V R := by
    intro i hi
    have hk1 : (R : ℝ) ^ 2 / (8 * δ ^ 2) < 1 := by linarith
    have hle : mark (FL δ) (yL i) V R ≤ yL i :=
      le_of_tendsto' (tendsto_pic_mark (isCut_FL hδ) hk1 (yL i) V ⟨hR0, le_rfl⟩)
        fun n => pic_FL_le hδ (yL i) V n hR0
    linarith [hyη i hi]
  refine ⟨fun i => ?_, fun j => ?_, fun i i' hii => ?_, fun j j' hjj => ?_⟩
  · simp only [restartMap]
    split_ifs with h
    · rw [hdrv]; linarith
    · linarith [hsep i h]
  · simp only [restartMap, if_true]
    rw [hupp, hdrv]; linarith
  · simp only [restartMap]
    have hi' : yL i' ≠ 0 := by
      intro h
      have e := hseed i' h
      rw [e] at hii
      exact Nat.not_lt_zero _ (Fin.lt_def.1 hii)
    rw [if_neg hi']
    split_ifs with h
    · linarith [hsep i' hi']
    · have := mark_FL_lt hδ hk (hy hii) V
      linarith
  · exact absurd hjj (by rw [Subsingleton.elim j j']; exact lt_irrefl _)

private theorem measurableSet_Good (nL nR : ℕ) : MeasurableSet (Good nL nR) := by
  have hL : ∀ i : Fin nL, Measurable fun x : St nL nR => x.2.1 i := fun i =>
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hR : ∀ j : Fin nR, Measurable fun x : St nL nR => x.2.2 j := fun j =>
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  unfold Good StrictAnti StrictMono
  simp only [setOf_and, setOf_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => measurableSet_lt (hL i) measurable_const)
    (MeasurableSet.inter (MeasurableSet.iInter fun j => measurableSet_lt measurable_const (hR j))
      (MeasurableSet.inter ?_ ?_))
  · exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hL b) (hL a)
  · exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hR a) (hR b)

/-! ### Cut times -/

private theorem evol_cast {κ : ℝ} {m m' n n' : ℕ} (h : m = m') (h' : n = n') {xL ρL : Fin m → ℝ}
    {xR ρR : Fin n → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {W B : ℝ≥0 → Ω → ℝ} {VL : Fin m → ℝ≥0 → Ω → ℝ}
    {VR : Fin n → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P F W VL VR B ζ) :
    IsIntegratedSLEEvolution κ (fun i => xL (Fin.cast h.symm i)) (fun j => xR (Fin.cast h'.symm j))
      (fun i => ρL (Fin.cast h.symm i)) (fun j => ρR (Fin.cast h'.symm j)) P F W
      (fun i => VL (Fin.cast h.symm i)) (fun j => VR (Fin.cast h'.symm j)) B ζ := by
  subst h h'
  exact hE

private theorem tauR_slice {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) (r : ℝ) {Ω : Type*}
    (ζ : Ω → ℝ≥0∞) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    tauR hnL hnR r ζ VL VR ω =
      tauR hnL hnR r (fun _ : Unit => ζ ω) (fun i t _ => VL i t ω) (fun j t _ => VR j t ω) () :=
  rfl

private theorem tauR_congr {nL nR : ℕ} (hnL : 0 < nL) (hnR : 0 < nR) (r : ℝ) {Ω Ω₂ : Type*}
    (ζ : Ω → ℝ≥0∞) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ω : Ω)
    (ζ₂ : Ω₂ → ℝ≥0∞) (VL₂ : Fin nL → ℝ≥0 → Ω₂ → ℝ) (VR₂ : Fin nR → ℝ≥0 → Ω₂ → ℝ) (ω₂ : Ω₂)
    (hζ : ζ ω = ζ₂ ω₂) (hL : ∀ i t, VL i t ω = VL₂ i t ω₂) (hR : ∀ j t, VR j t ω = VR₂ j t ω₂) :
    tauR hnL hnR r ζ VL VR ω = tauR hnL hnR r ζ₂ VL₂ VR₂ ω₂ := by
  have e1 : (fun i t (_ : Unit) => VL i t ω) = fun i t _ => VL₂ i t ω₂ := by
    funext i t _; exact hL i t
  have e2 : (fun j t (_ : Unit) => VR j t ω) = fun j t _ => VR₂ j t ω₂ := by
    funext j t _; exact hR j t
  rw [tauR_slice hnL hnR r ζ VL VR ω, tauR_slice hnL hnR r ζ₂ VL₂ VR₂ ω₂, hζ, e1, e2]

/-! ### Transfer of a bound on a good evolution to the cut state -/

private theorem stage_transfer {k : ℝ} (hk : 0 < k) {nL nR : ℕ} {xL ρL : Fin nL → ℝ}
    {xR ρR : Fin nR → ℝ} (hord : IsOrderedForceWord xL xR)
    (hthr : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓖 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
      (VR : Fin nR → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (N : Set Ω),
      IsGoodEvolution k xL xR ρL ρR P 𝓖 W VL VR B ζ N ∧
      ∀ (hnL : 0 < nL) (hnR : 0 < nR) (r : ℝ), 0 < r → r ≤ 4 →
        ∀ (m : Measure (St nL nR)) [IsProbabilityMeasure m] (ε : ℝ), 0 < ε →
        (∀ g : St nL nR → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
          (∫⁻ ω in {ω | tauR hnL hnR r ζ VL VR ω < ζ ω} ∩ Nᶜ,
              g (restartState hnL hnR r ζ W VL VR ω) ∂P ≤
            ∫⁻ x, g x ∂m + ENNReal.ofReal (ε / 2)) ∧
          ∫⁻ x, g x ∂m ≤ ∫⁻ ω in {ω | tauR hnL hnR r ζ VL VR ω < ζ ω} ∩ Nᶜ,
              g (restartState hnL hnR r ζ W VL VR ω) ∂P + ENNReal.ofReal (ε / 2)) →
        TVLe (cutLaw hnL hnR r k (mkWord ρL ρR xL xR)) m (ENNReal.ofReal ε) ∧
          TVLe m (cutLaw hnL hnR r k (mkWord ρL ρR xL xR)) (ENNReal.ofReal ε) ∧
          stageLaw k (mkWord ρL ρR xL xR) (cutOK hnL hnR r)ᶜ ≤ ENNReal.ofReal ε := by
  set w := mkWord ρL ρR xL xR with hwdef
  have hmL : w.left.length = nL := by simp [hwdef, mkWord]
  have hmR : w.right.length = nR := by simp [hwdef, mkWord]
  have hxL : (fun i => w.xL (Fin.cast hmL.symm i)) = xL := by
    funext i; simp [hwdef, mkWord, Word.xL]
  have hxR : (fun j => w.xR (Fin.cast hmR.symm j)) = xR := by
    funext j; simp [hwdef, mkWord, Word.xR]
  have hrL : (fun i => w.ρL (Fin.cast hmL.symm i)) = ρL := by
    funext i; simp [hwdef, mkWord, Word.ρL]
  have hrR : (fun j => w.ρR (Fin.cast hmR.symm j)) = ρR := by
    funext j; simp [hwdef, mkWord, Word.ρR]
  have hw : w.ordered := by
    have eL : ∀ i, w.xL i = xL (Fin.cast hmL i) := fun i => by
      have e := congrFun hxL (Fin.cast hmL i)
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using e
    have eR : ∀ j, w.xR j = xR (Fin.cast hmR j) := fun j => by
      have e := congrFun hxR (Fin.cast hmR j)
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using e
    obtain ⟨h1, h2, h3, h4⟩ := hord
    unfold Word.ordered
    refine ⟨fun a b hab => ?_, fun i => ?_, fun a b hab => ?_, fun j => ?_⟩
    · rw [eL a, eL b]; exact h1 (show Fin.cast hmL a ≤ Fin.cast hmL b from hab)
    · rw [eL]; exact h2 _
    · rw [eR a, eR b]; exact h3 (show Fin.cast hmR a ≤ Fin.cast hmR b from hab)
    · rw [eR]; exact h4 _
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, hlaw⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (n2_3.1 k hk w hw).2.exists
  have hE := evol_cast hmL hmR hSC.2
  rw [hxL, hxR, hrL, hrR] at hE
  obtain ⟨𝓖, hrc, W', VL', VR', B', ζ', hE', hWc, hVLc, hVRc, hBc, hW0, hVL0, hVR0, hζ0, hnull,
    N, hNm, hN0, hN⟩ := exists_good_modification_eq hthr hE
  have hprob : IsProbabilityMeasure e.law := hSC.1
  have hG : IsGoodEvolution k xL xR ρL ρR e.law 𝓖 W' VL' VR' B' ζ' N :=
    ⟨hE', hrc, hWc, hVLc, hVRc, hBc, hW0, hVL0, hVR0, hζ0, hNm, hN0, hnull,
      fun ω hω => (hN ω hω).2.2.2.2⟩
  refine ⟨e.space, _, e.law, hprob, 𝓖, W', VL', VR', B', ζ', N, hG, ?_⟩
  intro hnL hnR r hr0 hr4 m _ ε hε hbound
  set c := cutLaw hnL hnR r k w with hc
  set G : Set e.space := {ω | tauR hnL hnR r ζ' VL' VR' ω < ζ' ω} ∩ Nᶜ with hGdef
  have hGm : MeasurableSet G :=
    (isStoppingTime_TR hnL hnR (r := r) hE'.2.2.1 hE'.2.2.2.1 hVLc hVRc).measurableSpace_le _
      (measurableSet_tauR_lt hnL hnR hE'.2.2.1 hE'.2.2.2.1 hVLc hVRc (hnull N hNm hN0)
        (fun ω hω => ((hN ω hω).2.2.2.2).isForcePath) hr0.le hr4)
  have hcut : ∀ ω, ω ∉ N →
      (tauR hnL hnR r ζ' VL' VR' ω < ζ' ω ↔ X ω ∈ cutOK hnL hnR r) ∧
      restartState hnL hnR r ζ' W' VL' VR' ω = cutState hnL hnR r (X ω) := by
    intro ω hω
    obtain ⟨hζ, hW, hVL, hVR, -⟩ := hN ω hω
    have ht : tauR hnL hnR r ζ' VL' VR' ω =
        tauR hnL hnR r (fun a : Stage => a.life)
          (fun (i : Fin nL) t (a : Stage) => a.V .left i t)
          (fun (j : Fin nR) t (a : Stage) => a.V .right j t) (X ω) :=
      tauR_congr hnL hnR r _ _ _ _ _ _ _ _ hζ (fun i t => hVL i t) (fun j t => hVR j t)
    refine ⟨?_, ?_⟩
    · rw [ht, hζ]; exact Iff.rfl
    · have hT : TR hnL hnR r ζ' VL' VR' ω =
          TR hnL hnR r (fun a : Stage => a.life)
            (fun (i : Fin nL) t (a : Stage) => a.V .left i t)
            (fun (j : Fin nR) t (a : Stage) => a.V .right j t) (X ω) := by
        unfold TR
        rw [ht]
      unfold cutState restartState
      rw [hT]
      simp only [hW, hVL, hVR]
      rfl
  have hA : AEMeasurable (cutState hnL hnR r) (stageLaw k w) :=
    aemeasurable_cutState hnL hnR r hk hw
  have hcint : ∀ g : St nL nR → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂c = ∫⁻ ω, g (cutState hnL hnR r (X ω)) ∂e.law := by
    intro g hg
    have h1 : ∫⁻ x, g x ∂c = ∫⁻ a, g (cutState hnL hnR r a) ∂(stageLaw k w) :=
      lintegral_map' hg.aemeasurable hA
    rw [h1, ← hlaw.2]
    refine lintegral_map' ?_ hXm.aemeasurable
    rw [hlaw.2]
    exact hg.comp_aemeasurable hA
  have hGc : e.law Gᶜ ≤ ENNReal.ofReal (ε / 2) := by
    have h := (hbound (fun _ => 1) measurable_const (fun _ => le_rfl)).2
    rw [lintegral_const, lintegral_const, measure_univ, Measure.restrict_apply_univ, one_mul,
      one_mul] at h
    rw [prob_compl_eq_one_sub hGm]
    exact tsub_le_iff_left.2 h
  have htwo : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  have hGeq : ∀ g : St nL nR → ℝ≥0∞,
      ∫⁻ ω in G, g (cutState hnL hnR r (X ω)) ∂e.law =
        ∫⁻ ω in G, g (restartState hnL hnR r ζ' W' VL' VR' ω) ∂e.law := fun g =>
    setLIntegral_congr_fun hGm fun ω hω => by rw [(hcut ω hω.2).2]
  refine ⟨?_, ?_, ?_⟩
  · intro g hg hg1
    rw [hcint g hg, ← lintegral_add_compl _ hGm, hGeq, ← htwo, ← add_assoc]
    refine add_le_add (hbound g hg hg1).1 ?_
    refine le_trans ?_ hGc
    refine le_trans (lintegral_mono fun ω => hg1 _) ?_
    rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
  · intro g hg hg1
    refine (hbound g hg hg1).2.trans (add_le_add ?_ ?_)
    · rw [hcint g hg, ← hGeq]
      exact setLIntegral_le_lintegral _ _
    · exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← hlaw.2, Measure.map_apply₀ hXm.aemeasurable
      (by rw [hlaw.2]; exact (nullMeasurableSet_cutOK hnL hnR r hk hw).compl)]
    have hsub : X ⁻¹' (cutOK hnL hnR r)ᶜ ⊆ Gᶜ := fun ω hω hG' =>
      hω ((hcut ω hG'.2).1.1 hG'.1)
    exact (measure_mono hsub).trans (hGc.trans (ENNReal.ofReal_le_ofReal (by linarith)))

/-! ### The entrance limit and the entrance with a near mark -/

/-- The word with a single right mark satisfies Leo's DS1 bounds. -/
private theorem isDS1Word_one {nL : ℕ} (hnL : 0 < nL) {ρL xL : Fin nL → ℝ} {ρR xR : Fin 1 → ℝ}
    (hord : IsOrderedForceWord xL xR) :
    InteractingSLE.Supp12.DS2.IsDS1Word 1 1 ((∑ i, |ρL i|) + ∑ j, |ρR j|) (min (ρL ⟨0, hnL⟩ + 2) (ρR 0 + 2))
      xL xR ρL ρR := by
  refine ⟨hord, fun i => ?_, fun j => ?_, fun i hi => ?_, fun j hj => ?_⟩
  · refine le_trans (Finset.single_le_sum (f := fun i => |ρL i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)) ?_
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · refine le_trans (Finset.single_le_sum (f := fun j => |ρR j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)) ?_
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · have hi0 : i = ⟨0, hnL⟩ := Fin.ext (by change (i:ℕ) = 0; omega)
    have hf : Finset.univ.filter (fun l => l ≤ i) = {⟨0, hnL⟩} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hi0]
      rw [Fin.le_def, Fin.ext_iff]
      change (l:ℕ) ≤ 0 ↔ (l:ℕ) = 0
      omega
    rw [hf, Finset.sum_singleton]
    exact min_le_left _ _
  · have hj0 : j = 0 := Subsingleton.elim _ _
    have hf : Finset.univ.filter (fun l : Fin 1 => l ≤ j) = {0} := by
      ext l
      simp [hj0, Subsingleton.elim l 0]
    rw [hf, Finset.sum_singleton]
    exact min_le_right _ _

private theorem seedSum_first {nL : ℕ} (hnL : 0 < nL) {ρL yL : Fin nL → ℝ}
    (hy0 : yL ⟨0, hnL⟩ = 0) (hy : StrictAnti yL) : seedSum yL ρL = ρL ⟨0, hnL⟩ := by
  have hf : Finset.univ.filter (fun i => yL i = 0) = {⟨0, hnL⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => hy.injective (by rw [h, hy0]), fun h => by rw [h, hy0]⟩
  unfold seedSum
  rw [hf, Finset.sum_singleton]

private theorem seedSum_one (ρR : Fin 1 → ℝ) : seedSum (fun _ : Fin 1 => (0:ℝ)) ρR = ρR 0 := by
  unfold seedSum
  simp

private theorem eventually_level {η : ℝ} (hη : 0 < η) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ≤ η / 4 ∧ r ≤ 1 ∧
      Real.exp (C ^ 2 * (((r ^ 2 / 16).toNNReal : ℝ≥0) : ℝ)) ≤ 1 + (ε / 2) ^ 2 := by
  have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have h2 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < min (η / 4) 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (by linarith) one_pos))
  have h3 : ∀ᶠ r in 𝓝[>] (0:ℝ), Real.exp (C ^ 2 * (r ^ 2 / 16)) < 1 + (ε / 2) ^ 2 := by
    refine nhdsWithin_le_nhds ?_
    have hc : Continuous fun r : ℝ => Real.exp (C ^ 2 * (r ^ 2 / 16)) := by fun_prop
    refine (hc.tendsto 0).eventually_lt_const ?_
    have : (0:ℝ) < (ε / 2) ^ 2 := by positivity
    simpa using this
  filter_upwards [h1, h2, h3] with r hr0 hr hexp
  refine ⟨hr0, (hr.trans_le (min_le_left _ _)).le, (hr.trans_le (min_le_right _ _)).le, ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  exact hexp.le

private theorem level_quarter {η r : ℝ} (hη : 0 < η) (hr0 : 0 < r) (hrη : r ≤ η / 4) :
    (r.toNNReal : ℝ) ^ 2 / (8 * (η / 2) ^ 2) ≤ 1 / 4 := by
  rw [Real.coe_toNNReal r hr0.le, div_le_iff₀ (by positivity)]
  nlinarith

variable {k : ℝ} {nL : ℕ} (hnL : 0 < nL) {ρL yL : Fin nL → ℝ} {ρR : Fin 1 → ℝ} {η : ℝ}
  {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {U' : ℝ → Ω' → ℝ}

/-- The word with its right mark at the launch: Leo's entrance bound, the failure probability and
the support of the limit. -/
theorem entrance_limit (hk : 0 < k) (hρL : -2 < ρL ⟨0, hnL⟩) (hρR : -2 < ρR 0)
    (hy0 : yL ⟨0, hnL⟩ = 0) (hy : StrictAnti yL) (hη : 0 < η) (hyη : ∀ i, yL i ≠ 0 → yL i ≤ -η)
    (hU : IsJacobiMP k (ρL ⟨0, hnL⟩ + 2) (ρR 0 + 2) P' U') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let m := (vLaw (R := r.toNNReal) hU : Measure C(Icc (0 : ℝ≥0) r.toNNReal, ℝ)).map
        (restartMap (η / 2) yL (fun _ : Fin 1 => (0:ℝ)))
      let c := cutLaw hnL one_pos r k (mkWord ρL ρR yL fun _ => 0)
      TVLe c m (ENNReal.ofReal ε) ∧ TVLe m c (ENNReal.ofReal ε) ∧ m (Good nL 1)ᶜ = 0 ∧
        stageLaw k (mkWord ρL ρR yL fun _ => 0) (cutOK hnL one_pos r)ᶜ ≤ ENNReal.ofReal ε := by
  have hle0 : ∀ i, yL i ≤ 0 := fun i => by
    rw [← hy0]; exact hy.antitone (Nat.zero_le _)
  have hord : IsOrderedForceWord yL (fun _ : Fin 1 => (0:ℝ)) :=
    ⟨hy.antitone, hle0, monotone_const, fun _ => le_rfl⟩
  have hds := isDS1Word_one hnL (ρL := ρL) (ρR := ρR) hord
  set Rw : ℝ := (∑ i, |ρL i|) + ∑ j, |ρR j| with hRw
  set ε' : ℝ := min (ρL ⟨0, hnL⟩ + 2) (ρR 0 + 2) with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) (by linarith)
  have hfarL : ∀ i : Fin nL, 1 ≤ (i : ℕ) → yL i ≤ -η := by
    intro i hi
    refine hyη i (ne_of_lt ?_)
    rw [← hy0]
    exact hy (show (0:ℕ) < i from hi)
  have hfarR : ∀ j : Fin 1, 1 ≤ (j : ℕ) → η ≤ (fun _ : Fin 1 => (0:ℝ)) j := by
    intro j hj
    exact absurd hj (by omega)
  obtain ⟨Ω, mΩ, P, hprob, 𝓖, W, VL, VR, B, ζ, N, hG, htr⟩ :=
    stage_transfer (ρL := ρL) (ρR := ρR) hk hord (not_thr_seed hε'0 hη hds hfarL hfarR)
  have hU2 : IsJacobiMP k (seedSum yL ρL + 2) (seedSum (fun _ : Fin 1 => (0:ℝ)) ρR + 2) P' U' := by
    rw [seedSum_first hnL hy0 hy, seedSum_one]; exact hU
  filter_upwards [eventually_level hη (driftC k nL 1 Rw η) hε] with r ⟨hr0, hrη, hr1, hCe⟩
  have hRr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0.le
  have hq := level_quarter hη hr0 hrη
  have hq1 : (r.toNNReal : ℝ) ^ 2 / (8 * (η / 2) ^ 2) < 1 := by linarith
  have hδ : 0 < η / 2 := by linarith
  have hRpos : (0:ℝ≥0) < r.toNNReal := Real.toNNReal_pos.2 hr0
  have hΦc : Continuous (restartMap (R := r.toNNReal) (η / 2) yL (fun _ : Fin 1 => (0:ℝ))) :=
    continuous_restartMap hRpos hδ hq1 yL _
  intro m c
  have hmres : ((restartLaw r.toNNReal (η / 2) yL (fun _ : Fin 1 => (0:ℝ)) hU2 :
      ProbabilityMeasure (St nL 1)) : Measure (St nL 1)) = m := rfl
  have hmprob : IsProbabilityMeasure m := by rw [← hmres]; infer_instance
  obtain ⟨h1, h2, h3⟩ := htr hnL one_pos r hr0 (by linarith) m ε hε (by
    intro g hg hg1
    have h := entranceBound_of_good hnL one_pos hk hε'0 hη hy0
      (rfl : (fun _ : Fin 1 => (0:ℝ)) ⟨0, one_pos⟩ = 0) hyη (fun _ h => absurd rfl h) hfarL hfarR
      hds hr0 hrη hr1 hq1 (by linarith : 0 < ε / 2) hCe hG hU2 g hg hg1
    rw [hmres] at h
    exact h)
  refine ⟨h1, h2, ?_, h3⟩
  have hV : Measurable fun ω => vPath (R := r.toNNReal) (U' · ω) (hU.2.1 ω) :=
    measurable_vPath hU.2.2.1 hU.2.1
  have hgoodm : ∀ᵐ V ∂(vLaw (R := r.toNNReal) hU : Measure C(Icc (0 : ℝ≥0) r.toNNReal, ℝ)),
      restartMap (η / 2) yL (fun _ : Fin 1 => (0:ℝ)) V ∈ Good nL 1 := by
    change ∀ᵐ V ∂(P'.map fun ω => vPath (R := r.toNNReal) (U' · ω) (hU.2.1 ω)), _
    refine (ae_map_iff hV.aemeasurable (hΦc.measurable (measurableSet_Good nL 1))).2 ?_
    filter_upwards [ae_angle_Ioo hk (by linarith : (0:ℝ) < ρL ⟨0, hnL⟩ + 2)
      (by linarith : (0:ℝ) < ρR 0 + 2) hU (Real.log r)] with ω hω
    refine restartMap_mem_Good hδ hq (η := η) (by rw [hRr]; linarith) hnL hy0 hy hyη _ ?_
    have hmem : ((r.toNNReal : ℝ≥0) : ℝ) ∈ Ioc (0:ℝ) (r.toNNReal : ℝ≥0) :=
      ⟨by rw [hRr]; exact hr0, le_rfl⟩
    rw [ang_vPath_eq (hU.2.1 ω) (fun v => hU.1 v ω) hmem, hRr]
    exact hω
  change (Measure.map _ _) (Good nL 1)ᶜ = 0
  rw [Measure.map_apply hΦc.measurable (measurableSet_Good nL 1).compl]
  exact ae_iff.1 hgoodm

/-- The word with its right mark at `e n`. -/
theorem entrance_near (hk : 0 < k) (hρL : -2 < ρL ⟨0, hnL⟩) (hρR : -2 < ρR 0)
    (hy0 : yL ⟨0, hnL⟩ = 0) (hy : StrictAnti yL) (hη : 0 < η) (hyη : ∀ i, yL i ≠ 0 → yL i < -η)
    (hU : IsJacobiMP k (ρL ⟨0, hnL⟩ + 2) (ρR 0 + 2) P' U') {xL : ℕ → Fin nL → ℝ}
    (hx0 : ∀ n, xL n ⟨0, hnL⟩ = 0) (hxa : ∀ n, StrictAnti (xL n))
    (hx : ∀ i, Tendsto (fun n => xL n i) atTop (𝓝 (yL i))) {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (he0 : Tendsto e atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ≥0) r.toNNReal, ℝ),
      Tendsto Q atTop (𝓝 (vLaw (R := r.toNNReal) hU)) ∧ ∀ᶠ n in atTop,
        let m := (Q n : Measure C(Icc (0 : ℝ≥0) r.toNNReal, ℝ)).map fun V =>
          let q := nearMap (η / 2) yL (fun _ : Fin 1 => (0:ℝ)) (fun i => xL n i - e n) (fun _ => 0) V
          (e n + q.1, q.2)
        let c := cutLaw hnL one_pos r k (mkWord ρL ρR (xL n) fun _ => e n)
        TVLe c m (ENNReal.ofReal ε) ∧ TVLe m c (ENNReal.ofReal ε) ∧
          stageLaw k (mkWord ρL ρR (xL n) fun _ => e n) (cutOK hnL one_pos r)ᶜ ≤ ENNReal.ofReal ε := by
  set Rw : ℝ := (∑ i, |ρL i|) + ∑ j, |ρR j| with hRw
  set ε' : ℝ := min (ρL ⟨0, hnL⟩ + 2) (ρR 0 + 2) with hε'
  have hε'0 : 0 < ε' := lt_min (by linarith) (by linarith)
  have hδ : 0 < η / 2 := by linarith
  have haL : (0:ℝ) < ρL ⟨0, hnL⟩ + 2 := by linarith
  have haR : (0:ℝ) < ρR 0 + 2 := by linarith
  -- the marks away from the launch are eventually far
  have hfar : ∀ᶠ n in atTop, ∀ i, yL i ≠ 0 → xL n i < -η := by
    refine eventually_all.2 fun i => ?_
    by_cases h : yL i = 0
    · exact Eventually.of_forall fun n h' => absurd h h'
    · exact ((hx i).eventually_lt_const (hyη i h)).mono fun n hn _ => hn
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hfar
  have hzero : ∀ i, yL i = 0 ↔ i = ⟨0, hnL⟩ := fun i =>
    ⟨fun h => hy.injective (by rw [h, hy0]), fun h => by rw [h, hy0]⟩
  set yR : Fin 1 → ℝ := fun _ => 0 with hyR
  have hsL : seedSum yL ρL = ρL ⟨0, hnL⟩ := seedSum_first hnL hy0 hy
  have hsR : seedSum yR ρR = ρR 0 := seedSum_one ρR
  -- the data of one far word: the good evolution, the cover and the Jacobi process
  have hdata : ∀ j : ℕ, ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (𝓖 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin 1 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ)
      (ζ : Ω → ℝ≥0∞) (N : Set Ω) (Q : Measure Ω) (_ : IsProbabilityMeasure Q) (U : ℝ → Ω → ℝ),
      IsGoodEvolution k (xL (j + N0)) (fun _ => e (j + N0)) ρL ρR P 𝓖 W VL VR B ζ N ∧
      Q = girsanovMeasure P 𝓖 B (weightDrift k (η / 2) ρL (seedW yL ρL) ρR (seedW yR ρR)
        (entT (η / 2) yL yR ζ W VL VR) ζ W VL VR) (1 + 1) ∧
      IsJacobiFrom k (ρL ⟨0, hnL⟩ + 2) (ρR 0 + 2) Q U (Real.log (e (j + N0))) ∧
      (∀ u ≤ Real.log (e (j + N0)), ∀ ω, U u ω = 0) ∧
      (∀ (r : ℝ), 0 < r → e (j + N0) < r → r ≤ η / 4 → r ≤ 1 → ∀ (hUc : ∀ ω, Continuous (U · ω)),
        ∀ᵐ ω ∂Q, ω ∈ {ω | tauR hnL one_pos r ζ VL VR ω < ζ ω} ∩ Nᶜ ∧
          restartState hnL one_pos r ζ W VL VR ω =
            (let q := nearMap (R := r.toNNReal) (η / 2) yL yR (fun i => xL (j + N0) i - e (j + N0))
              (fun _ => 0) (vPath (U · ω) (hUc ω))
             (e (j + N0) + q.1, q.2))) ∧
      (∀ (hnL' : 0 < nL) (hnR : 0 < 1) (r : ℝ), 0 < r → r ≤ 4 →
        ∀ (m : Measure (St nL 1)) [IsProbabilityMeasure m] (ε : ℝ), 0 < ε →
        (∀ g : St nL 1 → ℝ≥0∞, Measurable g → (∀ x, g x ≤ 1) →
          (∫⁻ ω in {ω | tauR hnL' hnR r ζ VL VR ω < ζ ω} ∩ Nᶜ,
              g (restartState hnL' hnR r ζ W VL VR ω) ∂P ≤
            ∫⁻ x, g x ∂m + ENNReal.ofReal (ε / 2)) ∧
          ∫⁻ x, g x ∂m ≤ ∫⁻ ω in {ω | tauR hnL' hnR r ζ VL VR ω < ζ ω} ∩ Nᶜ,
              g (restartState hnL' hnR r ζ W VL VR ω) ∂P + ENNReal.ofReal (ε / 2)) →
        TVLe (cutLaw hnL' hnR r k (mkWord ρL ρR (xL (j + N0)) fun _ => e (j + N0))) m
            (ENNReal.ofReal ε) ∧
          TVLe m (cutLaw hnL' hnR r k (mkWord ρL ρR (xL (j + N0)) fun _ => e (j + N0)))
            (ENNReal.ofReal ε) ∧
          stageLaw k (mkWord ρL ρR (xL (j + N0)) fun _ => e (j + N0)) (cutOK hnL' hnR r)ᶜ ≤
            ENNReal.ofReal ε) := by
    intro j
    set n := j + N0 with hn
    have hxf : ∀ i, yL i ≠ 0 → xL n i < -η := hN0 n (by omega)
    set xR : Fin 1 → ℝ := fun _ => e n with hxR
    have hxzero : ∀ i, yL i = 0 → xL n i = 0 := fun i h => by
      rw [(hzero i).1 h]; exact hx0 n
    have hle0 : ∀ i, xL n i ≤ 0 := fun i => by
      rw [← hx0 n]; exact (hxa n).antitone (Nat.zero_le _)
    have hord : IsOrderedForceWord (xL n) xR :=
      ⟨(hxa n).antitone, hle0, monotone_const, fun _ => (he n).le⟩
    have hds := isDS1Word_one hnL (ρL := ρL) (ρR := ρR) hord
    -- two far parameters for Leo's threshold: any positive level below the marks
    set η' : ℝ := min η (e n) with hη'
    have hη'0 : 0 < η' := lt_min hη (he n)
    have hfarL : ∀ i : Fin nL, 1 ≤ (i : ℕ) → xL n i ≤ -η' := by
      intro i hi
      have h0 : yL i ≠ 0 := fun h => by
        rw [(hzero i).1 h] at hi
        exact absurd hi (by simp)
      linarith [hxf i h0, min_le_left η (e n)]
    have hfarR : ∀ j : Fin 1, 1 ≤ (j : ℕ) → η' ≤ xR j := by
      intro j hj
      exact absurd hj (by omega)
    obtain ⟨Ω, mΩ, P, hprob, 𝓖, W, VL, VR, B, ζ, N, hG, htr⟩ :=
      stage_transfer (ρL := ρL) (ρR := ρR) hk hord (not_thr_seed hε'0 hη'0 hds hfarL hfarR)
    have hG' := hG
    obtain ⟨hE, hrc, hWc, hVLc, hVRc, hBc, hW0, hVL0, hVR0, hζ0, hNm, hNn, hnull, hNp⟩ := hG'
    have : 𝓖.IsRightContinuous := hrc
    have hδL : ∀ i, yL i ≠ 0 → η / 2 < -xL n i := fun i hi => by linarith [hxf i hi]
    have hδR : ∀ j : Fin 1, yR j ≠ 0 → η / 2 < xR j := fun _ h => absurd rfl h
    have hsL' : -2 < seedSum yL ρL := by rw [hsL]; exact hρL
    have hsR' : -2 < seedSum yR ρR := by rw [hsR]; exact hρR
    obtain ⟨Gw, Gl, Gr, ζG, hQ, hEG, hae⟩ :=
      IGBlueprint.Lib.N8_2NearCover.exists_near_cover_path (e := e n) hk hord hδ hδL hδR
        hxzero (fun _ _ => rfl) (pL := ⟨0, hnL⟩) (pR := 0) hy0 rfl hsL' hsR' hE hWc hVLc hVRc hBc
        hW0 hVL0 hVR0 hζ0 hnull
    set θ := weightDrift k (η / 2) ρL (seedW yL ρL) ρR (seedW yR ρR)
      (entT (η / 2) yL yR ζ W VL VR) ζ W VL VR with hθ
    set Q := girsanovMeasure P 𝓖 B θ (1 + 1) with hQdef
    have hQp : IsProbabilityMeasure Q := hQ
    obtain ⟨U, hUf, hU0, hUae⟩ :=
      IGBlueprint.Lib.N8_2NearBridge.exists_isJacobiFrom_logAngle hEG (he n) hk
        (by rw [hsL]; exact hρL) (by rw [hsR]; exact hρR)
    rw [hsL, hsR] at hUf
    refine ⟨Ω, mΩ, P, hprob, 𝓖, W, VL, VR, B, ζ, N, Q, hQp, U, hG, rfl, hUf, hU0, ?_, htr⟩
    intro r hr0 her hrη hr1 hUc
    have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
    have hNQ : ∀ᵐ ω ∂Q, ω ∉ N := hQP.ae_le (measure_eq_zero_iff_ae_notMem.1 hNn)
    have hTle : ∀ s : ℝ≥0, MeasurableSet[𝓖 s] {ω | entT (η / 2) yL yR ζ W VL VR ω ≤ s} :=
      measurableSet_entT_le hδ.le hE.2.1 hE.2.2.1 hE.2.2.2.1 hWc hVLc hVRc
    have hTζ : ∀ ω, entT (η / 2) yL yR ζ W VL VR ω ≤ ζ ω := entT_le_lifetime hδ.le
    obtain ⟨hθp, hθb, -⟩ := hE.isSLEEvolutionUpTo.weightDrift_props (seedW yL ρL) (seedW yR ρR)
      hTle hTζ hδ
    have hbc : ∀ ω, Continuous (girsanovProcess B θ · ω) := fun ω =>
      (hBc ω).add (Girsanov.continuous_drift hθp hθb ω)
    filter_upwards [hae, hUae, hNQ] with ω h hUω hωN
    obtain ⟨hζG, hlt, hpath, hpG, hpQ, hagree⟩ := h
    rw [hζG] at hpG
    have h9 := near_restartState_eq hnL one_pos (W := W) (VL := VL) (VR := VR) (Z := ζ) (ω := ω)
      (yL := yL) (yR := yR) (η := η) (r := r) (e := e n) (he n) hk hpath.isForcePath hpQ hsL' hsR'
      (hbc ω) hpG hagree hlt (U := fun u => U u ω) (hUc ω) (fun v => hUf.mem_Icc v ω)
      (fun u => by rw [hUω u, hζG]) hy0 rfl hxzero (fun _ _ => rfl) (fun i hi => (hxf i hi).le)
      (fun _ h => absurd rfl h) hr0 her hrη hr1
    refine ⟨⟨h9.1, hωN⟩, ?_⟩
    have hz : (fun j : Fin 1 => xR j - e n) = fun _ => 0 := by
      funext j; simp [hxR]
    rw [h9.2, hz]
  choose Ω mΩ P hP 𝓖 W VL VR B ζ N Q hQ U hG hQdef hUf hU0 hae htr using hdata
  have hws : Tendsto (fun j => Real.log (e (j + N0))) atTop atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact he0.comp (tendsto_add_atTop_nat N0)
    · exact Eventually.of_forall fun j => he _
  have hqp : ∀ j, IGBlueprint.Lib.N8_2NearConv.QuartProc
      (InteractingSLE.Supp12.Aux4.quartC k (ρL ⟨0, hnL⟩ + 2) (ρR 0 + 2)) (Q j) (U j) := fun j =>
    IGBlueprint.Lib.N8_2NearConv.quartProc_of_from hk.le haL.le haR.le (hUf j) (hU0 j)
  filter_upwards [eventually_level hη (driftC k nL 1 Rw η) hε] with r ⟨hr0, hrη, hr1, hCe⟩
  have hRr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0.le
  have hq := level_quarter hη hr0 hrη
  have hq1 : (r.toNNReal : ℝ) ^ 2 / (8 * (η / 2) ^ 2) < 1 := by linarith
  have hRpos : (0:ℝ≥0) < r.toNNReal := Real.toNNReal_pos.2 hr0
  let Qr : ℕ → ProbabilityMeasure C(Icc (0 : ℝ≥0) r.toNNReal, ℝ) := fun n =>
    if N0 ≤ n then IGBlueprint.Lib.N8_2NearConv.qLaw (R := r.toNNReal) (hqp (n - N0))
    else vLaw (R := r.toNNReal) hU
  have hQr : ∀ j, Qr (j + N0) = IGBlueprint.Lib.N8_2NearConv.qLaw (R := r.toNNReal) (hqp j) := by
    intro j
    have h : j + N0 - N0 = j := Nat.add_sub_cancel _ _
    simp only [Qr, if_pos (Nat.le_add_left N0 j)]
    congr 1 <;> rw [h]
  refine ⟨Qr, ?_, ?_⟩
  · refine (tendsto_add_atTop_iff_nat N0).1 ?_
    simp only [hQr]
    exact IGBlueprint.Lib.N8_2NearConv.tendsto_qLaw hRpos hk.le haL haR hws hUf hU0 hU
  have hsmall : ∀ᶠ n in atTop, e n < r := he0.eventually_lt_const hr0
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hsmall
  refine eventually_atTop.2 ⟨max N0 N1, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + N0 :=
    ⟨n - N0, (Nat.sub_add_cancel ((le_max_left _ _).trans hn)).symm⟩
  have her : e (j + N0) < r := hN1 _ ((le_max_right _ _).trans hn)
  rw [hQr j]
  intro m c
  have := hP j
  have := hQ j
  set Φ : C(Icc (0 : ℝ≥0) r.toNNReal, ℝ) → St nL 1 := fun V =>
    let q := nearMap (η / 2) yL (fun _ : Fin 1 => (0:ℝ)) (fun i => xL (j + N0) i - e (j + N0))
      (fun _ => 0) V
    (e (j + N0) + q.1, q.2) with hΦ
  have hΦc : Continuous Φ := by
    set xt : Fin nL → ℝ := fun i => if yL i = 0 then 0 else xL (j + N0) i - e (j + N0) with hxt
    have hxt0 : ∀ i, yL i ≠ 0 → xt i ≠ 0 := by
      intro i hi
      have h := hN0 (j + N0) (Nat.le_add_left _ _) i hi
      simp only [hxt, if_neg hi]
      exact ne_of_lt (by linarith [he (j + N0)])
    have h1 : ∀ V : C(Icc (0 : ℝ≥0) r.toNNReal, ℝ),
        nearMap (η / 2) yL (fun _ : Fin 1 => (0:ℝ)) (fun i => xL (j + N0) i - e (j + N0))
          (fun _ => 0) V = restartMap (η / 2) xt (fun _ : Fin 1 => (0:ℝ)) V := by
      intro V
      unfold restartMap nearMap
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
      · by_cases h : yL i = 0
        · simp [hxt, h]
        · have := hxt0 i h
          simp only [hxt, if_neg h] at this ⊢
          rw [if_neg this]
      · simp
    have h := continuous_restartMap (R := r.toNNReal) hRpos hδ hq1 xt (fun _ : Fin 1 => (0:ℝ))
    have e2 : Φ = fun V => (e (j + N0) + (restartMap (η / 2) xt (fun _ : Fin 1 => (0:ℝ)) V).1,
        (restartMap (η / 2) xt (fun _ : Fin 1 => (0:ℝ)) V).2) := by
      funext V
      simp only [hΦ, h1 V]
    rw [e2]
    exact (continuous_const.add h.fst).prodMk h.snd
  set vp : Ω j → C(Icc (0 : ℝ≥0) r.toNNReal, ℝ) := fun ω =>
    vPath (R := r.toNNReal) (U j · ω) ((hqp j).continuous ω) with hvp
  have hvm : Measurable vp := measurable_vPath (hqp j).measurable (hqp j).continuous
  have hm : m = ((Q j).map vp).map Φ := rfl
  have hmprob : IsProbabilityMeasure m := by
    rw [hm]
    have : IsProbabilityMeasure ((Q j).map vp) := (Measure.isProbabilityMeasure_map_iff hvm.aemeasurable).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff hΦc.measurable.aemeasurable).2 this
  obtain ⟨h1, h2, h3⟩ := htr j hnL one_pos r hr0 (by linarith) m ε hε (by
    intro g hg hg1
    obtain ⟨hE, hrc, hWc, hVLc, hVRc, hBc, hW0, hVL0, hVR0, hζ0, hNm, hNn, hnull, hNp⟩ := hG j
    have hTle : ∀ s : ℝ≥0, MeasurableSet[𝓖 j s]
        {ω | entT (η / 2) yL yR (ζ j) (W j) (VL j) (VR j) ω ≤ s} :=
      measurableSet_entT_le hδ.le hE.2.1 hE.2.2.1 hE.2.2.2.1 hWc hVLc hVRc
    have hTζ : ∀ ω, entT (η / 2) yL yR (ζ j) (W j) (VL j) (VR j) ω ≤ ζ j ω :=
      entT_le_lifetime hδ.le
    obtain ⟨hθp, hθb, hθreg⟩ := hE.isSLEEvolutionUpTo.weightDrift_props (seedW yL ρL)
      (seedW yR ρR) hTle hTζ hδ
    have := isFilteredPreBrownian_of_isFilteredBrownianReal hE.1
    have hRw0 : ∀ i : Fin nL, |ρL i| ≤ Rw := fun i =>
      (isDS1Word_one hnL (ρL := ρL) (ρR := ρR) (xL := xL (j + N0)) (xR := fun _ => e (j + N0))
        ⟨(hxa _).antitone, fun i => by rw [← hx0 (j + N0)]; exact (hxa _).antitone (Nat.zero_le _),
          monotone_const, fun _ => (he _).le⟩).2.1 i
    have hRw1 : ∀ i : Fin 1, |ρR i| ≤ Rw := fun i =>
      (isDS1Word_one hnL (ρL := ρL) (ρR := ρR) (xL := xL (j + N0)) (xR := fun _ => e (j + N0))
        ⟨(hxa _).antitone, fun i => by rw [← hx0 (j + N0)]; exact (hxa _).antitone (Nat.zero_le _),
          monotone_const, fun _ => (he _).le⟩).2.2.1 i
    have hseed : ∀ {p : ℕ} (y ρ : Fin p → ℝ) (i : Fin p), |seedW y ρ i - ρ i| ≤ |ρ i| := by
      intro p y ρ i
      unfold seedW
      split_ifs <;> simp
    have hsum : (∑ l, |weightDiff ρL (seedW yL ρL) ρR (seedW yR ρR) l|) ≤
        ((nL + 1 : ℕ) : ℝ) * Rw := by
      have h : ∀ l, |weightDiff ρL (seedW yL ρL) ρR (seedW yR ρR) l| ≤ Rw := by
        intro l
        refine Fin.addCases (fun i => ?_) (fun i => ?_) l
        · simp only [weightDiff, Fin.addCases_left]
          exact (hseed _ _ _).trans (hRw0 i)
        · simp only [weightDiff, Fin.addCases_right]
          exact (hseed _ _ _).trans (hRw1 i)
      refine (Finset.sum_le_sum fun l _ => h l).trans (le_of_eq ?_)
      simp
    have hC0 : 0 ≤ |1 / Real.sqrt k| *
        ((∑ l, |weightDiff ρL (seedW yL ρL) ρR (seedW yR ρR) l|) * (η / 2)⁻¹) := by positivity
    have hCle : |1 / Real.sqrt k| *
        ((∑ l, |weightDiff ρL (seedW yL ρL) ρR (seedW yR ρR) l|) * (η / 2)⁻¹) ≤
          driftC k nL 1 Rw η := by
      unfold driftC
      gcongr
    have hCe' := (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 hCle 2)
      (NNReal.coe_nonneg (r ^ 2 / 16).toNNReal))).trans hCe
    have ht2 : (r ^ 2 / 16).toNNReal ≤ 1 + 1 := by
      rw [Real.toNNReal_le_iff_le_coe]; push_cast; nlinarith
    set A := {ω | tauR hnL one_pos r (ζ j) (VL j) (VR j) ω < ζ j ω} ∩ (N j)ᶜ with hA
    have hAm : MeasurableSet A :=
      (isStoppingTime_TR hnL one_pos (r := r) hE.2.2.1 hE.2.2.2.1 hVLc hVRc).measurableSpace_le _
        (measurableSet_tauR_lt hnL one_pos hE.2.2.1 hE.2.2.2.1 hVLc hVRc (hnull _ hNm hNn)
          (fun ω hω => (hNp ω hω).isForcePath) hr0.le (by linarith))
    have hgm := measurable_restart_indicator hnL one_pos hr0 (by linarith) (hG j) hg
    have hTV := lintegral_le_girsanov_add (B := B j) hθp.stronglyAdapted hθb hθreg ht2
      (by linarith : 0 < ε / 2) hCe' hgm (fun ω => by
        by_cases hω : ω ∈ A
        · rw [indicator_of_mem hω]; exact hg1 _
        · rw [indicator_of_notMem hω]; exact zero_le)
    rw [← hQdef j, ← hA, lintegral_indicator hAm, lintegral_indicator hAm] at hTV
    have hQm : ∫⁻ ω in A, g (restartState hnL one_pos r (ζ j) (W j) (VL j) (VR j) ω) ∂(Q j) =
        ∫⁻ x, g x ∂m := by
      rw [hm, lintegral_map hg hΦc.measurable, lintegral_map (f := fun V => g (Φ V))
        (hg.comp hΦc.measurable) hvm, ← lintegral_indicator hAm]
      refine lintegral_congr_ae ?_
      filter_upwards [hae j r hr0 her hrη hr1 (hqp j).continuous] with ω h
      rw [indicator_of_mem h.1, h.2]
    rw [hQm] at hTV
    exact hTV)
  exact ⟨h1, h2, h3⟩

/-! ### Entrance with one near mark -/

private theorem continuous_nearMap {R : ℝ≥0} (hR : 0 < R) {nL nR : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hk : (R:ℝ) ^ 2 / (8 * δ ^ 2) < 1) (yL : Fin nL → ℝ) (yR : Fin nR → ℝ) (pL : Fin nL → ℝ)
    (pR : Fin nR → ℝ) : Continuous (nearMap (R := R) δ yL yR pL pR) := by
  have hR' : (R : ℝ) ≠ 0 := (NNReal.coe_pos.2 hR).ne'
  have hRmem : (R : ℝ) ∈ Icc (0 : ℝ) R := ⟨NNReal.coe_nonneg R, le_rfl⟩
  unfold nearMap
  refine (continuous_drv hR').prodMk ((continuous_pi fun i => ?_).prodMk
    (continuous_pi fun j => ?_))
  · refine Continuous.sub ?_ (continuous_drv hR')
    split_ifs
    · exact InteractingSLE.Supp12.Aux4.continuous_low _
    · exact continuous_mark (isCut_FL hδ) hk _ hRmem
  · refine Continuous.sub ?_ (continuous_drv hR')
    split_ifs
    · exact InteractingSLE.Supp12.Aux4.continuous_upp _
    · exact continuous_mark (isCut_FR hδ) hk _ hRmem

/-- **Entrance with one near mark.** The left marks converge, the single right mark tends to `0`. -/
theorem entranceConv {k : ℝ} (hk : 0 < k) {nL : ℕ} (hnL : 0 < nL) (ρL : Fin nL → ℝ) (ρR : Fin 1 → ℝ)
    (hρL : -2 < ρL ⟨0, hnL⟩) (hρR : -2 < ρR 0) {yL : Fin nL → ℝ} (hy0 : yL ⟨0, hnL⟩ = 0)
    (hy : StrictAnti yL) {xL : ℕ → Fin nL → ℝ} (hx0 : ∀ n, xL n ⟨0, hnL⟩ = 0)
    (hxa : ∀ n, StrictAnti (xL n)) (hx : ∀ i, Tendsto (fun n => xL n i) atTop (𝓝 (yL i)))
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ (m : ProbabilityMeasure (St nL 1)) (M : ℕ → ProbabilityMeasure (St nL 1)),
      Tendsto M atTop (𝓝 m) ∧ (m : Measure (St nL 1)) (Good nL 1)ᶜ = 0 ∧
      TVLe (cutLaw hnL one_pos r k (mkWord ρL ρR yL fun _ => 0)) m (ENNReal.ofReal ε) ∧
      TVLe (m : Measure (St nL 1)) (cutLaw hnL one_pos r k (mkWord ρL ρR yL fun _ => 0))
        (ENNReal.ofReal ε) ∧
      stageLaw k (mkWord ρL ρR yL fun _ => 0) (cutOK hnL one_pos r)ᶜ ≤ ENNReal.ofReal ε ∧
      ∀ᶠ n in atTop,
        TVLe (cutLaw hnL one_pos r k (mkWord ρL ρR (xL n) fun _ => e n)) (M n) (ENNReal.ofReal ε) ∧
        TVLe (M n : Measure (St nL 1)) (cutLaw hnL one_pos r k (mkWord ρL ρR (xL n) fun _ => e n))
          (ENNReal.ofReal ε) ∧
        stageLaw k (mkWord ρL ρR (xL n) fun _ => e n) (cutOK hnL one_pos r)ᶜ ≤ ENNReal.ofReal ε := by
  have hle0 : ∀ i, yL i ≤ 0 := fun i => by
    rw [← hy0]; exact hy.antitone (Nat.zero_le _)
  obtain ⟨η, hη, hyη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ i, yL i ≠ 0 → yL i < -η := by
    have h : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ i, yL i ≠ 0 → yL i < -η := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : yL i = 0
      · exact Eventually.of_forall fun _ h => absurd hi h
      · have hlt : (0:ℝ) < -yL i := neg_pos.2 (lt_of_le_of_ne (hle0 i) hi)
        have hev : ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Iio (-yL i) := nhdsWithin_le_nhds (Iio_mem_nhds hlt)
        refine hev.mono fun η h _ => ?_
        have : η < -yL i := h
        linarith
    obtain ⟨η, h1, h2⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioi (0:ℝ) from self_mem_nhdsWithin).and h).exists
    exact ⟨η, h1, h2⟩
  have haL : (0:ℝ) < ρL ⟨0, hnL⟩ + 2 := by linarith
  have haR : (0:ℝ) < ρR 0 + 2 := by linarith
  have hU := InteractingSLE.Sec2.JacobiExists.isJacobiMP_jacU hk haL haR
  have hδ : 0 < η / 2 := by linarith
  filter_upwards [eventually_level hη 0 hε,
    entrance_limit hnL hk hρL hρR hy0 hy hη (fun i h => (hyη i h).le) hU hε,
    entrance_near hnL hk hρL hρR hy0 hy hη hyη hU hx0 hxa hx he he0 hε]
    with r hr hlim hnear
  obtain ⟨hr0, hrη, -, -⟩ := hr
  obtain ⟨Q, hQ, hn⟩ := hnear
  have hRpos : (0:ℝ≥0) < r.toNNReal := Real.toNNReal_pos.2 hr0
  have hq := level_quarter hη hr0 hrη
  have hq1 : (r.toNNReal : ℝ) ^ 2 / (8 * (η / 2) ^ 2) < 1 := by linarith
  set yR : Fin 1 → ℝ := fun _ => 0 with hyR
  set Φ₀ : C(Icc (0 : ℝ≥0) r.toNNReal, ℝ) → St nL 1 := restartMap (η / 2) yL yR with hΦ₀
  set Φ : ℕ → C(Icc (0 : ℝ≥0) r.toNNReal, ℝ) → St nL 1 := fun n V =>
    (e n + (nearMap (η / 2) yL yR (fun i => xL n i - e n) (fun _ => 0) V).1,
      (nearMap (η / 2) yL yR (fun i => xL n i - e n) (fun _ => 0) V).2) with hΦ
  have hΦ₀c : Continuous Φ₀ := continuous_restartMap hRpos hδ hq1 yL yR
  have hΦc : ∀ n, Continuous (Φ n) := fun n => by
    have h := continuous_nearMap hRpos hδ hq1 yL yR (fun i => xL n i - e n) (fun _ => 0)
    exact (continuous_const.add h.fst).prodMk h.snd
  set m : ProbabilityMeasure (St nL 1) := (vLaw (R := r.toNNReal) hU).map Φ₀ with hmdef
  set M : ℕ → ProbabilityMeasure (St nL 1) := fun n => (Q n).map (Φ n) with hMdef
  have hm : (m : Measure (St nL 1)) =
      (vLaw (R := r.toNNReal) hU : Measure C(Icc (0 : ℝ≥0) r.toNNReal, ℝ)).map Φ₀ := rfl
  have hM : ∀ n, (M n : Measure (St nL 1)) =
      (Q n : Measure C(Icc (0 : ℝ≥0) r.toNNReal, ℝ)).map (Φ n) := fun n => rfl
  obtain ⟨h1, h2, h3, h4⟩ := hlim
  refine ⟨m, M, ?_, h3, h1, h2, h4, hn⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  have h := tendsto_nearMap hRpos hδ hq1 yL yR (pL := fun n i => xL n i - e n)
    (pR := fun _ _ => 0) (fun i _ => by simpa using (hx i).sub he0)
    (fun _ h => absurd rfl h) he0 hQ g
  rw [hm, integral_map hΦ₀c.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  refine h.congr fun n => ?_
  rw [hM, integral_map (hΦc n).measurable.aemeasurable g.continuous.aestronglyMeasurable]


/-! ### The mirrored entrance -/

private def reflSt {nL nR : ℕ} (x : St nR nL) : St nL nR :=
  (-x.1, (fun i => -x.2.2 i, fun j => -x.2.1 j))

private theorem continuous_reflSt {nL nR : ℕ} : Continuous (reflSt (nL := nL) (nR := nR)) := by
  unfold reflSt
  fun_prop

private theorem reflSt_preimage_Good {nL nR : ℕ} :
    reflSt ⁻¹' Good nL nR = Good nR nL := by
  ext x
  simp only [mem_preimage, Good, reflSt, mem_setOf_eq, neg_lt_zero, neg_pos]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, fun i j h => neg_lt_neg_iff.1 (h4 h), fun i j h => neg_lt_neg_iff.1 (h3 h)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, fun i j h => neg_lt_neg (h4 h), fun i j h => neg_lt_neg (h3 h)⟩

private theorem mkWord_mirror {nL nR : ℕ} (ρL xL : Fin nL → ℝ) (ρR xR : Fin nR → ℝ) :
    (mkWord ρR ρL (fun i => -xR i) (fun i => -xL i)).swap = mkWord ρL ρR xL xR := by
  simp [mkWord, Word.swap, List.map_ofFn, Function.comp_def]

private theorem gap_refl (a : Stage) {nR : ℕ} (hnR : 0 < nR) (r : ℝ) :
    tauR one_pos hnR r (fun a : Stage => a.life)
        (fun (i : Fin 1) t (a : Stage) => a.V .left i t)
        (fun (j : Fin nR) t (a : Stage) => a.V .right j t) (N1_1.reflStage a) =
      tauR hnR one_pos r (fun a : Stage => a.life)
        (fun (i : Fin nR) t (a : Stage) => a.V .left i t)
        (fun (j : Fin 1) t (a : Stage) => a.V .right j t) a := by
  have hg : Supp12.DS3Reach.gapR one_pos hnR r (fun (i : Fin 1) t (_ : Unit) => (N1_1.reflStage a).V .left i t)
        (fun (j : Fin nR) t (_ : Unit) => (N1_1.reflStage a).V .right j t) =
      Supp12.DS3Reach.gapR hnR one_pos r (fun (i : Fin nR) t (_ : Unit) => a.V .left i t)
        (fun (j : Fin 1) t (_ : Unit) => a.V .right j t) := by
    funext u t x
    simp only [Supp12.DS3Reach.gapR, N1_1.reflStage, N1_1.reflDrive, Side.opp]
    ring
  rw [tauR_slice one_pos hnR r _ _ _ (N1_1.reflStage a), tauR_slice hnR one_pos r _ _ _ a]
  unfold tauR
  rw [hg]
  rfl

private theorem ordered_mirror {nR : ℕ} (hnR : 0 < nR) (ρR : Fin nR → ℝ) (ρL : Fin 1 → ℝ)
    (z : Fin nR → ℝ) (c : ℝ) (hz0 : z ⟨0, hnR⟩ = 0) (hz : StrictMono z) (hc : 0 ≤ c) :
    (mkWord ρR ρL (fun i => -z i) (fun _ => c)).ordered := by
  have hle : ∀ i, 0 ≤ z i := fun i => by
    rw [← hz0]; exact hz.monotone (Nat.zero_le _)
  set w := mkWord ρR ρL (fun i => -z i) (fun _ => c) with hwdef
  have hmL : w.left.length = nR := by simp [hwdef, mkWord]
  have hmR : w.right.length = 1 := by simp [hwdef, mkWord]
  have eL : ∀ i, w.xL i = -z (Fin.cast hmL i) := fun i => by
    simp [hwdef, mkWord, Word.xL] <;> rfl
  have eR : ∀ j, w.xR j = c := fun j => by
    simp [hwdef, mkWord, Word.xR] <;> rfl
  unfold Word.ordered
  refine ⟨fun a b hab => ?_, fun i => ?_, fun a b hab => ?_, fun j => ?_⟩
  · rw [eL a, eL b]
    exact neg_le_neg (hz.monotone (show Fin.cast hmL a ≤ Fin.cast hmL b from hab))
  · rw [eL]; exact neg_nonpos.2 (hle _)
  · rw [eR a, eR b]
  · rw [eR]; exact hc

private theorem cutOK_refl {nR : ℕ} (hnR : 0 < nR) (r : ℝ) :
    N1_1.reflStage ⁻¹' cutOK one_pos hnR r = cutOK hnR one_pos r := by
  ext a
  simp only [mem_preimage, cutOK, mem_setOf_eq]
  rw [gap_refl a hnR r]
  exact Iff.rfl

private theorem cutState_refl {nR : ℕ} (hnR : 0 < nR) (r : ℝ) (a : Stage) :
    cutState one_pos hnR r (N1_1.reflStage a) = reflSt (cutState hnR one_pos r a) := by
  have hT : TR one_pos hnR r (fun a : Stage => a.life)
        (fun (i : Fin 1) t (a : Stage) => a.V .left i t)
        (fun (j : Fin nR) t (a : Stage) => a.V .right j t) (N1_1.reflStage a) =
      TR hnR one_pos r (fun a : Stage => a.life)
        (fun (i : Fin nR) t (a : Stage) => a.V .left i t)
        (fun (j : Fin 1) t (a : Stage) => a.V .right j t) a := by
    unfold TR
    rw [gap_refl a hnR r]
  unfold cutState restartState
  rw [hT]
  unfold reflSt
  simp only [N1_1.reflStage, N1_1.reflDrive, Side.opp]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_)) <;> dsimp only <;> ring

/-- The mirror image, in the form used by the down pass. -/
theorem entranceConv_right {k : ℝ} (hk : 0 < k) {nR : ℕ} (hnR : 0 < nR) (ρL : Fin 1 → ℝ)
    (ρR : Fin nR → ℝ) (hρL : -2 < ρL 0) (hρR : -2 < ρR ⟨0, hnR⟩) {yR : Fin nR → ℝ}
    (hy0 : yR ⟨0, hnR⟩ = 0) (hy : StrictMono yR) {xR : ℕ → Fin nR → ℝ} (hx0 : ∀ n, xR n ⟨0, hnR⟩ = 0)
    (hxa : ∀ n, StrictMono (xR n)) (hx : ∀ i, Tendsto (fun n => xR n i) atTop (𝓝 (yR i)))
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ (m : ProbabilityMeasure (St 1 nR)) (M : ℕ → ProbabilityMeasure (St 1 nR)),
      Tendsto M atTop (𝓝 m) ∧ (m : Measure (St 1 nR)) (Good 1 nR)ᶜ = 0 ∧
      TVLe (cutLaw one_pos hnR r k (mkWord ρL ρR (fun _ => 0) yR)) m (ENNReal.ofReal ε) ∧
      TVLe (m : Measure (St 1 nR)) (cutLaw one_pos hnR r k (mkWord ρL ρR (fun _ => 0) yR))
        (ENNReal.ofReal ε) ∧
      stageLaw k (mkWord ρL ρR (fun _ => 0) yR) (cutOK one_pos hnR r)ᶜ ≤ ENNReal.ofReal ε ∧
      ∀ᶠ n in atTop,
        TVLe (cutLaw one_pos hnR r k (mkWord ρL ρR (fun _ => -e n) (xR n))) (M n)
          (ENNReal.ofReal ε) ∧
        TVLe (M n : Measure (St 1 nR)) (cutLaw one_pos hnR r k (mkWord ρL ρR (fun _ => -e n) (xR n)))
          (ENNReal.ofReal ε) ∧
        stageLaw k (mkWord ρL ρR (fun _ => -e n) (xR n)) (cutOK one_pos hnR r)ᶜ ≤
          ENNReal.ofReal ε := by
  have hyL : StrictAnti (fun i => -yR i) := fun i j h => neg_lt_neg (hy h)
  filter_upwards [entranceConv hk hnR ρR ρL hρR hρL (yL := fun i => -yR i) (by simp [hy0]) hyL
    (xL := fun n i => -xR n i) (fun n => by simp [hx0 n]) (fun n i j h => neg_lt_neg (hxa n h))
    (fun i => (hx i).neg) he he0 hε] with r hr
  obtain ⟨m, M, hM, hG, h1, h2, h3, h4⟩ := hr
  have htransfer : ∀ (w : Word), w.ordered →
      cutLaw one_pos hnR r k w.swap = (cutLaw hnR one_pos r k w).map reflSt ∧
      stageLaw k w.swap (cutOK one_pos hnR r)ᶜ = stageLaw k w (cutOK hnR one_pos r)ᶜ := by
    intro w hw
    have hA : AEMeasurable (cutState hnR one_pos r) (stageLaw k w) :=
      aemeasurable_cutState hnR one_pos r hk hw
    have hsw := N8_2Mirror.stageLaw_swap hk hw
    have hA' : AEMeasurable (cutState one_pos hnR r) ((stageLaw k w).map N1_1.reflStage) :=
      hsw ▸ aemeasurable_cutState one_pos hnR r hk (N15_3.ordered_swap hw)
    have hfun : (cutState one_pos hnR r) ∘ N1_1.reflStage =
        reflSt ∘ cutState hnR one_pos r := funext fun a => cutState_refl hnR r a
    refine ⟨?_, ?_⟩
    · unfold cutLaw
      rw [hsw, AEMeasurable.map_map_of_aemeasurable hA' N1_1.measurable_reflStage.aemeasurable,
        hfun, ← AEMeasurable.map_map_of_aemeasurable
          continuous_reflSt.measurable.aemeasurable hA]
    · have hn : NullMeasurableSet (cutOK one_pos hnR r)ᶜ ((stageLaw k w).map N1_1.reflStage) :=
        hsw ▸ (nullMeasurableSet_cutOK one_pos hnR r hk (N15_3.ordered_swap hw)).compl
      rw [hsw, Measure.map_apply₀ N1_1.measurable_reflStage.aemeasurable hn, preimage_compl,
        cutOK_refl]
  have hw0 : (mkWord ρR ρL (fun i => -yR i) (fun _ => 0)).ordered :=
    ordered_mirror hnR ρR ρL yR 0 hy0 hy le_rfl
  have hs0 : (mkWord ρR ρL (fun i => -yR i) (fun _ => 0)).swap =
      mkWord ρL ρR (fun _ => 0) yR := by
    have h := mkWord_mirror ρL (fun _ => (0:ℝ)) ρR yR
    simpa only [neg_zero] using h
  have hsn : ∀ n, (mkWord ρR ρL (fun i => -xR n i) (fun _ => e n)).swap =
      mkWord ρL ρR (fun _ => -e n) (xR n) := fun n => by
    have h := mkWord_mirror ρL (fun _ => -e n) ρR (xR n)
    simpa only [neg_neg] using h
  refine ⟨m.map reflSt, fun n => (M n).map reflSt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hM)
      (g.compContinuous ⟨reflSt, continuous_reflSt⟩)
    change Tendsto (fun n => ∫ x, g x ∂((M n : Measure (St nR 1)).map reflSt)) atTop
      (𝓝 (∫ x, g x ∂((m : Measure (St nR 1)).map reflSt)))
    simp only [integral_map continuous_reflSt.measurable.aemeasurable
      g.continuous.aestronglyMeasurable]
    exact h
  · change ((m : Measure (St nR 1)).map reflSt) (Good 1 nR)ᶜ = 0
    rw [Measure.map_apply continuous_reflSt.measurable (measurableSet_Good 1 nR).compl,
      preimage_compl, reflSt_preimage_Good]
    exact hG
  · rw [← hs0, (htransfer _ hw0).1]
    exact IGBlueprint.Lib.N8_2TV.tvLe_map continuous_reflSt.measurable h1
  · rw [← hs0, (htransfer _ hw0).1]
    exact IGBlueprint.Lib.N8_2TV.tvLe_map continuous_reflSt.measurable h2
  · rw [← hs0, (htransfer _ hw0).2]
    exact h3
  · filter_upwards [h4] with n hn
    have hwn : (mkWord ρR ρL (fun i => -xR n i) (fun _ => e n)).ordered :=
      ordered_mirror hnR ρR ρL (xR n) (e n) (hx0 n) (hxa n) (he n).le
    rw [← hsn n, (htransfer _ hwn).1, (htransfer _ hwn).2]
    exact ⟨IGBlueprint.Lib.N8_2TV.tvLe_map continuous_reflSt.measurable hn.1,
      IGBlueprint.Lib.N8_2TV.tvLe_map continuous_reflSt.measurable hn.2.1, hn.2.2⟩

end Entrance
end IGBlueprint.Lib.N8_2Arc
