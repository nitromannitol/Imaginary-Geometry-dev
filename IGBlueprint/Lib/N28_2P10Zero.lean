import IGBlueprint.Lib.N28_2P10Soon
import IGBlueprint.Lib.N28_1FinStop
import IGBlueprint.Lib.N20_0UnboundedStop

/-!
# Node 28.2, piece P10: collisions accumulate after a first collision

Let `T` be the first collision of the force of the whole-plane ray with the driver after a rational time. By the strong
Markov property at the record stops `T + ε`, and because a gap near an end collides soon (`soon`), there are almost surely
collisions at times arbitrarily close to `T` after `T` (`ae_accumulate`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2P10
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_1Fin

variable {a : PlaneRay} {p : Seed}

/-- A collision of the force with the driver at time `t`. -/
def Zero (a : PlaneRay) (t : ℝ) : Prop := a.X t = 0 ∨ a.X t = 2 * π

theorem isClosed_zero (h : Continuous a.X) : IsClosed {t | Zero a t} :=
  (isClosed_eq h continuous_const).union (isClosed_eq h continuous_const)

theorem known_col (hp : p.good) (hq : p.q < 4) (r t : ℝ) :
    Known p.rayLaw (observed fun a : PlaneRay => a.past t) {a | Col a.X r t} := by
  rcases le_or_gt r t with h | h
  · refine N21_3.known_congr (known_past (measurable_trj (measurableSet_colTest r t)) t) ?_
    filter_upwards [ae_goodPlane hp hq] with a ha
    have he : EqOn (fun s => (trj (a.past t) s).2) a.X (Icc r t) := fun s hs => by
      simp only [trj_past, min_eq_left hs.2]
    change Col a.X r t ↔ trj (a.past t) ∈ colTest r t
    rw [mem_colTest h ((continuous_X ha).continuousOn.congr he)]
    refine Iff.symm ?_
    exact ⟨fun ⟨v, hv, h1⟩ => ⟨v, hv, by rwa [← he hv]⟩, fun ⟨v, hv, h1⟩ => ⟨v, hv, by rwa [← he hv] at h1⟩⟩
  · have he : {a : PlaneRay | Col a.X r t} = ∅ := by
      ext a
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, -⟩
      linarith [hv.1, hv.2]
    rw [he]
    exact known_empty

/-- The first collision after `r`, or `N`. -/
def firstCol (r N : ℝ) (a : PlaneRay) : ℝ := if Col a.X r N then sInf (Ici r ∩ {t | Zero a t}) else N

theorem firstCol_eq {r N T : ℝ} (hT : r ≤ T) (hN : T ≤ N) (h0 : Zero a T) (hf : ∀ v ∈ Ico r T, ¬ Zero a v) :
    firstCol r N a = T := by
  rw [firstCol, ite_eq_left ⟨T, ⟨hT, hN⟩, h0⟩]
  refine IsLeast.csInf_eq ⟨⟨hT, h0⟩, fun v hv => ?_⟩
  by_contra! hlt
  exact hf v ⟨hv.1, hlt⟩ hv.2

theorem exists_first (h : Continuous a.X) {r N : ℝ} (hc : Col a.X r N) :
    ∃ T ∈ Icc r N, Zero a T ∧ ∀ v ∈ Ico r T, ¬ Zero a v := by
  obtain ⟨v, hv, h0⟩ := hc
  have hcl : IsClosed (Icc r N ∩ {t | Zero a t}) := isClosed_Icc.inter (isClosed_zero h)
  have hbd : BddBelow (Icc r N ∩ {t | Zero a t}) := ⟨r, fun x hx => hx.1.1⟩
  have hm := hcl.csInf_mem ⟨v, hv, h0⟩ hbd
  exact ⟨_, hm.1, hm.2, fun u hu hz => absurd (csInf_le hbd ⟨⟨hu.1, hu.2.le.trans hm.1.2⟩, hz⟩) (not_le.2 hu.2)⟩

theorem firstCol_mem (h : Continuous a.X) {r N : ℝ} (hrN : r ≤ N) : firstCol r N a ∈ Icc r N := by
  by_cases hc : Col a.X r N
  · obtain ⟨T, hT, h0, hf⟩ := exists_first h hc
    rwa [firstCol_eq hT.1 hT.2 h0 hf]
  · rw [firstCol, ite_eq_right hc]
    exact ⟨hrN, le_rfl⟩

/-- Shifted first collisions are record stops. -/
theorem recordStop_firstCol (hp : p.good) (hq : p.q < 4) (r N : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    RecordStop p.rayLaw PlaneRay.past fun a => firstCol r N a + ε := by
  refine recordStop_of_known fun t => ?_
  rcases lt_or_ge (t - ε) N with h | h
  · refine N21_3.known_congr (known_mono (observed_past_mono (show t - ε ≤ t by linarith)) (known_col hp hq r (t - ε))) ?_
    filter_upwards [ae_goodPlane hp hq] with a ha
    have hX := continuous_X ha
    change firstCol r N a + ε ≤ t ↔ Col a.X r (t - ε)
    rw [← le_sub_iff_add_le]
    refine Iff.symm ?_
    constructor
    · intro hc
      obtain ⟨T, hT, h0, hf⟩ := exists_first hX hc
      rw [firstCol_eq hT.1 (hT.2.trans h.le) h0 hf]
      exact hT.2
    · intro h1
      by_cases hc : Col a.X r N
      · obtain ⟨T, hT, h0, hf⟩ := exists_first hX hc
        rw [firstCol_eq hT.1 hT.2 h0 hf] at h1
        exact ⟨T, ⟨hT.1, h1⟩, h0⟩
      · rw [firstCol, ite_eq_right hc] at h1
        linarith
  · refine N21_3.known_congr known_univ ?_
    filter_upwards [ae_goodPlane hp hq] with a ha
    simp only [mem_univ, iff_true]
    by_cases hc : Col a.X r N
    · obtain ⟨T, hT, h0, hf⟩ := exists_first (continuous_X ha) hc
      rw [firstCol_eq hT.1 hT.2 h0 hf]
      linarith [hT.2]
    · rw [firstCol, ite_eq_right hc]
      linarith

/-- **Few late collisions.** The probability of no collision in a window after the stop, for times before `M`. -/
theorem quiet_le (hp : p.good) {η : ℝ≥0∞} {δ s : ℝ}
    (hs : ∀ w, ∀ x ∈ Icc (0 : ℝ) (2 * π), x ≤ s ∨ 2 * π - s ≤ x →
      OneRadial p.q p.ρ (-p.μ) w x {r | rtrj r ∉ colTest 0 δ} ≤ η)
    {σ : PlaneRay → ℝ} (hσ : RecordStop p.rayLaw PlaneRay.past σ) (M : ℝ) :
    p.rayLaw {a | σ a < M ∧ rtrj (inn a (σ a)) ∉ colTest 0 δ} ≤
      η + p.rayLaw {a | σ a < M ∧ a.X (σ a) ∈ Ioo s (2 * π - s)} := by
  have hP := N24_5.planeLaw_rayLaw hp
  have := hP.1
  obtain ⟨-, -, -, -, hK⟩ := N20_0.wpLaw_restart (μ := p.μ) hp.1 hp.2 hσ
  have hm := N20_1R.measurable_Sh (2 * π)
  have hS : MeasurableSet {r : Radial | rtrj r ∉ colTest 0 δ} := measurable_rtrj (measurableSet_colTest 0 δ).compl
  let A : Set (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) := Iio M ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Iio.prod MeasurableSet.univ
  have h1 := hK A _ hA (hm hS)
  have hre : (fun a : PlaneRay => a.record p.ρ (σ a)) ⁻¹' A = {a | σ a < M} := by
    ext a
    simp [A, PlaneRay.record]
  have h2 : {a | σ a < M ∧ rtrj (inn a (σ a)) ∉ colTest 0 δ} = {a : PlaneRay | a.record p.ρ (σ a) ∈ A ∧
      a.inward (σ a) ∈ N20_1R.Sh (2 * π) ⁻¹' {r : Radial | rtrj r ∉ colTest 0 δ}} := by
    ext a
    simp [A, PlaneRay.record, inn]
  rw [h2]
  refine (h1.le).trans ?_
  rw [hre]
  set F : Set PlaneRay := {a | σ a < M ∧ a.X (σ a) ∈ Ioo s (2 * π - s)} with hF
  have hnm : NullMeasurableSet {a | σ a < M} p.rayLaw := hσ.1.nullMeasurable measurableSet_Iio
  calc _ ≤ ∫⁻ a in {a | σ a < M}, (η + F.indicator 1 a) ∂p.rayLaw := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae hP.2.1, ae_restrict_mem₀ hnm] with a ha haM
        obtain ⟨-, -, -, hs'⟩ := ha.1 (σ a)
        have hX := (hs' (σ a) le_rfl).1
        have hx : a.v (σ a) + 2 * π - a.w (σ a) ∈ Icc 0 (2 * π) := by
          unfold PlaneRay.v
          unfold fullTurn at hX
          constructor <;> linarith [hX.1, hX.2]
        have hprob := N20_1G.prob (q := p.q) (μ := -p.μ) (w := a.w (σ a)) hp.2 hx
        have h3 : radial p.q (-p.μ) (CircleWord.reciprocal (a.w (σ a)) (a.v (σ a)) p.ρ)
            (N20_1R.Sh (2 * π) ⁻¹' {r : Radial | rtrj r ∉ colTest 0 δ}) =
            OneRadial p.q p.ρ (-p.μ) (a.w (σ a)) (a.v (σ a) + 2 * π - a.w (σ a)) {r | rtrj r ∉ colTest 0 δ} := by
          rw [← radial_reciprocal_map hp.2 hx, Measure.map_apply hm hS]
        refine h3.le.trans ?_
        by_cases hfar : a.X (σ a) ∈ Ioo s (2 * π - s)
        · rw [indicator_of_mem (show a ∈ F from ⟨haM, hfar⟩)]
          exact prob_le_one.trans le_add_self
        · refine (hs _ _ hx ?_).trans le_self_add
          unfold PlaneRay.v
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hfar
          rcases hfar with h4 | h4
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
    _ ≤ ∫⁻ a, (η + F.indicator 1 a) ∂p.rayLaw := setLIntegral_le_lintegral _ _
    _ = η + ∫⁻ a, F.indicator 1 a ∂p.rayLaw := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr; exact lintegral_indicator_one_le _

/-- The angle at a bounded record stop is measurable. -/
theorem aemeasurable_X_stop (hp : p.good) {σ : PlaneRay → ℝ} (hσ : RecordStop p.rayLaw PlaneRay.past σ) {M : ℝ}
    (hM : ∀ᵐ a ∂p.rayLaw, σ a ≤ M) : AEMeasurable (fun a => a.X (σ a)) p.rayLaw := by
  have h1 := (N20_0.wpLaw_restart (μ := p.μ) hp.1 hp.2 hσ).1
  have h2 : Measurable fun z : ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord => (z.2.1 M).2.1 :=
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply M).comp (measurable_fst.comp measurable_snd)))
  refine (h2.comp_aemeasurable h1).congr (hM.mono fun a ha => ?_)
  change a.X (min M (σ a)) = a.X (σ a)
  rw [min_eq_right ha]

/-- **Collisions accumulate after the first collision** after a rational time. -/
theorem ae_accumulate (hp : p.good) (hq : p.q < 4) (hc : p.ρ < avoid p.q) :
    ∀ᵐ a ∂p.rayLaw, ∀ (r : ℚ) (T : ℝ), (r : ℝ) ≤ T → Zero a T → (∀ v ∈ Ico (r : ℝ) T, ¬ Zero a v) →
      ∀ δ > 0, ∃ v ∈ Ioo T (T + δ), Zero a v := by
  have hP := N24_5.planeLaw_rayLaw hp
  have := hP.1
  have key : ∀ (r : ℚ) (N d : ℕ), p.rayLaw {a | firstCol r N a < N ∧
      ∀ v ∈ Ioo (firstCol r N a) (firstCol r N a + 1 / ((d : ℝ) + 1)), ¬ Zero a v} = 0 := by
    intro r N d
    rcases lt_or_ge (N : ℝ) r with hrN | hrN
    · refine measure_mono_null (fun a ha => ?_) measure_empty
      have h1 : firstCol r N a = N := by
        rw [firstCol, ite_eq_right]
        rintro ⟨v, hv, -⟩
        linarith [hv.1, hv.2]
      exact absurd ha.1 (by rw [h1]; exact lt_irrefl _)
    have hd : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
    set δ : ℝ := 1 / ((d : ℝ) + 1) / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) zero_le
    obtain ⟨s, hs0, hs⟩ := soon (μ := -p.μ) hp.1 hp.2 hc hδ0 (ENNReal.coe_pos.2 hη)
    rw [zero_add]
    set σ : ℕ → PlaneRay → ℝ := fun n a => firstCol r N a + 1 / ((n : ℝ) + 1) with hσdef
    have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hσ : ∀ n, RecordStop p.rayLaw PlaneRay.past (σ n) := fun n => recordStop_firstCol hp hq r N (hn n).le
    have hgood := ae_goodPlane hp hq
    have hbd : ∀ n, ∀ᵐ a ∂p.rayLaw, σ n a ≤ N + 1 := fun n => hgood.mono fun a ha => by
      have h1 := (firstCol_mem (continuous_X ha) hrN).2
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      simp only [hσdef]
      linarith
    have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hconv : TendstoInMeasure p.rayLaw (fun n a => a.X (σ n a)) atTop fun a => a.X (firstCol r N a) := by
      refine tendstoInMeasure_of_tendsto_ae
        (fun n => (aemeasurable_X_stop hp (hσ n) (hbd n)).aestronglyMeasurable) (hgood.mono fun a ha => ?_)
      have h1 : Tendsto (fun n => σ n a) atTop (𝓝 (firstCol r N a)) := by
        have h2 := hlim0.const_add (firstCol r N a)
        rwa [add_zero] at h2
      exact ((continuous_X ha).tendsto _).comp h1
    have hbound : ∀ᶠ n : ℕ in atTop, p.rayLaw {a | firstCol r N a < N ∧
        ∀ v ∈ Ioo (firstCol r N a) (firstCol r N a + 1 / ((d : ℝ) + 1)), ¬ Zero a v} ≤
        η + p.rayLaw {a | ENNReal.ofReal s ≤ edist (a.X (σ n a)) (a.X (firstCol r N a))} := by
      filter_upwards [hlim0.eventually (gt_mem_nhds hδ0)] with n hnd
      refine (measure_mono_ae ?_).trans ((quiet_le hp hs (hσ n) (N + 1 / ((n : ℝ) + 1))).trans ?_)
      · filter_upwards [hgood] with a ha hb
        obtain ⟨hb1, hb2⟩ := hb
        refine ⟨by simp only [hσdef]; linarith, fun hc => ?_⟩
        have hgap (t : ℝ≥0) : (inn a (σ n a)).oneGap t = 2 * π - a.X (σ n a + t) := inn_V a _ t
        have hG : Continuous (inn a (σ n a)).oneGap := by
          have he : (inn a (σ n a)).oneGap = fun t : ℝ≥0 => 2 * π - a.X (σ n a + t) := funext hgap
          rw [he]
          exact continuous_const.sub (ha.passive _).1
        obtain ⟨t, ht, h1⟩ := (mem_colTest_rtrj hG hδ0.le).1 hc
        have ht' : (t : ℝ) ≤ δ := (Real.le_toNNReal_iff_coe_le hδ0.le).1 ht
        refine hb2 (σ n a + t) ⟨?_, ?_⟩ ?_
        · have := hn n
          simp only [hσdef]
          linarith [t.coe_nonneg]
        · simp only [hσdef]
          linarith
        · unfold Hit at h1
          rw [hgap] at h1
          rcases h1 with h1 | h1
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
      · refine add_le_add le_rfl (measure_mono_ae ?_)
        filter_upwards [hgood] with a ha hb
        obtain ⟨hb1, hb2⟩ := hb
        have hlt : firstCol r N a < N := by simp only [hσdef] at hb1; linarith
        have h0 : Zero a (firstCol r N a) := by
          by_cases hc : Col a.X r N
          · obtain ⟨T, hT, h0, hf⟩ := exists_first (continuous_X ha) hc
            rwa [firstCol_eq hT.1 hT.2 h0 hf]
          · rw [firstCol, ite_eq_right hc] at hlt
            exact absurd hlt (lt_irrefl _)
        change ENNReal.ofReal s ≤ edist _ _
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.dist_eq]
        rcases h0 with h0 | h0 <;> rw [h0]
        · rw [sub_zero]
          exact hb2.1.le.trans (le_abs_self _)
        · rw [abs_sub_comm]
          exact le_trans (by linarith [hb2.2]) (le_abs_self _)
    have h3 := (hconv (ENNReal.ofReal s) (ENNReal.ofReal_pos.2 hs0)).const_add (η : ℝ≥0∞)
    rw [add_zero] at h3
    exact ge_of_tendsto h3 hbound
  filter_upwards [ae_goodPlane hp hq, ae_all_iff.2 fun r : ℚ => ae_all_iff.2 fun N : ℕ => ae_all_iff.2 fun d : ℕ =>
    measure_eq_zero_iff_ae_notMem.1 (key r N d)] with a ha h r T hrT h0 hf δ hδ
  by_contra! hno
  obtain ⟨N, hN⟩ := exists_nat_gt T
  obtain ⟨d, hd⟩ := exists_nat_one_div_lt hδ
  refine h r N d ?_
  have h1 : firstCol r N a = T := firstCol_eq hrT hN.le h0 hf
  change firstCol r N a < N ∧ _
  rw [h1]
  exact ⟨hN, fun v hv => hno v ⟨hv.1, by linarith [hv.2]⟩⟩

end IGBlueprint.Lib.N28_2P10
