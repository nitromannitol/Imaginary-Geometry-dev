import IGBlueprint.Lib.N11_4RfcStg
import IGBlueprint.Lib.N78_KmeLim
import IGBlueprint.Lib.N78_Kme
import IGBlueprint.Lib.N42_1FinWMean

/-! # Node 11.4, `FacFull`: the mean off a record is a Borel function of the code

`mb k (w, c, T, z)` is the limit of the active means of the stage of the code `c` at explicit times which increase to the last time before `T` at
which `z` is not swallowed. It is Borel in all variables (`meas_mb`) and it is the mean of the field off the record (`mb_eq`), so the integrals
of the mean against tests are Borel functions of the word, the code and the time (`meas_mint`, `mint_eq`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rfc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Kme
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1Rep (Mean off Up active_zero)
open IGBlueprint.Lib.N4_1Diff (activeMean)

local notation "QH" => QuantumZipper.H

/-- The parameters: a word, a code, a time and a point. -/
abbrev Prm := Word × Cod × ℝ≥0∞ × ℂ

/-- The times which increase to the last time before `T` at which the point is not swallowed. -/
def tj (j : ℕ) (p : Prm) : ℝ≥0 := rho (min p.2.2.1 (tau (p.2.2.2, p.2.1))) (1 - 1 / ((j : ℝ) + 1))

theorem mv : Measurable fun p : Prm => (p.2.2.2, p.2.1) :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd)

theorem meas_tj (j : ℕ) : Measurable (tj j) :=
  (meas_rho _).comp ((measurable_fst.comp (measurable_snd.comp measurable_snd)).min (tau_meas.comp mv))

theorem par_mem (j : ℕ) : (1 - 1 / ((j : ℝ) + 1)) ∈ Ico (0 : ℝ) 1 := by
  have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h2 : 0 < 1 / ((j : ℝ) + 1) := by positivity
  exact ⟨by linarith, by linarith⟩

theorem tj_alive (j : ℕ) (w : Word) (c : Cod) (T : ℝ≥0∞) {z : ℂ} (hz : z ∈ QH) : (z, c) ∈ alive (tj j (w, c, T, z)) := by
  refine alive_of hz ?_
  rcases rho_mem (min T (tau (z, c))) (par_mem j) with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans_le (min_le_right _ _))

/-- The point and the code. -/
def pz (p : Prm) : ℂ × Cod := (p.2.2.2, p.2.1)

/-- The word carried at the time `tj`. -/
def rw' (j : ℕ) (p : Prm) : Word := (dcd p.2.1).reword p.1 (tj j p)

/-- The active mean at the time `tj`. -/
def aj (k : ℝ) (j : ℕ) (p : Prm) : ℝ :=
  N42_1Fin.wm k (rw' j p) (floAt pz (tj j) p).1 - QuantumZipper.chiC k * (floAt pz (tj j) p).2

theorem meas_aj (k : ℝ) (j : ℕ) : Measurable (aj k j) := by
  have h1 : Measurable (rw' j) :=
    N42_1Fin.measurable_reword (V := fun p : Prm => p.1) (X := fun p : Prm => dcd p.2.1) (meas_dcd.comp (measurable_fst.comp measurable_snd))
      (fun p => code_cont p.2.1) (meas_tj j) measurable_fst
  have h2 : Measurable (floAt pz (tj j)) := floAt_meas mv (meas_tj j)
  exact ((N42_1Fin.measurable_wm k).comp (h1.prodMk (measurable_fst.comp h2))).sub ((measurable_snd.comp h2).const_mul _)

theorem act_eq (k : ℝ) (w : Word) (c : Cod) {t : ℝ≥0} {z : ℂ} (h : (z, c) ∈ alive t) :
    N42_1Fin.wm k ((dcd c).reword w t) (QuantumZipper.fwdMap (drv c) t z) - QuantumZipper.chiC k * (QuantumZipper.logDerivFwd (drv c) t z).im =
      activeMean k w (dcd c) t z := by
  rw [← N42_1Fin.mean_eq_wm k _ (InteractingSLE.Ito.im_fwdMap_pos (drv_cont c) t.coe_nonneg h ⟨t.coe_nonneg, le_rfl⟩)]
  rfl

theorem aj_eq (k : ℝ) (j : ℕ) (w : Word) (c : Cod) (T : ℝ≥0∞) {z : ℂ} (hz : z ∈ QH) :
    aj k j (w, c, T, z) = activeMean k w (dcd c) (tj j (w, c, T, z)) z := by
  have h := tj_alive j w c T hz
  rw [← act_eq k w c h]
  have e := floAt_eq (p := pz) (τ := tj j) (a := (w, c, T, z)) h
  unfold aj
  rw [e]
  rfl

/-- **The mean off the record.** -/
def mb (k : ℝ) (p : Prm) : ℝ := limUnder atTop fun j => aj k j p

theorem meas_mb (k : ℝ) : Measurable (mb k) :=
  (StronglyMeasurable.limUnder (l := atTop) fun j => (meas_aj k j).stronglyMeasurable).measurable

theorem mb_eq {k : ℝ} {w : Word} {c : Cod} {T : ℝ≥0∞} {m : ℂ → ℝ} (h : Mean k w (dcd c) T m) (ha : Fine w (dcd c)) (hT : T ≤ (dcd c).life)
    {z : ℂ} (hz : z ∈ off (cutE (dcd c) T)) : mb k (w, c, T, z) = m z := by
  have hz' : z ∈ QH := hz.1
  refine Tendsto.limUnder_eq ?_
  simp only [aj_eq k _ w c T hz']
  rcases eq_or_ne T 0 with rfl | h0
  · have e : ∀ j, tj j (w, c, 0, z) = 0 := fun j => by
      unfold tj
      rcases rho_mem (min 0 (tau (z, c))) (par_mem j) with h | h
      · exact h
      · simp at h
    simp only [e, active_zero k ha, h.at_zero ha hz]
    exact tendsto_const_nhds
  · have hp : 0 < min T (tau (z, c)) := by
      refine lt_min (pos_iff_ne_zero.2 h0) ?_
      unfold tau
      rw [N4_5MeanObserve.closeObs_eq (cont_W c) hz']
      exact lt_min ha.reg.pos (QuantumZipper.swallowTime_pos (drv_cont c) hz')
    have hl : ∀ j, (tj j (w, c, T, z) : ℝ≥0∞) < min T (tau (z, c)) := fun j => by
      rcases rho_mem (min T (tau (z, c))) (par_mem j) with h | h
      · show ((rho (min T (tau (z, c))) _ : ℝ≥0) : ℝ≥0∞) < _
        rw [h]; exact hp
      · exact h
    refine h.at_up ha hT hz ⟨fun j => (hl j).trans_le (min_le_left _ _), fun j => (tj_alive j w c T hz').2, fun t ht hzt => ?_⟩
    have h1 : (t : ℝ≥0∞) < min T (tau (z, c)) := by
      refine lt_min ht ?_
      unfold tau
      rw [N4_5MeanObserve.closeObs_eq (cont_W c) hz']
      exact lt_min (ht.trans_le hT) ((lt_swallow hz' t).1 hzt)
    obtain ⟨v, hv, hvt⟩ := rho_onto (min T (tau (z, c))) (u := 0) ⟨le_rfl, one_pos⟩ (Or.inr h1) (by unfold rho; split_ifs <;> simp)
    have h2 : Tendsto (fun j : ℕ => 1 - 1 / ((j : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    filter_upwards [h2.eventually_const_lt hv.2] with j hj
    rw [← hvt]
    exact rho_mono _ (par_mem j).2 hj.le

/-- The integral of the mean against a test. -/
def mint (k : ℝ) (φ : HTest) (p : Word × Cod × ℝ≥0∞) : ℝ := ∫ z, mb k (p.1, p.2.1, p.2.2, z) * φ z

theorem meas_mint (k : ℝ) (φ : HTest) : Measurable (mint k φ) := by
  have h1 : Measurable fun q : (Word × Cod × ℝ≥0∞) × ℂ => mb k (q.1.1, q.1.2.1, q.1.2.2, q.2) * φ q.2 := by
    refine ((meas_mb k).comp ?_).mul (φ.continuous.measurable.comp measurable_snd)
    exact (measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℂ))).measurable

theorem mint_eq {k : ℝ} {w : Word} {c : Cod} {T : ℝ≥0∞} {m : ℂ → ℝ} (h : Mean k w (dcd c) T m) (ha : Fine w (dcd c)) (hT : T ≤ (dcd c).life)
    {φ : HTest} (hφ : tsupport φ ⊆ off (cutE (dcd c) T)) : mint k φ (w, c, T) = ∫ z, m z * φ z := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · show mb k _ * _ = _
    rw [mb_eq h ha hT (hφ hz)]
  · show mb k _ * _ = _
    simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

end IGBlueprint.Lib.N11_4Rfc
