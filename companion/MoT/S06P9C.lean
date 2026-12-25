import MoT.S06P9B
import MoT.S04C2B
import MoT.GEN
import MoT.S06P8A

/-!
# 6.P9, part C: the good Poisson chains

`Good γ w r`: labels positive, different, dense; the sizes; finitely many beads above a level in bounded label intervals; the strong law for the four sizes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P9

open Anc6 Sk06

variable {γ w : ℝ}

/-! ## The beads which reach a level -/

theorem reach_finite (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) (ρ : ℝ) :
    ∀ᵐ r ∂thinRaw γ w, ∀ T : ℝ, {i | (r i).isSome ∧ lab r i ≤ T ∧ Reaches γ ρ (fieldAt r i)}.Finite := by
  have hc := S04C2B.drift_pos hγ hw'
  have := S04C2B.sigmaFinite_bead hγ hw'
  set c := -wedgeDrift γ w
  let A : Set HField := {h | ∃ q : ℚ, ρ - 1 < S06O2.mode 0 (toStrip γ h) (q : ℝ)}
  have hA : MeasurableSet A := by
    have e : A = ⋃ q : ℚ, {h | ρ - 1 < S06O2.mode 0 (toStrip γ h) (q : ℝ)} := by ext; simp [A]
    rw [e]
    exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const (measurable_radial_at γ q)
  have hfin : beadMeasure γ c A < ⊤ := by
    unfold beadMeasure
    rw [Measure.map_apply_of_aemeasurable (SRO3.aemeasurable_beadOf latH γ (by norm_num) c) hA]
    refine lt_of_le_of_lt (measure_mono_ae (t := univ ×ˢ Ici (ρ - 1)) ?_) ?_
    · filter_upwards [ae_bead_mode γ c] with q hq hqA
      obtain ⟨x, hx⟩ := hqA
      rw [hq] at hx
      exact ⟨trivial, (show ρ - 1 ≤ q.2 by linarith [hat_nonpos 2 c q.1.1 x])⟩
    · rw [Measure.prod_prod, measure_univ, one_mul, SRO3.maxInt_Ici (by norm_num) hc]
      exact ENNReal.ofReal_lt_top
  have h1 := S04J0.ae_sum_lt_top (beadMeasure γ c) (D := A.indicator 1) (measurable_one.indicator hA)
    (ae_of_all _ fun h => by by_cases hh : h ∈ A <;> simp [hh]) (by
      refine lt_of_le_of_lt (lintegral_mono fun h => min_le_left _ _) ?_
      rwa [lintegral_indicator_one hA])
  have h2 := S04J0.ae_mark (beadMeasure γ c) (ae_good γ c)
  filter_upwards [h1, h2] with r h1 h2 T
  have h3 : ∑' n, ({i | (r i).isSome ∧ lab r i ≤ T ∧ fieldAt r i ∈ A} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) n ≠ ⊤ := by
    refine ne_top_of_le_ne_top (h1 T).ne (ENNReal.tsum_le_tsum fun n => ?_)
    refine Set.indicator_le' (f := fun _ => (1 : ℝ≥0∞)) (g := fun n => (r n).elim 0 fun q => if q.1 ≤ T then A.indicator 1 q.2 else 0)
      (fun i hi => ?_) (fun _ _ => bot_le) n
    obtain ⟨hs, hl, hf⟩ := hi
    obtain ⟨⟨s, h⟩, e⟩ := Option.isSome_iff_exists.1 hs
    simp only [lab, fieldAt, e, Option.map_some, Option.getD_some] at hl hf
    simp [e, hl, hf]
  rw [← tsum_subtype, ENNReal.tsum_set_one] at h3
  have h4 : ({i | (r i).isSome ∧ lab r i ≤ T ∧ fieldAt r i ∈ A} : Set ℕ).Finite := encard_ne_top_iff.1 fun h => h3 (by rw [h]; rfl)
  refine h4.subset fun i hi => ⟨hi.1, hi.2.1, ?_⟩
  obtain ⟨⟨s, h⟩, e⟩ := Option.isSome_iff_exists.1 hi.1
  have hg := (h2 i s h e).2
  have hf : fieldAt r i = h := by simp only [fieldAt, e, Option.map_some, Option.getD_some]
  obtain ⟨x, hx⟩ := hi.2.2
  rw [hf] at hx ⊢
  rw [S06O3.mode_eq hg] at hx
  have ho : IsOpen {y : ℝ | ρ - 1 < S06O2.mode 0 (toStrip γ h) y} := isOpen_lt continuous_const (hg.continuous 0)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨x, show ρ - 1 < _ by linarith⟩
  exact ⟨q, hq⟩

/-! ## The good chains -/

variable (γ w) in
/-- What is used of the Poisson chain. -/
structure Good (r : RawChain HField) : Prop where
  pos : ∀ i, (r i).isSome → 0 < lab r i
  inj : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b
  sum : ∀ T : ℝ, (∑' i, if (r i).isSome ∧ lab r i ≤ T then qArea γ (fieldAt r i) univ else 0) < ⊤
  area : ∀ i, (r i).isSome → AreaReadings γ (fieldAt r i)
  length : ∀ i, (r i).isSome → LengthReadings γ (fieldAt r i)
  pick : ∀ n k : ℕ, ∃ i, IsPick γ (-(n : ℝ)) r k i
  fin : ∀ (n : ℕ) (T : ℝ), {i | (r i).isSome ∧ lab r i ≤ T ∧ Reaches γ (-(n : ℝ)) (fieldAt r i)}.Finite
  large : ∀ (m : Size) (ε : ℝ), 0 < ε → ∀ T : ℝ, {i | (r i).isSome ∧ lab r i ≤ T ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)}.Finite
  law : ∀ (m : Size) (T : ℝ), TendstoUniformlyOn
    (fun ε v => ({i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)}.ncard : ℝ) / (tailOf γ w m ε).toReal)
    (fun v => v) (𝓝[>] 0) (Icc 0 T)

theorem ae_size (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (m : Size) : ∀ᵐ r ∂thinRaw γ w,
    (∀ ε : ℝ, 0 < ε → ∀ T : ℝ, {i | (r i).isSome ∧ lab r i ≤ T ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)}.Finite) ∧
    ∀ T : ℝ, TendstoUniformlyOn
      (fun ε v => ({i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < m.of γ (fieldAt r i)}.ncard : ℝ) / (tailOf γ w m ε).toReal)
      (fun v => v) (𝓝[>] 0) (Icc 0 T) := by
  have := S04C2B.sigmaFinite_bead hγ hw'
  obtain ⟨F, K, β, hF, hK, hβ, he, hT⟩ := size_tail hγ hw hw' m
  have h1 := S04C2B.n4_C2c hγ hw hw' hF hK hβ hT
  have h2 := S04J0.ae_mark (beadMeasure γ (-wedgeDrift γ w)) he
  have h3 : ∀ ε : ℝ, 0 < ε → (tailOf γ w m ε).toReal = K * ε ^ (-β) := fun ε hε => by
    have : tailOf γ w m ε = ENNReal.ofReal (K * ε ^ (-β)) := by
      rw [← hT ε hε]
      refine measure_congr ?_
      filter_upwards [he] with h hh
      show (ENNReal.ofReal ε < m.of γ h) = (ENNReal.ofReal ε < F h)
      rw [hh]
    rw [this, ENNReal.toReal_ofReal (by positivity)]
  filter_upwards [h1, h2] with r h1 h2
  have h4 : ∀ i, (r i).isSome → F (fieldAt r i) = m.of γ (fieldAt r i) := fun i hi => by
    obtain ⟨⟨s, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
    have hf : fieldAt r i = h := by simp only [fieldAt, e, Option.map_some, Option.getD_some]
    rw [hf]; exact (h2 i s h e).2
  refine ⟨fun ε hε T => (h1.1 ε hε T).subset fun i hi => ⟨hi.1, hi.2.1, by rw [h4 i hi.1]; exact hi.2.2⟩, fun T => (h1.2 T).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε v _
  show _ / _ = _ / _
  rw [h3 ε hε]
  congr 3
  ext i
  exact and_congr_right fun hi => and_congr_right fun _ => by rw [h4 i hi]

theorem ae_chain (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) : ∀ᵐ r ∂thinRaw γ w, Good γ w r := by
  have hread := MoT.GEN.ae_wedge_area_length hγ hw
  unfold rawWedge at hread
  rw [ite_eq_right (not_le.2 hw')] at hread
  have hs : ∀ m : Size, _ := ae_size hγ hw hw'
  filter_upwards [MoT.S04J0.labels_sizes_sums hγ hw hw', hread, (MoT.S06P8A.lists hγ hw hw').2.1, ae_all_iff.2 fun n : ℕ => reach_finite hγ hw' (-(n : ℝ)),
    hs .area, hs (.bank .left), hs (.bank .right), hs .life] with r h1 h2 h3 h4 a1 a2 a3 a4
  have h5 : ∀ i, (r i).isSome → AreaReadings γ (fieldAt r i) ∧ LengthReadings γ (fieldAt r i) := fun i hi => by
    obtain ⟨⟨s, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
    have hf : fieldAt r i = h := by simp only [fieldAt, e, Option.map_some, Option.getD_some]
    rw [hf]; exact ⟨(h2 i s h e).1, (h2 i s h e).2.1⟩
  refine ⟨fun i hi => (h1.1 i hi).1, h1.2.1, h1.2.2.1, (h1.2.2.2 .area).1, fun i hi => (h5 i hi).1, fun i hi => (h5 i hi).2, h3, h4,
    fun m => ?_, fun m => ?_⟩
  · rcases m with _ | (_ | _) | _
    exacts [a1.1, a2.1, a3.1, a4.1]
  · rcases m with _ | (_ | _) | _
    exacts [a1.2, a2.2, a3.2, a4.2]

end MoT.S06P9
