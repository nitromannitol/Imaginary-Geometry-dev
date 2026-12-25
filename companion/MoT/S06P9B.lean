import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import MoT.S06P8AA
import MoT.S04C2BE
import MoT.Anc6EDef
import MoT.S06P1BO2L

/-!
# 6.P9, part B: the four sizes of a bead have power tails, also the lifetime
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P9

open Anc6

variable {γ w : ℝ}

/-! ## The radial part of a bead -/

theorem ae_bead_mode (γ c : ℝ) : ∀ᵐ q ∂(fieldSample hWin latH).prod (maxInt 2 c),
    S06O2.mode 0 (toStrip γ (beadOf γ c (U := hWin) 2 q)) = fun x => q.2 + hat 2 c q.1.1 x := by
  have h1 : ∀ᵐ Y ∂gaussField hWin latH, S06P8A.GoodLat Y := by
    filter_upwards [S06O2.ae_lateral, MoT.S06P1B.lateral_mode_zero] with Y h1 h2 using ⟨h1, h2⟩
  have h2 : ∀ᵐ q ∂(fieldSample hWin latH).prod (maxInt 2 c), S06P8A.GoodLat q.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h1)
  filter_upwards [SRO3.ae_good_bead latH 2 c, h2] with q h3 h4
  exact (S06P8A.mode_rad γ (SRO3.GoodPath.add_const (SRO3.hat_good (by norm_num) c h3) q.2) h4).2

theorem ae_good (γ c : ℝ) : ∀ᵐ h ∂beadMeasure γ c, S06O2.ModeGood (toStrip γ h) := S06O2.ae_modeGood_bead γ c

theorem comp_two {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {F : Y → ℝ → ℝ} (hF : Measurable fun p : Y × ℝ => F p.1 p.2) {T : X → Y}
    (hT : Measurable T) : Measurable fun q : X × ℝ => F (T q.1) q.2 :=
  Measurable.comp (g := fun p : Y × ℝ => F p.1 p.2) (f := fun q : X × ℝ => (T q.1, q.2)) hF ((hT.comp measurable_fst).prodMk measurable_snd)

/-- `S06O2.mode 0` of the strip field is jointly Borel. -/
theorem measurable_radial (γ : ℝ) : Measurable fun q : HField × ℝ => S06O2.mode 0 (toStrip γ q.1) q.2 :=
  comp_two (F := S06O2.mode 0) (T := toStrip γ) (S06O2.measurable_mode 0) (S06P8A.measurable_toStrip γ)

theorem measurable_radial_at (γ x : ℝ) : Measurable fun h : HField => S06O2.mode 0 (toStrip γ h) x :=
  Measurable.comp (g := fun q : HField × ℝ => S06O2.mode 0 (toStrip γ q.1) q.2) (f := fun h : HField => (h, x)) (measurable_radial γ)
    (measurable_id.prodMk measurable_const)

/-! ## The lifetime -/

/-- A Borel version of the lifetime. -/
def lifeM (γ : ℝ) (h : HField) : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (γ ^ 2 / 2 * Real.exp (γ * S06O2.mode 0 (toStrip γ h) x))

theorem measurable_lifeM (γ : ℝ) : Measurable (lifeM γ) := by
  refine Measurable.lintegral_prod_right' (f := fun q : HField × ℝ => ENNReal.ofReal (γ ^ 2 / 2 * Real.exp (γ * S06O2.mode 0 (toStrip γ q.1) q.2))) ?_
  exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp ((measurable_radial γ).const_mul γ)).const_mul _)

theorem lifeM_eq {h : HField} (H : S06O2.ModeGood (toStrip γ h)) : lifeM γ h = Size.life.of γ h := by
  show _ = ∫⁻ x : ℝ, _
  unfold lifeM; rw [S06O3.mode_eq H]

theorem measurable_lifetime (γ c : ℝ) : Measurable (Anc.lifetime γ c) := by
  refine Measurable.lintegral_prod_right' (f := fun q : (TwoSided × ℝ) × ℝ => ENNReal.ofReal (γ ^ 2 * 2 / 4 * Real.exp (γ * (q.1.2 + hat 2 c q.1.1 q.2)))) ?_
  have h1 : Measurable fun q : (TwoSided × ℝ) × ℝ => hat 2 c q.1.1 q.2 := (measurable_hat 2 c).comp (measurable_fst.fst.prodMk measurable_snd)
  exact ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp ((measurable_fst.snd.add h1).const_mul γ)).const_mul _)

theorem mp_bead (c : ℝ) : MeasurePreserving (fun q : (TwoSided × HField) × ℝ => (q.1.1, q.2)) ((fieldSample hWin latH).prod (maxInt 2 c))
    (twoSided.prod (maxInt 2 c)) := by
  unfold fieldSample
  exact (measurePreserving_fst (μ := twoSided) (ν := gaussField hWin latH)).prod (MeasurePreserving.id _)

theorem tail_life (γ c ε : ℝ) : beadMeasure γ c {h | ENNReal.ofReal ε < lifeM γ h} =
    twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal ε < Anc.lifetime γ c q} := by
  have hA : MeasurableSet {h | ENNReal.ofReal ε < lifeM γ h} := measurableSet_lt measurable_const (measurable_lifeM γ)
  have hB : MeasurableSet {q | ENNReal.ofReal ε < Anc.lifetime γ c q} := measurableSet_lt measurable_const (measurable_lifetime γ c)
  unfold beadMeasure
  rw [Measure.map_apply_of_aemeasurable (SRO3.aemeasurable_beadOf latH γ (by norm_num) c) hA, ← (mp_bead c).measure_preimage hB.nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [ae_bead_mode γ c] with q hq
  have e : lifeM γ (beadOf γ c 2 q) = Anc.lifetime γ c (q.1.1, q.2) := by
    unfold lifeM Anc.lifetime
    rw [hq]
    refine lintegral_congr fun x => ?_
    congr 2; ring
  show (ENNReal.ofReal ε < lifeM γ (beadOf γ c 2 q)) = (ENNReal.ofReal ε < Anc.lifetime γ c (q.1.1, q.2))
  rw [e]

/-! ## The tails -/

/-- **`eq:tails` for the four sizes**, each with a Borel version. -/
theorem size_tail (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (m : Size) :
    ∃ (F : HField → ℝ≥0∞) (K β : ℝ), Measurable F ∧ 0 < K ∧ 0 < β ∧ (∀ᵐ h ∂beadMeasure γ (-wedgeDrift γ w), F h = m.of γ h) ∧
      ∀ ε : ℝ, 0 < ε → beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < F h} = ENNReal.ofReal (K * ε ^ (-β)) := by
  have hc := S04C2B.drift_pos hγ hw'
  have key : ∀ g : Anc.Gauge, ∃ (K β : ℝ), 0 < K ∧ 0 < β ∧
      ∀ ε : ℝ, 0 < ε → beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < g.total γ h} = ENNReal.ofReal (K * ε ^ (-β)) := fun g => by
    obtain ⟨K, k0, k1, hβ, -, hT⟩ := S04C2B.tail_gauge hγ hw hw' g
    exact ⟨K.toReal, _, ENNReal.toReal_pos k0.ne' k1.ne, hβ, fun ε hε => by
      rw [hT ε hε, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal k1.ne]⟩
  cases m with
  | area =>
    obtain ⟨K, β, h1, h2, h3⟩ := key .area
    exact ⟨_, K, β, S04C2B.measurable_total γ .area, h1, h2, ae_of_all _ fun _ => rfl, h3⟩
  | bank s =>
    obtain ⟨K, β, h1, h2, h3⟩ := key (.len s)
    exact ⟨_, K, β, S04C2B.measurable_total γ (.len s), h1, h2, ae_of_all _ fun _ => rfl, h3⟩
  | life =>
    obtain ⟨T, -, M⟩ := MoT.S04C1.tails hγ
    have hq : 0 < -wedgeDrift γ w / γ := div_pos hc hγ.1
    obtain ⟨k0, k1⟩ := (M _ hc).2.2.2 _ hq
    refine ⟨lifeM γ, _, _, measurable_lifeM γ, ENNReal.toReal_pos k0.ne' k1.ne, hq, (ae_good γ _).mono fun h H => lifeM_eq H, fun ε hε => ?_⟩
    rw [tail_life, (T _ hc ε hε).2.2.2, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal k1.ne]

theorem tailOf_eq (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (m : Size) : ∃ K β : ℝ, 0 < K ∧ 0 < β ∧
    ∀ ε : ℝ, 0 < ε → (tailOf γ w m ε).toReal = K * ε ^ (-β) := by
  obtain ⟨F, K, β, -, hK, hβ, he, hT⟩ := size_tail hγ hw hw' m
  refine ⟨K, β, hK, hβ, fun ε hε => ?_⟩
  have : tailOf γ w m ε = ENNReal.ofReal (K * ε ^ (-β)) := by
    rw [← hT ε hε]
    refine measure_congr ?_
    filter_upwards [he] with h hh
    show (ENNReal.ofReal ε < m.of γ h) = (ENNReal.ofReal ε < F h)
    rw [hh]
  rw [this, ENNReal.toReal_ofReal (by positivity)]

theorem tailOf_pos (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (m : Size) {ε : ℝ} (hε : 0 < ε) : 0 < (tailOf γ w m ε).toReal := by
  obtain ⟨K, β, hK, hβ, h⟩ := tailOf_eq hγ hw hw' m
  rw [h ε hε]; positivity

theorem tailOf_inv (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (m : Size) :
    Tendsto (fun ε => ((tailOf γ w m ε).toReal)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, β, hK, hβ, h⟩ := tailOf_eq hγ hw hw' m
  have h1 : Tendsto (fun ε : ℝ => K * ε ^ (-β)) (𝓝[>] 0) atTop := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hβ)).const_mul_atTop hK
  refine h1.inv_tendsto_atTop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [h ε hε]; rfl

end MoT.S06P9
