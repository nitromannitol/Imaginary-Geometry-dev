import MoT.S08LA
import MoT.S03A4
import MoT.S06O2R
import MoT.S06O3A

/-!
# Pieces 8l1, 8l2: the bank `(p, q)` of a component, and the sizes of a bead

Text: `paper/parts/11-geometry.tex`, lines 74 to 79 and 422 to 426.

** `S08L.real_interval` speaks of `bankTotal`, `bankLen`, that is of `qLen = qLenOn {0}ᶜ`, which is `0` unless the vague
limit exists on both rays. In the chart of a component the positive ray is the arc of the chord; that the length exists there is not contained in
Lemma 3.1 and is known only when the component is a bead of the Poisson sample (Theorem 6.3). So here:
* `left_bank`: without any condition, the length on the negative ray alone exists and is the real length of `(p, q)`;
* `real_interval`: the clauses of `S08L.real_interval`, for every chart field whose limit on `{0}ᶜ` exists;
* `bead_good`, `bead_limit`: every embedding of a bead of the thin wedge has this limit. In 8l the component is a bead (`SitsIn.mark_eq`), so
  the two together give the clauses of `S08L.real_interval` there.

**8l2** is `sizes`.

3.A4 and 3.S2 are proved.
`Sk08c` is imported only for.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08L

open Anc Anc6 Anc8 Sk03

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The length of `f` exists as a limit on both rays: the condition under which `qLen γ f` is not the junk value `0`. -/
def HasLen (γ : ℝ) (f : HField) : Prop := QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ f) (qLen γ f)

theorem hasLen_of_good {f : HField} (H : EdgeGood γ {0}ᶜ f) : HasLen γ f := by
  have := H.lim
  rwa [edgeSeq_half, edgeLen_half] at this

/-! ## 8l1 -/

/-- **8l1 without condition**: the length on the negative ray exists in each strip chart, and is the real length of `(p, q)`, for every additive
constant, with the same representative of the field. -/
theorem left_bank (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {a : Ω → Stage} {ℓ : Ω → ℝ≥0 → ℝ≥0} {h : Ω → HField} (E : ChordPair γ w P a ℓ h) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (T : ℝ≥0) (g : ArcGap (a ω) T) (F : ℂ → ℂ) (x y : ℝ → ℝ), ArcChart g F x y →
      let f := chartField γ (shift (h ω) c) F
      QuantumZipper.IsVagueLimitOnR (Iio 0) (lenSeq γ f) (qLenOn γ (Iio 0) f) ∧
      qLenOn γ (Iio 0) f (Iio 0) = qLen γ (shift (h ω) c) (Ioo g.p g.q) ∧
      ∀ s : ℝ, qLenOn γ (Iio 0) f (Ioo (-Real.exp s) 0) = qLen γ (shift (h ω) c) (Ioo (y s) g.q) := by
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hk : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have h1 := ae_of_ae_map E.meas.aemeasurable (E.law ▸ S08A.ae_chord hk0 hk hw)
  filter_upwards [h1, edge_field hγ E] with ω ha hE c T g F x y hF
  obtain ⟨-, -, G, L⟩ := S03A4.edge_chart hγ flat_zero (edge_shift flat_zero hE c) (chart_edge ha hF)
  rw [← chartField_eq hF] at G L
  have G' := G.lim
  simp only [edgeLen_half, edgeSeq_half] at G' L
  refine ⟨G', ?_, fun s => ?_⟩
  · rw [L _ subset_rfl measurableSet_Iio, side_univ hF]; rfl
  · rw [L _ (fun t ht => ht.2) measurableSet_Ioo, side_Ioo hF]; rfl

/-- If the length exists on both rays, its part on the negative ray is the length read there alone. -/
theorem qLen_left {f : HField} (H : HasLen γ f) (H' : QuantumZipper.IsVagueLimitOnR (Iio 0) (lenSeq γ f) (qLenOn γ (Iio 0) f)) :
    (qLen γ f).restrict (Iio 0) = qLenOn γ (Iio 0) f :=
  (S03A2.Vg.restrict (U := {0}ᶜ) H isOpen_Iio fun _ hx => ne_of_lt hx).unique isOpen_Iio H'

theorem bankLen_left (f : HField) (s : ℝ) : bankLen γ f .left (Ioo 0 s) = qLen γ f (Ioo (-s) 0) := by
  have hm : Measurable fun x : ℝ => Side.left.sign * x := measurable_const_mul _
  unfold bankLen
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 fun x hx => hx.1, Measure.map_apply hm measurableSet_Ioo]
  congr 1; ext x
  simp only [Side.sign, mem_preimage, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem ray_left : Side.left.ray = Iio 0 := by
  ext x; simp [Side.ray, Side.sign]

/-- **8l1, the real interval of a component** (`11-geometry.tex`, lines 74 to 79 and 424): the clauses of `S08L.real_interval`, for every
additive constant and every strip chart in which the length exists on both rays. -/
theorem real_interval (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {a : Ω → Stage} {ℓ : Ω → ℝ≥0 → ℝ≥0} {h : Ω → HField} (E : ChordPair γ w P a ℓ h) :
    ∀ᵐ ω ∂P, ∀ (c : ℝ) (T : ℝ≥0) (g : ArcGap (a ω) T) (F : ℂ → ℂ) (x y : ℝ → ℝ), ArcChart g F x y →
      HasLen γ (chartField γ (shift (h ω) c) F) →
      bankTotal γ (chartField γ (shift (h ω) c) F) .left = qLen γ (shift (h ω) c) (Ioo g.p g.q) ∧
      ∀ s : ℝ, bankLen γ (chartField γ (shift (h ω) c) F) .left (Ioo 0 (Real.exp s)) =
        qLen γ (shift (h ω) c) (Ioo (y s) g.q) := by
  filter_upwards [left_bank hγ hw E] with ω H c T g F x y hF hL
  obtain ⟨h1, h2, h3⟩ := H c T g F x y hF
  have e := qLen_left hL h1
  refine ⟨?_, fun s => ?_⟩
  · rw [bankTotal_eq, ray_left, ← h2, ← e, Measure.restrict_apply measurableSet_Iio, inter_self]
  · rw [bankLen_left, ← h3 s, ← e, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 fun t ht => ht.2]

/-! ## 8l2 -/

/-- Two embeddings of one bead differ by a dilation. -/
theorem exists_dil {f f' : HField} (h : Bead.of γ f' = Bead.of γ f) : ∃ a : ℝ, 0 < a ∧ f' = chg γ hWin (mulChart a) f := by
  obtain ⟨a, ha, h1⟩ := (DBead.mk_eq_iff γ _ _).1 h.symm
  exact ⟨a, ha, congrArg Prod.fst h1⟩

theorem dil_edge {a : ℝ} (ha : 0 < a) : EdgeChart (mulChart a) hWin hWin {0}ᶜ {0}ᶜ fun x => a * x := by
  refine ⟨conf_mul_half ha, flat_zero, fun x hx => ⟨mul_ne_zero ha.ne' hx, ?_⟩⟩
  have h1 : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
  have h2 := (h1.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  simpa [mulChart] using h2

/-- The dilation in the strip is a translation. -/
theorem toStrip_dil {a : ℝ} (ha : 0 < a) (f : HField) :
    toStrip γ (chg γ hWin (mulChart a) f) = slide (Real.log a) (toStrip γ f) := by
  have hc : Conf (fun z : ℂ => z + (Real.log a : ℝ)) quantumStrip quantumStrip :=
    ⟨(differentiable_id.add_const _).differentiableOn, (add_left_injective _).injOn, fun z hz => by
      rw [mem_strip] at hz ⊢; simpa using hz⟩
  have e : slide (Real.log a) (toStrip γ f) = chg γ quantumStrip (fun z : ℂ => z + (Real.log a : ℝ)) (toStrip γ f) :=
    Lib.N21_2Fin.pullAdd_congr_window _ (fun _ _ => rfl) fun z _ => by simp [corr]
  rw [e]
  unfold toStrip
  rw [chg_comp γ (conf_mul_half ha) S06O2.conf_exp, chg_comp γ S06O2.conf_exp hc]
  congr 1; funext z
  show (a : ℂ) * Complex.exp z = Complex.exp (z + (Real.log a : ℝ))
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ha, mul_comm]

/-- One good field: the sizes are the same in each embedding, and each embedding is good. -/
theorem sizes_of_good (hγ : γ ∈ Ioo 0 2) {f f' : HField} (A : AreaGood γ f) (L : EdgeGood γ {0}ᶜ f) (h : Bead.of γ f' = Bead.of γ f) :
    (AreaGood γ f' ∧ EdgeGood γ {0}ᶜ f') ∧ ∀ m : Size, m.of γ f' = m.of γ f := by
  obtain ⟨a, ha, rfl⟩ := exists_dil h
  obtain ⟨A', eA⟩ := S03A4.area_chart hγ A (conf_mul_half ha)
  obtain ⟨-, -, L', eL⟩ := S03A4.edge_chart hγ flat_zero L (dil_edge ha)
  refine ⟨⟨A', L'⟩, fun m => ?_⟩
  cases m with
  | area =>
    have hu : ∀ {k : HField}, AreaGood γ k → qArea γ k univ = qArea γ k (points hWin) := fun H => by
      have := measure_inter_conull (s := univ) H.lim.1
      rwa [univ_inter, eq_comm] at this
    show qArea γ _ univ = qArea γ f univ
    rw [hu A', hu A, eA _ subset_rfl hWin.isOpen.measurableSet]
    congr 1
    refine subset_antisymm (image_subset_iff.2 (conf_mul_half ha).maps) fun z hz => ?_
    refine ⟨((a⁻¹ : ℝ) : ℂ) * z, (conf_mul_half (inv_pos.2 ha)).maps hz, ?_⟩
    show (a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
  | bank s =>
    show bankTotal γ _ s = bankTotal γ f s
    simp only [edgeLen_half] at eL
    have hs : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const_mul _)
    have h0 : s.ray ⊆ ({0}ᶜ : Set ℝ) := fun x (hx : 0 < s.sign * x) h0 => by
      rw [mem_singleton_iff.1 h0, mul_zero] at hx; exact lt_irrefl _ hx
    rw [bankTotal_eq, bankTotal_eq]
    refine (eL _ h0 hs).trans ?_
    show qLen γ f _ = _
    congr 1
    refine subset_antisymm (image_subset_iff.2 fun x (hx : 0 < s.sign * x) => ?_) fun x (hx : 0 < s.sign * x) => ⟨a⁻¹ * x, ?_, ?_⟩
    · show 0 < s.sign * (a * x)
      rw [mul_left_comm]; exact mul_pos ha hx
    · show 0 < s.sign * (a⁻¹ * x)
      rw [mul_left_comm]; exact mul_pos (inv_pos.2 ha) hx
    · exact mul_inv_cancel_left₀ ha.ne' x
  | life =>
    show ∫⁻ x : ℝ, _ = ∫⁻ x : ℝ, _
    rw [toStrip_dil ha]
    simp only [S06O3.mode_slide']
    exact lintegral_add_right_eq_self (fun x => ENNReal.ofReal (γ ^ 2 / 2 * Real.exp (γ * mode 0 (toStrip γ f) x))) _

/-- Almost surely every embedding of every bead of the thin wedge is a good field, for area and length. -/
theorem bead_good (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ r ∂thinRaw γ w, ∀ i l f, r i = some (l, f) → ∀ f', Bead.of γ f' = Bead.of γ f →
      (AreaGood γ f' ∧ EdgeGood γ {0}ᶜ f') ∧ ∀ m : Size, m.of γ f' = m.of γ f :=
  ae_thin hγ hw' fun c hc => by
    obtain ⟨-, -, -, -, -, -, B, -⟩ := S03S2.fields hγ
    filter_upwards [good_area hγ (B c hc).1, good_edge hγ flat_zero (B c hc).2] with f h1 h2 f' hf using sizes_of_good hγ h1 h2 hf

theorem sizes : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2),
    ∀ᵐ r ∂thinRaw γ w, ∀ i l f, r i = Option.some (l, f) → ∀ f', Bead.of γ f' = Bead.of γ f →
      ∀ m : Anc6.Size, m.of γ f' = m.of γ f := by
  intro γ w hγ _ hw'
  filter_upwards [bead_good hγ hw'] with r H i l f hi f' hf using (H i l f hi f' hf).2

/-- Every embedding of a bead of the thin wedge has its length on both rays: the condition of `real_interval`. -/
theorem bead_limit (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ r ∂thinRaw γ w, ∀ i l f, r i = some (l, f) → ∀ f', Bead.of γ f' = Bead.of γ f → HasLen γ f' := by
  filter_upwards [bead_good hγ hw'] with r H i l f hi f' hf using hasLen_of_good (H i l f hi f' hf).1.2

end MoT.S08L
