import IGBlueprint.Lib.N30_2PatchReplay
import MoT.S03A2
import MoT.S03A2M
import MoT.S03S2
import MoT.S04J0
import MoT.SRO3
import MoT.POIA
import MoT.Anc_8_2Def
import MoT.S05M6E
import MoT.S08AA
import MoT.SrfGroup

/-!
# Pieces 8l1, 8l2, part A: good fields, and charts at the real line

* `good_edge`, `good_area`: almost every field of the class of Section 3 is good (3.A2, 3.A2t); `edge_shift`: so it is after a constant is added.
* `GEN.ae_thin`: what holds for almost every bead holds for all beads of the thin wedge.
* `edge_field`: the field of the chordal experiment is good on `ℝ ∖ {0}`.
* `chart_edge`: a strip chart of a component of the chord, read on `ℍ`, carries the negative ray to `(p, q)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08L

open Anc Anc6 Anc8 Sk03

variable {γ : ℝ}

/-! ## Good fields -/

theorem good_edge (hγ : γ ∈ Ioo 0 2) {U : Window} {J : Set ℝ} {μ : Measure (Fld U)} (hJ : FlatEdge U J) (hμ : LocGFFEdge U J μ) :
    ∀ᵐ h ∂μ, EdgeGood γ J h := by
  filter_upwards [S03A2.edge_class hγ U J μ hJ hμ, S03A2M.class_test.2.1 U J μ hJ hμ] with h H ht
  exact ⟨H.self.lim, H.self.bands, ht⟩

theorem good_area (hγ : γ ∈ Ioo 0 2) {U : Window} {μ : Measure (Fld U)} (hμ : LocGFF U μ) : ∀ᵐ h ∂μ, AreaGood γ h := by
  filter_upwards [S03A2.area_class hγ U μ hμ, S03A2M.class_test.1 U μ hμ] with h H ht
  exact ⟨H.self.lim, H.self.bands, ht⟩

theorem edge_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} (H : EdgeGood γ J h) (c : ℝ) : EdgeGood γ J (shift h c) :=
  have W := S03A2.edge_event hJ (γ := γ) (h := h) ⟨H.lim, H.bands⟩
  have A := W.add (fun _ => c) continuousOn_const
  ⟨A.lim, A.bands, S03A2M.class_test.2.2.2 U J h _ hJ continuousOn_const H.test⟩

theorem flat_open {I : Set ℝ} (hI : IsOpen I) : FlatEdge hWin I :=
  ⟨hI, fun _ _ => ⟨1, one_pos, by ext z; exact and_comm⟩⟩

theorem flat_zero : FlatEdge hWin {0}ᶜ := flat_open isOpen_compl_singleton

/-! ## The beads of the thin wedge -/

/-- What holds for almost every point of the intensity holds for all points of the sample. -/
theorem ae_poissonSeq {X : Type} [MeasurableSpace X] [Inhabited X] {μ : Measure X} [SigmaFinite μ] {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ r ∂poissonSeq μ, ∀ n x, r n = some x → p x := by
  obtain ⟨A, hA, hAm, hA0⟩ := ae_iff_exists_measurableSet_conull h
  have hN := S04J0.isPoisson_poissonSeq μ
  have hf : Measurable (Aᶜ.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hAm.compl
  have h0 := POIA.lintegral_lintegral hN hf
  rw [lintegral_indicator_one hAm.compl, show μ Aᶜ = 0 from hA0, lintegral_eq_zero_iff' (POIA.aemeasurable_lintegral hN hf)] at h0
  filter_upwards [h0] with r hr n x hx
  refine hA x (by_contra fun hn => ?_)
  have h1 : (pointMeasure r) Aᶜ = 0 := by rw [← lintegral_indicator_one hAm.compl]; exact hr
  rw [pointMeasure, Measure.sum_apply _ hAm.compl, ENNReal.tsum_eq_zero] at h1
  have := h1 n
  rw [hx] at this
  simp [hAm.compl, hn] at this

theorem ae_thin (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw' : w < γ ^ 2 / 2) {p : HField → Prop} (h : ∀ c, 0 < c → ∀ᵐ f ∂beadMeasure γ c, p f) :
    ∀ᵐ r ∂thinRaw γ w, ∀ i l f, r i = some (l, f) → p f := by
  have hc : 0 < -wedgeDrift γ w := by
    have := hγ.1; unfold wedgeDrift; rw [← neg_div]; exact div_pos (by linarith) this
  have : SigmaFinite (beadMeasure γ (-wedgeDrift γ w)) := SRO3.sigmaFinite_beadMeasure hγ hc
  have h3 : ∀ᵐ q ∂(volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ w)), p q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (h _ hc)
  filter_upwards [ae_poissonSeq h3] with r hr i l f hi using hr i (l, f) hi

/-! ## The field of the chordal experiment -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {w : ℝ}

theorem edge_field (hγ : γ ∈ Ioo 0 2) {a : Ω → Stage} {ℓ : Ω → ℝ≥0 → ℝ≥0} {h : Ω → HField} (E : ChordPair γ w P a ℓ h) :
    ∀ᵐ ω ∂P, EdgeGood γ {0}ᶜ (h ω) := by
  have hP := E.field.prob
  have hm : AEMeasurable h P := by simpa using E.field.meas
  set u : ℂ → ℝ := fun z => -(w / γ) * Real.log ‖z‖
  have hu : ContinuousOn u ({0}ᶜ : Set ℂ) :=
    continuousOn_const.mul (ContinuousOn.log continuous_norm.continuousOn fun _ hz => norm_ne_zero_iff.2 hz)
  have hu' : ContinuousOn u (points hWin) := hu.mono fun z hz => S03S2.half_nz hz
  have hl : LocallyIntegrableOn u (points hWin) := hu'.locallyIntegrableOn hWin.isOpen.measurableSet
  have hF : S03F1.IsFree hWin S03F1.kerH (P.map h) fun y => y - regular hWin u := by
    have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hm).2 hP
    refine S05M6.free_iff hl fun φ hφ => ?_
    have hc : Measurable fun y : HField => cis (y φ) := (by unfold cis; fun_prop : Measurable cis).comp (S03F1.measurable_eval φ)
    rw [integral_map hm hc.aestronglyMeasurable]
    have h1 := E.field.char φ hφ
    rw [← integral_condExp E.field.le, indicator_univ] at *
    rw [integral_congr_ae (h1.mono fun ω h2 => h2 (mem_univ ω)), integral_const, probReal_univ, one_smul]
  have h1 := S03S2.edge_free hF {0}ᶜ
  have h2 := ((S03S2.closed γ (U := hWin) (V := hWin) (μ := 0)).1 HField inferInstance (P.map h) _ (fun _ => u) inferInstance hF.meas
    fun _ => measurable_const).2 _ flat_zero (fun _ => hu.mono S03S2.half_edge) h1
  have e : (fun y : HField => y - regular hWin u + regular hWin u) = id := funext fun y => sub_add_cancel _ _
  rw [e, Measure.map_id] at h2
  exact ae_of_ae_map hm (good_edge hγ flat_zero h2)

/-! ## The chart at the real line -/

theorem mem_strip {z : ℂ} : z ∈ points quantumStrip ↔ 0 < z.im ∧ z.im < π := S06O2.mem_strip

theorem conf_log : Conf Complex.log hWin quantumStrip where
  diff z hz := (Complex.differentiableAt_log (Or.inr (ne_of_gt hz))).differentiableWithinAt
  inj z hz w hw e := by
    rw [← Complex.exp_log (S03S2.half_nz hz), ← Complex.exp_log (S03S2.half_nz hw), e]
  maps z hz := by
    have hz' : 0 < z.im := hz
    rw [mem_strip, Complex.log_im]
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun h => hz'.ne' ((Complex.arg_eq_zero_iff.1 h.symm).2),
      lt_of_le_of_ne (Complex.arg_le_pi z) fun h => hz'.ne' ((Complex.arg_eq_pi_iff.1 h).2)⟩

/-- On the negative ray the logarithm has the boundary values `log|x| + πi`. -/
theorem log_neg {x : ℝ} (hx : x < 0) : Tendsto Complex.log (𝓝[points hWin] (x : ℂ)) (edge (Real.log (-x)) π) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => conf_log.maps hz⟩
  have h1 := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := (x : ℂ)) (by simpa using hx) (by simp)
  have e : (Real.log ‖(x : ℂ)‖ : ℂ) + π * Complex.I = (Real.log (-x) : ℂ) + π * Complex.I := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx]
  rw [e] at h1
  exact h1.mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show 0 < z.im from hz))

/-- The boundary values on the negative ray of a strip chart of a component. -/
def side (y : ℝ → ℝ) (x : ℝ) : ℝ := y (Real.log (-x))

variable {a : Stage} {T : ℝ≥0} {g : ArcGap a T} {F : ℂ → ℂ} {x y : ℝ → ℝ}

theorem chartField_eq (hF : ArcChart g F x y) (h : HField) : chartField γ h F = chg γ hWin (F ∘ Complex.log) h :=
  chg_comp γ hF.conf conf_log h

theorem p_nonneg (ha : S08A.Chord a) (g : ArcGap a T) : 0 ≤ g.p := by
  refine ha.re_nonneg ?_
  have h1 : ∀ t ∈ zeros a, (a.η t).im = 0 := fun t ht => by rwa [ha.zeros_eq] at ht
  exact h1 _ g.2.1.left

theorem chart_edge (ha : S08A.Chord a) (hF : ArcChart g F x y) :
    EdgeChart (F ∘ Complex.log) hWin hWin (Iio 0) {0}ᶜ (side y) := by
  refine ⟨hF.conf.comp conf_log, flat_open isOpen_Iio, fun t ht => ⟨?_, (hF.up _).comp (log_neg ht)⟩⟩
  have h1 : side y t ∈ Ioo g.p g.q := hF.onto ▸ mem_range_self _
  exact ((p_nonneg ha g).trans_lt h1.1).ne'

theorem side_univ (hF : ArcChart g F x y) : side y '' Iio 0 = Ioo g.p g.q := by
  rw [← hF.onto]
  refine subset_antisymm (image_subset_iff.2 fun t _ => mem_range_self _) ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨-Real.exp s, neg_lt_zero.2 (Real.exp_pos s), by simp [side]⟩

theorem side_Ioo (hF : ArcChart g F x y) (s : ℝ) : side y '' Ioo (-Real.exp s) 0 = Ioo (y s) g.q := by
  ext r
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have h3 : side y t ∈ Ioo g.p g.q := hF.onto ▸ mem_range_self _
    refine ⟨hF.anti ?_, h3.2⟩
    rw [Real.log_lt_iff_lt_exp (by linarith)]; linarith
  · rintro ⟨h1, h2⟩
    have h3 : y s ∈ Ioo g.p g.q := hF.onto ▸ mem_range_self _
    obtain ⟨t, rfl⟩ : r ∈ range y := hF.onto ▸ ⟨h3.1.trans h1, h2⟩
    have h4 : t < s := hF.anti.lt_iff_gt.1 h1
    exact ⟨-Real.exp t, ⟨neg_lt_neg (Real.exp_lt_exp.2 h4), neg_lt_zero.2 (Real.exp_pos t)⟩, by simp [side]⟩

end MoT.S08L
