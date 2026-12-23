import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N25_6FinCollar
import InteractingSLE.Spec.Analysis.SchwarzHarmonic

/-!
# Node 43.3: the laws of the mirrored, the exchanged and the complementary field

* `law_flip`, `law_exch`: the laws of `flip h` and of `exchangeField k h`;
* `law_swap`, `law_compl`: for the unsigned heights of a word: the mirrored field has the heights of `w.swap`, and the exchanged
  field has the heights of `w.complement K`;
* `field_unsigned`, `unsigned_field`: `w.field K` and the unsigned law are exchanged by the sign;
* `exchanged_law`: the second clause of 43.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {b b' : Steps} {K : ℝ} {w : Word}

theorem tendsto_sigma (x : ℝ) : Tendsto (fun z : ℂ => -star z) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[IGBlueprint.H] ((-x : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => sigma_H hz⟩
  have hc : Continuous fun z : ℂ => -star z := continuous_star.neg
  have e : -star (x : ℂ) = ((-x : ℝ) : ℂ) := by
    rw [show star (x : ℂ) = (starRingEnd ℂ) (x : ℂ) from rfl, Complex.conj_ofReal]; push_cast; rfl
  rw [← e]
  exact (hc.tendsto _).mono_left nhdsWithin_le_nhds

theorem harm_sigma {m : ℂ → ℝ} (hm : InnerProductSpace.HarmonicOnNhd m IGBlueprint.H) :
    InnerProductSpace.HarmonicOnNhd (fun z => m (-star z)) IGBlueprint.H := by
  have h1 : InnerProductSpace.HarmonicOnNhd (InteractingSLE.Analysis.SchwarzHarmonic.oddExtension m) {z : ℂ | z.im ≠ 0} := by
    refine InteractingSLE.Analysis.SchwarzHarmonic.harmonicOnNhd_oddExtension
      (isOpen_ne_fun Complex.continuous_im continuous_const) (fun z hz => ?_) (fun z hz => hm z hz.2) fun x hx => ?_
    · show (starRingEnd ℂ z).im ≠ 0
      rw [Complex.conj_im]; exact neg_ne_zero.2 hz
    · exact absurd (Complex.ofReal_im x) hx
  have h2 : InnerProductSpace.HarmonicOnNhd
      (fun z => InteractingSLE.Analysis.SchwarzHarmonic.oddExtension m (-z)) IGBlueprint.H :=
    LQGMetric.harmonicOnNhd_comp_holo (isOpen_ne_fun Complex.continuous_im continuous_const) QuantumZipper.isOpen_H h1
      differentiable_neg.differentiableOn fun z hz => by
        show (-z).im ≠ 0
        rw [Complex.neg_im]; exact neg_ne_zero.2 (show 0 < z.im from hz).ne'
  refine fun z hz => (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h2.neg z hz)
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with y hy
  have h3 : (-y).im < 0 := by rw [Complex.neg_im]; exact neg_neg_of_pos hy
  show m (-star y) = -InteractingSLE.Analysis.SchwarzHarmonic.oddExtension m (-y)
  rw [InteractingSLE.Analysis.SchwarzHarmonic.oddExtension_of_neg h3, neg_neg, map_neg]
  rfl

/-- **The law of the mirrored field.** -/
theorem law_flip (hb : b.valid) (hb' : b'.valid)
    (hv : ∀ x ∉ b.changes, b'.value (-x) = -b.value x) : b.law.map flip = b'.law := by
  have hs := N25_6Fin.mean_spec hb
  have hS : {x : ℝ | -x ∈ b.changes}.Finite := b.changes.finite_toSet.preimage neg_injective.injOn
  have hm : EqOn b'.mean (fun z => -b.mean (-star z)) IGBlueprint.H := by
    refine mean_of hb' (g := fun x => -b.value (-x)) hS ⟨(harm_sigma hs.1).neg, ?_, fun x hx => ?_⟩ fun x hx _ => ?_
    · obtain ⟨C, hC⟩ := hs.2.1
      exact ⟨C, fun z hz => by rw [abs_neg]; exact hC _ (sigma_H hz)⟩
    · exact ((hs.2.2 (-x) hx).comp (tendsto_sigma x)).neg
    · have := hv (-x) hx
      rwa [neg_neg] at this
  refine law_of hb hb' meas_flip (F := fun φ => -mir φ) (c := fun _ => 0) (fun h φ => ?_) (fun φ => ?_) fun φ => ?_
  · rw [flip_apply, map_neg, add_zero]
  · exact (InteractingSLE.WangWu.zeroGFFTestCov_neg_neg _ _).trans (cov_mir φ)
  · rw [int_eqOn hm]
    refine (add_zero _).trans ?_
    have e : ∀ z, b.mean z * (-mir φ) z = -b.mean z * mir φ z := fun z => by
      show b.mean z * -(mir φ z) = _; ring
    simp only [e]
    exact int_mir (fun z => -b.mean z) φ

theorem lift_lim (k : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (lift k) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 ((if x < 0 then 1 else -1) * (period k / 2))) := by
  have h : ∀ a : ℝ, Tendsto Complex.arg (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 a) →
      Tendsto (lift k) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 (2 * chi k * a - period k / 2)) := fun a ha =>
    (ha.const_mul _).sub_const _
  rcases lt_or_gt_of_ne hx with h0 | h0
  · have h2 : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} (x : ℂ) :=
      Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using h0) (by simp)
    have h3 := h _ (h2.mono fun z (hz : 0 < z.im) => hz.le).tendsto
    rw [Complex.arg_ofReal_of_neg h0] at h3
    convert h3 using 2
    simp only [h0, if_true]
    unfold period; ring
  · have h2 : ContinuousAt Complex.arg (x : ℂ) := Complex.continuousAt_arg (Or.inl (by simpa using h0))
    have h3 := h _ (h2.tendsto.mono_left nhdsWithin_le_nhds)
    rw [Complex.arg_ofReal_of_nonneg h0.le] at h3
    convert h3 using 2
    simp only [not_lt.2 h0.le, if_false]
    ring

/-- **The law of the exchanged field.** -/
theorem law_exch (k : ℝ) (hb : b.valid) (hb' : b'.valid) (h0' : (0 : ℝ) ∈ b'.changes)
    (hc : ∀ x ≠ 0, -x⁻¹ ∈ b'.changes ↔ x ∈ b.changes)
    (hv : ∀ x ∉ b.changes, b'.value (-x⁻¹) = b.value x + (if x < 0 then -1 else 1) * (period k / 2)) :
    b.law.map (exchangeField k) = b'.law := by
  have hs := N25_6Fin.mean_spec hb
  have hm : EqOn b'.mean (fun z => b.mean (-z⁻¹) + lift k z) IGBlueprint.H := by
    refine mean_of hb' (g := b'.value) (S := b'.changes) b'.changes.finite_toSet ⟨?_, ?_, fun x hx => ?_⟩ fun x _ _ => rfl
    · have h1 : InnerProductSpace.HarmonicOnNhd (fun z => b.mean (-z⁻¹)) IGBlueprint.H :=
        LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H QuantumZipper.isOpen_H hs.1
          N7_1F.differentiableOn_J N7_1F.mapsTo_J
      have h2 : InnerProductSpace.HarmonicOnNhd (lift k) IGBlueprint.H := by
        have := (N25_6Fin.harmonic_mul (2 * chi k) (S := IGBlueprint.H) fun w hw =>
          N25_6Fin.harmonicAt_arg (N25_6Fin.slit_of_H hw)).sub
          (fun z _ => InnerProductSpace.harmonicAt_const (period k / 2))
        exact this
      exact h1.add h2
    · obtain ⟨C, hC⟩ := hs.2.1
      refine ⟨C + (|2 * chi k| * π + |period k / 2|), fun z hz => (abs_add_le _ _).trans (add_le_add (hC _ (N7_1F.J_mem hz)) ?_)⟩
      unfold lift
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi z) (abs_nonneg _)
    · have hx0 : x ≠ 0 := fun h => hx (h ▸ h0')
      have hy : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
      have e : -(-x⁻¹)⁻¹ = x := by rw [inv_neg, neg_neg, inv_inv]
      have h1 : -x⁻¹ ∉ b.changes := fun h => hx (by have := (hc _ hy).2 h; rwa [e] at this)
      have h2 := hv _ h1
      rw [e] at h2
      rw [h2]
      have h3 := ((hs.2.2 _ h1).comp (N7_1F.tendsto_J hx0)).add (lift_lim k hx0)
      rcases lt_or_gt_of_ne hx0 with h | h
      · have h4 : ¬ -x⁻¹ < 0 := not_lt.2 (by have := inv_lt_zero.2 h; linarith)
        rw [if_pos h] at h3
        rw [if_neg h4]
        exact h3
      · have h4 : -x⁻¹ < 0 := by have := inv_pos.2 h; linarith
        rw [if_neg (not_lt.2 h.le)] at h3
        rw [if_pos h4]
        exact h3
  refine law_of hb hb' (meas_exch k) (F := conf_J.push) (c := fun φ => ∫ z, lift k z * φ z) (fun h φ => exch_apply k h φ)
    (fun φ => ?_) fun φ => ?_
  · have := conf_J.push_cov QuantumZipper.isOpen_H subset_rfl φ φ
    have e : (fun z : ℂ => -z⁻¹) '' QuantumZipper.H = QuantumZipper.H := N7_1F.image_J
    rw [e] at this
    exact this
  · rw [int_eqOn hm, conf_J.push_int]
    have i1 := N4_6FieldCompose.integrable_mul_test (U := hWin) (a := fun z => b.mean (-z⁻¹))
      ((mean_cont hb).comp N7_1F.differentiableOn_J.continuousOn N7_1F.mapsTo_J) φ
    have i2 := N4_6FieldCompose.integrable_mul_test (U := hWin) (a := lift k) (lift_cont k) φ
    simp only [add_mul]
    rw [integral_add i1 i2]

/-! ### Words -/

theorem law_swap (hw : w.ordered) : (w.unsigned K).law.map flip = (w.swap.unsigned K).law :=
  law_flip (steps_valid K w) (steps_valid K _) fun _ hx => value_swap hw hx

theorem law_compl (hK : 0 < K) (hw : w.ordered) :
    (w.unsigned K).law.map (exchangeField (dual K)) = ((w.complement K).unsigned K).law :=
  law_exch (dual K) (steps_valid K w) (steps_valid K _) (zero_mem_breaks _)
    (fun _ hx => breaks_compl K w hx) fun _ hx => value_compl hK hw hx

/-- The heights of a word as steps. -/
def sgn (K : ℝ) (w : Word) : Steps := ⟨w.heights K, w.breaks⟩

theorem sgn_valid (K : ℝ) (w : Word) : (sgn K w).valid := N7_3Fin.breaks_valid w K

theorem breaks_sub (w : Word) {x : ℝ} (h : x ∉ w.breaks) : x ∉ w.marks := fun h' => h (N42_1Fin.breaks_iff.2 h')

theorem field_sgn (K : ℝ) (w : Word) : w.field K = (sgn K w).law := by
  refine N15_6.gffLaw_congr (U := hWin) fun z hz => ?_
  refine N42_1Fin.mean_eq (w := w) (k := K) w.breaks.finite_toSet (N25_6Fin.mean_spec (sgn_valid K w)) (fun x _ _ => rfl) hz

theorem unsigned_field (K : ℝ) (w : Word) : (w.unsigned K).law.map (fun g => -g) = w.field K := by
  rw [field_sgn]
  exact law_neg (steps_valid K w) (sgn_valid K w) fun x _ _ => (neg_neg _).symm

theorem field_unsigned (K : ℝ) (w : Word) : (w.field K).map (fun g => -g) = (w.unsigned K).law := by
  rw [field_sgn]
  exact law_neg (sgn_valid K w) (steps_valid K w) fun x _ _ => rfl

/-- **The second clause of 43.3.** -/
theorem exchanged_law (hK : 0 < K) (hw : w.ordered) :
    (w.field K).map (exchangeSigned K) = (w.complement K).field K := by
  have e : exchangeSigned K = (fun g : HField => -g) ∘ exchangeField (dual K) ∘ fun g : HField => -g := rfl
  have m := N7_1F.measurable_neg_fld
  rw [e, ← Measure.map_map m ((meas_exch _).comp m), ← Measure.map_map (meas_exch _) m, field_unsigned, law_compl hK hw,
    unsigned_field]

end IGBlueprint.Lib.N43_3Fin
