import IGBlueprint.Lib.N62_5FinDefs
import IGBlueprint.Lib.N62_7FinWrd
import IGBlueprint.Lib.N42_1FinField
import IGBlueprint.Lib.N43_3FinMirPre
import IGBlueprint.Lib.N33_1FinBdField
import IGBlueprint.Lib.N15_8FinMove

/-!
# Node 62.5: the field seen from a corner, and the fields of the chords

`Fol μ g`: the law `μ` is that of a field with boundary data `g`, off a finite set. It is stable under translations, the mirror, added
constants and the change of the target. **`viewStep : ViewStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Conf gc)
open IGBlueprint.Lib.N43_3Fin (sigma sigma_sigma)
open IGBlueprint.Lib.N62_7Fin (Slit slit_valid data_valid viewed_valid width_pos target_real)
open InteractingSLE (IsBoundedHarmonicExtension)

/-- The law of a field with the boundary data `g`. -/
structure Fol (μ : Measure HField) (g : ℝ → ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  char : ∃ (S : Set ℝ) (m : ℂ → ℝ), S.Finite ∧ IsBoundedHarmonicExtension g S m ∧
    ∀ φ : HTest, ∫ T : HField, cis (T φ) ∂μ = charGaussian (∫ z, m z * φ z) (gc H φ φ)

theorem bhe_cont {g : ℝ → ℝ} {S : Set ℝ} {m : ℂ → ℝ} (h : IsBoundedHarmonicExtension g S m) : ContinuousOn m H := fun z hz =>
  (h.1 z hz).1.continuousAt.continuousWithinAt

theorem fol_law {b : Steps} (hb : b.valid) : Fol b.law b.value := by
  have e := N42_1Fin.field_word (k := 1) one_pos hb
  refine ⟨e ▸ N7_1F.isProb_word 1 _, _, b.mean, b.changes.finite_toSet, N25_6Fin.mean_spec hb, fun φ => ?_⟩
  rw [← e, N42_1Fin.field_char, N37_3K0.integral_eq_of_eqOn (N42_1Fin.mean_word one_pos hb)]

variable {μ : Measure HField} {g : ℝ → ℝ}

theorem int_map {F : HField → HField} (hF : Measurable F) (φ : HTest) :
    ∫ T : HField, cis (T φ) ∂μ.map F = ∫ T : HField, cis (F T φ) ∂μ :=
  integral_map (f := fun T : HField => cis (T φ)) hF.aemeasurable
    (N42_1Fin.measurable_cis.comp (LQGMetric.measurable_distOn_apply φ)).aestronglyMeasurable

/-- **The boundary data give the law.** -/
theorem Fol.eq (h : Fol μ g) {b : Steps} (hb : b.valid) {S : Set ℝ} (hS : S.Finite) (hg : ∀ x ∉ S, g x = b.value x) : μ = b.law := by
  have := h.prob
  obtain ⟨S', m, hS', hm, hc⟩ := h.char
  have e := N42_1Fin.field_word (k := 1) one_pos hb
  have h2 := N25_6Fin.mean_spec hb
  have h3 : EqOn m b.mean H := N37_3K0.eqOn_of_isBHE (g := g) hS' (b.changes.finite_toSet.union hS) hm
    ⟨h2.1, h2.2.1, fun x hx => by rw [hg x fun h' => hx (Or.inr h')]; exact h2.2.2 x fun h' => hx (Or.inl h')⟩
  rw [← e, ← Measure.map_id (μ := μ)]
  refine N42_1Fin.map_eq_field measurable_id fun φ => ?_
  rw [N37_3K0.integral_eq_of_eqOn (N42_1Fin.mean_word one_pos hb), ← N37_3K0.integral_eq_of_eqOn h3]
  exact hc φ

/-- A pull-back by a conformal map of the half-plane. -/
theorem Fol.pull (h : Fol μ g) {f : ℂ → ℂ} {c : ℂ → ℝ} {g' : ℝ → ℝ} (hf : Conf f) (hfs : f '' H = H) (hc : ContinuousOn c H)
    (hg : ∀ (S : Set ℝ) (m : ℂ → ℝ), S.Finite → IsBoundedHarmonicExtension g S m →
      ∃ S' : Set ℝ, S'.Finite ∧ IsBoundedHarmonicExtension g' S' fun z => m (f z) + c z) :
    Measurable (fun T : HField => pullAdd hWin f c T) ∧ Fol (μ.map fun T => pullAdd hWin f c T) g' := by
  have := h.prob
  obtain ⟨S, m, hS, hm, hch⟩ := h.char
  obtain ⟨S', hS', hm'⟩ := hg S m hS hm
  have hM := hf.meas_pull hc
  refine ⟨hM, (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance, S', _, hS', hm', fun φ => ?_⟩
  rw [int_map hM]
  have e1 : ∀ T : HField, cis (pullAdd hWin f c T φ) = cis (∫ z, c z * φ z) * cis (T (hf.push φ)) := fun T => by
    rw [hf.pull hc, add_comm, N42_1Fin.cis_add]
  simp only [e1]
  rw [integral_const_mul, hch, N42_1Fin.charGaussian_eq, N42_1Fin.charGaussian_eq, ← mul_assoc, ← N42_1Fin.cis_add, hf.push_int]
  have h1 := hf.push_cov QuantumZipper.isOpen_H subset_rfl φ φ
  rw [show f '' QuantumZipper.H = H from hfs] at h1
  rw [h1]
  have i1 := N4_6FieldCompose.integrable_mul_test (U := hWin) hc φ
  have i2 := N4_6FieldCompose.integrable_mul_test (U := hWin) (a := fun z => m (f z)) ((bhe_cont hm).comp hf.hol.continuousOn hf.maps) φ
  have e2 : (∫ z, c z * φ z) + ∫ z, m (f z) * φ z = ∫ z, (m (f z) + c z) * φ z := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => by show _ = (m (f z) + c z) * φ z; ring)
  rw [e2]
  rfl

theorem Fol.move (h : Fol μ g) (x : ℝ) : Measurable (fun T : HField => moveField hWin (x : ℂ) 0 T) ∧
    Fol (μ.map fun T => moveField hWin (x : ℂ) 0 T) fun y => g (y + x) :=
  h.pull (N42_1Fin.conf_shift x) (N42_1Fin.image_shift x) continuousOn_const fun S m hS hm =>
    ⟨{y | y + x ∈ S}, hS.preimage (add_left_injective x).injOn, by simpa using N42_1Fin.mean_shift x hm⟩

theorem Fol.shift (h : Fol μ g) (c : ℝ) : Measurable (fun T : HField => IGBlueprint.shift T c) ∧
    Fol (μ.map fun T => IGBlueprint.shift T c) fun y => g y + c := by
  have := h.prob
  obtain ⟨S, m, hS, hm, hch⟩ := h.char
  have hM := N42_1Fin.measurable_shift c
  refine ⟨hM, (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance, S, fun z => m z + c, hS, ?_, fun φ => ?_⟩
  · obtain ⟨hharm, ⟨C, hC⟩, hlim⟩ := hm
    refine ⟨fun z hz => (hharm z hz).add (InnerProductSpace.harmonicAt_const _), ⟨C + |c|, fun z hz => ?_⟩,
      fun x hx => (hlim x hx).add_const c⟩
    exact (abs_add_le _ _).trans (by linarith [hC z hz])
  · rw [int_map hM]
    have h1 : ∀ T : HField, cis (IGBlueprint.shift T c φ) = cis (c * mass φ) * cis (T φ) := fun T => by
      rw [N25_2Pin.shift_apply, ← N42_1Fin.cis_add, add_comm]
    simp only [h1]
    rw [integral_const_mul, hch, N42_1Fin.charGaussian_eq, N42_1Fin.charGaussian_eq, ← mul_assoc, ← N42_1Fin.cis_add]
    have hi := N4_6FieldCompose.integrable_mul_test (U := hWin) (bhe_cont hm) φ
    have hi' : Integrable fun z => c * φ z := (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    simp only [add_mul]
    rw [integral_add hi hi', integral_const_mul, add_comm]
    rfl

theorem Fol.flip (h : Fol μ g) : Measurable (N43_3Fin.flip : HField → HField) ∧ Fol (μ.map N43_3Fin.flip) fun y => -g (-y) := by
  have := h.prob
  obtain ⟨S, m, hS, hm, hch⟩ := h.char
  have e0 : (N43_3Fin.flip : HField → HField) = N43_3Fin.Mir.fl N43_3Fin.Mir.mw_H := funext fun T => (N43_3Fin.Mir.fl_flip T).symm
  rw [e0]
  have hM := N43_3Fin.Mir.measurable_fl N43_3Fin.Mir.mw_H
  have hm' : IsBoundedHarmonicExtension (fun y => -g (-y)) (Neg.neg ⁻¹' S) fun z => -m (sigma z) :=
    InteractingSLE.Sec7.FlowReflect.IsBoundedHarmonicExtension.reflect hm fun x hx => ⟨hx, rfl⟩
  refine ⟨hM, (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).2 inferInstance, Neg.neg ⁻¹' S, _,
    hS.preimage neg_injective.injOn, hm', fun φ => ?_⟩
  rw [int_map hM]
  have h1 : ∀ T : HField, cis (N43_3Fin.Mir.fl N43_3Fin.Mir.mw_H T φ) = cis (T (-N43_3Fin.Mir.tm N43_3Fin.Mir.mw_H φ)) := fun T => by
    rw [N43_3Fin.Mir.fl_apply, map_neg]
  simp only [h1]
  rw [hch]
  have e1 : ∀ z, (-N43_3Fin.Mir.tm N43_3Fin.Mir.mw_H φ : HTest) z = -φ (sigma z) := fun z =>
    congrArg Neg.neg (N43_3Fin.Mir.tm_apply _ φ z)
  congr 1
  · rw [← N43_3Fin.Mir.int_sig]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show m (sigma z) * _ = -m (sigma z) * φ z
    rw [e1, sigma_sigma]; ring
  · have e2 : ((-N43_3Fin.Mir.tm N43_3Fin.Mir.mw_H φ : HTest) : ℂ → ℝ) = -fun z => φ (InteractingSLE.LP.reflectC z) := funext e1
    show greenCov H _ _ = greenCov H φ φ
    rw [e2]
    exact (InteractingSLE.Sec7.FlowReflect.zeroGFFTestCov_neg_neg' _ _).trans
      (InteractingSLE.Sec7.FlowReflect.zeroGFFTestCov_H_reflectC φ φ)

/-! ### The change of the target -/

section Target

variable {r : ℝ}

theorem coord_eq {z : ℂ} (hz : z ∈ H) : localCoord (targetMap (-r)) z = ((-r : ℝ) : ℂ) * z / (((-r : ℝ) : ℂ) + z) :=
  N33_1FinBd.coord_target hz

theorem coord_im (e : ℝ) {z : ℂ} (hz : z ∈ H) : ((e : ℂ) * z / ((e : ℂ) + z)).im = e ^ 2 * z.im / Complex.normSq ((e : ℂ) + z) := by
  have h1 : (e : ℂ) + z ≠ 0 := N33_1FinBd.add_ne hz
  have h2 : Complex.normSq ((e : ℂ) + z) ≠ 0 := Complex.normSq_eq_zero.not.2 h1
  rw [Complex.div_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add,
    sub_zero, add_zero]
  field_simp
  ring

theorem coord_mem {e : ℝ} (he : e ≠ 0) {z : ℂ} (hz : z ∈ H) : (e : ℂ) * z / ((e : ℂ) + z) ∈ H := by
  show 0 < Complex.im _
  rw [coord_im e hz]
  exact div_pos (mul_pos (by positivity) hz) (Complex.normSq_pos.2 (N33_1FinBd.add_ne hz))

theorem conf_coord {e : ℝ} (he : e ≠ 0) : Conf (localCoord (targetMap e)) ∧ localCoord (targetMap e) '' H = H := by
  have hm := N33_1FinBd.mob_target he
  have hmaps : MapsTo (localCoord (targetMap e)) H H := fun z hz => by
    rw [N33_1FinBd.coord_target hz]; exact coord_mem he hz
  refine ⟨⟨fun z hz => (hm.hol z hz).differentiableWithinAt, (N33_1FinBd.conf_target he).2, hmaps⟩,
    Subset.antisymm (image_subset_iff.2 hmaps) fun w hw => ?_⟩
  have h1 : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have h2 : ((-e : ℝ) : ℂ) + w ≠ 0 := N33_1FinBd.add_ne hw
  have h3 := coord_mem (neg_ne_zero.2 he) hw
  refine ⟨_, h3, ?_⟩
  rw [N33_1FinBd.coord_target h3]
  push_cast at h2 ⊢
  have h4 : (e : ℂ) + -e * w / (-e + w) = -(e * e) / (-e + w) := by field_simp; ring
  rw [h4]
  field_simp

/-- **The field seen from the target `-r`.** -/
theorem Fol.target (h : Fol μ g) (k : ℝ) (hr : 0 < r) : Measurable (fun T : HField => targetField k (-r) T) ∧
    Fol (μ.map fun T => targetField k (-r) T) fun x => g (r * x / (r - x)) - if r < x then period k else 0 := by
  have he : -r ≠ 0 := by linarith
  obtain ⟨hf, hfs⟩ := conf_coord he
  have hta : ContinuousOn (fun z => -chi k * targetArgument (-r) z) H := continuousOn_const.mul N33_1FinBd.cont_targetArgument
  refine h.pull hf hfs hta fun S m hS hm => ?_
  have hinj : InjOn (fun x : ℝ => r * x / (r - x)) {r}ᶜ := fun x hx y hy hxy => by
    have h1 : r - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    have h2 : r - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
    have h3 : r * x / (r - x) = r * y / (r - y) := hxy
    rw [div_eq_div_iff h1 h2] at h3
    have h4 : r * r * (x - y) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (mul_self_eq_zero.1 h5) hr.ne'
    · linarith
  refine ⟨insert r ({r}ᶜ ∩ (fun x : ℝ => r * x / (r - x)) ⁻¹' S), (Set.Finite.insert _ ?_), ?_, ?_, fun x hx => ?_⟩
  · refine Set.Finite.of_finite_image (f := fun x : ℝ => r * x / (r - x)) (hS.subset ?_) (hinj.mono inter_subset_left)
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  · intro z hz
    have h1 : InnerProductSpace.HarmonicAt (fun z => m (localCoord (targetMap (-r)) z)) z :=
      N4_1.harmonicAt_comp (hm.1 _ (hf.maps hz)) (hf.hol.analyticAt (QuantumZipper.isOpen_H.mem_nhds hz))
    have h2 : InnerProductSpace.HarmonicAt (fun z => 2 * chi k * (z + ((-r : ℝ) : ℂ)).arg) z :=
      InteractingSLE.Impl.harmonicOnNhd_const_mul (2 * chi k) (N15_8Fin.harmonic_arg (d := -r)) z hz
    have h3 := (h1.add h2).add (InnerProductSpace.harmonicAt_const (-(2 * chi k * π)))
    convert h3 using 1
    funext y
    show m _ + -chi k * (-2 * ((y + ((-r : ℝ) : ℂ)).arg - if -r < 0 then π else 0)) = m _ + 2 * chi k * _ + _
    rw [ite_eq_left (by linarith : -r < 0)]
    ring
  · obtain ⟨C, hC⟩ := hm.2.1
    refine ⟨C + |chi k| * (4 * π), fun z hz => (abs_add_le _ _).trans (add_le_add (hC _ (hf.maps hz)) ?_)⟩
    rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    show |-2 * ((z + ((-r : ℝ) : ℂ)).arg - if -r < 0 then π else 0)| ≤ _
    rw [ite_eq_left (by linarith : -r < 0), abs_mul]
    have h1 := abs_le.1 (Complex.abs_arg_le_pi (z + ((-r : ℝ) : ℂ)))
    have h2 : |(z + ((-r : ℝ) : ℂ)).arg - π| ≤ 2 * π := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2, Real.pi_pos]⟩
    rw [show |(-2 : ℝ)| = 2 by norm_num]
    linarith
  · have hxr : x ≠ r := fun h => hx (.inl h)
    have hxS : r * x / (r - x) ∉ S := fun h => hx (.inr ⟨hxr, h⟩)
    have h1 := N15_8Fin.tendsto_arg (d := -r) (x := x) (by rwa [neg_neg])
    have h2 : Tendsto (fun z : ℂ => -chi k * targetArgument (-r) z) (𝓝[H] (x : ℂ)) (𝓝 (-(if r < x then period k else 0))) := by
      have h3 := ((h1.sub_const (if -r < 0 then π else 0)).const_mul (-2)).const_mul (-chi k)
      have e : -(if r < x then period k else 0) = -chi k * (-2 * ((if x < - -r then π else 0) - if -r < 0 then π else 0)) := by
        rw [ite_eq_left (by linarith : -r < 0), neg_neg]
        unfold period
        rcases lt_or_gt_of_ne hxr with h | h
        · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le)]; ring
        · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h]; ring
      rw [e]; exact h3
    have h4 : Tendsto (localCoord (targetMap (-r))) (𝓝[H] (x : ℂ)) (𝓝[H] ((r * x / (r - x) : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hf.maps hz⟩
      have h0 : ((-r : ℝ) : ℂ) + (x : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact_mod_cast fun h => hxr (by linarith)
      have h5 : ContinuousAt (fun z : ℂ => ((-r : ℝ) : ℂ) * z / (((-r : ℝ) : ℂ) + z)) (x : ℂ) :=
        ContinuousAt.div (by fun_prop) (by fun_prop) h0
      have h6 : ((r * x / (r - x) : ℝ) : ℂ) = ((-r : ℝ) : ℂ) * x / (((-r : ℝ) : ℂ) + x) := by
        have h7 : r - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxr)
        have h8 : -r + x ≠ 0 := fun h => hxr (by linarith)
        have h9 : r * x / (r - x) = -r * x / (-r + x) := by field_simp; ring
        rw [h9]; push_cast; rfl
      rw [h6]
      refine (h5.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using (N33_1FinBd.coord_target hz).symm
    have h5 := ((hm.2.2 _ hxS).comp h4).add h2
    show Tendsto _ _ (𝓝 (g (r * x / (r - x)) - if r < x then period k else 0))
    rw [sub_eq_add_neg]
    exact h5

end Target

/-! ### The views and the chords -/

variable {a : Arrival}

theorem view_fol (hb : a.slitData.valid) (s : Side) : Measurable (viewOf a s) ∧ Fol (a.slitData.law.map (viewOf a s)) (a.viewedData s).value := by
  obtain ⟨m1, h1⟩ := (fol_law hb).move (a.port s)
  cases s
  · obtain ⟨m2, h2⟩ := h1.flip
    have e : viewOf a .left = N43_3Fin.flip ∘ fun T => moveField hWin (a.port .left : ℂ) 0 T := rfl
    rw [e]
    refine ⟨m2.comp m1, ?_⟩
    rw [← Measure.map_map m2 m1]
    convert h2 using 1
    funext x
    show (-1) * a.slitData.value (a.port .left + (-1) * x) = -a.slitData.value (-x + a.port .left)
    rw [show a.port .left + (-1) * x = -x + a.port .left by ring]; ring
  · refine ⟨m1, ?_⟩
    have e : viewOf a .right = fun T => moveField hWin (a.port .right : ℂ) 0 T := rfl
    rw [e]
    convert h1 using 1
    funext x
    show 1 * a.slitData.value (a.port .right + 1 * x) = a.slitData.value (x + a.port .right)
    rw [one_mul, one_mul, add_comm]

/-- **The laws of the views and of the layers.** -/
theorem viewStep : ViewStep := by
  intro a hk hab S
  have hb := slit_valid S hab
  refine ⟨fun s => ?_, fun j => ?_⟩
  · obtain ⟨m1, h1⟩ := view_fol hb s
    refine ⟨m1.aemeasurable, h1.eq ?_ (S := ∅) finite_empty fun x _ => rfl⟩
    have := viewed_valid hb s 0
    intro y hy
    filter_upwards [this y hy] with z hz
    have hz' : (a.viewedData s).value z + 0 = (a.viewedData s).value y + 0 := hz
    simpa using hz'
  · obtain ⟨m1, h1⟩ := view_fol hb a.chosen
    obtain ⟨m2, h2⟩ := h1.shift (a.tilt j)
    have hv := data_valid S hab j
    rw [show (a.word j).field a.k = (a.data j).law from N42_1Fin.field_word hk.1 hv]
    by_cases ht : j < a.turns
    · obtain ⟨m3, h3⟩ := h2.target a.k (width_pos S)
      have e : layerOf a j = (fun T => targetField a.k (-a.width) T) ∘ (fun T => shift T (a.tilt j)) ∘ viewOf a a.chosen := by
        funext f; exact ite_eq_left ht
      rw [e]
      refine ⟨(m3.comp (m2.comp m1)).aemeasurable, ?_⟩
      rw [← Measure.map_map m3 (m2.comp m1), ← Measure.map_map m2 m1]
      refine h3.eq hv (S := {a.width}) (finite_singleton _) fun x hx => ?_
      have hd : a.data j = Arrival.intermediate a.k a.width ((a.viewedData a.chosen).withHeight (a.tilt j)) := ite_eq_left ht
      rw [hd]
      show _ = Steps.value _ (value (targetMap (-a.width) (realPt x))).re - _
      rw [target_real hx]
      rfl
    · have e : layerOf a j = (fun T => shift T (a.tilt j)) ∘ viewOf a a.chosen := by
        funext f; exact ite_eq_right ht
      rw [e]
      refine ⟨(m2.comp m1).aemeasurable, ?_⟩
      rw [← Measure.map_map m2 m1]
      refine h2.eq hv (S := ∅) finite_empty fun x _ => ?_
      have hd : a.data j = (a.viewedData a.chosen).withHeight (a.tilt j) := ite_eq_right ht
      rw [hd]
      rfl

end IGBlueprint.Lib.N62_5Fin
