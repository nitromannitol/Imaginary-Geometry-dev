import IGBlueprint.Lib.N72_6FinRghA
import IGBlueprint.Lib.N72_2FinFoW
import IGBlueprint.Lib.N24_1Fin

/-!
# Node 72.6, `RoughStep`: the beginning of the radial path of a legal word

`ae_map_um`: an almost sure universally measurable event of the image. `exists_op`: a valid opening at a legal word. `ae_cut`: the path which is read
in the opening has no simple piece, by 24.1 and 15.1. `rw_radial`: for `4 < K`, any drift and any legal word, no short early piece of the radial path is
on a simple arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Rgh

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N24_1Fin (Reg Geo geo_of_valid)
open IGBlueprint.Lib.N47_2Fin.Wal (UM um_rough)
open IGBlueprint.Lib.N64_8Fin (RW qt TT um_TT qt_iff meas_qt)
open IGBlueprint.Lib.N35_2Fin (exists_cls ae_good diskK_spec)

/-- **An almost sure universally measurable event of the image.** -/
theorem ae_map_um {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → X} (hf : AEMeasurable f P)
    {T : Set X} (hT : UM T) (h : ∀ᵐ ω ∂P, f ω ∈ T) : ∀ᵐ x ∂P.map f, x ∈ T := by
  have h1 : NullMeasurableSet Tᶜ (P.map f) := (hT (P.map f) inferInstance).compl
  show P.map f Tᶜ = 0
  rw [Measure.map_apply₀ hf h1]
  exact h

/-- **An opening at a legal word.** -/
theorem exists_op {a : CircleWord} (ha : a.legal) : ∃ o : Opening, o.a = a ∧ o.valid := by
  obtain ⟨e, he, hne⟩ := ((Ioo_infinite (show (0:ℝ) < 2 * π by positivity)).sdiff (finite_range a.gap)).nonempty
  let z : ℂ := -cis (-(e / 2))
  have hz : 0 < z.im := by
    show 0 < (-cis (-(e / 2))).im
    unfold cis
    rw [Complex.neg_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [he.1]) (by linarith [he.2])
  have hs : star z / z = cis e := by
    have h1 : star (cis (-(e / 2))) = cis (e / 2) := by
      unfold cis
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    show star (-cis (-(e / 2))) / -cis (-(e / 2)) = cis e
    rw [star_neg, h1, neg_div_neg_eq]
    unfold cis
    rw [← Complex.exp_sub]
    congr 1
    push_cast; ring
  have hpole : ∀ i, cis (a.v i) ≠ cis a.w * star z / z := fun i h => by
    rw [mul_div_assoc, hs, ← N24_1Fin.cis_add'] at h
    unfold cis at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h2 : (a.v i : ℂ) = ((a.w + e + n * (2 * π) : ℝ) : ℂ) := by
      have h3 := congrArg (· * (-Complex.I)) hn
      simp only [add_mul, mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one] at h3
      rw [h3]; push_cast; ring
    have h3 : a.v i = a.w + e + n * (2 * π) := Complex.ofReal_injective h2
    have hg : a.gap i = e + (n + a.turns i : ℤ) * (2 * π) := by
      show a.v i + a.offset i - a.w = _
      rw [h3, show a.offset i = 2 * π * (a.turns i : ℝ) from rfl]; push_cast; ring
    have h4 := ha.1.2 i
    rw [hg] at h4
    have hπ : 0 < 2 * π := Real.two_pi_pos
    have h5 : (n + a.turns i : ℤ) = 0 := by
      have h6 : ((n + a.turns i : ℤ) : ℝ) < 1 := by nlinarith [h4.2, he.1]
      have h7 : (-1 : ℝ) < ((n + a.turns i : ℤ) : ℝ) := by nlinarith [h4.1, he.2]
      have h8 : (n + a.turns i : ℤ) < 1 := by exact_mod_cast h6
      have h9 : (-1 : ℤ) < (n + a.turns i : ℤ) := by exact_mod_cast h7
      omega
    rw [h5, Int.cast_zero, zero_mul, add_zero] at hg
    exact hne ⟨i, hg⟩
  let R : ℝ := z.im / 16
  have hR : 0 < R := div_pos hz (by norm_num)
  obtain ⟨x, hx, hxm⟩ := ((Ioo_infinite (show 3 * R / 2 < 2 * R by linarith)).sdiff (N5_2Fin.finite_marks (Opening.word ⟨a, z, R, 0⟩))).nonempty
  refine ⟨⟨a, z, R, x⟩, rfl, ha, hR, ?_, hpole, ?_, hxm⟩
  · show 8 * (z.im / 16) < z.im; linarith
  · show |x| ∈ Ioo (3 * R / 2) (2 * R)
    rw [abs_of_pos (by linarith [hx.1])]; exact hx

variable {K : ℝ} {a : CircleWord}

/-- **The path in the opening has no simple piece.** -/
theorem ae_cut (hK : 4 < K) (b C : ℝ) {o : Opening} (hv : o.valid) : ∀ᵐ x ∂diskK K b C o.a, NoSimplePiece (o.cut x.1) := by
  have hK0 : 0 < K := by linarith
  have g := geo_of_valid hv
  have hw : o.word.ready := N5_2.ready_of_legal (N72_2Fin.Fo.word_legal g.z_pos g.marks hv.1)
  have hC := StageLaw.isProbabilityMeasure_chordal hK0 hw.1
  have hP : IsProbabilityMeasure (paired K o.word) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 (by rw [N15_6.paired_fst hK0 hw.1]; exact hC)
  have h1 : ∀ᵐ c ∂chordal K o.word, NoSimplePiece c ∧ c.start = pt 0 := by
    filter_upwards [(n15_1 K hK).1 _ hw, N15_1.ae_start_ready hK0 hw] with c h1 h2
    exact ⟨h1.1, h2⟩
  rw [← N15_6.paired_fst hK0 hw.1] at h1
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
  -- the reference law
  set f : Curve × HField → Curve × Fld (hCap (2 * o.R)) := fun x => (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2) with hf
  have hfm : Measurable f := ((N37_3.measurable_through (N24_1Fin.isClosed_outer o.R)).comp measurable_fst).prodMk
    ((N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)).comp measurable_snd)
  have h3 : ∀ᵐ x ∂paired K o.word, (f x).1 ∈ {T : Curve | NoSimplePiece T} := by
    filter_upwards [h2] with x ⟨k1, k2⟩
    refine nsp_part k1 ⟨lt_of_le_of_ne (N37_3.firstTime_mem _ _).1 fun h0 => ?_, (N37_3.firstTime_mem _ _).2⟩
    have k3 := (N37_3.firstTime_le_iff (N24_1Fin.isClosed_outer o.R) x.1 0).1 h0.symm.le
    rcases k3 with k3 | ⟨t, ht, k3⟩
    · linarith
    · have k4 : t = 0 := le_antisymm ht t.2.1
      rw [← N1_2.run_eq_rep, k4] at k3
      have k5 : x.1.run ((0 : unitInterval) : ℝ) = pt 0 := k2
      rw [k5, N24_1Fin.pt_mem_outer, norm_zero] at k3
      linarith [g.R_pos]
  have h4 : ∀ᵐ y ∂(o.reference K).map Prod.fst, y ∈ {T : Curve | NoSimplePiece T} := by
    have e : (o.reference K).map Prod.fst = (paired K o.word).map fun x => (f x).1 := Measure.map_map measurable_fst hfm
    rw [e]
    exact ae_map_um (measurable_fst.comp hfm).aemeasurable um_rough h3
  have h5 := ae_of_ae_map measurable_fst.aemeasurable h4
  -- the law of the opened path
  obtain ⟨-, ⟨h6, h7⟩, -⟩ := (N24_1Fin.n24_1_of.2 K b C o hK0 hv).1
  have h8 := h6.ae_le h5
  have hmap : AEMeasurable (fun x : DiskPair => (o.cut x.1, o.localField K b C x.2)) (diskK K b C o.a) := by
    have hS := N24_1Fin.surv_of_kernels (b := b) (C := C) hK0 g hv.1 (N24_1Fin.diskKernels_diskK hK0)
    obtain ⟨A⟩ := N24_1Fin.exists_gset (N24_1Fin.ae_gd hK0 hv g hS)
    obtain ⟨c, hc, hce⟩ := N24_1Fin.exists_cutM A g
    refine AEMeasurable.prodMk ⟨fun x => c x.1, hc.comp measurable_fst, ?_⟩ (Measurable.aemeasurable ?_)
    · filter_upwards [A.ae] with x hx
      exact (hce x.1 hx).symm
    · rw [show (fun x : DiskPair => o.localField K b C x.2) = fun x => restrictField (hCap (2 * o.R)) (N24_1Fin.XF g K b C x.2) from
        funext fun x => N24_1Fin.localField_eq hv K b C x.2]
      exact (N2_3R.measurable_restrictField (N24_1Fin.hCap_le_hWin _)).comp ((N24_1Fin.measurable_XF g K b C).comp measurable_snd)
  exact ae_of_ae_map hmap h8

theorem meas_dr : Measurable fun r : Radial => qt r.W := meas_qt.comp N20_1T.measurable_W

/-- **No short early piece of the radial path of a legal word is on a simple arc.** -/
theorem rw_radial (hK : 4 < K) (μ : ℝ) (ha : a.legal) : ∀ᵐ r ∂radial K μ a, qt r.W ∈ TT := by
  have hK0 : 0 < K := by linarith
  have hs : Real.sqrt K ≠ 0 := (Real.sqrt_pos.2 hK0).ne'
  obtain ⟨o, rfl, hv⟩ := exists_op ha
  have g := geo_of_valid hv
  obtain ⟨ε, hε, hc⟩ := exists_cls ha
  have hsp := diskK_spec K (μ * Real.sqrt K) 0 hK0
  have hfst : (diskK K (μ * Real.sqrt K) 0 o.a).map Prod.fst = radial K μ o.a := by
    have h := (hsp.2 _ ha.1).1.1
    rwa [mul_div_cancel_right₀ _ hs] at h
  have hJ : IsProbabilityMeasure (diskK K (μ * Real.sqrt K) 0 o.a) := hsp.1.2 _ ha.1
  have h1 := ae_good (μ := μ) hK0 hε hc
  have h2 := N21_1Pair.ae_radialValidityEvent (μ := μ) hK0 ha.1
  have h3 := h1.and h2
  rw [← hfst] at h3 ⊢
  have h5 : ∀ᵐ y ∂((diskK K (μ * Real.sqrt K) 0 o.a).map Prod.fst).map (fun r : Radial => qt r.W), y ∈ TT := by
    rw [Measure.map_map meas_dr measurable_fst]
    refine ae_map_um (meas_dr.comp measurable_fst).aemeasurable um_TT ?_
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h3, ae_cut hK (μ * Real.sqrt K) 0 hv] with x ⟨⟨k1, k2⟩, k3⟩ k4
    have hA : AllGen x.1.W := N40_2Cor.allGen_of_event k1.life ⟨k1.contW, k1.contV⟩ k3
    have hr : Reg o x.1 := ⟨k1.valid, k1.life, k1.contW, congrArg CircleWord.w k2⟩
    exact (qt_iff k1.contW hA.gen0 hr.tip_cont).2 (rw_cut hr g hA k4)
  exact ae_of_ae_map meas_dr.aemeasurable h5

end IGBlueprint.Lib.N72_6Fin.Rgh
