import IGBlueprint.Lib.N25_6FinNest
import IGBlueprint.Lib.N25_6FinCut
import IGBlueprint.Lib.N25_6FinAng
import IGBlueprint.Lib.N25_6FinTub

/-!
# Node 25.6: a usable nest as a general opening

`exists_tub`: a usable nest gives the data of a general opening, whose cut profile turns the window
term of the nest into the mean of the chordal word.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N4_1Chain (clos)

variable {o : Opening} {N : Nest}

theorem z_not_clos (hu : o.usable N) : o.z ∉ clos N.outer := by
  rw [clos_eq_closure]; exact hu.2.2

theorem exists_branch (hu : o.usable N) : ∃ l : ℂ → ℂ, ContinuousOn l (dbl N.outer) ∧ l 0 = 0 ∧
    ∀ w ∈ dbl N.outer, Complex.exp (l w) = 1 - w / o.z := by
  have hO := hu.2.1.2.2.1
  have hz : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  obtain ⟨ζ, hζ, hfar⟩ := exists_far_point hO
  exact exists_unit_branch (isCompact_dbl hO) (isPreconnected_out hO)
    (fun ζ hζ h => hζ.2 ((mem_dbl hζ.1.le).1 h)) (clos_sub_dbl hO (zero_mem_clos hO)) hζ hfar
    ⟨hz, z_not_clos hu⟩

/-- The branch used by the nest is the given one. -/
theorem sameBranch_eq (hN : N.valid) {g : ℂ → ℂ} {l : ℂ → ℝ} (hl : ContinuousOn l (clos N.outer))
    (hg : ∀ w ∈ clos N.outer, ArgOf (l w) (g w)) {w : ℂ} (hw : w ∈ clos N.outer) :
    Opening.sameBranch N g (l 0) w = l w := by
  have e := clos_eq_closure N.outer
  have hc := isPreconnected_clos hN.2.2.1
  have hz := zero_mem_clos hN.2.2.1
  rw [e] at hl hg hw hc hz
  have h := Classical.epsilon_spec (p := fun l' : ℂ → ℝ =>
    ContinuousOn l' (closure (points N.outer.inside)) ∧ l' 0 = l 0 ∧
      ∀ z ∈ closure (points N.outer.inside), ArgOf (l' z) (g z)) ⟨l, hl, rfl, hg⟩
  exact arg_unique hc h.1 hl h.2.2 hg hz h.2.1 hw

section Branch

variable {l : ℂ → ℂ} (hu : o.usable N) (hl : ContinuousOn l (dbl N.outer)) (h0 : l 0 = 0)
  (hw : ∀ w ∈ dbl N.outer, Complex.exp (l w) = 1 - w / o.z)
include hu hl h0 hw

theorem conj_branch : ContinuousOn (fun w => conj (l (conj w))) (dbl N.outer) ∧
    ∀ w ∈ dbl N.outer, Complex.exp (conj (l (conj w))) = 1 - w / conj o.z := by
  refine ⟨Complex.continuous_conj.comp_continuousOn (hl.comp Complex.continuous_conj.continuousOn
    fun w hw => conj_mem_dbl hw), fun w hw' => ?_⟩
  rw [Complex.exp_conj, hw _ (conj_mem_dbl hw')]
  simp

theorem im_conj_branch {w : ℂ} (hwc : w ∈ clos N.outer) :
    (conj (l (conj w))).im = (poleLog (conj o.z) w).im := by
  have hO := hu.2.1.2.2.1
  have hz : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  obtain ⟨h1, h2⟩ := conj_branch hu hl h0 hw
  have hsub := clos_sub_dbl hO
  refine arg_unique (l := fun w => (conj (l (conj w))).im) (l' := fun w => (poleLog (conj o.z) w).im)
    (g := fun w => 1 - w / conj o.z) (isPreconnected_clos hO)
    (Complex.continuous_im.comp_continuousOn (h1.mono hsub)) ?_ (fun v hv => ?_) (fun v hv => ?_)
    (zero_mem_clos hO) ?_ hwc
  · refine Complex.continuous_im.comp_continuousOn ?_
    exact ContinuousOn.clog (by fun_prop) fun v hv => slit_one_sub_conj hz (clos_im hO hv)
  · have := argOf_exp (conj (l (conj v)))
    rwa [h2 v (hsub hv)] at this
  · have := argOf_exp (poleLog (conj o.z) v)
    rwa [poleLog, Complex.exp_log (Complex.slitPlane_ne_zero
      (slit_one_sub_conj hz (clos_im hO hv)))] at this
  · simp [h0, poleLog]

theorem f_eq_exp {w : ℂ} (hwc : w ∈ dbl N.outer) (hwi : 0 ≤ w.im) :
    o.f w = Complex.exp (o.a.w * Complex.I + l w - conj (l (conj w))) := by
  have hz : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  have hz0 := z_ne hz
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  obtain ⟨-, h2⟩ := conj_branch hu hl h0 hw
  have h3 : 1 - w / conj o.z ≠ 0 := by rw [← h2 w hwc]; exact Complex.exp_ne_zero _
  have h4 : w - conj o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  have h5 : conj o.z - w ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h4
  rw [Complex.exp_sub, Complex.exp_add, hw w hwc, h2 w hwc]
  unfold Opening.f Opening.poleImage IGBlueprint.cis
  simp only [Complex.star_def]
  have e1 : 1 - w / o.z = -(w - o.z) / o.z := by field_simp; ring
  have e2 : 1 - w / conj o.z = -(w - conj o.z) / conj o.z := by field_simp; ring
  rw [e1, e2]
  field_simp

theorem deriv_f_eq_exp {w : ℂ} (hwc : w ∈ dbl N.outer) (hwi : 0 ≤ w.im) :
    deriv o.f w = Complex.exp ((Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + Real.pi / 2) * Complex.I -
      2 * conj (l (conj w))) := by
  have hz : 0 < o.z.im := (geo_of_valid hu.1).z_pos
  have hz0 := z_ne hz
  have hzc : conj o.z ≠ 0 := by simpa using hz0
  obtain ⟨-, h2⟩ := conj_branch hu hl h0 hw
  have h3 : 1 - w / conj o.z ≠ 0 := by rw [← h2 w hwc]; exact Complex.exp_ne_zero _
  have h4 : w - conj o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  rw [Complex.exp_sub, ← deriv_f_zero o hz, two_mul, Complex.exp_add, h2 w hwc, deriv_f o h4,
    deriv_f o (by rw [zero_sub]; exact neg_ne_zero.2 hzc)]
  have e2 : 1 - w / conj o.z = -(w - conj o.z) / conj o.z := by field_simp; ring
  rw [e2]
  field_simp
  ring

/-- **The window term is the profile plus the calibrated mean.** -/
theorem windowTerm_eq (q b C : ℝ) {w : ℂ} (hwc : w ∈ clos N.outer) (hwi : 0 < w.im) :
    o.windowTerm N q b w - o.calibration q b C =
      o.word.mean q w + prof l (o.a.strength q) b w - o.a.harmonic q C (o.f w) := by
  have hO := hu.2.1.2.2.1
  have hsub := clos_sub_dbl hO
  obtain ⟨h1, h2⟩ := conj_branch hu hl h0 hw
  have b1 : Opening.sameBranch N o.f o.a.w w = o.a.w + (l w).im - (conj (l (conj w))).im := by
    have h := sameBranch_eq (g := o.f) (l := fun w => o.a.w + (l w).im - (conj (l (conj w))).im)
      hu.2.1 ((continuousOn_const.add (Complex.continuous_im.comp_continuousOn (hl.mono hsub))).sub
        (Complex.continuous_im.comp_continuousOn (h1.mono hsub))) (fun v hv => by
          have := argOf_exp (o.a.w * Complex.I + l v - conj (l (conj v)))
          rw [← f_eq_exp hu hl h0 hw (hsub hv) (clos_im hO hv)] at this
          simpa using this) hwc
    simpa [h0] using h
  have b2 : Opening.sameBranch N (deriv o.f) (o.a.w + Real.pi / 2) w =
      o.a.w + Real.pi / 2 - 2 * (conj (l (conj w))).im := by
    have h := sameBranch_eq (g := deriv o.f)
      (l := fun w => o.a.w + Real.pi / 2 - 2 * (conj (l (conj w))).im)
      hu.2.1 (continuousOn_const.sub (continuousOn_const.mul
        (Complex.continuous_im.comp_continuousOn (h1.mono hsub)))) (fun v hv => by
          have := argOf_exp ((Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + Real.pi / 2) * Complex.I -
            2 * conj (l (conj v)))
          rw [← deriv_f_eq_exp hu hl h0 hw (hsub hv) (clos_im hO hv)] at this
          have e : ((Real.log ‖deriv o.f 0‖ : ℂ) + (o.a.w + Real.pi / 2) * Complex.I -
              2 * conj (l (conj v))).im = o.a.w + Real.pi / 2 - 2 * (conj (l (conj v))).im := by
            have : (o.a.w + Real.pi / 2 : ℂ) = ((o.a.w + Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
            rw [this]; simp
          rwa [e] at this) hwc
    simpa [h0] using h
  have b3 : Real.log ‖o.f w‖ = (l w).re - (l (conj w)).re := by
    rw [f_eq_exp hu hl h0 hw (hsub hwc) hwi.le, Complex.norm_exp, Real.log_exp]
    simp
  have b4 := im_conj_branch hu hl h0 hw hwc
  have b5 := mean_full o hu.1 q b C hwi
  have b6 : (conj (l (conj w))).im = -(l (conj w)).im := Complex.conj_im _
  unfold Opening.windowTerm
  rw [b1, b2, b3, prof_eq, ← b5, ← b4, b6]
  ring

end Branch

/-- **A usable nest is a general opening.** -/
theorem exists_tub (hu : o.usable N) : ∃ t : Tube.Tub, t.toOpening = o ∧ Tube.Ge t ∧
    t.E = pt ⁻¹' N.inner.edge.trace ∧
    (∀ q b C : ℝ, ∀ w ∈ points N.middle.inside,
      o.word.mean q w + (t.F (o.a.strength q) b).f w - o.a.harmonic q C (o.f w) =
        o.windowTerm N q b w - o.calibration q b C) ∧ t.K = clos N.inner := by
  obtain ⟨hI, hM, hO, hIM, hMO⟩ := hu.2.1
  have g := geo_of_valid hu.1
  have hzO := z_not_clos hu
  have hzM : o.z ∉ clos N.middle := fun h => hzO (clos_mono hMO h)
  have hzI : o.z ∉ clos N.inner := fun h => hzM (clos_mono hIM h)
  obtain ⟨l, hl, h0, hw⟩ := exists_branch hu
  obtain ⟨am, M, ham, hpole⟩ := exists_pole_bound (N4_1Chain.isCompact_clos hI)
    (isPreconnected_out hI) g.z_pos hzI
  have hOs : ∀ w ∈ interior (dbl N.outer), conj w ∈ interior (dbl N.outer) := fun w hw => by
    refine mem_interior_iff_mem_nhds.2 ?_
    have h1 : dbl N.outer ∈ 𝓝 (conj (conj w)) := by
      rw [Complex.conj_conj]; exact mem_interior_iff_mem_nhds.1 hw
    have h2 := Complex.continuous_conj.continuousAt.preimage_mem_nhds (x := conj w) h1
    refine mem_of_superset h2 fun v hv => ?_
    have := conj_mem_dbl (A := N.outer) (w := conj v) hv
    rwa [Complex.conj_conj] at this
  have hcut := fun α b : ℝ => exists_cut isOpen_interior hOs
    (fun w hwO => analyticAt_branch hl hw (mem_interior_iff_mem_nhds.1 hwO)) (isCompact_dbl hM)
    (fun _ => conj_mem_dbl) (dbl_sub_interior hO hMO) α b
  choose F hF using hcut
  refine ⟨⟨o, pt ⁻¹' N.inner.edge.trace, clos N.inner, interior (dbl N.inner),
    interior (dbl N.middle), am, M, F⟩, rfl, ?_, rfl, fun q b C w hwm => ?_, rfl⟩
  · refine
      { toGeo := g
        E_closed := (N37_3.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
        zero_E := zero_not_edge hI
        E_K := edge_sub_clos hI
        K_compact := N4_1Chain.isCompact_clos hI
        zero_K := zero_mem_clos hI
        K_im := fun w hw => clos_im hI hw
        U_open := isOpen_interior
        K_U := fun w hw => mem_interior_dbl hI (by rw [fold_of_nonneg (clos_im hI hw.1)]; exact hw.1)
          (by rw [fold_of_nonneg (clos_im hI hw.1)]; exact hw.2)
        U_K := fun w hw hi => (mem_dbl hi).1 (interior_subset hw)
        conn := isPreconnected_out hI
        z_K := hzI
        z_N := fun h => hzM ((mem_dbl g.z_pos.le).1 (interior_subset h))
        am_pos := ham
        pole := hpole
        N_open := isOpen_interior
        K_N := (clos_sub_dbl hI).trans (dbl_sub_interior hM hIM)
        F_eq := fun α b w hwN hwi => ?_
        dens_N := fun α b w hwN => (hF α b w hwN).2 }
    have hwO := interior_subset (dbl_sub_interior hO hMO (interior_subset hwN))
    show ∃ k : ℤ, (F α b).f w = _
    rw [(hF α b w hwN).1]
    exact prof_mod (hw w hwO) (hw _ (conj_mem_dbl hwO)) α b
  · have hwN := inside_sub_interior hM hwm
    have hwi : 0 < w.im := N37_3.inside_le_hWin hM hwm
    have hwO : w ∈ clos N.outer := clos_mono hMO (subset_closure ⟨w, hwm, rfl⟩)
    show _ + (F _ b).f w - _ = _
    rw [(hF _ b w hwN).1, windowTerm_eq hu hl h0 hw q b C hwO hwi]

end IGBlueprint.Lib.N25_6Fin
