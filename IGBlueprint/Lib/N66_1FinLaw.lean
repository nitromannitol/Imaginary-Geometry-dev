import IGBlueprint.Lib.N66_1FinGeo
import IGBlueprint.Lib.N66_1FinLim
import IGBlueprint.Lib.N4_5ZR
import IGBlueprint.Lib.N47_3FinFst
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N43_5FinWnd
import IGBlueprint.Lib.N47_2FinLawRstFam

/-!
# Node 66.1: the law of the field in one cell

`inner_law`: the signed form of the field with the data `b` is the field of the inner word of `b`. `zb`: a field with Gaussian characters around `T` on
the open set `U` is a zero boundary field around the values of `T`. `cell_mean`: if the field in a chart has the heights of `b`, then the mean in the
chart is the mean of `b`. `cell_law`: the law of the field in the chart.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N4_5J
open IGBlueprint.Lib.N43_5Fin (word word_harm word_growth word_growth_inf coord_apply harm_hvalue ivt)
open IGBlueprint.Lib.N42_1Fin (Conf)
open SupercriticalConformalCovariance (IsConformalBijection)
open LQGMetric (IsZBGFFProcess)

variable {K : ℝ} {b b' : Steps}

/-- The law of a field depends on the data off a finite set only. -/
theorem law_congr (hb : b.valid) (hb' : b'.valid) {S : Set ℝ} (hS : S.Finite) (h : ∀ x ∉ S, b.value x = b'.value x) : b.law = b'.law := by
  obtain ⟨p1, p2, p3⟩ := N25_6Fin.mean_spec hb
  obtain ⟨q1, q2, q3⟩ := N25_6Fin.mean_spec hb'
  have h1 : IsBoundedHarmonicExtension b.value ((b.changes : Set ℝ) ∪ b'.changes ∪ S) b.mean := ⟨p1, p2, fun x hx => p3 x fun h => hx (Or.inl (Or.inl h))⟩
  have h2 : IsBoundedHarmonicExtension b.value ((b.changes : Set ℝ) ∪ b'.changes ∪ S) b'.mean :=
    ⟨q1, q2, fun x hx => by rw [h x fun h => hx (Or.inr h)]; exact q3 x fun h => hx (Or.inl (Or.inr h))⟩
  exact N15_6.gffLaw_congr (Impl.eqOn_of_isBoundedHarmonicExtension ((b.changes.finite_toSet.union b'.changes.finite_toSet).union hS) h2 h1)

theorem in_out (k : ℝ) (g : HField) : signedIn k (centeredOut k g) = g := by
  rw [N42_3Fin.signedIn_eq]; exact N47_2Fin.ret_out k g

theorem meas_in (k : ℝ) : Measurable (signedIn k) := N47_2FinLaw.meas_signed k

/-- **The signed form of the field with data `b`.** -/
theorem inner_law (hK : 0 < K) (hb : b.valid) : b.law.map (signedIn (dual K)) = (b.innerWord K).field K := by
  obtain ⟨S, hS, h⟩ := N47_3Fin.outer_inner hK hb
  rw [← law_congr (N47_2Fin.outerSteps_valid K _) hb hS h, ← N56_9Fin.out_law, Measure.map_map (meas_in _) (N56_9Fin.meas_out _)]
  have : signedIn (dual K) ∘ centeredOut (dual K) = id := funext (in_out _)
  rw [this, Measure.map_id]

/-! ### The field off the banks -/

variable {U : TopologicalSpace.Opens ℂ} {T : HField} {μ : Measure HField} [IsProbabilityMeasure μ]

/-- **A field with Gaussian characters around `T`.** -/
theorem zb (hU : (U : Set ℂ) ⊆ H) (hT : HarmonicDist T U)
    (hc : ∀ φ : HTest, ∫ g : HField, cis (g φ) ∂μ = charGaussian (T φ) (greenCov (U : Set ℂ) φ φ)) : IsZBGFFProcess U (offProc U (hvalue T)) μ := by
  obtain ⟨h1, h2⟩ := harm_hvalue U.isOpen hU hT
  have hm : ContinuousOn (hvalue T) U := fun z hz => (h1 z hz).1.continuousAt.continuousWithinAt
  refine N4_5ZR.zbgff_of_char hU le_rfl (by simp) (hm.locallyIntegrableOn U.isOpen.measurableSet) fun s k hs => ?_
  have hts : tsupport (N4_5ZR.ψt s k : ℂ → ℝ) ⊆ U := (N4_5ZR.tsupport_ψt s k).trans hs
  rw [N4_5L.gCF_eq, ← h2 _ hts, ← hc]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  show Complex.exp _ = Complex.exp _
  rw [mul_comm]

variable {G : ℂ → ℂ} {α : ℂ → ℝ} {χ : ℝ}

/-- **The field in a chart of a component** is a zero boundary field around the mean in the chart. -/
theorem cell_proc (hU : (U : Set ℂ) ⊆ H) (hT : HarmonicDist T U) (hz : IsZBGFFProcess U (offProc U (hvalue T)) μ) {V : Set ℂ} (hV : IsComp (U : Set ℂ) V)
    (hG : IsConformalBijection G H V) (hα : Lift H G α) :
    IsZBGFFProcess hWin (fun φ g => coordField hWin G α χ g φ - ∫ z, word G α χ T z * φ z) μ := by
  have hVU : V ⊆ U := by obtain ⟨p, -, rfl⟩ := hV; exact connectedComponentIn_subset _ _
  have hi := hG.2.injOn
  have hm : MapsTo G H H := fun z h => hU (hVU (hG.2.mapsTo h))
  have hc : (pchart G α).IsConformal := isConformal_pchart hG.1 hm hi
  have hd : ((pchart G α).dom : Set ℂ) = V := by rw [hc.coe_dom]; exact hG.2.image_eq
  have hdU : (pchart G α).dom ≤ U := fun z hz => hVU (hd ▸ hz)
  have hsp : IsOpen ((U : Set ℂ) \ (pchart G α).dom) := by rw [hd]; exact isOpen_diff_comp U.isOpen hV
  convert zbgff_pull hc hdU hsp hz using 2 with φ
  funext g
  have h1 := pull_apply hc hi hα.1 hdU hU χ (hvalue T) g φ
  show pullAdd hWin G (fun z => -χ * α z) g φ - _ = _
  rw [h1]
  have hcv : ContinuousOn (fun w => hvalue T (G w)) H := by
    have h2 := (harm_hvalue U.isOpen hU hT).1
    have h3 : ContinuousOn (hvalue T) U := fun z hz => (h2 z hz).1.continuousAt.continuousWithinAt
    exact h3.comp hG.1.continuousOn fun z hz => hVU (hG.2.mapsTo hz)
  have e : ∫ z, word G α χ T z * φ z = pmean G α χ (hvalue T) φ := by
    unfold pmean word
    rw [← integral_const_mul, ← integral_sub (N27_1Fin.integrable_harm hcv φ φ.tsupport_subset)
      ((N27_1Fin.integrable_harm hα.1 φ φ.tsupport_subset).const_mul χ)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e]; ring

/-- A function as a field. -/
theorem reg_eq {f : ℂ → ℝ} (hf : ContinuousOn f H) (φ : HTest) : regular hWin f φ = ∫ z, f z * φ z :=
  N25_2.regular_apply (hf.locallyIntegrableOn hWin.isOpen.measurableSet) φ

/-- **The mean in a chart in which the field has the heights of `b`.** -/
theorem cell_mean (hb : b.valid) (hU : (U : Set ℂ) ⊆ H) (hT : HarmonicDist T U) (hz : IsZBGFFProcess U (offProc U (hvalue T)) μ) {V : Set ℂ}
    (hV : IsComp (U : Set ℂ) V) (hG : IsConformalBijection G H V) (hα : Lift H G α) {R : Set ℂ} (hR : (U : Set ℂ) = H \ R) (hg : N43_5Fin.Grows R T)
    (hm : Measurable (coordField (U := hWin) hWin G α χ)) (hh : ∀ᵐ g ∂μ, Heights b (coordField hWin G α χ g)) : ∀ z ∈ H, word G α χ T z = b.mean z := by
  have hVU : V ⊆ U := by obtain ⟨p, -, rfl⟩ := hV; exact connectedComponentIn_subset _ _
  have hw : Harmonic H (word G α χ T) := word_harm U.isOpen hU hT hVU hG hα
  have hwc : ContinuousOn (word G α χ T) H := fun z hz => (hw z hz).1.continuousAt.continuousWithinAt
  obtain ⟨p1, ⟨C, p2⟩, p3⟩ := N25_6Fin.mean_spec hb
  have hbc : ContinuousOn b.mean H := fun z hz => (p1 z hz).1.continuousAt.continuousWithinAt
  -- the residual is good
  obtain ⟨E, -, hE1, hE2⟩ := N28_3.exists_boundary_good_set
  have hN : LQGMetric.IsZeroBoundaryGFF hWin (fun g => coordField hWin G α χ g - regular hWin (word G α χ T)) μ := by
    refine ⟨?_, ?_⟩
    · have h2 := (N25_2.measurable_add_fld (-regular hWin (word G α χ T))).comp hm
      have e : (fun g : HField => coordField hWin G α χ g - regular hWin (word G α χ T)) = (fun S : HField => S + -regular hWin (word G α χ T)) ∘ coordField hWin G α χ :=
        funext fun g => sub_eq_add_neg _ _
      rw [e]; exact h2
    convert cell_proc (χ := χ) hU hT hz hV hG hα using 2 with φ
    funext g
    show coordField hWin G α χ g φ - regular hWin (word G α χ T) φ = _
    rw [reg_eq hwc]
  obtain ⟨g, hgE, F, f1, f2, f3⟩ := ((hE1 hN).and hh).exists
  have hgood : N62_1Fin.Good (coordField hWin G α χ g - regular hWin (word G α χ T)) := hE2 _ hgE
  set D : ℂ → ℝ := fun z => word G α χ T z - b.mean z with hD
  have hDh : Harmonic H D := fun z hz => (hw z hz).sub (p1 z hz)
  have hDc : ContinuousOn D H := hwc.sub hbc
  have hR' : IsOpen (H \ R) := hR ▸ U.isOpen
  have hV' : IsComp (H \ R) V := hR ▸ hV
  have hb1 : ∀ x : ℝ, ∃ r : ℝ, 0 < r ∧ chartBound (fun w => D (w + x)) r := fun x => by
    refine ⟨1, one_pos, ?_⟩
    have h2 := N43_5Fin.chartBound_add (word_growth (χ := χ) hR' hV' hG hα hg x) (N43_5Fin.chartBound_smul (N43_5Fin.chartBound_bdd
      (f := fun w => b.mean (w + x)) (r := 1) (C := C) fun z hz => p2 _ (N43_5Fin.shift_mem hz x)) (-1))
    convert h2 using 2 with w; ring
  have hb2 : ∃ r : ℝ, 0 < r ∧ chartBound (D ∘ ivt) r := by
    refine ⟨1, one_pos, ?_⟩
    have h2 := N43_5Fin.chartBound_add (word_growth_inf (χ := χ) hR' hV' hG hα hg) (N43_5Fin.chartBound_smul (N43_5Fin.chartBound_bdd
      (f := b.mean ∘ ivt) (r := 1) (C := C) fun z hz => p2 _ (N43_5Fin.ivt_mem hz)) (-1))
    convert h2 using 2 with w; simp only [Function.comp_apply]; ring
  have key := vanish_count hDh (F := F ∪ b.changes) (f1.union b.changes.finite_toSet.isClosed) (f2.union b.changes.countable_toSet) (fun x hx => ?_) hb1 hb2
  · exact fun z hz => sub_eq_zero.1 (key z hz)
  · have hxF : x ∉ F := fun h => hx (Or.inl h)
    have hxb : x ∉ b.changes := fun h => hx (Or.inr h)
    obtain ⟨J, j1, j2, j3⟩ := f3 x hxF
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (b.changes.finite_toSet.isClosed.isOpen_compl) x hxb
    have hcst : ∀ y ∈ ball x ε, b.value y = b.value x := fun y hy =>
      N47_2FinLaw.valid_const hb (convex_ball x ε).isPreconnected (disjoint_left.2 fun z hz hz' => hball hz hz') _ hy _ (mem_ball_self hε)
    refine lim_of_bv hDh (T := regular hWin D) (reg_eq hDc) (j1.inter isOpen_ball) ⟨j2, mem_ball_self hε⟩ (hb1 x) ?_
    intro Q q1 q2 q3 Φ q4 q5
    refine ⟨Eventually.of_forall fun n => N62_1Fin.thin_sub q1 q2 (q4 n) n, ?_⟩
    have a1 := (j3 Q q1 q2 (fun y hy => (q3 hy).1) Φ q4 q5).2
    have a2 := N62_1Fin.bv_zero hgood q1 q2 q4 q5
    have a3 := N62_1Fin.mean_lim (u := b.mean) (v := b.value x) (I := J ∩ ball x ε)
      (fun t ht => by rw [← hcst t ht.2]; exact p3 t fun h => hball ht.2 h) q1 q2 q3 q4 q5
    have a4 := (a1.sub a2).sub a3
    simp only [sub_zero] at a4
    refine a4.congr fun n => ?_
    have hts := N62_1Fin.thin_sub q1 q2 (q4 n) n
    set φ := asTest hWin (thinTest (Φ n) n)
    have e1 : ∀ z, (φ : ℂ → ℝ) z = thinTest (Φ n) n z := N59_2Fin.asTest_thin hts
    have i1 := N27_1Fin.integrable_harm hbc φ φ.tsupport_subset
    have i2 := N27_1Fin.integrable_harm (A := H) (g := fun _ => b.value x) continuousOn_const φ φ.tsupport_subset
    have i3 := N27_1Fin.integrable_harm hwc φ φ.tsupport_subset
    have e2 : ∫ w, b.value x * φ w = b.value x * ∫ w, Φ n w := by
      rw [integral_const_mul]
      congr 1
      have h2 := N59_2Fin.integral_thin_mul (Φ n) n fun _ => 1
      simp only [one_mul] at h2
      rw [← h2]
      exact integral_congr_ae (ae_of_all _ e1)
    have e3 : ∫ w, (b.mean w - b.value x) * thinTest (Φ n) n w = (∫ w, b.mean w * φ w) - b.value x * ∫ w, Φ n w := by
      rw [← e2, ← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun w => by show _ * thinTest (Φ n) n w = _; rw [← e1]; ring)
    have e4 : regular hWin D φ = (∫ w, word G α χ T w * φ w) - ∫ w, b.mean w * φ w := by
      rw [reg_eq hDc, ← integral_sub i3 i1]
      exact integral_congr_ae (ae_of_all _ fun w => sub_mul _ _ _)
    have e5 : (coordField hWin G α χ g - regular hWin (word G α χ T)) φ = coordField hWin G α χ g φ - ∫ w, word G α χ T w * φ w := by
      show coordField hWin G α χ g φ - regular hWin (word G α χ T) φ = _
      rw [reg_eq hwc]
    rw [e3, e4, e5]; ring

/-- **The law of the field in a cell.** -/
theorem cell_law (hb : b.valid) (hU : (U : Set ℂ) ⊆ H) (hT : HarmonicDist T U) (hz : IsZBGFFProcess U (offProc U (hvalue T)) μ) {V : Set ℂ}
    (hV : IsComp (U : Set ℂ) V) (hG : IsConformalBijection G H V) (hα : Lift H G α) {R : Set ℂ} (hR : (U : Set ℂ) = H \ R) (hg : N43_5Fin.Grows R T)
    (hm : Measurable (coordField (U := hWin) hWin G α χ)) (hh : ∀ᵐ g ∂μ, Heights b (coordField hWin G α χ g)) :
    μ.map (coordField hWin G α χ) = b.law := by
  have h1 := cell_mean hb hU hT hz hV hG hα hR hg hm hh
  have p1 := (N25_6Fin.mean_spec hb).1
  have hbc : ContinuousOn b.mean (points hWin) := fun z hz => (p1 z hz).1.continuousAt.continuousWithinAt
  refine N9_5Fin.gff_eq N7_1F.hWin_adm (hbc.locallyIntegrableOn hWin.isOpen.measurableSet) ⟨inferInstance, hm, ?_⟩
  convert cell_proc (χ := χ) hU hT hz hV hG hα using 2 with φ
  funext g
  rw [N7_1F.integral_congr_H (fun z hz => (h1 z hz).symm) φ]

end IGBlueprint.Lib.N66_1Fin
