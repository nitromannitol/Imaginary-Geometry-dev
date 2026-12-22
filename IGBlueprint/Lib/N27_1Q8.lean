import IGBlueprint.Lib.N27_1FinTail
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N7_3FinAff
import IGBlueprint.Lib.N27_1Q3

/-!
# Node 27.1, piece Q8: local readings at scales shrinking to a boundary point

`scaled_tsum`: for the half-plane field with constant mean, a local reading of positive mean seen in the charts
`u ↦ im (w n) u + re (w n)`, `w n` tending to a real point, has infinite sum almost surely. The windows read
leave every compact subset of the half-plane, so the zero-one law `N27_1Fin.ae_tsum_eq_top` applies; the law of
the field is invariant under the charts (`law_scale`), so all readings have the same mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q8

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (affPull aff_law)
open IGBlueprint.Lib.N27_1Q3 (flat flat_valid flat_field)

theorem loc_const (c : ℝ) : LocallyIntegrableOn (fun _ : ℂ => c) (points hWin) :=
  continuousOn_const.locallyIntegrableOn hWin.isOpen.measurableSet

/-- The half-plane field with constant mean. -/
theorem gff_const (c : ℝ) : GFF (gffLaw hWin fun _ => c) id fun _ => c :=
  N25_2.gff_gffLaw N37_3.hWin_adm (loc_const c)

/-- **Affine invariance of the half-plane field with constant mean.** -/
theorem law_scale (c : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (gffLaw hWin fun _ => c).map (affPull a b) = gffLaw hWin fun _ => c := by
  set v := (flat c).word 1 0 0 with hv
  have hf : v.field 1 = gffLaw hWin fun _ => c := flat_field one_pos c
  have hh : ∀ y ∉ v.marks, v.heights 1 y = c := fun y hy => by
    rw [N5_2Fin.word_heights one_pos (flat_valid c) 0 0 hy, zero_mul, add_zero,
      (N5_2Fin.lim_eq_of_notMem (flat_valid c) (by simp [flat])).2]
    rfl
  have hp : IsProbabilityMeasure (v.field 1) := N7_1F.isProb_word 1 v
  have hinj : InjOn (fun y : ℝ => a * y + b) ((fun y : ℝ => a * y + b) ⁻¹' v.marks) :=
    fun y _ z _ h => mul_left_cancel₀ ha.ne' (add_right_cancel h)
  have h := aff_law (k := 1) (v := v) (b := b) (N5_3.marks_finite v) (N7_1F.gff_word 1 v)
    ⟨_, N37_3.mean_spec 1 v⟩ ha ⟨v.marks ∪ (fun y : ℝ => a * y + b) ⁻¹' v.marks,
      (N5_3.marks_finite v).union ((N5_3.marks_finite v).preimage hinj), fun y hy => by
        rw [hh y fun h => hy (Or.inl h), hh (a * y + b) fun h => hy (Or.inr h)]⟩
  rw [hf] at h
  exact h

/-- The pullback by a chart is measurable. -/
theorem meas_pull {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) :
    Measurable (pullAdd V f b : Fld U → Fld V) := by
  obtain ⟨P, -, hP, -⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

/-! ### The charts -/

/-- The chart `u ↦ im w · u + re w`. -/
def psi (w : ℂ) (u : ℂ) : ℂ := (w.im : ℂ) * u + (w.re : ℂ)

theorem psi_im (w u : ℂ) : (psi w u).im = w.im * u.im := by simp [psi]

theorem psi_diff (w : ℂ) (S : Set ℂ) : DifferentiableOn ℂ (psi w) S := by unfold psi; fun_prop

theorem psi_inj {w : ℂ} (hw : w ∈ H) (S : Set ℂ) : InjOn (psi w) S := fun _ _ _ _ h =>
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (show 0 < w.im from hw).ne') (add_right_cancel h)

theorem psi_maps {w : ℂ} (hw : w ∈ H) : MapsTo (psi w) H H := fun u hu => by
  show 0 < (psi w u).im
  rw [psi_im]; exact mul_pos hw hu

/-- The window read by the chart. -/
def seen (A : Window) (w : ℂ) (hw : w ∈ H) : Window :=
  ⟨psi w '' points A, SmallGammaGeodesics.CC.isOpen_image_conf A.isOpen (psi_diff w _) (psi_inj hw _)⟩

variable {A : Window} (hA : A ≤ hWin) {w : ℂ} (hw : w ∈ H)
include hA hw

theorem seen_le : seen A w hw ≤ hWin := by
  rintro _ ⟨u, hu, rfl⟩
  exact psi_maps hw (hA hu)

omit hA hw in
theorem coord_eq (h : HField) : coordField A (psi w) (fun _ => 0) 0 h = pullAdd A (psi w) (fun _ => 0) h :=
  N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) h

/-- The reading depends on the field in the window seen only. -/
theorem read_seen (h : HField) : pullAdd A (psi w) (fun _ => 0) (restrictField (seen A w hw) h) =
    coordField A (psi w) (fun _ => 0) 0 h := by
  rw [← N14_1.coordField_restrict_ambient (seen_le hA hw) 0 (psi_diff w _) (psi_inj hw _)
    (mapsTo_image _ _) continuousOn_const h]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) _

/-- The reading is the restriction of the rescaled field. -/
theorem read_scale (h : HField) :
    coordField A (psi w) (fun _ => 0) 0 h = restrictField A (affPull w.im w.re h) := by
  rw [coord_eq]
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := A) (f := psi w) (g := fun z => z)
    (a := fun _ => 0) (b := fun _ => 0) (psi_diff w _) (psi_inj hw _) (psi_maps hw) continuousOn_const
    differentiableOn_id (fun _ _ _ _ h => h) hA continuousOn_const h
  rw [N37_3.pullAdd_id hA _ (fun _ => rfl)] at h1
  refine Eq.trans ?_ h1.symm
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) h

/-- All readings have the same mean. -/
theorem mean_read (c : ℝ) {G : Fld A → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ h, G (coordField A (psi w) (fun _ => 0) 0 h) ∂gffLaw hWin (fun _ => c) =
      ∫⁻ h, G (restrictField A h) ∂gffLaw hWin fun _ => c := by
  have hm : Measurable (affPull w.im w.re) :=
    meas_pull (U := hWin) (V := hWin) (psi_diff w _) (psi_inj hw _) (psi_maps hw) continuousOn_const
  simp only [read_scale hA hw]
  conv_rhs => rw [← law_scale c (show 0 < w.im from hw) w.re]
  exact (lintegral_map (hG.comp (N2_3R.measurable_restrictField hA)) hm).symm

omit hA hw in
/-- **Readings at scales shrinking to a boundary point.** -/
theorem scaled_tsum {c : ℝ} {A : Window} (hA : A ≤ hWin) (hAb : Bornology.IsBounded (points A)) {G : Fld A → ℝ≥0∞}
    (hG : Measurable G) (hG1 : ∀ k, G k ≤ 1)
    (hpos : ∫⁻ h, G (restrictField A h) ∂gffLaw hWin (fun _ => c) ≠ 0) {w : ℕ → ℂ} (hw : ∀ n, w n ∈ H) {x : ℝ}
    (hwx : Tendsto w atTop (𝓝 (x : ℂ))) :
    ∀ᵐ h ∂gffLaw hWin (fun _ => c),
      ∑' n, G (coordField A (fun u => ((w n).im : ℂ) * u + ((w n).re : ℂ)) (fun _ => 0) 0 h) = ⊤ := by
  have key := N27_1Fin.ae_tsum_eq_top (U := hWin) (m := fun _ => c) N37_3.hWin_adm ⟨Complex.I, by
      show 0 < Complex.I.im
      simp⟩ (loc_const c) (gff_const c) (O := fun n => seen A (w n) (hw n)) (fun n => seen_le hA (hw n)) ?_
    (g := fun n k => G (pullAdd A (psi (w n)) (fun _ => 0) k)) (fun n => hG.comp
      (meas_pull (psi_diff _ _) (psi_inj (hw n) _) (mapsTo_image _ _) continuousOn_const))
    (fun n k => hG1 _) hpos fun n => ?_
  · filter_upwards [key] with h hh
    simp only [read_seen hA (hw _)] at hh
    exact hh
  · intro K hK hKH
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hAb
    obtain ⟨ε, hε, hεK⟩ : ∃ ε > 0, ∀ z ∈ K, ε ≤ z.im := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
        exact ⟨z.im, hKH hz, fun y hy => hmin hy⟩
    have h1 : Tendsto (fun n => (w n).im * (|R| + 1)) atTop (𝓝 0) := by
      have := ((Complex.continuous_im.tendsto _).comp hwx).mul_const (|R| + 1)
      simpa using this
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn => Set.disjoint_left.2 ?_⟩
    rintro _ hzK ⟨u, hu, rfl⟩
    have h2 := hεK _ hzK
    rw [psi_im] at h2
    have h3 : u.im ≤ |R| + 1 := by
      linarith [Complex.abs_im_le_norm u, le_abs_self u.im, hR u hu, le_abs_self R]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 < (w n).im from hw n).le
    linarith [hN n hn]
  · simp only [read_seen hA (hw n)]
    exact (mean_read hA (hw n) c hG).ge

end IGBlueprint.Lib.N27_1Q8
