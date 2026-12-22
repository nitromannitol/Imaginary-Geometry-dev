import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N28_4FinFld

/-!
# Node 43.3: the mirrored field on any window

For windows with `σ V = W`, `fl` carries a field `h` on `V` to `-h ∘ σ` on `W`. It commutes with restrictions, with the move to a
seed (the height changes its sign) and with the period, hence acts on the quotient (`flq`). The whole-plane law is kept.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal Real Distributions

namespace IGBlueprint.Lib.N43_3Fin.Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin LQGMetric
open IGBlueprint.Lib.N28_2Fin (bk bk_apply moveField_apply around_maps mass_bk)

variable {V W V' W' : Window} {r : ℝ}

/-- `W` is the mirror image of `V`. -/
def Mw (V W : Window) : Prop := ∀ z, sigma z ∈ points W ↔ z ∈ points V

theorem mw_top : Mw ⊤ ⊤ := fun _ => Iff.rfl

theorem mw_H : Mw hWin hWin := sigma_mem

theorem mw_around (h : Mw V W) (z : ℂ) : Mw (around V z) (around W (sigma z)) := fun w => by
  rw [N25_1Fin.mem_around, N25_1Fin.mem_around, ← map_add]; exact h _

theorem mw_symm (h : Mw V W) : Mw W V := fun z => by rw [← h, sigma_sigma]

/-- A mirrored test. -/
def tmf (h : Mw V W) (φ : Test W) : Test V where
  toFun := φ ∘ sigma
  contDiff' := φ.contDiff.comp sigma.toContinuousLinearMap.contDiff
  hasCompactSupport' := by
    change IsCompact (tsupport (φ ∘ sigma.toHomeomorph))
    rw [tsupport_comp_eq_preimage φ sigma.toHomeomorph]
    exact sigma.toHomeomorph.isCompact_preimage.2 φ.hasCompactSupport
  tsupport_subset' := by
    rw [show tsupport (φ ∘ sigma) = sigma ⁻¹' tsupport φ from tsupport_comp_eq_preimage φ sigma.toHomeomorph]
    exact fun z hz => (h z).1 (φ.tsupport_subset hz)

def tm (h : Mw V W) : Test W →L[ℝ] Test V :=
  TestFunction.mkCLM ℝ (tmf h) (fun _ _ => by ext; rfl) (fun _ _ => by ext; rfl) (fun K hK => by
    have hK' : (N28_3.linearPreimageCompact sigma K : Set ℂ) ⊆ points V := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' : w ∈ points W := hK hw
      exact (h (sigma.symm w)).1 (by simpa only [sigma.apply_symm_apply] using hw')
    have e : tmf h ∘ TestFunction.ofSupportedIn hK = TestFunction.ofSupportedIn hK' ∘ N28_3.linearCompK sigma K := by
      funext φ
      ext z
      rfl
    rw [e]
    exact (TestFunction.continuous_ofSupportedIn hK').comp (N28_3.continuous_linearCompK sigma K))

theorem tm_apply (h : Mw V W) (φ : Test W) (z : ℂ) : tm h φ z = φ (sigma z) := rfl

theorem int_sig (f : ℂ → ℝ) : ∫ z, f (sigma z) = ∫ z, f z := mp_sigma.integral_comp emb_sigma f

theorem mass_tm (h : Mw V W) (φ : Test W) : mass (tm h φ) = mass φ := int_sig φ

/-- The mirrored field. -/
def fl (h : Mw V W) (T : Fld V) : Fld W := -(T.comp (tm h))

theorem fl_apply (h : Mw V W) (T : Fld V) (φ : Test W) : fl h T φ = -T (tm h φ) := rfl

theorem fl_flip (T : HField) : fl mw_H T = flip T :=
  N25_2.fld_ext fun φ => (flip_apply T φ).symm

theorem fl_fl (h : Mw V W) (T : Fld V) : fl (mw_symm h) (fl h T) = T :=
  N25_2.fld_ext fun φ => by
    rw [fl_apply, fl_apply, neg_neg]
    congr 1
    ext z
    rw [tm_apply, tm_apply, sigma_sigma]

theorem fl_shift (h : Mw V W) (T : Fld V) (c : ℝ) : fl h (shift T c) = shift (fl h T) (-c) :=
  N25_2.fld_ext fun φ => by
    rw [fl_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply, fl_apply, mass_tm]; ring

theorem measurable_fl (h : Mw V W) : Measurable (fl h) :=
  N25_2.measurable_fld_iff.2 fun φ => by
    simp only [fl_apply]
    exact (N25_2.measurable_eval _).neg

theorem fl_restrict (h : Mw V W) (h' : Mw V' W') (hV : V' ≤ V) (hW : W' ≤ W) (T : Fld V) :
    restrictField W' (fl h T) = fl h' (restrictField V' T) :=
  N25_2.fld_ext fun φ => by
    rw [N25_2.restrictField_eq hW, InteractingSLE.GFF.restrictDist_apply, fl_apply, fl_apply, N25_2.restrictField_eq hV,
      InteractingSLE.GFF.restrictDist_apply]
    congr 2
    ext z
    rw [tm_apply, InteractingSLE.GFF.coe_testIncl hW, InteractingSLE.GFF.coe_testIncl hV, tm_apply]

theorem fl_move (h : Mw V W) (z : ℂ) (c : ℝ) (T : Fld V) :
    moveField (around W (sigma z)) (sigma z) (-c) (fl h T) = fl (mw_around h z) (moveField (around V z) z c T) :=
  N25_2.fld_ext fun φ => by
    rw [moveField_apply around_maps, fl_apply, fl_apply, moveField_apply around_maps, mass_tm]
    have e : tm h (bk (sigma z) around_maps φ) = bk z around_maps (tm (mw_around h z) φ) := by
      ext w
      rw [tm_apply, bk_apply, bk_apply, tm_apply, map_sub sigma]
    rw [e]; ring

/-! ### On the quotient -/

def flq (h : Mw V W) (r : ℝ) : ModField V r → ModField W r :=
  Quot.map (fl h) fun a b ⟨j, hj⟩ => ⟨-j, by rw [hj, fl_shift]; push_cast; ring_nf⟩

theorem flq_red (h : Mw V W) (T : Fld V) : flq h r (reduceField r T) = reduceField r (fl h T) := rfl

theorem measurable_flq (h : Mw V W) : Measurable (flq h r) := fun B hB => by
  show MeasurableSet (reduceField r ⁻¹' (flq h r ⁻¹' B))
  exact measurable_fl h (show MeasurableSet (reduceField r ⁻¹' B) from hB)

theorem flq_flq (h : Mw V W) (x : ModField V r) : flq (mw_symm h) r (flq h r x) = x := by
  induction x using Quot.ind with
  | mk T => exact congrArg (reduceField r) (fl_fl h T)

theorem part_red (hr : 0 < r) (T : PlaneField) (V : Window) : (reduceField r T).part V = reduceField r (restrictField V T) := by
  have h1 : ∃ m : ℤ, (reduceField r T).rep = shift T (m * r) := ⟨_, by rw [N21_2.rep_reduce hr, N21_2.canon]⟩
  obtain ⟨m, hm⟩ := h1
  show reduceField r (restrictField V (reduceField r T).rep) = _
  rw [hm, N25_2.restrictField_shift, N28_4Fin.reduce_shift_int]

theorem flq_part (hr : 0 < r) (h : Mw V W) (x : WPField r) : (flq mw_top r x).part W = flq h r (x.part V) := by
  induction x using Quot.ind with
  | mk T =>
    show (reduceField r (fl mw_top T)).part W = flq h r ((reduceField r T).part V)
    rw [part_red hr, part_red hr, flq_red, fl_restrict mw_top h le_top le_top]

theorem cis_star (x : ℝ) : cis (-x) = star (cis x) := N20_2.cis_neg_eq_conj x

theorem flq_char (hr : 0 < r) {φ : PlaneTest} (hφ : resonant r φ) (x : WPField r) :
    (flq mw_top r x).character φ = star (x.character (tm mw_top φ)) := by
  have hφ' : resonant r (tm mw_top φ) := by simpa only [resonant, mass_tm] using hφ
  induction x using Quot.ind with
  | mk T =>
    show (reduceField r (fl mw_top T)).character φ = star ((reduceField r T).character (tm mw_top φ))
    rw [N21_2.character_reduce hr hφ, N21_2.character_reduce hr hφ', fl_apply, cis_star]

/-- The character of the mirrored field is a character of the field. -/
theorem flq_char' (hr : 0 < r) {φ : PlaneTest} (hφ : resonant r φ) (x : WPField r) :
    resonant r (-tm mw_top φ) ∧ (flq mw_top r x).character φ = x.character (-tm mw_top φ) := by
  have hm : mass (-tm mw_top φ) = -mass φ := by
    rw [← mass_tm mw_top φ]; exact integral_neg _
  have hφ' : resonant r (-tm mw_top φ) := by
    obtain ⟨n, hn⟩ := hφ
    exact ⟨-n, by rw [hm, mul_neg, hn]; push_cast; ring⟩
  refine ⟨hφ', ?_⟩
  induction x using Quot.ind with
  | mk T =>
    show (reduceField r (fl mw_top T)).character φ = (reduceField r T).character (-tm mw_top φ)
    rw [N21_2.character_reduce hr hφ, N21_2.character_reduce hr hφ', fl_apply, map_neg]

theorem sig_dist (z w : ℂ) : ‖sigma z - sigma w‖ = ‖z - w‖ := by
  rw [← map_sub, sigma_apply, norm_neg, norm_star]

theorem planeCov_tm (φ : PlaneTest) : planeCov (tm mw_top φ) (tm mw_top φ) = planeCov φ φ := by
  unfold planeCov
  rw [← int_sig fun z => ∫ w, -Real.log ‖z - w‖ * φ z * φ w]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show (∫ w, -Real.log ‖z - w‖ * φ (sigma z) * φ (sigma w)) = _
  simp only [← sig_dist z]
  exact int_sig fun w => -Real.log ‖sigma z - w‖ * φ (sigma z) * φ w

theorem star_gauss (m v : ℝ) : star (charGaussian m v) = charGaussian (-m) v := by
  unfold charGaussian
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_neg]
  ring

theorem isWP_flq (hr : 0 < r) {μ : Measure (WPField r)} (hμ : IsWPField μ) : IsWPField (μ.map (flq mw_top r)) := by
  have := hμ.1
  have hm : Measurable (flq (r := r) mw_top) := measurable_flq _
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ.1, fun φ hφ => ?_⟩
  have hφ' : resonant r (tm mw_top φ) := by simpa only [resonant, mass_tm] using hφ
  rw [integral_map hm.aemeasurable (N21_2.measurable_character hr hφ).aestronglyMeasurable]
  simp_rw [flq_char hr hφ]
  have h1 : ∫ x, star (x.character (tm mw_top φ)) ∂μ = star (∫ x, x.character (tm mw_top φ) ∂μ) := integral_conj
  rw [h1, hμ.2 _ hφ', mass_tm, planeCov_tm]
  split
  · rw [star_gauss, neg_zero]
  · exact star_zero _

end IGBlueprint.Lib.N43_3Fin.Mir
