import MoT.S03F4M

/-!
# F4, part N: `(h, u)_∇` for the free field on `ℂ`, `ℍ`, `𝔻` and every `u` of finite energy
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2
open QuantumZipper.CA (cayleyInv)

/-- The Cayley map `z ↦ (z - i)/(z + i)` of `ℍ` onto `𝔻`. -/
abbrev cay : ℂ → ℂ := QuantumZipper.CA.cayley

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {K : ℂ → ℂ → ℝ}

theorem cg_of_free (hK : Ker U K) {h : Ω → Fld U} (hh : IsFree U K P h) : CG (neutral U) P h :=
  have H := isFree_iff_gau.1 hh
  ⟨H.prob, H.meas, fun _ hφ => ⟨_, (H.law hK hφ).2⟩⟩

/-! ## Plane and half-plane -/

theorem dir_plane {h : Ω → Fld ⊤} (hh : IsFree ⊤ kerC P h) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : FinE (freeDir ⊤) ⊤ u G) :
    ∃ X, IsDir (neutral ⊤) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE ⊤ G := by
  have H := cg_of_free (ker_kerC ⊤) hh
  have hN := nice_lip ⊤ ⊤
  exact dir_free H up_top (fun v hv => dir_lip_whole base_plane H
    (fun φ hφ => (isFree_iff_gau.1 hh).sq (ker_kerC ⊤) hφ)
    (FinE.of_mem hv (hN.cont v hv) (hN.grad v hv))) hu

theorem dir_upper {h : Ω → Fld hWin} (hh : IsFree hWin kerH P h) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : FinE (freeDir hWin) hWin u G) :
    ∃ X, IsDir (neutral hWin) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE hWin G := by
  have H := cg_of_free (ker_kerH hWin) hh
  have hN := nice_lip ⊤ hWin
  have hs : MapsTo star (points (⊤ : Window)) (points (⊤ : Window)) := fun _ _ => trivial
  have hV : points hWin = points (⊤ : Window) ∩ {z | 0 < z.im} := by
    ext z; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  refine dir_free H up_half (fun v hv => dir_lip_half base_plane hs hV
    ⟨Complex.I, show 0 < Complex.I.im by simp⟩ le_rfl (fun φ hφ => ?_) H (fun φ hφ => ?_)
    (FinE.of_mem hv (hN.cont v hv) (hN.grad v hv))) hu
  · show ∫ z, evenTest ⊤ φ z = 0
    rw [integral_evenTest hs le_top, show ∫ z, φ z = 0 from hφ]; ring
  · rw [(isFree_iff_gau.1 hh).sq (ker_kerH hWin) hφ, form_apply, even_pair hs le_top (ker_kerC ⊤)
      fun z w => by unfold kerC; rw [norm_star_sub]]
    exact congrArg (fun k => pair k φ φ) (funext fun z => funext fun w => kerH_eq z w)

/-! ## The disk -/

theorem cay_ne {z : ℂ} (hz : z ∈ points hWin) : z + Complex.I ≠ 0 :=
  QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt (show 0 < z.im from hz))

theorem disk_ne {w : ℂ} (hw : w ∈ points dWin) : w ≠ 1 := by
  rintro rfl
  exact absurd (mem_disk.1 hw) (by simp)

theorem conf_cay : Conf cay hWin dWin := by
  refine ⟨fun z hz => (QuantumZipper.CA.differentiableAt_cayley (cay_ne hz)).differentiableWithinAt,
    fun z hz w hw e => ?_, fun z hz => ?_⟩
  · have e : QuantumZipper.CA.cayley z = QuantumZipper.CA.cayley w := e
    rw [← QuantumZipper.CA.cayleyInv_cayley (cay_ne hz), e, QuantumZipper.CA.cayleyInv_cayley (cay_ne hw)]
  · rw [mem_disk]
    exact mem_ball_zero_iff.1 (QuantumZipper.CA.cayley_mem_ball hz)

theorem conf_inv : Conf cayleyInv dWin hWin := by
  refine ⟨fun z hz => (QuantumZipper.CA.differentiableAt_cayleyInv (disk_ne hz)).differentiableWithinAt,
    fun z hz w hw e => ?_, fun z hz => ?_⟩
  · rw [← QuantumZipper.CA.cayley_cayleyInv (disk_ne hz), e, QuantumZipper.CA.cayley_cayleyInv (disk_ne hw)]
  · exact QuantumZipper.CA.cayleyInv_mem_H (mem_ball_zero_iff.2 (mem_disk.1 hz))

theorem cay_form (z : ℂ) : cay z = 1 * ((z - Complex.I) / (z - star Complex.I)) := by
  simp [QuantumZipper.CA.cayley]

theorem cay_image : cay '' points hWin = points dWin := by
  refine subset_antisymm conf_cay.maps.image_subset fun w hw => ?_
  exact ⟨cayleyInv w, conf_inv.maps hw, QuantumZipper.CA.cayley_cayleyInv (disk_ne hw)⟩

/-- The push of `φ'` under the Cayley map is `φ` if `φ'` is the push of `φ` under the inverse. -/
theorem push_back {φ : Test dWin} {φ' : Test hWin} (h : Lib.N21_2Fin.IsPush cayleyInv dWin φ φ') :
    Lib.N21_2Fin.IsPush cay hWin φ' φ := by
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · rw [cay_image] at hy
    exact image_eq_zero_of_notMem_tsupport fun h => hy (φ.tsupport_subset h)
  · have hw := conf_cay.maps hz
    have h1 := h.val _ hw
    have e := QuantumZipper.CA.cayleyInv_cayley (cay_ne hz)
    rw [e] at h1
    have h2 : deriv cayleyInv (cay z) * deriv cay z = 1 := by
      have d1 := (QuantumZipper.CA.differentiableAt_cayleyInv (disk_ne hw)).hasDerivAt
      have d2 := (QuantumZipper.CA.differentiableAt_cayley (cay_ne hz)).hasDerivAt
      have d3 := (d1.comp z d2)
      have d4 : HasDerivAt (cayleyInv ∘ cay) 1 z := by
        refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
        filter_upwards [hWin.isOpen.mem_nhds hz] with y hy
        exact QuantumZipper.CA.cayleyInv_cayley (cay_ne hy)
      exact d3.unique d4
    rw [← h1, mul_assoc, ← mul_pow, ← norm_mul, h2]; simp

theorem free_cay {v : ℂ → ℝ} (hv : v ∈ freeDir dWin) :
    (v ∘ cay) ∈ freeDir hWin ∧ gradE hWin (gradient (v ∘ cay)) = gradE dWin (gradient v) := by
  have hl : ∫⁻ w in points dWin, ENNReal.ofReal (‖gradient v w‖ ^ 2) =
      ∫⁻ z in points hWin, ENNReal.ofReal (‖gradient (v ∘ cay) z‖ ^ 2) := by
    have h1 := QuantumZipper.lintegral_comp_holo hWin.isOpen conf_cay.diff conf_cay.inj
      (fun z hz => conf_cay.deriv_ne hz) (measurableSet_points hWin) subset_rfl
      fun w => ENNReal.ofReal (‖gradient v w‖ ^ 2)
    have h0 : cay '' (hWin : Set ℂ) = points dWin := cay_image
    rw [show cay '' points hWin = points dWin from cay_image] at h1
    rw [h1]
    refine setLIntegral_congr_fun (measurableSet_points hWin) fun z hz => ?_
    show ENNReal.ofReal (‖deriv cay z‖ ^ 2) * ENNReal.ofReal (‖gradient v (cay z)‖ ^ 2) =
      ENNReal.ofReal (‖gradient (v ∘ cay) z‖ ^ 2)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), norm_gradient, norm_gradient,
      QuantumZipper.K3.norm_fderiv_sq_comp_holo (QuantumZipper.CA.differentiableAt_cayley (cay_ne hz))
        (free_diff hv.1 (conf_cay.maps hz))]
  have hsq : ∀ (W : Window) (G : ℂ → ℂ), Measurable G → ∫ z in points W, ‖G z‖ ^ 2 =
      (∫⁻ z in points W, ENNReal.ofReal (‖G z‖ ^ 2)).toReal := fun W G hG =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      (hG.norm.pow_const 2).aestronglyMeasurable
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine hv.1.comp ?_ conf_cay.maps
    exact ((conf_cay.diff.contDiffOn hWin.isOpen (n := 1)).restrict_scalars ℝ)
  · rw [← memLp_norm_iff (measurable_gradient _).aestronglyMeasurable,
      memLp_two_iff_integrable_sq (measurable_gradient _).norm.aestronglyMeasurable]
    have h2 := (memLp_two_iff_integrable_sq (measurable_gradient v).norm.aestronglyMeasurable).1
      ((memLp_norm_iff (measurable_gradient v).aestronglyMeasurable).2 hv.2)
    refine ⟨((measurable_gradient _).norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _), ← hl]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).1 h2.2
  · unfold gradE
    rw [hsq _ _ (measurable_gradient _), hsq _ _ (measurable_gradient _), hl]

theorem dir_disk {h : Ω → Fld dWin} (hh : IsFree dWin kerD P h) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : FinE (freeDir dWin) dWin u G) :
    ∃ X, IsDir (neutral dWin) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE dWin G := by
  have H := cg_of_free ker_kerD hh
  refine dir_of_finE H (nice_free dWin) (fun v hv => ?_) hu
  have hh' : IsFree hWin kerH P fun ω => comp hWin cay (h ω) := by
    have := free_disk_half_aux (a := Complex.I) (c := 1) (by simp) (by simp) hh
    rw [show (fun z : ℂ => (1 : ℂ) * ((z - Complex.I) / (z - star Complex.I))) = cay from
      (funext cay_form).symm] at this
    exact this
  obtain ⟨hw, hE⟩ := free_cay hv
  have hN := nice_free hWin
  obtain ⟨X, hX, hXE⟩ := dir_upper hh' (FinE.of_mem hw (hN.cont _ hw) (hN.grad _ hw))
  have hc := conf_cay
  have key : ∀ {φ' : Test hWin} {φ : Test dWin}, Lib.N21_2Fin.IsPush cay hWin φ' φ →
      ∀ ω, comp hWin cay (h ω) φ' = h ω φ := by
    intro φ' φ hp ω
    unfold comp
    rw [hp.apply hc.diff hc.inj hc.maps continuousOn_const]
    simp
  have hmass : ∀ {φ' : Test hWin} {φ : Test dWin}, Lib.N21_2Fin.IsPush cay hWin φ' φ →
      ∫ y, φ y = ∫ z, φ' z := by
    intro φ' φ hp
    simpa using hp.integral hc.diff hc.inj hc.maps fun _ => 1
  refine ⟨X, ⟨hX.meas, ?_, fun φ hφ => ?_⟩, hXE.trans hE⟩
  · obtain ⟨φ', h1, h2⟩ := hX.lim
    choose φ hp _ using fun n => Lib.N21_2Fin.exists_push (U := dWin) hc.diff hc.inj hc.maps (φ' n)
    refine ⟨φ, fun n => (hmass (hp n)).trans (h1 n), h2.congr fun n => ?_⟩
    simp only [key (hp n)]
  · obtain ⟨φ', hp', -⟩ := Lib.N21_2Fin.exists_push (U := hWin) conf_inv.diff conf_inv.inj
      conf_inv.maps φ
    have hp := push_back hp'
    have h1 := hX.cov φ' ((hmass hp).symm.trans hφ)
    simp only [key hp] at h1
    rw [h1, hp.integral hc.diff hc.inj hc.maps v]
    rfl

/-! ## The three models -/

theorem dir_model (hM : Model U K) {h : Ω → Fld U} (hh : IsFree U K P h) {u : ℂ → ℝ} {G : ℂ → ℂ}
    (hu : FinE (freeDir U) U u G) :
    ∃ X, IsDir (neutral U) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G := by
  cases hM
  · exact dir_plane hh hu
  · exact dir_upper hh hu
  · exact dir_disk hh hu

theorem shift_free_aux (hM : Model U K) {h : Ω → Fld U} (hh : IsFree U K P h) {u : ℂ → ℝ}
    {G : ℂ → ℂ} (hu : FinE (freeDir U) U u G) :
    ∃ X : Ω → ℝ, IsDir (neutral U) P h u X ∧ ∫ ω, X ω ^ 2 ∂P = gradE U G ∧
      (tilt P X (gradE U G)).map (fun ω => modConst (h ω)) =
        P.map (fun ω => modConst (h ω + regular U u)) ∧
      Equi (P.map fun ω => modConst (h ω + regular U u)) (P.map fun ω => modConst (h ω)) := by
  obtain ⟨X, hX, hE⟩ := dir_model hM hh hu
  have H := cg_of_free hM.ker hh
  have h1 := law_read H hX
  rw [hE] at h1
  have e : (fun ω => modConst (h ω + regular U u)) =
      fun ω (φ : neutral U) => h ω φ.1 + ∫ z, u z * φ.1 z := by
    funext ω φ
    show h ω φ.1 + regular U u φ.1 = _
    rw [regular_eval hu.loc]
  have h2 : (tilt P X (gradE U G)).map (fun ω => modConst (h ω)) =
      P.map (fun ω => modConst (h ω + regular U u)) := by rw [e]; exact h1
  refine ⟨X, hX, hE, h2, equi_of_tilt hX.meas ?_ h2⟩
  have hmc : Measurable (modConst : Fld U → neutral U → ℝ) :=
    measurable_pi_iff.2 fun φ => measurable_eval φ.1
  exact hmc.comp_aemeasurable H.meas

theorem dens_lim_free_aux (hM : Model U K) {h : Ω → Fld U} (hh : IsFree U K P h) {u : ℕ → ℂ → ℝ}
    {G : ℕ → ℂ → ℂ} {u₀ : ℂ → ℝ} {G₀ : ℂ → ℂ} (hu : ∀ n, FinE (freeDir U) U (u n) (G n))
    (hu₀ : FinE (freeDir U) U u₀ G₀)
    (hl : Tendsto (fun n => gradE U fun z => G n z - G₀ z) atTop (𝓝 0))
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hX : ∀ n, IsDir (neutral U) P h (u n) (X n))
    (hX₀ : IsDir (neutral U) P h u₀ X₀) :
    Tendsto (fun n => eLpNorm (fun ω => dens (X n) (gradE U (G n)) ω - dens X₀ (gradE U G₀) ω) 2 P)
      atTop (𝓝 0) :=
  dens_lim_gen (cg_of_free hM.ker hh) (nice_free U) (fun hu => dir_model hM hh hu) hu hu₀ hl hX hX₀

end MoT.S03F4
