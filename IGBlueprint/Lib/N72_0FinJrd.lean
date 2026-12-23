import IGBlueprint.Lib.N72_0FinJrc
import IGBlueprint.Lib.N72_0FinRot
import IGBlueprint.Lib.N37_4FinLawPul
import IGBlueprint.Lib.N27_5FinHRTip

/-!
# Node 72.0, JoinStep: the reading at any start

`kap q C U`: the constant which, with the total weight, determines the local field. `read_at`: one function `g` reads the first piece of the driver for all words with
the given total weight and the given `kap`, after the start is turned to `0`; it sees the field only near the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Loj

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N40_2Rep (tw turnA ordered_tw killed_tw total_tw ρ_tw v_tw offset_tw gap_tw sum_tw)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)

variable {U U' : CircleWord} {x R q b C C' τ κ : ℝ} {δ : ℝ≥0} {r r' : Radial}

def kap (q C : ℝ) (U : CircleWord) : ℝ := C + (∑ i, U.ρ i * U.offset i) / (2 * √q)

theorem kap_tw (c : ℝ) (U : CircleWord) : kap q C (tw c U) = kap q C U := by
  unfold kap
  rw [sum_tw (fun i => (tw c U).ρ i * (tw c U).offset i) (fun i => U.ρ i * U.offset i) fun i => by rw [ρ_tw, offset_tw]]

/-- The local field depends only on the total weight and on `kap`. -/
theorem lc_same (h : Fit U x R) (h' : Fit U' x R) (ht : U.total = U'.total) (hk : kap q C U = kap q C' U') : lc U x R q b C = lc U' x R q b C' := by
  have ew : (op U x R).a.w = (op U' x R).a.w := h.zero.trans h'.zero.symm
  have ep : (op U x R).poleImage = (op U' x R).poleImage := by unfold Opening.poleImage; rw [ew]; rfl
  have ef : (op U x R).f = (op U' x R).f := by funext z; unfold Opening.f; rw [ep]; rfl
  have ev : (op U x R).pivot = (op U' x R).pivot := by unfold Opening.pivot; rw [ew, ep]
  have es : (op U x R).a.strength q = (op U' x R).a.strength q := by
    unfold CircleWord.strength; rw [show (op U x R).a.total = (op U' x R).a.total from ht]
  have el : (op U x R).lift = (op U' x R).lift := by unfold Opening.lift; rw [ew, ef]; rfl
  have ed : (op U x R).dlift = (op U' x R).dlift := by unfold Opening.dlift; rw [ew, ef]; rfl
  have ec : (op U x R).calibration q b C = (op U' x R).calibration q b C' := by
    rw [calibration_eq h.valid, calibration_eq h'.valid]
    unfold calC th0
    rw [ew, ev, es]
    have e1 : ∑ i, (op U x R).a.ρ i = ∑ i, (op U' x R).a.ρ i := ht
    have e2 : C + (Real.pi + (∑ i, (op U x R).a.ρ i * (op U x R).a.offset i) / 2) / √q =
        C' + (Real.pi + (∑ i, (op U' x R).a.ρ i * (op U' x R).a.offset i) / 2) / √q := by
      have h1 : C + (∑ i, U.ρ i * U.offset i) / (2 * √q) = C' + (∑ i, U'.ρ i * U'.offset i) / (2 * √q) := hk
      have h2 : ∀ s : ℝ, (Real.pi + s / 2) / √q = Real.pi / √q + s / (2 * √q) := fun s => by rw [add_div, div_div]
      rw [h2, h2]
      show C + (_ + (∑ i, U.ρ i * U.offset i) / _) = C' + (_ + (∑ i, U'.ρ i * U'.offset i) / _)
      linarith
    rw [e1, e2]
    rfl
  funext φ
  unfold lc Opening.localField Opening.correction
  rw [ef, el, ed, ec, es]
  rfl

/-- The field turned so that the start `w` goes to `0`. -/
def nrm (q τ : ℝ) (p : DiskField × ℝ) : DiskField := rot p.2 (p.2 * ((1 + τ / 2) / √q)) p.1

theorem meas_nrm (q τ : ℝ) : Measurable (nrm q τ) := by
  exact N29_2.measurable_pullAdd_chartFamily (Ω := ℝ) (U := dWin) (V := dWin) (fun c w => cis c * w) (fun c _ => c * ((1 + τ / 2) / √q))
    (fun c => (N36_2Fin.Rad.bij_turn c).1) (fun c => (N36_2Fin.Rad.bij_turn c).2.injOn) (fun c => (N36_2Fin.Rad.bij_turn c).2.mapsTo)
    (fun w _ => by unfold cis; fun_prop) (fun c => continuousOn_const) (fun w _ => by fun_prop)

/-- The part of the disk near the start `w`. -/
def nr (w ρ : ℝ) : Window := win (D ∩ ball (cis w) ρ)

theorem pts_nr (w ρ : ℝ) : points (nr w ρ) = D ∩ ball (cis w) ρ := ((isOpen_ball).inter isOpen_ball).interior_eq

theorem nr_le (w ρ : ℝ) : nr w ρ ≤ dWin := fun z hz => by
  have h : z ∈ points (nr w ρ) := hz
  rw [pts_nr] at h
  show z ∈ points dWin
  rw [N36_2Fin.Rad.points_dWin]; exact h.1

theorem nrm_near {w ρ : ℝ} {φ φ' : DiskField} (h : restrictField (nr w ρ) φ = restrictField (nr w ρ) φ') :
    restrictField (nr 0 ρ) (nrm q τ (φ, w)) = restrictField (nr 0 ρ) (nrm q τ (φ', w)) := by
  have hm : MapsTo (fun z => cis w * z) (points (nr 0 ρ)) (points (nr w ρ)) := fun z hz => by
    rw [pts_nr] at hz ⊢
    refine ⟨N20_1.mem_D_rotate w hz.1, ?_⟩
    have h1 := hz.2
    rw [mem_ball, dist_eq_norm] at h1 ⊢
    rw [show cis w * z - cis w = cis w * (z - cis 0) by rw [show cis 0 = 1 by simp [cis]]; ring, norm_mul, nc, one_mul]
    exact h1
  have key : ∀ φ : DiskField, restrictField (nr 0 ρ) (nrm q τ (φ, w)) = pullAdd (nr 0 ρ) (fun z => cis w * z) (fun _ => w * ((1 + τ / 2) / √q)) (restrictField (nr w ρ) φ) := fun φ => by
    have b := N36_2Fin.Rad.bij_turn w
    rw [← N37_4Fin.pull_restrict (b.1.mono (nr_le 0 ρ)) (b.2.injOn.mono (nr_le 0 ρ)) continuousOn_const (nr_le w ρ) hm]
    exact N27_5FinHR.restrict_pull (nr_le 0 ρ) b.1 b.2.injOn b.2.mapsTo continuousOn_const _
  rw [key, key, h]

theorem same_test {O : Window} (hO : O ≤ dWin) {φ φ' : DiskField} (h : restrictField O φ = restrictField O φ') (ψ : DiskTest) (hψ : tsupport ψ ⊆ points O) : φ ψ = φ' ψ := by
  obtain ⟨χ, hχ⟩ : ∃ χ : Test O, ∀ z, χ z = ψ z := ⟨⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩, fun _ => rfl⟩
  have e : ∀ φ : DiskField, φ ψ = restrictField O φ χ := fun φ => by
    rw [N2_3R.restrictField_apply hO]
    congr 1
    refine DFunLike.ext _ _ fun z => ?_
    rw [N2_3.coe_asTest χ (χ.tsupport_subset.trans hO)]; exact (hχ z).symm
  rw [e, e, h]

/-- The local field sees the field only near the start. -/
theorem lc_near (h : Fit U x R) (b C : ℝ) {φ φ' : DiskField} (hφ : restrictField (nr 0 (6 * R)) φ = restrictField (nr 0 (6 * R)) φ') :
    lc U x R q b C φ = lc U x R q b C φ' := by
  set o := op U x R with ho
  have him : o.z.im = 1 := op_im U x R
  have hz0 : 0 < o.z.im := by rw [him]; exact one_pos
  have hsub : o.f '' points (hCap (2 * R)) ⊆ points (nr 0 (6 * R)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_hCap.1 hz
    rw [pts_nr]
    refine ⟨f_mem_D hz0 h1, ?_⟩
    have hzn : o.z ≠ 0 := z_ne hz0
    have hs : star o.z ≠ 0 := star_ne_zero.2 hzn
    have h6 : (z - star o.z).im = z.im + 1 := by simp [him]
    have h5 : 1 ≤ ‖z - star o.z‖ := by
      have := (le_abs_self _).trans (Complex.abs_im_le_norm (z - star o.z))
      rw [h6] at this; linarith
    have hzc : z - star o.z ≠ 0 := norm_pos_iff.1 (by linarith)
    have e0 : o.f 0 = cis 0 := (f_zero hz0).trans (congrArg cis h.zero)
    have e1 : o.f z - o.f 0 = cis 0 * (z * (star o.z - o.z)) / (o.z * (z - star o.z)) := by
      have hw : o.a.w = 0 := h.zero
      rw [e0]
      unfold Opening.f Opening.poleImage
      rw [hw]
      field_simp
      ring
    rw [mem_ball, dist_eq_norm, ← e0, e1, norm_div, norm_mul, norm_mul, norm_mul, nc, one_mul]
    have h4 : ‖star o.z - o.z‖ = 2 := by
      have : star o.z - o.z = -(2 * Complex.I) := by
        apply Complex.ext
        · simp
        · simp [him]; norm_num
      rw [this, norm_neg, norm_mul, Complex.norm_I]; norm_num
    rw [h4]
    refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (norm_op_z U x R) h5)).trans_lt ?_
    linarith [h.pos]
  refine N25_2Pin.fld_ext fun ψ => ?_
  have e : ∀ φ : DiskField, lc U x R q b C φ ψ = φ (pushD hz0 (asTest hWin ψ)) + ∫ z, cH (geo_of_valid h.valid) q b C z * asTest hWin ψ z := fun φ => by
    have h1 : lc U x R q b C φ = restrictField (hCap (2 * R)) (XF (geo_of_valid h.valid) q b C φ) := localField_eq h.valid q b C φ
    rw [h1, N2_3R.restrictField_apply (hCap_le _), XF_apply]
  rw [e, e, same_test (nr_le 0 _) hφ _ ?_]
  refine (tsupport_pushD hz0 _).trans ((image_mono ?_).trans hsub)
  rw [N2_3.coe_asTest ψ (ψ.tsupport_subset.trans (hCap_le _))]
  exact ψ.tsupport_subset

/-- **One function reads the first piece of the driver, at any start.** -/
theorem read_at (hq : 0 < q) (hx : x ∈ Icc (0 : ℝ) 1) (hδ : (δ : ℝ) < R ^ 2 / 256) (b τ κ : ℝ) :
    ∃ g : DiskField → (ℚ≥0 → ℝ), Measurable g ∧
      (∀ φ φ' w, restrictField (nr w (6 * R)) φ = restrictField (nr w (6 * R)) φ' → g (nrm q τ (φ, w)) = g (nrm q τ (φ', w))) ∧
      ∀ (U : CircleWord) (C : ℝ), Fit (tw (-U.w) U) x R → U.total = τ → kap q C U = κ →
        ∀ᵐ y ∂diskK q b C U, g (nrm q τ (y.2, U.w)) = Pc δ (R / 8) y.1 := by
  by_cases hex : ∃ (V : CircleWord) (C : ℝ), Fit V x R ∧ V.total = τ ∧ kap q C V = κ
  · obtain ⟨V, C₀, hV, hτ, hκ⟩ := hex
    obtain ⟨g, hg, hr⟩ := read_piece hq hx hδ b
    have hl : Measurable (lc V x R q b C₀) := meas_loc hV.valid b C₀
    refine ⟨fun φ => g (lc V x R q b C₀ φ), hg.comp hl, fun φ φ' w h => congrArg g (lc_near hV b C₀ (nrm_near h)), fun U C hU ht hk => ?_⟩
    have ho : U.ordered := ordered_tw.1 hU.legal.1
    have hnk : ¬U.killed := fun h => N24_2Fin.not_killed_of_legal hU.legal (killed_tw.2 h)
    have h1 := hr _ C hU
    rw [lc_same hU hV ((total_tw).trans (ht.trans hτ.symm)) ((kap_tw _ _).trans (hk.trans hκ.symm)), Vis.ker_tw hq ho hnk] at h1
    have hm : Measurable fun y : DiskPair => (turnA U.data.length (-U.w) y.1, rot (- -U.w) (-(-U.w * (1 + U.total / 2) / √q)) y.2) :=
      ((N40_2Rep.measurable_turnA _ _).comp measurable_fst).prodMk ((N36_2Fin.Rad.meas_rot _ _).comp measurable_snd)
    filter_upwards [ae_of_ae_map hm.aemeasurable h1] with y hy
    have e1 : nrm q τ (y.2, U.w) = rot (- -U.w) (-(-U.w * (1 + U.total / 2) / √q)) y.2 := by
      unfold nrm
      rw [ht, neg_neg, show -(-U.w * (1 + τ / 2) / √q) = U.w * ((1 + τ / 2) / √q) by ring]
    have e2 : Pc δ (R / 8) (turnA U.data.length (-U.w) y.1) = Pc δ (R / 8) y.1 := by
      have e3 : ∀ s, (turnA U.data.length (-U.w) y.1).W s - (turnA U.data.length (-U.w) y.1).W 0 = y.1.W s - y.1.W 0 := fun s =>
        add_sub_add_right_eq_sub (y.1.W s) (y.1.W 0) (-U.w)
      have e4 : turnA U.data.length (-U.w) y.1 ∈ OscS δ (R / 8) ↔ y.1 ∈ OscS δ (R / 8) := by unfold OscS; simp only [mem_ofPred_eq, e3]
      funext u; unfold Pc; simp only [e3]
      by_cases h : y.1 ∈ OscS δ (R / 8)
      · rw [ite_eq_left h, ite_eq_left (e4.2 h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (e4.1 h'))]
    show g (lc V x R q b C₀ (nrm q τ (y.2, U.w))) = _
    rw [e1, ← e2]; exact hy
  · exact ⟨fun _ _ => 0, measurable_const, fun _ _ _ _ => rfl, fun U C hU ht hk =>
      absurd ⟨_, C, hU, (total_tw).trans ht, (kap_tw _ _).trans hk⟩ hex⟩

end IGBlueprint.Lib.N72_0Fin.Loj
