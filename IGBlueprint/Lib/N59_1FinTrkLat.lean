import IGBlueprint.Lib.N59_1FinTrkRst
import IGBlueprint.Lib.N62_8FinBkEx

/-!
# Node 59.1, Step 1: the charts of a stage and of its later stages

`zip_chart`: the chart of a regular stage. `zip_comp`, `arg_comp`: the chart at a later time through the later stage. `later_bank`: on the
right bank of the last excursion the field has the height `λ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N27_4Fin (Plate FarTame zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (Reads later)
open QuantumZipper (Hbar fwdMapInv fwdMap fwdHull)
open QuantumZipper.RS (shiftDrive)

variable {X b : Stage} {v v' : Word} {T u : ℝ≥0} {k : ℝ} {g : HField}

/-- The chart of a stage. -/
theorem zip_chart (hX : Reg v X) (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ X.life) :
    Chart 0 (X.zipChart T) (X.segment T) (zipMap X T) (zipArg X T) (X.η '' Icc 0 T) where
  geo := hX.geo h0 hT
  eq z hz := by
    rw [N27_4Fin.pt_zip (hX.geo h0 hT) hz, N42_1Fin.translate_zero]; rfl
  plate := N27_4Fin.zip_plate hX h0 hT
  tame := N27_4Fin.zip_tame hX h0 hT
  same z := by rw [Complex.ofReal_zero, sub_zero, N27_4Fin.trace_eta hX h0]

theorem zip_zero (hX : Reg v X) (h0 : 0 < T) (hT : (T : ℝ≥0∞) ≤ X.life) : zipMap X T 0 = X.η T := by
  unfold zipMap
  rw [(hX.geo h0 hT).tip, N40_1Fin.seg_finish hX]; rfl

theorem later_tip (R : Rst X b T) (s : ℝ≥0) : zipMap X T (b.η s) = X.η (T + s) := by
  unfold zipMap
  rw [N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift]; rfl

theorem le_of_later (R : Rst X b T) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ b.life) : ((T + s : ℝ≥0) : ℝ≥0∞) ≤ X.life := by
  rw [R.life] at hs
  rw [ENNReal.coe_add]
  exact (add_le_add_right hs _).trans (add_tsub_cancel_of_le R.lt.le).le

theorem later_le (R : Rst X b T) {s : ℝ≥0} (hs : ((T + s : ℝ≥0) : ℝ≥0∞) ≤ X.life) : (s : ℝ≥0∞) ≤ b.life := by
  rw [R.life]
  rw [ENNReal.coe_add, add_comm] at hs
  exact ENNReal.le_sub_of_add_le_right ENNReal.coe_ne_top hs

/-- The points of the strand after `T` are off the points until `T`. -/
theorem off_past (hX : Reg v X) {s : ℝ≥0} (h0 : 0 < s) (hs : ((T + s : ℝ≥0) : ℝ≥0∞) ≤ X.life) : X.η (T + s) ∉ X.η '' Icc 0 T := by
  rintro ⟨r, hr, he⟩
  have h1 : r < T + s := hr.2.trans_lt (lt_add_of_pos_right _ h0)
  exact h1.ne (hX.inj ((ENNReal.coe_le_coe.2 h1.le).trans hs) hs he)

/-- A real point of the later path is a real point of the path. -/
theorem later_up (hX : Reg v X) (R : Rst X b T) {s : ℝ≥0} (h0 : 0 < s) (hs : ((T + s : ℝ≥0) : ℝ≥0∞) ≤ X.life)
    (hup : 0 < (X.η (T + s)).im) : 0 < (b.η s).im := by
  have h1 := R.gb.2.1 s (later_le R hs)
  refine lt_of_le_of_ne h1 fun h2 => ?_
  have hS := (zip_chart hX R.pos R.lt.le).slit
  have h3 : zipMap X T (((b.η s).re : ℝ) : ℂ) = X.η (T + s) := by rw [← real_of h2.symm]; exact later_tip R s
  have h4 := (hS.free_real (x := (b.η s).re) (by rw [h3]; exact off_past hX h0 hs)).2.1
  rw [h3] at h4
  exact hup.ne' h4

theorem eqOn_bar {f h : ℂ → ℂ} (hf : ContinuousOn f Hbar) (hh : ContinuousOn h Hbar) (he : ∀ z ∈ QuantumZipper.H, f z = h z) :
    ∀ z ∈ Hbar, f z = h z :=
  Set.EqOn.of_subset_closure (s := QuantumZipper.H) (t := Hbar) he hf hh (fun z hz => show (0 : ℝ) ≤ z.im from le_of_lt (show 0 < z.im from hz)) (by rw [N27_4Fin.closure_upper])

variable (hX : Reg v X) (R : Rst X (later X v T) T) (hb : Reg v' (later X v T)) (h0 : 0 < u) (hu : (u : ℝ≥0∞) ≤ (later X v T).life)
include hX R hb h0 hu

omit h0 in
theorem comp_aux : ∀ z ∈ QuantumZipper.H, zipMap X (T + u) z = zipMap X T (zipMap (later X v T) u z) ∧
    zipArg X (T + u) z = zipArg X T (zipMap (later X v T) u z) + zipArg (later X v T) u z := by
  intro z hz
  have hW : Continuous X.toDrive.realDriver := N27_4Fin.drv_cont hX
  have hW0 := N27_4Fin.drv_zero hX
  have hV : Continuous (later X v T).toDrive.realDriver := N62_8Fin.later_drv hX
  have hV0 : (later X v T).toDrive.realDriver 0 = 0 := N27_4Fin.drv_zero hb
  have hq := T.coe_nonneg
  have hu' := u.coe_nonneg
  have hTu := le_of_later R hu
  have e1 : (later X v T).unzip u = fwdMapInv (shiftDrive X.toDrive.realDriver T) u :=
    InteractingSLE.fwdMapInv_eq_of_eqOn hu' (lt_add_one (u : ℝ)) fun r hr => N62_8Fin.later_shift hr.1
  have e2 : QuantumZipper.logDerivFwd (later X v T).toDrive.realDriver u =
      QuantumZipper.logDerivFwd (fun r => X.toDrive.realDriver (T + r) - X.toDrive.realDriver T) u :=
    QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hu' fun r hr => N62_8Fin.later_shift hr.1
  have mb : (later X v T).unzip u z ∈ QuantumZipper.H := QuantumZipper.RS.fwdMapInv_mem_H hV hV0 hu' hz
  have e3 : X.unzip T ((later X v T).unzip u z) = X.unzip (T + u) z := by
    rw [e1]; exact (QuantumZipper.RS.fwdMapInv_add_shift hW hW0 hq hu' hz).symm
  have k1 : zipMap (later X v T) u z = (later X v T).unzip u z := N27_4Fin.zip_eq hb hu hz
  rw [k1, N27_4Fin.zip_eq hX hTu hz, N27_4Fin.zip_eq hX R.lt.le mb]
  refine ⟨e3.symm, ?_⟩
  have h1 : X.unzip (T + u) z ∈ QuantumZipper.H \ fwdHull X.toDrive.realDriver (T + u) :=
    QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 (add_nonneg hq hu') hz
  have h2 := InteractingSLE.Sec5.Markov.logDerivFwd_add hW hq hu' h1
  have h3 : fwdMap X.toDrive.realDriver T (X.unzip (T + u) z) = (later X v T).unzip u z := by
    rw [← e3]; exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hq mb
  rw [h3] at h2
  show -(QuantumZipper.logDerivFwd X.toDrive.realDriver ((T + u : ℝ≥0) : ℝ) (X.unzip (T + u) z)).im =
    -(QuantumZipper.logDerivFwd X.toDrive.realDriver T (X.unzip T ((later X v T).unzip u z))).im +
      -(QuantumZipper.logDerivFwd (later X v T).toDrive.realDriver u ((later X v T).unzip u z)).im
  rw [e3, NNReal.coe_add, h2, e2, Complex.add_im]; ring

/-- **The chart at a later time.** -/
theorem zip_comp : ∀ z ∈ Hbar, zipMap X (T + u) z = zipMap X T (zipMap (later X v T) u z) := by
  have h1 := N27_4Fin.zip_plate hb h0 hu
  exact eqOn_bar (N27_4Fin.zip_plate hX (R.pos.trans_le le_self_add) (le_of_later R hu)).cont
    ((N27_4Fin.zip_plate hX R.pos R.lt.le).cont.comp h1.cont h1.maps) fun z hz => (comp_aux hX R hb hu z hz).1

/-- **The height on the right bank of the last excursion.** -/
theorem later_bank (hw : v'.ordered) (hvv : v' = X.reword v T) (hup : ∀ s ∈ Ioc 0 u, 0 < (X.η (T + s)).im)
    (hR : Reads k (X.reword v (T + u)) (X.active k g (T + u))) {s : ℝ≥0} (hs : s ∈ Ioo 0 u) {x : ℝ} (hx : 0 < x)
    (he : zipMap X (T + u) x = X.η (T + s)) : ∃ J : Set ℝ, IsOpen J ∧ x ∈ J ∧ boundaryValue (X.active k g (T + u)) J (lam k) := by
  have hle : ∀ {s : ℝ≥0}, s ≤ u → ((T + s : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun h => le_of_later R ((ENNReal.coe_le_coe.2 h).trans hu)
  have hup' : ∀ s ∈ Ioc 0 u, 0 < ((later X v T).η s).im := fun s hs => later_up hX R hs.1 (hle hs.2) (hup s hs)
  obtain ⟨B₁, B₂, hS⟩ := N62_8Fin.stage_slit hb h0 hu hup'
  obtain ⟨c, τ, hB⟩ := hS.exists_bank .right
  subst hvv
  have h1 := N62_8Fin.bank_reading (k := k) (g := X.active k g T) hw hb h0 hu hS
    (by rw [N62_8Fin.later_reword, N62_8Fin.later_active hX]; exact hR) hB
  have h2 : coordField hWin (zipMap (later X v T) u) (zipArg (later X v T) u) (chi k) (X.active k g T) = X.active k g (T + u) := by
    rw [← N62_8Fin.later_active hX]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => N27_4Fin.zip_eq hb hu hz) fun z _ => ?_
    simp only [zipArg]; ring
  rw [h2] at h1
  have hu0 : (0 : ℝ) < u := h0
  -- the point over the excursion
  have h3 : zipMap (later X v T) u x = (later X v T).η s := by
    have h4 := zip_comp hX R hb h0 hu x (real_mem x)
    rw [he, ← later_tip R s] at h4
    refine ((zip_chart hX R.pos R.lt.le).slit.single (show (later X v T).η s ∈ Hbar from (hup' s ⟨hs.1, hs.2.le⟩).le)
      ((N27_4Fin.zip_plate hb h0 hu).maps (real_mem x)) h4 ?_).symm
    rw [later_tip R s]; exact off_past hX hs.1 (hle hs.2.le)
  have h5 : N62_8Fin.arcOf (later X v T) u ((s : ℝ) / u) = (later X v T).η s := by
    unfold N62_8Fin.arcOf
    rw [mul_div_cancel₀ _ hu0.ne', Real.toNNReal_coe]
  obtain ⟨z, hz, h6, -⟩ := hS.over_bank hB (s := (s : ℝ) / u) ⟨div_pos hs.1 hu0, (div_lt_one hu0).2 hs.2⟩ (p := (x : ℂ))
    (Complex.ofReal_im x) (by simpa [Side.sign] using hx) (h3.trans h5.symm)
  have h7 : x = z := by simpa [Side.sign] using h6
  refine ⟨_, ?_, ?_, by simpa [Side.sign] using h1⟩
  · have h8 : IsOpen {x : ℝ | Side.right.sign * x ∈ Ioo 0 c} := isOpen_Ioo.preimage (by fun_prop)
    simpa [Side.sign] using h8
  · simpa [Side.sign, h7] using hz

end IGBlueprint.Lib.N59_1Fin
