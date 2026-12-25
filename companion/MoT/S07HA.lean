import IGBlueprint.Lib.N20_1T

/-!
# S07H, file A: the reverse radial flow (deterministic)

`fl u s z` is the solution of `∂_s g = -g 𝒫(g e^{-iu_s})`, `g_0 = z`. With `x = g e^{-iu}` and `E(x,y) = 2/((1-x)(1-y)) - 1` one integral
`lq u s z z' = -∫₀ˢ E(x_r(z), x_r(z')) dr` gives all logarithms: `g_s(z) - g_s(z') = (z - z') exp (lq u s z z')`, `g_s'(z) = exp (lq u s z z)`,
`g_s(z) = z exp (lq u s z 0)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped NNReal Real

namespace MoT.S07H

/-- The reverse flow with the driver `u`. -/
def fl (u : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ := radialInv (fun q : ℝ≥0 => u (s - q)) s.toNNReal z

/-- The ratio `x = g/U`. -/
def xr (u : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ := fl u s z * cis (-u s)

def EE (x y : ℂ) : ℂ := 2 / ((1 - x) * (1 - y)) - 1

def lq (u : ℝ → ℝ) (s : ℝ) (z z' : ℂ) : ℂ := -∫ r in (0 : ℝ)..s, EE (xr u r z) (xr u r z')

theorem mem_D {z : ℂ} : z ∈ D ↔ ‖z‖ < 1 := mem_ball_zero_iff

variable {u : ℝ → ℝ}

theorem solOn_exists (hu : Continuous u) {z : ℂ} (hz : z ∈ D) {L : ℝ} (hL : 0 ≤ L) :
    ∃ Y : ℝ → ℂ, Y 0 = z ∧ (∀ s ∈ Icc 0 L, fl u s z = Y s ∧ Y s ∈ D ∧ ‖Y s‖ ≤ ‖z‖ ∧
      HasDerivWithinAt Y (-(Y s * radQ (Y s * cis (-u s)))) (Icc 0 L) s) := by
  let W : Angle := fun q => u (L - q)
  have hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 ((L.toNNReal : ℝ≥0) : ℝ)) := by
    have : Continuous fun r : ℝ => u (L - (r.toNNReal : ℝ)) := by fun_prop
    exact this.continuousOn
  obtain ⟨y, hyT, hy⟩ := backward_exists hW hz
  rw [Real.coe_toNNReal _ hL] at hyT hy
  refine ⟨fun s => y (L - s), by simpa using hyT, fun s hs => ?_⟩
  have hmem : L - s ∈ Icc 0 L := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd := solOn_rev hy s hs
  refine ⟨?_, (hy _ hmem).1, ?_, ?_⟩
  · -- the same trajectory, started at the time `s`
    have hWs : ContinuousOn (fun r : ℝ => (fun q : ℝ≥0 => u (s - q)) r.toNNReal) (Icc 0 ((s.toNNReal : ℝ≥0) : ℝ)) := by
      have : Continuous fun r : ℝ => u (s - (r.toNNReal : ℝ)) := by fun_prop
      exact this.continuousOn
    have hsol : SolOn (fun q : ℝ≥0 => u (s - q)) 0 ((s.toNNReal : ℝ≥0) : ℝ) fun q => y (L - s + q) := by
      rw [Real.coe_toNNReal _ hs.1]
      intro r hr
      have hm : MapsTo (fun q : ℝ => L - s + q) (Icc 0 s) (Icc 0 L) :=
        fun q hq => ⟨by linarith [hq.1, hs.2], by linarith [hq.2]⟩
      refine ⟨(hy _ (hm hr)).1, ?_⟩
      have h1 : HasDerivWithinAt (fun q : ℝ => L - s + q) 1 (Icc 0 s) r := ((hasDerivAt_id r).const_add _).hasDerivWithinAt
      have h2 := ((hy _ (hm hr)).2).scomp r h1 hm
      refine h2.congr_deriv ?_
      simp only [one_smul, radField, W]
      rw [Real.coe_toNNReal _ (hm hr).1, Real.coe_toNNReal _ hr.1]
      congr 5; ring
    have := radialInv_eq_of_solOn hWs hz hsol (by rw [Real.coe_toNNReal _ hs.1]; simpa using hyT)
    simpa [fl] using this
  · have := SolOn.norm_mono hy hmem ⟨hL, le_rfl⟩ hmem.2
    simp only at this ⊢
    rwa [hyT] at this
  · refine hd.congr_deriv ?_
    simp only [revField, radField, W]
    rw [Real.coe_toNNReal _ hmem.1, sub_sub_cancel]

theorem fl_zero (hu : Continuous u) {z : ℂ} (hz : z ∈ D) : fl u 0 z = z := by
  obtain ⟨Y, h0, h⟩ := solOn_exists hu hz le_rfl
  rw [(h 0 ⟨le_rfl, le_rfl⟩).1, h0]

theorem fl_neg (hu : Continuous u) {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : s ≤ 0) : fl u s z = z := by
  have h := fl_zero (u := fun r => u (s + r)) (by fun_prop) hz
  unfold fl at h ⊢
  rw [Real.toNNReal_zero] at h
  rw [Real.toNNReal_of_nonpos hs, ← h]
  congr 1
  funext q; congr 1; ring

theorem fl_mem (hu : Continuous u) {z : ℂ} (hz : z ∈ D) (s : ℝ) : fl u s z ∈ D ∧ ‖fl u s z‖ ≤ ‖z‖ := by
  rcases le_total s 0 with hs | hs
  · rw [fl_neg hu hz hs]; exact ⟨hz, le_rfl⟩
  · obtain ⟨Y, -, h⟩ := solOn_exists hu hz hs
    obtain ⟨h1, h2, h3, -⟩ := h s ⟨hs, le_rfl⟩
    rw [h1]; exact ⟨h2, h3⟩

theorem fl_deriv (hu : Continuous u) {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun s => fl u s z) (-(fl u s z * radQ (xr u s z))) (Ici 0) s := by
  obtain ⟨Y, -, h⟩ := solOn_exists hu hz (by linarith : 0 ≤ s + 1)
  have hm : s ∈ Icc 0 (s + 1) := ⟨hs, by linarith⟩
  have h1 : HasDerivWithinAt (fun s => fl u s z) (-(fl u s z * radQ (xr u s z))) (Icc 0 (s + 1)) s := by
    unfold xr
    rw [(h s hm).1]
    exact (h s hm).2.2.2.congr (fun r hr => (h r hr).1) (h s hm).1
  refine h1.mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Iio (s + 1), isOpen_Iio, by simp, fun y hy => ⟨hy.2, le_of_lt hy.1⟩⟩

theorem continuous_fl (hu : Continuous u) {z : ℂ} (hz : z ∈ D) : Continuous fun s => fl u s z := by
  have h1 : ContinuousOn (fun s => fl u s z) (Ici 0) := fun s hs => (fl_deriv hu hz hs).continuousWithinAt
  have h2 : ContinuousOn (fun s => fl u s z) (Iic 0) :=
    continuousOn_const.congr fun s hs => fl_neg hu hz hs
  exact continuousOn_univ.1 ((h2.union_of_isClosed h1 isClosed_Iic isClosed_Ici).mono fun s _ => le_total s 0)

theorem norm_xr (u : ℝ → ℝ) (s : ℝ) (z : ℂ) : ‖xr u s z‖ = ‖fl u s z‖ := by rw [xr, norm_mul, norm_cis, mul_one]

theorem norm_xr_le (hu : Continuous u) {z : ℂ} (hz : z ∈ D) (s : ℝ) : ‖xr u s z‖ ≤ ‖z‖ := norm_xr u s z ▸ (fl_mem hu hz s).2

theorem continuous_xr (hu : Continuous u) {z : ℂ} (hz : z ∈ D) : Continuous fun s => xr u s z :=
  (continuous_fl hu hz).mul (by unfold cis; fun_prop)

theorem one_sub_bound {x : ℂ} {ρ : ℝ} (hx : ‖x‖ ≤ ρ) : 1 - ρ ≤ ‖1 - x‖ := by
  have := norm_sub_norm_le (1 : ℂ) x
  rw [norm_one] at this; linarith

theorem one_sub_ne {x : ℂ} (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  have := one_sub_bound (le_refl ‖x‖)
  exact norm_pos_iff.1 (by linarith)

theorem norm_EE_le {x y : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) : ‖EE x y‖ ≤ 2 / ((1 - ρ) * (1 - ρ)) + 1 := by
  have h0 : 0 < 1 - ρ := by linarith
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div, norm_mul, Complex.norm_two]
  gcongr <;> exact one_sub_bound ‹_›

theorem continuousAt_EE {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ContinuousAt (fun p : ℂ × ℂ => EE p.1 p.2) (x, y) := by
  unfold EE
  refine (continuousAt_const.div (by fun_prop) ?_).sub continuousAt_const
  exact mul_ne_zero (one_sub_ne hx) (one_sub_ne hy)

theorem continuous_EE_path (hu : Continuous u) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) :
    Continuous fun r => EE (xr u r z) (xr u r z') := continuous_iff_continuousAt.2 fun r => by
  have h := continuousAt_EE ((norm_xr_le hu hz r).trans_lt (mem_D.1 hz)) ((norm_xr_le hu hz' r).trans_lt (mem_D.1 hz'))
  exact h.comp (f := fun r => (xr u r z, xr u r z')) ((continuous_xr hu hz).prodMk (continuous_xr hu hz')).continuousAt

theorem lq_deriv (hu : Continuous u) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (s : ℝ) :
    HasDerivAt (fun s => lq u s z z') (-EE (xr u s z) (xr u s z')) s :=
  ((continuous_EE_path hu hz hz').integral_hasStrictDerivAt 0 s).hasDerivAt.neg

theorem lq_zero (u : ℝ → ℝ) (z z' : ℂ) : lq u 0 z z' = 0 := by simp [lq]

theorem lq_symm (u : ℝ → ℝ) (s : ℝ) (z z' : ℂ) : lq u s z z' = lq u s z' z := by
  unfold lq EE; simp only [mul_comm]

theorem norm_lq_le (hu : Continuous u) {z z' : ℂ} {ρ : ℝ} (hρ : ρ < 1) (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) (s : ℝ) :
    ‖lq u s z z'‖ ≤ (2 / ((1 - ρ) * (1 - ρ)) + 1) * |s| := by
  unfold lq
  rw [norm_neg]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ =>
    norm_EE_le hρ ((norm_xr_le hu (mem_D.2 (hz.trans_lt hρ)) r).trans hz) ((norm_xr_le hu (mem_D.2 (hz'.trans_lt hρ)) r).trans hz')).trans ?_
  rw [sub_zero]

theorem field_sub {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : a * radQ a - b * radQ b = (a - b) * EE a b := by
  have h1 := one_sub_ne ha
  have h2 := one_sub_ne hb
  unfold radQ EE
  field_simp
  ring

/-- **The difference of two solutions.** -/
theorem fl_sub (hu : Continuous u) {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) {s : ℝ} (hs : 0 ≤ s) :
    fl u s z - fl u s z' = (z - z') * Complex.exp (lq u s z z') := by
  let f (r : ℝ) : ℂ := (fl u r z - fl u r z') * Complex.exp (-lq u r z z')
  have hf : ∀ r, 0 ≤ r → HasDerivWithinAt f 0 (Ici 0) r := fun r hr => by
    have h1 := ((fl_deriv hu hz hr).sub (fl_deriv hu hz' hr)).mul ((lq_deriv hu hz hz' r).neg.cexp.hasDerivWithinAt (s := Ici 0))
    refine h1.congr_deriv ?_
    have hc : cis (u r) * cis (-u r) = 1 := by simp only [cis]; rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
    have e (z : ℂ) : fl u r z = xr u r z * cis (u r) := by rw [xr, mul_assoc, mul_comm (cis _), hc, mul_one]
    have h2 := field_sub ((norm_xr_le hu hz r).trans_lt (mem_D.1 hz)) ((norm_xr_le hu hz' r).trans_lt (mem_D.1 hz'))
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [e z, e z']
    linear_combination (-(cis (u r)) * Complex.exp (-lq u r z z')) * h2
  have h2 := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := s) (fun r hr => ((hf r hr.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun r hr => (hf r hr.1).mono (Ici_subset_Ici.2 hr.1)) s ⟨hs, le_rfl⟩
  simp only [f, lq_zero, neg_zero, Complex.exp_zero, mul_one, fl_zero hu hz, fl_zero hu hz'] at h2
  rw [← h2, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem fl_center (hu : Continuous u) (s : ℝ) : fl u s 0 = 0 :=
  norm_le_zero_iff.1 ((fl_mem hu (mem_D.2 (by simp)) s).2.trans (by simp))

theorem fl_eq (hu : Continuous u) {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : 0 ≤ s) : fl u s z = z * Complex.exp (lq u s z 0) := by
  have := fl_sub hu hz (mem_D.2 (by simp : ‖(0 : ℂ)‖ < 1)) hs
  rwa [fl_center hu, sub_zero, sub_zero] at this

theorem EE_zero {x : ℂ} (hx : ‖x‖ < 1) : EE x 0 = radQ x := by
  have := one_sub_ne hx
  unfold EE radQ; field_simp; ring

theorem re_lq_nonpos (hu : Continuous u) {z : ℂ} (hz : z ∈ D) {s : ℝ} (hs : 0 ≤ s) : (lq u s z 0).re ≤ 0 := by
  have h0 : ∀ r, xr u r 0 = 0 := fun r => by rw [xr, fl_center hu, zero_mul]
  have hi := (continuous_EE_path hu hz (mem_D.2 (by simp : ‖(0 : ℂ)‖ < 1))).intervalIntegrable (μ := volume) 0 s
  have e : (lq u s z 0).re = -∫ r in (0 : ℝ)..s, (EE (xr u r z) (xr u r 0)).re := by
    rw [lq, Complex.neg_re]
    congr 1
    exact (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  rw [e, neg_nonpos]
  refine intervalIntegral.integral_nonneg hs fun r _ => ?_
  rw [h0, EE_zero ((norm_xr_le hu hz r).trans_lt (mem_D.1 hz))]
  exact re_radQ_nonneg ((norm_xr_le hu hz r).trans_lt (mem_D.1 hz))

end MoT.S07H
