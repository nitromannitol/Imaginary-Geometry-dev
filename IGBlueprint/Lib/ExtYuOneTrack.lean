import IGBlueprint.Lib.ExtYuOneStrong
import IGBlueprint.Lib.ExtYuOneFlow
import IGBlueprint.Lib.N7_2FinMeas

/-!
# The marks of a word on the right shore as tracks of a pushed flow
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Sec2
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM)
open IGBlueprint.Lib.ExtZhan (LimP Alive X one_side)
open IGBlueprint.Lib.N7_2Fin (Shore Mk drR Fl gS Nrm)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

/-- A nonnegative solution of the pushed flow stays above the free one. -/
theorem free_le {β f W U Y0 W0 : ℝ → ℝ} {x : ℝ} (h0 : LimP 2 β Y0 W0) (hx : 0 ≤ x)
    (hf : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) (hfn : ∀ᵐ s, 0 < s → 0 ≤ f s)
    (hW : ∀ t, 0 ≤ t → W t = β t - ∫ s in (0 : ℝ)..t, f s) (hU : ∀ᵐ s, 0 < s → 0 < U s)
    (hi : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 1 / U s) volume 0 t)
    (he : ∀ t, 0 ≤ t → U t = x - W t + 2 * ∫ s in (0 : ℝ)..t, 1 / U s) {T : ℝ} (hT : 0 ≤ T) :
    Y0 T ≤ U T := by
  have hi1 := h0.int T hT
  have key := one_side (d := fun t => Y0 t - U t) (f := fun s => 2 * (1 / Y0 s) - 2 * (1 / U s) - f s)
    (g := fun _ => 0) (u := 0) (u0 := -x) (T := T) le_rfl (by linarith)
    (((hi1.const_mul 2).sub ((hi T hT).const_mul 2)).sub (hf T hT)) (by simp) (fun t ht => ?_) ?_
    T ⟨hT, le_rfl⟩
  · simp only [abs_zero, intervalIntegral.integral_zero, add_zero] at key
    linarith
  · rw [intervalIntegral.integral_sub (((h0.int t ht.1).const_mul 2).sub ((hi t ht.1).const_mul 2))
      (hf t ht.1), intervalIntegral.integral_sub ((h0.int t ht.1).const_mul 2)
      ((hi t ht.1).const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, he t ht.1, hW t ht.1, h0.eqU t ht.1]
    ring
  · filter_upwards [hfn, hU] with s h1 h2 hs hd
    have h3 := h2 hs.1
    have h4 := h1 hs.1
    have h5 : 1 / Y0 s ≤ 1 / U s := one_div_le_one_div_of_le h3 (by linarith)
    simp only [abs_zero]
    linarith

/-- The mark `j`, seen from the driver, in real time. -/
def vm (r : Marks) (a : Stage) (j : Fin (⟨[], r⟩ : Word).right.length) (t : ℝ) : ℝ :=
  a.toDrive.right ⟨[], r⟩ j t.toNNReal - a.W t.toNNReal

/-- The force at time `t`. -/
def frc (r : Marks) (a : Stage) (t : ℝ) : ℝ := ∑ j, (⟨[], r⟩ : Word).ρR j / vm r a j t

/-- **The marks are tracks, the driver is pushed by the force.** -/
theorem tracks {k : ℝ} {r : Marks} {a : Stage} {f : CPath} (h : Solves k ⟨[], r⟩ a f)
    (hc : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i)) (hl : a.life = ⊤)
    (hnn : ∀ t : ℝ, 0 < t → (∀ j, 0 < vm r a j t) → (Monotone fun j => vm r a j t) → 0 ≤ frc r a t)
    (hx : ∀ j, 0 ≤ (⟨[], r⟩ : Word).xR j)
    {Y0 W0 : ℝ → ℝ} (h0 : LimP 2 (drive k canonBM f) Y0 W0) :
    Pushed (drive k canonBM f) (frc r a) (drR a) ∧
      ∀ j, Tk (drR a) ((⟨[], r⟩ : Word).xR j) (vm r a j) ∧ ∀ t, 0 ≤ t → Y0 t ≤ vm r a j t := by
  have h' := h.isForcePath
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life := fun t => by rw [hl]; exact ENNReal.coe_lt_top
  have hup := h.isSLEPathUpTo le_rfl
  have hsub : ∀ j (s : ℝ), (a.W s.toNNReal - a.toDrive.right ⟨[], r⟩ j s.toNNReal)⁻¹ = -(1 / vm r a j s) :=
    fun j s => by rw [vm, one_div, ← inv_neg, neg_sub]
  have hi : ∀ j t, 0 ≤ t → IntervalIntegrable (fun s => 1 / vm r a j s) volume 0 t := fun j t ht => by
    have h1 := hup.integrable_gapR (hlt t.toNNReal) j
    rw [Real.coe_toNNReal t ht] at h1
    simp only [hsub] at h1
    have h2 := h1.neg
    refine h2.congr fun s _ => ?_
    simp
  have hiρ : ∀ j t, 0 ≤ t →
      IntervalIntegrable (fun s => (⟨[], r⟩ : Word).ρR j / vm r a j s) volume 0 t := fun j t ht => by
    simpa [div_eq_mul_inv] using (hi j t ht).const_mul ((⟨[], r⟩ : Word).ρR j)
  have hfi : ∀ t, 0 ≤ t → IntervalIntegrable (frc r a) volume 0 t := fun t ht => by
    have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := t) Finset.univ
      (f := fun j s => (⟨[], r⟩ : Word).ρR j / vm r a j s) fun j _ => hiρ j t ht
    refine this.congr fun s _ => ?_
    simp [frc]
  have hW : ∀ t, 0 ≤ t → drR a t = drive k canonBM f t - ∫ s in (0 : ℝ)..t, frc r a s := fun t ht => by
    have h1 := hup.w_eq (hlt t.toNNReal)
    rw [Real.coe_toNNReal t ht] at h1
    have e1 : (∑ i : Fin (⟨[], r⟩ : Word).left.length, ∫ s in (0 : ℝ)..t, (⟨[], r⟩ : Word).ρL i /
        (a.W s.toNNReal - a.toDrive.left ⟨[], r⟩ i s.toNNReal)) = 0 :=
      Finset.sum_eq_zero fun i _ => i.elim0
    have e2 : (∑ j, ∫ s in (0 : ℝ)..t, (⟨[], r⟩ : Word).ρR j /
        (a.W s.toNNReal - a.toDrive.right ⟨[], r⟩ j s.toNNReal)) = -∫ s in (0 : ℝ)..t, frc r a s := by
      unfold frc
      rw [intervalIntegral.integral_finsetSum fun j _ => hiρ j t ht, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      show _ / _ = -(_ / _)
      rw [div_eq_mul_inv, hsub]; ring
    rw [e1, e2] at h1
    show a.W t.toNNReal = _
    rw [h1]
    simp only [drive]; ring
  have he : ∀ j t, 0 ≤ t → vm r a j t = (⟨[], r⟩ : Word).xR j - drR a t +
      2 * ∫ s in (0 : ℝ)..t, 1 / vm r a j s := fun j t ht => by
    have h1 := hup.vR_eq (hlt t.toNNReal) j
    rw [Real.coe_toNNReal t ht] at h1
    show a.toDrive.right ⟨[], r⟩ j t.toNNReal - a.W t.toNNReal = _ - a.W t.toNNReal + _
    rw [h1, ← intervalIntegral.integral_const_mul]
    have : (∫ s in (0 : ℝ)..t, 2 / (a.toDrive.right ⟨[], r⟩ j s.toNNReal - a.W s.toNNReal)) =
        ∫ s in (0 : ℝ)..t, 2 * (1 / vm r a j s) :=
      intervalIntegral.integral_congr fun s _ => by simp only [vm]; ring
    rw [this]; ring
  have hnn0 : ∀ j t, 0 ≤ vm r a j t := fun j t => sub_nonneg.2 (hup.w_le_vR (hlt _) j)
  have hae : ∀ j, ∀ᵐ s : ℝ, 0 < s → 0 < vm r a j s := fun j => by
    have h1 := hup.volume_collisionR j
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) h1
    simp only [mem_ofPred_eq, Classical.not_imp] at hs
    refine ⟨hs.1.le, hlt _, ?_⟩
    have := hnn0 j s
    have h2 : vm r a j s = 0 := le_antisymm (not_lt.1 hs.2) this
    unfold vm at h2; linarith
  have hfn : ∀ᵐ s : ℝ, 0 < s → 0 ≤ frc r a s := by
    filter_upwards [ae_all_iff.2 hae] with s hs h1
    exact hnn s h1 (fun j => hs j h1) fun i j hij => sub_le_sub_right (hup.monotone_vR (hlt _) hij) _
  have hle : ∀ j t, 0 ≤ t → Y0 t ≤ vm r a j t := fun j t ht =>
    free_le h0 (hx j) hfi hfn hW (hae j) (hi j) (he j) ht
  have hpos : ∀ j t, 0 < t → 0 < vm r a j t := fun j t ht => (h0.pos t ht).trans_le (hle j t ht.le)
  refine ⟨⟨hfi, fun t ht => hnn t ht (fun j => hpos j t ht) fun i j hij =>
    sub_le_sub_right (hup.monotone_vR (hlt _) hij) _, hW⟩, fun j => ⟨⟨?_, ?_, hpos j, hi j, he j⟩, hle j⟩⟩
  · exact ((hV .right j).comp continuous_real_toNNReal).sub (hc.comp continuous_real_toNNReal)
  · rw [he j 0 le_rfl]
    show _ - a.W (0 : ℝ).toNNReal + _ = _
    simp [hup.w_zero]

/-! ### All points of the right ray -/

/-- The track of an arbitrary point. -/
def fx (a : Stage) (x t : ℝ) : ℝ := Fl a t.toNNReal x

theorem ray_pos {x : ℝ} (hx : 0 < x) : x ∈ Side.right.ray := by
  show 0 < Side.right.sign * x
  simpa [Side.sign, Side.select] using hx

theorem shore_alive {a : Stage} (h : Shore a .right) : Alive (drR a) :=
  ⟨h.cW, by show a.W (0 : ℝ).toNNReal = 0; simp [h.zero], fun x hx T hT => by
    obtain ⟨u, hu⟩ := h.alive (ray_pos hx) T.toNNReal
    rw [Real.coe_toNNReal T hT] at hu; exact ⟨u, hu⟩⟩

theorem tk_fx {a : Stage} (h : Shore a .right) {x : ℝ} (hx : 0 < x) : Tk (drR a) x (fx a x) := by
  have hA := shore_alive h
  have e : ∀ t, 0 ≤ t → fx a x t = X (drR a) x t := fun t ht => by
    show Fl a (t.toNNReal : ℝ) x = _
    rw [Real.coe_toNNReal t ht]; rfl
  have hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => 1 / X (drR a) x s) volume 0 t := fun t ht => by
    have := hA.contOn_div hx 1 1
    simp only [pow_one] at this
    exact ExtZhan.intervalIntegrable_of_Ici this le_rfl ht
  have hc : ∀ t, 0 ≤ t → EqOn (fun s => 1 / X (drR a) x s) (fun s => 1 / fx a x s) (uIcc 0 t) :=
    fun t ht s hs => by
      rw [uIcc_of_le ht] at hs
      simp only [e s hs.1]
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => (hint t ht).congr fun s hs => hc t ht (uIoc_subset_uIcc hs),
    fun t ht => ?_⟩
  · have h1 : Continuous fun t : ℝ => X (drR a) x (max t 0) :=
      (hA.contOn hx).comp_continuous (continuous_id.max continuous_const) fun t => mem_Ici.2 (le_max_right _ _)
    have h2 : fx a x = fun t : ℝ => X (drR a) x (max t 0) := funext fun t => by
      show Fl a (t.toNNReal : ℝ) x = _
      rw [Real.coe_toNNReal']; rfl
    rw [h2]; exact h1
  · rw [e 0 le_rfl, hA.X_zero hx]
  · rw [e t ht.le]; exact hA.X_pos hx ht.le
  · rw [e t ht, hA.X_eq hx ht, ← intervalIntegral.integral_congr (hc t ht),
      ← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun s _ => by show 2 / _ = 2 * (1 / _); ring

theorem mk_fx {a : Stage} (h : Shore a .right) {x : ℝ} (hx : 0 < x) :
    Mk a .right x fun t => fx a x t := by
  have e : ∀ t : ℝ≥0, fx a x t = Fl a t x := fun t => by rw [fx, Real.toNNReal_coe]
  refine ⟨.inl (ray_pos hx), fun _ t => e t, fun t => ?_, fun h0 => absurd h0 hx.ne',
    fun h0 => absurd h0 hx.ne'⟩
  rw [e]; exact (h.fl_pos (ray_pos hx) t).le

end IGBlueprint.Lib.ExtYuOne
