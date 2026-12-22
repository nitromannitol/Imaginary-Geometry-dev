import IGBlueprint.Lib.N4_1PartsDefs
import IGBlueprint.Lib.N4_1VelocityFamily
import IGBlueprint.Lib.N4_1FlowReflection
import IGBlueprint.Lib.N4_1ImageJet

/-!
# Node 4.1, the law of the image: the chart along one path, in real coordinates

`end_facts`: the uncentred flow of an unreached real point is real, continuous and satisfies the
flow equation.

`chart_local`: near a time `t₀`, the maps `f t` of an `ImageChart` are holomorphic on one open
set, with jointly continuous derivatives and velocity, and the velocity is their time derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

theorem end_facts {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ} (_hx : x ≠ 0)
    {S : ℝ≥0} (h : a.toDrive.exposed x S) :
    (∀ t ≤ S, flow a t x = ((flow a t x).re : ℂ)) ∧ (flow a 0 x).re = x ∧
    ContinuousOn (fun u : ℝ => (flow a u.toNNReal x).re) (Icc 0 S) ∧
    (∀ t ∈ Icc (0 : ℝ) S, (flow a t.toNNReal x).re =
      x + ∫ u in (0 : ℝ)..t, 2 / ((flow a u.toNNReal x).re - a.toDrive.realDriver u)) ∧
    (0 < x → ∀ t ∈ Icc (0 : ℝ) S, a.toDrive.realDriver t < (flow a t.toNNReal x).re) ∧
    (x < 0 → ∀ t ∈ Icc (0 : ℝ) S, (flow a t.toNNReal x).re < a.toDrive.realDriver t) := by
  obtain ⟨u, hu⟩ := h
  have hwc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hw0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]; exact hW0
  have hu' : ∀ t ∈ Icc (0 : ℝ) S, a.toDrive.centered t.toNNReal (x : ℂ) = u t := fun t ht => by
    show QuantumZipper.fwdMap a.toDrive.realDriver ((t.toNNReal : ℝ≥0) : ℝ) x = u t
    rw [Real.coe_toNNReal _ ht.1]
    exact QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ht
  have him : ∀ t ∈ Icc (0 : ℝ) S, (u t).im = 0 := fun t ht =>
    QuantumZipper.F1.im_eq_zero_of_isForwardSol_ofReal hu ht
  have hre : ∀ t ∈ Icc (0 : ℝ) S, ((u t).re : ℂ) = u t := fun t ht =>
    Complex.ext (by simp) (by simp [him t ht])
  have hfl : ∀ t ∈ Icc (0 : ℝ) S, (flow a t.toNNReal x).re = (u t).re + a.toDrive.realDriver t :=
    fun t ht => by rw [flow, hu' t ht]; simp [Drive.realDriver]
  have huc : ContinuousOn (fun t => (u t).re) (Icc 0 S) :=
    Complex.continuous_re.comp_continuousOn hu.1
  have hS0 : (0 : ℝ) ∈ Icc (0 : ℝ) S := ⟨le_rfl, S.2⟩
  have hu0 : u 0 = x := by
    have := (hu.2 0 hS0).2
    rw [this, hw0]; simp
  have hne : ∀ t ∈ Icc (0 : ℝ) S, (u t).re ≠ 0 := fun t ht h0 => by
    apply (hu.2 t ht).1
    rw [← hre t ht, h0, Complex.ofReal_zero]
  refine ⟨fun t ht => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ht' : (t : ℝ) ∈ Icc (0 : ℝ) S := ⟨t.2, ht⟩
    have := hu' t ht'
    rw [Real.toNNReal_coe] at this
    rw [flow, this]
    refine Complex.ext (by simp) (by simp [him _ ht'])
  · have := hfl 0 hS0
    rw [Real.toNNReal_zero, hu0, hw0] at this
    simpa using this
  · exact (huc.add hwc.continuousOn).congr fun t ht => hfl t ht
  · intro t ht
    have hsub : uIcc 0 t ⊆ Icc (0 : ℝ) S := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have e : (∫ r in (0 : ℝ)..t, 2 / ((flow a r.toNNReal x).re - a.toDrive.realDriver r)) =
        ∫ r in (0 : ℝ)..t, 2 / (u r).re :=
      intervalIntegral.integral_congr fun r hr => by
        simp only [hfl r (hsub hr), add_sub_cancel_right]
    have e2 : (∫ r in (0 : ℝ)..t, (2 : ℂ) / u r) = ((∫ r in (0 : ℝ)..t, 2 / (u r).re : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun r hr => ?_
      show (2 : ℂ) / u r = ((2 / (u r).re : ℝ) : ℂ)
      push_cast
      rw [hre r (hsub hr)]
    have h3 := congrArg Complex.re (hu.2 t ht).2
    rw [e2] at h3
    rw [hfl t ht, e, h3]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    ring
  · intro hx t ht
    rw [hfl t ht]
    suffices 0 < (u t).re by linarith
    by_contra hle
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' ht.1 (huc.mono (Icc_subset_Icc_right ht.2))
      (show (0 : ℝ) ∈ Icc (u t).re (u 0).re from ⟨not_lt.1 hle, by rw [hu0]; simpa using hx.le⟩)
    exact hne r ⟨hr.1, hr.2.trans ht.2⟩ hr0
  · intro hx t ht
    rw [hfl t ht]
    suffices (u t).re < 0 by linarith
    by_contra hle
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc ht.1 (huc.mono (Icc_subset_Icc_right ht.2))
      (show (0 : ℝ) ∈ Icc (u 0).re (u t).re from ⟨by rw [hu0]; simpa using hx.le, not_lt.1 hle⟩)
    exact hne r ⟨hr.1, hr.2.trans ht.2⟩ hr0

variable {N : Nest} {A B : Launch} {l r K : ℝ} {a b : Stage} {S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}
  {f : ℝ≥0 → ℂ → ℂ}

/-- The map at a real time. -/
def mapAt (f : ℝ≥0 → ℂ → ℂ) (u : ℝ) : ℂ → ℂ := f u.toNNReal

/-- The driver is seen. -/
theorem driver_seen (C : ImageChart N A B l r K a b S s f) (hK : 0 < K) {t : ℝ≥0} (ht : t ≤ S) :
    a.W t ∈ seen A l r a t := by
  have h := C.gap t ht
  have hK' : 0 < K⁻¹ := inv_pos.2 hK
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem deriv_driver_ne (C : ImageChart N A B l r K a b S s f) (hK : 0 < K) {t : ℝ≥0}
    (ht : t ≤ S) : deriv (f t) (a.W t) ≠ 0 := by
  have h := (C.bound t ht _ (driver_seen C hK ht)).1
  intro h0
  rw [h0, Complex.zero_re] at h
  exact absurd h (not_le.2 (inv_pos.2 hK))

/-- The times near `t₀`. -/
def nearT (S t₀ : ℝ≥0) (δ : ℝ) : Set ℝ≥0 := {t : ℝ≥0 | t ≤ S ∧ |(t : ℝ) - t₀| < δ}

theorem velocity_cont {f : ℝ≥0 → ℂ → ℂ} {W : ℝ≥0 → ℝ} (hW : Continuous W) {O : Set ℂ}
    {Q : Set ℝ≥0} (hO : IsOpen O) (hOc : Convex ℝ O) (hwO : ∀ t ∈ Q, (W t : ℂ) ∈ O)
    (hd : ∀ t ∈ Q, DifferentiableOn ℂ (f t) O) (hi : ∀ t ∈ Q, InjOn (f t) O)
    (hn : ∀ t ∈ Q, deriv (f t) (W t) ≠ 0)
    (c1 : ContinuousOn (fun p : ℝ≥0 × ℂ => deriv (f p.1) p.2) (Q ×ˢ O))
    (c2 : ContinuousOn (fun p : ℝ≥0 × ℂ => deriv (deriv (f p.1)) p.2) (Q ×ˢ O)) :
    ContinuousOn (fun p : ℝ≥0 × ℂ => chartVelocity (f p.1) (W p.1) p.2) (Q ×ˢ O) := by
  apply continuousOn_iff_continuous_domRestrict.2
  have ht : Continuous fun p : ↥(Q ×ˢ O) => p.val.1 := continuous_subtype_val.fst
  have hp : Continuous (fun p : ↥(Q ×ˢ O) × ℂ => (p.1.val.1, p.2)) :=
    (ht.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun p : ↥(Q ×ˢ O) × ℂ => (p.1.val.1, p.2)) (univ ×ˢ O) (Q ×ˢ O) :=
    fun p h => ⟨p.1.property.1, h.2⟩
  exact continuous_chartVelocity (f := fun p : ↥(Q ×ˢ O) => f p.val.1)
    (w := fun p : ↥(Q ×ˢ O) => (W p.val.1 : ℂ)) (v := fun p : ↥(Q ×ˢ O) => p.val.2) hO hOc
    (Complex.continuous_ofReal.comp (hW.comp ht)) continuous_subtype_val.snd
    (fun p => hwO _ p.property.1) (fun p => p.property.2)
    (fun p => hd _ p.property.1) (fun p => hi _ p.property.1)
    (fun p => hn _ p.property.1)
    (c1.comp hp.continuousOn hm) (c2.comp hp.continuousOn hm)

/-- The time derivative, on a slab around `t₀`. -/
theorem velocity_deriv {f : ℝ≥0 → ℂ → ℂ} {W : ℝ≥0 → ℝ} {O : Set ℂ} {S t₀ : ℝ≥0} {δ : ℝ}
    (hO : IsOpen O) (hδ : 0 < δ) (hwO : ∀ t ∈ nearT S t₀ δ, (W t : ℂ) ∈ O)
    (hd : ∀ t ∈ nearT S t₀ δ, DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ nearT S t₀ δ, InjOn (f t) O)
    (cv : ContinuousOn (fun p : ℝ≥0 × ℂ => chartVelocity (f p.1) (W p.1) p.2) (nearT S t₀ δ ×ˢ O))
    (h3 : ∀ t₁ t₂ : ℝ≥0, t₁ ≤ t₂ → t₂ ≤ S → |(t₁ : ℝ) - t₀| < δ → |(t₂ : ℝ) - t₀| < δ →
      ∀ z ∈ O, z.im ≠ 0 → f t₂ z = f t₁ z + ∫ u in (t₁ : ℝ)..t₂,
        (2 * deriv (f u.toNNReal) (W u.toNNReal) ^ 2 /
            (f u.toNNReal z - f u.toNNReal (W u.toNNReal)) -
          2 * deriv (f u.toNNReal) z / (z - W u.toNNReal)))
    (h0 : 0 < t₀) (hS : t₀ < S) {z : ℂ} (hz : z ∈ O) :
    HasDerivAt (fun u : ℝ => mapAt f u z) (chartVelocity (f t₀) (W t₀) z) t₀ := by
  have h0' : (0 : ℝ) < t₀ := h0
  have hS' : (t₀ : ℝ) < S := hS
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ δ / 2 ∧ e ≤ t₀ ∧ e ≤ S - t₀ :=
    ⟨min (δ / 2) (min t₀ (S - t₀)), lt_min (by positivity) (lt_min h0' (by linarith)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hin : ∀ u ∈ Icc (0 : ℝ) (2 * e), (t₀ - e + u).toNNReal ∈ nearT S t₀ δ ∧
      ((t₀ - e + u).toNNReal : ℝ) = t₀ - e + u := by
    intro u hu
    have hc : ((t₀ - e + u).toNNReal : ℝ) = t₀ - e + u := Real.coe_toNNReal _ (by linarith [hu.1])
    refine ⟨⟨?_, ?_⟩, hc⟩
    · rw [← NNReal.coe_le_coe, hc]; linarith [hu.2]
    · rw [hc, abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have hmap : ContinuousOn (fun p : ℝ × ℂ => ((t₀ - e + p.1).toNNReal, p.2))
      (Icc 0 (2 * e) ×ˢ O) := (by fun_prop : Continuous _).continuousOn
  have hmt : MapsTo (fun p : ℝ × ℂ => ((t₀ - e + p.1).toNNReal, p.2)) (Icc 0 (2 * e) ×ˢ O)
      (nearT S t₀ δ ×ˢ O) := fun p hp => ⟨(hin p.1 hp.1).1, hp.2⟩
  have hflow : ∀ u ∈ Icc (0 : ℝ) (2 * e), ∀ y ∈ O, y.im ≠ 0 →
      f (t₀ - e + u).toNNReal y = f (t₀ - e + 0).toNNReal y + ∫ v in (0 : ℝ)..u,
        (2 * deriv (f (t₀ - e + v).toNNReal) (W (t₀ - e + v).toNNReal) ^ 2 /
            (f (t₀ - e + v).toNNReal y - f (t₀ - e + v).toNNReal (W (t₀ - e + v).toNNReal)) -
          2 * deriv (f (t₀ - e + v).toNNReal) y / (y - W (t₀ - e + v).toNNReal)) := by
    intro u hu y hy hy'
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * e) := ⟨le_rfl, by linarith⟩
    have hmono : (t₀ - e + 0).toNNReal ≤ (t₀ - e + u).toNNReal :=
      Real.toNNReal_le_toNNReal (by linarith [hu.1])
    have h4 := h3 _ _ hmono (hin u hu).1.1 (hin 0 h00).1.2 (hin u hu).1.2 y hy hy'
    rw [h4, (hin u hu).2, (hin 0 h00).2]
    refine congrArg (f (t₀ - e + 0).toNNReal y + ·) ?_
    exact (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := u)
      (fun v : ℝ => 2 * deriv (f v.toNNReal) (W v.toNNReal) ^ 2 /
          (f v.toNNReal y - f v.toNNReal (W v.toNNReal)) -
        2 * deriv (f v.toNNReal) y / (y - W v.toNNReal)) (t₀ - e)).symm
  have cv' : ContinuousOn (fun p : ℝ × ℂ => chartVelocity (f (t₀ - e + p.1).toNNReal)
      (W (t₀ - e + p.1).toNNReal) p.2) (Icc 0 (2 * e) ×ˢ O) :=
    ContinuousOn.comp (g := fun p : ℝ≥0 × ℂ => chartVelocity (f p.1) (W p.1) p.2)
      (f := fun p : ℝ × ℂ => ((t₀ - e + p.1).toNNReal, p.2)) cv hmap hmt
  have key : ∀ z ∈ O, ContinuousOn (fun u => f (t₀ - e + u).toNNReal z) (Icc 0 (2 * e)) ∧
      ∀ u ∈ Ioo 0 (2 * e), HasDerivAt (fun u : ℝ => f (t₀ - e + u).toNNReal z)
        (chartVelocity (f (t₀ - e + u).toNNReal) (W (t₀ - e + u).toNNReal) z) u :=
    chart_flow_reflection (T := 2 * e) (f := fun u => f (t₀ - e + u).toNNReal)
      (w := fun u => W (t₀ - e + u).toNNReal) hO (by linarith)
      (fun u hu => hwO _ (hin u hu).1) (fun u hu => hd _ (hin u hu).1)
      (fun u hu => hi _ (hin u hu).1) cv' hflow
  have e1 : (t₀ - e + e : ℝ).toNNReal = t₀ := by rw [sub_add_cancel, Real.toNNReal_coe]
  have hd : HasDerivAt (fun u : ℝ => f (t₀ - e + u).toNNReal z)
      (chartVelocity (f t₀) (W t₀) z) ((t₀ : ℝ) - (t₀ - e)) := by
    have h5 := (key z hz).2 e ⟨he0, by linarith⟩
    rw [e1] at h5
    rwa [show (t₀ : ℝ) - (t₀ - e) = e by ring]
  have h6 := HasDerivAt.comp_sub_const (t₀ : ℝ) (t₀ - e : ℝ) hd
  have h7 : (fun u : ℝ => f (t₀ - e + (u - (t₀ - e))).toNNReal z) = fun u : ℝ => mapAt f u z := by
    funext u
    rw [mapAt, add_sub_cancel]
  rwa [h7] at h6

/-- The local picture near the time `t₀`. -/
theorem chart_local (C : ImageChart N A B l r K a b S s f) (hK : 0 < K) (hW : Continuous a.W)
    {t₀ : ℝ≥0} (ht₀ : t₀ ≤ S) :
    ∃ (O : Set ℂ) (δ : ℝ), IsOpen O ∧ Convex ℝ O ∧ 0 < δ ∧
      (∀ t ∈ nearT S t₀ δ, (∀ x ∈ seen A l r a t, (x : ℂ) ∈ O) ∧
        DifferentiableOn ℂ (f t) O ∧ InjOn (f t) O ∧ ∀ x : ℝ, (x : ℂ) ∈ O → (f t x).im = 0) ∧
      ContinuousOn (fun p : ℝ≥0 × ℂ => f p.1 p.2) (nearT S t₀ δ ×ˢ O) ∧
      ContinuousOn (fun p : ℝ≥0 × ℂ => deriv (f p.1) p.2) (nearT S t₀ δ ×ˢ O) ∧
      ContinuousOn (fun p : ℝ≥0 × ℂ => deriv (deriv (f p.1)) p.2) (nearT S t₀ δ ×ˢ O) ∧
      ContinuousOn (fun p : ℝ≥0 × ℂ => chartVelocity (f p.1) (a.W p.1) p.2)
        (nearT S t₀ δ ×ˢ O) ∧
      (0 < t₀ → t₀ < S → ∀ z ∈ O,
        HasDerivAt (fun u : ℝ => mapAt f u z) (chartVelocity (f t₀) (a.W t₀) z) t₀) := by
  obtain ⟨O, δ, hO, hOc, hδ, h1, h2, h3⟩ := C.near t₀ ht₀
  have c0 := h2 0 (by norm_num)
  have c1 := h2 1 (by norm_num)
  have c2 := h2 2 le_rfl
  simp only [iteratedDeriv_zero] at c0
  simp only [iteratedDeriv_one] at c1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at c2
  have hwO : ∀ t ∈ nearT S t₀ δ, (a.W t : ℂ) ∈ O := fun t ht =>
    (h1 t ht.1 ht.2).1 _ (driver_seen C hK ht.1)
  have hd : ∀ t ∈ nearT S t₀ δ, DifferentiableOn ℂ (f t) O := fun t ht => (h1 t ht.1 ht.2).2.1
  have hi : ∀ t ∈ nearT S t₀ δ, InjOn (f t) O := fun t ht => (h1 t ht.1 ht.2).2.2.1
  have cv := velocity_cont hW hO hOc hwO hd hi (fun t ht => deriv_driver_ne C hK ht.1) c1 c2
  exact ⟨O, δ, hO, hOc, hδ, fun t ht => ⟨(h1 t ht.1 ht.2).1, hd t ht, hi t ht,
    (h1 t ht.1 ht.2).2.2.2.1⟩, c0, c1, c2, cv, fun h0 hS z hz =>
      velocity_deriv hO hδ hwO hd hi cv h3 h0 hS hz⟩

end IGBlueprint.Lib.N4_1Image
