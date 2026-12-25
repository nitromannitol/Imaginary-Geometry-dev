import IGBlueprint.Lib.N49_2FinOrd
import IGBlueprint.Lib.N77_3FinPull
import MoT.S13C0D

/-!
# 16.Rb and 28.J2, common part: what `z ↦ b z` does to curves, regions and charts

`exists_time`: the image of a curve under `z ↦ b z` runs through the image points with its own standard clock, and this clock is the old one
composed with an increasing bijection `τ` of the real line which fixes `0` and `1`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint

namespace MoT.S16RB

/-- The map `z ↦ b z` of the sphere. -/
abbrev mul (b : ℂ) : Sph → Sph := atInfinity (mulChart b)

theorem mul_mul (a b : ℂ) (x : Sph) : mul a (mul b x) = mul (a * b) x := congrFun (mulSph_comp a b) x

theorem mul_one' (x : Sph) : mul 1 x = x := congrFun mulSph_one x

theorem mul_inv_left {b : ℂ} (hb : b ≠ 0) (x : Sph) : mul b⁻¹ (mul b x) = x := by
  rw [mul_mul, inv_mul_cancel₀ hb, mul_one']

theorem mul_inv_right {b : ℂ} (hb : b ≠ 0) (x : Sph) : mul b (mul b⁻¹ x) = x := by
  rw [mul_mul, mul_inv_cancel₀ hb, mul_one']

theorem mul_pt (b z : ℂ) : mul b (pt z) = pt (b * z) := rfl
theorem mul_pole (b : ℂ) : mul b pole = pole := rfl
theorem mul_zero' (b : ℂ) : mul b (pt 0) = pt 0 := by rw [mul_pt, mul_zero]

theorem mul_real (b x : ℝ) : mul (b : ℂ) (realPt x) = realPt (b * x) := by
  show pt ((b : ℂ) * (x : ℂ)) = pt ((b * x : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

/-- `z ↦ b z` as a homeomorphism of the sphere. -/
def mulHomeo {b : ℂ} (hb : b ≠ 0) : Sph ≃ₜ Sph where
  toFun := mul b
  invFun := mul b⁻¹
  left_inv := mul_inv_left hb
  right_inv := mul_inv_right hb
  continuous_toFun := continuous_mulSph hb
  continuous_invFun := continuous_mulSph (inv_ne_zero hb)

theorem mul_inj {b : ℂ} (hb : b ≠ 0) : Function.Injective (mul b) := (mulHomeo hb).injective

theorem value_mul (b : ℂ) (x : Sph) : value (mul b x) = b * value x := by
  induction x using OnePoint.rec with
  | infty => exact (mul_zero b).symm
  | coe z => rfl

/-- Increasing bijections of `[0,1]` extend to the line. -/
theorem extend {φ : ℝ → ℝ} (h : Lib.N62_7Fin.Clk φ) (hs : StrictMonoOn φ (Icc 0 1)) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ τ 1 = 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, τ u = φ u := by
  let f : ℝ → ℝ := fun u => if u ∈ Icc (0 : ℝ) 1 then φ u else u
  have hin : ∀ u ∈ Icc (0 : ℝ) 1, f u = φ u := fun u hu => ite_eq_left hu
  have hout : ∀ u, u ∉ Icc (0 : ℝ) 1 → f u = u := fun u hu => ite_eq_right hu
  have hm : StrictMono f := by
    intro u v huv
    by_cases hu : u ∈ Icc (0 : ℝ) 1 <;> by_cases hv : v ∈ Icc (0 : ℝ) 1
    · rw [hin u hu, hin v hv]; exact hs hu hv huv
    · rw [hin u hu, hout v hv]
      have : 1 < v := by by_contra hc; exact hv ⟨hu.1.trans huv.le, not_lt.1 hc⟩
      exact (h.maps hu).2.trans_lt this
    · rw [hout u hu, hin v hv]
      have : u < 0 := by by_contra hc; exact hu ⟨not_lt.1 hc, huv.le.trans hv.2⟩
      exact this.trans_le (h.maps hv).1
    · rw [hout u hu, hout v hv]; exact huv
  have hsj : Function.Surjective f := fun v => by
    by_cases hv : v ∈ Icc (0 : ℝ) 1
    · obtain ⟨u, hu, e⟩ := h.surj hv
      exact ⟨u, (hin u hu).trans e⟩
    · exact ⟨v, hout v hv⟩
  refine ⟨hm.orderIsoOfSurjective f hsj, ?_, ?_, hin⟩
  · exact (hin 0 ⟨le_rfl, zero_le_one⟩).trans h.zero
  · exact (hin 1 ⟨zero_le_one, le_rfl⟩).trans h.one

theorem run_low (c : Curve) {t : ℝ} (ht : t ≤ 0) : c.run t = c.run 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rfl
  · have h1 : t ∉ unitInterval := fun h => not_le.2 ht h.1
    have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    unfold Curve.run
    rw [dite_eq_right h1, ite_eq_left ht, dite_eq_left h0]; rfl

theorem run_high (c : Curve) {t : ℝ} (ht : 1 ≤ t) : c.run t = c.run 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · rfl
  · have h1 : t ∉ unitInterval := fun h => not_le.2 ht h.2
    have h0 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
    unfold Curve.run
    rw [dite_eq_right h1, ite_eq_right (by linarith), dite_eq_left h0]; rfl

/-- `c'` is the image of `c` under `z ↦ b z`, and `τ` is the change of the clock. -/
structure Moved (b : ℂ) (τ : ℝ ≃o ℝ) (c c' : Curve) : Prop where
  ne : b ≠ 0
  zero : τ 0 = 0
  one : τ 1 = 1
  run : ∀ u, c'.run (τ u) = mul b (c.run u)

/-- **The clock of the image curve.** -/
theorem exists_time {b : ℂ} (hb : b ≠ 0) (c : Curve) : ∃ τ, Moved b τ c (c.map (mul b)) := by
  have hF : ContinuousOn (mul b ∘ c.run) (Icc 0 1) :=
    (continuous_mulSph hb).comp_continuousOn (Lib.N1_2.continuousOn_run c)
  have he : c.map (mul b) = Curve.ofFun (mul b ∘ c.run) := rfl
  have key : ∃ φ, Lib.N62_7Fin.Clk φ ∧ StrictMonoOn φ (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (c.map (mul b)).run (φ u) = mul b (c.run u) := by
    by_cases hc : ∃ x y : unitInterval, c.run x ≠ c.run y
    · obtain ⟨x, y, hxy⟩ := hc
      obtain ⟨φ, hφ⟩ := Lib.N62_7Fin.exists_clocked hF
      refine ⟨φ, hφ.toClk, hφ.strict fun u v hu huv hv => ?_, fun u hu => hφ.run u hu⟩
      obtain ⟨t, ht, hne⟩ := Lib.N49_2Fin.nc_of_ne hxy u ⟨hu, huv.le.trans hv⟩ v ⟨hu.trans huv.le, hv⟩ huv
      exact ⟨t, ht, fun h => hne (mul_inj hb h)⟩
    · push Not at hc
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      refine ⟨id, ⟨monotone_id.monotoneOn _, fun _ h => h, fun u h => ⟨u, h, rfl⟩⟩, strictMono_id.strictMonoOn _, fun u hu => ?_⟩
      obtain ⟨φ, hφ⟩ := Lib.N62_7Fin.exists_clocked hF
      obtain ⟨v, hv, e⟩ := hφ.surj hu
      have h1 := hφ.run v hv
      rw [e] at h1
      exact h1.trans (congrArg (mul b) (hc ⟨v, hv⟩ ⟨u, hu⟩))
  obtain ⟨φ, h1, h2, h3⟩ := key
  obtain ⟨τ, t0, t1, ht⟩ := extend h1 h2
  refine ⟨τ, hb, t0, t1, fun u => ?_⟩
  rcases le_total u 0 with hu | hu
  · have : τ u ≤ 0 := t0 ▸ τ.monotone hu
    rw [run_low _ this, run_low _ hu, ← h3 0 ⟨le_rfl, zero_le_one⟩, h1.zero]
  · rcases le_total 1 u with hu' | hu'
    · have : 1 ≤ τ u := t1 ▸ τ.monotone hu'
      rw [run_high _ this, run_high _ hu', ← h3 1 ⟨zero_le_one, le_rfl⟩, h1.one]
    · rw [ht u ⟨hu, hu'⟩, h3 u ⟨hu, hu'⟩]

namespace Moved

variable {b : ℂ} {τ : ℝ ≃o ℝ} {c c' : Curve} (h : Moved b τ c c')
include h

theorem symm : Moved b⁻¹ τ.symm c' c where
  ne := inv_ne_zero h.ne
  zero := by rw [OrderIso.symm_apply_eq, h.zero]
  one := by rw [OrderIso.symm_apply_eq, h.one]
  run u := by
    have := h.run (τ.symm u)
    rw [τ.apply_symm_apply] at this
    rw [this, mul_inv_left h.ne]

theorem mem_Icc {t : ℝ} : τ t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    rw [← h.zero] at h0; rw [← h.one] at h1
    exact ⟨τ.le_iff_le.1 h0, τ.le_iff_le.1 h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h.zero ▸ τ.monotone h0, h.one ▸ τ.monotone h1⟩

theorem mem_Ioo {t : ℝ} : τ t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    rw [← h.zero] at h0; rw [← h.one] at h1
    exact ⟨τ.lt_iff_lt.1 h0, τ.lt_iff_lt.1 h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h.zero ▸ τ.strictMono h0, h.one ▸ τ.strictMono h1⟩

theorem trace : c'.trace = mul b '' c.trace := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, rfl⟩ := τ.surjective t
    exact ⟨_, ⟨u, h.mem_Icc.1 ht, rfl⟩, (h.run u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨τ u, h.mem_Icc.2 hu, h.run u⟩

end Moved

/-! ## Regions and charts -/

variable {b : ℂ} {U : Region} {F : SphereMap}

theorem isComp_mul (hb : b ≠ 0) {A U : Region} (h : IsComp A U) : IsComp (mul b '' A) (mul b '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨_, mem_image_of_mem _ hz, (mulHomeo hb).image_connectedComponentIn hz⟩

theorem mul_sdiff (hb : b ≠ 0) (A B : Region) : mul b '' (A \ B) = mul b '' A \ mul b '' B := Set.image_sdiff (mul_inj hb) A B

theorem localCoord_mul (b : ℂ) (F : SphereMap) (z : ℂ) : localCoord (mul b ∘ F) z = b * localCoord F z := value_mul b _

theorem extended_mul (hb : b ≠ 0) {V : Region} (h : Extended F V U) : Extended (mul b ∘ F) V (mul b '' U) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
  have hc := continuous_mulSph hb
  refine ⟨⟨h1, ⟨(mulHomeo hb).isOpenMap _ h2.1, h2.2.image _ hc.continuousOn⟩, ?_, hc.comp_continuousOn h4, fun z hz hne => ?_⟩,
    hc.comp_continuousOn h6⟩
  · exact ((mul_inj hb).injOn.bijOn_image).comp h3
  · have h7 : F (pt z) ≠ pole := fun e => hne (by show mul b (F (pt z)) = pole; rw [e]; rfl)
    have h8 : localCoord (mul b ∘ F) = fun w => b * localCoord F w := funext (localCoord_mul b F)
    rw [h8]
    exact (h5 z hz h7).const_mul b

theorem half_mul {b : ℝ} (hb : 0 < b) : mul (b : ℂ) '' half = half := Lib.PocketExist.image_dil_half hb

theorem plane_mul (hb : b ≠ 0) : mul b '' planeRegion = planeRegion := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, -, rfl⟩, rfl⟩
    exact ⟨b * z, trivial, rfl⟩
  · rintro ⟨z, -, rfl⟩
    exact ⟨pt (b⁻¹ * z), ⟨_, trivial, rfl⟩, by rw [mul_pt, mul_inv_cancel_left₀ hb]⟩

/-- **The field read in a chart does not see the change `z ↦ a z`.** -/
theorem chg_mul (γ : ℝ) {a : ℂ} (ha : a ≠ 0) {V : Window} (hV : Conf (mulChart a) V V) (hF : Extended F half U)
    (hM : mul a⁻¹ '' U ⊆ onSphere V) (h : Fld V) :
    chg γ hWin (localCoord (mul a⁻¹ ∘ F)) (chg γ V (mulChart a) h) = chg γ hWin (localCoord F) h := by
  have hp : pole ∉ mul a⁻¹ '' U := fun hx => by
    obtain ⟨z, -, e⟩ := hM hx
    exact OnePoint.coe_ne_infty z e
  obtain ⟨-, d1, b1⟩ := S13C0.chart_fin ⟨extended_mul (inv_ne_zero ha) hF, rfl, rfl⟩ hp
  have hc : Conf (localCoord (mul a⁻¹ ∘ F)) hWin V := ⟨d1, b1.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := hM (b1.mapsTo hz)
    exact OnePoint.coe_injective e ▸ hw⟩
  rw [chg_comp γ hV hc]
  refine S13C0.chg_congr h fun z _ => ?_
  show a * localCoord (mul a⁻¹ ∘ F) z = _
  rw [localCoord_mul, mul_inv_cancel_left₀ ha]

end MoT.S16RB
