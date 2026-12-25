import MoT.S04L5B
import MoT.S04L5D
import MoT.S04L5E
import MoT.S04L5F
import MoT.S04L5G
import MoT.S04L4H

/-!
# 4.L5: the two ends of wedge and cone (text 06-levels 139-161)

The three sizes (area on `ℍ`, length of a bank, area on `ℂ ∖ {0}`) are treated by one scheme (`Size`, S04L5C):
finite near the root by moments of the unit bands (`Size.fin`, S04L5E), infinite in total by level invariance (`Size.top`, S04L5D).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L5

open Sk04 Anc S04L4 S03S2

variable {γ : ℝ}

/-- From the scheme and the class to the conclusion. -/
theorem Size.rad {lam v d : ℝ} {U : Window} {G : ℂ → ℂ → ℝ} {Φ : Fld U → Measure ℝ} (S : Size γ lam U G Φ) (hv : Lat U G v) (hd : 0 ≤ d)
    (h : ∀ᵐ h ∂(fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2,
      Φ h (Iic 0) = 0 ∧ (∀ x, Φ h {x} = 0) ∧ ∀ a b : ℝ, 0 < a → a < b → 0 < Φ h (Ioo a b)) :
    ∀ᵐ h ∂(fieldSample U G).map fun p => radField γ (firstHit v d p.1) p.2, Rad (Φ h) := by
  have h0 := h.mono fun k hk => ((hk.2.2 1 2 one_pos one_lt_two).trans_le (measure_mono (subset_univ _))).ne'
  filter_upwards [h, S.top hv hd h0, S.fin hv hd] with k h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2, h3, h2⟩

theorem half_order (hγ : γ ∈ Ioo 0 2) : 0 < min 1 (2 / γ ^ 2) / 2 ∧ min 1 (2 / γ ^ 2) / 2 < min 1 (2 / γ ^ 2) ∧ min 1 (2 / γ ^ 2) / 2 ≤ 1 := by
  have h0 := hγ.1
  have h : 0 < min 1 (2 / γ ^ 2) := lt_min one_pos (by positivity)
  exact ⟨half_pos h, half_lt_self h, (half_lt_self h).le.trans (min_le_left _ _)⟩

theorem size_half (hγ : γ ∈ Ioo 0 2) : Size γ γ hWin latH (radArea γ hWin) := by
  have hc := fun T : ℝ => conf_mul_half (Real.exp_pos T)
  have e : (restrictField hWin : HField → HField) = id := funext Lib.N21_2.restrictField_self
  refine size_area hγ le_rfl (fun z hz => half_nz hz) hc hc (by rw [e, Measure.map_id]; exact (edge_lat γ).1) ?_
  obtain ⟨h1, h2, h3⟩ := half_order hγ
  obtain ⟨C, hC, h⟩ := (MoT.S03A6B.band_moments hγ).1 _ h1 h2
  refine ⟨_, h1, h3, C, hC, fun x => ?_⟩
  simp only [Lib.N21_2.restrictField_self]
  exact h x

/-! ## The plane -/

theorem off_eq : offMarks (![0] : Fin 1 → ℂ) = deletedPlane := congrArg (fun S : Set ℂ => win Sᶜ) range_zero

theorem points_del : points deletedPlane = {0}ᶜ := by rw [← off_eq]; exact points_off

theorem conf_del (T : ℝ) : Conf (mulChart (Real.exp T)) deletedPlane deletedPlane := by
  have h := conf_mul_plane (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')
  refine ⟨h.diff.mono (subset_univ _), h.inj.mono (subset_univ _), ?_⟩
  rw [points_del]
  exact fun z hz => mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne') hz

theorem lat_del (γ : ℝ) : LocGFF deletedPlane (((gaussField ⊤ latC).map (latField γ)).map (restrictField deletedPlane)) := by
  have h := marked_prod (A := Measure.dirac ()) (ν := gaussField ⊤ latC) (P := gaussField ⊤ latC) (q := fun Y => ((), Y))
    (u := fun _ z => (0 : ℝ) - Q γ * Real.log ‖z‖) marked_latC (measurable_const.sub (meas_logn.const_mul _))
    (ae_of_all _ fun _ => ⟨(locallyIntegrable_const (0 : ℝ)).sub (loc_logn _), rad_cont (X := fun _ => 0) continuous_const _⟩)
    ⟨measurable_prodMk_left, by rw [Measure.dirac_prod]⟩
  rw [← off_eq]
  exact h.1

theorem size_plane (hγ : γ ∈ Ioo 0 2) : Size γ γ ⊤ latC (radArea γ deletedPlane) := by
  refine size_area hγ le_top points_del.subset (fun T => conf_mul_plane (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')) conf_del (lat_del γ) ?_
  obtain ⟨C, hC, h⟩ := (MoT.S03A6B.band_moments hγ).2.1 1 one_pos le_rfl
  exact ⟨1, one_pos, le_rfl, C, hC, h⟩

/-! ## The statement -/

/-- **4.L5.** For a thick wedge, critical weight included, the area of the half-disk of radius `x`, and the length of each bank up to the
distance `x`, are finite, continuous and strictly increasing in `x`, from `0` to `∞`; the same for the area of a cone. -/
theorem two_ends {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ W : ℝ, γ ^ 2 / 2 ≤ W → ∀ᵐ h ∂thickField γ W,
      Grows (fun x => qArea γ h (Metric.ball 0 x)) ∧ ∀ s : Side, Grows fun x => bankLen γ h s (Ioc 0 x)) ∧
    ∀ W : ℝ, 0 < W → ∀ᵐ h ∂coneField γ W, Grows fun x => planeArea γ h (Metric.ball 0 x) := by
  refine ⟨fun W hW => ?_, fun W hW => ?_⟩
  · have hd : 0 ≤ wedgeDrift γ W := div_nonneg (sub_nonneg.2 hW) hγ.1.le
    obtain ⟨c1, c2⟩ := thick γ W
    have a1 : ∀ᵐ h ∂thickField γ W, radArea γ hWin h (Iic 0) = 0 ∧ (∀ x, radArea γ hWin h {x} = 0) ∧
        ∀ a b : ℝ, 0 < a → a < b → 0 < radArea γ hWin h (Ioo a b) := by
      have hI : ∀ r : ℝ, 0 < r → (r : ℂ) * Complex.I ∈ points hWin := fun r hr => by
        show 0 < ((r : ℂ) * Complex.I).im
        simpa using hr
      unfold radArea
      simp only [Lib.N21_2.restrictField_self]
      exact ae_rad_area hγ hI c1
    have a2 := (size_half hγ).rad .strip hd a1
    have a3 : ∀ᵐ h ∂thickField γ W, ∀ s : Side, Rad (bankLen γ h s) := by
      have h (s : Side) : ∀ᵐ h ∂thickField γ W, Rad (bankLen γ h s) :=
        (size_len hγ s).rad .strip hd ((ae_rad_len hγ c2).mono fun k hk => hk s)
      filter_upwards [h .left, h .right] with k h1 h2 s
      cases s
      · exact h1
      · exact h2
    filter_upwards [a2, a3] with h h1 h2
    unfold radArea at h1
    rw [Lib.N21_2.restrictField_self] at h1
    exact ⟨h1.grows_ball, fun s => (h2 s).grows⟩
  · have hc : LocGFF deletedPlane ((coneField γ W).map (restrictField deletedPlane)) := by
      rw [← off_eq]; exact (marked_cone γ W).1
    have hI : ∀ r : ℝ, 0 < r → (r : ℂ) * Complex.I ∈ points deletedPlane := fun r hr => by
      rw [points_del]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') Complex.I_ne_zero
    have a1 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable (ae_rad_area hγ hI hc)
    exact ((size_plane hγ).rad .cylinder (coneDrift_pos hγ hW).le a1).mono fun h h1 => Rad.grows_ball h1

end MoT.S04L5
