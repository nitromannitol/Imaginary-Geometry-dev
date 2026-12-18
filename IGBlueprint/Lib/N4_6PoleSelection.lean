import IGBlueprint.Lib.N4_6PoleAvoidance
import IGBlueprint.Lib.N4_6RationalPole
import IGBlueprint.Lib.N4_6PhysicalConformal
import IGBlueprint.Lib.N4_6ComponentLive

/-! A rational pole selected on the opposite real access of an actual
post-stop chart is finite on the entire live forward bank. The same
selection is usable by both matched receiving charts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6PoleSelection

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6PoleAvoidance IGBlueprint.Lib.N4_6RationalPole
open IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6PostForward
open IGBlueprint.Lib.N4_6PhysicalConformal IGBlueprint.Lib.N4_6ComponentLive
open QuantumZipper (Hbar fwdHull)
open QuantumZipper.CA QuantumZipper.CA.Uniformizer

/-- The countable rotations indexed by rational points in the standard
coordinate. -/
def poleRotation (q : ℚ) : ℂ := (cayley ((q : ℝ) : ℂ))⁻¹

theorem poleRotation_norm (q : ℚ) : ‖poleRotation q‖ = 1 := by
  rw [poleRotation,norm_inv,norm_cayley_ofReal,inv_one]

theorem poleRotation_finite {q : ℚ} (hq : q ≠ 0) : -poleRotation q ≠ 1 := by
  intro h
  have hn : cayley ((q : ℝ) : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_cayley_ofReal]; norm_num)
  have hm : poleRotation q * cayley ((q : ℝ) : ℂ) = 1 := inv_mul_cancel₀ hn
  have he : poleRotation q = -1 := by linear_combination -h
  rw [he,neg_one_mul] at hm
  have hcy : cayley ((q : ℝ) : ℂ) = -1 := by linear_combination -hm
  have hqI : ((q : ℝ) : ℂ) + I ≠ 0 := by intro he; have := congrArg im he; simp at this
  have hval := cayleyInv_cayley hqI
  rw [hcy] at hval
  have hz : ((q : ℝ) : ℂ) = 0 := by simpa [cayleyInv] using hval.symm
  exact hq (by exact_mod_cast (congrArg re hz))

/-- An actual reflected receiving access selects a rational pole whose
rotated disk value is never one at any live forward physical bank point. -/
theorem exists_pole_away_forward {C : Cap} {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) < a.life)
    {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) (hUC : U ⊆ points C.inside)
    (hUlive : MapsTo (localCoord A.f) U (QuantumZipper.H \ fwdHull a.toDrive.realDriver t))
    {ψ G : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    {r : ℝ} (hr : 0 < r)
    (hPc : ContinuousOn (postPhys C A a t) (ball (0 : ℂ) r ∩ Hbar))
    (hPm : MapsTo (postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H) U)
    (hP : ∀ z ∈ ball (0 : ℂ) r ∩ Hbar,
      pt (postPhys C A a t z) ∈ closure (onSphere C.inside) ∧
      A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z))
    (hGd : DifferentiableOn ℂ G (ball (0 : ℂ) r))
    (hGe : EqOn G (ψ ∘ postPhys C A a t) (ball (0 : ℂ) r ∩ QuantumZipper.H))
    (hGr : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → ‖G z‖ = 1)
    {β : ℂ} (hβ : ‖β‖ = 1) (hβ0 : β*G 0 = -1)
    {Y : Set ℝ} (hY : ∀ y ∈ Y, ∃ ρ > 0, ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ U)
    (hFy : ∀ y ∈ Y, ∃ p ∈ s.ray, Tendsto (postForward A a t)
      (𝓝[points C.inside] (y : ℂ)) (𝓝 (p : ℂ))) :
    ∃ q : ℚ, q ≠ 0 ∧ ‖poleRotation q‖ = 1 ∧ -poleRotation q ≠ 1 ∧
      ∀ y ∈ Y, ∀ w : ℂ, Tendsto ψ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 w) →
        poleRotation q * (β*w) ≠ 1 := by
  have hP' (z : ℂ) (hz : z ∈ ball (0 : ℂ) r ∩ QuantumZipper.H) :
      A.f (pt (postPhys C A a t z)) = a.zipChart t (pt z) :=
    (hP z ⟨hz.1,le_of_lt (show 0 < z.im from hz.2)⟩).2
  obtain ⟨hPd,hPi⟩ := postPhys_conformal hA hg hW h0 ht0 ht inter_subset_right (hPm.mono subset_rfl hUC) hP'
  have hGm : MapsTo G (ball (0 : ℂ) r ∩ QuantumZipper.H) (ball 0 1) :=
    (hψ.2.mapsTo.comp hPm).congr hGe.symm
  have hGi : InjOn G (ball (0 : ℂ) r ∩ QuantumZipper.H) :=
    (hψ.2.injOn.comp hPi hPm).congr hGe.symm
  obtain ⟨p,hp,hpr,q,hq,hqval⟩ := exists_rational_pole hr hGd hGr hGm hGi hβ hβ0 s.opp
  have hq0 : q ≠ 0 := by intro he; subst q; simp [Side.ray] at hq
  have hPout (u : ℝ) (hu : (u : ℂ) ∈ ball (0 : ℂ) r) : postPhys C A a t u ∉ U := by
    have h := hP u ⟨hu,by simp [Hbar]⟩
    have hf : A.f (pt (postPhys C A a t u)) ≠ pole := fun he => hA.2.2.2.2.1 ⟨_,h.1,he⟩
    exact postPhys_real_outside (v := v) (s := s) hg hW h0 ht0 ht hUlive h.2 hf
  refine ⟨q,hq0,poleRotation_norm q,poleRotation_finite hq0,?_⟩
  intro y hy w hw he
  have hn : cayley ((q : ℝ) : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_cayley_ofReal]; norm_num)
  have hγ : poleRotation q ≠ 0 := inv_ne_zero hn
  have hm : poleRotation q * (β*G p) = 1 := by rw [hqval,poleRotation,inv_mul_cancel₀ hn]
  have hβn : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ]; norm_num)
  have hew : w = G p := mul_left_cancel₀ hβn (mul_left_cancel₀ hγ (he.trans hm.symm))
  rw [hew] at hw
  obtain ⟨ρ,hρ,hcol⟩ := hY y hy
  have hPy := access_eq_forward hU hUH hψ hr hPc hPd hPm hPout hGd.continuousOn hGe hpr hρ hcol hw
  obtain ⟨u,hu,hFl⟩ := hFy y hy
  have hparam := access_forward_parameter hA hg hW h0 ht0 ht hpr hPc
    (hPm.mono subset_rfl hUC) hP' hPy hFl
  rw [hparam] at hp
  cases s <;> simp [Side.ray,Side.sign,Side.opp] at hp hu <;> linarith

end IGBlueprint.Lib.N4_6PoleSelection
