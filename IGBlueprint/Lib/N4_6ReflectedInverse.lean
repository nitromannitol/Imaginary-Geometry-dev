import IGBlueprint.Lib.N4_6PositiveReal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! A conformal inverse on the open upper half-plane extends through any
finite real value of a reflected access with positive derivative. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N4_6ReflectedInverse

open IGBlueprint.Lib.N4_6PositiveReal
open QuantumZipper (H Hbar)
open QuantumZipper.CA

/-- A reflected upper access has a holomorphic local inverse across its real
opening. The given global left inverse agrees on the upper collar. -/
theorem reflected_inverse {F P : ℂ → ℂ} {x r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ F (ball (x : ℂ) r))
    (hreal : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (F z).im = 0)
    (hm : MapsTo F (ball (x : ℂ) r ∩ H) H)
    (hi : InjOn F (ball (x : ℂ) r ∩ H))
    (hP : ∀ z ∈ ball (x : ℂ) r ∩ H, P (F z) = z) :
    ∃ δ > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (F x) δ) ∧ G (F x) = x ∧
      EqOn G P (ball (F x) δ ∩ H) ∧
      (∀ z ∈ ball (F x) δ, z.im = 0 → (G z).im = 0) ∧
      MapsTo G (ball (F x) δ ∩ H) (ball (x : ℂ) r ∩ H) := by
  obtain ⟨R,hR,hRF,hRconj⟩ := exists_reflection_extension (hd.mono inter_subset_right)
    (hd.continuousOn.mono inter_subset_right) hreal
  have hEq : EqOn R F (ball (x : ℂ) r ∩ H) :=
    fun z hz => hRF ⟨le_of_lt (show 0 < z.im from hz.2),hz.1⟩
  have hRm := hm.congr hEq.symm
  have hRi := hi.congr hEq.symm
  have hRreal (z : ℂ) (hz : z ∈ ball (x : ℂ) r) (hzr : z.im = 0) : (R z).im = 0 := by
    have hzbar : z ∈ Hbar := le_of_eq hzr.symm
    rw [hRF ⟨hzbar,hz⟩]
    exact hreal z hz hzr
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hRx : R x = F x := hRF ⟨by simp [Hbar],hx⟩
  obtain ⟨d,hd0,hder⟩ := reflected_deriv_positive hr hR hRreal hRm hRi
  have hRn : deriv R x ≠ 0 := by rw [hder]; exact_mod_cast hd0.ne'
  have hRa := hR.analyticAt (isOpen_ball.mem_nhds hx)
  let G := hRa.hasStrictDerivAt.localInverse R (deriv R x) x hRn
  have hGa : AnalyticAt ℂ G (R x) := hRa.analyticAt_localInverse hRn
  have hGx : G (R x) = x := by
    have h := mem_of_mem_nhds (hRa.hasStrictDerivAt.eventually_left_inverse hRn)
    exact h
  have hGnear : ∀ᶠ z in 𝓝 (R x), G z ∈ ball (x : ℂ) r := by
    have hlim := hGa.continuousAt.tendsto
    rw [hGx] at hlim
    exact hlim.eventually (ball_mem_nhds _ hr)
  have hGinv : ∀ᶠ z in 𝓝 (R x), R (G z) = z := hRa.hasStrictDerivAt.eventually_right_inverse hRn
  have hGd : ∀ᶠ z in 𝓝 (R x), DifferentiableAt ℂ G z := hGa.eventually_analyticAt.mono fun z hz => hz.differentiableAt
  obtain ⟨δ,hδ,hδp⟩ := Metric.eventually_nhds_iff.1 (hGnear.and (hGinv.and hGd))
  have hsign (w : ℂ) (hw : w ∈ ball (x : ℂ) r) :
      w.im > 0 → (R w).im > 0 := fun hh => hRm ⟨hw,hh⟩
  have hsign' (w : ℂ) (hw : w ∈ ball (x : ℂ) r) (hh : w.im < 0) : (R w).im < 0 := by
    have hs := hsign (conj w) (conj_mem_ball_ofReal hw) (by simpa using neg_pos.2 hh)
    rw [hRconj w hw,conj_im] at hs
    linarith
  have hpos (z : ℂ) (hz : z ∈ ball (F x) δ) (hzH : z ∈ H) : G z ∈ ball (x : ℂ) r ∩ H := by
    rw [← hRx] at hz
    obtain ⟨hGz,he,-⟩ := hδp hz
    refine ⟨hGz,?_⟩
    change 0 < (G z).im
    by_contra! hle
    rcases hle.lt_or_eq with hh | hh
    · have hneg := hsign' (G z) hGz hh
      rw [he] at hneg
      exact (not_lt_of_ge (show 0 ≤ z.im from le_of_lt hzH)) hneg
    · have hzero := hRreal (G z) hGz hh
      rw [he] at hzero
      exact (ne_of_gt (show 0 < z.im from hzH)) hzero
  refine ⟨δ,hδ,G,?_,by rwa [← hRx],?_,?_,fun z hz => hpos z hz.1 hz.2⟩
  · intro z hz
    rw [← hRx] at hz
    exact (hδp hz).2.2.differentiableWithinAt
  · intro z hz
    have hGz := hpos z hz.1 hz.2
    have hE : R (G z) = z := (hδp (show z ∈ ball (R x) δ by rw [hRx]; exact hz.1)).2.1
    have hFz : F (G z) = z := (hEq hGz).symm.trans hE
    exact (hP _ hGz).symm.trans (congrArg P hFz)
  · intro z hz hzr
    rw [← hRx] at hz
    obtain ⟨hGz,he,-⟩ := hδp hz
    rcases lt_trichotomy (G z).im 0 with hlt | heq | hgt
    · have hn := hsign' (G z) hGz hlt
      rw [he,hzr] at hn
      exact (lt_irrefl _ hn).elim
    · exact heq
    · have hn := hsign (G z) hGz hgt
      rw [he,hzr] at hn
      exact (lt_irrefl _ hn).elim

end IGBlueprint.Lib.N4_6ReflectedInverse
