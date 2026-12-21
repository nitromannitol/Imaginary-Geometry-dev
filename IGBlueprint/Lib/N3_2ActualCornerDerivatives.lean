import IGBlueprint.Lib.N3_2ActualCornerOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
noncomputable section
open Complex Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 QuantumZipper

/-- The divided difference inherits uniform positive derivative
bounds on the full seed interval, also when its endpoints coincide. -/
theorem dslope_bounds_on_uIcc {F : ℝ→ℝ} {a b l L : ℝ}
    (hd : ∀ z∈uIcc a b,DifferentiableAt ℝ F z)
    (hb : ∀ z∈uIcc a b,deriv F z∈Icc l L) :
    dslope F a b∈Icc l L := by
  rcases lt_trichotomy a b with hlt|heq|hgt
  · have hI : Icc a b=uIcc a b := (uIcc_of_le hlt.le).symm
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope' F hlt
      (fun z hz=>(hd _ (hI ▸ hz)).continuousAt.continuousWithinAt)
      (fun z hz=>(hd _ (hI ▸ Ioo_subset_Icc_self hz)).differentiableWithinAt)
    rw [dslope_of_ne F hlt.ne',←he]
    exact hb z (hI ▸ Ioo_subset_Icc_self hz)
  · subst b
    rw [dslope_same]
    exact hb _ left_mem_uIcc
  · have hI : Icc b a=uIcc a b := by rw [uIcc_of_ge hgt.le]
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope' F hgt
      (fun z hz=>(hd _ (hI ▸ hz)).continuousAt.continuousWithinAt)
      (fun z hz=>(hd _ (hI ▸ Ioo_subset_Icc_self hz)).differentiableWithinAt)
    rw [dslope_of_ne F hgt.ne,slope_comm F a b,←he]
    exact hb z (hI ▸ Ioo_subset_Icc_self hz)

/-- Real spatial derivatives of the protected own map on a seed
interval are exactly the real parts of the holomorphic derivatives. -/
theorem own_interval_real_derivative {W U a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ}
    {T t r z : ℝ} (h : OwnData W K φ T a U) (ht : t∈Icc 0 T) (hr : 0<r)
    (hclear : Disjoint (ball (z:ℂ) r) ((fun v=>fwdMap W t v+W t) '' K)) :
    DifferentiableAt ℝ (fun x : ℝ=>(ownExt W U a φ t x).re) z ∧
      deriv (fun x : ℝ=>(ownExt W U a φ t x).re) z=(deriv (ownExt W U a φ t) z).re := by
  have hd := (h.ownExt_props ht hclear).1.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  exact ⟨hd.hasDerivAt.real_of_complex.differentiableAt,hd.hasDerivAt.real_of_complex.deriv⟩

/-- All four corner derivative factors and both continuous divided
differences are uniformly bounded above and away from zero on
genuine two-hull rectangles, with constants chosen before the paths. -/
theorem exists_corner_derivative_bounds {H₁ H₂ : Set ℂ} {δ p q d Tm : ℝ}
    (hp : A1SeedField.IsProtectedPair H₁ H₂ δ p q d) :
    ∃ m M : ℝ,0<m ∧ 0<M ∧
      ∀ {S T : ℝ} {W₁ W₂ V₁ V₂ : ℝ→ℝ},
      OneSeedViewSetup H₁ H₂ δ p q d Tm W₁ W₂ S T →
      IsSeedCoordinate W₁ V₁ S → IsSeedCoordinate W₂ V₂ T →
      ∀ x∈Icc 0 S,∀ y∈Icc 0 T,
        let a := sSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let U := sSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) y
        let b := tSelA W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
        let R := tSelW W₁ W₂ (fun _ : Unit=>S) (fun _ : Unit=>T) x
        let c := intermediateCornerAt W₁ U a V₁ (frzChart W₂ y) (V₂ y) (W₂ y) x
        c.A1∈Icc m M ∧ c.B1∈Icc m M ∧ c.C1∈Icc m M ∧ c.O1∈Icc m M ∧
        dslope (fun z : ℝ=>(ownExt W₁ U a (frzChart W₂ y) x z).re) (W₁ x) (V₁ x)∈Icc m M ∧
        dslope (fun z : ℝ=>(ownExt (fun u=>W₂ u-W₂ 0) R b
          (frzChart (fun u=>W₁ u-W₂ 0) x) y z).re) (W₂ y-W₂ 0) (V₂ y-W₂ 0)∈Icc m M := by
  obtain ⟨r₁,r₂,L₁,L₂,hr₁,hr₂,-,-,hb⟩ :=
    OneSeedViewSetup.uniform_both_seed_interval_bounds (Tm:=Tm) hp
  let m := Real.exp (-max L₁ L₂)
  let M := Real.exp (max L₁ L₂)
  have hbound (v L : ℝ) (hL : L≤max L₁ L₂)
      (hv : v∈Icc (Real.exp (-L)) (Real.exp L)) : v∈Icc m M :=
    ⟨(Real.exp_le_exp.2 (neg_le_neg hL)).trans hv.1,hv.2.trans (Real.exp_le_exp.2 hL)⟩
  refine ⟨m,M,Real.exp_pos _,Real.exp_pos _,?_⟩
  intro S T W₁ W₂ V₁ V₂ h hV₁ hV₂ x hx y hy a U b R c
  obtain ⟨h₁,h₂⟩ := hb h hV₁ hV₂
  obtain ⟨hs,-⟩ := h.sOwn hy
  obtain ⟨ht,-⟩ := h.tOwn hx
  have hd₁ := fun v hv=>own_interval_real_derivative hs hx hr₁ (h₁ x hx y hy v hv).1
  have hd₂ := fun v hv=>own_interval_real_derivative ht hy hr₂ (h₂ x hx y hy v hv).1
  have hm₁ (v : ℝ) (hv : v∈uIcc (W₁ x) (V₁ x)) :
      (deriv (ownExt W₁ U a (frzChart W₂ y) x) v).re∈Icc m M := by
    rw [←(hd₁ v hv).2]
    exact hbound _ _ (le_max_left _ _) (h₁ x hx y hy v hv).2
  have hm₂ (v : ℝ) (hv : v∈uIcc (W₂ y-W₂ 0) (V₂ y-W₂ 0)) :
      (deriv (ownExt (fun u=>W₂ u-W₂ 0) R b
        (frzChart (fun u=>W₁ u-W₂ 0) x) y) v).re∈Icc m M := by
    rw [←(hd₂ v hv).2]
    exact hbound _ _ (le_max_right _ _) (h₂ x hx y hy v hv).2
  have hswap := h.actual_seed_corner_swap hV₁ hV₂ hx hy
  have hcC := congrArg IntermediateCorner.B1 hswap
  have hcO := congrArg IntermediateCorner.A1 hswap
  simp only [IntermediateCorner.swap,intermediateCornerAt,frzA,Function.iterate_one] at hcC hcO
  refine ⟨?_,hm₁ _ right_mem_uIcc,?_,?_,?_,?_⟩
  · simpa only [c,intermediateCornerAt,frzA,Function.iterate_one] using hm₁ _ left_mem_uIcc
  · simpa only [hcC,c,intermediateCornerAt] using hm₂ _ right_mem_uIcc
  · simpa only [hcO,c,intermediateCornerAt] using hm₂ _ left_mem_uIcc
  · exact dslope_bounds_on_uIcc (fun v hv=>(hd₁ v hv).1)
      (fun v hv=>hbound _ _ (le_max_left _ _) (h₁ x hx y hy v hv).2)
  · exact dslope_bounds_on_uIcc (fun v hv=>(hd₂ v hv).1)
      (fun v hv=>hbound _ _ (le_max_right _ _) (h₂ x hx y hy v hv).2)

end IGBlueprint.Lib.N3_2
