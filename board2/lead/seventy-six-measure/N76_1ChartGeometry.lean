import InteractingSLE.Spec.Sec7.Aux57Square
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Uniform geometric estimates for exact analytic image circles on a
compact buffered set. The lower chord bound uses the continuous nonzero
secant, including its derivative value on the diagonal. -/

set_option autoImplicit false
noncomputable section

open Set Metric Topology

namespace IGBlueprint.Lib.N76_1ChartGeometry

/-- A holomorphic injection has a positive lower secant bound throughout
any compact subset of its open domain. -/
theorem lower_chord {V K : Set ℂ} (hV : IsOpen V) (hK : IsCompact K) (hKV : K⊆V)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F V) (hi : InjOn F V) :
    ∃ m : ℝ,0 < m ∧ ∀ x∈K,∀ y∈K,m*‖x-y‖≤‖F x-F y‖ := by
  classical
  by_cases hn : K.Nonempty
  · let d (p : ℂ × ℂ) := dslope F p.2 p.1
    have hc : ContinuousOn (fun p=>‖d p‖) (K×ˢK) :=
      ((InteractingSLE.Sec7.continuousOn_dslope_prod hV hF).mono (prod_mono hKV hKV)).norm
    have hne (p : ℂ × ℂ) (hp : p∈K×ˢK) : d p≠0 := by
      rcases eq_or_ne p.1 p.2 with he | he
      · unfold d
        rw [he,dslope_same]
        exact QuantumZipper.CA.deriv_ne_zero_of_injOn hV hF hi (hKV hp.2)
      · unfold d
        rw [dslope_of_ne _ he,slope_def_field]
        exact div_ne_zero (sub_ne_zero.2 (fun h=>he (hi (hKV hp.1) (hKV hp.2) h))) (sub_ne_zero.2 he)
    obtain ⟨p,hp,hmin⟩ := (hK.prod hK).exists_isMinOn (hn.prod hn) hc
    refine ⟨‖d p‖,norm_pos_iff.2 (hne p hp),fun x hx y hy=>?_⟩
    have h := hmin (show (x,y)∈K×ˢK from ⟨hx,hy⟩)
    have he := sub_smul_dslope F y x
    change (x-y)*d (x,y)=F x-F y at he
    rw [←he,norm_mul,mul_comm ‖x-y‖]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · refine ⟨1,one_pos,fun x hx=>?_⟩
    exact (hn ⟨x,hx⟩).elim

/-- On a compact convex buffer, holomorphicity gives a single Lipschitz
constant for the derivative. -/
theorem derivative_lipschitz {V K : Set ℂ} (hV : IsOpen V) (hK : IsCompact K)
    (hc : Convex ℝ K) (hKV : K⊆V) {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F V) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈K,∀ y∈K,‖deriv F x-deriv F y‖≤C*‖x-y‖ := by
  have hd := hF.deriv hV
  have hdd := hd.deriv hV
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hdd.continuousOn.mono hKV)
  refine ⟨max M 0,le_max_right _ _,fun x hx y hy=>?_⟩
  exact hc.norm_image_sub_le_of_norm_deriv_le
    (fun z hz=>(hd z (hKV hz)).differentiableAt (hV.mem_nhds (hKV hz)))
    (fun z hz=>(hM z hz).trans (le_max_left _ _)) hy hx

/-- The exact linearization of a source circle is uniformly quadratic
in its radius throughout any family of disks inside that buffer. -/
theorem circle_quadratic {V K : Set ℂ} (hV : IsOpen V) (hK : IsCompact K)
    (hc : Convex ℝ K) (hKV : K⊆V) {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F V) :
    ∃ C : ℝ,0≤C ∧ ∀ z : ℂ,∀ r≥0,closedBall z r⊆K→∀ u : ℂ,‖u‖≤1→
      ‖F (z+r • u)-(F z+deriv F z*(r • u))‖≤C*r^2 := by
  obtain ⟨C,hC,hLip⟩ := derivative_lipschitz hV hK hc hKV hF
  refine ⟨C,hC,fun z r hr hB u hu=>?_⟩
  have hz : z∈closedBall z r := mem_closedBall_self hr
  have hw : z+r • u∈closedBall z r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hu
  let G (w : ℂ) := F w-deriv F z*w
  have hG (w : ℂ) (hw : w∈closedBall z r) : HasDerivAt G (deriv F w-deriv F z) w := by
    have hFw := (hF w (hKV (hB hw))).differentiableAt (hV.mem_nhds (hKV (hB hw)))
    have hh := hFw.hasDerivAt.sub ((hasDerivAt_id w).const_mul (deriv F z))
    rw [mul_one] at hh
    exact hh
  have hb (w : ℂ) (hw : w∈closedBall z r) : ‖deriv G w‖≤C*r := by
    rw [(hG w hw).deriv]
    exact (hLip w (hB hw) z (hB hz)).trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hw) hC)
  have h := (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw=>(hG w hw).differentiableAt) hb hz hw
  have he : G (z+r • u)-G z=F (z+r • u)-(F z+deriv F z*(r • u)) := by unfold G;ring
  rw [he,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at h
  exact h.trans (by
    calc
      C*r*(r*‖u‖) ≤ C*r*r := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr hu) (mul_nonneg hC hr)
      _ = C*r^2 := by ring)

end IGBlueprint.Lib.N76_1ChartGeometry

#print axioms IGBlueprint.Lib.N76_1ChartGeometry.lower_chord
#print axioms IGBlueprint.Lib.N76_1ChartGeometry.derivative_lipschitz
#print axioms IGBlueprint.Lib.N76_1ChartGeometry.circle_quadratic
