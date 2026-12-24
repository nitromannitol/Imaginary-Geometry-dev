import IGBlueprint.Lib.N72_6FinReaAsm
import IGBlueprint.Lib.N72_6FinFibGro
import IGBlueprint.Lib.N66_1FinRWal

/-!
# Node 72.6, `GenStep`: the germ of a cell at a traced point

At a traced point `y` which does not go to an end, the chart of the cell sends the real line near `y` to the real line. So the chart, read in turns of the cover, is a
real germ `κ` (`germ_at`): `κ = -1/(2π F)` for the chart `F`. The argument of the chart is, up to full turns, the one of the germ and twice the one of `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin.Gen

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (base half_base half_mono half_eq base_ball)
open IGBlueprint.Lib.N66_1Fin (wall_core plate_id)
open IGBlueprint.Lib.N59_2Fin (RH)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair} {C : Chamber} {d : RoundCell}

/-- The chart maps the closed half-plane to the closed half-plane. -/
theorem maps_cl (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {v : Sph} (hv : v ∈ closure half) : d.f v ∈ closure half := by
  have h1 : d.f '' half ⊆ half := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact h.2.2.1.2.2.2 C hC (Fib.disk_mem hf hz)
  exact closure_mono h1 (hf.1.1.1.2.image_closure ⟨v, hv, rfl⟩)

theorem pt_cl {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 hz)

/-- **The points near a traced point.** -/
theorem near_pt (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) {y t : ℝ} (hy : y ∈ ConeProfile.cellGenuine d) (ht : d.f (realPt y) = realPt t) (h0 : t ≠ 0) :
    ∃ ρ > 0, (∀ z : ℂ, z ∈ ball (y : ℂ) ρ → 0 ≤ z.im → d.f (pt z) ≠ pole ∧ localCoord d.f z ≠ 0) ∧
      (∀ r : ℝ, (r : ℂ) ∈ ball (y : ℂ) ρ → (localCoord d.f r).im = 0) := by
  have hcf : ContinuousWithinAt (fun z : ℂ => d.f (pt z)) {z | 0 ≤ z.im} (y : ℂ) :=
    ContinuousOn.comp (g := d.f) (f := fun z : ℂ => pt z) hf.1.1.1.2 OnePoint.continuous_coe.continuousOn (fun z hz => pt_cl hz) (y : ℂ) (le_of_eq (Complex.ofReal_im y).symm)
  have hO : IsOpen ({pole}ᶜ ∩ {pt 0}ᶜ : Set Sph) := isOpen_compl_singleton.inter isOpen_compl_singleton
  have hyO : d.f (pt (y : ℂ)) ∈ ({pole}ᶜ ∩ {pt 0}ᶜ : Set Sph) := by
    rw [show d.f (pt (y : ℂ)) = pt (t : ℂ) from ht]
    exact ⟨OnePoint.coe_ne_infty _, fun e => h0 (Complex.ofReal_injective (by rw [Complex.ofReal_zero]; exact OnePoint.coe_injective e))⟩
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.1 (hcf (hO.mem_nhds hyO))
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have key : ∀ z : ℂ, z ∈ ball (y : ℂ) (min ρ₁ ρ₂) → 0 ≤ z.im → d.f (pt z) ≠ pole ∧ localCoord d.f z ≠ 0 := fun z hz hz0 => by
    have h1 : d.f (pt z) ∈ ({pole}ᶜ ∩ {pt 0}ᶜ : Set Sph) := hb₁ ⟨ball_subset_ball (min_le_left _ _) hz, hz0⟩
    refine ⟨h1.1, fun e => h1.2 ?_⟩
    show d.f (pt z) = pt 0
    rw [← N57_2Fin.pt_value h1.1]; exact congrArg pt e
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, key, fun r hr => ?_⟩
  have h1 : r ∈ ball y ρ₂ := by
    have := ball_subset_ball (min_le_right _ _) hr
    rwa [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at this
  have h2 : coneProjection (d.f (realPt r)) ∈ frontier disc := interior_subset (s := {y : ℝ | coneProjection (d.f (realPt y)) ∈ frontier disc}) (hb₂ h1)
  have h3 : d.f (realPt r) ∈ frontier half := ⟨maps_cl h hC hf (real_cl r), fun h => half_disc (interior_subset h) h2⟩
  obtain ⟨s, hs⟩ := (N66_1Fin.front_real (key r hr (by simp)).1).1 h3
  show (value (d.f (realPt r))).im = 0
  rw [show d.f (realPt r) = realPt s from hs.symm]; exact Complex.ofReal_im s

/-- The chart in turns of the cover. -/
def trn (d : RoundCell) (z : ℂ) : ℂ := ((1 / (2 * π) : ℝ) : ℂ) * -(localCoord d.f z)⁻¹

theorem two_pi_inv : (0 : ℝ) < 1 / (2 * π) := by positivity

/-- **The germ of a cell at a traced point.** -/
theorem germ_at (h : shape p x Z) (hC : C ∈ Z.disks) (hf : Z.fits C d.f) (hg : Lift H (localCoord d.f) d.arg) {y t : ℝ} (hy : y ∈ ConeProfile.cellGenuine d)
    (ht : d.f (realPt y) = realPt t) (h0 : t ≠ 0) : ∃ κ R, ∃ n : ℤ, 0 < R ∧ RH κ y R ∧ (∀ z ∈ ball (y : ℂ) R, z.im < 0 → (κ z).im < 0) ∧
      (∀ z ∈ ball (y : ℂ) R, 0 < (deriv κ z).re) ∧ (∀ z ∈ ball (y : ℂ) R, 0 ≤ z.im → κ z = trn d z) ∧
      ∀ z ∈ ball (y : ℂ) R, z ∈ H → d.arg z = 2 * (localCoord d.f z).arg + ((deriv κ z).arg + n * (2 * π)) := by
  obtain ⟨ρ, hρ, h1, h2⟩ := near_pt h hC hf hy ht h0
  have hc := cell_cht h hC hf
  have hsb : ∀ z ∈ base ρ, (y : ℂ) + z ∈ ball (y : ℂ) ρ ∧ 0 ≤ ((y : ℂ) + z).im := fun z hz =>
    ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hz.2, by simpa using hz.1⟩
  have hsH : ∀ z ∈ halfDisk ρ, (y : ℂ) + z ∈ H := fun z hz => by
    show (0 : ℝ) < ((y : ℂ) + z).im
    have : 0 < z.im := hz.1
    simpa using this
  have hFc : ContinuousOn (fun z : ℂ => localCoord d.f (y + z)) (base ρ) := fun z hz => by
    have h3 : ContinuousWithinAt (fun w : ℂ => d.f (pt ((y : ℂ) + w))) (base ρ) z :=
      ContinuousOn.comp (g := d.f) (f := fun w : ℂ => pt ((y : ℂ) + w)) hf.1.1.1.2 (OnePoint.continuous_coe.comp (by fun_prop : Continuous fun w : ℂ => (y : ℂ) + w)).continuousOn
        (fun w hw => pt_cl (hsb w hw).2) z hz
    exact (N59_2Fin.continuousAt_value' (h1 _ (hsb z hz).1 (hsb z hz).2).1).comp_continuousWithinAt (f := fun w : ℂ => d.f (pt ((y : ℂ) + w))) h3
  have hsh : DifferentiableOn ℂ (fun z : ℂ => (y : ℂ) + z) (halfDisk ρ) := by fun_prop
  have hFd : DifferentiableOn ℂ (fun z : ℂ => localCoord d.f (y + z)) (halfDisk ρ) := hc.diff.comp hsh hsH
  have hF0 : ∀ z ∈ base ρ, localCoord d.f (y + z) ≠ 0 := fun z hz => (h1 _ (hsb z hz).1 (hsb z hz).2).2
  have hpi : ((1 / (2 * π) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 two_pi_inv.ne'
  have hR0 : ∀ {r : ℝ}, r ∈ Ioo (-ρ) ρ → (r : ℂ) ∈ base ρ := fun hr => N62_8Fin.mem_base hr
  obtain ⟨G, δ, n, hδ, hδρ, g1, g2, g3, g4, g5⟩ := wall_core (Ξ := fun z => trn d (y + z)) (α := fun z => d.arg (y + z) - 2 * (localCoord d.f (y + z)).arg)
    plate_id hρ (continuousOn_const.mul (hFc.inv₀ hF0).neg) ((hFd.inv fun z hz => hF0 z (half_base hz)).neg.const_mul _)
    (fun z hz w hw e => by
      have e1 := inv_injective (neg_injective (mul_left_cancel₀ hpi e))
      exact add_left_cancel (hc.inj (hsH z hz) (hsH w hw) (congrArg _ e1)))
    (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨_, ?_, rfl⟩
      have h3 : 0 < (-(localCoord d.f (y + z))⁻¹).im := N47_2FinLaw.conf_neginv.maps (hc.maps (hsH z hz))
      show 0 < (trn d (y + z)).im
      unfold trn; rw [Complex.im_ofReal_mul]; exact mul_pos two_pi_inv h3)
    (fun r hr => by
      rintro ⟨z, hz, e⟩
      have h3 : 0 < z.im := hz
      have h4 : (localCoord d.f (y + r)).im = 0 := by
        rw [← Complex.ofReal_add]; exact h2 _ (by rw [Complex.ofReal_add]; exact (hsb _ (hR0 hr)).1)
      rw [show z = trn d (y + r) from e] at h3
      unfold trn at h3
      rw [Complex.im_ofReal_mul, Complex.neg_im, Complex.inv_im, h4] at h3
      simp at h3)
    (by
      refine ⟨(hg.1.comp hsh.continuousOn hsH).sub (continuousOn_const.mul (N57_2Fin.arg_contH.comp hFd.continuousOn fun z hz => hc.maps (hsH z hz))), fun z hz => ?_⟩
      have hzH := hsH z hz
      have a0 := hF0 z (half_base hz)
      have a1 : HasDerivAt (localCoord d.f) (deriv (localCoord d.f) (y + z)) (y + z) :=
        (hc.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzH)).hasDerivAt
      have a2 : HasDerivAt (fun w : ℂ => localCoord d.f (y + w)) (deriv (localCoord d.f) (y + z)) z := a1.comp_const_add (y : ℂ) z
      have a3 := ((a2.inv a0).neg.const_mul ((1 / (2 * π) : ℝ) : ℂ))
      have a4 : deriv (fun z => trn d (y + z)) z = ((1 / (2 * π) : ℝ) : ℂ) * (((localCoord d.f (y + z))⁻¹ * (localCoord d.f (y + z))⁻¹) * deriv (localCoord d.f) (y + z)) := by
        refine a3.deriv.trans ?_
        field_simp
      rw [a4]
      have b1 : ArgOf (-(localCoord d.f (y + z)).arg) (localCoord d.f (y + z))⁻¹ := N27_1Fin.argOf_inv' (N27_1Fin.argOf_arg a0)
      have b2 := N27_4Fin.argOf_pos_mul (N27_3Fin.argOf_mul (N27_3Fin.argOf_mul b1 b1) (hg.2 _ hzH)) two_pi_inv
      convert b2 using 1
      ring)
  have hsub : ∀ z ∈ ball (y : ℂ) δ, z - y ∈ ball ((0 : ℝ) : ℂ) δ := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢; simpa using hz
  have hdd : ∀ z : ℂ, deriv (fun w => G (w - y)) z = deriv G (z - y) := fun z => deriv_comp_sub_const _ _ _
  refine ⟨fun z => G (z - y), δ, n, hδ, ⟨g1.diff.comp (by fun_prop) hsub, fun r hr => ?_⟩, fun z hz hz0 => g2 _ (hsub z hz) (by simpa using hz0),
    fun z hz => by rw [hdd]; exact g3 _ (hsub z hz), fun z hz hz0 => ?_, fun z hz hz0 => ?_⟩
  · have := g1.real (r - y) (by rw [Complex.ofReal_sub]; exact hsub _ hr)
    rwa [Complex.ofReal_sub] at this
  · have h3 : z - y ∈ base δ := by rw [base_ball]; exact ⟨hsub z hz, by show 0 ≤ (z - y).im; simpa using hz0⟩
    have h4 := g4 _ h3
    simp only [add_sub_cancel] at h4
    exact h4
  · have h3 : z - y ∈ halfDisk δ := by rw [half_eq]; exact ⟨hsub z hz, by show 0 < (z - y).im; have : 0 < z.im := hz0; simpa using this⟩
    have h4 := g5 _ h3
    simp only [add_sub_cancel] at h4
    rw [hdd]; linarith

end IGBlueprint.Lib.N72_6Fin.Gen
