import IGBlueprint.Lib.N22_1PlaneLocal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

/-- Shifting an actual distribution by a real constant shifts its
represented harmonic function on any open portion by that constant. -/
theorem represents_shift_const {U : Window} {A : Set ℂ} (hA : IsOpen A)
    {g : ℂ→ℝ} (hg : Harmonic A g) {M : Fld U} (hM : Represents M A g) (c : ℝ) :
    Represents (shift M c) A (fun z=>g z+c) := by
  intro φ hφ
  rw [shift_apply_window,hM φ hφ]
  have hgI : Integrable (fun z=>g z*φ z) := by
    apply Continuous.integrable_of_hasCompactSupport
    · apply continuous_iff_continuousAt.2
      intro z
      by_cases hz : z∈A
      · exact (hg z hz).1.continuousAt.mul φ.continuous.continuousAt
      · have hn : ∀ᶠ w in 𝓝 z,w∉tsupport φ := (isClosed_tsupport (φ:ℂ→ℝ)).isOpen_compl.mem_nhds (fun h=>hz (hφ h))
        exact (continuousAt_const (y:=(0:ℝ))).congr (hn.mono fun w hw=>by simp [image_eq_zero_of_notMem_tsupport hw])
    · exact φ.hasCompactSupport.mul_left
  unfold mass
  rw [show (fun z=>(g z+c)*φ z)=(fun z=>g z*φ z+c*φ z) from funext fun z=>by ring,
    integral_add hgI ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _),integral_const_mul]

theorem represents_congr {U : Window} {A : Set ℂ} {g h : ℂ→ℝ} {M : Fld U}
    (hM : Represents M A g) (hEq : EqOn g h A) : Represents M A h := by
  intro φ hφ
  rw [hM φ hφ]
  congr 1
  funext z
  by_cases hz : z∈A
  · rw [hEq hz]
  · simp [image_eq_zero_of_notMem_tsupport (fun h=>hz (hφ h))]

end IGBlueprint.Lib.N22_1
