import IGBlueprint.Lib.N62_6FinQCCht
import IGBlueprint.Lib.N59_1FinTrkFar
import IGBlueprint.Lib.N68_3FinFlp
import IGBlueprint.Lib.N14_1LocalField

/-!
# Node 69.3, `JunctStep`: the inverse of a chart near infinity as an end chart

`FarC C f θ`: the chart `C` of a state of a run, near infinity. `far_inv`: for an end chart `E` at the pole there is an end chart `F'` with `C ∘ F' = E` near `0`; its
argument is that of `E` less that of `C`, so the field of the state, seen in `F'`, is the first field, seen in `E`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate FarTame)
open QuantumZipper (Hbar)

/-- The points of the closed half-plane of modulus at least `R`. -/
def Out (R : ℝ) : Set Sph := {p | p = pole ∨ ∃ z ∈ Hbar, p = pt z ∧ R ≤ ‖z‖}

/-- A chart near infinity. -/
structure FarC (C : SphereMap) (f : ℂ → ℂ) (θ : ℂ → ℝ) : Prop where
  cont : ContinuousOn C (closure half)
  inf : C pole = pole
  eq : ∀ z ∈ Hbar, C (pt z) = pt (f z)
  plate : Plate f θ
  tame : ∀ e, FarTame e f θ
  far : ∃ R : ℝ, 0 < R ∧ InjOn C (Out R) ∧ ∀ s : Side, ∀ v : ℝ, R ≤ s.sign * v → C (realPt v) ∈ s.physicalRay
  onto : ∃ M : ℝ, ∀ z ∈ Hbar, M < ‖z‖ → ∃ p ∈ closure half, C p = pt z

theorem mem_cl {z : ℂ} (hz : z ∈ Hbar) : pt z ∈ closure half := N6_1.pt_mem_closure_half' hz

theorem cl_cases {p : Sph} (hp : p ∈ closure half) : p = pole ∨ ∃ z ∈ Hbar, p = pt z := by
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z, N47_2Fin.mem_chalf.1 hp, rfl⟩

theorem far_sub (R : ℝ) : Out R ⊆ closure half := by
  rintro p (rfl | ⟨z, hz, rfl, -⟩)
  exacts [N17_2Chart.pole_mem, mem_cl hz]

theorem out_compl (R : ℝ) : Out R = closure half \ pt '' ball 0 R := by
  ext p
  constructor
  · intro h
    refine ⟨far_sub R h, ?_⟩
    rintro ⟨w, hw, rfl⟩
    rcases h with h | ⟨z, -, h, h1⟩
    · exact OnePoint.coe_ne_infty _ h
    · have : w = z := OnePoint.coe_injective h
      rw [this, mem_ball_zero_iff] at hw; exact absurd h1 (not_le.2 hw)
  · rintro ⟨h1, h2⟩
    rcases cl_cases h1 with h | ⟨z, hz, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, hz, rfl, not_lt.1 fun h => h2 ⟨z, mem_ball_zero_iff.2 h, rfl⟩⟩

theorem out_compact (R : ℝ) : IsCompact (Out R) := by
  rw [out_compl]
  exact (isClosed_closure.sdiff (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)).isCompact

theorem out_nhds (R : ℝ) : Out R ∈ 𝓝[closure half] pole := by
  rw [out_compl]
  have h1 : (pt '' closedBall (0:ℂ) R)ᶜ ∈ 𝓝 pole := by
    refine ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty _ h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with p h2 h3
  exact ⟨h2, fun h4 => h3 (image_mono ball_subset_closedBall h4)⟩

variable {C : SphereMap} {f : ℂ → ℂ} {θ : ℂ → ℝ} {E : EndChart} {r₀ R : ℝ}

namespace FarC

theorem maps (h : FarC C f θ) : MapsTo C (closure half) (closure half) := fun p hp => by
  rcases cl_cases hp with rfl | ⟨z, hz, rfl⟩
  · rw [h.inf]; exact hp
  · rw [h.eq z hz]; exact mem_cl (h.plate.maps hz)

theorem up (h : FarC C f θ) : MapsTo C half half := by
  rintro _ ⟨z, hz, rfl⟩
  rw [h.eq z (show 0 ≤ z.im from le_of_lt (show 0 < z.im from hz))]
  exact ⟨_, h.plate.up hz, rfl⟩

/-- The images of the far points are a neighbourhood of the pole. -/
theorem out_image (h : FarC C f θ) (R : ℝ) : C '' Out R ∈ 𝓝[closure half] pole := by
  obtain ⟨M, hM⟩ := h.onto
  have hK : IsCompact (Hbar ∩ closedBall (0:ℂ) R) := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (h.plate.cont.mono inter_subset_left)
  refine mem_of_superset (inter_mem self_mem_nhdsWithin (out_nhds (max M B + 1))) ?_
  rintro p ⟨hp, hp1 | ⟨z, hz, rfl, hz1⟩⟩
  · exact ⟨pole, Or.inl rfl, by rw [h.inf, hp1]⟩
  · have h1 : M < ‖z‖ := by linarith [le_max_left M B]
    have h2 : B < ‖z‖ := by linarith [le_max_right M B]
    obtain ⟨x, hx, hxe⟩ := hM z hz h1
    refine ⟨x, ?_, hxe⟩
    rcases cl_cases hx with h3 | ⟨w, hw, rfl⟩
    · exact Or.inl h3
    · refine Or.inr ⟨w, hw, rfl, le_of_lt (not_le.1 fun h4 => ?_)⟩
      rw [h.eq w hw] at hxe
      have h5 := hB w ⟨hw, mem_closedBall_zero_iff.2 h4⟩
      rw [OnePoint.coe_injective hxe] at h5
      exact absurd h5 (not_le.2 h2)

end FarC

theorem base_sub (r : ℝ) : EndChart.base r ⊆ closure half :=
  (image_closure_subset_closure_image OnePoint.continuous_coe).trans (closure_mono (image_mono inter_subset_left))

theorem base_mono {r r' : ℝ} (h : r ≤ r') : EndChart.base r ⊆ EndChart.base r' := image_mono (closure_mono (inter_subset_inter_right _ (ball_subset_ball h)))

theorem base_small {r : ℝ} {p : Sph} (h : p ∈ EndChart.base r) : ∃ z : ℂ, z ∈ Hbar ∧ ‖z‖ ≤ r ∧ p = pt z := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨z, ?_, ?_, rfl⟩
  · exact closure_minimal (fun (w : ℂ) hw => (show 0 ≤ w.im from le_of_lt (show 0 < w.im from hw.1))) (isClosed_le continuous_const Complex.continuous_im) hz
  · exact mem_closedBall_zero_iff.1 (closure_minimal (fun (w : ℂ) hw => ball_subset_closedBall hw.2) isClosed_closedBall hz)

theorem half_base {r : ℝ} {z : ℂ} (h : z ∈ halfDisk r) : pt z ∈ EndChart.base r := ⟨z, subset_closure h, rfl⟩

theorem real_base {r v : ℝ} (hr : 0 < r) (hv : |v| < r) : realPt v ∈ EndChart.base r := by
  refine ⟨(v:ℂ), ?_, rfl⟩
  have h1 : (v:ℂ) ∈ closure H := by
    show (v:ℂ) ∈ closure QuantumZipper.H
    rw [N27_4Fin.closure_upper]; show 0 ≤ (v:ℂ).im; simp
  have h2 : (v:ℂ) ∈ ball (0:ℂ) r := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hv
  exact isOpen_ball.closure_inter ⟨h1, h2⟩

end IGBlueprint.Lib.N69_3Fin
