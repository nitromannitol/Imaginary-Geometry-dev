import IGBlueprint.Lib.N4_6BoundaryCalibration
import IGBlueprint.Lib.N4_6BaseChoice
import IGBlueprint.Lib.N4_6PhysicalClosed

/-! The regular real interval needed by two receiving launches combines a
short opening neighborhood with all intermediate forward live contacts. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex
open scoped Classical

namespace IGBlueprint.Lib.N4_6RegularBase

open IGBlueprint IGBlueprint.Lib.N4_6BoundaryCalibration IGBlueprint.Lib.N4_6BaseChoice
open IGBlueprint.Lib.N4_6ForwardCoord
open QuantumZipper (Hbar)

/-- A launch with a regular reflected real access. -/
def RegularAt (F : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ δ > 0, ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G (ball (x : ℂ) δ) ∧
    EqOn G F (ball (x : ℂ) δ ∩ QuantumZipper.H) ∧
    (∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (G z).im = 0) ∧
    MapsTo G (ball (x : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧
    InjOn G (ball (x : ℂ) δ ∩ QuantumZipper.H)

/-- Continuous closed-half-ball extension of the common physical inverse;
at the opening this may be a slit access. -/
def PhysicalAt (P : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ δ > 0, ∃ G : ℂ → ℂ,
    ContinuousOn G (ball (x : ℂ) δ ∩ Hbar) ∧ EqOn G P (ball (x : ℂ) δ ∩ QuantumZipper.H)

theorem regular_of_reflection {F G : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hd : DifferentiableOn ℂ G (ball z r))
    (he : EqOn G F (ball z r ∩ QuantumZipper.H))
    (hreal : ∀ u ∈ ball z r, u.im = 0 → (G u).im = 0)
    (hm : MapsTo F QuantumZipper.H QuantumZipper.H)
    (hi : InjOn F QuantumZipper.H) {x : ℝ} (hx : (x : ℂ) ∈ ball z r) :
    RegularAt F x := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.1 isOpen_ball (x : ℂ) hx
  have hs := inter_subset_inter hsub (subset_rfl : QuantumZipper.H ⊆ QuantumZipper.H)
  refine ⟨δ,hδ,G,hd.mono hsub,he.mono hs,fun u hu => hreal u (hsub hu),?_,?_⟩
  · exact (hm.mono inter_subset_right subset_rfl).congr (he.mono hs).symm
  · exact (hi.mono inter_subset_right).congr (he.mono hs).symm

theorem physical_of_extension {P G : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hc : ContinuousOn G (ball z r ∩ Hbar)) (he : EqOn G P (ball z r ∩ QuantumZipper.H))
    {x : ℝ} (hx : (x : ℂ) ∈ ball z r) : PhysicalAt P x := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.1 isOpen_ball (x : ℂ) hx
  exact ⟨δ,hδ,G,hc.mono (inter_subset_inter hsub subset_rfl),he.mono (inter_subset_inter hsub subset_rfl)⟩

/-- Simultaneous opening regularity and mark clearance for both receiving
launches, in a small symmetric interval. -/
theorem exists_joint_opening {E E' P G G' J : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hEd : DifferentiableOn ℂ G (ball 0 r)) (hE'd : DifferentiableOn ℂ G' (ball 0 R))
    (hE0 : G 0 = 0) (hE'0 : G' 0 = 0)
    (he : EqOn G E (ball 0 r ∩ QuantumZipper.H)) (he' : EqOn G' E' (ball 0 R ∩ QuantumZipper.H))
    (hreal : ∀ z ∈ ball 0 r, z.im = 0 → (G z).im = 0)
    (hreal' : ∀ z ∈ ball 0 R, z.im = 0 → (G' z).im = 0)
    (hm : MapsTo E QuantumZipper.H QuantumZipper.H) (hm' : MapsTo E' QuantumZipper.H QuantumZipper.H)
    (hi : InjOn E QuantumZipper.H) (hi' : InjOn E' QuantumZipper.H)
    (hPc : ContinuousOn J (ball 0 r ∩ Hbar)) (hPe : EqOn J P (ball 0 r ∩ QuantumZipper.H))
    (w w' : Word) :
    ∃ δ > 0, ∀ x ∈ Ioo (-δ) δ,
      RegularAt E x ∧ RegularAt E' x ∧ PhysicalAt P x ∧
      (realValue E x ∈ w.marks → realValue E x = 0) ∧
      (realValue E' x ∈ w'.marks → realValue E' x = 0) := by
  obtain ⟨d,hd,hdr,hmarks⟩ := opening_mark_clearance hr hEd.continuousOn hE0 he w
  obtain ⟨D,hD,hDR,hmarks'⟩ := opening_mark_clearance hR hE'd.continuousOn hE'0 he' w'
  let δ := min d D
  have hδ : 0 < δ := lt_min hd hD
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have hxδ : (x : ℂ) ∈ ball (0 : ℂ) δ := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt]; exact hx
  have hxd : (x : ℂ) ∈ ball (0 : ℂ) d := ball_subset_ball (min_le_left _ _) hxδ
  have hxD : (x : ℂ) ∈ ball (0 : ℂ) D := ball_subset_ball (min_le_right _ _) hxδ
  have hxr := ball_subset_ball hdr.le hxd
  have hxR := ball_subset_ball hDR.le hxD
  have h1 : x ∈ Ioo (-d) d := by rwa [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt] at hxd
  have h2 : x ∈ Ioo (-D) D := by rwa [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt] at hxD
  exact ⟨regular_of_reflection hEd he hreal hm hi hxr,regular_of_reflection hE'd he' hreal' hm' hi' hxR,
    physical_of_extension hPc hPe hxr,hmarks x h1,hmarks' x h2⟩

end IGBlueprint.Lib.N4_6RegularBase
