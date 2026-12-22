import IGBlueprint.Lib.N28_2SeenShift
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N29_1MoveField
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N21_2
import IGBlueprint.Lib.N21_3Third
import IGBlueprint.Lib.PlaneIndex

/-! Node 28.2, seam in the plane: the statement on the joint entrance is
read on an actual sample. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

theorem seam_plane {p : Seed} {R : N27_5.Test} (hp : p.good) (hall : PlaneAll p R)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (θ : ℝ) (U : Window) (hU : U = ⊤)
    (h : Ω → Fld U) (γ : Ω → Ray) (e : Ω → PlaneRay)
    (hlaw : HasLawOn P (fun x => (e x, reduceField p.r (moveField ⊤ 0 (θ * p.σ) (h x))))
      (entrance p))
    (halign : ∀ᵐ x ∂P, ∃ i : ℤ,
      ((e x).addIndex i).aligned p (moveField ⊤ 0 (θ * p.σ) (h x)) ∧
      γ x = ((e x).addIndex i).sequence) :
    ∀ᵐ x ∂P, ∀ s, Ray.live (around U 0) (γ x) s → Seen R p (h x) (γ x) θ s := by
  subst hU
  simp only [N29_1.moveField_plane_zero] at hlaw halign
  have hPL := N21_3.rayLaw_planeLaw p hp
  have hI : IsEntrance p (entrance p) := N24_5.isEntrance hp
  have hfst : (entrance p).map Prod.fst = p.rayLaw := hI.1.1
  have hgen : ∀ᵐ y ∂entrance p, y.1.generated := by
    have h' : ∀ᵐ f ∂(entrance p).map Prod.fst, f.generated := by
      rw [hfst]
      exact hPL.2.1.mono fun _ h => h.1
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  have hboth : ∀ᵐ y ∂(entrance p), y.1.generated ∧
      (∀ i : ℤ, (y.1.addIndex i).aligned p y.2.rep → ∀ s, AtPlane R p y i s) := by
    filter_upwards [hgen, hall] with y h1 h2
    exact ⟨h1, h2⟩
  rw [← hlaw.2] at hboth
  filter_upwards [ae_of_ae_map hlaw.1 hboth, halign] with x hx hal s _
  obtain ⟨i, hi, hγ⟩ := hal
  obtain ⟨hg, hA⟩ := hx
  have hr0 : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨n, hn⟩ := N21_2.reduce_eq_iff.1
    (N21_2.reduce_rep hr0 (reduceField p.r (shift (h x) (θ * p.σ)))).symm
  have hf := (N24_5Ray.atTip_of_generated hg 0).1
  have hin := N29_1.aligned_add_int hf hi n
  rw [← hn] at hin
  have hs := hA (i + n) hin s
  change Seen R p (reduceField p.r (shift (h x) (θ * p.σ))).rep
    ((e x).addIndex (i + n)).sequence 0 s at hs
  have hseq : ((e x).addIndex (i + n)).sequence = (γ x).addIndex n := by
    rw [hγ, PlaneTurn.sequence_addIndex]
    congr 1
    unfold PlaneRay.addIndex
    congr 1
    funext t
    push_cast
    ring
  rw [hseq, hn, N25_2Pin.shift_shift] at hs
  exact seen_shift (h x) (γ x) θ s n hs

end IGBlueprint.Lib.N28_2
