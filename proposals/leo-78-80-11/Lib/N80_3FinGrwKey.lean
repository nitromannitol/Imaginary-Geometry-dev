import IGBlueprint.Lib.N80_3FinGrwStr
import IGBlueprint.Lib.N24_2FinCap
import IGBlueprint.Lib.N24_2_Clock
import IGBlueprint.Lib.RadSewB
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N28_1FinGood
import IGBlueprint.Lib.N23_1CoverTip

/-!
# Node 80.3, `GrowStep`: tips in the disk and points of the strip

`key`: a point `ζ` of the closed disk and a point `w` of the left side which read the same point: both are inside or both on the edge, and
inside `ζ` is the disk coordinate of `w`.
`dom_eq`: two hulls with the same interior tips have the same domain.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical NNReal

namespace IGBlueprint.Lib.N80_3Fin.Grw

open IGBlueprint IGBlueprint.Lib
open Clk Edg

/-- `ζ` and `w` read the same point of the sphere. -/
def Same (I : AnnularCut) (e : PlaneRay) (ζ w : ℂ) : Prop :=
  ζ ∈ closure D ∧ w.re ∈ Ico 0 I.modulus ∧ e.inv I.time (pt ζ) = I.logPoint w

/-- The disk coordinate. -/
def E (Θ : ℂ → ℂ) (w : ℂ) : ℂ := Complex.exp (Complex.I * Θ w)

variable {I : AnnularCut} {e : PlaneRay} {Θ : ℂ → ℂ} {θ : ℝ → ℝ}

theorem norm_E (w : ℂ) : ‖E Θ w‖ = Real.exp (-(Θ w).im) := by
  unfold E; rw [Complex.norm_exp]; simp

theorem E_closure (S : StripC I e Θ θ) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus) : E Θ w ∈ closure D := by
  rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_E]
  exact Real.exp_le_one_iff.2 (by linarith [S.im w hw])

theorem E_mem (S : StripC I e Θ θ) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus) : E Θ w ∈ D ↔ 0 < w.re := by
  rw [show D = Metric.ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff, norm_E, Real.exp_lt_one_iff, neg_lt_zero]
  constructor
  · intro h
    refine lt_of_le_of_ne hw.1 fun h0 => ?_
    have h1 : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [← h0]
    rw [h1, S.edge, Complex.ofReal_im] at h
    exact lt_irrefl _ h
  · exact fun h => lt_of_le_of_ne (S.im w hw) fun h0 => h.ne' (S.im0 w hw h0.symm)

section
variable (hI : I.marked) (he : e.generated) (hst : I.stub = e.prefixTo I.time) (S : StripC I e Θ θ)
include hI he hst S

theorem key {ζ w : ℂ} (h : Same I e ζ w) : (ζ ∈ D ↔ 0 < w.re) ∧ (ζ ∈ D → ζ = E Θ w) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hrd := (rec_disk he I.time).1
  have hread : e.inv I.time (pt (E Θ w)) = I.logPoint w := S.read w h2
  have hbij := hrd.1.2.2.1
  have hpos : ζ ∈ D → 0 < w.re := fun hζ => by
    refine lt_of_le_of_ne h2.1 fun h0 => ?_
    have h4 : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [← h0]
    have h5 := edge_fill hI w.im
    rw [← h4, fill_eq he hst, ← h3] at h5
    exact h5 (hbij.mapsTo ⟨ζ, hζ, rfl⟩)
  refine ⟨⟨hpos, fun hw => ?_⟩, fun hζ => ?_⟩
  · by_contra hζ
    have h4 := (E_mem S h2).2 hw
    have h5 : ‖ζ‖ = 1 := by
      rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at h1
      exact le_antisymm h1 (not_lt.1 fun h => hζ (mem_ball_zero_iff.2 h))
    refine N79_Arms.boundary_off hrd h5 (mem_ball_zero_iff.1 h4) ?_ (h3.trans hread.symm)
    rw [hread]
    exact region_ne_pole hI.1 (((ext_map hI).1.2.2.1.mapsTo ⟨_, ring_mem (I := I) (w := w) ⟨hw, h2.2⟩, rfl⟩).1)
  · have h4 := (E_mem S h2).2 (hpos hζ)
    exact OnePoint.coe_injective (hbij.injOn ⟨ζ, hζ, rfl⟩ ⟨_, h4, rfl⟩ (h3.trans hread.symm))

/-- Two families of points which read the same points have the same interior points in the disk. -/
theorem same_sets {ι κ : Type*} {A : Set ι} {B : Set κ} {T : ι → ℂ} {c : κ → ℂ} (h1 : ∀ a ∈ A, ∃ b ∈ B, Same I e (T a) (c b))
    (h2 : ∀ b ∈ B, ∃ a ∈ A, Same I e (T a) (c b)) : T '' A ∩ D = (fun b => E Θ (c b)) '' B ∩ D := by
  ext z
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hz⟩
    obtain ⟨b, hb, h⟩ := h1 a ha
    exact ⟨⟨b, hb, ((key hI he hst S h).2 hz).symm⟩, hz⟩
  · rintro ⟨⟨b, hb, rfl⟩, hz⟩
    obtain ⟨a, ha, h⟩ := h2 b hb
    have h3 := (key hI he hst S h).1.2 ((E_mem S h.2.1).1 hz)
    exact ⟨⟨a, ha, (key hI he hst S h).2 h3⟩, hz⟩

end

/-- Hulls with the same interior tips. -/
theorem dom_eq {W W' : Angle} {s t : ℝ≥0} (h : diskGenerated W s) (h' : diskGenerated W' t)
    (hs : radialTip W '' Icc 0 s ∩ D = radialTip W' '' Icc 0 t ∩ D) : radialDomain W s = radialDomain W' t := by
  have h1 : ∀ T : Set ℂ, D \ T = D \ (T ∩ D) := fun T => by ext z; simp
  rw [h.2.2.2.2.2, h'.2.2.2.2.2, h1, hs, ← h1]

theorem tip_closure {W : Angle} (hW : Continuous W) {s : ℝ≥0} (h : diskGenerated W s) : radialTip W s ∈ closure D := by
  refine RadSew.radialInv_mem_closure hW h.1 ?_
  rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
  unfold cis; exact (Complex.norm_exp_ofReal_mul_I _).le

end IGBlueprint.Lib.N80_3Fin.Grw
