import IGBlueprint.Lib.N69_1FinCll
import IGBlueprint.Lib.N69_1FinPln
import IGBlueprint.Lib.N69_4FinPla
import IGBlueprint.Lib.N69_4FinGrw
import IGBlueprint.Lib.N40_4FinCts
import IGBlueprint.Lib.N40_4Fin

/-!
# Node 69.1: the plane facts hold almost surely

`plane_ae`: the facts `Pg`, `Sht` for the two walls, and the rays of the three lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_4Fin
open IGBlueprint.Lib.N48_4Fin (sgn)
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.StrictPlan (line)
open IGBlueprint.Lib.N40_4Fin (walls wl_eq ae_origin_line ae_fine_origin wall_off)
open IGBlueprint.Lib.N40_3Fin (wl)
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N69_4Fin (Sht seed_sector)

variable {K θ : ℝ} {u : ℂ} {Tq : Set HField} {Gc : HField → Curve}

/-- The ray of an angle. -/
def ryO (K α : ℝ) (x : WPField (sd (dual K)).r) : PlaneRay :=
  planeVersion (sd (dual K)) (reduceField (sd (dual K)).r (shift x.rep (α * (sd (dual K)).σ)))

/-- **The plane facts at one field.** -/
structure Pf (K : ℝ) (u : ℂ) (Tq : Set HField) (Gc : HField → Curve) (θ : ℝ) (x : WPField (sd (dual K)).r) : Prop where
  pg : Pg K u Tq Gc θ x
  sht : Sht (lo K x) (up K x)
  elo : ∀ r, Complex.exp ((lo K x).pos r) = (ryO K (π/2) x).η r
  eup : ∀ r, Complex.exp ((up K x).pos r) = (ryO K (3*π/2) x).η r
  emd : ∀ r, Complex.exp (md K θ x r) = (ryO K θ x).η r

theorem walls_sht (hK : narrow K) : ∀ᵐ x ∂wpField (sd (dual K)).r, Sht (lo K x) (up K x) ∧
    (∀ r, Complex.exp ((lo K x).pos r) = (ryO K (π/2) x).η r) ∧ ∀ r, Complex.exp ((up K x).pos r) = (ryO K (3*π/2) x).η r := by
  have hp : (sd (dual K)).sector K := seed_sector hK
  have hg := hp.2.2.1
  have hq := N40_2Rep.sector_q_lt hp
  have hrσ : (sd (dual K)).r / (sd (dual K)).σ = 2 * π := by
    rw [div_eq_iff (N40_3Fin.sigma_facts hp).1.ne']; exact N29_11Fin.sd_r (N19_1Cor.dual_flow hK.1)
  have hπ := Real.pi_pos
  have i1 : 3*π/2 - π/2 ∈ Ioo 0 ((sd (dual K)).r / (sd (dual K)).σ) := by rw [hrσ]; constructor <;> linarith
  have i2 : (π/2 + (sd (dual K)).r / (sd (dual K)).σ) - 3*π/2 ∈ Ioo 0 ((sd (dual K)).r / (sd (dual K)).σ) := by rw [hrσ]; constructor <;> linarith
  have hσ := (N40_3Fin.sigma_facts hp).1
  filter_upwards [ae_wls hp, wall_off hg hq i1, wall_off hg hq i2, ae_origin_line hp (π/2), ae_origin_line hp (3*π/2),
    ae_fine_origin hp (π/2 + (sd (dual K)).r / (sd (dual K)).σ)] with h a1 a3 a4 a5 a6 a7
  have e2 : wl (sd (dual K)) (π/2 + (sd (dual K)).r / (sd (dual K)).σ) h.rep = deck 1 ∘ wl (sd (dual K)) (π/2) h.rep := by
    rw [wl_eq a7, wl_eq a5.1, N40_4Fin.originRay_add hσ, (a5.2 1).1]
    funext t
    rw [N29_1.tipLog_addIndex]; simp [deck]
  obtain ⟨m, hm⟩ := N40_4Fin.sector_shift (sd (dual K)) h
  have b1 : (lo K h).pos = deck m ∘ wl (sd (dual K)) (π/2) h.rep := by
    show (sheets (sd (dual K)) (π/2) (originRay (sd (dual K)) (π/2) (sectorField (sd (dual K)) h)).sequence 0).pos = _
    rw [hm, wl_eq a5.1]; exact (a5.2 m).2
  have b2 : (up K h).pos = deck m ∘ wl (sd (dual K)) (3*π/2) h.rep := by
    show (sheets (sd (dual K)) (3*π/2) (originRay (sd (dual K)) (3*π/2) (sectorField (sd (dual K)) h)).sequence 0).pos = _
    rw [hm, wl_eq a6.1]; exact (a6.2 m).2
  rw [e2] at a4
  have b3 : deck 1 ∘ (lo K h).pos = deck m ∘ (deck 1 ∘ wl (sd (dual K)) (π/2) h.rep) := by
    rw [b1]; funext t; simp only [Function.comp_apply, dkk, add_comm]
  have l1 : ProperLine (lo K h).pos := a1.two.lo
  have l2 : ProperLine (up K h).pos := a1.two.up
  have n1 : ∀ {f g : ℝ → ℂ} {u v : ℝ}, (∀ u v : ℝ, u < v → ¬ f '' Icc u v ⊆ range g) → u < v → ¬ (deck m ∘ f) '' Icc u v ⊆ range (deck m ∘ g) :=
    fun h huv => free_deck m (h _ _ huv)
  refine ⟨⟨l1, l2, a1.two.le, a1.two.next, fun x₁ x₂ hx => ?_, fun x₁ x₂ hx => ?_⟩, fun r => ?_, fun r => ?_⟩
  · have h0 : ∀ u v : ℝ, u < v → ¬ (lo K h).pos '' Icc u v ⊆ range (deck (-1) ∘ (up K h).pos) := fun u v huv hc => by
      refine n1 a4.2 huv ?_
      rw [← b3, ← b2]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨r, hr⟩ := hc ⟨t, ht, rfl⟩
      exact ⟨r, by rw [Function.comp_apply, ← hr, Function.comp_apply, dkk, add_neg_cancel, dk0]⟩
    obtain ⟨s, hs, h1, h2⟩ := off_rat l2 (N29_2.properLine_deck l2 (-1)) l1.cont (fun u v huv => ⟨by rw [b1, b2]; exact n1 a3.1 huv, h0 u v huv⟩) hx
    exact ⟨s, hs, h1, h2⟩
  · obtain ⟨s, hs, h1, h2⟩ := off_rat l1 (N29_2.properLine_deck l1 1) l2.cont
      (fun u v huv => ⟨by rw [b1, b2]; exact n1 a3.2 huv, by rw [b3, b2]; exact n1 a4.1 huv⟩) hx
    exact ⟨s, hs, h1, h2⟩
  · rw [b1, Function.comp_apply, exp_deck, wl_eq a5.1]; refine (a5.1.exp r).trans ?_; rfl
  · rw [b2, Function.comp_apply, exp_deck, wl_eq a6.1]; refine (a6.1.exp r).trans ?_; rfl

/-- **The plane facts.** -/
theorem plane_ae (hK : narrow K) (hθ : θ ∈ strictAngles) (hTq : ∀ᵐ g ∂(gapHeights (dual K)).law, sgn K g ∈ Tq) (hG : Measurable Gc)
    (hGa : ∀ᵐ g ∂(gapHeights (dual K)).law, (∀ T : OwnTest, ((gst (dual K) g).run (dual K) [(θ, T)]).past.finish = pole →
      ((gst (dual K) g).run (dual K) [(θ, T)]).past = Gc g) ∧ ∀ D F, wayG D K F (held θ) (sgn K g) = Gc g) :
    ∀ᵐ x ∂wpField (sd (dual K)).r, Pf K u Tq Gc θ x := by
  have hp : (sd (dual K)).sector K := seed_sector hK
  have hS : (Sl u).Countable := countable_range _
  have h1 := plnStep N40_4Fin.n40_4_rep hθ hp hS hG (Φ := fun g => (∀ D F, wayG D K F (held θ) (sgn K g) = Gc g) ∧ sgn K g ∈ Tq)
    (hGa.mp (hTq.mono fun g a b => ⟨b.2, a⟩)) (hGa.mono fun g a => a.1)
  filter_upwards [h1, walls_sht hK, ae_of_ae_map (aem_walls hp) (ae_gd hp), N40_4Fin.shapeStep K _ hp,
    ae_fct N40_3Fin.n40_3_rep hp (one_valid hθ)] with x a1 a2 a3 a4 ⟨a5, m, a6, a7, a8⟩
  refine ⟨⟨a3, fun U hU => ?_, ⟨a5.line, a5.lo, a5.up, fun x₁ x₂ hx => ?_⟩, a1⟩, a2.1, a2.2.1, a2.2.2, fun r => ?_⟩
  · obtain ⟨j, h1, h2, h3⟩ := a4.2.2.2.2.1 U hU
    exact ⟨j, h1, h2, h3, (a4.2.2.2.2.2.2 hK.2).2 U hU⟩
  · obtain ⟨s, hs, h1, h2⟩ := off_rat a2.1.la a2.1.lc a5.line.cont a5.free hx
    exact ⟨s, hs, h1, h2⟩
  · refine (a5.exp r).trans ?_
    rw [a7]; rfl

end IGBlueprint.Lib.N69_1Fin
