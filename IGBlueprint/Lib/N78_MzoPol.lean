import IGBlueprint.Lib.N78_MzoRid
import IGBlueprint.Lib.N78_MzoStp
import IGBlueprint.Lib.N78_Mvr
import IGBlueprint.Lib.N78_MyuMea
import IGBlueprint.Lib.N78_MyuJoi

/-!
# Node 78.1: `PoleFarStep`

`along_line`: a seed line to the pole is in the half plane, so a run along it has no contact with the wall. `far_off`: the values on all runs, for one ray with banks and `Tail`.
`ae_sit`: the harmonic part of a record of the ray has the banks of the ray. `poleFarStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm IGBlueprint.Lib.N78_Mvr
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N78_Mva (Rec)

attribute [-instance] IGBlueprint.curveTopology

variable {z : ℂ} {γ : Ray} {c : Curve} {k θ : ℝ} {μ : ℂ → ℝ}

/-- A run along a line to the pole has no contact with the wall. -/
theorem along_line (h : Wlk z γ c pole) (hz : z ∈ H) {φ : ℂ → ℂ} {τ : ℝ → ℝ} {s t : ℝ} (hA : N78_Mzd.Along φ c τ s t) : E3.OnLine φ c τ s t := by
  refine ⟨hA.1, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hA.2 x hx
  refine ⟨?_, h1, h2⟩
  rcases h1.1.eq_or_lt with h3 | h3
  · have h4 : c.run 0 = pt z := h.start
    rw [← h3, h4] at h2
    exact OnePoint.coe_injective h2 ▸ hz
  rcases h1.2.eq_or_lt with h5 | h5
  · have h4 : c.run 1 = pole := h.finish
    rw [h5, h4] at h2
    exact absurd h2 (OnePoint.coe_ne_infty _)
  · obtain ⟨y, hy, h4⟩ := h.open_sub ⟨τ x, ⟨h3, h5⟩, rfl⟩
    rw [← h2] at h4
    exact OnePoint.coe_injective h4 ▸ hy

/-- **The values on all runs along one ray to the pole.** -/
theorem far_off (hz : z ∈ H) (h : Wlk z γ c pole) (hS : Sit k θ z γ (H \ c.finiteTrace) μ) (hE : Tail k θ z γ) : FarOff k μ c θ fun _ => True := by
  intro φ a hd hi hm hl s' t' m hst' hφ' hw _ s t hst hφ τ hA
  have hp := frontier_off h.front
  have hoff : ∀ y ∈ H, φ y ≠ z ∧ ∀ u ∈ Alive (around hWin z) γ, φ y ≠ N43_1Fin.pos hWin z γ u := fun y hy =>
    ⟨fun h0 => (hm hy).2 ((h.trace _).2 (Or.inr (Or.inl (congrArg pt h0)))), fun u hu h0 => (hm hy).2 ((h.trace _).2 (Or.inr (Or.inr ⟨u, hu, congrArg pt h0⟩)))⟩
  have c1 : Cht z γ φ s t := ⟨h.fine, hd, hi, hoff, hφ⟩
  have c2 : Cht z γ φ s' t' := ⟨h.fine, hd, hi, hoff, hφ'⟩
  have hmH : MapsTo φ H H := fun x hx => (hm hx).1
  have hO := along_line h hz hA
  refine ⟨fun hmo => ?_, fun hmo => ?_⟩
  · obtain ⟨r, hr⟩ := exists_time (d := .left) h hp hO fun x hx y hy hxy => hmo hx hy hxy
    refine ⟨fun ho x hx => ?_, fun ho x hx => ?_⟩
    · have h4 := pole_val hz hS hE c1 c2 hm hmH hl hr hst hst' hw (Or.inl ho) x hx
      have e : vl k θ .left (m - (if t ≤ s' then 1 else 0) + Side.left.select 0 1) = -lam k - θ * chi k - 2 * π * chi k * (m : ℝ) := by
        rw [ite_eq_right (by linarith : ¬ t ≤ s')]
        show -lam k - θ * chi k - ((m - 0 + 0 : ℤ) : ℝ) * (2 * π * chi k) = _
        push_cast; ring
      rw [e] at h4; exact h4
    · have h4 := pole_val hz hS hE c1 c2 hm hmH hl hr hst hst' hw (Or.inr ho) x hx
      have e : vl k θ .left (m - (if t ≤ s' then 1 else 0) + Side.left.select 0 1) = -lam k - θ * chi k - 2 * π * chi k * ((m : ℝ) - 1) := by
        rw [ite_eq_left ho]
        show -lam k - θ * chi k - ((m - 1 + 0 : ℤ) : ℝ) * (2 * π * chi k) = _
        push_cast; ring
      rw [e] at h4; exact h4
  · obtain ⟨r, hr⟩ := exists_time (d := .right) h hp hO fun x hx y hy hxy => hmo hy hx hxy
    refine ⟨fun ho x hx => ?_, fun ho x hx => ?_⟩
    · have h4 := pole_val hz hS hE c1 c2 hm hmH hl hr hst hst' hw (Or.inl ho) x hx
      have e : vl k θ .right (m - (if t ≤ s' then 1 else 0) + Side.right.select 0 1) = lam k - θ * chi k - 2 * π * chi k * ((m : ℝ) + 1) := by
        rw [ite_eq_right (by linarith : ¬ t ≤ s')]
        show lam k - θ * chi k - ((m - 0 + 1 : ℤ) : ℝ) * (2 * π * chi k) = _
        push_cast; ring
      rw [e] at h4; exact h4
    · have h4 := pole_val hz hS hE c1 c2 hm hmH hl hr hst hst' hw (Or.inr ho) x hx
      have e : vl k θ .right (m - (if t ≤ s' then 1 else 0) + Side.right.select 0 1) = lam k - θ * chi k - 2 * π * chi k * (m : ℝ) := by
        rw [ite_eq_left ho]
        show lam k - θ * chi k - ((m - 1 + 1 : ℤ) : ℝ) * (2 * π * chi k) = _
        push_cast; ring
      rw [e] at h4; exact h4

/-- **The harmonic part of a record of a ray has the banks of the ray.** -/
theorem ae_sit {q : ℝ} {w : Word} (hq : flowing q) (hz : z ∈ H) {g : Ray → ℂ → ℝ}
    (R : Rec (w.field q) (seedLine q w z θ) (fun γ => (curveOf z γ).finiteTrace) g) :
    ∀ᵐ h ∂w.field q, Sit q θ z (halfRay q θ (N7_1H.stepsOf q w) z h) (H \ (halfPath q θ (N7_1H.stepsOf q w) z h).finiteTrace) (g (seedLine q w z θ h)) := by
  set b := N7_1H.stepsOf q w with hbd
  have hb : b.valid := N7_1H.stepsOf_valid q w
  have hlaw : b.law = w.field q := N43_2Fin.law_stepsOf w
  have hsl : seedLine q w z θ = halfRay q θ b z := N78_Myu.line_ray hz
  obtain ⟨M, hM, hMh, -, hC⟩ := exists_mean (θ := θ) hq hb hz
  have hB := ae_bnk (θ := θ) hq hb hz hMh hC
  rw [hlaw] at hM hB
  rw [← hsl] at hM
  have hEq := mean_eq R hM fun h => ⟨((run q θ b z).complement h).isOpen, complement_le h⟩
  filter_upwards [hB, hEq, R.harm, R.int, N78_Mco.seedCurve_eq (w := w) (θ := θ) hq hz] with h h2 h5 h6 h7 h8
  have hc : curveOf z (seedLine q w z θ h) = halfPath q θ b z h := by rw [h8, N78_Mpk.seedCurve_eq hz]
  rw [hc] at h6
  have hm : ∀ y ∈ H \ (halfPath q θ b z h).finiteTrace, hvalue (M h) y = g (seedLine q w z θ h) y := fun y hy => by
    rw [← h5]
    exact N26_2.hvalue_eq (hc ▸ R.opens (seedLine q w z θ h)) sdiff_subset h6 (fun φ _ => N25_2.regular_apply h7 φ) hy
  refine ⟨hq, fun u hu => ?_⟩
  obtain ⟨e, he, hR, hbk⟩ := h2 u hu
  exact ⟨e, he, hR, bnk_congr hm hbk⟩

/-- **A seed line which is joined with the boundary line and ends at the pole.** -/
theorem poleFarStep : PoleFarStep := by
  intro q w z hq hw hz g R
  have hb : (N7_1H.stepsOf q w).valid := N7_1H.stepsOf_valid q w
  have g1 := N79_1FedMrg.ae_turns hq hb (N78_Mom.ready_steps hq hw)
  have g2 := N78_MwkLand.ae_good hq hb hz
  have g3 := ae_wlk (θ := 0) hq hb hz
  rw [N78_Mom.law_eq] at g1 g2 g3
  filter_upwards [ae_sit hq hz R, ae_ride hq hw hz, g1, g2, g3, N78_Mom.ae_chordX hq hw, N78_Mco.seedCurve_eq (w := w) (θ := 0) hq hz]
    with h h1 h2 ⟨S, hS⟩ hG ⟨y, hW⟩ hX h8 hJ hf
  have hc : curveOf z (seedLine q w z 0 h) = halfPath q 0 (N7_1H.stepsOf q w) z h := by rw [h8, N78_Mpk.seedCurve_eq hz]
  have hc' : seedCurve q w z 0 h = halfPath q 0 (N7_1H.stepsOf q w) z h := congrFun (N78_Mpk.seedCurve_eq hz) h
  rw [N65_1Fin.ArmS.line_zero hq.1 hw.1] at hS
  obtain ⟨s₀, ψ, hR⟩ := h2 (hJ.merged hX.1) hf
  obtain rfl : y = pole := hW.finish.symm.trans (hc' ▸ hf)
  rw [hc]
  exact far_off hz hW h1 (tail_of hq hG hS hR)

end IGBlueprint.Lib.N78_Mzo
