import IGBlueprint.Lib.N72_8FinRraFrs
import IGBlueprint.Lib.N72_8FinRidDefs
import IGBlueprint.Lib.N62_8FinPrDet
import IGBlueprint.Lib.N43_2FinAsm
import IGBlueprint.Lib.N47_2FinSliPer

/-!
# Node 72.8: `RayRid`

`ray_disc`, `ray_led`: a ray is led by a strand at EVERY visit: at a visit which is not fresh, another ray of the shadow list follows it with a fresh visit, as in
`N66_1Fin.ray_seat`. `rayRid`: **a simple curve which runs along a ray of the half-plane rides.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

namespace Rra

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier shadow_any exists_disc2)

variable {k : ℝ} {C : Set Sample} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The visits in one disc.** -/
theorem ray_disc (hk : flowing k) (hC : Carrier k C) (hP : IsProbabilityMeasure P) {b : Background} (hb : b.fits (sd k)) {z₀ : ℂ} {θ₀ : ℝ}
    {h : Ω → Fld b.U} {γ₀ : Ω → Ray} (hh : HasLawOn P h b.law) (hs₀ : RaySample b (sd k) P z₀ θ₀ h γ₀)
    {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hqU : closedBall q ρ ⊆ points b.U) (h₀ : z₀ ∉ ball q ρ) :
    ∀ᵐ x ∂P, ∀ s ∈ (Passage.ray b.U z₀ (γ₀ x) k θ₀).I, (Passage.ray b.U z₀ (γ₀ x) k θ₀).pos s ∈ ball q (ρ / 2) →
      Led C k (h x) (Passage.ray b.U z₀ (γ₀ x) k θ₀) s := by
  obtain ⟨n, hn⟩ := shadow_any hk hP hb hh hs₀ hρ hqU h₀ Ω
  suffices H : ∀ n₀, ∀ᵐ x ∂P, n x = n₀ → ∀ s ∈ (Passage.ray b.U z₀ (γ₀ x) k θ₀).I,
      (Passage.ray b.U z₀ (γ₀ x) k θ₀).pos s ∈ ball q (ρ / 2) → Led C k (h x) (Passage.ray b.U z₀ (γ₀ x) k θ₀) s from
    (ae_all_iff.2 H).mono fun x hx => hx _ rfl
  intro n₀
  obtain ⟨W₀, S₀, _, _, J₀, Z₀, Y₀, Λ₀, c₀, w₀, g₀, δ₀, H₀⟩ := hn n₀ P id measurable_id Measure.map_id
  have p₀ := H₀.prob
  have l₀ := H₀.probΛ
  set O := ballWin q (ρ / 2) with hO
  have F₀ := ae_all_iff.2 fun i => ae_of_ae_map H₀.mY.aemeasurable
    (H₀.snd.ae_le (ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 H₀.fits (H₀.ray i)))
  have key := ae_all_iff.2 fun i₀ : ℕ => ae_all_iff.2 fun q' : ℚ × ℚ => ae_all_iff.2 fun r : ℚ =>
    ae_all_iff.2 fun N₀ : ℤ => ae_all_iff.2 fun hr : 0 < (r : ℝ) =>
    ae_all_iff.2 fun e : ballWin (ratC q') r ≤ O => ae_all_iff.2 fun u₀ : w₀ i₀ ∉ ball (ratC q') r =>
      ae_of_ae_map H₀.mY.aemeasurable (H₀.snd.ae_le (fresh_sheet hk hC l₀ (l := discSheet (w₀ i₀) (ratC q') N₀)
        ⟨good hk, rfl, H₀.fits, H₀.law, H₀.ray i₀, e.trans H₀.le, discSheet_over hr u₀ N₀⟩))
  refine (H₀.back _ ?_).mono fun x ⟨e, he, h1⟩ => he ▸ h1
  filter_upwards [F₀, H₀.field, H₀.near, key] with e f₀ v₀ near₀ hK k₀ s hs hsD
  have hsO : (Passage.ray b.U z₀ (γ₀ (Z₀ e)) k θ₀).pos s ∈ points O := by rw [hO, points_ball]; exact hsD
  obtain ⟨i₀, s', T₀, fr₀⟩ := near₀ k₀ s hs hsO
  have x₀ : (Passage.ray b.U z₀ (γ₀ (Z₀ e)) k θ₀).pos s ≠ w₀ i₀ := T₀.pos ▸ Fine.ray_ne (f₀ i₀) T₀.hb k θ₀
  obtain ⟨q', r, hr, r1, r2, -, r4⟩ := exists_disc2 O.isOpen hsO x₀ x₀
  have r5 : ballWin (ratC q') r ≤ O := fun y hy => r1 (ball_subset_closedBall (by rw [← points_ball]; exact hy))
  have r6 : (Passage.ray b.U z₀ (γ₀ (Z₀ e)) k θ₀).pos s ∈ points (ballWin (ratC q') r) := by
    rw [points_ball]; exact ball_subset_ball (by linarith) r4
  have y₀ : (Passage.ray c₀.U (w₀ i₀) (δ₀ (Y₀ e) i₀) k θ₀).pos s' ∈ points (ballWin (ratC q') r) := T₀.pos ▸ r6
  obtain ⟨N₀, hN₀⟩ := exists_marked hr r2 (f₀ i₀) T₀.hb (by rw [Fine.ray_atPoint (f₀ i₀) T₀.hb k θ₀]; exact y₀) 0
  have hOU : O ≤ b.U := fun y hy => hqU (by
    have : y ∈ ball q (ρ / 2) := by rw [← points_ball]; exact hy
    exact ball_subset_closedBall (ball_subset_ball (by linarith) this))
  have E₀ : restrictField (ballWin (ratC q') r) (g₀ (Y₀ e)) = restrictField (ballWin (ratC q') r) (h (Z₀ e)) := by
    rw [← restrict_restrict r5 H₀.le, v₀ k₀, restrict_restrict r5 hOU]; rfl
  have L := hK i₀ q' r N₀ hr r5 r2 0 s' fr₀ y₀ hN₀
  rw [flow_field hk.1, E₀] at L
  exact (L.up (r5.trans hOU)).twin T₀

/-- **A ray is led by a strand at all its visits.** -/
theorem ray_led (hk : flowing k) (hC : Carrier k C) (hP : IsProbabilityMeasure P) {b : Background} (hb : b.fits (sd k)) {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hh : HasLawOn P h b.law) (hr : RaySample b (sd k) P z θ h γ) :
    ∀ᵐ x ∂P, Fine (around b.U z) (γ x) ∧ ∀ s ∈ (Passage.ray b.U z (γ x) k θ).I, Led C k (h x) (Passage.ray b.U z (γ x) k θ) s := by
  have hF := ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 (good hk) hk.2 hb hr
  have hD := ae_all_iff.2 fun q : ℚ × ℚ => ae_all_iff.2 fun ρ : ℚ =>
    ae_all_iff.2 fun hρ : 0 < (ρ : ℝ) => ae_all_iff.2 fun hq : closedBall (ratC q) ρ ⊆ points b.U =>
    ae_all_iff.2 fun h₀ : z ∉ ball (ratC q) ρ => ray_disc hk hC hP hb hh hr hρ hq h₀
  filter_upwards [hF, hD] with x hx hd
  refine ⟨hx, fun s hs => ?_⟩
  have h1 : (Passage.ray b.U z (γ x) k θ).pos s ∈ points b.U := by
    obtain ⟨n, h1, -, h2⟩ := hx.at_live hs
    have h3 := hx.walks.inside n s h1
    rw [← h2 s le_rfl] at h3
    rw [show (Passage.ray b.U z (γ x) k θ).pos s = _ from hx.pos_eq hs]
    exact N25_1Fin.mem_around.1 h3
  obtain ⟨q, ρ, hρ, h2, h3, -, h5⟩ := exists_disc2 b.U.isOpen h1 (Fine.ray_ne hx hs k θ) (Fine.ray_ne hx hs k θ)
  exact hd q ρ hρ h2 h3 s hs h5

end Rra

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Germ Germ.trans)

/-- **R3: a curve which runs along a ray rides.** -/
theorem rayRid : RayRid := by
  intro K hK C hC θ b hb z hz
  have hk := N47_2Fin.dual_flowing hK
  have hP := N43_2Fin.isProb_law hk hb
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right N43_1Fin.half_greenian.2.1
  have hR := (N43_2Fin.version (θ := θ) hk hb hz).2
  filter_upwards [Rra.ray_led hk hC.carrier hP (N43_1Fin.half_fits hb) (h := id) ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩ hR]
    with h ⟨hx, hL⟩ A _ t ht ⟨τ, hτ, hA⟩
  have hpa : N28_2Fin.IsPath (Passage.ray hWin z (halfRay (dual K) θ b z h) (dual K) θ) := hx.isPath
  obtain ⟨d, hd, h1, -⟩ := hpa.arc τ hτ
  have hG : Germ (N43_2Fin.Xr (dual K) θ b z h) (Passage.ray hWin z (halfRay (dual K) θ b z h) (dual K) θ).pos τ τ :=
    ⟨d, hd, id, rfl, continuousOn_id, strictMonoOn_id, fun r hr => N43_1Fin.ray_pos_eq hx (h1 hr)⟩
  refine Rra.rides_of_led ht ?_ (Germ.trans hA hG) (hL τ hτ)
  show -θ * (Seed.flow (dual K) 0 0).σ - ((0 : ℤ) : ℝ) * _ = _
  simp [Seed.flow, Seed.σ]

end IGBlueprint.Lib.N72_8Fin
