import IGBlueprint.Lib.N28_2FinOne

/-!
# Node 28.2, first clause, for all discs and sheets at once
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_6Fin

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The first clause of node 28.2 for any sample**, from the frozen 22.1, 23.1, 27.5 and from
`Persistence` and `ConicalHelpers`. -/
theorem reps_ae (h22 : Frozen22_1) (h23 : Frozen23_1) (h275 : Frozen27_5) {p : Seed}
    (hp : p.good) (hk : p.q < 4) (hρ : p.ρ < avoid p.q) (hPe : Persistence p.q)
    (hCo : ConicalHelpers p.q) {b : Background} (hb : b.fits p) {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hh : HasLawOn P h b.law)
    (hs : RaySample b p P 0 θ h γ) {z : ℕ → ℂ} (hz : denseList b.U z) {B : HelperTest}
    (hB : typicalHelper p.q B) :
    ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U 0) (γ x) s →
      ∀ j : ℤ, helperAt (h x) (γ x) p θ s j z B := by
  have h1 : ∀ᵐ x ∂P, ∀ (q : ℚ × ℚ) (ρ : ℚ) (N j : ℤ), 0 < (ρ : ℝ) →
      Metric.closedBall (ratC q) ρ ⊆ points b.U → 0 ∉ Metric.ball (ratC q) ρ →
      ∀ s ∈ Alive (around b.U 0) (γ x), (discSheet 0 (ratC q) N).marked b.U (γ x) s j →
      (Passage.fromRay b.U 0 (γ x) p θ j).pos s ∈ Metric.ball (ratC q) (ρ / 4) →
      ∃ i, HelperIn (h x) (γ x) p θ s j B (ballWin (ratC q) ρ) (ballWin (ratC q) (ρ / 2))
        (discSheet 0 (ratC q) N) (z i) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ae_all_iff.2 fun N => ae_all_iff.2 fun j => ?_
    by_cases hc : 0 < (ρ : ℝ) ∧ Metric.closedBall (ratC q) ρ ⊆ points b.U ∧
        0 ∉ Metric.ball (ratC q) ρ
    · filter_upwards [local_reps h22 h23 h275 hp hk hρ hPe hCo hb hh hs hz hB hc.1 hc.2.1 hc.2.2 N j]
        with x hx _ _ _ using hx
    · exact ae_of_all _ fun x a1 a2 a3 => absurd ⟨a1, a2, a3⟩ hc
  filter_upwards [h1, ae_fine h22 h23 hp hk hb hs] with x hx hf s hs' j
  have hsA : s ∈ Alive (around b.U 0) (γ x) := hs'
  have e1 := hf.pos_eq (p := p) (θ := θ) (j := j) hsA
  have hxU : (Passage.fromRay b.U 0 (γ x) p θ j).pos s ∈ points b.U := by
    rw [e1]
    refine (points_around' b.U 0).1 ?_
    obtain ⟨n, hn⟩ := hsA
    rw [(hf.walks.read hn).2]
    exact hf.walks.inside n s hn
  have hx0 : (Passage.fromRay b.U 0 (γ x) p θ j).pos s ≠ 0 := by
    rw [e1, add_zero]; exact hf.ne_zero hsA
  obtain ⟨q, ρ, hρ0, hqU, hq0, hq⟩ := exists_ratball4 b.U.isOpen hxU hx0
  obtain ⟨N, hN⟩ := exists_marked hρ0 hq0 hf hsA (by
    rw [points_ball, hf.atPoint_eq (p := p) (θ := θ) (j := j) hsA]
    exact Metric.ball_subset_ball (by linarith) hq) j
  obtain ⟨i, hi, y, hy, hyf, r, t, u, v, c1, c2, c3, c4, c5, c6⟩ := hx q ρ N j hρ0 hqU hq0 s hsA hN hq
  obtain ⟨g1, -, g3⟩ := disc_facts (q := ratC q) hρ0
  exact ⟨ballWin (ratC q) ρ, ballWin (ratC q) (ρ / 2), discSheet 0 (ratC q) N, i, g1, g3,
    inside_window hqU, inside_disc (by linarith), (disc_facts (half_pos hρ0)).2.2, rfl,
    discSheet_over hρ0 hq0 N, hN, hi, y, hy, hyf, r, t, u, v, c1, c2, c3, c4, c5, c6⟩

/-- **The first clause of node 28.2.** -/
theorem represents (h22 : Frozen22_1) (h23 : Frozen23_1) (h275 : Frozen27_5) {p : Seed}
    (hp : p.good) (hk : p.q < 4) (hρ : p.ρ < avoid p.q) (hPe : Persistence p.q)
    (hCo : ConicalHelpers p.q) : representsReturns p := by
  intro b hb P θ hP hl hs z hz B hB
  exact reps_ae h22 h23 h275 hp hk hρ hPe hCo hb ⟨measurable_fst.aemeasurable, hl⟩ hs hz hB

end IGBlueprint.Lib.N28_2Fin
