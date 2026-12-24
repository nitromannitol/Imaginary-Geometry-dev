import IGBlueprint.Lib.N40_4FinRd
import IGBlueprint.Lib.N40_4FinShp

/-!
# Node 40.4: the contacts of the two walls, if the period is larger than the width of the sector

`contact_wide`: `ContactStep` for `π σ < r`, from the fibres over the lower wall.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_3Fin (wl exists_wall of_plaw sigma_facts)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt planeVersion_spec)
open IGBlueprint.Lib.N22_1Fin (rayDecode RayPath)
open IGBlueprint.Lib.N29_15Fin (from_fibres)

variable {p : Seed} {K : ℝ}

theorem wl_of_seq {α : ℝ} {h : PlaneField} {e : PlaneRay} {j : ℤ} (he : Fine e)
    (hs : (originRay p α h).sequence = (e.addIndex j).sequence) : wl p α h = deck j ∘ e.tipLog := by
  unfold wl
  rw [hs, (sheet_line (he.addIndex j) p α 0).2.1, N29_5Fin.deck_zero_comp]
  funext t; exact N29_1.tipLog_addIndex j t

/-- **A property of the contacts of two origin rays from the fibres over the first one.** -/
theorem two_walls (hp : p.good) (hk : p.q < 4) {α β : ℝ} (hαβ : β - α ∈ Ioo 0 (p.r / p.σ)) {A : PlaneRay → Prop}
    {ψ : ℂ → ℝ} (hψ : Continuous ψ) (hre : ∀ (j : ℤ) z, ψ (deck j z) = ψ z) (yes : Prop)
    (hF : ∀ (a : RayPath) (κ : Measure N29_8Plane.Fib), A (rayDecode a) →
      FibreData κ p α β (rayDecode a) (fun y => rayDecode y.1) (fun y => y.2.1) (fun t y => y.2.2 t) →
        ∀ᵐ y ∂κ, (yes ↔ (a, y.1) ∈ Rd ψ))
    (hA : ∀ᵐ h ∂wpField p.r, ∀ e : PlaneRay, Fine e → (∃ j : ℤ, (originRay p α h.rep).sequence = (e.addIndex j).sequence) → A e) :
    ∀ᵐ h ∂wpField p.r, (yes ↔ ∃ s u, wl p β h.rep u = wl p α h.rep s ∧ ψ (wl p α h.rep s) ≤ 0) := by
  choose S hS using fun α => exists_wall hp hk α
  have := isProb_plaw hp
  have hγ : Measurable fun h : PlaneField => (![S α h, S β h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact (hS α).1.meas
      · exact (hS β).1.meas
  have hg : conicPair p (plaw p) ![α, β] id fun h => ![S α h, S β h] :=
    ⟨fits_conic hp, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact (hS α).1.sample
      · exact (hS β).1.sample, indep_graph measurable_id hγ⟩
  obtain ⟨e, j, Sm⟩ := exists_smp hp hk hg
  have hm : MeasurableSet {z : RayPath × RayPath | ¬ (yes ↔ z ∈ Rd ψ)} := by
    have h := measurable_Rd hψ
    by_cases hy : yes
    · rw [show {z : RayPath × RayPath | ¬ (yes ↔ z ∈ Rd ψ)} = (Rd ψ)ᶜ from by ext z; simp [hy]]; exact h.compl
    · rw [show {z : RayPath × RayPath | ¬ (yes ↔ z ∈ Rd ψ)} = Rd ψ from by ext z; simp [hy]]; exact h
  have h1 := from_fibres Sm (show (![α, β] : Fin 2 → ℝ) 1 - (![α, β] : Fin 2 → ℝ) 0 ∈ _ from hαβ) (A := A) hm
    fun a κ h2 F => (hF a κ h2 F).mono fun y h3 h4 => h4 h3
  filter_upwards [of_plaw hp h1, of_plaw hp Sm.nice, of_plaw hp Sm.seq, (hS α).2, (hS β).2, hA] with h a1 a2 a3 a4 a5 a6
  have s0 : (originRay p α h.rep).sequence = ((e h.rep 0).addIndex (j h.rep 0)).sequence := a4 ▸ a3 0
  have s1 : (originRay p β h.rep).sequence = ((e h.rep 1).addIndex (j h.rep 1)).sequence := a5 ▸ a3 1
  obtain ⟨s, t, e1, e2, h2⟩ := a1 (a6 _ (a2 0).2 ⟨_, s0⟩)
  have f1 : Fine (rayDecode s) := e1 ▸ (a2 0).2
  have f2 : Fine (rayDecode t) := e2 ▸ (a2 1).2.addIndex _
  have h3 : yes ↔ (s, t) ∈ Rd ψ := not_not.1 h2
  rw [h3, mem_Rd hψ f1 f2, wl_of_seq (a2 0).2 s0, wl_of_seq (a2 1).2 s1]
  refine exists_congr fun v => exists_congr fun u => ?_
  show (rayDecode t).tipLog u = (rayDecode s).tipLog v ∧ ψ ((rayDecode s).tipLog v) ≤ 0 ↔
    deck (j h.rep 1) ((e h.rep 1).tipLog u) = deck (j h.rep 0) ((e h.rep 0).tipLog v) ∧
      ψ (deck (j h.rep 0) ((e h.rep 0).tipLog v)) ≤ 0
  rw [e1, e2, hre, show nu e j h.rep = (e h.rep 1).addIndex (j h.rep 1 - j h.rep 0) from rfl, N29_1.tipLog_addIndex]
  refine and_congr_left' ⟨fun h4 => ?_, fun h4 => ?_⟩
  · rw [← h4, N29_1.deck_deck]; congr 1; ring
  · have h5 := congrArg (deck (-(j h.rep 0))) h4
    rw [N29_1.deck_deck, N29_1.deck_deck] at h5
    rw [show j h.rep 1 - j h.rep 0 = j h.rep 1 + -(j h.rep 0) by ring, h5]
    simp [deck]

/-- The threshold of the wall in terms of `K`. -/
theorem weight_iff (hp : p.sector K) : avoid p.q ≤ π * p.σ / lam p.q - 2 ↔ 8 ≤ K := by
  obtain ⟨hK, hq, hg, -⟩ := hp
  have hK0 : 0 < K := by linarith
  have hq0 : 0 < p.q := hg.1
  have hs : 0 < √p.q := Real.sqrt_pos.2 hq0
  have hs2 : √p.q * √p.q = p.q := Real.mul_self_sqrt hq0.le
  have e : π * p.σ / lam p.q = 2 - p.q / 2 := by
    show π * (2 / √p.q - √p.q / 2) / (π / √p.q) = _
    have := Real.pi_pos
    field_simp
    nlinarith
  have e2 : p.q * K = 16 := by rw [hq]; unfold dual; field_simp
  rw [e]; unfold avoid
  constructor
  · intro h; by_contra h8; nlinarith
  · intro h; nlinarith

end IGBlueprint.Lib.N40_4Fin
