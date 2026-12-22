import IGBlueprint.Lib.N43_4FinTim
import IGBlueprint.Lib.N43_4FinCrd
import IGBlueprint.Lib.N43_4FinRay

/-!
# Node 43.4: the relays

`relayStep`: the boundary chord from a point of the wrong shore, up to the matching shore, is a simple curve, and rays of the same angle follow
its excursions. No open input is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open IGBlueprint.Lib.N42_1Fin (Reg)

local notation "𝕀" => unitInterval

theorem isClosed_shore (s : Side) : IsClosed (shore s) := by
  have h : (OnePoint.infty : Sph) ∈ shore s := mem_insert _ _
  refine (OnePoint.isClosed_iff_of_mem h).2 ?_
  have e : ((↑) ⁻¹' shore s : Set ℂ) = (fun x : ℝ => (x : ℂ)) '' {x : ℝ | 0 ≤ s.sign * x} := by
    ext z
    constructor
    · rintro (h1 | ⟨x, hx, h1⟩)
      · exact absurd h1 (OnePoint.coe_ne_infty z)
      · exact ⟨x, hx, OnePoint.coe_injective h1⟩
    · rintro ⟨x, hx, rfl⟩; exact Or.inr ⟨x, hx, rfl⟩
  rw [e]
  exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ (isClosed_le continuous_const (by fun_prop))

theorem shore_out {s : Side} {p : Sph} (h : p ∈ shore s) : p ∉ half := by
  rcases h with rfl | ⟨x, -, rfl⟩
  · rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  · exact real_not_half x

theorem not_shore {s : Side} {x : ℝ} (h : realPt x ∉ shore s) : realPt x ∈ s.opp.physicalRay := by
  refine ⟨x, ?_, rfl⟩
  have h1 : ¬ 0 ≤ s.sign * x := fun h2 => h (Or.inr ⟨x, h2, rfl⟩)
  show 0 < s.opp.sign * x
  cases s <;> simp only [Side.sign, Side.opp] at h1 ⊢ <;> linarith

theorem opp_not_shore {s : Side} {y : ℝ} (h : y ∈ s.opp.ray) : realPt y ∉ shore s := by
  rintro (h1 | ⟨x, hx, h1⟩)
  · exact OnePoint.coe_ne_infty _ h1
  · have e : x = y := Complex.ofReal_injective (OnePoint.coe_injective h1)
    subst e
    have h2 : 0 < s.opp.sign * x := h
    have h3 : 0 ≤ s.sign * x := hx
    cases s <;> simp only [Side.sign, Side.opp] at h2 h3 <;> linarith

theorem translate_half {y : ℝ} {z : ℂ} (h : translate (y : ℂ) (pt z) ∈ half) : z ∈ H := by
  obtain ⟨u, hu, e⟩ := h
  have e' : u = z + (y : ℂ) := OnePoint.coe_injective e
  have h1 : 0 < u.im := hu
  rw [e'] at h1
  show 0 < z.im
  simpa using h1

/-- Rays from a list go on together, also when the seeds agree. -/
theorem fam_joins {R : ℕ → Curve} {d : ℕ → ℂ} (hS : ∀ i, (R i).Simple) (he : ∀ i j, d i = d j → R i = R j)
    (h : ∀ i j, d i ≠ d j → ∀ p ∈ 𝕀, ∀ q ∈ 𝕀, (R i).run p = (R j).run q → (R i).run p ∈ half → Joins (R i) p (R j) q) :
    ∀ i j, ∀ p ∈ 𝕀, ∀ q ∈ 𝕀, (R i).run p = (R j).run q → (R i).run p ∈ half → Joins (R i) p (R j) q := by
  intro i j p hp q hq h1 h2
  by_cases hd : d i = d j
  · rw [← he i j hd] at h1 ⊢
    rw [hS i hp hq h1]
    exact ⟨rfl, rfl⟩
  · exact h i j hd p hp q hq h1 h2

/-- What is used of the rays from a dense list. -/
theorem ae_fam {K : ℝ} (hK : 8 ≤ K) (w : Word) (s : Side) {d : ℕ → ℂ} (hd : denseList hWin d) :
    ∀ᵐ h ∂(w.unsigned K).law, let R := fun i => ray K w s (d i) h
      (∀ i, (R i).Simple ∧ (R i).start = pt (d i) ∧ (R i).openTrace ⊆ half ∧ (R i).finish ∉ half) ∧
      (∀ i n, (geometries hWin d (fun i => halfRay (dual K) s.θ (w.unsigned K) (d i) h) i n).Prefix (R i)) ∧
      ∀ i j, ∀ p ∈ 𝕀, ∀ q ∈ 𝕀, (R i).run p = (R j).run q → (R i).run p ∈ half → Joins (R i) p (R j) q := by
  obtain ⟨hk, hk2⟩ := N43_3Fin.dual_flowing hK
  have hv := N43_3Fin.steps_valid K w
  have hz : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  filter_upwards [ae_all_iff.2 fun i => rayStep (dual K) s.θ _ (d i) hk.1 hk2 hv (hz i),
    ae_all_iff.2 fun i => ae_rep (θ := s.θ) hk (by linarith) hv (hz i),
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun hne : d i ≠ d j =>
      sameStep (dual K) s.θ _ (d i) (d j) hk.1 hk2 hv (hz i) (hz j) hne] with h h1 h2 h3
  refine ⟨h1, fun i n => (h2 i).2 n, fam_joins (R := fun i => ray K w s (d i) h) (d := d) (fun i => (h1 i).1) (fun i j e => ?_)
    fun i j e => h3 i j e⟩
  show ray K w s (d i) h = ray K w s (d j) h
  rw [e]

/-- **The relays.** -/
theorem relayStep : RelayStep := by
  intro K w s y d hK hw hy hyb hd
  obtain ⟨hk, hk2⟩ := N43_3Fin.dual_flowing hK
  have hv := N43_3Fin.steps_valid K w
  filter_upwards [chord_stage (θ := s.θ) hk hv hd (y := y) (fun h => hyb h) (height_small hK hw hy hyb), ae_fam hK w s hd]
    with h ⟨v, a, hR, hl, hline, hfin, hpc⟩ ⟨f1, f2, f3⟩
  have hs : N2_8.SimpleStage a := N2_8.simpleStage_of hR.gen.1 hR.fr.1 hR.zero hR.inj
  have hPs : a.path.Simple := N7_3Fin.path_simple hR.gen hs hl fun hl' u hu e => by
    have hT : ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl'
    exact hu.ne (hR.inj (show (u : ℝ≥0∞) ≤ a.life by rw [← hT]; exact ENNReal.coe_le_coe.2 hu.le) (show _ ≤ a.life from hT.le) e)
  have hft : ContinuousOn (translate (y : ℂ)) (closure half) := (N5_2.continuous_translate _).continuousOn
  have hfi : Function.Injective (translate (y : ℂ)) := N27_3Fin.translate_inj _
  have hsub := N4_1.trace_path_subset hR.gen
  obtain ⟨⟨φ, hφ⟩, hS⟩ := timed_map hR.gen hs hl hPs hft hfi.injOn
  obtain ⟨e0, e1⟩ := map_ends hsub hft
  set c₀ := a.path.map (translate (y : ℂ)) with hc₀
  have h00 : c₀.run 0 = realPt y := by
    show c₀.start = _
    rw [e0, show a.path.start = pt 0 from (N5_2Fin.path_tame hR.gen hs hl).1]
    show pt ((0 : ℂ) + (y : ℂ)) = pt y
    rw [zero_add]
  -- the time of the matching shore
  set τ := c₀.firstTime (shore s) with hτd
  obtain ⟨hτI, hτ⟩ := N5_4Fin.firstTime_hit (isClosed_shore s) c₀
  rw [← hτd] at hτI hτ
  have hτ0 : 0 < τ := hτI.1.lt_of_ne fun e => by
    rcases hτ with h1 | h1
    · rw [← e, h00] at h1; exact opp_not_shore hy h1
    · rw [h1] at e; exact zero_ne_one e
  have hτ1 := hτI.2
  have hrel : relay K w s y h = c₀.part 0 τ := by
    show ((w.unsigned K).line (dual K) y s.θ h).through (shore s) = _
    rw [hline]; rfl
  have hrun : ∀ p ∈ 𝕀, (relay K w s y h).run p = c₀.run (τ * p) := fun p hp => by rw [hrel, N17_1Fin.part_run c₀ hτI hp]
  have hsimp : (relay K w s y h).Simple := by rw [hrel]; exact part_simple hS hτ0 hτ1
  have hfinish : (relay K w s y h).finish ∉ half := by
    show (relay K w s y h).run 1 ∉ half
    rw [hrun 1 mem1, mul_one]
    rcases hτ with h1 | h1
    · exact shore_out h1
    · rw [h1]
      show c₀.finish ∉ half
      rw [e1]
      by_cases hp : a.path.finish = pole
      · rw [hp]
        show translate (y : ℂ) pole ∉ half
        rintro ⟨z, -, h2⟩; exact OnePoint.coe_ne_infty z h2
      · obtain ⟨x, hx⟩ := hfin hp
        rw [hx]
        intro h2
        have : 0 < ((x : ℝ) : ℂ).im := translate_half h2
        simp at this
  refine ⟨hsimp, ?_, ?_, hfinish, ?_⟩
  · show (relay K w s y h).run 0 = _
    rw [hrun 0 mem0, mul_zero, h00]
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : p ∈ 𝕀 := ⟨hp.1.le, hp.2.le⟩
    have h1 : τ * p ∈ Ioo (0 : ℝ) τ := ⟨mul_pos hτ0 hp.1, by nlinarith [hp.2]⟩
    have h2 : c₀.run (τ * p) ∉ shore s := fun h3 =>
      absurd (N4_1.firstTime_le ⟨h1.1.le, h1.2.le.trans hτ1⟩ h3) (not_le.2 h1.2)
    rw [hrun p hp']
    obtain ⟨t, ht, he⟩ := hφ.surj (τ * p) ⟨h1.1, h1.2.trans_le hτ1⟩
    have h4 := hφ.run t ht (by rw [he]; exact ⟨h1.1, h1.2.trans_le hτ1⟩)
    rw [he] at h4
    rw [h4] at h2 ⊢
    have h5 : 0 ≤ (a.η t).im := hR.gen.2.1 t ht.le
    rcases h5.eq_or_lt with h6 | h6
    · right
      have h7 : translate (y : ℂ) (pt (a.η t)) = realPt ((a.η t).re + y) := by
        show pt (a.η t + (y : ℂ)) = pt _
        exact congrArg pt (Complex.ext (by simp) (by simp [← h6]))
      rw [h7] at h2 ⊢
      exact not_shore h2
    · left
      exact ⟨a.η t + (y : ℂ), show 0 < (a.η t + (y : ℂ)).im by simpa using h6, rfl⟩
  · have hT := hφ.part hτ0 hτ1
    rw [← hrel] at hT
    refine helped_of_same hsimp hfinish (fun r u u' hr hru huv hv hin O hO => ?_)
      (fun i => ⟨(f1 i).1, by rw [(f1 i).2.1]; exact ⟨_, hd.1 ⟨i, rfl⟩, rfl⟩, (f1 i).2.2.1, (f1 i).2.2.2⟩) f3
    exact hT.pieces hR.gen hs.1 hft hfi.injOn (fun t _ _ => translate_half) f2 (fun i => (f1 i).2.1) hpc hr hru huv hv hin hO

end IGBlueprint.Lib.N43_4Fin
