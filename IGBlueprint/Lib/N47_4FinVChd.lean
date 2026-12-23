import IGBlueprint.Lib.N47_4FinVDsy
import IGBlueprint.Lib.N47_3FinGrm
import IGBlueprint.Lib.N47_3FinWrd

/-!
# Node 47.4: the chord of fixed data and the hit programs

`chord_fixed`: for fixed outward data `b` and a fixed log, the chord of the field is in the closure of the runs of the hit programs all of whose
tests are met at interior tips (node 42.3 for the dictionary of the first hits).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin IGBlueprint.Lib.N47_2Fin

variable {K k : ℝ} {b : Steps} {F : SphereMap} {D : HitBook} {L : WordLog}

/-! ### The angles -/

theorem angs_countable : angs.Countable := by
  have h1 : (rationalAngles).Countable := (countable_range _).mono inter_subset_right
  exact h1.preimage (add_left_injective π)

theorem angs_mem {ψ : ℝ} (h : ψ ∈ angs) : ψ ∈ ordinaryAngles := by
  have h1 : ψ + π ∈ Ioo (π / 2) (3 * π / 2) := h.1
  constructor <;> linarith [h1.1, h1.2]

theorem angs_dense : ordinaryAngles ⊆ closure angs := by
  intro ψ hψ
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h2 : ψ < min (ψ + ε) (π / 2) := lt_min (by linarith) hψ.2
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show ψ + π < min (ψ + ε) (π / 2) + π by linarith)
  have h5 := (lt_min_iff.1 (show (q : ℝ) - π < min (ψ + ε) (π / 2) by linarith))
  refine ⟨q - π, ⟨⟨?_, ?_⟩, ⟨q, by ring⟩⟩, ?_⟩
  · linarith [hψ.1]
  · linarith [h5.2]
  · rw [dist_eq_norm, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [h5.1]

theorem angs_abs (ψ : angs) : |(ψ : ℝ)| ≤ π / 2 := abs_le.2 ⟨(angs_mem ψ.2).1.le, (angs_mem ψ.2).2.le⟩

/-! ### The plans -/

theorem mem_pl {l : List (angs × ℕ)} {ψ : angs} {i : BoundaryTurn} (hi : i ∈ planOf (prg l ψ) D F) :
    (∃ A θ, i = hitTurn F A θ) ∧ i.θ ∈ ordinaryAngles := by
  obtain ⟨j, hj, rfl⟩ := mem_planOf hi
  refine ⟨⟨_, _, rfl⟩, ?_⟩
  rw [prg_length] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
  · show _ - π ∈ _
    rw [prg_letter h]; exact angs_mem l[j].1.2
  · show _ - π ∈ _
    rw [prg_last]; exact angs_mem ψ.2

theorem pl_valid (hF : ContinuousOn F half) (l : List (angs × ℕ)) (ψ : angs) : (planOf (prg l ψ) D F).valid ∧ ∀ i ∈ planOf (prg l ψ) D F, |i.θ| ≤ π / 2 := by
  have h1 : ∀ i ∈ planOf (prg l ψ) D F, |i.θ| ≤ π / 2 := fun i hi => abs_le.2 ⟨(mem_pl hi).2.1.le, (mem_pl hi).2.2.le⟩
  refine ⟨N47_2Fin.plan_valid (fun h => ?_) (fun i hi => ?_) h1, h1⟩
  · have := planOf_length (p := prg l ψ) (D := D) (F := F)
    rw [h, prg_length] at this; simp at this
  · obtain ⟨⟨A, θ, rfl⟩, -⟩ := mem_pl hi
    exact hitTurn_valid hF _ _

/-- The angles between the two extreme angles are permitted. -/
theorem permits_between (hk : flowing k) (h : b.permits k tipPlan) {u : BoundaryPlan} (hu : ∀ i ∈ u, |i.θ| ≤ π / 2) : b.permits k u := by
  intro i hi s x hx hm
  have h1 := h _ (side_mem .left) s x hx hm
  have h2 := h _ (side_mem .right) s x hx hm
  have h3 := abs_le.1 (hu i hi)
  have hc : 0 < chi k / lam k := div_pos (chi_pos' hk) (N42_1Fin.lam_pos hk.1)
  have e : ∀ θ : ℝ, b.reading k θ s x = -1 + s.sign * b.value x / lam k + s.sign * θ * (chi k / lam k) := fun θ => by
    unfold Steps.reading; ring
  rw [e] at h1 h2 ⊢
  have h4 : (foreverTurn (Side.θ .left) .left).θ = Side.θ .left := rfl
  have h5 : (foreverTurn (Side.θ .right) .right).θ = Side.θ .right := rfl
  rw [h4] at h1
  rw [h5] at h2
  cases s <;> simp only [Side.sign, Side.θ] at h1 h2 ⊢ <;>
    nlinarith [mul_le_mul_of_nonneg_right h3.1 hc.le, mul_le_mul_of_nonneg_right h3.2 hc.le]

/-- The first angle can be launched. -/
theorem ready_word (hk : 0 < k) (hb : b.valid) {φ : ℝ} (h : (turnW k (b.word k 0 0) φ).ready) : (b.word k 0 φ).ready := by
  refine N42_1Fin.ready_iff.2 ⟨N5_2.word_ordered _ _ _ _, fun s => ?_⟩
  have h1 := (N42_1Fin.ready_iff.1 h).2 s
  rw [turn_cum] at h1
  have h2 := N5_2Fin.cum_out hk hb 0 φ s le_rfl
  have h3 := N5_2Fin.cum_out hk hb 0 0 s le_rfl
  have hl := N42_1Fin.lam_pos hk
  have h4 : (b.word k 0 φ).cum s 0 = s.sign * (φ * chi k / lam k) + (b.word k 0 0).cum s 0 := by
    have h5 : s.sign * lam k * ((b.word k 0 φ).cum s 0 - (b.word k 0 0).cum s 0) = φ * chi k := by linarith
    have h6 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
    have h7 : (b.word k 0 φ).cum s 0 - (b.word k 0 0).cum s 0 = s.sign * (φ * chi k / lam k) := by
      rw [← h5]; field_simp
      linear_combination -((b.word k 0 φ).cum s 0 - (b.word k 0 0).cum s 0) * h6
    linarith
  rw [h4]; exact h1

/-! ### The chord -/

/-- The runs of the hit programs all of whose tests are met at interior tips. -/
def good (k : ℝ) (b : Steps) (D : HitBook) (F : SphereMap) (L : WordLog) (g : HField) : Set Sph :=
  {z | ∃ (l : List (angs × ℕ)) (ψ : angs) (m : ℕ), (∀ j < l.length, (Outward.atStage k b (PL l ψ D F L) g (j + 1)).insideTip) ∧
    z ∈ (Outward.atStage k b (PL l ψ D F L) g m).state.past.trace}

/-- **The chord of the field for fixed data.** -/
theorem chord_fixed (hK : 4 < K) (hb : b.valid) (hp : b.permits (dual K) tipPlan) {φ : ℝ} (hφ : φ ∈ angs)
    (hF : ContinuousOn F (closure half)) (hi : InjOn F (closure half)) (hm : MapsTo F half disc) (hL : US (logG F L))
    (hr : (turnW (dual K) (b.word (dual K) 0 0) φ).ready) :
    ∀ᵐ g ∂b.law, ((crd K b g).map exchange).trace ⊆ closure (good (dual K) b D F L g) := by
  have hK0 : 0 < K := by linarith
  have hk := dual_flowing hK
  set k := dual K with hkd
  set w := b.innerWord K with hw
  have hPw := N7_1F.isProb_word K w
  have hl : w.legal := Wal.inner_legal hK hb hp
  have hv' : (w.outerSteps K).valid := outerSteps_valid K w
  obtain ⟨S, hS, hval⟩ := outer_inner hK0 hb
  have hlaw : (w.outerSteps K).law = b.law := law_congr hv' hb hS hval
  have hword : (w.outerSteps K).word k 0 0 = b.word k 0 0 := N63_6Fin.word_congr_ae hv' hb hS hval _
  have hs : ∀ g, SwitchState.start k (w.outerSteps K) 0 g = s0 k b g := fun g => by
    show SwitchState.start k (w.outerSteps K) 0 g = SwitchState.start k b 0 g
    unfold SwitchState.start; rw [hword]
  have hF' := hF.mono subset_closure
  have : Countable angs := angs_countable.to_subtype
  have hP : ∀ᵐ g ∂b.law, ∀ (l : List (angs × ℕ)) (ψ : angs), Path k b (PL l ψ D F L) g :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun ψ => ae_path hk hb (after_valid (pl_valid hF' l ψ).1 L)
      (after_permits (permits_between hk hp (pl_valid hF' l ψ).2) L)
  have h42 := (N42_3Fin.n42_3 K w angs φ (dic L F D) hK hl angs_countable (fun ψ h => angs_mem h) angs_dense hφ
    (ready_word hk.1 hv' (by rw [hword]; exact hr)) (fun θ _ n => dic_valid hF' L D θ n) (by
      rw [hlaw]
      filter_upwards [hP] with g hg
      rw [hs]
      exact dic_dense hF hi hm hL hg)).1
  have hj : ∀ᵐ g ∂b.law, crd K b g = graphPath K w (signedIn k g) := by
    obtain ⟨m1, m2⟩ := N47_2Fin.Pie.out_law K w
    rw [← hlaw, ← m2]
    have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    refine N27_3Fin.ae_map_std' (N24_2Fin.stdAe_std _) m1 (N24_2Fin.stdAe_std _) ?_
    filter_upwards [graph_joint hK0 hl.1] with h a2
    have e : signedIn k (centeredOut (dual K) h) = h := by
      rw [N42_3Fin.signedIn_eq]; exact ret_out (dual K) h
    unfold crd
    rw [show signedIn (dual K) (centeredOut (dual K) h) = h from e, a2]
  rw [hlaw] at h42
  filter_upwards [h42, hP, hj] with g h1 h2 h3
  rw [h3, ← h1.2]
  refine closure_mono ?_
  rintro z ⟨p, hp, hi, hz⟩
  rw [hs] at hi hz
  obtain ⟨l, ψ, ha, m, hm⟩ := range_sub hp hi hz
  exact ⟨l, ψ, m, fun j hj => tips_inside (h2 l ψ) ha hj, hm⟩

end IGBlueprint.Lib.N47_4Fin
