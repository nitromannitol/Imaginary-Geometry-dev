import IGBlueprint.Lib.N28_1Fin
import IGBlueprint.Lib.N40_4FinOrd
import IGBlueprint.Lib.N29_8PlaneMeasRel
import IGBlueprint.Lib.N29_1RadialInterior

/-!
# Node 40.4: the double points of one ray, far out on both sides

`ae_double`: below the threshold a whole-plane ray has double points at arbitrarily small and arbitrarily large times. The
small times are node 28.1, the large times follow by scale invariance. `next_contact`: a double point is a contact of the
line with its next sheet.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_7Fin (Fine ae_fine)
open IGBlueprint.Lib.N22_1Fin (rayDecode rayCode RayPath)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt planeVersion_spec)
open IGBlueprint.Lib.N29_5Fin (Below below_deck)
open IGBlueprint.Lib.N29_1 (ProperLine)

variable {p : Seed} {K : ℝ}

/-- A double point with both times after `T`. -/
def Late (T : ℝ) (e : PlaneRay) : Prop := ∃ s u, T ≤ s ∧ s < u ∧ e.η s = e.η u

theorem measurable_late (T : ℝ) : MeasurableSet {z : RayPath | Late T (rayDecode z)} := by
  have h : ∀ n : ℕ, IsClosed {q : RayPath × (ℝ × ℝ) | T ≤ q.2.1 ∧ q.2.1 + 1 / ((n : ℝ) + 1) ≤ q.2.2 ∧
      q.1.2.2 q.2.1 = q.1.2.2 q.2.2} := fun n =>
    IsClosed.and (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.and (isClosed_le (by fun_prop) (by fun_prop))
      (isClosed_eq (by fun_prop) (by fun_prop)))
  have h1 := MeasurableSet.iUnion fun n => measurableSet_setOfPred.2 (N29_8Plane.meas_ex (h n))
  convert h1 using 1
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨s, u, h2, h3, h4⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h3)
    exact ⟨n, (s, u), h2, by show s + _ ≤ u; linarith, h4⟩
  · rintro ⟨n, ⟨s, u⟩, h2, h3, h4⟩
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨s, u, h2, by have h3 : s + 1 / ((n : ℝ) + 1) ≤ u := h3; linarith, h4⟩

theorem late_view (e : PlaneRay) (T c : ℝ) : Late T (e.viewedAt c) ↔ Late (T + c) e := by
  have hc : (Real.exp (-c) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  constructor
  · rintro ⟨s, u, h1, h2, h3⟩
    exact ⟨s + c, u + c, by linarith, by linarith, mul_left_cancel₀ hc h3⟩
  · rintro ⟨s, u, h1, h2, h3⟩
    refine ⟨s - c, u - c, by linarith, by linarith, ?_⟩
    show _ * e.η (s - c + c) = _ * e.η (u - c + c)
    rw [sub_add_cancel, sub_add_cancel, h3]

/-- **Double points at small and at large times.** -/
theorem ae_double (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) : ∀ᵐ e ∂p.rayLaw,
    (∀ T : ℝ, ∃ s u, s < u ∧ u ≤ T ∧ e.η s = e.η u) ∧ ∀ n : ℕ, Late n e := by
  have hP := N24_5.planeLaw_rayLaw hp
  have := hP.1
  obtain ⟨⟨Z, -, hZ⟩, -⟩ := N28_1Fin.n28_1_of p hp hk hc
  have early : ∀ᵐ e ∂p.rayLaw, ∀ T : ℝ, ∃ s u, s < u ∧ u ≤ T ∧ e.η s = e.η u := by
    filter_upwards [hZ] with e ⟨h1, h2⟩ T
    obtain ⟨n, hn⟩ := (h2.eventually (eventually_le_atBot T)).exists
    obtain ⟨_, u, -, h3, -⟩ := h1 n
    exact ⟨u, Z n e, h3.1, hn, h3.2.1⟩
  have hgood : ∀ᵐ e ∂p.rayLaw, rayDecode (rayCode e) = e := by
    filter_upwards [ae_fine hp hk] with e he
    exact N22_1Fin.rayDecode_rayCode ⟨N24_5.continuous_U_of_generated he.gen, N24_5.continuous_η_of_generated he.gen, N28_1Fin.continuous_X he.good⟩
  set M : ℝ → Set PlaneRay := fun T => {e | Late T (rayDecode (rayCode e))} with hM
  have hMm : ∀ T, MeasurableSet (M T) := fun T => N22_1Fin.measurable_rayCode (measurable_late T)
  have hMe : ∀ T, ∀ᵐ e ∂p.rayLaw, e ∈ M T ↔ Late T e := fun T => hgood.mono fun e he => by
    show Late T (rayDecode (rayCode e)) ↔ _; rw [he]
  have hsh : ∀ T c : ℝ, p.rayLaw (M (T + c)) = p.rayLaw (M T) := fun T c => by
    have h1 := (hP.2.2 c).1
    have h2 : MeasurePreserving (fun e : PlaneRay => e.viewedAt c) p.rayLaw p.rayLaw :=
      ⟨N24_5.measurable_viewedAt c, h1⟩
    rw [← h2.measure_preimage (hMm T).nullMeasurableSet]
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hMe (T + c), h2.quasiMeasurePreserving.ae (hMe T)] with e h3 h4
    rw [h3, mem_preimage, h4, late_view]
  have hone : p.rayLaw (M 0) = 1 := by
    have h1 : Monotone fun n : ℕ => M (-(n : ℝ)) := fun m n hmn e ⟨s, u, h, h'⟩ =>
      ⟨s, u, by have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn; linarith, h'⟩
    have h2 := tendsto_measure_iUnion_atTop (μ := p.rayLaw) h1
    have h3 : ∀ n : ℕ, p.rayLaw (M (-(n : ℝ))) = p.rayLaw (M 0) := fun n => by
      have := hsh 0 (-(n : ℝ)); rwa [zero_add] at this
    have h4 : p.rayLaw (⋃ n : ℕ, M (-(n : ℝ))) = 1 := by
      refine (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun n => hMm _)).1 ?_
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [early, hgood] with e h5 h6 h7
      obtain ⟨s, u, h8, -, h9⟩ := h5 0
      obtain ⟨n, hn⟩ := exists_nat_ge (-s)
      exact h7 (mem_iUnion.2 ⟨n, by show Late _ (rayDecode (rayCode e)); rw [h6]; exact ⟨s, u, by linarith, h8, h9⟩⟩)
    rw [h4] at h2
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h3 n).symm) h2
  have hall : ∀ n : ℕ, ∀ᵐ e ∂p.rayLaw, Late n e := fun n => by
    have h1 : p.rayLaw (M (n : ℝ)) = 1 := by have := hsh 0 n; rw [zero_add, hone] at this; exact this
    have h2 : ∀ᵐ e ∂p.rayLaw, e ∈ M (n : ℝ) := (mem_ae_iff_prob_eq_one (hMm _)).2 h1
    filter_upwards [h2, hMe n] with e h3 h4 using h4.1 h3
  exact early.and (ae_all_iff.2 hall)

/-- **A property of the whole-plane ray holds for the origin rays**, if it does not depend on the index. -/
theorem ae_origin_of_ray (hp : p.sector K) {Q : PlaneRay → Prop} (hQ : ∀ᵐ e ∂p.rayLaw, Q e)
    (hadd : ∀ e j, Q e → Q (e.addIndex j)) (θ : ℝ) : ∀ᵐ h ∂wpField p.r, Q (originRay p θ h.rep) := by
  have hpg := hp.2.2.1
  have hr := N21_2.seed_r_pos hpg
  have hF := planeVersion_spec hpg (sector_q_lt hp)
  have h0 : ∀ᵐ y ∂wpField p.r, Q (planeVersion p y) := by
    rw [← N24_5.Closed.map_fst_entrance hpg] at hQ
    have h := ae_of_ae_map measurable_fst.aemeasurable hQ
    rw [N29_2Closed.entrance_eq_map hpg hF] at h
    exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h
  rw [← N29_1.wpField_map_raise hpg (θ * p.σ)] at h0
  exact (ae_of_ae_map (N29_1.measurable_modField_raise hr (θ * p.σ)).aemeasurable h0).mono fun h h1 => hadd _ _ h1

/-- **A double point is a contact of the line with its next sheet.** -/
theorem next_contact {e : PlaneRay} (he : Fine e) (hb : Below e.tipLog (deck 1 ∘ e.tipLog)) {s u : ℝ} (hsu : s ≠ u)
    (h : e.η s = e.η u) : ∃ v ∈ ({s, u} : Set ℝ), e.tipLog v ∈ range (deck 1 ∘ e.tipLog) := by
  have hL := he.line
  have key : ∀ {x y : ℝ} {k : ℤ}, 1 ≤ k → e.tipLog x = deck k (e.tipLog y) → e.tipLog x ∈ range (deck 1 ∘ e.tipLog) := by
    intro x y k hk hxy
    have h1 := hb.down hL x
    have h2 := (below_deck hL hb hk).up (N29_2.properLine_deck hL k) y
    rw [Function.comp_apply, ← hxy] at h2
    exact N29_5Fin.mem_range_of_notMem (N29_2.properLine_deck hL 1) h1 h2
  rw [← he.exp, ← he.exp] at h
  obtain ⟨k, hk⟩ := N29_5Fin.exp_eq_deck h
  rcases lt_trichotomy k 0 with h0 | h0 | h0
  · refine ⟨u, by simp, key (k := -k) (y := s) (by omega) ?_⟩
    rw [hk, N29_1.deck_deck]; simp [deck]
  · subst h0
    exact absurd (hL.inj (hk.trans (by simp [deck]))) hsu
  · exact ⟨s, by simp, key (k := k) (y := u) (by omega) hk⟩

end IGBlueprint.Lib.N40_4Fin
