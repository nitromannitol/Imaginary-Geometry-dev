import IGBlueprint.Lib.Stm29_2
import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N29_11FinContact
import IGBlueprint.Lib.N29_11FinLog

/-!
# Node 29.11: two rays of one plane field cross at most once

From the frozen 27.5, 28.2 (the contact rules) and the frozen 29.2 (the lifts of two rays from one
seed alternate): `ae_few`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_11Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

/-- The frozen statement of 29.2. -/
abbrev Frozen29_2 : Prop := IGBlueprint.Lib.Stm.n29_2

variable {k θ φ : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem sd_r (hk : flowing k) : (sd k).r = 2 * π * chi k := by
  show (Seed.flow k 0 0).r = _
  rw [N28_3.flow_r k 0 0 hk.1, add_zero]; rfl

theorem sd_σ (k : ℝ) : (sd k).σ = chi k := rfl

/-- Full turns do not change the ray. -/
theorem ray_turn (hk : flowing k) (n : ℤ) (z : ℂ) (h : PlaneField) : ray F (θ + n * (2 * π)) z h = ray F θ z h := by
  unfold ray nf
  congr 1
  rw [← reduce_shift_int (sd k).r (moveField ⊤ z (θ * (sd k).σ) h) n]
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z), sd_r hk, sd_σ]
  ring

theorem ln_turn (hk : flowing k) (n : ℤ) (z : ℂ) (h : PlaneField) : ln F (θ + n * (2 * π)) z h = ln F θ z h := by
  unfold ln; rw [ray_turn hk]

/-- **The lifts of two rays of different angles from the origin alternate.** -/
theorem ae_alt_zero (h29 : Frozen29_2) (hk : flowing k) (hF : PlaneVersion (sd k) F)
    (ha : Apart θ φ) : ∀ᵐ h ∂plaw (sd k), ∃ d, Alt (ray F θ 0 h) (ray F φ 0 h) d := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  -- the representative of `θ` just above `φ`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ + n * (2 * π) - φ ∈ Ioo 0 (2 * π) := by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hπ (θ - φ) 0
    rw [zsmul_eq_mul, zero_add] at hn
    refine ⟨n, lt_of_le_of_ne (by linarith [hn.1]) fun h0 => ha n (by linarith), by linarith [hn.2]⟩
  obtain ⟨S, hSm, hS, hS'⟩ := exists_ray_sample hk hF φ 0
  obtain ⟨T, hTm, hT, hT'⟩ := exists_ray_sample hk hF (θ + n * (2 * π)) 0
  have := isProb_plaw (good hk)
  have hγ : Measurable fun h : PlaneField => (![S h, T h] : Fin 2 → Ray) :=
    measurable_pi_iff.2 fun i => by
      fin_cases i
      · exact hSm
      · exact hTm
  have hr : (sd k).r / (sd k).σ = 2 * π := by
    rw [sd_r hk, sd_σ, mul_div_assoc, div_self (chi_pos' hk).ne', mul_one]
  have h1 := h29 (sd k) (plaw (sd k)) ![φ, θ + n * (2 * π)] id (fun h => ![S h, T h]) (good hk) hk.2
    ⟨fits_plane hk, inferInstance, ⟨aemeasurable_id, Measure.map_id⟩, fun i => by
      fin_cases i
      · exact hS
      · exact hT, indep_graph measurable_id hγ⟩ (by rw [hr]; exact hn)
  filter_upwards [h1, hS', hT', ae_ray hk hF θ 0, ae_ray hk hF φ 0] with h h2 ⟨i, hi⟩ ⟨j, hj⟩ hx hy
  rw [ray_turn hk] at hj
  have h3 : range (Passage.logLine ⊤ (T h) (sd k) (θ + n * (2 * π)) 0).pos ⊆
      closure (N29_1.upSet (Passage.logLine ⊤ (S h) (sd k) φ 0).pos) ∩
        closure (N29_1.downSet (Passage.logLine ⊤ (S h) (sd k) φ 1).pos) := h2
  rw [hi, hj, N29_1.logLine_pos (logProps hx).toTipProps j 0 ⊤ rfl,
    N29_1.logLine_pos (logProps hy).toTipProps i 0 ⊤ rfl,
    N29_1.logLine_pos (logProps hy).toTipProps i 1 ⊤ rfl, add_zero, add_zero] at h3
  exact ⟨j - i, alt_of_between hx hy h3⟩

theorem ray_move (hk : flowing k) (z : ℂ) (h : PlaneField) :
    ray F θ 0 (nf (sd k).r z 0 h).rep = ray F θ z h := by
  unfold ray
  rw [nf_nf (N21_2.seed_r_pos (good hk)), zero_add]

/-- The same at every seed. -/
theorem ae_alt (h29 : Frozen29_2) (hk : flowing k) (hF : PlaneVersion (sd k) F)
    (ha : Apart θ φ) (z : ℂ) : ∀ᵐ h ∂plaw (sd k), ∃ d, Alt (ray F θ z h) (ray F φ z h) d := by
  have h1 := ae_alt_zero h29 hk hF ha
  have hm : Measurable fun h : PlaneField => (nf (sd k).r z 0 h).rep :=
    (N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp (measurable_nf _ _ _)
  rw [← law_rep_nf (good hk) z 0] at h1
  filter_upwards [ae_of_ae_map hm.aemeasurable h1] with h h2
  rwa [ray_move hk, ray_move hk] at h2

/-- **Two rays of one plane field cross at most once.** -/
theorem ae_few (h27 : Frozen27_5) (h28 : Frozen28_2) (h29 : Frozen29_2) (hk : flowing k)
    (hF : PlaneVersion (sd k) F) (θ φ : ℝ) (z w : ℂ) : ∀ᵐ h ∂plaw (sd k),
      {q : ℝ × ℝ | XP (ln F θ z h) (ln F φ w h) q.1 q.2}.Subsingleton := by
  have hG := (graph28_3 h27 h28 hk).1
  by_cases ha : Apart θ φ
  · by_cases hzw : z = w
    · subst hzw
      filter_upwards [ae_alt h29 hk hF ha z, ae_ray hk hF θ z, ae_ray hk hF φ z] with h ⟨d, h1⟩ h2 h3
      rintro ⟨s, t⟩ hq
      exact absurd hq (none_of_alt h2 h3 h1 z s t)
    · filter_upwards [ae_alt h29 hk hF ha z, ae_ray hk hF θ z, ae_ray hk hF φ z, ae_ray hk hF φ w,
        ae_ne hk hF φ (Ne.symm hzw), ae_contact h27 h28 hk hG hF φ z w, ae_nr h27 h28 hk hF ha z w]
        with h ⟨d, h1⟩ h2 h3 h4 h5 h6 h7
      exact few_of_rules h2 h3 h1 (h4.ridge w) h5 (fun s t hst => (h6 s t hst).1) h7
  · unfold Apart at ha
    push Not at ha
    obtain ⟨n, hn⟩ := ha
    obtain rfl : φ = θ + n * (2 * π) := by linarith
    filter_upwards [ae_contact h27 h28 hk hG hF θ z w, ae_ray hk hF θ z, ae_ray hk hF θ w]
      with h h1 h2 h3
    rw [ln_turn hk]
    rintro ⟨s, t⟩ ⟨h0, e, f, hf, hsw⟩
    let A := Passage.fromRay ⊤ z ((ray F θ z h).addIndex 0).sequence (sd k) θ 0
    let B := Passage.fromRay ⊤ w ((ray F θ w h).addIndex 0).sequence (sd k) θ 0
    have e1 : A.pos = ln F θ z h := funext fun r => h2.pos_eq r
    have e2 : B.pos = ln F θ w h := funext fun r => h3.pos_eq r
    have h4 : A.crossPairs B = ∅ := cross_empty fun s t hst => by
      rw [e1, e2] at hst ⊢
      exact (h1 s t hst).1
    have hs : s ∈ N25_6Fin.Alive (around ⊤ z) ((ray F θ z h).addIndex 0).sequence := by
      rw [h2.alive]; trivial
    have ht : t ∈ N25_6Fin.Alive (around ⊤ w) ((ray F θ w h).addIndex 0).sequence := by
      rw [h3.alive]; trivial
    have hf' : f.straight A s := by
      rw [← e1] at hf; exact hf
    have hsw' : f.switched e B t := by
      rw [← e2] at hsw; exact hsw
    have h5 : (s, t) ∈ A.crossPairs B :=
      ⟨e, ⟨h2.isPath.arc s hs, h3.isPath.arc t ht, by rw [e1, e2]; exact h0⟩, f, hf',
        hsw'⟩
    rw [h4] at h5
    exact absurd h5 (notMem_empty _)

end IGBlueprint.Lib.N29_11Fin
