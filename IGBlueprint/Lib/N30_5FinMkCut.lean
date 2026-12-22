import IGBlueprint.Lib.N30_5FinMkCutA
import IGBlueprint.Lib.N25_4FinSel

/-!
# Node 30.5, `MarkedOn`: a cut at a random time

`nor_cut`: the property of the runs whose request `j` is a constant cut passes to the event that the request `j` is a cut
at a time in `[-M, M)`, before the exit from a stage, by a mesh of the interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinMk

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec
  IGBlueprint.Lib.N30_2Meas IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_2FinG IGBlueprint.Lib.N30_5FinHel
  IGBlueprint.Lib.N30_5Fin

/-! ### The mesh -/

/-- The points of the mesh of `[-M, M]`. -/
def lo (M q k : ℕ) : ℝ := -(M : ℝ) + k / 2 ^ q

theorem lo_mono (M q : ℕ) : Monotone (lo M q) := fun k k' h => by
  unfold lo
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  gcongr

theorem lo_zero (M q : ℕ) : lo M q 0 = -M := by simp [lo]

theorem lo_end (M q : ℕ) : lo M q (2 * M * 2 ^ q) = M := by
  unfold lo
  push_cast
  field_simp
  ring

theorem lo_ge (M q k : ℕ) : -(M : ℝ) ≤ lo M q k := by rw [← lo_zero M q]; exact lo_mono M q k.zero_le

theorem mesh_cover (M q : ℕ) (σ : ℝ) :
    σ ∈ Ico (-(M : ℝ)) M ↔ ∃ k ∈ Finset.range (2 * M * 2 ^ q), σ ∈ Ico (lo M q k) (lo M q (k + 1)) := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have key : ∀ k ≤ 2 * M * 2 ^ q, lo M q k ≤ σ := by
      intro k
      induction k with
      | zero => intro _; rw [lo_zero]; exact h.1
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        by_contra h2
        exact hn k (Finset.mem_range.2 (by omega)) ⟨h1, not_le.1 h2⟩
    have := key _ le_rfl
    rw [lo_end] at this
    exact absurd h.2 (not_lt.2 this)
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨(lo_ge M q k).trans h1, h2.trans_le ?_⟩
    rw [← lo_end M q]
    exact lo_mono M q (Finset.mem_range.1 hk)

variable {v : ℝ → ℝ}

theorem mesh_sum_le (ha : Antitone v) (M q : ℕ) {e : ℝ}
    (he : ∀ k ∈ Finset.range (2 * M * 2 ^ q), v (lo M q k) - v (lo M q (k + 1)) ≤ e) :
    ∑ k ∈ Finset.range (2 * M * 2 ^ q), (v (lo M q k) - v (lo M q (k + 1))) ^ 2 ≤ e * (v (-M) - v M) := by
  have h1 := Finset.sum_range_sub' (fun k => v (lo M q k)) (2 * M * 2 ^ q)
  simp only [lo_zero, lo_end] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h2 : 0 ≤ v (lo M q k) - v (lo M q (k + 1)) := sub_nonneg.2 (ha (lo_mono M q k.le_succ))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (he k hk) h2

theorem mesh_bound (ha : Antitone v) (M q : ℕ) :
    ∑ k ∈ Finset.range (2 * M * 2 ^ q), (v (lo M q k) - v (lo M q (k + 1))) ^ 2 ≤ (v (-M) - v M) ^ 2 := by
  rw [sq (v (-M) - v M)]
  refine mesh_sum_le ha M q fun k hk => ?_
  refine sub_le_sub (ha (lo_ge M q k)) (ha ?_)
  rw [← lo_end M q]
  exact lo_mono M q (Finset.mem_range.1 hk)

theorem mesh_tendsto (hc : Continuous v) (ha : Antitone v) (M : ℕ) :
    Tendsto (fun q => ∑ k ∈ Finset.range (2 * M * 2 ^ q), (v (lo M q k) - v (lo M q (k + 1))) ^ 2) atTop (𝓝 0) := by
  have hD : 0 ≤ v (-M) - v M := sub_nonneg.2 (ha (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn : UniformContinuousOn v (Icc (-(M : ℝ)) M))
    (ε / (v (-M) - v M + 1)) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨Q, fun q hq => ?_⟩
  have hs : 0 ≤ ∑ k ∈ Finset.range (2 * M * 2 ^ q), (v (lo M q k) - v (lo M q (k + 1))) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]
  refine lt_of_le_of_lt (mesh_sum_le ha M q (e := ε / (v (-M) - v M + 1)) fun k hk => ?_) ?_
  · have hk' := Finset.mem_range.1 hk
    have m1 : lo M q k ≤ lo M q (k + 1) := lo_mono M q k.le_succ
    have m2 : lo M q (k + 1) ≤ M := by rw [← lo_end M q]; exact lo_mono M q hk'
    have h2 : dist (lo M q k) (lo M q (k + 1)) < δ := by
      have e : lo M q k - lo M q (k + 1) = -(1 / 2) ^ q := by
        unfold lo; push_cast; rw [one_div, inv_pow]; field_simp; ring
      rw [Real.dist_eq, e, abs_neg, abs_of_pos (by positivity)]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq) hQ
    have h3 := h1 _ ⟨lo_ge M q k, m1.trans m2⟩ _ ⟨lo_ge M q (k + 1), m2⟩ h2
    exact ((le_abs_self _).trans_lt h3).le
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

/-! ### The covariances of the runs -/

variable {n m : ℕ} {d : Survey n} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : SurveyRun d m Ω}
  {j : Fin m} {i : Fin n} {l : ℕ}

/-- The covariance is read from the record. -/
theorem exists_cov (hs : d.samples P r.h r.γ) (ha : Schedule.adapted d.b.U d.z P r.γ r.s .all) (φ : Test d.b.U) :
    ∃ v : Ω → ℝ, Measurable[readSigma P r.R] v ∧ ∀ᵐ x ∂P, v x = Vs r φ x := by
  obtain ⟨-, ⟨-, W, hW, hWe⟩, ⟨hR, F, hF, hFe⟩, -⟩ := N30_2FinJ.recovers_marks hs ha
  refine ⟨fun x => greenCov (points (W (F (hR.mk _ x)).1)) φ φ, (N25_4Fin.measurable_gc _).comp
    (hW.comp (measurable_fst.comp (hF.comp (N30_2Ker.measurable_mk_readSigma hR)))), ?_⟩
  filter_upwards [hWe, hFe, hR.ae_eq_mk] with x h1 h2 h3
  rw [← h3, h2]
  show greenCov (points (W (r.Z x))) φ φ = _
  rw [h1]; rfl

omit [MeasurableSpace Ω] in
theorem esc_tr (t t' : ℝ) (x : Ω) : x ∈ esc (tr r j i l t) → x ∈ esc (tr r j i l t') := by
  rintro (h | h)
  · exact Or.inl h
  · refine Or.inr fun k hk => ?_
    by_cases hkj : k = j
    · subst hkj; rw [tr_s] at hk; exact absurd hk (by simp)
    · have e : ∀ t, (tr r j i l t).s x k = r.s x k := fun t => Function.update_of_ne hkj _ _
      have h1 := h k
      rw [e] at h1 hk ⊢
      exact h1 hk

omit [MeasurableSpace Ω] in
theorem esc_run (t : ℝ) (x : Ω) (h : x ∈ esc r) : x ∈ esc (tr r j i l t) := by
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr fun k hk => ?_
    by_cases hkj : k = j
    · subst hkj; rw [tr_s] at hk; exact absurd hk (by simp)
    · have e : (tr r j i l t).s x k = r.s x k := Function.update_of_ne hkj _ _
      rw [e] at hk ⊢
      exact h k hk

omit [MeasurableSpace Ω] in
theorem good_tr (t : ℝ) (x : Ω) (h : x ∈ esc (tr r j i l t)) : x ∈ good (tr r j i l t) :=
  ⟨⟨j, by rw [tr_s]; simp⟩, h⟩

theorem cov_facts (hV : CutCov d) (hs : d.samples P r.h r.γ) (ha : ∀ᵐ x ∂P, d.cutsFit (r.γ x) (r.s x)) (φ : Test d.b.U)
    (t₀ : ℝ) : ∀ᵐ x ∂P, x ∈ esc (tr r j i l t₀) → (Continuous fun t => Vs (tr r j i l t) φ x) ∧
      (∀ t t', t ≤ t' → 0 ≤ Vs (tr r j i l t') φ x ∧ Vs (tr r j i l t') φ x ≤ Vs (tr r j i l t) φ x) ∧
      ∀ t t' σ, Tru r j i l t t' x σ → Vs r φ x = Vs (tr r j i l σ) φ x := by
  filter_upwards [hV P r.h r.γ hs, ha] with x hx hfit hesc
  have hfit' : d.cutsFit (r.γ x) ((tr r j i l t₀).s x) := by
    intro k
    by_cases hkj : k = j
    · subst hkj; rw [tr_s]; exact ⟨l, min_le_right _ _⟩
    · have e : (tr r j i l t₀).s x k = r.s x k := Function.update_of_ne hkj _ _
      rw [e]; exact hfit k
  have e1 : ((tr r j i l t₀).s x j).label = i := by rw [tr_s]
  have h1 := hx m ((tr r j i l t₀).s x) j hfit' hesc φ
  rw [e1] at h1
  have e2 : ∀ t, Vs (tr r j i l t) φ x = greenCov (points (Schedule.outside d.b.U d.z (r.γ x)
      (Function.update ((tr r j i l t₀).s x) j ⟨i, .cut (min t (Ray.endTime (around d.b.U (d.z i)) (r.γ x i) l)), true⟩)))
      φ φ := fun t => by
    unfold Vs SurveyRun.complement
    congr 3
    exact (upd_upd (r.s x) j i i _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · simp only [e2]; exact h1.1 l
  · intro t t' ht
    rw [e2, e2]; exact h1.2.1 l t t' ht
  · rintro t t' σ ⟨a1, a2, a3, a4, a5⟩
    have h2 : min σ (et d.b.U d.z (r.γ x) i l) = σ := min_eq_left a5.le
    have h3 := (agr_chg (r := r) (c := fun _ => .cut (min σ (et d.b.U d.z (r.γ x) i l))) a1 (by rw [h2]; exact a2)).out
    unfold Vs
    rw [h3]; rfl

end IGBlueprint.Lib.N30_5FinMk
