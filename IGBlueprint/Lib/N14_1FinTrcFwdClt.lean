import IGBlueprint.Lib.N14_1FinTrcFwdClu

/-!
# The chance to visit a closed set, for marks in a cluster

`cluster`: if all marks of the word are on one side, in `[x, (1 + δ) x]`, with total force `r`, then the chance to visit a closed set is at most a constant times
the chance to visit it or the ball of radius `3 δ x`, for the word with one mark. The constant does not depend on `δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N11_3Fin (seg seg_trace run_cont)

attribute [-instance] curveTopology

local notation "I" => unitInterval

theorem sgn_abs (j : Side) : |j.sign| = 1 := by cases j <;> simp [Side.sign]

theorem side_or (i j : Side) : i = j ∨ i = j.opp := by cases i <;> cases j <;> simp [Side.opp]

theorem sgl_bdd (j : Side) (q r : ℝ) : (∀ i, ((sgl j q r).atSide i).length ≤ 1) ∧ ∀ i z, |(sgl j q r).cum i z| ≤ |r| := by
  obtain ⟨a1, a2⟩ := sgl_at j q r
  constructor
  · intro i
    rcases side_or i j with rfl | rfl
    · rw [a1]; exact le_rfl
    · rw [a2]; exact Nat.zero_le _
  · intro i z
    rcases side_or i j with rfl | rfl
    · rw [cum_sgl]; split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg r
    · rw [cum_nil a2, abs_zero]; exact abs_nonneg r

variable {Φ : SphereMap} {c : Curve} {k : ℝ}

theorem map_tr (hΦ : Cht Φ) (hc : c.trace ⊆ closure half) : (c.map Φ).trace = Φ '' c.trace := by
  show (Curve.ofFun (Φ ∘ c.run)).trace = _
  rw [N5_2.trace_ofFun (hΦ.cont.comp (run_cont c) fun s hs => hc ⟨s, hs, rfl⟩), image_comp]; rfl

theorem map_st (hΦ : Cht Φ) (hc : c.trace ⊆ closure half) : (c.map Φ).start = Φ c.start :=
  (N11_3Fin.ends_ofFun (hΦ.cont.comp (run_cont c) fun s hs => hc ⟨s, hs, rfl⟩)).1

theorem law_through (hk : ordinary k) (hΦ : Cht Φ) {w : Word} (hw : w.legal) {V : Set Sph} (hV : IsClosed V) {S : Set Curve} (hS : MeasurableSet S) :
    (⟨w, Φ⟩ : ChordData).law k {c | c.through V ∈ S} = chordal k w {c | (c.map Φ).through V ∈ S} := by
  have hSt : MeasurableSet {c : Curve | c.through V ∈ S} := N37_3.measurable_through hV hS
  show (chordal k w).map (fun c => c.map Φ) _ = _
  rw [Measure.map_apply_of_aemeasurable (N17_2Chart.aemeasurable_map isClosed_closure.isCompact hΦ.cont
    ((ae_path hk (N5_2.ready_of_legal hw) hw).mono fun c h => h.1)) hSt]
  rfl

/-- **Marks in a cluster.** -/
theorem cluster {k : ℝ} (hk : ordinary k) (N : ℕ) (B r : ℝ) (hB : 0 < B) (hr : -2 < r) : ∃ M : ℝ≥0∞, M ≠ ∞ ∧
    ∀ (w : Word) (j : Side) (x δ : ℝ), 0 < x → 0 < δ → δ ≤ 1 / 4 → w.legal → (∀ b, (⟨w, b⟩ : ChordData).bounded N B) → w.atSide j.opp = [] →
      w.total j = r → (∀ m ∈ w.atSide j, x ≤ |m.1| ∧ |m.1| ≤ (1 + δ) * x) → ∀ A : Set Sph, IsClosed A →
        chordal k w {c | (c.trace ∩ A).Nonempty} ≤ M * (chordal k (sgl j (j.sign * x) r) {c | (c.trace ∩ A).Nonempty} +
          chordal k (sgl j (j.sign * x) r) {c | (c.trace ∩ pt '' closedBall ((j.sign * x : ℝ) : ℂ) (3 * (δ * x))).Nonempty}) := by
  obtain ⟨M, hM, h⟩ := cluster_cut hk (max N 1) (max B |r|) (lt_max_of_lt_left hB)
  refine ⟨M, hM, fun w j x δ hx hδ hδ1 hw hb ho ht hm A hA => ?_⟩
  set q := j.sign * x with hq
  set ε := δ * x with hε
  have hε0 : 0 < ε := mul_pos hδ hx
  have hqa : |q| = x := by rw [hq, abs_mul, sgn_abs, one_mul, abs_of_pos hx]
  have hqs : 0 ≤ j.sign * q := by
    rw [hq, ← mul_assoc]; cases j <;> simp only [Side.sign] <;> linarith
  have hw' : (sgl j q r).legal := sgl_legal hqs hr
  obtain ⟨a1, a2⟩ := sgl_at j q r
  obtain ⟨hln, hcm⟩ := sgl_bdd j q r
  have hΦ : Cht (scq q ε) := scq_cht hε0
  have hc := isClosed_closure (s := (half : Set Sph))
  set V : Set Sph := scq q ε '' (closure half ∩ A) ∪ pt '' closedBall (0 : ℂ) 3 with hV
  have hVc : IsClosed V := (((hc.inter hA).isCompact.image_of_continuousOn (hΦ.cont.mono inter_subset_left)).isClosed).union
    (((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed)
  set S : Set Curve := {c | c.finish ∈ V ∧ Disjoint c.trace (pt '' closedBall (0 : ℂ) (5 / 2))} with hS
  have hSm : MeasurableSet S := (N11_3Fin.meas_finish hVc).inter
    (N19_1Rep.meas_miss ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed)
  have h1 := h w (sgl j q r) j q x ε hq hε0 (by rw [hε]; nlinarith) hw hw'
    (fun b s => ⟨((hb b s).1).trans (le_max_left _ _), fun z hz => ((hb b s).2 z hz).trans (le_max_left _ _)⟩)
    (fun b s => ⟨(hln s).trans (le_max_right _ _), fun z _ => (hcm s z).trans (le_max_right _ _)⟩) ho a2
    (by rw [ht]; unfold Word.total; rw [a1]; simp) (fun m hmm => ⟨(hm m hmm).1, (hm m hmm).2.trans (by rw [hε]; linarith)⟩)
    (fun m hmm => by rw [a1, List.mem_singleton] at hmm; rw [hmm]; exact ⟨hqa.ge, by show |q| ≤ _; linarith⟩) V hVc S hSm fun c hc => hc
  calc chordal k w {c | (c.trace ∩ A).Nonempty} ≤ chordal k w {c | (c.map (scq q ε)).through V ∈ S} := by
        refine measure_mono_ae ?_
        filter_upwards [ae_path hk (N5_2.ready_of_legal hw) hw] with c hc' hcA
        obtain ⟨p, hp, hpA⟩ := hcA
        refine stop_out hVc subset_union_right ?_ ⟨scq q ε p, by rw [map_tr hΦ hc'.1]; exact ⟨p, hp, rfl⟩, .inl ⟨p, ⟨hc'.1 hp, hpA⟩, rfl⟩⟩
        rw [map_st hΦ hc'.1, hc'.2]
        rintro ⟨z, hz, e⟩
        have h2 : (z : ℂ) = ((-(q / ε) : ℝ) : ℂ) := by
          have h3 : scq q ε (pt 0) = pt ((-(q / ε) : ℝ) : ℂ) := by
            show N17_2Chart.aff _ _ _ = _
            rw [N17_2Chart.aff_pt, mul_zero, zero_add]
          exact OnePoint.coe_injective (e.trans h3)
        rw [mem_closedBall_zero_iff, h2, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, hqa, abs_of_pos hε0, div_le_iff₀ hε0, hε] at hz
        nlinarith
    _ ≤ M * chordal k (sgl j q r) {c | (c.map (scq q ε)).through V ∈ S} := by rw [← law_through hk hΦ hw hVc hSm, ← law_through hk hΦ hw' hVc hSm]; exact h1
    _ ≤ _ := by
        gcongr
        refine (measure_mono_ae ?_).trans (measure_union_le _ _)
        filter_upwards [ae_path hk (N5_2.ready_of_legal hw') hw'] with c hc' hcS
        have h2 : ((c.map (scq q ε)).through V).finish ∈ (c.map (scq q ε)).trace := by
          obtain ⟨y, hy, -, -, e, -⟩ := N14_1FinTrc.through_seg (c.map (scq q ε)) hVc
          rw [e, (N11_3Fin.seg_ends (run_cont _) ⟨le_rfl, zero_le_one⟩ hy).2]; exact ⟨y, hy, rfl⟩
        rw [map_tr hΦ hc'.1] at h2
        obtain ⟨p, hp, e⟩ := h2
        have h3 : ((c.map (scq q ε)).through V).finish ∈ V := hcS.1
        rw [← e] at h3
        rcases h3 with ⟨p', ⟨a3, a4⟩, e'⟩ | ⟨z, hz, e'⟩
        · exact .inl ⟨p, hp, hΦ.inj a3 (hc'.1 hp) e' ▸ a4⟩
        · right
          obtain ⟨y, rfl⟩ : ∃ y : ℂ, p = pt y := ⟨value p, (N17_2Chart.pt_value fun h => by
            rw [h, scq_pole] at e'; exact OnePoint.coe_ne_infty _ e').symm⟩
          refine ⟨pt y, hp, y, ?_, rfl⟩
          have h4 : z = ((ε⁻¹ : ℝ) : ℂ) * y + ((-(q / ε) : ℝ) : ℂ) := OnePoint.coe_injective e'
          rw [mem_closedBall_zero_iff, h4, show ((ε⁻¹ : ℝ) : ℂ) * y + ((-(q / ε) : ℝ) : ℂ) = ((ε⁻¹ : ℝ) : ℂ) * (y - q) by push_cast; ring, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε0), inv_mul_le_iff₀ hε0] at hz
          rw [mem_closedBall, dist_eq_norm]; linarith

end IGBlueprint.Lib.N14_1FinTrcFwd
