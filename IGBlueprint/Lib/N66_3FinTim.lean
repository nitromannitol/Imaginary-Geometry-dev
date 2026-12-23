import IGBlueprint.Lib.N66_3FinJnt
import IGBlueprint.Lib.N66_2FinRad

/-!
# Node 66.3: the observed times

`good_times`: a dense sequence of different times at which almost surely no mark is at the driver.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib

/-- A sequence of different points of a set whose complement has measure zero, dense in the half-line. -/
theorem dense_seq {S : Set ℝ} (h : ∀ᵐ x, x ∈ S) : ∃ s : ℕ → ℝ≥0, Function.Injective s ∧ DenseRange s ∧ ∀ i, ((s i : ℝ≥0) : ℝ) ∈ S := by
  have hd : Dense {t : ℝ≥0 | (t : ℝ) ∈ S} := by
    refine dense_iff_inter_open.2 fun O hO hne => ?_
    obtain ⟨t, ht⟩ := hne
    obtain ⟨b, hb, hsub⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds ht) ⟨t + 1, by simp⟩
    have h1 : (Ioo (t : ℝ) b ∩ S).Nonempty := by
      by_contra hn
      have h2 : volume (Ioo (t : ℝ) b) = 0 := measure_mono_null (fun x hx hxS => hn ⟨x, hx, hxS⟩) (ae_iff.1 h)
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
      exact absurd (NNReal.coe_lt_coe.2 hb) (by linarith)
    obtain ⟨x, hx, hxS⟩ := h1
    have h0 : 0 ≤ x := t.coe_nonneg.trans hx.1.le
    exact ⟨⟨x, h0⟩, hsub ⟨NNReal.coe_le_coe.1 hx.1.le, NNReal.coe_lt_coe.1 hx.2⟩, hxS⟩
  obtain ⟨T, hT, hTc, hTd⟩ := hd.exists_countable_dense_subset
  have hinf : T.Infinite := fun hf => by
    have h1 := hTd.closure_eq
    rw [hf.isClosed.closure_eq] at h1
    exact infinite_univ (h1 ▸ hf)
  have := hTc.to_subtype
  have := hinf.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := T)
  refine ⟨fun i => (e i).1, fun a b hab => e.injective (Subtype.ext hab), ?_, fun i => hT (e i).2⟩
  show Dense (range fun i => (e i).1)
  convert hTd using 1
  ext x; exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

/-- **Good times for a random continuous function.** -/
theorem ae_times {Ω ι : Type} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : ι → Ω → ℝ≥0 → ℝ} (hm : ∀ i t, AEMeasurable (fun ω => f i ω t) P)
    {B : Set ℝ} (hB : MeasurableSet B) (h : ∀ᵐ ω ∂P, ∀ i, Continuous (f i ω) ∧ ∀ T : ℝ≥0, ∀ᵐ x ∂volume.restrict (Icc 0 (T : ℝ)), f i ω x.toNNReal ∈ B) :
    ∀ᵐ x : ℝ, 0 ≤ x → ∀ᵐ ω ∂P, ∀ i, f i ω x.toNNReal ∈ B := by
  classical
  set q := TopologicalSpace.denseSeq ℝ≥0 with hq
  have hqd : DenseRange q := TopologicalSpace.denseRange_denseSeq ℝ≥0
  -- a measurable form of the function
  have h1 : ∀ᵐ ω ∂P, (∀ i, Continuous (f i ω) ∧ ∀ T : ℝ≥0, ∀ᵐ x ∂volume.restrict (Icc 0 (T : ℝ)), f i ω x.toNNReal ∈ B) ∧ ∀ i n, f i ω (q n) = (hm i (q n)).mk _ ω := by
    filter_upwards [h, ae_all_iff.2 fun i => ae_all_iff.2 fun n => (hm i (q n)).ae_eq_mk] with ω a b using ⟨a, b⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hA : ∀ ω ∈ Nᶜ, _ := fun ω hω => by_contra fun hn => hω (hN hn)
  set F : ι → ℝ≥0 → Ω → ℝ := fun i t ω => if ω ∈ Nᶜ then f i ω t else 0 with hF
  have hFc : ∀ i ω, Continuous fun t => F i t ω := fun i ω => by
    by_cases hω : ω ∈ Nᶜ
    · have : (fun t => F i t ω) = f i ω := funext fun t => ite_eq_left hω
      rw [this]; exact ((hA ω hω).1 i).1
    · have : (fun t => F i t ω) = fun _ => 0 := funext fun t => ite_eq_right hω
      rw [this]; exact continuous_const
  have hFq : ∀ i n, Measurable (F i (q n)) := fun i n => by
    have : F i (q n) = fun ω => if ω ∈ Nᶜ then (hm i (q n)).mk _ ω else 0 := by
      funext ω
      by_cases hω : ω ∈ Nᶜ
      · show ite _ _ _ = ite _ _ _
        rw [ite_eq_left hω, ite_eq_left hω]; exact (hA ω hω).2 i n
      · show ite _ _ _ = ite _ _ _
        rw [ite_eq_right hω, ite_eq_right hω]
    rw [this]; exact Measurable.ite hNm.compl (hm i (q n)).measurable_mk measurable_const
  have hFm : ∀ i t, Measurable (F i t) := fun i t => by
    obtain ⟨v, hv, hvt⟩ := mem_closure_iff_seq_limit.1 (hqd t)
    choose n hn using hv
    exact measurable_of_tendsto_metrizable (f := fun k => F i (q (n k))) (fun k => hFq i _) (tendsto_pi_nhds.2 fun ω => by
      have := ((hFc i ω).tendsto t).comp hvt
      refine this.congr fun k => ?_
      show F i (v k) ω = F i (q (n k)) ω
      rw [hn k])
  have hj : ∀ i, MeasurableSet {p : ℝ × Ω | F i p.1.toNNReal p.2 ∈ B} := fun i => by
    have h2 : Measurable (Function.uncurry (F i)) := measurable_uncurry_of_continuous_of_measurable (hFc i) (hFm i)
    exact (h2.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)) hB
  have hNae : ∀ᵐ ω ∂P, ω ∈ Nᶜ := ae_iff.2 (by simpa using hN0)
  have key : ∀ i, ∀ᵐ x ∂volume.restrict (Ici (0:ℝ)), ∀ᵐ ω ∂P, F i x.toNNReal ω ∈ B := fun i => by
    rw [Measure.ae_ae_comm (hj i)]
    filter_upwards [hNae] with ω hω
    have h3 := ((hA ω hω).1 i).2
    have e : Ici (0:ℝ) = ⋃ n : ℕ, Icc 0 (((n : ℝ≥0)) : ℝ) := by
      ext x; simp only [mem_Ici, mem_iUnion, mem_Icc, NNReal.coe_natCast]
      exact ⟨fun hx => by obtain ⟨n, hn⟩ := exists_nat_ge x; exact ⟨n, hx, hn⟩, fun ⟨n, hn⟩ => hn.1⟩
    rw [e, ae_restrict_iUnion_iff]
    intro n
    filter_upwards [h3 n] with x hx
    show ite _ _ _ ∈ B
    rw [ite_eq_left hω]; exact hx
  have h4 := ae_all_iff.2 key
  rw [ae_restrict_iff' measurableSet_Ici] at h4
  filter_upwards [h4] with x hx hx0
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [hx hx0 i, hNae] with ω a b
  have : F i x.toNNReal ω = f i ω x.toNNReal := ite_eq_left b
  rwa [this] at a

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **The observed times.** -/
theorem good_times (h35 : N51_1Fin.Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∃ s : ℕ → ℝ≥0, Function.Injective s ∧ DenseRange s ∧ ∀ i, ∀ᵐ g ∂w.field K, ∀ k : (w.circular K u).Idx, (radialTarget K w u g).gap (w.circular K u) k (s i) ∈ Ioo 0 (2 * π) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hm : AEMeasurable (radialTarget K w u) (w.field K) := (N51_1Fin.Tre.pth_of h35 hK hw hu).mR
  have h1 := ae_times (P := w.field K) (f := fun (k : (w.circular K u).Idx) g => (radialTarget K w u g).gap (w.circular K u) k) (fun k t => by
      have m1 : Measurable fun r : Radial => r.V k.val t := (measurable_pi_apply t).comp ((measurable_pi_apply k.val).comp N20_1Z.measurable_V)
      have m2 : Measurable fun r : Radial => r.W t := (measurable_pi_apply t).comp N20_1R.measurable_W
      exact ((m1.comp_aemeasurable hm).add_const _).sub (m2.comp_aemeasurable hm)) (measurableSet_Ioo (a := (0:ℝ)) (b := 2 * π))
    (by filter_upwards [N66_2Fin.radStep K w u hK hw hu] with g hg k
        exact ⟨(hg.2 k).cont, fun T => ((hg.2 k).coll T).1⟩)
  obtain ⟨s, a1, a2, a3⟩ := dense_seq h1
  refine ⟨s, a1, a2, fun i => ?_⟩
  have := a3 i (s i).coe_nonneg
  rwa [Real.toNNReal_coe] at this

end IGBlueprint.Lib.N66_3Fin
