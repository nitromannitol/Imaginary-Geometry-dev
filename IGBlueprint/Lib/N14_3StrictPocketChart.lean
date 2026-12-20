import QuantumZipper.Proofs.Complex.KernelChordKT2
import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Spec.Sec7.Lemma71EDomain
import InteractingSLE.Spec.Sec7.PocketStopFieldChart
import InteractingSLE.Spec.Sec7.PocketTraversal
import InteractingSLE.Spec.Supplement.SB2FinChain
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N14_1Side
import IGBlueprint.Lib.N14_1PocketClosure
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N5_2G

/-!
# Node 14.3 strict route: measurable left-normalized pocket chart and driven pocket curve

For a random simple chord `η : Ω → ℝ → ℂ` (measurable at fixed times for a sub-σ-algebra `𝓦`),
we construct:

* `leftDoubled_eq_connectedComponent`: `leftDoubled η` equals the connected component of
  `(leftBarrier η)ᶜ` containing `-1`.
* `exists_leftUniformizer_of_isSimpleChord`: every simple chord has a left-normalized uniformizer
  `φ : leftComponent η → ℍ` (`0 ↦ 0`, `∞ ↦ ∞`, `-1 ↦ -1`), obtained from the unique left pocket
  chart `q.chart` (`N14_1.exists_side_pocket` + `N14_1.base_eq`), with `points q.dom = leftComponent η`.
* `exists_measurable_leftUniformizer`: via `InteractingSLE.exists_measurable_normalizedChart` on
  `leftDoubled (η ω)` at `-1` composed with `slitDiskMap`, yields a `𝓦`-measurable left-normalized
  uniformizer `ψ_L ω : leftComponent (η ω) → ℍ`, together with a `PocketCoupling.IsPocketChartOn`
  chart `c` whose continuous derivative-logarithm lift vanishes as `z → -1`.
* `isDrivenCurve_inLeftPocket`: for a second simple chord `η₂` staying in `leftComponent η₁`,
  its pocket image `γ(u) := ψ_L (η₂ u)` (`γ 0 = 0`) is a driven curve (`IsDrivenCurve γ`) with
  unbounded trace in `ℍ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex Function Bornology
open scoped NNReal ENNReal Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N14_3Strict

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper QuantumZipper.CA
open QuantumZipper.CA.Kernel QuantumZipper.CA.Uniformizer
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.Sec7 InteractingSLE.Sec7.Lemma71E InteractingSLE.Sec7.PocketStopField
open InteractingSLE.Sec7.PocketTraversal

/-! ### `leftDoubled` as a connected component and its measurability -/

/-- The closed barrier bounding `leftDoubled η`: `η([0, ∞)) ∪ conj(η([0, ∞))) ∪ [0, ∞)`. -/
def leftBarrier (η : ℝ → ℂ) : Set ℂ :=
  η '' Ici (0 : ℝ) ∪ (fun t => conj (η t)) '' Ici (0 : ℝ) ∪ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re}

theorem isClosed_image_Ici_of_isSimpleChord {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    IsClosed (η '' Ici (0 : ℝ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  choose s hs hsu using hu
  have hbd : ∃ M : ℝ, ∀ k, ‖η (s k)‖ ≤ M := by
    obtain ⟨M, hM⟩ := hlim.norm.isBoundedUnder_le
    obtain ⟨N, hN⟩ := eventually_atTop.1 hM
    refine ⟨max M (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
      fun i => ‖u i‖), fun k => ?_⟩
    rw [hsu k]
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun i => ‖u i‖) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hη.2.2.2.2.eventually_gt_atTop M)
  have hsle : ∀ k, s k ≤ max T 0 := fun k => by
    by_contra hgt
    have h1 := hT (s k) ((le_max_left T 0).trans (le_of_not_ge hgt))
    linarith [hM k]
  obtain ⟨t₀, ht₀, φ, hφ, hts⟩ := isCompact_Icc.tendsto_subseq (x := s)
    (fun k => ⟨hs k, hsle k⟩)
  have hcont : ContinuousWithinAt η (Ici 0) t₀ := hη.2.1 t₀ ht₀.1
  have htlim : Tendsto (fun k => u (φ k)) atTop (𝓝 (η t₀)) := by
    have h1 : Tendsto (fun k => η (s (φ k))) atTop (𝓝 (η t₀)) :=
      hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hts
        (Eventually.of_forall fun k => hs (φ k)))
    exact h1.congr fun k => hsu (φ k)
  exact ⟨t₀, ht₀.1, tendsto_nhds_unique htlim (hlim.comp hφ.tendsto_atTop)⟩

theorem isClosed_leftBarrier {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    IsClosed (leftBarrier η) := by
  have h1 : IsClosed (η '' Ici (0 : ℝ)) := isClosed_image_Ici_of_isSimpleChord hη
  have h2 : IsClosed ((fun t => conj (η t)) '' Ici (0 : ℝ)) := by
    have heq : (fun t => conj (η t)) '' Ici (0 : ℝ) = (starRingEnd ℂ) ⁻¹' (η '' Ici (0 : ℝ)) := by
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp⟩
      · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by rw [← conj_conj z, ← h]⟩
    rw [heq]
    exact h1.preimage continuous_conj
  have h3 : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  exact (h1.union h2).union h3

private theorem im_nonneg_of_isSimpleChord {η : ℝ → ℂ} (hη : IsSimpleChord η) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ (η t).im := by
  rcases ht.lt_or_eq with hpos | rfl
  · exact le_of_lt (hη.2.2.2.1 t hpos)
  · rw [hη.1]; simp

theorem leftDoubled_disjoint_barrier {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    Disjoint (leftDoubled η) (leftBarrier η) := by
  rw [Set.disjoint_left]
  rintro z ((hz | ⟨w, hw, rfl⟩) | ⟨hz0, hzneg⟩) ((⟨t, ht, hzt⟩ | ⟨t, ht, hzt⟩) | ⟨h0, hre⟩)
  · exact hz.1.2 ⟨t, ht, hzt⟩
  · have h1 : 0 < z.im := leftComponent_subset_H η hz
    have h2 : z.im = -(η t).im := by rw [← hzt, conj_im]
    linarith [im_nonneg_of_isSimpleChord hη ht]
  · exact absurd h0 (ne_of_gt (leftComponent_subset_H η hz))
  · have h1 : 0 < w.im := leftComponent_subset_H η hw
    have h2 : (conj w).im = -w.im := conj_im w
    rw [← hzt] at h2
    linarith [im_nonneg_of_isSimpleChord hη ht]
  · have h1 : w = η t := by simpa using congrArg conj hzt.symm
    exact hw.1.2 ⟨t, ht, h1.symm⟩
  · have h1 : 0 < w.im := leftComponent_subset_H η hw
    rw [conj_im] at h0; linarith
  · rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with hpos | rfl
    · have h1 : (0 : ℝ) < (η t).im := hη.2.2.2.1 t hpos
      rw [hzt, hz0] at h1; linarith
    · rw [hη.1] at hzt; rw [← hzt] at hzneg; simp at hzneg
  · rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with hpos | rfl
    · dsimp only at hzt
      have h1 : (0 : ℝ) < (η t).im := hη.2.2.2.1 t hpos
      have h2 : (conj (η t)).im = -(η t).im := conj_im _
      rw [hzt, hz0] at h2; linarith
    · dsimp only at hzt
      rw [hη.1, map_zero] at hzt; rw [← hzt] at hzneg; simp at hzneg
  · linarith

/-- `leftDoubled η` is the connected component of `(leftBarrier η)ᶜ` containing `-1`. -/
theorem leftDoubled_eq_connectedComponent {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    leftDoubled η = connectedComponentIn (leftBarrier η)ᶜ (-1) := by
  have hsub : leftDoubled η ⊆ (leftBarrier η)ᶜ :=
    Set.disjoint_left.1 (leftDoubled_disjoint_barrier hη)
  have h1 : leftDoubled η ⊆ connectedComponentIn (leftBarrier η)ᶜ (-1) :=
    (isConnected_leftDoubled hη).isPreconnected.subset_connectedComponentIn
      (neg_one_mem_leftDoubled η) hsub
  refine Subset.antisymm h1 ?_
  have hopen := isOpen_leftDoubled hη
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
    isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun _ h1 h2 => h2 (subset_closure h1)) ?_
    ⟨-1, mem_connectedComponentIn (hsub (neg_one_mem_leftDoubled η)), neg_one_mem_leftDoubled η⟩
  intro z hz
  have hzC : z ∉ leftBarrier η := connectedComponentIn_subset _ _ hz
  by_cases hzL : z ∈ leftDoubled η
  · exact Or.inl hzL
  · right
    intro hcl
    apply hzC
    have hcl_union : closure (leftDoubled η) ⊆
        closure (leftComponent η) ∪ (starRingEnd ℂ) '' closure (leftComponent η) ∪
          closure {w : ℂ | w.im = 0 ∧ w.re < 0} := by
      unfold leftDoubled
      rw [closure_union, closure_union]
      have hconj : closure ((starRingEnd ℂ) '' leftComponent η) =
          (starRingEnd ℂ) '' closure (leftComponent η) := by
        rw [conj_image_eq_preimage, conj_image_eq_preimage]
        exact (Complex.conjCLE.toHomeomorph.preimage_closure _).symm
      rw [hconj]
    rcases lt_trichotomy 0 z.im with him | him | him
    · have hzcl : z ∈ closure (leftComponent η) := by
        rcases hcl_union hcl with (h | ⟨w, hw, rfl⟩) | h
        · exact h
        · have hw0 : w ∈ Hbar := closure_minimal
            (fun _ h' => QuantumZipper.H_subset_Hbar (leftComponent_subset_H η h'))
            QuantumZipper.isClosed_Hbar hw
          have hwim : 0 ≤ w.im := hw0
          rw [conj_im] at him; linarith
        · have hz0 : z.im = 0 := (closure_minimal (fun _ h' => h'.1)
            (isClosed_eq Complex.continuous_im continuous_const) h)
          linarith
      have hnotL : z ∉ leftComponent η := fun h => hzL (Or.inl (Or.inl h))
      have hfr : z ∈ frontier (leftComponent η) := by
        rw [(isOpen_leftComponent hη).frontier_eq]; exact ⟨hzcl, hnotL⟩
      rcases frontier_leftComponent_subset hη hfr with hzR | hzη
      · exact absurd hzR (ne_of_gt him)
      · exact Or.inl (Or.inl hzη)
    · have hre : 0 ≤ z.re := by
        by_contra hlt
        exact hzL (Or.inr ⟨him.symm, lt_of_not_ge hlt⟩)
      exact Or.inr ⟨him.symm, hre⟩
    · have hczH : 0 < (conj z).im := by rw [conj_im]; linarith
      have hczcl : conj z ∈ closure (leftComponent η) := by
        rcases hcl_union hcl with (h | ⟨w, hw, hwe⟩) | h
        · have hz0 : z ∈ Hbar := closure_minimal
            (fun _ h' => QuantumZipper.H_subset_Hbar (leftComponent_subset_H η h'))
            QuantumZipper.isClosed_Hbar h
          have hzim : 0 ≤ z.im := hz0
          linarith
        · rwa [← hwe, conj_conj]
        · have hz0 : z.im = 0 := (closure_minimal (fun _ h' => h'.1)
            (isClosed_eq Complex.continuous_im continuous_const) h)
          linarith
      have hnotL : conj z ∉ leftComponent η := fun h => hzL (Or.inl (Or.inr ⟨conj z, h, conj_conj z⟩))
      have hfr : conj z ∈ frontier (leftComponent η) := by
        rw [(isOpen_leftComponent hη).frontier_eq]; exact ⟨hczcl, hnotL⟩
      rcases frontier_leftComponent_subset hη hfr with hzR | ⟨t, ht, hte⟩
      · exact absurd hzR (ne_of_gt hczH)
      · exact Or.inl (Or.inr ⟨t, ht, by have := congrArg conj hte; simpa [conj_conj] using this⟩)

/-! ### Existence of `IsLeftUniformizer` and simple connectivity of `leftDoubled` -/

/-- Completed curve associated to a simple chord `η : ℝ → ℂ`. -/
def chordCurve (η : ℝ → ℂ) : Curve := completedTrace (fun t : ℝ≥0 => η t) ⊤

private theorem pt_mem_closure_half {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have hzcl : z ∈ closure QuantumZipper.H := by
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; exact hz
  exact closure_mono (fun w hw => by
    obtain ⟨u, hu, rfl⟩ := hw; exact N17_2Chart.mem_half.2 hu)
    (image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hzcl, rfl⟩)

private theorem tendsto_pt_pole_of_norm {η : ℝ → ℂ} (hinf : Tendsto (fun t => ‖η t‖) atTop atTop) :
    Tendsto (pt ∘ fun t : ℝ≥0 => η t) atTop (𝓝 pole) := by
  change Tendsto ((((↑) : ℂ → OnePoint ℂ) ∘ fun t : ℝ≥0 => η t)) atTop (𝓝 (OnePoint.infty : OnePoint ℂ))
  rw [← tendsto_comap_iff, OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact,
    ← Metric.cobounded_eq_cocompact]
  exact tendsto_norm_atTop_iff_cobounded.1 (hinf.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))

private theorem regular_of_isSimpleChord {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    N5_2.Regular (fun t : ℝ≥0 => η t) ⊤ := by
  refine ⟨?_, fun _ => tendsto_pt_pole_of_norm hη.2.2.2.2⟩
  exact (hη.2.1.comp_continuous continuous_subtype_val fun t => NNReal.coe_nonneg t).continuousOn

private theorem good_chordCurve {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    (chordCurve η).Simple ∧ (chordCurve η).run 0 = pt 0 ∧ (chordCurve η).run 1 = pole ∧
      (chordCurve η).trace ⊆ closure half ∧ Disjoint (chordCurve η).realTrace Side.left.ray := by
  have hreg := regular_of_isSimpleChord hη
  have hF := N5_2.continuousOn_ctFun hreg
  have hL := N5_2.clock_pos hreg
  set p := N5_2.rawOf (N5_2.ctFun (fun t : ℝ≥0 => η t) ⊤)
  have hpu : ∀ u : unitInterval, p u = N5_2.ctFun (fun t : ℝ≥0 => η t) ⊤ u := N1_2.ofFun_spec hF
  have hfin : (chordCurve η).finiteTrace = η '' Ici (0 : ℝ) := by
    rw [chordCurve, N5_2.finiteTrace_completed hreg]
    ext z; simp only [mem_image, mem_setOf_eq, le_top, true_and, mem_Ici]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, NNReal.coe_nonneg t, ht⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩⟩
  have hct_inj : ∀ u v : unitInterval, p u = p v → u = v := fun u v heq => by
    rw [hpu u, hpu v] at heq
    simp only [N5_2.ctFun] at heq
    by_cases hu1 : (u : ℝ) < 1 <;> by_cases hv1 : (v : ℝ) < 1
    · rw [if_pos hu1, if_pos hv1] at heq
      have hu_nn : 0 ≤ (u : ℝ) / (1 - (u : ℝ)) := div_nonneg u.2.1 (sub_pos.2 hu1).le
      have hv_nn : 0 ≤ (v : ℝ) / (1 - (v : ℝ)) := div_nonneg v.2.1 (sub_pos.2 hv1).le
      have h1 : (u : ℝ) / (1 - (u : ℝ)) = (v : ℝ) / (1 - (v : ℝ)) := by
        have h2 := OnePoint.coe_injective heq
        simp only [min_eq_right le_top, ENNReal.toNNReal_coe] at h2
        have h3 := hη.2.2.1 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) h2
        simpa [Real.coe_toNNReal _ hu_nn, Real.coe_toNNReal _ hv_nn] using h3
      have hdu : 1 - (u : ℝ) ≠ 0 := (sub_pos.2 hu1).ne'
      have hdv : 1 - (v : ℝ) ≠ 0 := (sub_pos.2 hv1).ne'
      rw [div_eq_div_iff hdu hdv] at h1
      exact Subtype.ext (by linarith)
    · rw [if_pos hu1, if_neg hv1] at heq; exact absurd heq (OnePoint.coe_ne_infty _)
    · rw [if_neg hu1, if_pos hv1] at heq; exact absurd heq.symm (OnePoint.coe_ne_infty _)
    · exact Subtype.ext (by linarith [u.2.2, v.2.2, not_lt.1 hu1, not_lt.1 hv1])
  have hsimple : (chordCurve η).Simple := by
    intro a ha b hb heq
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨a, ha⟩
    obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj p hL ⟨b, hb⟩
    have hae : a = (N4_3Rep.Phi p u : ℝ) := congrArg Subtype.val hu.symm
    have hbe : b = (N4_3Rep.Phi p v : ℝ) := congrArg Subtype.val hv.symm
    rw [hae, hbe, chordCurve, N5_2.completedTrace_eq, N5_2.run_Phi hF hL, N5_2.run_Phi hF hL] at heq
    have huv : u = v := hct_inj u v (by rw [hpu u, hpu v]; exact heq)
    rw [hae, hbe, huv]
  have h0 : (chordCurve η).run 0 = pt 0 := by
    have h0e : (0 : ℝ) = (N4_3Rep.Phi p 0 : ℝ) := by rw [N4_3Rep.Phi_zero p hL]; rfl
    rw [h0e, chordCurve, N5_2.completedTrace_eq, N5_2.run_Phi hF hL]
    simp [N5_2.ctFun, hη.1]
  have h1 : (chordCurve η).run 1 = pole := by
    have h1e : (1 : ℝ) = (N4_3Rep.Phi p 1 : ℝ) := by rw [N4_3Rep.Phi_one p hL]; rfl
    rw [h1e, chordCurve, N5_2.completedTrace_eq, N5_2.run_Phi hF hL]
    simp [N5_2.ctFun]
  have hcl : (chordCurve η).trace ⊆ closure half := by
    rintro z ⟨a, ha, rfl⟩
    obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨a, ha⟩
    have hae : a = (N4_3Rep.Phi p u : ℝ) := congrArg Subtype.val hu.symm
    rw [hae, chordCurve, N5_2.completedTrace_eq, N5_2.run_Phi hF hL]
    simp only [N5_2.ctFun]
    split_ifs with hu1
    · exact pt_mem_closure_half (im_nonneg_of_isSimpleChord hη (NNReal.coe_nonneg _))
    · exact N17_2Chart.pole_mem
  have hav : Disjoint (chordCurve η).realTrace Side.left.ray := by
    rw [Set.disjoint_left]
    intro x hx hxr
    have hxf : (x : ℂ) ∈ (chordCurve η).finiteTrace := hx
    rw [hfin] at hxf
    obtain ⟨t, ht, htx⟩ := hxf
    rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with hpos | rfl
    · have h1 : (0 : ℝ) < (η t).im := hη.2.2.2.1 t hpos
      rw [htx] at h1; simp at h1
    · rw [hη.1] at htx
      have hx0 : x = 0 := by exact_mod_cast htx.symm
      have : 0 < -1 * x := hxr
      linarith
  exact ⟨hsimple, h0, h1, hcl, hav⟩

/-- Every simple chord has a left-normalized uniformizer (`IsLeftUniformizer`), realized via its
unique left pocket chart `q` (`points q.dom = leftComponent η`). -/
theorem exists_leftUniformizer_of_isSimpleChord {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    ∃ (q : Pocket) (φ : ℂ → ℂ), q.ofChord (chordCurve η) ∧ q.side = .left ∧
      points q.dom = leftComponent η ∧ IsLeftUniformizer η φ ∧
      ∃ a : ℝ, 0 < a ∧ EqOn (fun w => q.chart (pt (a * w))) (fun w => pt (invFunOn φ (leftComponent η) w)) H := by
  obtain ⟨hsimple, h0, h1, hcl, hav⟩ := good_chordCurve hη
  obtain ⟨q, hq, hqs, hq0, hq1⟩ := N14_1.exists_side_pocket hsimple h0 h1 hcl .left hav
  have hreg := regular_of_isSimpleChord hη
  have hfin : (chordCurve η).finiteTrace = η '' Ici (0 : ℝ) := by
    rw [chordCurve, N5_2.finiteTrace_completed hreg]
    ext z; simp only [mem_image, mem_setOf_eq, le_top, true_and, mem_Ici]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, NNReal.coe_nonneg t, ht⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩⟩
  have hbase : q.base = Side.left.physicalRay := N14_1.base_eq' hsimple h0 h1 hav hq hqs
  -- Identify `points q.dom = leftComponent η`
  have hdom_eq : points q.dom = leftComponent η := by
    obtain ⟨z₀, hz₀, hcc⟩ := N14_1.dom_eq hq
    rw [hfin] at hcc
    -- Show `zStar η ∈ points q.dom` (near `-1` in `H`!)
    have hm1 : realPt (-1 : ℝ) ∈ q.base := hbase ▸ ⟨-1, by show (0 : ℝ) < -1 * (-1); norm_num, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hm1
    have hm1_cl : realPt (-1 : ℝ) ∈ closure (onSphere q.dom) := by
      have hsc := hq.2.2.2.2.1
      have hw_cl : w ∈ closure half := by
        obtain ⟨r, -, rfl⟩ := hw; exact pt_mem_closure_half (by simp)
      have him_cl : q.chart '' closure half ⊆ closure (onSphere q.dom) := by
        rw [← N14_1.pocket_chart_image_closure hq]
      exact him_cl ⟨w, hw_cl, hwe⟩
    obtain ⟨δ, hδ, hnear⟩ := mem_leftComponent_of_near_neg hη (x := -1) (by norm_num)
    have hOpen : IsOpen (pt '' ball ((-1 : ℝ) : ℂ) δ) := N6_3Nest.isOpen_pt_image isOpen_ball
    have hnhds : pt '' ball ((-1 : ℝ) : ℂ) δ ∈ 𝓝 (realPt (-1 : ℝ)) :=
      hOpen.mem_nhds ⟨((-1 : ℝ) : ℂ), mem_ball_self hδ, rfl⟩
    obtain ⟨p, ⟨z, hzB, rfl⟩, ⟨z', hz'd, hz'e⟩⟩ := mem_closure_iff_nhds.1 hm1_cl _ hnhds
    have hzz' : z = z' := OnePoint.coe_injective hz'e.symm
    subst hzz'
    have hzC : z ∈ connectedComponentIn (H \ η '' Ici 0) z₀ := hcc ▸ hz'd
    have hzH : z ∈ H := (connectedComponentIn_subset _ _ hzC).1
    have hzL : z ∈ leftComponent η := hnear z hzH (mem_ball.1 hzB)
    rw [hcc, leftComponent_eq hη]
    have hc1 : connectedComponentIn (H \ η '' Ici 0) z₀ = connectedComponentIn (H \ η '' Ici 0) z :=
      connectedComponentIn_eq hzC
    have hzL' : z ∈ connectedComponentIn (H \ η '' Ici 0) (zStar η) := by
      change z ∈ connectedComponentIn (slitH η) (zStar η)
      rwa [← leftComponent_eq hη]
    have hc2 : connectedComponentIn (H \ η '' Ici 0) (zStar η) = connectedComponentIn (H \ η '' Ici 0) z :=
      connectedComponentIn_eq hzL'
    exact hc1.trans hc2.symm
  -- Build the normalized inverse `φ₀ := invFunOn (localCoord q.chart) H` and scale so `φ(-1) = -1`!
  obtain ⟨hqd, hqm, hqi, hqim, -⟩ := N4_5J.pocket_facts hq
  rw [hdom_eq] at hqim
  have hsc := hq.2.2.2.2.1
  rw [hq0, hq1, h0, h1] at hsc
  have hm1_base : realPt (-1 : ℝ) ∈ q.chart '' Side.left.physicalRay := by
    have : q.base = q.chart '' Side.left.physicalRay := by unfold Pocket.base bank; rw [hqs]
    rw [← this, hbase]
    exact ⟨-1, show (0 : ℝ) < -1 * (-1) by norm_num, rfl⟩
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀e⟩ := hm1_base
  have hr₀_neg : r₀ < 0 := by have : 0 < -1 * r₀ := hr₀; linarith
  set a : ℝ := -r₀
  have ha : 0 < a := by linarith
  set φ₀ : ℂ → ℂ := invFunOn (localCoord q.chart) H
  set φ : ℂ → ℂ := fun z => φ₀ z / (a : ℂ)
  have hbij₀ : BijOn (localCoord q.chart) H (leftComponent η) := ⟨fun z hz => hqim ▸ mem_image_of_mem _ hz, hqi, hqim.symm.subset⟩
  have hφ₀_bij : BijOn φ₀ (leftComponent η) H := hbij₀.symm hbij₀.invOn_invFunOn.symm
  have hφ₀_diff : DifferentiableOn ℂ φ₀ (leftComponent η) :=
    (isConformalBijection_invFunOn isOpen_H ⟨hqd, hbij₀⟩).1
  have hdiv_bij : BijOn (fun w : ℂ => w / (a : ℂ)) H H :=
    ⟨fun w hw => by show 0 < (w / (a : ℂ)).im; rw [div_ofReal_im]; exact div_pos hw ha,
     fun w₁ _ w₂ _ h => by
       have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
       have := congrArg (· * (a : ℂ)) h; simpa [div_mul_cancel₀ _ ha'] using this,
     fun w hw => ⟨(a : ℂ) * w, by show 0 < ((a : ℂ) * w).im; simp [mul_pos ha hw],
       by have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'; field_simp [ha']⟩⟩
  have hφ_bij : BijOn φ (leftComponent η) H := hdiv_bij.comp hφ₀_bij
  have hφ_diff : DifferentiableOn ℂ φ (leftComponent η) := hφ₀_diff.div_const (a : ℂ)
  -- Boundary limits of `φ₀` at `0`, `∞`, `-1` come from continuity of `InverseOn q.chart (closure half)`!
  have hinv_cont : ContinuousOn (InverseOn q.chart (closure half)) (q.chart '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hsc.1.1.2 hsc.2
  have hinv_eq : ∀ z ∈ leftComponent η, InverseOn q.chart (closure half) (pt z) = pt (φ₀ z) := fun z hz => by
    have hmem : φ₀ z ∈ H := hφ₀_bij.mapsTo hz
    have heq : q.chart (pt (φ₀ z)) = pt z := by
      have h1 : localCoord q.chart (φ₀ z) = z := hbij₀.invOn_invFunOn.2 hz
      have h2 : q.chart (pt (φ₀ z)) ∈ onSphere q.dom := hsc.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hmem)
      obtain ⟨u, -, hue⟩ := h2
      have hu : u = z := by rw [← h1]; change u = value (q.chart (pt (φ₀ z))); rw [← hue]; rfl
      rw [← hue, hu]
    exact hsc.2 (N14_1.inverseOn_spec (show pt z ∈ q.chart '' closure half from
      ⟨pt (φ₀ z), subset_closure (N17_2Chart.mem_half.2 hmem), heq⟩)).1
      (subset_closure (N17_2Chart.mem_half.2 hmem))
      ((N14_1.inverseOn_spec (show pt z ∈ q.chart '' closure half from
        ⟨pt (φ₀ z), subset_closure (N17_2Chart.mem_half.2 hmem), heq⟩)).2.trans heq.symm)
  have hcl_sub : closure (onSphere q.dom) ⊆ q.chart '' closure half := by
    rw [N14_1.pocket_chart_image_closure hq]
  have htend_pt : ∀ {z₀ w₀ : ℂ}, q.chart (pt w₀) = pt z₀ → w₀ ∈ Hbar →
      Tendsto φ₀ (𝓝[leftComponent η] z₀) (𝓝 w₀) := by
    intro z₀ w₀ hqw hw₀
    have hwcl : pt w₀ ∈ closure half := pt_mem_closure_half hw₀
    have hzmem : pt z₀ ∈ q.chart '' closure half := ⟨pt w₀, hwcl, hqw⟩
    have hinv0 : InverseOn q.chart (closure half) (pt z₀) = pt w₀ :=
      hsc.2 (N14_1.inverseOn_spec hzmem).1 hwcl ((N14_1.inverseOn_spec hzmem).2.trans hqw.symm)
    have hlim_sph : Tendsto (fun z => InverseOn q.chart (closure half) (pt z))
        (𝓝[leftComponent η] z₀) (𝓝 (pt w₀)) := by
      rw [← hinv0]
      refine (hinv_cont _ hzmem).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hcl_sub (subset_closure ⟨z, hdom_eq ▸ hz, rfl⟩)
    have hlim_pt : Tendsto (fun z => pt (φ₀ z)) (𝓝[leftComponent η] z₀) (𝓝 (pt w₀)) :=
      hlim_sph.congr' (eventually_nhdsWithin_of_forall fun z hz => hinv_eq z hz)
    exact (OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff (f := φ₀)).2 hlim_pt
  have hφ_zero : Tendsto φ (𝓝[leftComponent η] 0) (𝓝 0) := by
    have h0' := htend_pt (z₀ := 0) (w₀ := 0) hsc.1.2.1 (by simp [Hbar])
    simpa [φ] using h0'.div_const (a : ℂ)
  have hφ_m1 : Tendsto φ (𝓝[leftComponent η] (-1)) (𝓝 (-1)) := by
    have hr₀e' : q.chart (pt (r₀ : ℂ)) = pt (-1 : ℂ) := by simpa [realPt] using hr₀e
    have hm1 := htend_pt (z₀ := -1) (w₀ := (r₀ : ℂ)) hr₀e' (by simp [Hbar])
    have heq : ((r₀ : ℂ) / (a : ℂ)) = -1 := by
      have hr0 : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₀_neg.ne
      simp only [a, Complex.ofReal_neg, div_neg, div_self hr0]
    simpa [φ, heq] using hm1.div_const (a : ℂ)
  have hφ_inf : Tendsto (fun z => ‖φ z‖) (cobounded ℂ ⊓ 𝓟 (leftComponent η)) atTop := by
    have hpole : pt 0 ∈ closure half ∧ pole ∈ closure half := ⟨N17_2Chart.pt_zero_mem, N17_2Chart.pole_mem⟩
    have hinv_pole : InverseOn q.chart (closure half) pole = pole :=
      hsc.2 (N14_1.inverseOn_spec ⟨pole, hpole.2, hsc.1.2.2⟩).1 hpole.2
        ((N14_1.inverseOn_spec ⟨pole, hpole.2, hsc.1.2.2⟩).2.trans hsc.1.2.2.symm)
    have hlim_sph : Tendsto (fun z => pt (φ₀ z)) (cobounded ℂ ⊓ 𝓟 (leftComponent η)) (𝓝 pole) := by
      have h1' : Tendsto (fun z => InverseOn q.chart (closure half) (pt z))
          (cobounded ℂ ⊓ 𝓟 (leftComponent η)) (𝓝 pole) := by
        rw [← hinv_pole]
        refine (hinv_cont _ ⟨pole, hpole.2, hsc.1.2.2⟩).tendsto.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hcob : Tendsto (pt : ℂ → Sph) (cobounded ℂ) (𝓝 pole) := by
            have hid : Tendsto (id : ℂ → ℂ) (cobounded ℂ) (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) := by
              rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
              exact tendsto_id
            exact tendsto_comap_iff.1 hid
          exact hcob.mono_left inf_le_left
        · exact Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz =>
            hcl_sub (subset_closure ⟨z, hdom_eq ▸ hz, rfl⟩))
      exact h1'.congr' (Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz => hinv_eq z hz))
    have hnorm0 : Tendsto (fun z => ‖φ₀ z‖) (cobounded ℂ ⊓ 𝓟 (leftComponent η)) atTop := by
      have h2 : Tendsto φ₀ (cobounded ℂ ⊓ 𝓟 (leftComponent η))
          (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
        tendsto_comap_iff.2 hlim_sph
      rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
      exact tendsto_norm_cocompact_atTop.comp h2
    have hscaled : Tendsto (fun z => ‖φ₀ z‖ / a) (cobounded ℂ ⊓ 𝓟 (leftComponent η)) atTop :=
      Filter.Tendsto.atTop_div_const ha hnorm0
    refine hscaled.congr fun z => ?_
    simp [φ, Complex.norm_real, Real.norm_of_nonneg ha.le]
  refine ⟨q, φ, hq, hqs, hdom_eq, ⟨⟨hφ_bij, hφ_diff, hφ_zero, hφ_inf⟩, hφ_m1⟩, a, ha, fun w hw => ?_⟩
  have haw : (a : ℂ) * w ∈ H := by show 0 < ((a : ℂ) * w).im; simp [mul_pos ha hw]
  have hloc_mem : localCoord q.chart ((a : ℂ) * w) ∈ leftComponent η := hbij₀.mapsTo haw
  have hφ_eq : φ (localCoord q.chart ((a : ℂ) * w)) = w := by
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    simp only [φ, φ₀, hbij₀.invOn_invFunOn.1 haw]
    field_simp [ha']
  have hinv_w : invFunOn φ (leftComponent η) w = localCoord q.chart ((a : ℂ) * w) := by
    conv_lhs => rw [← hφ_eq]
    exact hφ_bij.invOn_invFunOn.1 hloc_mem
  dsimp only
  rw [hinv_w]
  have h2 : q.chart (pt ((a : ℂ) * w)) ∈ onSphere q.dom := hsc.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 haw)
  obtain ⟨u, -, hue⟩ := h2
  have hu : localCoord q.chart ((a : ℂ) * w) = u := by
    change value (q.chart (pt ((a : ℂ) * w))) = u; rw [← hue]; rfl
  rw [hu, hue]

theorem isSimplyConnected_leftDoubled {η : ℝ → ℂ} (hη : IsSimpleChord η) :
    IsSimplyConnected (leftDoubled η) := by
  obtain ⟨-, φ, -, -, -, hφ, -⟩ := exists_leftUniformizer_of_isSimpleChord hη
  obtain ⟨Φ, hDo, hΦd, hΦb, -, -, -⟩ := leftReflection η φ hη hφ
  have hS_conf : IsConformalBijection slitDiskMap (ball (0 : ℂ) 1) slitNeg :=
    ⟨differentiableOn_slitDiskMap, ⟨mapsTo_slitDiskMap, injOn_slitDiskMap, image_slitDiskMap.symm.subset⟩⟩
  have hΦ_inv := isConformalBijection_invFunOn hDo ⟨hΦd, hΦb⟩
  have hcomp : IsConformalBijection (invFunOn Φ (leftDoubled η) ∘ slitDiskMap) (ball (0 : ℂ) 1) (leftDoubled η) :=
    ⟨hΦ_inv.1.comp hS_conf.1 hS_conf.2.mapsTo, hΦ_inv.2.comp hS_conf.2⟩
  exact InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_ball hcomp
    (InteractingSLE.isSimplyConnected_ball (0 : ℂ) one_pos)

/-! ### `𝓦`-measurable left-normalized uniformizer and pocket chart -/

private theorem measurableSet_closedBall_subset_leftDoubled {Ω : Type*} {𝓦 : MeasurableSpace Ω}
    {η : Ω → ℝ → ℂ} (hη : ∀ ω, IsSimpleChord (η ω))
    (hm : ∀ t : ℝ, 0 ≤ t → Measurable[𝓦] fun ω => η ω t) (c : ℂ) (r : ℝ) :
    MeasurableSet[𝓦] {ω | closedBall c r ⊆ leftDoubled (η ω)} := by
  letI : MeasurableSpace Ω := 𝓦
  have heq : {ω | closedBall c r ⊆ leftDoubled (η ω)} =
      {ω | closedBall c r ⊆ connectedComponentIn (leftBarrier (η ω))ᶜ (-1)} := by
    ext ω; simp only [mem_setOf_eq, leftDoubled_eq_connectedComponent (hη ω)]
  rw [heq]
  have hUo : ∀ ω, IsOpen (leftBarrier (η ω))ᶜ := fun ω => (isClosed_leftBarrier (hη ω)).isOpen_compl
  have hUm : ∀ (c' : ℂ) (r' : ℝ), MeasurableSet {ω | closedBall c' r' ⊆ (leftBarrier (η ω))ᶜ} := fun c' r' => by
    have hset : {ω | closedBall c' r' ⊆ (leftBarrier (η ω))ᶜ} =
        {ω | closedBall c' r' ∩ η ω '' Ici (0 : ℝ) = ∅} ∩
        {ω | closedBall c' r' ∩ (fun t => conj (η ω t)) '' Ici (0 : ℝ) = ∅} ∩
        {_ω | closedBall c' r' ∩ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} = ∅} := by
      ext ω
      show closedBall c' r' ⊆ (leftBarrier (η ω))ᶜ ↔ _
      rw [leftBarrier, subset_compl_iff_disjoint_right, disjoint_union_right, disjoint_union_right,
        disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty]
      rfl
    rw [hset]
    refine ((measurableSet_closedBall_inter_image_eq_empty (fun ω => (hη ω).2.1) hm c' r').inter ?_).inter
      (MeasurableSet.const _)
    exact measurableSet_closedBall_inter_image_eq_empty
      (fun ω => continuous_conj.continuousOn.comp (hη ω).2.1 (mapsTo_univ _ _))
      (fun t ht => continuous_conj.measurable.comp (hm t ht)) c' r'
  have hpU : ∀ ω, (-1 : ℂ) ∈ (leftBarrier (η ω))ᶜ := fun ω =>
    Set.disjoint_left.1 (leftDoubled_disjoint_barrier (hη ω)) (neg_one_mem_leftDoubled (η ω))
  exact measurableSet_closedBall_subset_component hUo hUm (e := fun _ => (-1 : ℂ)) (Np := fun _ => 0)
    measurable_const hpU c r

/-- **Measurable left-normalized uniformizer and pocket chart.**
For any family of simple chords `η : Ω → ℝ → ℂ` measurable at fixed times for `𝓦`, there exist
a `𝓦`-measurable left-normalized uniformizer `ψ_L : Ω → ℂ → ℂ` and a pocket chart `c : Ω → Chart`
(`PocketCoupling.IsPocketChartOn 𝓦 univ (fun ω => leftComponent (η ω)) ψ_L c`) whose lift vanishes
as `z → -1`. -/
theorem exists_measurable_leftUniformizer {Ω : Type*} {𝓦 : MeasurableSpace Ω}
    {η : Ω → ℝ → ℂ} (hη : ∀ ω, IsSimpleChord (η ω))
    (hm : ∀ t : ℝ, 0 ≤ t → Measurable[𝓦] fun ω => η ω t) :
    ∃ (ψ_L : Ω → ℂ → ℂ) (c : Ω → Chart),
      (∀ ω, IsLeftUniformizer (η ω) (ψ_L ω)) ∧
      (∀ ω, IsConformalBijection (ψ_L ω) (leftComponent (η ω)) H) ∧
      (∀ z, MeasurableSet[𝓦] {ω | z ∈ leftComponent (η ω)}) ∧
      (∀ z, Measurable[𝓦] ({ω | z ∈ leftComponent (η ω)}.indicator fun ω => ψ_L ω z)) ∧
      PocketCoupling.IsPocketChartOn 𝓦 univ (fun ω => leftComponent (η ω)) ψ_L c ∧
      (∀ ω, Tendsto (c ω).2.2 (𝓝[leftComponent (η ω)] (-1)) (𝓝 0)) := by
  letI : MeasurableSpace Ω := 𝓦
  obtain ⟨Φ, hΦ_props, hΦ_zero, hΦ_meas⟩ := exists_measurable_normalizedChart
    (U := fun ω => leftDoubled (η ω)) (a := -1)
    (fun ω => isOpen_leftDoubled (hη ω)) (fun ω => isConnected_leftDoubled (hη ω))
    (fun ω => isSimplyConnected_leftDoubled (hη ω)) (fun ω => leftDoubled_ne_univ)
    (fun ω => neg_one_mem_leftDoubled (η ω))
    (fun c r => measurableSet_closedBall_subset_leftDoubled hη hm c r)
  set ψ_L : Ω → ℂ → ℂ := fun ω z => slitDiskMap (Φ ω z)
  -- Identify `ψ_L ω` with the unique `LeftReflection` of `IsLeftUniformizer`!
  have hψ_eq : ∀ ω, ∃ φ : ℂ → ℂ, IsLeftUniformizer (η ω) φ ∧ EqOn (ψ_L ω) φ (leftComponent (η ω)) ∧
      DifferentiableOn ℂ (ψ_L ω) (leftDoubled (η ω)) ∧ ψ_L ω (-1) = -1 ∧ 0 < deriv (ψ_L ω) (-1) := by
    intro ω
    obtain ⟨-, φ, -, -, -, hφ, -⟩ := exists_leftUniformizer_of_isSimpleChord (hη ω)
    obtain ⟨Ψ, hDo, hΨd, hΨb, hΨm1, hΨdpos, hΨeq⟩ := leftReflection (η ω) φ (hη ω) hφ
    have hS_conf : IsConformalBijection slitDiskMap (ball (0 : ℂ) 1) slitNeg :=
      ⟨differentiableOn_slitDiskMap, ⟨mapsTo_slitDiskMap, injOn_slitDiskMap, image_slitDiskMap.symm.subset⟩⟩
    have hS_inv := isConformalBijection_invFunOn isOpen_ball hS_conf
    have hS0 : slitDiskMap 0 = -1 := slitDiskMap_zero
    have hSdpos : 0 < deriv slitDiskMap 0 := by
      have hd1 : HasDerivAt halfMob (-2) 0 := by
        simpa using hasDerivAt_halfMob (w := 0) (by norm_num)
      have hd2 : HasDerivAt slitDiskMap 4 0 := by
        have hsq := (hd1.pow 2).neg
        have hval : -(↑(2 : ℕ) * (halfMob 0) ^ (2 - 1) * (-2 : ℂ)) = 4 := by
          simp [halfMob]; norm_num
        rw [hval] at hsq
        exact hsq
      rw [hd2.deriv]; exact Complex.lt_def.2 ⟨by norm_num, by simp⟩
    set Φ' : ℂ → ℂ := invFunOn slitDiskMap (ball (0 : ℂ) 1) ∘ Ψ
    have hΦ'_conf : IsConformalBijection Φ' (leftDoubled (η ω)) (ball (0 : ℂ) 1) :=
      ⟨hS_inv.1.comp hΨd hΨb.mapsTo, hS_inv.2.comp hΨb⟩
    have hΦ'_m1 : Φ' (-1) = 0 := by
      show invFunOn slitDiskMap (ball (0 : ℂ) 1) (Ψ (-1)) = 0
      rw [hΨm1, ← hS0]
      exact hS_conf.2.invOn_invFunOn.1 (mem_ball_self one_pos)
    have hΦ'_dpos : 0 < deriv Φ' (-1) := by
      have hdS : HasDerivAt (invFunOn slitDiskMap (ball (0 : ℂ) 1)) (deriv slitDiskMap 0)⁻¹ (-1) := by
        rw [← hS0]
        exact Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hS_conf.1 hS_conf.2.injOn (mem_ball_self one_pos)
      have hdΨ : HasDerivAt Ψ (deriv Ψ (-1)) (-1) :=
        (hΨd.differentiableAt (hDo.mem_nhds (neg_one_mem_leftDoubled (η ω)))).hasDerivAt
      rw [← hΨm1] at hdS
      have hcomp := hdS.comp (-1) hdΨ
      rw [hcomp.deriv]
      exact inv_mul_pos_of_pos hSdpos hΨdpos
    -- Uniqueness of normalized Riemann map `leftDoubled (η ω) → ball 0 1`!
    have hΦ_eq_Φ' : EqOn (Φ ω) Φ' (leftDoubled (η ω)) := by
      have hinvΦ := isConformalBijection_invFunOn hDo (hΦ_props ω).1
      set g : ℂ → ℂ := Φ' ∘ invFunOn (Φ ω) (leftDoubled (η ω))
      have hg_conf : IsConformalBijection g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
        ⟨hΦ'_conf.1.comp hinvΦ.1 hinvΦ.2.mapsTo, hΦ'_conf.2.comp hinvΦ.2⟩
      have hinv0 : invFunOn (Φ ω) (leftDoubled (η ω)) 0 = -1 := by
        rw [← (hΦ_props ω).2.1]
        exact (hΦ_props ω).1.2.invOn_invFunOn.1 (neg_one_mem_leftDoubled (η ω))
      have hg0 : g 0 = 0 := by simp [g, hinv0, hΦ'_m1]
      obtain ⟨u, hunorm, hgeq⟩ := exists_rotation_of_bijOn_ball hg_conf.1 hg_conf.2 hg0
      have hgd : deriv g 0 = u := by
        have h1 : HasDerivAt (fun z => u * z) u 0 := by simpa using (hasDerivAt_id 0).const_mul u
        exact (h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
          hgeq)).deriv
      have hgpos : 0 < deriv g 0 := by
        have hd1 : HasDerivAt (invFunOn (Φ ω) (leftDoubled (η ω))) (deriv (Φ ω) (-1))⁻¹ 0 := by
          rw [← (hΦ_props ω).2.1]
          exact Koebe.hasDerivAt_invFunOn_of_injOn hDo (hΦ_props ω).1.1 (hΦ_props ω).1.2.injOn
            (neg_one_mem_leftDoubled (η ω))
        have hd2 : HasDerivAt Φ' (deriv Φ' (-1)) (-1) :=
          (hΦ'_conf.1.differentiableAt (hDo.mem_nhds (neg_one_mem_leftDoubled (η ω)))).hasDerivAt
        rw [← hinv0] at hd2
        have hcomp := hd2.comp 0 hd1
        rw [hcomp.deriv, hinv0, mul_comm]
        exact inv_mul_pos_of_pos (hΦ_props ω).2.2 hΦ'_dpos
      rw [hgd] at hgpos
      have hu1 : u = 1 := by
        obtain ⟨r, hr, rfl⟩ := exists_ofReal_of_pos hgpos
        simp only [Complex.norm_real, Real.norm_of_nonneg hr.le] at hunorm
        rw [hunorm, Complex.ofReal_one]
      intro z hz
      have h1 := hgeq ((hΦ_props ω).1.2.mapsTo hz)
      simp only [g, Function.comp_apply, hu1, one_mul, (hΦ_props ω).1.2.invOn_invFunOn.1 hz] at h1
      exact h1.symm
    have hψ_eq_Ψ : EqOn (ψ_L ω) Ψ (leftDoubled (η ω)) := fun z hz => by
      simp only [ψ_L, hΦ_eq_Φ' hz, Φ', Function.comp_apply]
      exact hS_conf.2.invOn_invFunOn.2 (hΨb.mapsTo hz)
    refine ⟨φ, hφ, fun z hz => (hψ_eq_Ψ (leftComponent_subset_leftDoubled (η ω) hz)).trans (hΨeq hz),
      hΨd.congr hψ_eq_Ψ, (hψ_eq_Ψ (neg_one_mem_leftDoubled (η ω))).trans hΨm1, ?_⟩
    have hdeq : deriv (ψ_L ω) (-1) = deriv Ψ (-1) :=
      (Filter.eventuallyEq_of_mem (hDo.mem_nhds (neg_one_mem_leftDoubled (η ω))) hψ_eq_Ψ).deriv_eq
    rwa [hdeq]
  have hψ_unif : ∀ ω, IsLeftUniformizer (η ω) (ψ_L ω) := fun ω => by
    obtain ⟨φ, hφ, heq, -, -, -⟩ := hψ_eq ω
    refine ⟨⟨hφ.1.1.congr heq.symm, hφ.1.2.1.congr heq,
      hφ.1.2.2.1.congr' (eventually_nhdsWithin_of_forall fun z hz => (heq hz).symm),
      hφ.1.2.2.2.congr' (Filter.eventually_inf_principal.2 (Eventually.of_forall fun z hz =>
        congrArg norm (heq hz).symm))⟩,
      hφ.2.congr' (eventually_nhdsWithin_of_forall fun z hz => (heq hz).symm)⟩
  have hψ_conf : ∀ ω, IsConformalBijection (ψ_L ω) (leftComponent (η ω)) H := fun ω =>
    ⟨(hψ_unif ω).1.2.1, (hψ_unif ω).1.1⟩
  have hCm : ∀ z, MeasurableSet {ω | z ∈ leftComponent (η ω)} := fun z => by
    have heq : {ω | z ∈ leftComponent (η ω)} =
        {_ω | z ∈ H} ∩ {ω | closedBall z 0 ⊆ leftDoubled (η ω)} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, closedBall_zero, singleton_subset_iff]
      exact ⟨fun hz => ⟨leftComponent_subset_H _ hz, leftComponent_subset_leftDoubled _ hz⟩,
        fun ⟨hzH, hzD⟩ => mem_leftComponent_of_mem_leftDoubled hzD hzH⟩
    rw [heq]
    exact (MeasurableSet.const _).inter (measurableSet_closedBall_subset_leftDoubled hη hm z 0)
  have hψm : ∀ z, Measurable ({ω | z ∈ leftComponent (η ω)}.indicator fun ω => ψ_L ω z) := fun z => by
    have hSmeas : Measurable slitDiskMap := by
      unfold slitDiskMap halfMob
      exact (((measurable_const.sub measurable_id).div (measurable_const.add measurable_id)).pow_const 2).neg
    exact (hSmeas.comp (hΦ_meas z)).indicator (hCm z)
  -- Build `pChart` and shift its lift by the `𝓦`-measurable integer so `lift → 0` at `-1`!
  obtain ⟨hc0, hlog0⟩ := isPocketChartOn_pChart (mΩ := 𝓦) (A := univ) MeasurableSet.univ
    (fun ω _ => isOpen_leftComponent (hη ω)) (fun ω _ => leftComponent_subset_H (η ω))
    (fun ω _ => hψ_conf ω) (fun z => by simpa using hCm z) (fun z => by simpa using hψm z)
  set c0 := pChart univ (fun ω => leftComponent (η ω)) ψ_L
  -- Define the `𝓦`-measurable branch integer `n ω := round ((lim_{k → ∞} lift (-1 + i/(k+1))) / (2π))`
  set Llim : Ω → ℝ := fun ω => limUnder atTop fun k : ℕ =>
    ({ω' | ((-1 : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I) ∈ leftComponent (η ω')}.indicator
      fun ω' => (c0 ω').2.2 ((-1 : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I)) ω
  have hLlim_meas : Measurable Llim :=
    measurable_limUnder fun k => by
      have hm_k := hc0.2 ((-1 : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * I)
      simpa using hm_k
  set n : Ω → ℤ := fun ω => ⌊Llim ω / (2 * Real.pi) + 1 / 2⌋
  have hn_meas : Measurable n :=
    Int.measurable_floor.comp ((hLlim_meas.div_const _).add_const _)
  set c : Ω → Chart := fun ω => shiftChart (c0 ω) (n ω)
  have hc : PocketCoupling.IsPocketChartOn 𝓦 univ (fun ω => leftComponent (η ω)) ψ_L c :=
    isPocketChartOn_shift hc0 (fun z => by simpa using hCm z) hn_meas
  -- Show `(c ω).2.2 → 0` as `z → -1` within `leftComponent (η ω)`!
  have hlift_m1 : ∀ ω, Tendsto (c ω).2.2 (𝓝[leftComponent (η ω)] (-1)) (𝓝 0) := by
    intro ω
    obtain ⟨-, -, -, hψd_dbl, -, hψdpos⟩ := hψ_eq ω
    obtain ⟨δ, hδ, hball⟩ := exists_ball_subset_leftDoubled (hη ω) (x := -1) (by norm_num)
    have hder_cont : ContinuousAt (deriv (ψ_L ω)) (-1) :=
      ((hψd_dbl.deriv (isOpen_leftDoubled (hη ω))).continuousOn.continuousAt
        ((isOpen_leftDoubled (hη ω)).mem_nhds (neg_one_mem_leftDoubled (η ω))))
    -- On `H ∩ B(-1, δ)`, `exp (pLog z) = deriv (ψ_L ω) z → deriv (ψ_L ω) (-1) > 0`, so `pLog z → log (deriv (ψ_L ω) (-1)) + 2π i k`!
    obtain ⟨r_pos, hr_pos, hder_r⟩ := exists_ofReal_of_pos hψdpos
    have hne0 : deriv (ψ_L ω) (-1) ≠ 0 := by rw [hder_r]; exact Complex.ofReal_ne_zero.2 hr_pos.ne'
    obtain ⟨ε, hε, hε_sub⟩ := Metric.continuousAt_iff.1 hder_cont (r_pos / 2) (half_pos hr_pos)
    set ρ : ℝ := min δ ε
    have hρ : 0 < ρ := lt_min hδ hε
    -- On `H ∩ B(-1, ρ)`, `deriv (ψ_L ω) z ∈ slitPlane` (positive real part!), so `Complex.log (deriv (ψ_L ω) z)` is continuous and has the same `exp` as `pLog`!
    have hre_pos : ∀ z ∈ H ∩ ball (-1 : ℂ) ρ, 0 < (deriv (ψ_L ω) z).re := fun z hz => by
      have h1 : dist (deriv (ψ_L ω) z) (deriv (ψ_L ω) (-1)) < r_pos / 2 :=
        hε_sub (lt_of_lt_of_le (mem_ball.1 hz.2) (min_le_right _ _))
      have h2 : |(deriv (ψ_L ω) z - deriv (ψ_L ω) (-1)).re| ≤ ‖deriv (ψ_L ω) z - deriv (ψ_L ω) (-1)‖ :=
        Complex.abs_re_le_norm _
      rw [dist_eq_norm, hder_r] at h1
      rw [hder_r, sub_re, ofReal_re] at h2
      linarith [(abs_lt.1 (h2.trans_lt h1)).1]
    have hHρ_sub : H ∩ ball (-1 : ℂ) ρ ⊆ leftComponent (η ω) := fun z hz =>
      mem_leftComponent_of_mem_leftDoubled
        (hball (by simpa using ball_subset_ball (min_le_left δ ε) hz.2)) hz.1
    have hlog_eq : ∃ k : ℤ, ∀ z ∈ H ∩ ball (-1 : ℂ) ρ,
        (c0 ω).2.2 z = (Complex.log (deriv (ψ_L ω) z)).im + 2 * Real.pi * (k : ℝ) := by
      have hconn : IsPreconnected (H ∩ ball (-1 : ℂ) ρ) :=
        ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball _ _)).isPreconnected
      have hdiff_cont : ContinuousOn (fun z => (c0 ω).2.2 z - (Complex.log (deriv (ψ_L ω) z)).im)
          (H ∩ ball (-1 : ℂ) ρ) := by
        have hc1 : ContinuousOn (c0 ω).2.2 (H ∩ ball (-1 : ℂ) ρ) :=
          (hc0.1 ω (mem_univ ω)).2.2.2.mono (by rw [(hc0.1 ω (mem_univ ω)).2.1]; exact hHρ_sub)
        have hball' : ball (-1 : ℂ) δ ⊆ leftDoubled (η ω) := by simpa using hball
        have hc2 : ContinuousOn (fun z => (Complex.log (deriv (ψ_L ω) z)).im) (H ∩ ball (-1 : ℂ) ρ) :=
          Complex.continuous_im.comp_continuousOn fun z hz =>
            (continuousAt_clog (Or.inl (hre_pos z hz))).comp_continuousWithinAt
              (((hψd_dbl.deriv (isOpen_leftDoubled (hη ω))).continuousOn.mono
                ((ball_subset_ball (min_le_left _ _)).trans hball')) z hz.2 |>.mono inter_subset_right)
        exact hc1.sub hc2
      have h2piZ : ∀ z ∈ H ∩ ball (-1 : ℂ) ρ,
          ∃ k : ℤ, (c0 ω).2.2 z - (Complex.log (deriv (ψ_L ω) z)).im = 2 * Real.pi * (k : ℝ) := by
        intro z hz
        have hdom_z : z ∈ (c0 ω).dom := by rw [← SetLike.mem_coe, (hc0.1 ω (mem_univ ω)).2.1]; exact hHρ_sub hz
        have h1 := (hlog0 ω (mem_univ ω)).1.2 z hdom_z
        have h2 : deriv (c0 ω).1 z = deriv (ψ_L ω) z := by
          have hev : (c0 ω).1 =ᶠ[𝓝 z] ψ_L ω := Filter.eventuallyEq_of_mem
            ((isOpen_leftComponent (hη ω)).mem_nhds (hHρ_sub hz)) (hc0.1 ω (mem_univ ω)).2.2.1
          exact hev.deriv_eq
        rw [h2] at h1
        have hexp : Complex.exp (pLog univ (fun ω => leftComponent (η ω)) ψ_L ω z) =
            Complex.exp (Complex.log (deriv (ψ_L ω) z)) := by
          rw [h1, Complex.exp_log (fun h => by have := hre_pos z hz; rw [h] at this; simp at this)]
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
        refine ⟨k, ?_⟩
        have him := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.intCast_re, Complex.intCast_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          add_zero, zero_mul, zero_add] at him
        have hlift_z : (c0 ω).2.2 z = (pLog univ (fun ω => leftComponent (η ω)) ψ_L ω z).im :=
          (hlog0 ω (mem_univ ω)).2 z hdom_z
        rw [hlift_z, him]; ring
      -- Continuous integer-valued function on connected set is constant!
      set p₀ : ℂ := (-1 : ℂ) + ((ρ / 2 : ℝ) : ℂ) * I
      have hp₀ : p₀ ∈ H ∩ ball (-1 : ℂ) ρ :=
        ⟨show 0 < p₀.im by simp [p₀, half_pos hρ], by
          rw [mem_ball, dist_eq_norm]; simp [p₀, abs_of_pos hρ, half_lt_self hρ]⟩
      obtain ⟨k₀, hk₀⟩ := h2piZ p₀ hp₀
      refine ⟨k₀, fun z hz => ?_⟩
      have hconst : (c0 ω).2.2 z - (Complex.log (deriv (ψ_L ω) z)).im = 2 * Real.pi * (k₀ : ℝ) := by
        -- Image under `f / (2π)` is connected and contained in `ℤ`, hence singleton!
        set g : ℂ → ℝ := fun w => ((c0 ω).2.2 w - (Complex.log (deriv (ψ_L ω) w)).im) / (2 * Real.pi)
        have hgc : ContinuousOn g (H ∩ ball (-1 : ℂ) ρ) := hdiff_cont.div_const _
        have hgZ : ∀ w ∈ H ∩ ball (-1 : ℂ) ρ, ∃ k : ℤ, g w = (k : ℝ) := fun w hw => by
          obtain ⟨k, hk⟩ := h2piZ w hw
          exact ⟨k, by simp [g, hk, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]⟩
        have hgp₀ : g p₀ = (k₀ : ℝ) := by
          simp [g, hk₀, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
        have hconn_im : IsPreconnected (g '' (H ∩ ball (-1 : ℂ) ρ)) := hconn.image g hgc
        have hgz : g z = g p₀ := by
          by_contra hne
          obtain ⟨kz, hkz⟩ := hgZ z hz
          have hkne : (kz : ℝ) ≠ (k₀ : ℝ) := by rwa [← hkz, ← hgp₀]
          have hmid : (kz : ℝ) < (k₀ : ℝ) ∨ (k₀ : ℝ) < (kz : ℝ) := lt_or_gt_of_ne hkne
          have hlt : ∃ m : ℝ, (m ∉ Set.range (Int.cast : ℤ → ℝ)) ∧
              ((g z < m ∧ m < g p₀) ∨ (g p₀ < m ∧ m < g z)) := by
            rcases hmid with h | h
            · refine ⟨(kz : ℝ) + 1 / 2, fun ⟨j, hj⟩ => ?_, Or.inl ⟨by linarith, ?_⟩⟩
              · have h1 : ((2 * j : ℤ) : ℝ) = ((2 * kz + 1 : ℤ) : ℝ) := by push_cast; linarith
                have : (2 * j : ℤ) = 2 * kz + 1 := Int.cast_injective h1
                omega
              · have : kz + 1 ≤ k₀ := by exact_mod_cast (show kz < k₀ by exact_mod_cast h)
                have : (kz : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast this
                linarith
            · refine ⟨(k₀ : ℝ) + 1 / 2, fun ⟨j, hj⟩ => ?_, Or.inr ⟨by linarith, ?_⟩⟩
              · have h1 : ((2 * j : ℤ) : ℝ) = ((2 * k₀ + 1 : ℤ) : ℝ) := by push_cast; linarith
                have : (2 * j : ℤ) = 2 * k₀ + 1 := Int.cast_injective h1
                omega
              · have : k₀ + 1 ≤ kz := by exact_mod_cast (show k₀ < kz by exact_mod_cast h)
                have : (k₀ : ℝ) + 1 ≤ (kz : ℝ) := by exact_mod_cast this
                linarith
          obtain ⟨m, hmZ, hm_btwn⟩ := hlt
          have hm_mem : m ∈ g '' (H ∩ ball (-1 : ℂ) ρ) := by
            rcases hm_btwn with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hconn_im.ordConnected.out ⟨z, hz, rfl⟩ ⟨p₀, hp₀, rfl⟩ ⟨h1.le, h2.le⟩
            · exact hconn_im.ordConnected.out ⟨p₀, hp₀, rfl⟩ ⟨z, hz, rfl⟩ ⟨h1.le, h2.le⟩
          obtain ⟨w, hw, rfl⟩ := hm_mem
          obtain ⟨kw, hkw⟩ := hgZ w hw
          exact hmZ ⟨kw, hkw.symm⟩
        rw [hgp₀] at hgz
        have := congrArg (· * (2 * Real.pi)) hgz
        simp only [g, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)] at this
        linarith
      linarith
    obtain ⟨k, hk⟩ := hlog_eq
    have hlog_tend : Tendsto (fun z => (Complex.log (deriv (ψ_L ω) z)).im) (𝓝[leftComponent (η ω)] (-1)) (𝓝 0) := by
      have hlog0' : (Complex.log (deriv (ψ_L ω) (-1))).im = 0 := by
        rw [hder_r, ← Complex.ofReal_log hr_pos.le, Complex.ofReal_im]
      rw [← hlog0']
      exact ((Complex.continuous_im.continuousAt.comp
        (continuousAt_clog (Or.inl (by rw [hder_r]; simpa using hr_pos)))).comp
        hder_cont).tendsto.mono_left nhdsWithin_le_nhds
    have hc0_tend : Tendsto (c0 ω).2.2 (𝓝[leftComponent (η ω)] (-1)) (𝓝 (2 * Real.pi * (k : ℝ))) := by
      have h1 := hlog_tend.add_const (2 * Real.pi * (k : ℝ))
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (-1 : ℂ) hρ)] with z hzL hzB
      exact (hk z ⟨leftComponent_subset_H _ hzL, hzB⟩).symm
    -- Hence `Llim ω = 2π k` and `n ω = k`!
    have hLlim_eq : Llim ω = 2 * Real.pi * (k : ℝ) := by
      apply Tendsto.limUnder_eq
      have hseq : Tendsto (fun j : ℕ => (-1 : ℂ) + ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * I) atTop
          (𝓝[leftComponent (η ω)] (-1)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul_const I)
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρ)
          refine eventually_atTop.2 ⟨N, fun j hj => ?_⟩
          have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
          have hlt : 1 / ((j : ℝ) + 1) < ρ := by
            have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj
            have h1 : 1 / ρ < (j : ℝ) + 1 := by linarith
            rw [div_lt_iff₀ (by positivity)]
            rw [div_lt_iff₀ hρ] at h1; linarith
          exact hHρ_sub ⟨show 0 < ((-1 : ℂ) + ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * I).im by
              simp only [Complex.add_im, Complex.neg_im, Complex.one_im, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                mul_one, mul_zero, add_zero, neg_zero, zero_add]
              exact hpos, by
            rw [mem_ball, dist_eq_norm]
            simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_of_nonneg hpos.le]
            exact hlt⟩
      refine (hc0_tend.comp hseq).congr' ?_
      filter_upwards [tendsto_nhdsWithin_iff.1 hseq |>.2] with j hj
      exact (Set.indicator_of_mem hj _).symm
    have hn_eq : n ω = k := by
      show ⌊Llim ω / (2 * Real.pi) + 1 / 2⌋ = k
      rw [hLlim_eq, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Int.floor_eq_iff]
      constructor <;> linarith
    have hshift_eq : (c ω).2.2 = fun z => (c0 ω).2.2 z - 2 * Real.pi * (k : ℝ) := by
      funext z; simp only [c, shiftChart, hn_eq]
    rw [hshift_eq]
    simpa using hc0_tend.sub_const (2 * Real.pi * (k : ℝ))
  exact ⟨ψ_L, c, hψ_unif, hψ_conf, hCm, hψm, hc, hlift_m1⟩

/-! ### The second curve in the left pocket is a driven curve -/

/-- If `η₁, η₂` are simple chords with `η₂(t) ∈ leftComponent η₁` for all `t > 0`, and `ψ_L` is
the left-normalized uniformizer of `η₁`, then `γ(u) := if u = 0 then 0 else ψ_L (η₂ u)` is a
driven curve (`IsDrivenCurve γ`) with unbounded trace in `ℍ`. -/
theorem isDrivenCurve_inLeftPocket {η₁ η₂ : ℝ → ℂ} (hη₁ : IsSimpleChord η₁)
    (hη₂ : IsSimpleChord η₂) (hin : ∀ t : ℝ, 0 < t → η₂ t ∈ leftComponent η₁)
    {ψ_L : ℂ → ℂ} (hψ : IsLeftUniformizer η₁ ψ_L) :
    let γ : ℝ → ℂ := fun t => if t ≤ 0 then 0 else ψ_L (η₂ t)
    IsDrivenCurve γ ∧ ∀ M : ℝ, ∃ u : ℝ, 0 ≤ u ∧ γ u ∈ H ∧ M < ‖γ u‖ := by
  intro γ
  have hγ0 : γ 0 = 0 := by simp [γ]
  have hγH : ∀ t : ℝ, 0 < t → γ t ∈ H := fun t ht => by
    simp only [γ, not_le.2 ht, ↓reduceIte]
    exact hψ.1.1.mapsTo (hin t ht)
  have hγHbar : MapsTo γ (Ici 0) Hbar := fun t ht => by
    rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with hpos | rfl
    · show 0 ≤ (γ t).im; exact le_of_lt (hγH t hpos)
    · rw [hγ0]; simp [Hbar]
  have hγc : ContinuousOn γ (Ici 0) := by
    intro t ht
    rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with hpos | rfl
    · have hc_at : ContinuousAt (fun s => ψ_L (η₂ s)) t :=
        ((hψ.1.2.1.continuousOn.continuousAt ((isOpen_leftComponent hη₁).mem_nhds (hin t hpos))).comp
          (hη₂.2.1.continuousAt (Ici_mem_nhds hpos)))
      refine hc_at.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [γ, not_le.2 hpos])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos)] with s hs
      simp [γ, not_le.2 (show 0 < s from hs)]
    · rw [ContinuousWithinAt, hγ0]
      have h1 : Tendsto η₂ (𝓝[Ioi 0] 0) (𝓝[leftComponent η₁] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto η₂ (𝓝[Ioi 0] 0) (𝓝 (η₂ 0)) :=
            (hη₂.2.1 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
          rwa [hη₂.1] at h0
        · exact eventually_nhdsWithin_of_forall fun s hs => hin s hs
      have hlim_pos : Tendsto γ (𝓝[Ioi 0] 0) (𝓝 0) :=
        (hψ.1.2.2.1.comp h1).congr' (eventually_nhdsWithin_of_forall fun s hs => by
          simp [γ, not_le.2 (show 0 < s from hs)])
      have hsub : Ici (0 : ℝ) ⊆ Ioi 0 ∪ {0} := fun s hs =>
        (lt_or_eq_of_le (show (0 : ℝ) ≤ s from hs)).imp id fun h => h.symm
      have hunion : Tendsto γ (𝓝[Ioi 0 ∪ {0}] 0) (𝓝 0) := by
        rw [nhdsWithin_union, tendsto_sup]
        exact ⟨hlim_pos, by rw [nhdsWithin_singleton, ← hγ0]; exact tendsto_pure_nhds γ 0⟩
      exact hunion.mono_left (nhdsWithin_mono _ hsub)
  have hγinj : InjOn γ (Ici 0) := by
    intro s hs t ht heq
    rcases (show (0 : ℝ) ≤ s from hs).lt_or_eq with hs0 | rfl <;>
    rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with ht0 | rfl
    · simp only [γ, not_le.2 hs0, not_le.2 ht0, ↓reduceIte] at heq
      exact hη₂.2.2.1 hs ht (hψ.1.1.injOn (hin s hs0) (hin t ht0) heq)
    · exfalso
      have := hγH s hs0; rw [heq, hγ0] at this; exact lt_irrefl (0 : ℝ) this
    · exfalso
      have := hγH t ht0; rw [← heq, hγ0] at this; exact lt_irrefl (0 : ℝ) this
    · rfl
  have hγinf : Tendsto (fun t => ‖γ t‖) atTop atTop := by
    have h1 : Tendsto η₂ atTop (cobounded ℂ ⊓ 𝓟 (leftComponent η₁)) := by
      refine tendsto_inf.2 ⟨?_, ?_⟩
      · exact tendsto_norm_atTop_iff_cobounded.1 hη₂.2.2.2.2
      · rw [tendsto_principal]; exact eventually_atTop.2 ⟨1, fun t ht => hin t (by linarith)⟩
    refine (hψ.1.2.2.2.comp h1).congr' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
    simp [γ, not_le.2 (show (0 : ℝ) < t by linarith)]
  have hdrv : IsDrivenCurve γ := by
    refine ⟨hγc, hγ0, fun S hS => ?_⟩
    have hR : interior {u ∈ Ioo (0 : ℝ) S | (γ u).im = 0} = ∅ := by
      have hempty : {u ∈ Ioo (0 : ℝ) S | (γ u).im = 0} = ∅ := by
        ext u; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro hu h0
        exact absurd h0 (ne_of_gt (hγH u hu.1))
      rw [hempty, interior_empty]
    exact Theorem14.SB.FinRel.exists_localDriver_of_lt hγc hγinj hγHbar hγ0 hγinf hR hS le_rfl
  refine ⟨hdrv, fun M => ?_⟩
  obtain ⟨u, hu⟩ := ((hγinf.eventually_gt_atTop M).and (eventually_gt_atTop (0 : ℝ))).exists
  exact ⟨u, hu.2.le, hγH u hu.2, hu.1⟩

end IGBlueprint.Lib.N14_3Strict
