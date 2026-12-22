import IGBlueprint.Lib.N16_1FinHit
import IGBlueprint.Lib.N42_1FinOrder
import IGBlueprint.Lib.StrongMarkovRestart

/-!
# Node 16.1: folds on the negative axis

`Fold q c`: at some time the path is at `-z`, and at a later time at `-y`, with `q < y < z`.  This is a
measurable event, read off any parametrization (`ord_ofFun`).  A path of a chain visits an axis in order
(`Nice.order`): when it reaches `x`, every point between `0` and `x` which it ever visits has been visited.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2 (rawOf run_Phi)

local notation "I" => unitInterval

attribute [-instance] curveTopology

/-- Two ordered times with a given relation of the points. -/
def Ord (R : Set (Sph × Sph)) (F : ℝ → Sph) : Prop := ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ (F s, F t) ∈ R

theorem ord_ofFun {R : Set (Sph × Sph)} {F : ℝ → Sph} (hF : ContinuousOn F I)
    (hL : 0 < Curve.clock (rawOf F) 1) : Ord R (Curve.ofFun F).run ↔ Ord R F := by
  have hr := run_Phi hF hL
  constructor
  · rintro ⟨s, hs, t, ht, hst, h⟩
    set a := N4_3Rep.sec (rawOf F) hL ⟨s, hs⟩
    set b := N4_3Rep.sec (rawOf F) hL ⟨t, ht⟩
    have ha : (Curve.ofFun F).run s = F a := by
      rw [← hr a, N4_3Rep.Phi_sec]
    have hb : (Curve.ofFun F).run t = F b := by
      rw [← hr b, N4_3Rep.Phi_sec]
    exact ⟨a, a.2, b, b.2, N4_3Rep.sec_mono (rawOf F) hL (show (⟨s, hs⟩ : I) ≤ ⟨t, ht⟩ from hst),
      by rw [← ha, ← hb]; exact h⟩
  · rintro ⟨s, hs, t, ht, hst, h⟩
    refine ⟨_, (N4_3Rep.Phi (rawOf F) ⟨s, hs⟩).2, _, (N4_3Rep.Phi (rawOf F) ⟨t, ht⟩).2,
      N4_3Rep.Phi_mono (rawOf F) (show (⟨s, hs⟩ : I) ≤ ⟨t, ht⟩ from hst), ?_⟩
    rw [hr, hr]; exact h

/-- The points `(-z,-y)` with `q < y < z`. -/
def foldR (q : ℝ) : Set (Sph × Sph) := {p | ∃ y z : ℝ, q < y ∧ y < z ∧ p = (realPt (-z), realPt (-y))}

def Fold (q : ℝ) (c : Curve) : Prop := Ord (foldR q) c.run

theorem Fold.mono {q q' : ℝ} (h : q' ≤ q) {c : Curve} (hc : Fold q c) : Fold q' c := by
  obtain ⟨s, hs, t, ht, hst, y, z, h1, h2, h3⟩ := hc
  exact ⟨s, hs, t, ht, hst, y, z, h.trans_lt h1, h2, h3⟩

theorem isClosed_ord {R : Set (Sph × Sph)} (hR : IsClosed R) :
    IsClosed {p : RawCurve | ∃ s t : I, s ≤ t ∧ (p s, p t) ∈ R} := by
  have hC : IsClosed {q : RawCurve × (I × I) | q.2.1 ≤ q.2.2 ∧ (q.1 q.2.1, q.1 q.2.2) ∈ R} :=
    (isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
      (hR.preimage ((continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  have := isClosedMap_fst_of_compactSpace _ hC
  convert this using 1
  ext p
  simp only [mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right]

theorem measurableSet_ord {R : Set (Sph × Sph)} (hR : IsClosed R) :
    MeasurableSet {c : Curve | Ord R c.run} := by
  have e : {c : Curve | Ord R c.run} = Curve.rep ⁻¹' {p : RawCurve | ∃ s t : I, s ≤ t ∧ (p s, p t) ∈ R} := by
    ext c
    constructor
    · rintro ⟨s, hs, t, ht, hst, h⟩
      refine ⟨⟨s, hs⟩, ⟨t, ht⟩, hst, ?_⟩
      rwa [← N1_2.run_eq_rep, ← N1_2.run_eq_rep]
    · rintro ⟨s, t, hst, h⟩
      refine ⟨s, s.2, t, t.2, hst, ?_⟩
      rwa [N1_2.run_eq_rep, N1_2.run_eq_rep]
  rw [e]
  exact CurveRepMeasurable.measurable_rep (isClosed_ord hR).measurableSet

theorem measurableSet_fold (q : ℝ) : MeasurableSet {c : Curve | Fold q c} := by
  let C : ℕ → Set (ℝ × ℝ) := fun n =>
    {p | p.1 ∈ Icc (q + 1 / ((n : ℝ) + 1)) n ∧ p.2 ∈ Icc (q : ℝ) n ∧ p.1 + 1 / ((n : ℝ) + 1) ≤ p.2}
  let f : ℝ × ℝ → Sph × Sph := fun p => (realPt (-p.2), realPt (-p.1))
  have hf : Continuous f := ((N61_1.continuous_realPt.comp continuous_snd.neg)).prodMk
    (N61_1.continuous_realPt.comp continuous_fst.neg)
  have hC : ∀ n, IsCompact (C n) := fun n => by
    have h1 : IsCompact (Icc (q + 1 / ((n : ℝ) + 1)) n ×ˢ Icc (q : ℝ) n) := isCompact_Icc.prod isCompact_Icc
    refine h1.of_isClosed_subset ?_ fun p hp => ⟨hp.1, hp.2.1⟩
    exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd))
  have e : {c : Curve | Fold q c} = ⋃ n, {c : Curve | Ord (f '' C n) c.run} := by
    ext c
    simp only [mem_iUnion]
    constructor
    · rintro ⟨s, hs, t, ht, hst, y, z, h1, h2, h3⟩
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
      obtain ⟨n₃, hn₃⟩ := exists_nat_ge z
      set n := max (max n₁ n₂) n₃
      have hmono : ∀ m ≤ n, 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := fun m hm =>
        one_div_le_one_div_of_le (by positivity) (by
          have : (m : ℝ) ≤ n := by exact_mod_cast hm
          linarith)
      have k1 := hmono n₁ ((le_max_left _ _).trans (le_max_left _ _))
      have k2 := hmono n₂ ((le_max_right _ _).trans (le_max_left _ _))
      have k3 : (n₃ : ℝ) ≤ n := by exact_mod_cast le_max_right _ _
      refine ⟨n, s, hs, t, ht, hst, (y, z), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, h3.symm⟩ <;>
        simp only <;> linarith
    · rintro ⟨n, s, hs, t, ht, hst, ⟨y, z⟩, ⟨h1, -, h2⟩, h3⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1' := h1.1
      simp only at h1' h2
      exact ⟨s, hs, t, ht, hst, y, z, by linarith, by linarith, h3.symm⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => measurableSet_ord ((hC n).image hf).isClosed

/-! ### Paths of chains -/

/-- **Almost every chord that ends at `∞` is the path of a complete stage.** -/
theorem ae_nice {K : ℝ} (hK : 0 < K) {w : Word} (hw : w.ordered) :
    ∀ᵐ c ∂chordal K w, c.finish = pole → ∃ a : Stage, Nice a ∧ a.path = c := by
  have := N2_3.standardBorelSpace_stageCode
  obtain ⟨e, X, hR, hXa, hlaw⟩ : IsStageLaw K w (stageLaw K w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hK hw)
  have hch := N6_3.chordal_eq_raw hK hw hR
  obtain ⟨hXm, ⟨F, B, hE⟩, hae⟩ := hR
  have hp : IsProbabilityMeasure e.law := hE.1
  have hp' : IsProbabilityMeasure (e.law.map X) := (Measure.isProbabilityMeasure_map_iff hXa).2 hp
  have hm := PathMeasurable.measurable_path'
  have h1 : ∀ᵐ a ∂e.law.map X, (Curve.ofRaw (PathMeasurable.raw a)).finish = pole →
      a ∈ StrongMarkov.goodM := by
    have hM : MeasurableSet {a : Stage | (Curve.ofRaw (PathMeasurable.raw a)).finish = pole →
        a ∈ StrongMarkov.goodM} := by
      have e : {a : Stage | (Curve.ofRaw (PathMeasurable.raw a)).finish = pole →
          a ∈ StrongMarkov.goodM} = ((fun a => Curve.ofRaw (PathMeasurable.raw a)) ⁻¹'
            {c | c.finish = pole})ᶜ ∪ StrongMarkov.goodM := by
        ext a
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
        tauto
      rw [e]
      exact (hm N19_2.measurableSet_finish_pole).compl.union StrongMarkov.measurableSet_goodM
    refine (ae_map_iff hXa hM).2 ?_
    filter_upwards [hae, hE.2.2.2.2.2] with ω h1 h2 h3
    exact StrongMarkov.mem_goodM ⟨h1.2, N15_3.life_of_finish h1.2 h3, ⟨h1.1.1, h1.1.2.1⟩, h2.1⟩
  have h2 : chordal K w = (e.law.map X).map fun a => Curve.ofRaw (PathMeasurable.raw a) := by
    rw [hch, Measure.map_map hm hXm]; rfl
  have hdc : ∀ᵐ a ∂e.law.map X, N2_3.decode (N2_3.code a) = a := by
    rw [hlaw]; exact StrongMarkov.ae_decode_stage hK hw
  rw [h2, ← AeFactor.map_code N2_3.measurable_code N2_3.measurable_decode hdc hm]
  refine AeFactor.ae_map_of_ae (hm.comp N2_3.measurable_decode) ?_
  refine AeFactor.ae_map_code N2_3.measurable_code N2_3.measurable_decode hdc
    (p := fun a : Stage => (Curve.ofRaw (PathMeasurable.raw a)).finish = pole →
      ∃ b : Stage, Nice b ∧ b.path = Curve.ofRaw (PathMeasurable.raw a)) ?_
  filter_upwards [h1] with a ha hf
  have h3 := nice_of_goodSt (StrongMarkov.goodM_sub (ha hf))
  exact ⟨a, h3, h3.path_eq⟩

/-- **The path visits an axis in order.** -/
theorem Nice.order {a : Stage} (h : Nice a) {x y : ℝ} (hxy : (x < y ∧ y < 0) ∨ (0 < y ∧ y < x))
    {s : ℝ} (hs : s ∈ I) (hsx : a.path.run s = realPt x) (hy : realPt y ∈ a.path.trace) :
    ∃ t ∈ I, t ≤ s ∧ a.path.run t = realPt y := by
  have hr : ∀ u : I, a.path.run (N4_3Rep.Phi (PathMeasurable.raw a) u) = PathMeasurable.raw a u :=
    fun u => by rw [h.path_eq]; exact N42_1Fin.run_Phi' h.clock_pos u
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj (PathMeasurable.raw a) h.clock_pos ⟨s, hs⟩
  have hsu : a.path.run s = PathMeasurable.raw a u := by rw [← hr u, hu]
  rcases tauI_cases u with rfl | ⟨T, rfl⟩
  · rw [hsu, h.raw_one] at hsx
    exact absurd hsx.symm (OnePoint.coe_ne_infty _)
  rw [hsu, h.raw_tau] at hsx
  have hT : a.η T = (x : ℂ) := OnePoint.coe_injective hsx
  obtain ⟨t, ht, hty⟩ : ∃ t ≤ T, a.η t = (y : ℂ) := by
    by_contra hn
    push Not at hn
    rcases h.mem_trace.1 hy with h1 | ⟨t, ht⟩
    · exact OnePoint.coe_ne_infty _ h1
    · exact InteractingSLE.Theorem14.GW4Leaf.trace_ne_of_real_swallowed h.2.2.1 h.2.2.2 h.trace hT hxy
        hn t (OnePoint.coe_injective ht)
  refine ⟨_, (N4_3Rep.Phi (PathMeasurable.raw a) (N15_1.tauI t)).2, ?_, ?_⟩
  · have := N4_3Rep.Phi_mono (PathMeasurable.raw a) (N15_1.tau_strictMono.monotone ht)
    rw [hu] at this
    exact this
  · rw [hr, h.raw_tau, hty]; rfl

end IGBlueprint.Lib.N16_1Fin
