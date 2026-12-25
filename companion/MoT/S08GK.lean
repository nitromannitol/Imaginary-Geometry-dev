import MoT.S08GJ

/-!
# Piece 8g, part K: the cut chart is a Borel function of the future ray and the force
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib MeasureTheory
open scoped Real NNReal

namespace MoT.S08G
open Anc8 MoT.S05M2

variable {Ω : Type*} [MeasurableSpace Ω]

theorem meas_cutAt {g : Ω → ℂ → ℂ} (hg : Measurable fun p : Ω × ℂ => g p.1 p.2) : Measurable fun ω => cutAt (g ω) := by
  classical
  have h0 : ∀ q : ℚ, Measurable fun ω => lowL (g ω) q := fun q => (StronglyMeasurable.limUnder fun n =>
    (hg.comp (measurable_id.prodMk measurable_const)).norm.stronglyMeasurable).measurable
  have h1 : ∀ q : ℚ, Measurable fun ω => upL (g ω) q := fun q => (StronglyMeasurable.limUnder fun n =>
    (hg.comp (measurable_id.prodMk measurable_const)).norm.stronglyMeasurable).measurable
  unfold cutAt
  exact measurable_ereal_toReal.comp (Measurable.iSup fun q => Measurable.ite
    ((measurableSet_lt (h0 q) measurable_const).union (measurableSet_lt (h1 q) measurable_const)) measurable_const measurable_const)

/-- A measurable sequence in the disk without the future ray, with the limit `p` whenever `p` is in the closure. -/
theorem exists_seq {U : Ω → Window} (hU : Measurable U) {p : Ω → ℂ} (hp : Measurable p) : ∃ w : Ω → ℕ → ℂ, Measurable w ∧
    ∀ ω, p ω ∈ closure (points (U ω)) → (∀ k, w ω k ∈ points (U ω)) ∧ Tendsto (w ω) atTop (𝓝 (p ω)) := by
  have hmem : ∀ n, MeasurableSet {ω | TopologicalSpace.denseSeq ℂ n ∈ points (U ω)} := fun n =>
    (hU.prodMk (measurable_const (a := TopologicalSpace.denseSeq ℂ n))) S05M2.meas_mem
  choose M hM hM' using fun k : ℕ => exists_first
    (A := fun ω n => TopologicalSpace.denseSeq ℂ n ∈ points (U ω) ∧ dist (TopologicalSpace.denseSeq ℂ n) (p ω) < 1 / ((k : ℝ) + 1))
    fun n => (hmem n).inter (measurableSet_lt (measurable_const.dist hp) measurable_const)
  refine ⟨fun ω k => TopologicalSpace.denseSeq ℂ (M k ω), measurable_pi_iff.2 fun k => measurable_from_nat.comp (hM k), fun ω h => ?_⟩
  have key : ∀ k : ℕ, TopologicalSpace.denseSeq ℂ (M k ω) ∈ points (U ω) ∧
      dist (TopologicalSpace.denseSeq ℂ (M k ω)) (p ω) < 1 / ((k : ℝ) + 1) := fun k => by
    refine hM' k ω ?_
    obtain ⟨y, hy, hy2⟩ := Metric.mem_closure_iff.1 h (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open ((U ω).isOpen.inter (isOpen_ball (x := p ω)))
      ⟨y, hy, by rw [mem_ball, dist_comm]; exact hy2⟩
    exact ⟨n, hn.1, hn.2⟩
  exact ⟨fun k => (key k).1, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (key k).2.le)
    tendsto_one_div_add_atTop_nhds_zero_nat)⟩

theorem meas_pend {U : Ω → Window} (hU : Measurable U) {z : Ω → ℂ} (hz : Measurable z) {w : Ω → ℕ → ℂ} (hw : Measurable w) :
    Measurable fun ω => pend (U ω) (z ω) (w ω) :=
  Measurable.comp (g := fun p : Window × ℂ × (ℕ → ℂ) => pend p.1 p.2.1 p.2.2) (f := fun ω => (U ω, z ω, w ω))
    measurable_pend (hU.prodMk (hz.prodMk hw))

theorem meas_strip {U : Ω → Window} (hU : Measurable U) {z a b : Ω → ℂ} (hz : Measurable z) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun p : Ω × ℂ => stripMap (U p.1) (z p.1) (a p.1) (b p.1) p.2 := by
  have h1 : Measurable fun p : Ω × ℂ => mob (a p.1) (b p.1) p.2 :=
    Measurable.comp (g := fun p : (ℂ × ℂ) × ℂ => mob p.1.1 p.1.2 p.2) (f := fun p : Ω × ℂ => ((a p.1, b p.1), p.2)) measurable_mob
      (((ha.comp measurable_fst).prodMk (hb.comp measurable_fst)).prodMk measurable_snd)
  exact Measurable.comp (g := fun p : Window × ℂ × ℂ => rmap p.1 p.2.1 p.2.2)
    (f := fun p : Ω × ℂ => (U p.1, z p.1, mob (a p.1) (b p.1) p.2)) measurable_rmap
    ((hU.comp measurable_fst).prodMk ((hz.comp measurable_fst).prodMk h1))

theorem meas_shift {g : Ω → ℂ → ℂ} (hg : Measurable fun p : Ω × ℂ => g p.1 p.2) :
    Measurable fun p : Ω × ℂ => g p.1 (p.2 + cutAt (g p.1)) := by
  have h1 : Measurable fun p : Ω × ℂ => p.2 + ((cutAt (g p.1) : ℝ) : ℂ) :=
    measurable_snd.add (Complex.measurable_ofReal.comp ((meas_cutAt hg).comp measurable_fst))
  exact Measurable.comp (g := fun p : Ω × ℂ => g p.1 p.2) (f := fun p : Ω × ℂ => (p.1, p.2 + ((cutAt (g p.1) : ℝ) : ℂ))) hg
    (measurable_fst.prodMk h1)

/-- **The Borel reading**: the cut chart is a Borel function of the future ray, the force, and the point of the strip. -/
theorem exists_borel {T : Ω → ℝ≥0 → ℂ} {V : Ω → ℂ} (hT : ∀ t, Measurable fun ω => T ω t) (hV : Measurable V) :
    ∃ G : Ω × ℂ → ℂ, Measurable G ∧ ∀ ω f, Cut (T ω) (V ω) f → ∀ z ∈ S, f z = G (ω, z) := by
  have hO := measurable_off hT
  obtain ⟨w₀, hw₀, hw₀'⟩ := exists_seq hO (measurable_const (a := (0 : ℂ)))
  obtain ⟨w₁, hw₁, hw₁'⟩ := exists_seq hO hV
  have hz : Measurable fun ω => w₀ ω 0 := measurable_pi_iff.1 hw₀ 0
  have hgm := meas_strip hO hz (meas_pend hO hz hw₀) (meas_pend hO hz hw₁)
  refine ⟨_, meas_shift (g := fun ω => stripMap (off (T ω)) (w₀ ω 0) (pend (off (T ω)) (w₀ ω 0) (w₀ ω))
    (pend (off (T ω)) (w₀ ω 0) (w₁ ω))) hgm, fun ω f c z hz => ?_⟩
  obtain ⟨a1, a2⟩ := hw₀' ω c.zero_mem.1
  obtain ⟨b1, b2⟩ := hw₁' ω c.zero_mem.2
  exact c.read (a1 0) a1 a2 b1 b2 rfl z hz

end MoT.S08G
