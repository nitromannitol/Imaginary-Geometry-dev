import IGBlueprint.Lib.N79_1FedTafZst

/-!
# `follows_edge` of node 79.1: the event at all rational times

`rests_ae`: for almost every pair of the reference kernel, at every rational time `s`, the pair of the remaining path and of the field read after the time
`s` is in the event `Zset`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed.Taf

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N24_2Fin (cod Gp Rm Rm_eq)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {p : PairParameters} {I : AnnularCut} {C w v κ κ₀ : ℝ} {o : Opening} {s d : ℚ≥0} {y : DiskPair}

/-- The path of a one-force word of the disk kernels has all restarts and an injective tip. -/
theorem tips_ae (hp : p.good) {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 C L) (hg : v + 2 * π - w ∈ Icc 0 (2 * π))
    (hv : (CircleWord.reciprocal w v p.ρ).ordered) :
    ∀ᵐ x ∂L (CircleWord.reciprocal w v p.ρ), AllGen x.1.W ∧ Function.Injective (radialCoverTip x.1.W) := by
  refine ae_of_ae_map (f := Prod.fst) (p := fun r : Radial => AllGen r.W ∧ Function.Injective (radialCoverTip r.W)) measurable_fst.aemeasurable ?_
  rw [(hL.2 _ hv).1.1]
  exact (N79_1RefTail.ae_tip_reciprocal hp.1 (rho_gt hp) hg).mono fun r hr => ⟨hr.1, hr.2.2.1⟩

/-- **The event has probability one for a cap.** -/
theorem zset_ae (hp : p.good) {L : CircleWord → Measure DiskPair} (hL : DiskKernels p.q 0 C L) {st : ℝ} (ho : Opn o)
    (ha : o.a = CircleWord.reciprocal w v p.ρ) (hg : v + 2 * π - w ∈ Icc 0 (2 * π)) (hs : o.a.strength p.q = st) (hcal : o.calibration p.q 0 C = 0)
    (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) (hd2 : (2 * d : ℝ) ≤ κ₀^2) :
    ∀ᵐ x ∂L o.a, x ∈ Zset p.q p.ρ st κ₀ d := by
  have h2 := tips_ae hp hL hg (ha ▸ ho.valid.1.1)
  rw [← ha] at h2
  filter_upwards [capOk_ae (ρ := p.ρ) hp.1 hL ho.valid hs hcal (o.inv (cis v)).re, h2] with x a b
  exact zset_of b.1 b.2 ho ha hg a hcn hκ h80 h61 hd2

/-- The pair which is read after the time `s`. -/
def after (p : PairParameters) (I : AnnularCut) (s : ℚ≥0) (y : DiskPair) : DiskPair :=
  (y.1.rest s, y.1.rechart ((refWord p I).strength p.q) (chi p.q) 0 s y.2)

theorem rest_ae (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels p.q 0 (refC p) L) (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) (hd2 : (2 * d : ℝ) ≤ κ₀^2) :
    ∀ᵐ y ∂L (refWord p I), after p I s y ∈ Zset p.q p.ρ ((refWord p I).strength p.q) κ₀ d := by
  have hord := (ref_legal hp hI hs ht).1
  have hPr : IsProbabilityMeasure (L (refWord p I)) := hL.1.2 _ hord
  obtain ⟨K₀, hK₀, hK⟩ := N21_2Fin.exists_fibre hL.1
  have hN := ae_rn hp hI hs ht hL
  have hc : ∀ a : CircleWord, a.ordered → ∀ᵐ x ∂L a, x.1 ∈ N21_3.Cset := fun a ha => by
    refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
    rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hp.1.1 ha
  set R := Rm ((refWord p I).strength p.q) (chi p.q) 0 s with hR
  have hRm : Measurable R := N24_2Fin.measurable_Rm _ _ _ _
  have hRe : ∀ᵐ y ∂L (refWord p I), R y = after p I s y := by
    filter_upwards [hc _ hord] with y hy using Rm_eq _ _ _ _ hy
  -- the event is measurable
  have htip : ∀ᵐ x ∂L (refWord p I), Continuous fun u : ℝ≥0 => tipZ u (R x).1 := by
    filter_upwards [hRe, hN] with y h1 h2
    have hA : AllGen (R y).1.W := by rw [h1]; exact N28_1Fin.allGen_shift h2.run.gen s
    simp only [tipZ_eq hA]
    exact N23_1Fin.continuous_coverTip hA
  have hS0 := Zset_null (ρ := p.ρ) (st := (refWord p I).strength p.q) (κ := κ₀) (d := d) hp.1 (N24_2Fin.stdAe_pair (hc _ hord)) hRm htip
  have hS : NullMeasurableSet {y : DiskPair | Rn p I y.1 → R y ∈ Zset p.q p.ρ ((refWord p I).strength p.q) κ₀ d} (L (refWord p I)) := by
    refine hS0.congr ?_
    filter_upwards [hN] with y hy
    exact propext ⟨fun h _ => h, fun h => h hy⟩
  have key := fibre_ae hL hord hK (hN.mono fun y hy => hy.gp) hc s hS fun r₀ hr₀ => by
    by_cases h : ∃ y₀ : Radial, Rn p I y₀ ∧ cod s y₀ = cod s r₀
    swap
    · exact Eventually.of_forall fun x y _ hy2 _ hy4 => absurd ⟨y.1, hy4, hy2⟩ h
    obtain ⟨y₀, hy₀, he⟩ := h
    obtain ⟨o, ha, ho, hcal⟩ := exists_open hp (w := y₀.W s) (v := y₀.V 0 s) (hy₀.leg s)
    have ha' : o.a = y₀.atCut (refWord p I) s := ha
    rw [← (same_of_cod hy₀.gp hr₀ he).cut, ← ha']
    filter_upwards [zset_ae hp hL ho ha (hy₀.run.force.mem s) (show o.a.strength p.q = (refWord p I).strength p.q by
      rw [ha']; rfl) hcal hcn hκ h80 h61 hd2] with z hz y hgp hcod hR' hy
    rw [show R y = z from hR']; exact hz
  filter_upwards [key, hN, hRe] with y a b c
  rw [← c]; exact a b

/-- **The event at all rational times.** -/
theorem rests_ae (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) {L : CircleWord → Measure DiskPair}
    (hL : DiskKernels p.q 0 (refC p) L) (hcn : CapNear κ) (hκ : 0 < κ₀) (h80 : κ₀ ≤ 1/80) (h61 : 61 * κ₀ < κ) :
    ∀ᵐ y ∂L (refWord p I), ∀ s d : ℚ≥0, (2 * d : ℝ) ≤ κ₀^2 → after p I s y ∈ Zset p.q p.ρ ((refWord p I).strength p.q) κ₀ d := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun d => ?_
  by_cases h : (2 * d : ℝ) ≤ κ₀^2
  · exact (rest_ae hp hI hs ht hL hcn hκ h80 h61 h).mono fun y hy _ => hy
  · exact .of_forall fun y h' => absurd h' h

end IGBlueprint.Lib.N79_1Fed.Taf
