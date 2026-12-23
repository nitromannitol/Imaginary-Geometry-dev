import IGBlueprint.Lib.N72_8FinDrpGlu

/-!
# Node 72.8, `PlaneToDisk`: the law at the first full turn

`turn_law`: on the event that the plane ray makes a full turn before the time `N`, the pair at the first full turn (the field modulo the period) has the law of `one p 0`, turned to the
start of the ray. The proof is that of `N72_4Fin.disk_of_plane`, with all starts at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_4Fin (one srcP hs hs_spec hs_nonneg)
open IGBlueprint.Lib.N72_8Fin.Dry (xs)

variable {p : ConeProfile}

/-- The pair at the first full turn, the field modulo the period. -/
def fst₁ (p : ConeProfile) (N : ℕ) (x : PlanePair (xs p)) : Radial × ModField punctured (xs p).r :=
  (x.1.inward (hs N x.1), x.1.rechart (xs p) (hs N x.1) x.2)

/-- There is a full turn before the time `N`. -/
def evt (p : ConeProfile) (N : ℕ) : Set (PlanePair (xs p)) := {x | hs N x.1 < N}

/-- The start of the pair at the first full turn. -/
def stt (p : ConeProfile) (N : ℕ) (x : PlanePair (xs p)) : ℝ := x.1.w (hs N x.1)

/-- **What the plane says on the event.** -/
theorem ae_evt (hq : (xs p).good) (N : ℕ) : ∀ᵐ x ∂entrance (xs p), x.1 ∈ N22_1Fin.Good ∧ (x ∈ evt p N →
    x.1.X (hs N x.1) = fullTurn ∧ ∀ s, 0 ≤ s → s < hs N x.1 → x.1.X s ≠ fullTurn) := by
  obtain ⟨hcpl, -, -, -⟩ := N24_1Fin.isEntrance_entrance hq hq.1
  have hfst : (entrance (xs p)).map Prod.fst = (xs p).rayLaw := hcpl.1
  have h1 : ∀ᵐ e ∂(xs p).rayLaw, e ∈ N22_1Fin.Good ∧ Continuous (N28_1Fin.inn e 0).oneGap := by
    filter_upwards [N21_3.ae_passive (xs p) hq, N22_1Fin.ae_rayLaw_starts hq] with e h1 h2 using ⟨h2.1.1, N72_4Fin.inn_cont (h1.2 0)⟩
  rw [← hfst] at h1
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with x hx using ⟨hx.1, fun h => hs_spec hx.2 h⟩

/-- **The law at the first full turn.** -/
theorem turn_law (hp : Fit p) (hq : (xs p).good) : ∃ N : ℕ, entrance (xs p) (evt p N) ≠ 0 ∧ NullMeasurableSet (evt p N) (entrance (xs p)) ∧
    AEMeasurable (fst₁ p N) (entrance (xs p)) ∧ AEMeasurable (stt p N) (entrance (xs p)) ∧ ∀ S, MeasurableSet S →
      ((entrance (xs p)).restrict (evt p N)).map (fst₁ p N) S =
        ∫⁻ x in evt p N, (one p 0) {u | diskReduction (xs p).r (bk p (stt p N x) u) ∈ S} ∂entrance (xs p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := N72_4Fin.src_facts hp
  have h1 : (xs p).q = p.K := h1
  have h2 : (xs p).ρ = p.c := h2
  have h3 : (xs p).b = -p.b := h3
  have hav : (xs p).ρ < avoid (xs p).q := by rw [h2, h1]; exact hp.2.2
  obtain ⟨hcpl, -, -, L, hL, hG⟩ := N24_1Fin.isEntrance_entrance hq hq.1
  have hfst : (entrance (xs p)).map Prod.fst = (xs p).rayLaw := hcpl.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, entrance (xs p) (evt p N) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᵐ x ∂entrance (xs p), ∀ N : ℕ, x ∉ evt p N := ae_all_iff.2 fun N => measure_eq_zero_iff_ae_notMem.1 (hcon N)
    have h2 := N72_4Fin.ae_turn_hit hq hav
    have hrp : IsProbabilityMeasure (xs p).rayLaw := (N24_5.planeLaw_rayLaw hq).1
    rw [← hfst] at h2 hrp
    have : (ae (entrance (xs p))).NeBot := by
      rw [ae_neBot]; rintro h0
      rw [h0, Measure.map_zero] at hrp
      exact hrp.ne_zero _ rfl
    obtain ⟨x, h3, N, h4⟩ := (h1.and (ae_of_ae_map measurable_fst.aemeasurable h2)).exists
    exact h3 N h4
  have hg := hG (hs N) (by rw [hfst]; exact N72_4Fin.stop_hs hq N)
  have hFm : AEMeasurable (fst₁ p N) (entrance (xs p)) := hg.2.1
  let A' : Set (ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord) := {z | z.1 < N}
  have hA' : MeasurableSet A' := measurableSet_lt measurable_fst measurable_const
  have hEn : NullMeasurableSet (evt p N) (entrance (xs p)) := hg.1.nullMeasurable hA'
  have hinw : ∀ x : PlanePair (xs p), stt p N x = (fst₁ p N x).1.W 0 := fun x => by
    show x.1.w _ = x.1.w _ - (x.1.U (hs N x.1 + ((0 : ℝ≥0) : ℝ)) - x.1.U (hs N x.1))
    rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]
  have hst : AEMeasurable (stt p N) (entrance (xs p)) := by
    have hw : Measurable fun y : Radial × ModField punctured (xs p).r => y.1.W 0 := (measurable_pi_apply 0).comp (Lst.meas_W.comp measurable_fst)
    exact (hw.comp_aemeasurable hFm).congr (ae_of_all _ fun x => (hinw x).symm)
  refine ⟨N, hN, hEn, hFm, hst, fun S hS => ?_⟩
  have h6 := hg.2.2.2.2 A' S hA' hS
  rw [Measure.map_apply_of_aemeasurable hFm.restrict hS, Measure.restrict_apply₀' hEn]
  have e0 : fst₁ p N ⁻¹' S ∩ evt p N = {x | x.1.record (xs p).ρ (hs N x.1) ∈ A' ∧ fst₁ p N x ∈ S} := by ext x; exact and_comm
  rw [e0]
  refine h6.trans (lintegral_congr_ae ((ae_restrict_iff'₀ hEn).2 ?_))
  filter_upwards [ae_evt hq N] with x hx hE
  have h12 := (hx.2 hE).1
  have hc := N72_3Fin.low hp
  have e1 : (x.1.record (xs p).ρ (hs N x.1)).2.2 = CircleWord.reciprocal (stt p N x) (stt p N x - 2 * π) p.c := by
    show CircleWord.reciprocal (x.1.w _) (x.1.v _) (xs p).ρ = _
    rw [PlaneRay.v, h12, h2]; rfl
  have hleg := N72_4Fin.rec_legal hc (stt p N x)
  have hk := N24_2Fin.not_killed_of_legal hleg
  have hq0 : 0 < (xs p).q := hq.1
  have e2 : L (CircleWord.reciprocal (stt p N x) (stt p N x - 2 * π) p.c) = diskK (xs p).q (xs p).b (xs p).C (CircleWord.reciprocal (stt p N x) (stt p N x - 2 * π) p.c) :=
    RepDisk.data_unique hq0 hleg.1 hk (RepDisk.data_of_kernels hL hleg.1) (RepDisk.data_of_kernels (RepDisk.diskKernels_diskK hq0) hleg.1)
  have m2 : Measurable (bk p (stt p N x)) := Measurable.comp (g := fun z : ℝ × DiskPair => bk p z.1 z.2) (f := fun u => (stt p N x, u)) (meas_bk p) measurable_prodMk_left
  rw [e1, e2, h1, h3, rec_law hp, Measure.map_map (N25_6Fin.measurable_red _) m2, Measure.map_apply ((N25_6Fin.measurable_red _).comp m2) hS]
  rfl

end IGBlueprint.Lib.N72_8Fin.Drp
