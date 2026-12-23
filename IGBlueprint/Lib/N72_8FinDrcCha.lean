import IGBlueprint.Lib.N72_8FinDrcNea
import IGBlueprint.Lib.N72_8FinDrcCht
import IGBlueprint.Lib.N27_3FinReader
import IGBlueprint.Lib.N40_4FinWid
import IGBlueprint.Lib.N72_4FinRfs

/-!
# Node 72.8, `PastChart`: the map from the turns to the plane, read from the hull and the driver

`ro p x`: the hull and the driver at the first full turn of the plane ray of `x`. `cx y w`: the map from the turns, as a function of the hull and the driver `y`. `pl_cx`: it is `pl` at the first full turn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open TopologicalSpace (NonemptyCompacts)
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drc

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Roo (StripLaw)
open IGBlueprint.Lib.N72_4Fin
open IGBlueprint.Lib.N72_8Fin.Dry
open IGBlueprint.Lib.N24_3Fin (mapOf hull_trace mapOf_trace)

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The hull and the driver at the first full turn. -/
def ro (p : ConeProfile) (x : WPField (srcP p).r) : Xs := hb ((ry p x).record (xs p).ρ (ft (ry p x)))

/-- One function which reads the charts of all hulls. -/
def rd : NonemptyCompacts ℂ × ℂ → ℂ := Classical.choose N27_3K2.exists_chart_read

theorem rd_meas : Measurable rd := (Classical.choose_spec N27_3K2.exists_chart_read).1

theorem rd_eq {K : NonemptyCompacts ℂ} (hK : K ∈ N27_3K2.HS) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : rd (K, w) = N21_3.recipChart (mapOf (K : Set ℂ)) w :=
  (Classical.choose_spec N27_3K2.exists_chart_read).2 (K, w) ⟨hK, hw⟩

/-- The map from the turns to the plane, read from the hull and the driver. -/
def cx (y : Xs) (w : ℂ) : ℂ := rd (y.1, crc y.2 w)

theorem cx_meas (w : ℂ) : Measurable fun y => cx y w := by
  have h : Measurable fun y : Xs => crc y.2 w := by
    have : Continuous fun t : ℝ => crc t w := by unfold crc; fun_prop
    exact this.measurable.comp measurable_snd
  exact rd_meas.comp (measurable_fst.prodMk h)

theorem crc_ball {θ : ℝ} {w : ℂ} (hw : w ∈ H) : crc θ w ∈ ball (0 : ℂ) 1 := crc_H hw

section Conf
variable {y : Xs} (hy : y.1 ∈ N27_3K2.HS) {z₀ : ℂ} {r : ℝ} (hB : ball z₀ r ⊆ H)
include hy hB

theorem cx_eq : EqOn (cx y) (fun w => N21_3.recipChart (mapOf (y.1 : Set ℂ)) (crc y.2 w)) (ball z₀ r) := fun _ hw => rd_eq hy (crc_ball (hB hw))

theorem cx_diff : DifferentiableOn ℂ (cx y) (ball z₀ r) := by
  obtain ⟨h0, s, hs⟩ := hy
  exact ((N21_3.differentiableOn_recipChart hs h0).comp (crc_diff y.2).differentiableOn fun w hw => crc_ball (hB hw)).congr (cx_eq ⟨h0, s, hs⟩ hB)

theorem cx_inj (hr2 : r < 1/2) : InjOn (cx y) (ball z₀ r) := by
  have e := cx_eq hy hB
  obtain ⟨h0, s, hs⟩ := hy
  exact ((N21_3.injOn_recipChart hs h0).comp (Slr.crc_inj_any y.2 hr2) fun w hw => crc_ball (hB hw)).congr e.symm

theorem cx_ne {w : ℂ} (hw : w ∈ ball z₀ r) : cx y w ≠ 0 := by
  rw [cx_eq hy hB hw]
  obtain ⟨h0, s, hs⟩ := hy
  exact N21_3.recipChart_ne_zero hs h0 (N21_3.mem_puncDisc (crc_ball (hB hw)) (Complex.exp_ne_zero _))

end Conf

/-- The driver of the restarted path at time `0`. -/
theorem inward_zero (e : PlaneRay) (t : ℝ) : (e.inward t).W 0 = e.w t := by
  show e.w t - (e.U (t + ((0 : ℝ≥0) : ℝ)) - e.U t) = _
  rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]

/-- What holds for the ray of almost every field. -/
structure Tn (p : ConeProfile) (x : WPField (srcP p).r) : Prop where
  good : ry p x ∈ N22_1Fin.Good
  gen : (ry p x).generated
  cont : Continuous (N28_1Fin.inn (ry p x) 0).oneGap
  hit : ∃ N : ℕ, hs N (ry p x) < N

variable {p : ConeProfile} {x : WPField (srcP p).r}

theorem Tn.spec (h : Tn p x) : 0 ≤ ft (ry p x) ∧ (ry p x).X (ft (ry p x)) = fullTurn ∧ ∀ s, 0 ≤ s → s < ft (ry p x) → (ry p x).X s ≠ fullTurn := by
  obtain ⟨N, hN⟩ := h.hit
  rw [ft_eq h.cont hN]
  exact ⟨hs_nonneg _ _, hs_spec h.cont hN⟩

theorem Tn.time (h : Tn p x) {u : DiskPair} {t : ℝ} (a : AtTurn p x u t) : t = ft (ry p x) :=
  first_uniq a.nonneg h.spec.1 ⟨a.turn, a.first⟩ h.spec.2

theorem Tn.start (h : Tn p x) {u : DiskPair} {t : ℝ} (a : AtTurn p x u t) : u.1.W 0 = (ro p x).2 := by
  rw [a.path, inward_zero, h.time a]; rfl

theorem Tn.hull (h : Tn p x) : ((ro p x).1 : Set ℂ) = (ry p x).trace (ft (ry p x)) := coe_hb h.good h.gen _ _

theorem Tn.mem (h : Tn p x) : (ro p x).1 ∈ N27_3K2.HS := by
  have hH := hull_trace (h.gen (ft (ry p x))) le_rfl
  show (0 : ℂ) ∈ ((ro p x).1 : Set ℂ) ∧ ∃ s, reciprocalDisk ((ro p x).1 : Set ℂ) s (mapOf ((ro p x).1 : Set ℂ))
  rw [h.hull]
  exact ⟨hH.zero, _, hH.spec⟩

/-- **The map `pl` is read from the hull and the driver.** -/
theorem pl_cx (h : Tn p x) {u : DiskPair} {t : ℝ} (a : AtTurn p x u t) {w : ℂ} (hw : w ∈ H) : pl p x u t w = cx (ro p x) w := by
  have hH := hull_trace (h.gen (ft (ry p x))) le_rfl
  have hc : crc (ro p x).2 w ∈ (N21_3.puncDisc : Set ℂ) := N21_3.mem_puncDisc (crc_ball hw) (Complex.exp_ne_zero _)
  unfold cx pl xc
  rw [rd_eq h.mem (crc_ball hw), h.hull, h.start a, h.time a, N21_3.recipChart_eq hH.spec hc, mapOf_trace (h.gen _) le_rfl]
  rfl

/-- The pair of the ray and its field has the law of the entrance. -/
theorem law_pair (hS : StripLaw) (hp : Fit p) : HasLawOn (wpField (srcP p).r) (fun x => ((ry p x, yo p x) : PlanePair (xs p))) (entrance (xs p)) := by
  obtain ⟨-, -, -, h4, -⟩ := src_facts hp
  obtain ⟨-, -, -, -, -, -, -, hX, -, -⟩ := inw_of hS h4
  exact hX

theorem ext_facts (hp : Fit p) : (xs p).good ∧ (xs p).ρ < avoid (xs p).q ∧ (xs p).r = (srcP p).r := by
  obtain ⟨h1, h2, -, h4, -⟩ := src_facts hp
  exact ⟨N46_3Fin.ext_good h4, by rw [show (xs p).ρ = p.c from h2, show (xs p).q = p.K from h1]; exact hp.2.2, N46_3Fin.ext_r h4⟩

theorem ae_pull (hS : StripLaw) (hp : Fit p) {Q : PlanePair (xs p) → Prop} (h : ∀ᵐ y ∂entrance (xs p), Q y) : ∀ᵐ x ∂wpField (srcP p).r, Q (ry p x, yo p x) := by
  have hX := law_pair hS hp
  rw [← hX.2] at h
  exact ae_of_ae_map hX.1 h

theorem ae_tn (hS : StripLaw) (hp : Fit p) : ∀ᵐ x ∂wpField (srcP p).r, Tn p x :=
  (ae_pull hS hp (ae_turned (ext_facts hp).1 (ext_facts hp).2.1)).mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The hull and the driver at the first full turn are measurable. -/
theorem ro_meas (hS : StripLaw) (hp : Fit p) : AEMeasurable (ro p) (wpField (srcP p).r) := by
  obtain ⟨hq, hav, -⟩ := ext_facts hp
  have h : AEMeasurable (fun y : PlanePair (xs p) => hb (y.1.record (xs p).ρ (ft y.1))) (entrance (xs p)) := by
    have e : (entrance (xs p)).restrict (⋃ N : ℕ, {y | hs N y.1 < N}) = entrance (xs p) :=
      Measure.restrict_eq_self_of_ae_mem ((ae_turned hq hav).mono fun y hy => mem_iUnion.2 hy.2.2.2)
    rw [← e, aemeasurable_iUnion_iff]
    intro N
    obtain ⟨K, hG, -⟩ := given_hs hq N
    have nB : NullMeasurableSet {y : PlanePair (xs p) | hs N y.1 < N} (entrance (xs p)) :=
      hG.1.nullMeasurable (measurableSet_lt measurable_fst measurable_const : MeasurableSet {z : Rc | z.1 < N})
    refine (meas_hb.comp_aemeasurable hG.1).restrict.congr ?_
    refine (ae_restrict_iff'₀ nB).2 ?_
    filter_upwards [ae_turned hq hav] with y hy hN
    show hb _ = hb _
    rw [ft_eq hy.2.2.1 hN]
  have hX := law_pair hS hp
  rw [← hX.2] at h
  exact h.comp_aemeasurable hX.1

/-- **A measurable set of good values.** -/
theorem exists_goodset (hS : StripLaw) (hp : Fit p) : ∃ G : Set Xs, MeasurableSet G ∧ (∀ y ∈ G, y.1 ∈ N27_3K2.HS) ∧ ∀ᵐ x ∂wpField (srcP p).r, ro p x ∈ G := by
  obtain ⟨-, -, -, h4, -⟩ := src_facts hp
  have hpr := N42_4Fin.prob_wp h4
  have hr0 : 0 < (srcP p).r := N21_2.seed_r_pos h4.2.2.1
  have m := ro_meas hS hp
  have : StandardBorelSpace (NonemptyCompacts ℂ) := inferInstance
  have h1 : ∀ᵐ y ∂(wpField (srcP p).r).map (ro p), y.1 ∈ N27_3K2.HS :=
    N27_3Fin.ae_map_std (N40_4Fin.stdAe_wp hr0) m (p := fun y : Xs => y.1 ∈ N27_3K2.HS) ((ae_tn hS hp).mono fun x hx => hx.mem)
  refine ⟨(toMeasurable ((wpField (srcP p).r).map (ro p)) {y | ¬ y.1 ∈ N27_3K2.HS})ᶜ, (measurableSet_toMeasurable _ _).compl,
    fun y hy => not_not.1 fun h => hy (subset_toMeasurable _ _ h), ?_⟩
  exact ae_of_ae_map m (measure_eq_zero_iff_ae_notMem.1 (by rw [measure_toMeasurable]; exact h1))

end IGBlueprint.Lib.N72_8Fin.Drc
