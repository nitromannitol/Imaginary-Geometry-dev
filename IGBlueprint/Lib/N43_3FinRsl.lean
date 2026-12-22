import IGBlueprint.Lib.N43_3FinRslFib
import IGBlueprint.Lib.N43_3FinRslLif
import IGBlueprint.Lib.N43_3FinMeaE
import IGBlueprint.Lib.N29_2ChartPullback

/-!
# Node 43.3, the field in the slit chart: measurability, and the conditional law

`meaStep`: the field in the slit chart is a measurable function of the field on the event of a wrong landing. The slit chart is a
measurable function of the first arc (`N43_3Fin.exists_slit`), the argument of its derivative too (`mea_lift`).
**`lawStep : LawStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar)

/-! ### A point of the closed half-plane -/

/-- A continuous retraction of the plane to the closed half-plane. -/
def fold (y : ℂ) : ℂ := y.re + (|y.im| : ℝ) * Complex.I

theorem fold_im (y : ℂ) : (fold y).im = |y.im| := by simp [fold]

theorem fold_eq {y : ℂ} (hy : y ∈ H) : fold y = y := by
  unfold fold
  rw [abs_of_pos (show 0 < y.im from hy)]
  exact Complex.re_add_im y

theorem continuous_fold : Continuous fold := by unfold fold; fun_prop

theorem fold_mem (y : ℂ) : pt (fold y) ∈ closure half :=
  N9_4Fin.mem_shut.2 (show 0 ≤ (fold y).im by rw [fold_im]; exact abs_nonneg _)

theorem measurable_mob (v : ℂ) : Measurable fun o : ℝ => mob o v := by
  unfold mob
  exact Complex.measurable_ofReal.add (((measurable_const.add
    (Complex.measurable_ofReal.comp measurable_inv)).inv).neg)

section Mea

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The field in a random slit chart is almost everywhere measurable. -/
theorem aem_actual {P : Measure HField} {z₀ : ℂ} {K : ℝ} {w : Word} {l : HField → ArmSlit}
    (hc : AEMeasurable (fun ω => (inp K w z₀ ω).first) P)
    (hA : ∀ᵐ ω ∂P, Arc (inp K w z₀ ω) ∧ (l ω).valid (inp K w z₀ ω)) :
    AEMeasurable (fun ω => (l ω).actual (inp K w z₀ ω)) P := by
  obtain ⟨N, o, s, t, G, hN, hNm, ho, -, -, hG, hGm, hNs⟩ := exists_slit (z₀ := z₀) (a := inp K w z₀) (fun _ => rfl) hc hA
  set χ := chi (dual K) with hχ
  -- the chart
  let F : HField × ℂ → ℂ := fun x => value (G x.1 ⟨pt (fold x.2), fold_mem x.2⟩)
  have hF : Measurable F := N1_1.measurable_value.comp (mea_joint hG hGm measurable_fst
    ((OnePoint.continuous_coe.comp continuous_fold).measurable.comp measurable_snd) fun x => fold_mem x.2)
  have hFe : ∀ ω ∈ N, ∀ y ∈ H, F (ω, y) = localCoord (l ω).f y := fun ω hω y hy => by
    show value (G ω ⟨pt (fold y), fold_mem y⟩) = value ((l ω).f (pt y))
    rw [(hNs ω hω).2.2.2.2]
    show value ((l ω).f (pt (fold y))) = _
    rw [fold_eq hy]
  obtain ⟨T, hT, hTe⟩ := mea_lift hF
  have hTe' : ∀ ω ∈ N, ∀ y ∈ H, T (ω, y) = (l ω).arg y := fun ω hω => by
    obtain ⟨g1, g2⟩ := (hNs ω hω).1
    have he : EqOn (localCoord (l ω).f) (fun y => F (ω, y)) H := fun y hy => (hFe ω hω y hy).symm
    exact hTe ω _ ((conf_f g1 g2).1.hol.congr he.symm) (N5_2Fin.lift_congr QuantumZipper.isOpen_H g2.2.2.2.1 he) g2.2.2.2.2.1
  -- the maps of the pull-back
  let f : HField → ℂ → ℂ := fun ω v => if ω ∈ N then F (ω, mob (o ω) v) else v
  let g : HField → ℂ → ℝ := fun ω v => if ω ∈ N then
    π / 2 * χ - χ * T (ω, mob (o ω) v) + 2 * χ * (((-(o ω)⁻¹ : ℝ) : ℂ) - v).arg else 0
  have hfe : ∀ ω ∈ N, EqOn (f ω) (cmp (l ω)) H := fun ω hω v hv => by
    have h1 : f ω v = F (ω, mob (o ω) v) := ite_eq_left hω
    rw [h1, hFe ω hω _ (mob_mem _ hv), ← (hNs ω hω).2.1, ← invM_coord _ hv]; rfl
  have hge : ∀ ω ∈ N, EqOn (g ω) (add (l ω) (dual K)) H := fun ω hω v hv => by
    have h1 : g ω v = π / 2 * χ - χ * T (ω, mob (o ω) v) + 2 * χ * (((-(o ω)⁻¹ : ℝ) : ℂ) - v).arg := ite_eq_left hω
    rw [h1, hTe' ω hω _ (mob_mem _ hv), ← (hNs ω hω).2.1, ← invM_coord _ hv]; rfl
  have hfm : ∀ v, Measurable fun ω => f ω v := fun v =>
    Measurable.ite hNm (hF.comp (measurable_id.prodMk ((measurable_mob v).comp ho))) measurable_const
  have hgm : ∀ v, Measurable fun ω => g ω v := fun v =>
    Measurable.ite hNm ((measurable_const.sub (measurable_const.mul
      (hT.comp (measurable_id.prodMk ((measurable_mob v).comp ho))))).add (measurable_const.mul
        (Complex.measurable_arg.comp ((Complex.measurable_ofReal.comp ho.inv.neg).sub_const v)))) measurable_const
  have hid : ∀ ω ∉ N, f ω = id := fun ω hω => funext fun v => ite_eq_right hω
  have hconf : ∀ ω, N42_1Fin.Conf (f ω) := fun ω => by
    by_cases hω : ω ∈ N
    · obtain ⟨g1, g2⟩ := (hNs ω hω).1
      have h1 := (conf_cmp g1 g2).1
      exact ⟨h1.hol.congr (hfe ω hω), h1.inj.congr (hfe ω hω).symm, fun v hv => by rw [hfe ω hω hv]; exact h1.maps hv⟩
    · rw [hid ω hω]; exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  have hgc : ∀ ω, ContinuousOn (g ω) H := fun ω => by
    by_cases hω : ω ∈ N
    · obtain ⟨g1, g2⟩ := (hNs ω hω).1
      exact (add_cont g2 (dual K)).congr (hge ω hω)
    · exact continuousOn_const.congr fun v _ => ite_eq_right hω
  have hm := N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := hWin) f g (fun ω => (hconf ω).hol) (fun ω => (hconf ω).inj)
    (fun ω => (hconf ω).maps) (fun v _ => hfm v) hgc fun v _ => hgm v
  refine ⟨fun ω => pullAdd hWin (f ω) (g ω) ω, hm.comp (measurable_id.prodMk measurable_id), ?_⟩
  filter_upwards [hN] with ω hω
  obtain ⟨g1, g2⟩ := (hNs ω hω).1
  rw [actual_eq g1 g2]
  exact (N42_1Fin.pullAdd_congr (hfe ω hω) (hge ω hω) _).symm

end Mea

/-- **The field in the slit chart is a function of the field.** -/
theorem meaStep : MeaStep := by
  intro K w z hK hw hz hA
  have hE : NullMeasurableSet {h | Wrong (inp K w z h)} (w.unsigned K).law := null_wrong hK hz
  exact aem_actual (aem_initial hK hz .left).restrict ((ae_restrict_iff'₀ hE).2 hA)

/-- **The field in the slit chart, given the ray of the first arc**, has the heights of the outgoing word. -/
theorem lawStep : LawStep := lawStep_of meaStep

end IGBlueprint.Lib.N43_3Fin.Rst
