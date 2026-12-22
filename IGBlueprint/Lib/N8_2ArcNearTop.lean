import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2ArcMeas
import IGBlueprint.Lib.N8_2ArcLaw
import IGBlueprint.Lib.N8_2Wall

/-!
Card 04 of node 8.2: the two arc statements (matching of the upward arcs, continuity of the
downward kernel) give convergence of the downward marginals.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)

theorem nearTop_of_arcs {k : ℝ} (hk : ordinary k) (hup : ArcMatch k) (hdown : ArcDown k) :
    N8_2Root.NearTop k := by
  intro w c hw htop hc hct ε hε
  have he : (0:ℝ) < ε / 5 := by positivity
  set e : ℝ≥0∞ := ENNReal.ofReal (ε / 5) with hedef
  obtain ⟨ρ, hρ, A, hAm, hA, hclose⟩ := hdown w hw htop (ε / 5) he
  filter_upwards [hup w c hw htop hc hct ρ (ε / 5) hρ he] with n hn
  obtain ⟨J, hJP, hTV, hsnd, hbad⟩ := hn
  haveI := hJP
  intro B hB
  set u := w.changeTop (c n) with hudef
  have hu : u.valid := N8_2Wall.changeTop_valid hw (hc n).1 (hc n).2
  have hB' : MeasurableSet (thickening (ε / 5) B) := isOpen_thickening.measurableSet
  set g : C(K,Sph) × Wall → ℝ≥0∞ := fun y => downKer k y B with hg
  set g' : C(K,Sph) × Wall → ℝ≥0∞ := fun y => downKer k y (thickening (ε / 5) B) with hg'
  have hgm : Measurable g := measurable_downKer_all hk B hB
  have hg'm : Measurable g' := measurable_downKer_all hk _ hB'
  have hg1 : ∀ y, g y ≤ 1 := fun y => by
    haveI := isProbabilityMeasure_downKer hk y
    exact prob_le_one
  set bad : Set (Curve × Curve) :=
    {l | ¬ Close ρ (obs u l.1) (obs w l.2)} ∪ {l | obs w l.2 ∈ Aᶜ} with hbaddef
  set T := toMeasurable J bad with hT
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have hJT : J T ≤ e + e := by
    rw [hT, measure_toMeasurable]
    refine (measure_union_le _ _).trans (add_le_add hbad ?_)
    have h1 : J {l | obs w l.2 ∈ Aᶜ} = ((passLaw k .left w).map (obs w)) Aᶜ := by
      rw [← hsnd, Measure.map_map (measurable_obs w) measurable_snd,
        Measure.map_apply ((measurable_obs w).comp measurable_snd) hAm.compl]
      rfl
    rw [h1]
    exact hA
  have hpt : ∀ l : Curve × Curve,
      g (obs u l.1) ≤ g' (obs w l.2) + e + T.indicator 1 l := by
    intro l
    by_cases hl : l ∈ bad
    · have hlT : l ∈ T := subset_toMeasurable _ _ hl
      rw [indicator_of_mem hlT]
      exact (hg1 _).trans le_add_self
    · rw [hbaddef, mem_union, not_or] at hl
      have h1 : Close ρ (obs u l.1) (obs w l.2) := not_not.1 hl.1
      have h2 : obs w l.2 ∈ A := not_not.1 hl.2
      exact (hclose _ _ h1 h2 B hB).trans le_self_add
  rw [directWalkLaw_snd_eq hk hu B hB, directWalkLaw_snd_eq hk hw _ isOpen_thickening.measurableSet]
  have h1 : ∫⁻ a, g (obs u a) ∂passLaw k .left u ≤
      ∫⁻ l, g (obs u l.1) ∂J + e := by
    have h := hTV (fun a => g (obs u a)) (hgm.comp (measurable_obs u)) (fun _ => hg1 _)
    rwa [lintegral_map (show Measurable fun a => g (obs u a) from hgm.comp (measurable_obs u))
      measurable_fst] at h
  have h2 : ∫⁻ l, g (obs u l.1) ∂J ≤
      ∫⁻ a, g' (obs w a) ∂passLaw k .left w + e + (e + e) := by
    refine (lintegral_mono hpt).trans ?_
    have hm : Measurable fun l : Curve × Curve => g' (obs w l.2) :=
      (hg'm.comp (measurable_obs w)).comp measurable_snd
    rw [lintegral_add_left (show Measurable fun l : Curve × Curve => g' (obs w l.2) + e from
        hm.add measurable_const), lintegral_add_left hm, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_one hTm, ← hsnd,
      lintegral_map (show Measurable fun a => g' (obs w a) from hg'm.comp (measurable_obs w))
        measurable_snd]
    exact add_le_add le_rfl hJT
  have h4 : e + (e + e) + e ≤ ENNReal.ofReal ε := by
    rw [hedef, ← ENNReal.ofReal_add he.le he.le, ← ENNReal.ofReal_add he.le (by positivity),
      ← ENNReal.ofReal_add (by positivity) he.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ a, g (obs u a) ∂passLaw k .left u
      ≤ ∫⁻ a, g' (obs w a) ∂passLaw k .left w + e + (e + e) + e :=
        h1.trans (add_le_add h2 le_rfl)
    _ = ∫⁻ a, g' (obs w a) ∂passLaw k .left w + (e + (e + e) + e) := by
        simp only [add_assoc]
    _ ≤ ∫⁻ a, downKer k (obs w a) (thickening ε B) ∂passLaw k .left w + ENNReal.ofReal ε :=
        add_le_add (lintegral_mono fun a => measure_mono (thickening_mono (by linarith) B)) h4

end IGBlueprint.Lib.N8_2Arc
