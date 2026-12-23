import IGBlueprint.Lib.N31_8FinRules
import IGBlueprint.Lib.N31_8FinBall
import IGBlueprint.Lib.N31_8FinPairs
import IGBlueprint.Lib.N21_2FinRepr
import IGBlueprint.Lib.N29_8PropLaw

/-!
# Node 31.8: the local field, and locally constant distributions

`localLaw`: node 25.2 for the field modulo the period. `glue`: a distribution which is constant near each point of a connected window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N31_8Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_11Fin (sd_r)

theorem local_ac {p : Seed} (hp : p.good) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {m : ℂ → ℝ} {h : Ω → Fld U}
    (hU : Greenian U) (hm : Harmonic (points U) m) (hh : HasLawOn P h (gffLaw U m)) (hV : V ≤ U) (hVU : insideCompactly V U)
    (hne : (points V).Nonempty) :
    AEMeasurable (fun x => reduceField p.r (restrictField V (h x))) P ∧
      P.map (fun x => reduceField p.r (restrictField V (h x))) ≪ (wpField p.r).map fun f => f.part V := by
  have hr := N21_2.seed_r_pos hp
  have : Fact (points V).Nonempty := ⟨hne⟩
  have mR : Measurable fun g : Fld V => reduceField p.r g := N21_2Fin.measurable_reduce p.r
  have m1 : Measurable fun g : Fld U => reduceField p.r (restrictField V g) := mR.comp (N25_2.measurable_restrictField hV)
  have m2 : Measurable fun g : PlaneField => reduceField p.r (restrictField V g) := mR.comp (N25_2.measurable_restrictField le_top)
  have p1 := N29_8Prop.measurable_pfp hp hne hV
  have p2 := N29_8Prop.measurable_pfp hp hne (le_top : V ≤ ⊤)
  have e : ∀ {U' : Window} (g : Fld U'), reduceField p.r (restrictField V g) = reduceField p.r (N29_8Prop.pfp p V g) := fun g =>
    N25_2Pin.reduce_eq_iff.2 (N29_8Prop.pfp_rel hp hne g)
  refine ⟨m1.comp_aemeasurable hh.1, ?_⟩
  have e1 : P.map (fun x => reduceField p.r (restrictField V (h x))) =
      ((gffLaw U m).map (N29_8Prop.pfp p V)).map fun g => reduceField p.r g := by
    rw [Measure.map_map mR p1, ← hh.2, AEMeasurable.map_map_of_aemeasurable (mR.comp p1).aemeasurable hh.1]
    congr 1
    exact funext fun x => e (h x)
  have e2 : (wpField p.r).map (fun f => f.part V) =
      ((plaw p).map (N29_8Prop.pfp p V)).map fun g => reduceField p.r g := by
    rw [Measure.map_map mR p2, plaw, N28_3.plane_background_law hp, Measure.map_map (mR.comp p2) (N21_2.measurable_rep hr)]
    congr 1
    exact funext fun x => e x.rep
  rw [e1, e2]
  exact (N29_8Prop.pfp_ac hp hU hm hVU hne).map mR

theorem bw_points (o : ℂ) (s : ℝ) : points (ballWin o s) = ball o s := N25_2.points_ballWin o s

/-- **The local law.** -/
theorem localLaw : LocalLaw := by
  intro Ω _ U P m k θ z h γ a o s hs ho V r
  have hk := a.2.2.1
  have h1 : points V ⊆ points (ballWin o (6 * s)) := by
    show points (ballWin o (4 * s)) ⊆ _
    rw [bw_points, bw_points]
    exact ball_subset_ball (by linarith)
  have hVU : insideCompactly V U :=
    ⟨ho.1.of_isClosed_subset isClosed_closure (closure_mono h1), (closure_mono h1).trans ho.2⟩
  have hne : (points V).Nonempty := by
    show (points (ballWin o (4 * s))).Nonempty
    rw [bw_points]
    exact ⟨o, mem_ball_self (by linarith)⟩
  have h2 := local_ac (good hk) a.1.1 a.1.2.2.2 (dense_law a) (fun v hv => hVU.2 (subset_closure hv))
    hVU hne
  rwa [sd_r hk] at h2

/-- **Step 5.** -/
theorem glue : Glue := by
  intro U d hU h
  have hloc : ∀ c : ℝ, (∀ p ∈ points U, ∃ s : ℝ, 0 < s ∧ Represents d (ball p s) fun _ => c) → d = regular U fun _ => c := by
    intro c hc
    refine N25_2.fld_ext fun ψ => ?_
    have h1 := N21_2Fin.rep_of_local d (U := points U) (g := fun _ => 0) continuousOn_const (c := c) (fun p hp => by
      obtain ⟨s, hs, hsr⟩ := hc p hp
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 U.isOpen p hp
      refine ⟨min s ε, lt_min hs hε, (ball_subset_ball (min_le_right _ _)).trans hεU, fun ψ hψ => ?_⟩
      rw [hsr ψ (hψ.trans (ball_subset_ball (min_le_left _ _)))]
      simp only [zero_mul, integral_zero, zero_add]
      exact integral_const_mul _ _) ψ ψ.tsupport_subset
    rw [h1, N25_2.regular_apply (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet)]
    simp only [zero_mul, integral_zero, zero_add]
    exact (integral_const_mul _ _).symm
  rcases (points U).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · exact ⟨0, hloc 0 fun p hp => absurd (h0 ▸ hp : p ∈ (∅ : Set ℂ)) (notMem_empty p)⟩
  obtain ⟨s₀, hs₀, c₀, hc₀⟩ := h p₀ hp₀
  refine ⟨c₀, hloc c₀ ?_⟩
  let S : ℝ → Set ℂ := fun c => {p | ∃ W, IsOpen W ∧ W ⊆ points U ∧ p ∈ W ∧ Represents d W fun _ => c}
  have hS : ∀ c, IsOpen (S c) := fun c => isOpen_iff_mem_nhds.2 fun p ⟨W, hW, hWU, hpW, hc⟩ =>
    mem_of_superset (hW.mem_nhds hpW) fun q hq => ⟨W, hW, hWU, hq, hc⟩
  have hdis : ∀ c c' p, p ∈ S c → p ∈ S c' → c = c' := fun c c' p ⟨W, hW, hWU, hpW, hc⟩ ⟨W', hW', _, hpW', hc'⟩ => by
    have hO : IsOpen (W ∩ W') := hW.inter hW'
    have h1 := repr_unique (g := fun _ => c) (g' := fun _ => c') hO (inter_subset_left.trans hWU) measurable_const measurable_const
      ⟨|c|, fun _ _ => le_rfl⟩ ⟨|c'|, fun _ _ => le_rfl⟩ (fun φ hφ => hc φ (hφ.trans inter_subset_left))
      fun φ hφ => hc' φ (hφ.trans inter_subset_right)
    exact value_unique (g := fun _ => c) hO ⟨p, hpW, hpW'⟩ (ae_of_all _ fun _ => rfl) h1
  have hball : ∀ p ∈ points U, ∀ s > 0, ∀ c, Represents d (ball p s) (fun _ => c) → p ∈ S c := fun p hp s hs c hc =>
    ⟨ball p s ∩ points U, isOpen_ball.inter U.isOpen, inter_subset_right, ⟨mem_ball_self hs, hp⟩,
      fun φ hφ => hc φ (hφ.trans inter_subset_left)⟩
  have hsub : points U ⊆ S c₀ := by
    refine hU.subset_left_of_subset_union (hS c₀) (isOpen_iUnion fun c : {c // c ≠ c₀} => hS c) ?_ ?_
      ⟨p₀, hp₀, hball p₀ hp₀ s₀ hs₀ c₀ hc₀⟩
    · refine disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨c, hc⟩ := mem_iUnion.1 hp'
      exact c.2 (hdis _ _ p hc hp)
    · intro p hp
      obtain ⟨s, hs, c, hc⟩ := h p hp
      by_cases hcc : c = c₀
      · subst hcc; exact .inl (hball p hp s hs _ hc)
      · exact .inr (mem_iUnion.2 ⟨⟨c, hcc⟩, hball p hp s hs c hc⟩)
  intro p hp
  obtain ⟨W, hW, -, hpW, hc⟩ := hsub hp
  obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.1 hW p hpW
  exact ⟨s, hs, fun φ hφ => hc φ (hφ.trans hsW)⟩

end IGBlueprint.Lib.N31_8Fin
