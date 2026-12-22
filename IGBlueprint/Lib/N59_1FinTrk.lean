import IGBlueprint.Lib.N59_1FinTrkEnd

/-!
# Node 59.1, Step 1

`trackStep : TrackStep K`: almost surely every walk of a candidate is a track. The data are the outward data of the word without the changes of
weight zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

variable {K : ℝ} {w : Word} {d : Candidate}

open scoped Classical in
theorem frame_eq (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) (p : Sph) :
    d.frame p = exchange (translate ((N47_2Fin.Pie.root d : ℝ) : ℂ) p) := by
  show (if d.e = pole then id else targetMap (value d.e).re) (exchange (translate (d.x : ℂ) p)) = _
  unfold N47_2Fin.Pie.root
  by_cases h : d.e = pole
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h, N47_2Fin.Pie.target_eq (N47_2Fin.value_ne_zero he h0 h)]
    congr 1
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (z + d.x + -((value d.e).re : ℂ)⁻¹) = pt (z + ((d.x - (value d.e).re⁻¹ : ℝ) : ℂ))
      congr 1; push_cast; ring

theorem outward_eq (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : d.outward = translate ((N47_2Fin.Pie.root d : ℝ) : ℂ) := by
  funext p
  show exchange (d.frame p) = _
  rw [frame_eq he h0, N3_2.exchange_exchange]

theorem root_eq (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : d.root = N47_2Fin.Pie.root d := by
  unfold Candidate.root
  rw [outward_eq he h0]
  show (value (pt (0 + ((N47_2Fin.Pie.root d : ℝ) : ℂ)))).re = _
  rw [zero_add]; rfl

/-- **Step 1.** -/
theorem trackStep (hK : 4 < K) : TrackStep K := by
  intro C hC w hw
  have hk := N47_2Fin.dual_flowing hK
  have hbv := N47_2Fin.outerSteps_valid K w
  refine ⟨clean (w.outerSteps K), fun d hd s => ?_⟩
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  filter_upwards [walk_launchE hK hw hd s hE hf, slit_good hK hw hd, N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_state hK hw hd),
    N47_2Fin.slit_ae hK hw hd (N47_2Fin.slit_path hK hw hd s)] with g h1 h2 h3 h4 ha
  have hl := N47_2Fin.live_of_available (K := K) (w := w) h3 ha
  have hP : Path (dual K) ((d.slit K w g).stepMean (dual K)) [ev s] (d.slit K w g).state.h := h4 hl
  obtain ⟨hSt, hview⟩ := h2
  have hfit : Fit (dual K) (own K w d) [ev s] (d.slit K w g).state.chart (d.slit K w g).state.past (d.slit K w g).state.w
      (d.slit K w g).state.last := N47_2Fin.fit_mono (hSt.live hl).1 fun i hi => by
    rw [List.mem_singleton.1 hi]; exact List.mem_append_right _ (N47_2Fin.side_mem s)
  set c := d.slit K w g with hc
  set r := N47_2Fin.Pie.root d with hr
  -- the number of stages
  set N := Outward.count (dual K) (c.stepMean (dual K)) [ev s] c.state.h with hN
  have hwalk : d.walks K w g s = (runOf (dual K) [ev s] c N).state.past := rfl
  have hlive : ∀ n < N, (runOf (dual K) [ev s] c n).state.done = false := fun n hn => by
    have h5 : ¬ (runOf (dual K) [ev s] c n).ended [ev s] := Nat.notMem_of_lt_sInf hn
    by_contra h6
    exact h5 (Or.inl (by simpa using h6))
  obtain ⟨a1, a2, a3, a4⟩ := N61_4Fin.walk_done hk hP
  change (runOf (dual K) [ev s] c N).state.past.start = _ at a1
  change (runOf (dual K) [ev s] c N).state.past.finish = _ at a2
  change (runOf (dual K) [ev s] c N).state.past.trace ⊆ _ at a3
  change (runOf (dual K) [ev s] c N).state.past.Simple at a4
  have hcont : ContinuousOn (translate (r : ℂ) ∘ c.state.chart) (closure half) :=
    (N5_2.continuous_translate _).comp_continuousOn hfit.geo.cont
  have hinj : InjOn (translate (r : ℂ) ∘ c.state.chart) (runOf (dual K) [ev s] c N).state.past.trace :=
    (N5_2L.translate_injective _).comp_injOn (hfit.geo.inj_seen.mono (Geo.seen_of a3 fun σ x hx hm =>
      (N47_3Fin.run_offV hk (self_turn (ev s)) hfit hP N).1 x (N7_2Fin.ray_ne hx) hm))
  have hfront : d.front K w g s = (runOf (dual K) [ev s] c N).state.past.map (translate (r : ℂ) ∘ c.state.chart) := by
    show (d.walks K w g s).map (d.outward ∘ c.state.chart) = _
    rw [outward_eq hd.1 hd.2.1, hwalk]
  have hstem : d.stem K w g = c.state.past.map (translate (r : ℂ)) := by
    show c.state.past.map d.outward = _
    rw [outward_eq hd.1 hd.2.1]
  rw [root_eq hd.1 hd.2.1]
  have hW : Wlk (dual K) C (clean (w.outerSteps K)) s r c (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) (centeredOut (dual K) g)
      (d.stem K w g) (d.front K w g s) N :=
    { hk := hk
      fit := hfit
      path := hP
      view := hview
      test := fun n hn hr => hT _ _ _ (h1 ha n (ev s) (Wlk.step n hn).2 hr)
      shft := rfl
      stem := hstem
      simple := by rw [hfront]; exact N61_4Fin.map_simple a3 hcont hinj a4
      finish := by
        rw [hfront, (N7_3Fin.map_facts a3 hcont).2.1, a2]
        show translate (r : ℂ) (c.state.chart pole) = pole
        rw [hfit.geo.inf]; rfl
      last := hfront.symm
      live := hlive }
  exact hW.track (clean_valid hbv) fun y c h5 h6 => clean_jump hbv h6 h5

end IGBlueprint.Lib.N59_1Fin
