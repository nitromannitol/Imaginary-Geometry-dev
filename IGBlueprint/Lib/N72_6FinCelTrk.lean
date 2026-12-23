import IGBlueprint.Lib.N65_4FinPTrk
import IGBlueprint.Lib.N72_2FinChA

/-!
# Node 72.6, the cells: the walks of the candidates of a legal word

`ae_front`: `N65_4Fin.ae_front` for a legal word and the target `∞` (`Ch.Leg`) instead of a branching word. The proofs of 59.1 and 65.4 use of `branching` only the
statements on the slit of 47.2, which 72.2 proved for legal words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Cel

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (tipPlan runOf inv_mo side_valid side_sub permits_mono)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N65_4Fin (Front walk_land)
open IGBlueprint.Lib.N72_2Fin

variable {K : ℝ} {w : Word} {d : Candidate} {E : Set (Word × (Stage × HField))}

/-- **All strands of the walk of a candidate lie in `E`.** -/
theorem walk_launchE (hK : 4 < K) (hw : Ch.Leg d w) (hd : d.valid K w) (s : Side) (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ n, LaunchE (dual K) E [foreverTurn s.θ s]
      (runOf (dual K) [foreverTurn s.θ s] (d.slit K w g) n) := by
  have hk := N47_2Fin.dual_flowing hK
  have hb := N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x
  have := prob_law hk hb
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := Ch.slit_inv hK hw hd
  refine Ch.slit_transfer hK hw hd (q := fun b' g => ∀ n, LaunchE (dual K) E [foreverTurn s.θ s]
    (Outward.atStage (dual K) b' [foreverTurn s.θ s] g n)) (fun b' hb' hp => ?_) ?_
  · exact ae_launchE hk hb' (side_valid s) (permits_mono hp (side_sub s)) hE hf
  · set c := Outward.result (dual K) ((d.profile K w).moved d.x) d.plan with hc
    set P := ((d.profile K w).moved d.x).law with hP
    have hL := N47_2Fin.inv_live hI
    have h0 : ∀ m, NullMeasurableSet {ω | (c ω).state.done = false → LaunchE (dual K) E [foreverTurn s.θ s]
        (runOf (dual K) [foreverTurn s.θ s] (c ω) m)} P := by
      intro m
      have h1 := null_launchE (k := dual K) (u := [foreverTurn s.θ s]) hE (inv_mo hk (side_valid s) hI
        ((Ch.slit_permits hK hw hd).mono fun h a hl => permits_mono (a hl) (side_sub s)) m)
      obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
      have h2 : ∀ᵐ ω ∂P, (c ω).state.done = false → (ω ∈ t ↔ LaunchE (dual K) E [foreverTurn s.θ s]
          (runOf (dual K) [foreverTurn s.θ s] (c ω) m)) := by
        have := (ae_restrict_iff'₀ hL).1 hte.mem_iff
        exact this
      refine (hL.compl.union ht.nullMeasurableSet).congr ?_
      filter_upwards [h2] with ω e1
      refine propext ?_
      show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
      by_cases e : (c ω).state.done = false
      · exact ⟨fun e2 _ => (e1 e).1 (e2.resolve_left fun e3 => e3 e), fun e2 => Or.inr ((e1 e).2 (e2 e))⟩
      · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩
    refine (NullMeasurableSet.iInter h0).congr (Eventually.of_forall fun ω => propext ?_)
    show ω ∈ ⋂ m, _ ↔ _
    rw [mem_iInter]
    exact ⟨fun h hd n => h n hd, fun h n hd => h hd n⟩

/-- **The slit in the common coordinates.** -/
theorem slit_good (hK : 4 < K) (hw : Ch.Leg d w) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, St (dual K) (own K w d) (d.plan ++ tipPlan) (d.slit K w g) ∧
      ∃ f θ, View (dual K) (translate ((N47_2Fin.Pie.root d : ℝ) : ℂ)) (d.slit K w g) (centeredOut (dual K) g) f θ := by
  have hk := N47_2Fin.dual_flowing hK
  have hb := N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x
  obtain ⟨S, hS⟩ := prof_value (by linarith) hw.1.1 hd.1 hd.2.1 (K := K) (w := w) (d := d)
  have hS' : ∀ y ∉ S, (own K w d).value y = ((d.profile K w).moved d.x).value y := hS
  have hlaw : (own K w d).law = ((d.profile K w).moved d.x).law :=
    N47_2Fin.law_congr own_valid hb S.finite_toSet fun y hy => hS' y hy
  have ha := permits_agree own_valid hS' (Ch.profile_permits hK hw hd (N47_2Fin.long_angles hd))
  have h1 := ae_path hk own_valid (N47_2Fin.long_valid hd) ha
  rw [hlaw] at h1
  filter_upwards [Ch.slit_ae hK hw hd h1] with g hP
  obtain ⟨n, hn⟩ := N47_2Fin.result_append (k := dual K) (b := (d.profile K w).moved d.x) (u := d.plan) (v := tipPlan)
    (N47_2Fin.slitField d K g)
  have h2 : d.slit K w g = Outward.atStage (dual K) (own K w d) (d.plan ++ tipPlan) (N47_2Fin.slitField d K g) n := by
    rw [N47_2Fin.slit_eq, ← hn, stage_agree hb own_valid hS']
  rw [h2]
  refine ⟨hP.st n, ?_⟩
  clear hn h2
  induction n with
  | zero =>
    rw [N47_2Fin.Pie.slit_move (by linarith) hd.1 hd.2.1]
    exact ⟨_, _, view_first _ _⟩
  | succ n ih =>
    obtain ⟨f, θ, h3⟩ := ih
    rw [atStage_succ]
    exact view_step (hP.launch n) h3

/-- **The walks of the candidates.** -/
theorem ae_front {K : ℝ} (hK : 4 < K) {C : Set Sample} (hC : Carrier (dual K) C) {w : Word} {d : Candidate} (hw : Ch.Leg d w) (hd : d.valid K w) (s : Side) :
    ∀ᵐ g ∂w.field K, d.available K w g →
      Front C (dual K) s.θ (clean (w.outerSteps K)) (shift (centeredOut (dual K) g) (s.θ * chi (dual K))) d.root (d.stem K w g) (d.front K w g s) := by
  have hk := N47_2Fin.dual_flowing hK
  have hbv := N47_2Fin.outerSteps_valid K w
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  filter_upwards [walk_launchE hK hw hd s hE hf, slit_good hK hw hd, Ch.slit_ae hK hw hd (Ch.slit_state hK hw hd),
    Ch.slit_ae hK hw hd (Ch.slit_path hK hw hd s)] with g h1 h2 h3 h4 ha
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
  exact ⟨hW.track (clean_valid hbv) fun y c h5 h6 => clean_jump hbv h6 h5, fun t ht y hy σ hσ => walk_land hW ht hy hσ⟩

end IGBlueprint.Lib.N72_6Fin.Cel
