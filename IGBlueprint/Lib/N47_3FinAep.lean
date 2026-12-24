import IGBlueprint.Lib.N47_3FinPrg
import IGBlueprint.Lib.N47_3FinSlt
import IGBlueprint.Lib.N59_1FinTrkLaw

/-!
# Node 47.3, `ContStep`: every plan at the tip of a candidate

`ae_prg`: almost surely the run of a plan at the tip of an available candidate has the properties `Prg`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (LaunchE null_launchE ae_launchE own own_valid prof_value permits_agree stage_agree View view_first view_step clean exists_tested)

variable {K : ℝ} {w : Word} {d : Candidate} {V : BoundaryPlan} {k : ℝ} {E : Set (Word × (Stage × HField))}

theorem launchE_pre {l : WordLog} {x : Outward} : LaunchE k E V (pre l x) ↔ LaunchE k E (after V l) x := by
  constructor
  · intro h i hi hr
    rw [after_get] at hi
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact h j hj hr
  · intro h i hi hr
    exact h (shiftT l i) (by rw [after_get]; exact Option.map_eq_some_iff.2 ⟨i, hi, rfl⟩) hr

/-- **The slit in the common coordinates.** -/
theorem slit_goodV (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) :
    ∀ᵐ g ∂w.field K, St (dual K) (own K w d) (d.plan ++ V) (d.slit K w g) ∧
      ∃ f θ, View (dual K) (translate ((N47_2Fin.Pie.root d : ℝ) : ℂ)) (d.slit K w g) (centeredOut (dual K) g) f θ := by
  have hk := N47_2Fin.dual_flowing hK
  have hb := N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x
  obtain ⟨S, hS⟩ := prof_value (by linarith) hw.1.1 hd.1 hd.2.1 (K := K) (w := w) (d := d)
  have hS' : ∀ y ∉ S, (own K w d).value y = ((d.profile K w).moved d.x).value y := hS
  have hlaw : (own K w d).law = ((d.profile K w).moved d.x).law :=
    N47_2Fin.law_congr own_valid hb S.finite_toSet fun y hy => hS' y hy
  have ha := permits_agree own_valid hS' (N47_2Fin.profile_permits hK hw hd (join_angles hd hVa))
  have h1 := ae_path hk own_valid (join_valid hd hV hVa) ha
  rw [hlaw] at h1
  filter_upwards [N47_2Fin.slit_ae hK hw hd h1] with g hP
  obtain ⟨n, hn⟩ := N47_2Fin.result_append (k := dual K) (b := (d.profile K w).moved d.x) (u := d.plan) (v := V) (N47_2Fin.slitField d K g)
  have h2 : d.slit K w g = Outward.atStage (dual K) (own K w d) (d.plan ++ V) (N47_2Fin.slitField d K g) n := by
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

/-- **All strands of a plan at the tip of a candidate lie in `E`.** -/
theorem slit_launchV (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid) (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) (hE : MeasurableSet E)
    (hf : ∀ w : Word, w.ready → ∀ᵐ p ∂coupled (dual K) w, (w, p) ∈ E) :
    ∀ᵐ h ∂(cb d K w).law, let c := Outward.result (dual K) (cb d K w) d.plan h
      c.state.done = false → ∀ n, LaunchE (dual K) E (after V c.log) (runOf (dual K) (after V c.log) c n) := by
  have hk := dual_flowing hK
  have : IsProbabilityMeasure ((d.profile K w).moved d.x).law := prob_law hk (cb_valid d K w)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hG := slit_permitsV hK hw hd hV hVa
  refine inv_transferL (G := fun b' => b'.permits (dual K) V) (q := fun l b' g => ∀ n, LaunchE (dual K) E (after V l) (Outward.atStage (dual K) b' (after V l) g n)) hk.1 hI hG
    (fun l b' hb' hp => ae_launchE hk hb' (after_valid hV l) (after_permits hp l) hE hf) ?_
  set c := Outward.result (dual K) (cb d K w) d.plan with hc
  have hL := inv_live hI
  have h0 : ∀ m, NullMeasurableSet {ω | (c ω).state.done = false → LaunchE (dual K) E (after V (c ω).log)
      (runOf (dual K) (after V (c ω).log) (c ω) m)} (cb d K w).law := by
    intro m
    have h1 := null_launchE (k := dual K) (u := V) hE (inv_runL hk hV hI hG m).1
    obtain ⟨t, -, ht, hte⟩ := h1.exists_measurable_superset_ae_eq
    have h2 : ∀ᵐ ω ∂(cb d K w).law, (c ω).state.done = false → (ω ∈ t ↔ LaunchE (dual K) E V (runL (dual K) V (c ω) m)) := by
      have := (ae_restrict_iff'₀ hL).1 hte.mem_iff
      exact this
    refine (hL.compl.union ht.nullMeasurableSet).congr ?_
    filter_upwards [h2] with ω e1
    refine propext ?_
    show (ω ∈ {ω | (c ω).state.done = false}ᶜ ∨ ω ∈ t) ↔ ((c ω).state.done = false → _)
    by_cases e : (c ω).state.done = false
    · exact ⟨fun e2 _ => launchE_pre.1 ((e1 e).1 (e2.resolve_left fun e3 => e3 e)), fun e2 => Or.inr ((e1 e).2 (launchE_pre.2 (e2 e)))⟩
    · exact ⟨fun _ e2 => absurd e2 e, fun _ => Or.inl e⟩
  refine (NullMeasurableSet.iInter h0).congr (Eventually.of_forall fun ω => propext ?_)
  show ω ∈ ⋂ m, _ ↔ _
  rw [mem_iInter]
  exact ⟨fun h hd n => h n hd, fun h n hd => h hd n⟩

/-- **Every plan at the tip of an available candidate.** -/
theorem ae_prg {C : Set Sample} (hK : 4 < K) (hC : Carrier (dual K) C) (hw : w.branching K) (hd : d.valid K w) (hV : V.valid)
    (hVa : ∀ i ∈ V, |i.θ| ≤ π / 2) :
    ∀ᵐ g ∂w.field K, d.available K w g → Prg (dual K) C (clean (w.outerSteps K)) (N47_2Fin.Pie.root d) (after V (d.slit K w g).log)
      (d.slit K w g) (centeredOut (dual K) g) := by
  have hk := dual_flowing hK
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  filter_upwards [cand_path hK hw hd hV hVa, slit_goodV hK hw hd hV hVa, slit_ae hK hw hd (slit_launchV hK hw hd hV hVa hE hf)] with g h1 h2 h3 ha
  obtain ⟨hl, -, hP⟩ := h1.2 ha
  refine ⟨hk, fun i hi j hj => ?_, fit_after.2 (fit_mono (h2.1.live hl).1 fun _ hi => List.mem_append_right _ hi), hP, h2.2,
    fun n i hi hr => hT _ _ _ (h3 hl n i hi hr)⟩
  obtain ⟨i', hi', rfl⟩ := mem_after hi
  obtain ⟨j', hj', rfl⟩ := mem_after hj
  show |i'.θ - j'.θ| ≤ π
  have h5 := abs_le.1 (hVa i' hi')
  have h6 := abs_le.1 (hVa j' hj')
  rw [abs_le]; constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]

end IGBlueprint.Lib.N47_3Fin
