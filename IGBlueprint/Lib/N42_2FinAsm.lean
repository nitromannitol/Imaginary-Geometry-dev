import IGBlueprint.Lib.N42_2FinDefs
import IGBlueprint.Lib.N42_1Fin
import IGBlueprint.Lib.N8_1FinGiv
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.S04Local

/-!
# Node 42.2: the assembly of the comparison

`fibre_prefix`: in a fibre over the retained state, almost surely the mapped tip chord is an initial
part of the old path. `caps422_of`: the statement, from the steps of `N42_2FinDefs`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin

attribute [-instance] IGBlueprint.curveTopology

variable {K : ℝ} {b : Steps} {u : BoundaryPlan}

/-- Two states with the same current field have the same tip chord. -/
theorem same_tip {c c' : Outward} (e : Same c c') (hd : c.state.done = false) :
    c.tipWord K = c'.tipWord K ∧ c.tipField K = c'.tipField K ∧ c.tipChord K = c'.tipChord K := by
  have h1 : c.tipWord K = c'.tipWord K := by
    unfold Outward.tipWord Outward.stepMean
    rw [e.w, e.l]
  have h2 : c.tipField K = c'.tipField K := by
    unfold Outward.tipField
    rw [e.h hd]
  exact ⟨h1, h2, by unfold Outward.tipChord; rw [h1, h2]⟩

theorem joint_spec : Measurable jointGraph ∧ ∀ k w, 0 < k → w.ordered →
    FieldGraph k w (fun H => jointGraph ((k, w), H)) :=
  Classical.epsilon_spec N5_3.exists_uniform_pathGraph

/-- The law of the tip chord and its field in a fibre. -/
theorem fibre_law (hK : 4 < K) {S : Skel} {κ : Measure HField} (hF : FibOK κ (dual K) b u S)
    (hd : S.done = false) (hl : (innerOf K (S.l, S.w)).legal) {Q : Curve × HField → Prop}
    (hQ : ∀ᵐ p ∂paired K (innerOf K (S.l, S.w)), Q p) :
    ∀ᵐ ω ∂κ, Q ((S.out ω).tipChord K, (S.out ω).tipField K) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hFit, -⟩ := hF.sst.st.live hd
  have ho : S.w.ordered := hFit.ord
  have hs := signed422 K hK S.w S.l ho hl fun v hv => joint_spec.2 K v hK0 hv
  have hfl := hF.field hd
  have hG : AEMeasurable (fun h => shift (S.fld h) (S.l * chi (dual K))) κ :=
    ((N42_1Fin.measurable_shift _).comp (hF.sst.meas_fld hd)).aemeasurable
  have h1 := hs.1
  rw [← hfl] at h1
  have h2 : ∀ᵐ p ∂(κ.map fun h => shift (S.fld h) (S.l * chi (dual K))).map
      (fun h => (jointGraph ((K, innerOf K (S.l, S.w)), signedIn (dual K) (shift h (-S.l * chi (dual K)))),
        signedIn (dual K) (shift h (-S.l * chi (dual K))))), Q p := by
    rw [hfl]
    have h3 := hs.2
    exact h3.symm ▸ hQ
  have h3 := ae_of_ae_map hG (ae_of_ae_map h1 h2)
  filter_upwards [h3] with ω hω
  have e1 : (S.out ω).tipField K = signedIn (dual K)
      (shift (shift (S.fld ω) (S.l * chi (dual K))) (-S.l * chi (dual K))) := tipField_shift (S.out ω) K
  have e2 : (S.out ω).tipChord K = jointGraph ((K, innerOf K (S.l, S.w)), (S.out ω).tipField K) := rfl
  rw [e2, e1]
  exact hω

/-- **The prefix in a fibre.** -/
theorem fibre_prefix (hK : 4 < K) (s1 : TurnStep422 (dual K)) (s2 : FollowStep422 K)
    (s3 : EndStep422 K) (hb : b.valid) (hu : u.valid) (hr0 : (b.innerWord K).ready)
    (Ψ : Fam K (b.innerWord K)) {S : Skel} {κ : Measure HField} (hF : FibOK κ (dual K) b u S)
    (hsame : ∀ᵐ ω ∂κ, Same (C422 K b u ω) (S.out ω))
    (hpath : ∀ᵐ ω ∂κ, Path (dual K) b u ω) (hgood : ∀ᵐ ω ∂κ, Ψ.good (signedIn (dual K) ω))
    (hev : ∀ᵐ ω ∂κ, ω ∈ E422 K b u → (C422 K b u ω).state.done = false ∧
      ((C422 K b u ω).tipWord K).legal ∧ Clean422 K (C422 K b u ω) ∧
      ((C422 K b u ω).tipChord K).run 0 = pt 0 ∧ ((C422 K b u ω).tipChord K).trace ⊆ closure half) :
    ∀ᵐ ω ∂κ, ω ∈ E422 K b u → (D422 K (C422 K b u ω)).Prefix
      ((graphPath K (b.innerWord K) (signedIn (dual K) ω)).map exchange) := by
  have hK0 : 0 < K := by linarith
  have hk : flowing (dual K) := by
    unfold flowing dual
    exact ⟨by positivity, by rw [div_lt_iff₀ hK0]; linarith⟩
  by_cases hS : S.done = false ∧ (innerOf K (S.l, S.w)).legal
  · obtain ⟨hd, hl⟩ := hS
    obtain ⟨hFit, hHol⟩ := hF.sst.st.live hd
    have h1 := fibre_law hK hF hd hl (s2 b u S.f S.q S.w S.l hb hFit hHol hr0 (N5_2.ready_of_legal hl) Ψ)
    filter_upwards [h1, hsame, hpath, hgood, hev] with ω a1 a2 a3 a4 a5 hω
    obtain ⟨c1, c2, c3, c4, c5⟩ := a5 hω
    obtain ⟨-, e2, e3⟩ := same_tip (K := K) a2 c1
    have hres : C422 K b u ω = Outward.atStage (dual K) b u ω (bound b u) := result_eq hk hu.2.2 a3
    have hread : Read422 (dual K) S.f S.q ω (C422 K b u ω).state.h := by
      have h2 := s1 b u ω a3 (bound b u) (by rw [← hres]; exact c1)
      rw [← hres, a2.f, a2.q] at h2
      exact h2
    have hG : Geo (C422 K b u ω).state.chart (C422 K b u ω).state.past := by
      rw [a2.f, a2.q]
      exact hFit.geo
    have hpre := s3 (C422 K b u ω) (graphPath K (b.innerWord K) (signedIn (dual K) ω)) hG c3 c4 c5
      (by
        rw [a2.f, a2.q, e3]
        exact a1 (e3 ▸ c4) (e3 ▸ c5) ω (C422 K b u ω).state.h hread a4 (e2 ▸ rfl))
    have hlim : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h3 := N5_4.prefix_limit (c := D422 K (C422 K b u ω)) hlim fun n => hpre _ ⟨by
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith, by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith⟩
    rwa [N1_1.part_zero_one] at h3
  · filter_upwards [hsame, hev] with ω a2 a5 hω
    obtain ⟨c1, c2, -⟩ := a5 hω
    refine absurd ⟨a2.done.symm.trans c1, ?_⟩ hS
    have := (same_tip (K := K) a2 c1).1
    rw [this] at c2
    exact c2

/-- The tip chord starts at the origin and stays in the closed half plane. -/
theorem chord_geom (hK : 0 < K) [IsFiniteMeasure (P422 K b u)] (ha : Active422 K b u)
    (hl : Kernel422 K b u) : ∀ᵐ h ∂P422 K b u, ((C422 K b u h).tipChord K).run 0 = pt 0 ∧
      ((C422 K b u h).tipChord K).trace ⊆ closure half := by
  have hm : MeasurableSet {x : Curve × HField | x.1.start = pt 0 ∧ x.1.trace ⊆ closure half} :=
    ((N4_3Start.measurableSet_start (pt 0)).preimage measurable_fst).inter
      ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_fst)
  refine N8_1Fin.ae_of_given hl (hm.preimage measurable_snd) ?_
  filter_upwards [ha.2] with h hh
  exact N4_1.ae_paired_geom hK hh.2.2.2.2.1.1

/-- **The comparison with the old path, from the steps.** -/
theorem caps422_of (hK : 4 < K) (v : Word) (hm : Fits422 K v b) (hu : u.strict)
    (hp : b.permits (dual K) u) (ha : Active422 K b u) (hl : Kernel422 K b u)
    (hd : ∀ᵐ h ∂P422 K b u, Clean422 K (C422 K b u h)) (s1 : TurnStep422 (dual K))
    (s2 : FollowStep422 K) (s3 : EndStep422 K) (s4 : OldStep422 K) (s5 : PrefixStep422) :
    Compare422 K v b u := by
  have hK0 : 0 < K := by linarith
  have hk : flowing (dual K) := by
    unfold flowing dual
    exact ⟨by positivity, by rw [div_lt_iff₀ hK0]; linarith⟩
  have hb := hm.2.1
  have hv : u.valid := hu.1
  have := prob_law hk hb
  have : IsFiniteMeasure (P422 K b u) := by
    unfold P422
    infer_instance
  have hac : P422 K b u ≪ b.law := Measure.restrict_le_self.absolutelyContinuous
  have hpath := ae_path hk hb hv hp
  obtain ⟨C, m1, m2, d, Φ, γ, hI⟩ := inv_all hk hb hv hp (bound b u)
  have hI' := hI.congr (c' := C422 K b u) (hpath.mono fun h e => (result_eq hk hv.2.2 e).symm)
  -- the normal old word
  have hfit := s4 v b hm
  have hr0 := N5_2.ready_of_legal hfit.1
  have hlaw := signed_steps K hK (b.innerWord K) b hfit
  have hold : old422 K v = fun h =>
      (graphPath K (b.innerWord K) (signedIn (dual K) h)).map exchange := by
    funext h
    unfold old422
    rw [graphPath_fits422 K hK0 b v (b.innerWord K) hm hfit]
  obtain ⟨Ψ⟩ := nonempty_fam (n4_1 K hK0).1 hr0
  have hgood : ∀ᵐ h ∂b.law, Ψ.good (signedIn (dual K) h) := by
    have h1 := Ψ.ae_good hK0 hfit.1.1
    rw [← hlaw.2] at h1
    exact ae_of_ae_map hlaw.1 h1
  -- the almost sure properties of the retained state
  have hchord := chord_geom hK0 ha hl
  have hev : ∀ᵐ h ∂b.law, h ∈ E422 K b u → (C422 K b u h).state.done = false ∧
      ((C422 K b u h).tipWord K).legal ∧ Clean422 K (C422 K b u h) ∧
      ((C422 K b u h).tipChord K).run 0 = pt 0 ∧
      ((C422 K b u h).tipChord K).trace ⊆ closure half := by
    refine (ae_restrict_iff'₀ ha.1).1 ?_
    filter_upwards [ha.2, hd, hchord] with h h1 h2 h3
    exact ⟨h1.1, h1.2.2.2.2.1, h2, h3⟩
  -- the prefix in the fibres
  have hfib : ∀ᵐ ω₀ ∂b.law, ∀ᵐ ω ∂fib b.law d ω₀, ω ∈ E422 K b u →
      (D422 K (C422 K b u ω)).Prefix
        ((graphPath K (b.innerWord K) (signedIn (dual K) ω)).map exchange) := by
    filter_upwards [hI'.fibers, CondKernelAe.ae_ae_condExpKernel (m := observed d) hpath,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hgood,
      CondKernelAe.ae_ae_condExpKernel (m := observed d) hev] with ω₀ a1 a2 a3 a4
    exact fibre_prefix hK s1 s2 s3 hb hv hr0 Ψ a1.2.2 a1.2.1 a2 a3 a4
  -- the event is measurable
  have hD : AEMeasurable (fun h => D422 K (C422 K b u h)) (P422 K b u) := by
    refine aemeasurable_mapCurve (F := fun h => (C422 K b u h).state.chart ∘ exchange) ?_
      (fun p hp => (hI'.mo.chart _ (N17_2Raw.mapsTo_exchange hp)).mono_ac hac)
      (measurable_fst.comp_aemeasurable hl.2.1) (hchord.mono fun h hh => hh.2)
    filter_upwards [ha.2, hac.ae_le hpath] with h h1 h2
    have h3 : C422 K b u h = Outward.atStage (dual K) b u h (bound b u) := result_eq hk hv.2.2 h2
    have h4 := (h2.st (bound b u)).live (by rw [← h3]; exact h1.1)
    rw [← h3] at h4
    exact h4.1.geo.cont.comp N35_3.continuous_exchange.continuousOn N17_2Raw.mapsTo_exchange
  have hO : AEMeasurable (fun h =>
      (graphPath K (b.innerWord K) (signedIn (dual K) h)).map exchange) (P422 K b u) := by
    have h1 := (N15_6.hasLawOn_graphPath hK0 hfit.1.1).1
    rw [← hlaw.2] at h1
    exact ((N17_2Chart.continuous_mapCurve N35_3.continuous_exchange).measurable.comp_aemeasurable
      (h1.comp_aemeasurable hlaw.1)).mono_ac hac
  have hnull : NullMeasurableSet {h | ¬ (h ∈ E422 K b u → (D422 K (C422 K b u h)).Prefix
      ((graphPath K (b.innerWord K) (signedIn (dual K) h)).map exchange))} b.law := by
    have h1 : NullMeasurableSet {h | (D422 K (C422 K b u h)).Prefix
        ((graphPath K (b.innerWord K) (signedIn (dual K) h)).map exchange)}
        (b.law.restrict (E422 K b u)) :=
      (hD.prodMk hO).nullMeasurableSet_preimage s5
    have h2 := (nullMeasurableSet_restrict ha.1).1 h1.compl
    refine h2.congr (Eventually.of_forall fun h => ?_)
    refine propext ?_
    show (_ ∧ h ∈ E422 K b u) ↔ ¬ (h ∈ E422 K b u → _)
    rw [Classical.not_imp, and_comm]
    rfl
  have hall := CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) hnull hfib
  unfold Compare422
  filter_upwards [(ae_restrict_iff'₀ ha.1).2 hall] with h hh t ht
  rw [hold]
  exact StrongMarkov.prefix_trans (StrongMarkov.prefix_self_part ⟨ht.1, ht.2.le⟩) hh

end IGBlueprint.Lib.N42_2
