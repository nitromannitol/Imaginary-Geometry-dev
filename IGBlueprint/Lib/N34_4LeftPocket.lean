import IGBlueprint.S29Cones
import IGBlueprint.Lib.N34_4PocketNoise
import IGBlueprint.Lib.N27_4PosCutActual
import IGBlueprint.Lib.N6_6PocketSpec
import IGBlueprint.Lib.N6_3FinishMiss
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N4_5I

/-! Node 34.4: the chord read in a based and scaled lens of the first ray is simple and has a pocket
on each side, almost surely for its law (`left_pocket_ae` of the sub-root of `mark_pocket`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (fp rayA rayB fieldS)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A simple half chord which misses a point of the side `s` of the boundary has a pocket on that
side. -/
theorem side_pocket_of_missed {c : Curve} (hs : c.Simple) (hc : halfChord c) (s : Side) {x : ℝ}
    (hxs : x ∈ s.ray) (hx : realPt x ∉ c.trace) : ∃ p : Pocket, p.ofChord c ∧ p.side = s := by
  obtain ⟨p, hp⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 hx
  refine ⟨p, hp.1, ?_⟩
  have hmem : realPt x ∈ p.side.physicalRay := hp.1.2.2.2.2.2.1 hp.2.1
  obtain ⟨y, hy, hyx⟩ := hmem
  have hxy : y = x := by exact_mod_cast OnePoint.coe_injective hyx
  rw [hxy] at hy
  cases h : p.side <;> cases s <;> simp_all [Side.sign, Side.ray]
  all_goals linarith

/-- A chord without a real interval on the side `s` misses a rational point of that side. -/
theorem rat_missed_of_noRealInterval {c : Curve} {s : Side} (h : noRealInterval c s) :
    ∃ q : ℚ, (q : ℝ) ∈ s.ray ∧ realPt q ∉ c.trace := by
  by_contra hcon
  push Not at hcon
  have ho : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hcl : IsClosed c.realTrace := (N9_8.isClosed_trace c).preimage hr
  have hsub : s.ray ⊆ c.realTrace := by
    intro x hx
    have h1 : x ∈ closure (s.ray ∩ range ((↑) : ℚ → ℝ)) :=
      (show Dense (range ((↑) : ℚ → ℝ)) from Rat.denseRange_cast).open_subset_closure_inter ho hx
    refine closure_minimal ?_ hcl h1
    rintro _ ⟨hxr, q, rfl⟩
    exact hcon q hxr
  have h2 : s.ray ⊆ interior (c.realTrace ∩ s.ray) :=
    interior_maximal (subset_inter hsub Subset.rfl) ho
  rw [h] at h2
  refine h2 (show s.sign ∈ s.ray from ?_)
  show 0 < s.sign * s.sign
  cases s <;> norm_num [Side.sign]

local instance : BorelSpace Sph := ⟨rfl⟩

private theorem measurableSet_halfChord_curve : MeasurableSet {c : Curve | halfChord c} := by
  have h0 : MeasurableSet {c : Curve | c.run 0 = pt 0} :=
    N1_1.measurable_run 0 (measurableSet_singleton _)
  have h1 : MeasurableSet {c : Curve | c.run 1 = pole} :=
    N1_1.measurable_run 1 (measurableSet_singleton _)
  have hT := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  exact h0.inter (h1.inter hT)

/-- **The chord in the lens of the first ray is simple and has a pocket on the side `s`**, almost
surely for its law. -/
theorem chord_pocket_ae (k : ℝ) (P : Measure Ω) (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    [IsProbabilityMeasure P] (hk : flowing k)
    (hc : conicPair (fp k) P ![π/2,3*π/2] H γ)
    (h29_8 : type_of% @IGBlueprint.n29_8)
    (l : Ray → Lens)
    (hl : ∀ᵐ a ∂P.map (rayA γ), (l a).based (fp k) (π/2) a ∧ (l a).scaled)
    (Φ : Ray × Ray × PlaneField → Curve × HField) (hΦ : Read P k l γ H Φ) (s : Side) :
    ∀ᵐ c ∂P.map (chordP k γ H Φ),
      c.Simple ∧ halfChord c ∧ ∃ p : Pocket, p.ofChord c ∧ p.side = s := by
  have hk0 : 0 < k := hk.1
  have hk4 : k < 4 := hk.2
  obtain ⟨hchi, hper⟩ := flow_params k hk0 hk4
  have h2m : (-2 : ℝ) < -(k/2) := by linarith
  set θ : Fin 2 → ℝ := ![π/2, 3*π/2] with hθ
  have hθ0 : θ 0 = π/2 := rfl
  have hθ1 : θ 1 = 3*π/2 := rfl
  have h8 : Conditional P (rayA γ) (fun x => (rayB γ x, fieldS k γ H x))
      (LensGraphs (fp k) (θ 0) (θ 1)) := by
    refine ((h29_8 k 0 0 P θ γ hk (by linarith) (by rw [hθ0]; positivity)
      (by rw [hθ0, hθ1]; linarith [Real.pi_pos]) ?_).1 H hc).2
    rw [hθ1, hper, lt_div_iff₀ hchi]
    nlinarith [mul_pos Real.pi_pos hchi]
  obtain ⟨K, hG, hK⟩ := h8
  have htri : AEMeasurable (triple k γ H) P := hG.1.prodMk hG.2.1
  haveI : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  haveI : Nonempty (Ray × PlaneField) :=
    ⟨(rayB γ (Classical.arbitrary Ω), fieldS k γ H (Classical.arbitrary Ω))⟩
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hG
  set G : Set Curve :=
    {c | c.Simple ∧ halfChord c ∧ ∃ q : ℚ, (q : ℝ) ∈ s.ray ∧ realPt q ∉ c.trace} with hGdef
  have hGm : MeasurableSet G := by
    have e : G = {c : Curve | c.Simple} ∩ ({c | halfChord c} ∩
        ⋃ q : ℚ, ⋃ _ : (q : ℝ) ∈ s.ray, {c : Curve | realPt q ∈ c.trace}ᶜ) := by
      ext c
      simp [hGdef]
    rw [e]
    exact N4_5I.measurableSet_simple.inter (measurableSet_halfChord_curve.inter
      (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
        (N15_3.measurableSet_mem_trace' _).compl))
  have hsub : ∀ c ∈ G, c.Simple ∧ halfChord c ∧ ∃ p : Pocket, p.ofChord c ∧ p.side = s := by
    rintro c ⟨h1, h2, q, hq, hn⟩
    exact ⟨h1, h2, side_pocket_of_missed h1 h2 s hq hn⟩
  have hchord : ∀ᵐ c ∂chordal k (Word.adjacent (-(k/2)) (-(k/2))), c ∈ G := by
    filter_upwards [N27_4.ae_noRealInterval_chordal hk
      (N6_3FinishMiss.legal_adjacent h2m h2m) s] with c hc'
    exact ⟨hc'.1, hc'.2.1, rat_missed_of_noRealInterval hc'.2.2⟩
  have hword : coneWord (fp k) ((θ 1 - θ 0) * (fp k).σ) = Word.adjacent (-(k/2)) (-(k/2)) := by
    have hdθ : (θ 1 - θ 0) * (fp k).σ = π * chi k := by
      rw [hθ0, hθ1, show (fp k).σ = chi k from rfl]; ring
    have hlam : π * chi k / lam k = 2 - k/2 := by
      obtain ⟨t, ht, htk⟩ : ∃ t : ℝ, 0 < t ∧ Real.sqrt k = t := ⟨_, Real.sqrt_pos.2 hk0, rfl⟩
      have hk2 : k = t^2 := by rw [← htk, Real.sq_sqrt hk0.le]
      have hl' : lam k = π / t := by
        show π / Real.sqrt k = π / t
        rw [htk]
      have hc' : chi k = 2/t - t/2 := by
        show 2 / Real.sqrt k - Real.sqrt k / 2 = 2/t - t/2
        rw [htk]
      have hπ := Real.pi_ne_zero
      have e : π * (2/t - t/2) / (π/t) = 2 - t^2/2 := by field_simp <;> ring
      rw [hl', hc', e, hk2]
    have hr2 : ((fp k).r - π * chi k) / lam k = 2 - k/2 := by
      rw [show (fp k).r = 2*π*chi k from hper, ← hlam]; congr 1; ring
    rw [hdθ]
    unfold coneWord
    rw [show (fp k).q = k from rfl, hr2, hlam]
    congr 1 <;> ring
  have hword' : (Word.adjacent (-(k/2)) (-(k/2))).ordered :=
    (N5_2.ready_of_legal (N6_3FinishMiss.legal_adjacent h2m h2m)).1
  have hlawK : ∀ᵐ a ∂P.map (rayA γ), ∀ᵐ y ∂κ a, (l a).transit (fp k) (θ 1) y.1 ∈ G := by
    filter_upwards [hl, hK, hκK] with a hla hgraph hker
    have hlaw := hgraph.1 (l a) hla
    rw [hword] at hlaw
    have hfst : (K a).map (fun y => (l a).transit (fp k) (θ 1) y.1) =
        chordal k (Word.adjacent (-(k/2)) (-(k/2))) := by
      have h1 := AEMeasurable.map_map_of_aemeasurable (measurable_fst.aemeasurable) hlaw.1
      rw [hlaw.2, show (fp k).q = k from rfl, N15_6.paired_fst hk0 hword'] at h1
      exact h1.symm
    have hc' := hchord
    rw [← hfst] at hc'
    rw [hker]
    exact ae_of_ae_map (measurable_fst.comp_aemeasurable hlaw.1) hc'
  have hread : ∀ᵐ t ∂(P.map (rayA γ)) ⊗ₘ κ, Φ t = lensRead k l t := by
    rw [← hpair]
    exact hΦ.2
  have h1 := Measure.ae_ae_of_ae_compProd hread
  set E : Set (Ray × (Ray × PlaneField)) := {t | (Φ t).1 ∈ G} with hEdef
  have hE : MeasurableSet E := (measurable_fst.comp hΦ.1) hGm
  have hEae : ∀ᵐ t ∂(P.map (rayA γ)) ⊗ₘ κ, t ∈ E := by
    refine (Measure.ae_compProd_iff hE).2 ?_
    filter_upwards [h1, hlawK] with a h1a h2a
    filter_upwards [h1a, h2a] with y e hy
    show (Φ (a, y)).1 ∈ G
    rw [e]
    exact hy
  rw [← hpair] at hEae
  have h3 : ∀ᵐ x ∂P, triple k γ H x ∈ E := ae_of_ae_map htri hEae
  have h4 : AEMeasurable (chordP k γ H Φ) P := (measurable_fst.comp hΦ.1).comp_aemeasurable htri
  have h5 : ∀ᵐ c ∂P.map (chordP k γ H Φ), c ∈ G := (ae_map_iff h4 hGm).2 h3
  exact h5.mono hsub

end IGBlueprint.Lib.N34_4
