import IGBlueprint.Lib.N29_8PropPairs
import IGBlueprint.Lib.N29_8Closed
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof

/-!
# Node 37.4: the plane twin with further almost sure properties of the plane pair

`exists_twin`: a coupling `J` of the sample in the domain with a field of the plane, whose law is absolutely continuous with respect to
the law of the plane field, such that `J`-almost surely the grounded plane pair is a `Twin` in the window.
`ae_twin_with`: the twin can be chosen with any property which holds almost surely for all pairs of rays of the plane, read in the ground
section. The inputs 27.5, 28.2 and the graphs of the plane are put in.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_2Fin (exists_conditional_sample ratC discSheet)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ} {U V O : Window} {m : ℂ → ℝ}
  {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}

/-- **The coupling with the plane.** -/
theorem exists_twin (h27 : Frozen27_5) (h28 : Frozen28_2) {S : Fin 2 → PlaneField → Ray} {e : Fin 2 → PlaneField → PlaneRay}
    (hpl : Pl p θ S e) (hp : p.good) (hk : p.q < 4)
    (hU : properData U m) (hg : RayFamily (.proper U m) p P (fun _ => 0) θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (hab : Pr V O) (hO : insideCompactly O U) :
    ∃ J : Measure (Ω × PlaneField), IsProbabilityMeasure J ∧ J.map Prod.fst = P ∧ J.map Prod.snd ≪ plaw p ∧
      (∀ q : Ω × PlaneField → Prop, (∀ᵐ z ∂J, q z) → ∀ᵐ x ∂P, ∃ g, q (x, g)) ∧
      ∀ᵐ z ∂J, ∃ M n, PairOk p θ z.2 (fun i => S i z.2) (fun i => e i z.2) n ∧
        Twin p (θ 0) (θ 1) (h z.1) (γ z.1 0) (γ z.1 1) V (e 0 z.2) ((S 0 z.2).companion (S 1 z.2))
          ((S 0 z.2).groundField p z.2) M := by
  obtain ⟨-, hP, hh, hs, -⟩ := hg
  have hUt := hU.2.2.2.1
  have hh' : HasLawOn P h (gffLaw U m) :=
    ⟨hh.1, hh.2.trans (ite_eq_right hUt : (Background.proper U m).law = gffLaw U m)⟩
  obtain ⟨G, hG⟩ := exists_reads hp (planeGraph_of h27 h28 hp hk) hab
  have hσ : p.σ ≠ 0 := fun h0 => by rw [h0, div_zero] at hd; exact absurd (hd.1.trans hd.2) (lt_irrefl _)
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hVO : V ≤ O := subset_closure.trans hab.2.2.2.1.2
  have hne : (points O).Nonempty := ⟨0, hVO hab.1⟩
  have := isProb_plaw hp
  -- the coupling
  have hac : P.map (fun x => pfp p O (h x)) ≪ (plaw p).map (pfp p O) := by
    have h1 := pfp_ac hp hU.1 hU.2.2.2.2 hO hne
    rw [← hh'.2, AEMeasurable.map_map_of_aemeasurable (measurable_pfp hp hne hOU).aemeasurable hh'.1] at h1
    exact h1
  obtain ⟨J, hJ, hJ1, hJ2, hJe, hJx, -⟩ := exists_conditional_sample P (plaw p)
    ((measurable_pfp hp hne hOU).comp_aemeasurable hh'.1) (measurable_pfp hp hne le_top) hac
  refine ⟨J, hJ, hJ1, hJ2, hJx, ?_⟩
  -- the facts on both sides
  have hf1 := proper_facts hp hk hU hs hab hO hG
  rw [← hJ1] at hf1
  have hf2 : ∀ᵐ g ∂plaw p, ∀ i, G (reduceField p.r (restrictField O (moveField ⊤ 0 (θ i * p.σ) g))) =
      (e i g).exitPath V := ae_all_iff.2 fun i => hG.plane hp (hpl.law i)
  have hrule : ∀ᵐ z ∂J, ∀ (N : ℤ) (i : Fin 2) (q : (ℚ × ℚ) × ℚ) (M : ℤ), 0 < (q.2 : ℝ) →
      (0 : ℂ) ∉ Metric.ball (ratC q.1) (q.2 : ℝ) → rb q ≤ U →
        (discSheet 0 (ratC q.1) M).field (rb q) p (shift (h z.1) (-(N * p.r))) =
        (discSheet 0 (ratC q.1) M).field (rb q) p z.2 → ∀ (m n : ℤ) (s t : ℝ),
        (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m).freshAt (Passage.fromRay ⊤ 0 (S i z.2) p (θ i) n) s t →
        (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m).pos s ∈ points (rb q) →
        (discSheet 0 (ratC q.1) M).marked U (γ z.1 i) s m → (discSheet 0 (ratC q.1) M).marked ⊤ (S i z.2) t n →
          LocalRule p.q (fun _ => univ) ((discSheet 0 (ratC q.1) M).field (rb q) p (shift (h z.1) (-(N * p.r))))
            (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m) (Passage.fromRay ⊤ 0 (S i z.2) p (θ i) n) s t := by
    rw [ae_all_iff]; intro N
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro M
    by_cases hc : 0 < (q.2 : ℝ) ∧ (0 : ℂ) ∉ Metric.ball (ratC q.1) (q.2 : ℝ) ∧ rb q ≤ U
    · exact (rule_coupled h27 hp hk hU hh' (hs i) (hpl.sample i) (by field_simp) hJ1 hJ2 q M hc.1 hc.2.1 hc.2.2).mono
        fun _ hz _ _ _ => hz
    · exact ae_of_all _ fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [hJe, ae_of_ae_map measurable_fst.aemeasurable hf1,
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hpl.ok),
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hf2), hrule] with z hz1 hz2 hz3 hz4 hz5
  obtain ⟨n, hok⟩ := hz3
  obtain ⟨N, hN⟩ := fields_rel hp hne (h := h z.1) (g := z.2) hz1
  have hWU : O ≤ U := hOU
  have hV' : insideCompactly V (around U 0) := by
    rw [N25_6Fin.around_zero]; exact ⟨hab.2.2.2.1.1, hab.2.2.2.1.2.trans hOU⟩
  refine ⟨_, n, hok, twin_of (N := N) hok (fun i => (hz2 i).2.1) hWU hVO ?_ (fun i => ?_) fun i T hT he hTV => ?_⟩
  · rw [hN, N29_12Fin.restrict_shift le_top]
  · refine same_of_exit (hz2 i).1 (hz2 i).2.1 hab.1 hV' (hok.nice i) ?_
    rw [← (hz2 i).2.2, ← hz4 i, read_same hOU hN]
  · have hfi : N28_2Fin.Fine (around ⊤ 0) (S i z.2) := by
      rw [hok.ray i, around_top rfl]; exact fine_plane (hok.nice i) _
    have h1 := turns_eq (p := p) (θ := θ i) (θ' := θ i + N * p.r / p.σ) (N := N) (W := O) (T := T)
      (N21_2.seed_r_pos hp) (by field_simp) (hz2 i).2.1 hfi hT
      (by rw [hok.ray i, around_top rfl]; exact alive_plane (hok.fine i) _ T)
      (fun t ht => by rw [hok.ray i, around_top rfl, posAt_plane (hok.fine i)]; exact he t ht)
      (fun t ht => hVO (hTV t ht)) (fun q M hq h0 hqO m' n' s t => hz5 N i q M hq h0 (hqO.trans hOU)
        (field_congr hqO hOU le_top hN) m' n' s t)
    rwa [around_top rfl] at h1


/-- The graphs of the plane, from the proved inputs 27.5 and 28.2. -/
theorem planeGraphs : N29_8Fin.PlaneGraphs := N29_8Plane.plane_graphs_all @N27_5Closed.n27_5 N28_2Proof.n28_2

/-- The pair of rays which is a function of the field is a pair of the plane. -/
theorem pair_of_pl {S : Fin 2 → PlaneField → Ray} {e : Fin 2 → PlaneField → PlaneRay} (hpl : Pl p θ S e) (hp : p.good) :
    conicPair p (plaw p) θ id (fun g i => S i g) :=
  have := isProb_plaw hp
  ⟨planeFits hp, isProb_plaw hp, ⟨aemeasurable_id, Measure.map_id⟩, hpl.sample,
    indep_graph measurable_id (γ := fun g i => S i g) (measurable_pi_iff.2 hpl.meas)⟩

/-- **The twin with a further property `Q` of the plane pair**, read in the ground section: the first ray as a canonical ray, the
second ray and the field with the same turn. `Q` has to hold almost surely for all pairs of rays of the plane. -/
theorem ae_twin_with (hp : p.good) (hk : p.q < 4)
    (hU : properData U m) (hg : RayFamily (.proper U m) p P (fun _ => 0) θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) (hab : Pr V O) (hO : insideCompactly O U) {Q : Ray → Ray → PlaneField → Prop}
    (hQ : ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') (h' : Ω' → PlaneField) (γ' : Ω' → Fin 2 → Ray),
      conicPair p P' θ h' γ' → ∀ᵐ x ∂P', Q (γ' x 0).ground ((γ' x 0).companion (γ' x 1)) ((γ' x 0).groundField p (h' x))) :
    ∀ᵐ x ∂P, ∃ e B g M, Twin p (θ 0) (θ 1) (h x) (γ x 0) (γ x 1) V e B g M ∧ Q e.sequence B g := by
  obtain ⟨S, e, hpl⟩ := exists_plane @N27_5Closed.n27_5 N28_2Proof.n28_2 planeGraphs hp hk hd
  obtain ⟨J, -, -, hJ2, hJx, hJt⟩ := exists_twin @N27_5Closed.n27_5 N28_2Proof.n28_2 hpl hp hk hU hg hd hab hO
  have h1 := ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le (hQ _ _ _ (pair_of_pl hpl hp)))
  refine (hJx (fun z => ∃ e B g M, Twin p (θ 0) (θ 1) (h z.1) (γ z.1 0) (γ z.1 1) V e B g M ∧ Q e.sequence B g) ?_).mono
    fun x ⟨_, hx⟩ => hx
  filter_upwards [h1, hJt] with z h2 ⟨M, n, h3, h4⟩
  refine ⟨_, _, _, M, h4, ?_⟩
  have h5 : (S 0 z.2).ground = (e 0 z.2).sequence := by
    have h6 : S 0 z.2 = ((e 0 z.2).addIndex (n 0)).sequence := h3.ray 0
    rw [h6]; exact N29_7Fin.ground_sequence (h3.nice 0) _
  rw [← h5]; exact h2

end IGBlueprint.Lib.N37_4Fin
