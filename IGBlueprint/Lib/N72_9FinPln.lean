import IGBlueprint.Lib.N29_8PropCoup
import IGBlueprint.Lib.N40_4FinOrd

/-!
# Node 72.9: finitely many rays of a proper domain against one field of the plane

`ae_common`: a finite family of rays from `0` in a proper domain, with one field. Almost surely there are one field `g` of the plane, with
every given almost sure property, and ONE integer `N` so that near the start the logarithm of each ray is the line `wl p (θ i) g` of the plane,
`N` sheets up. This is the first part of the proof of `N29_8Prop.ae_twin`, for more than two angles.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Pln
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_2Fin (exists_conditional_sample ratC discSheet)
open IGBlueprint.Lib.N40_3Fin (wl exists_wall)
open IGBlueprint.Lib.N40_4Fin (wl_eq)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {n : ℕ} {θ : Fin n → ℝ} {U : Window} {m : ℂ → ℝ}
  {h : Ω → Fld U} {γ : Ω → Fin n → Ray}

/-- A property of the representatives is a property of the plane field. -/
theorem to_plaw (hp : p.good) {Q : PlaneField → Prop} (h : ∀ᵐ y ∂wpField p.r, Q y.rep) : ∀ᵐ g ∂plaw p, Q g := by
  have hr := N21_2.seed_r_pos hp
  have hm := N21_2.measurable_rep hr
  have e : plaw p = (wpField p.r).map ModField.rep := N28_3.plane_background_law hp
  have h1 : (plaw p).map (reduceField p.r) = wpField p.r := by
    rw [e, Measure.map_map (N21_2.measurable_reduce _) hm]
    have : (reduceField p.r ∘ ModField.rep : WPField p.r → WPField p.r) = id := funext fun x => N21_2.reduce_rep hr x
    rw [this, Measure.map_id]
  have h2 : ∀ᵐ g ∂plaw p, N21_2.canon p.r g = g := by
    rw [e]
    refine (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (N21_2.measurable_canon _) measurable_id)).2 (ae_of_all _ fun x => ?_)
    show N21_2.canon p.r x.rep = x.rep
    rw [← N21_2.rep_reduce hr, N21_2.reduce_rep hr]
  rw [← h1] at h
  filter_upwards [h2, ae_of_ae_map (N21_2.measurable_reduce _).aemeasurable h] with g h3 h4
  rwa [N21_2.rep_reduce hr, h3] at h4

/-- **One ray of the plane with all its properties.** -/
theorem exists_one (hp : p.good) (hk : p.q < 4) (φ : ℝ) (hf : ∀ᵐ y ∂wpField p.r, N29_7Fin.Fine (originRay p φ y.rep)) :
    ∃ (S : PlaneField → Ray) (e : PlaneField → PlaneRay), RaySample (.plane p.r) p (plaw p) 0 φ id S ∧
      HasLawOn (plaw p) (fun g => (e g, reduceField p.r (moveField ⊤ 0 (φ * p.σ) g))) (entrance p) ∧
      ∀ᵐ g ∂plaw p, Nice (e g) ∧ N29_7Fin.Fine (e g) ∧ (∃ j : ℤ, S g = ((e g).addIndex j).sequence) ∧
        ∀ t, Ray.logPath ⊤ (S g) t = wl p φ g t := by
  obtain ⟨S, hS, hSo⟩ := exists_wall hp hk φ
  have hP := isProb_plaw hp
  have hg : conicPair p (plaw p) (fun _ => φ) id (fun g _ => S g) :=
    ⟨planeFits hp, hP, ⟨aemeasurable_id, Measure.map_id⟩, fun _ => hS.sample,
      indep_graph measurable_id (γ := fun g _ => S g) (measurable_pi_iff.2 fun _ => hS.meas)⟩
  obtain ⟨e, he, hae⟩ := N29_7Fin.sample_ray hp hk hg 0
  refine ⟨S, e, hS.sample, he, ?_⟩
  filter_upwards [hae, to_plaw hp (Q := fun g => S g = (originRay p φ g).sequence ∧ N29_7Fin.Fine (originRay p φ g)) (hSo.and hf)] with g ⟨h1, h2, j, _, h3⟩ ⟨h4, h5⟩
  refine ⟨h1, h2, ⟨j, h3⟩, fun t => ?_⟩
  rw [h4, wl_eq h5]
  have h6 := N29_1.logPath_sequence h5.log.toTipProps 0 t
  rw [N26_1Fin.addIndex_zero] at h6
  exact h6.trans (congrFun (N29_7Fin.deck_zero_fun (v := (originRay p φ g).tipLog)) t)

/-- A line of the plane misses each fixed point. -/
theorem ae_miss (hp : p.good) (hk : p.q < 4) (φ : ℝ) (hf : ∀ᵐ y ∂wpField p.r, N29_7Fin.Fine (originRay p φ y.rep)) {v : ℂ} (hv : v ≠ 0) :
    ∀ᵐ g ∂plaw p, ∀ t, Complex.exp (wl p φ g t) ≠ v := by
  obtain ⟨S, e, -, he, h⟩ := exists_one hp hk φ hf
  have h1 := N28_4Fin.Rk.ae_entrance_fst hp (ae_notMem_range hp hk hv)
  rw [← he.2] at h1
  filter_upwards [h, ae_of_ae_map he.1 h1] with g ⟨h1', h2, ⟨j, h3⟩, h4⟩ h5 t h6
  refine h5 ⟨t, ?_⟩
  have h7 := fine_plane h1' j
  have h8 := alive_plane h2 j t
  rw [← h6, ← h4 t, h3, h7.walks.exp_logPath h8 (h7.ne_zero h8), posAt_plane h2]

/-- **Finitely many rays from `0` against one field of the plane.** -/
theorem ae_common (hp : p.good) (hk : p.q < 4) (hf : ∀ i, ∀ᵐ y ∂wpField p.r, N29_7Fin.Fine (originRay p (θ i) y.rep))
    (hU : properData U m) [IsProbabilityMeasure P] (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) p P 0 (θ i) h (fun x => γ x i)) (hσ : p.σ ≠ 0)
    {Q : PlaneField → Prop} (hQ : ∀ᵐ g ∂plaw p, Q g) :
    ∀ᵐ x ∂P, ∃ g N, Q g ∧ ∀ i, N28_2Fin.Fine (around U 0) (γ x i) ∧ ∃ T ∈ Alive (around U 0) (γ x i), ∀ t ≤ T,
      Ray.logPath (around U 0) (γ x i) t = deck N (wl p (θ i) g t) := by
  have h27 : Frozen27_5 := N29_12Fin.frozen27_5
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  choose S e hSs he hok using fun i => exists_one hp hk (θ i) (hf i)
  have hex : Exhausts U (exhauster U) := (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU).ex
  obtain ⟨a, b, hab, hO, -⟩ := exists_window hex isCompact_singleton (singleton_subset_iff.2 hU.2.2.1)
  set V := cw a with hV
  set O := cw b with hOd
  obtain ⟨G, hG⟩ := exists_reads hp (planeGraph_of h27 h28 hp hk) hab
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hVO : V ≤ O := subset_closure.trans hab.2.2.2.1.2
  have hne : (points O).Nonempty := ⟨0, hVO hab.1⟩
  have := isProb_plaw hp
  have hac : P.map (fun x => pfp p O (h x)) ≪ (plaw p).map (pfp p O) := by
    have h1 := pfp_ac hp hU.1 hU.2.2.2.2 hO hne
    rw [← hh.2, AEMeasurable.map_map_of_aemeasurable (measurable_pfp hp hne hOU).aemeasurable hh.1] at h1
    exact h1
  obtain ⟨J, hJ, hJ1, hJ2, hJe, hJx, -⟩ := exists_conditional_sample P (plaw p)
    ((measurable_pfp hp hne hOU).comp_aemeasurable hh.1) (measurable_pfp hp hne le_top) hac
  refine hJx (fun z => ∃ g N, Q g ∧ ∀ i, N28_2Fin.Fine (around U 0) (γ z.1 i) ∧ ∃ T ∈ Alive (around U 0) (γ z.1 i), ∀ t ≤ T,
      Ray.logPath (around U 0) (γ z.1 i) t = deck N (wl p (θ i) g t)) ?_ |>.mono fun x ⟨_, hx⟩ => hx
  -- the facts on both sides
  have hf1 : ∀ᵐ x ∂P, ∀ i, Rg p (around U 0) (γ x i) ∧ N28_2Fin.Fine (around U 0) (γ x i) ∧
      G (reduceField p.r (restrictField O (moveField (around U 0) 0 (θ i * p.σ) (h x)))) =
        (Ray.stop (around U 0) V (γ x i)).exitPath V := ae_all_iff.2 fun i =>
    (proper_facts (θ := fun _ => θ i) (γ := fun x _ => γ x i) hp hk hU (fun _ => hs i) hab hO hG).mono fun _ hx => hx 0
  rw [← hJ1] at hf1
  have hf2 : ∀ᵐ g ∂plaw p, ∀ i, G (reduceField p.r (restrictField O (moveField ⊤ 0 (θ i * p.σ) g))) =
      (e i g).exitPath V := ae_all_iff.2 fun i => hG.plane hp (he i)
  have hrule : ∀ᵐ z ∂J, ∀ (N : ℤ) (i : Fin n) (q : (ℚ × ℚ) × ℚ) (M : ℤ), 0 < (q.2 : ℝ) →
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
    · exact (rule_coupled h27 hp hk hU hh (hs i) (hSs i) (by field_simp) hJ1 hJ2 q M hc.1 hc.2.1 hc.2.2).mono
        fun _ hz _ _ _ => hz
    · exact ae_of_all _ fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [hJe, ae_of_ae_map measurable_fst.aemeasurable hf1,
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le (ae_all_iff.2 hok)),
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hf2),
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hQ), hrule] with z hz1 hz2 hz3 hz4 hzQ hz5
  obtain ⟨N, hN⟩ := fields_rel hp hne (h := h z.1) (g := z.2) hz1
  have hV' : insideCompactly V (around U 0) := by
    rw [N25_6Fin.around_zero]; exact ⟨hab.2.2.2.1.1, hab.2.2.2.1.2.trans hOU⟩
  refine ⟨z.2, N, hzQ, fun i => ⟨(hz2 i).2.1, ?_⟩⟩
  obtain ⟨hni, hfi, ⟨j, hj⟩, hlog⟩ := hz3 i
  obtain ⟨T, hT, h1, -, h3⟩ : Same (around U 0) V (γ z.1 i) (e i z.2).η := by
    refine same_of_exit (hz2 i).1 (hz2 i).2.1 hab.1 hV' hni ?_
    rw [← (hz2 i).2.2, ← hz4 i, read_same hOU hN]
  refine ⟨T, hT, fun t ht => ?_⟩
  have h5 := turns_eq (p := p) (θ := θ i) (θ' := θ i + N * p.r / p.σ) (N := N) (W := O) (T := T)
      (δ := S i z.2) (V' := ⊤) (N21_2.seed_r_pos hp) (by field_simp) (hz2 i).2.1
      (by rw [hj, around_top rfl]; exact fine_plane hni _) hT
      (by rw [hj, around_top rfl]; exact alive_plane hfi _ T)
      (fun t ht => by rw [hj, around_top rfl, posAt_plane hfi]; exact h1 t ht)
      (fun t ht => hVO (h3 t ht)) (fun q M hq h0 hqO m' n' s t => hz5 N i q M hq h0 (hqO.trans hOU)
        (field_congr hqO hOU le_top hN) m' n' s t) t ht
  rw [h5, around_top rfl, hlog]

end IGBlueprint.Lib.N72_9Fin.Pln
