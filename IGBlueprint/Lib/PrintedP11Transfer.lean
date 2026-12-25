import IGBlueprint.Lib.PrintedP11Compare
import IGBlueprint.Lib.N29_8PropPairs
import IGBlueprint.Lib.N34_3_Center
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N28_2Proof

/-!
# Two lines from the singularity: from the plane to a domain

`singular_transfer`: if every pair of plane lines from the singularity has no crossing and no
winding correction at its contacts (`PlaneFacts`), the same holds for two samples on a background
`b`. In a proper domain the field is coupled in a window with a field of the plane. Both rays are
read from the field, so one plane field serves both of them, and they have the same number of
turns relative to the plane rays (`ae_shadow`). A contact and its past lie in one of countably
many windows. In the plane the rays are functions of the field, hence independent over it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.PrintedP11
open IGBlueprint IGBlueprint.PrintedIV IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_6Fin
  IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_2Fin (exists_conditional_sample ratC discSheet low_alive)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {θ : Fin 2 → ℝ}
  {U V O : Window} {m : ℂ → ℝ} {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}

/-- A pair of plane rays with the facts at the contacts, which agrees with the pair `x` in the
window `V`. -/
def Shadow (p : Seed) (θ : Fin 2 → ℝ) (U V : Window) (x : Fin 2 → Ray) : Prop :=
  ∃ (y : Fin 2 → Ray) (N : ℤ),
    (∀ j, SheetFacts (sheets p (θ 0) (y 0) j) (sheets p (θ 1) (y 1) 0) p.q) ∧
    ∀ i, ∀ T ∈ Alive (around U 0) (x i), (∀ t ≤ T, posAt (around U 0) (x i) t ∈ points V) →
      ∀ j, Cmp (Passage.logLine (around U 0) (x i) p (θ i) j) (sheets p (θ i) (y i) j) (tn N) T

/-- The pair of the plane, read from the field. -/
theorem exists_pair (h27 : Frozen27_5) (h28 : Frozen28_2) (hp : p.good) (hk : p.q < 4)
    (hθ : ∀ n : ℤ, θ 1 - θ 0 ≠ n * (p.r / p.σ)) (hplane : PlaneFacts p) :
    ∃ (S : Fin 2 → PlaneField → Ray) (e : Fin 2 → PlaneField → PlaneRay),
      (∀ i, RaySample (.plane p.r) p (plaw p) 0 (θ i) id (S i)) ∧
      (∀ i, HasLawOn (plaw p)
        (fun g => (e i g, reduceField p.r (moveField ⊤ 0 (θ i * p.σ) g))) (entrance p)) ∧
      ∀ᵐ g ∂plaw p,
        (∀ j, SheetFacts (sheets p (θ 0) (S 0 g) j) (sheets p (θ 1) (S 1 g) 0) p.q) ∧
        ∀ i, Nice (e i g) ∧ N29_7Fin.Fine (e i g) ∧
          ∃ n : ℤ, S i g = ((e i g).addIndex n).sequence := by
  obtain ⟨F, hF⟩ := N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S hSm hSs _ using fun i => exists_sample hp hF 0 (θ i)
  have hP := isProb_plaw hp
  have hg : conicPair p (plaw p) θ id (fun g i => S i g) :=
    ⟨planeFits hp, hP, ⟨aemeasurable_id, Measure.map_id⟩, hSs,
      indep_graph measurable_id (γ := fun g i => S i g) (measurable_pi_iff.2 hSm)⟩
  choose e he hae using N29_7Fin.sample_ray hp hk hg
  refine ⟨S, e, hSs, he, ?_⟩
  filter_upwards [ae_all_iff.2 hae, hplane θ hθ PlaneField (plaw p) id _ hg] with g h1 h2
  exact ⟨h2, fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2.imp fun _ hn => hn.2⟩⟩

/-- **The coupling with the plane in a window.** -/
theorem ae_shadow [IsProbabilityMeasure P] (h27 : Frozen27_5) (h28 : Frozen28_2) (hp : p.good)
    (hk : p.q < 4) (hU : properData U m) (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) p P 0 (θ i) h (fun x => γ x i))
    (hθ : ∀ n : ℤ, θ 1 - θ 0 ≠ n * (p.r / p.σ)) (hplane : PlaneFacts p)
    (hab : Pr V O) (hO : insideCompactly O U) : ∀ᵐ x ∂P, Shadow p θ U V (γ x) := by
  obtain ⟨S, e, hSs, hel, hok⟩ := exists_pair h27 h28 hp hk hθ hplane
  obtain ⟨G, hG⟩ := exists_reads hp (planeGraph_of h27 h28 hp hk) hab
  have hσ : p.σ ≠ 0 := (N29_12Fin.σ_pos hp hk).ne'
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hVO : V ≤ O := subset_closure.trans hab.2.2.2.1.2
  have hne : (points O).Nonempty := ⟨0, hVO hab.1⟩
  have := isProb_plaw hp
  have hac : P.map (fun x => pfp p O (h x)) ≪ (plaw p).map (pfp p O) := by
    have h1 := pfp_ac hp hU.1 hU.2.2.2.2 hO hne
    rw [← hh.2, AEMeasurable.map_map_of_aemeasurable
      (measurable_pfp hp hne hOU).aemeasurable hh.1] at h1
    exact h1
  obtain ⟨J, hJ, hJ1, hJ2, hJe, hJx, -⟩ := exists_conditional_sample P (plaw p)
    ((measurable_pfp hp hne hOU).comp_aemeasurable hh.1) (measurable_pfp hp hne le_top) hac
  refine hJx (fun z => Shadow p θ U V (γ z.1)) ?_ |>.mono fun x ⟨_, hx⟩ => hx
  have hf1 := proper_facts hp hk hU hs hab hO hG
  rw [← hJ1] at hf1
  have hf2 : ∀ᵐ g ∂plaw p, ∀ i,
      G (reduceField p.r (restrictField O (moveField ⊤ 0 (θ i * p.σ) g))) =
        (e i g).exitPath V := ae_all_iff.2 fun i => hG.plane hp (hel i)
  have hrule : ∀ᵐ z ∂J, ∀ (N : ℤ) (i : Fin 2) (q : (ℚ × ℚ) × ℚ) (M : ℤ), 0 < (q.2 : ℝ) →
      (0 : ℂ) ∉ Metric.ball (ratC q.1) (q.2 : ℝ) → rb q ≤ U →
        (discSheet 0 (ratC q.1) M).field (rb q) p (shift (h z.1) (-(N * p.r))) =
        (discSheet 0 (ratC q.1) M).field (rb q) p z.2 → ∀ (m n : ℤ) (s t : ℝ),
        (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m).freshAt
          (Passage.fromRay ⊤ 0 (S i z.2) p (θ i) n) s t →
        (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m).pos s ∈ points (rb q) →
        (discSheet 0 (ratC q.1) M).marked U (γ z.1 i) s m →
        (discSheet 0 (ratC q.1) M).marked ⊤ (S i z.2) t n →
          LocalRule p.q (fun _ => univ)
            ((discSheet 0 (ratC q.1) M).field (rb q) p (shift (h z.1) (-(N * p.r))))
            (Passage.fromRay U 0 (γ z.1 i) p (θ i + N * p.r / p.σ) m)
            (Passage.fromRay ⊤ 0 (S i z.2) p (θ i) n) s t := by
    rw [ae_all_iff]; intro N
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro M
    by_cases hc : 0 < (q.2 : ℝ) ∧ (0 : ℂ) ∉ Metric.ball (ratC q.1) (q.2 : ℝ) ∧ rb q ≤ U
    · exact (rule_coupled h27 hp hk hU hh (hs i) (hSs i) (by field_simp) hJ1 hJ2 q M
        hc.1 hc.2.1 hc.2.2).mono fun _ hz _ _ _ => hz
    · exact ae_of_all _ fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc
  filter_upwards [hJe, ae_of_ae_map measurable_fst.aemeasurable hf1,
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hok),
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hf2), hrule] with z hz1 hz2 hz3 hz4 hz5
  obtain ⟨hfacts, hz3⟩ := hz3
  obtain ⟨N, hN⟩ := fields_rel hp hne (h := h z.1) (g := z.2) hz1
  have hV' : insideCompactly V (around U 0) := by
    rw [around_zero]; exact ⟨hab.2.2.2.1.1, hab.2.2.2.1.2.trans hOU⟩
  refine ⟨fun i => S i z.2, N, hfacts, fun i T hT hTV j => ?_⟩
  obtain ⟨hnice, hfine, n, hray⟩ := hz3 i
  obtain ⟨τ, -, h1, h2, -⟩ : Same (around U 0) V (γ z.1 i) (e i z.2).η := by
    refine same_of_exit (hz2 i).1 (hz2 i).2.1 hab.1 hV' hnice ?_
    rw [← (hz2 i).2.2, ← hz4 i, read_same hOU hN]
  have hlt : T < τ := by
    by_contra hc
    exact h2 (hTV τ (not_lt.1 hc))
  have hfi : N28_2Fin.Fine ⊤ (S i z.2) := by rw [hray]; exact fine_plane hnice _
  have hal : T ∈ Alive ⊤ (S i z.2) := by rw [hray]; exact alive_plane hfine _ T
  have hturn := turns_eq (p := p) (θ := θ i) (θ' := θ i + N * p.r / p.σ) (N := N) (W := O)
    (T := T) (N21_2.seed_r_pos hp) (by field_simp) (hz2 i).2.1
    (by rw [around_top rfl 0]; exact hfi) hT (by rw [around_top rfl 0]; exact hal)
    (fun t ht => by
      rw [hray, around_top rfl 0, posAt_plane hfine]; exact h1 t (ht.trans hlt.le))
    (fun t ht => hVO (hTV t ht.le)) (fun q M hq h0 hqO m' n' s t => hz5 N i q M hq h0
      (hqO.trans hOU) (field_congr hqO hOU le_top hN) m' n' s t)
  rw [around_top rfl 0] at hturn
  exact cmp_of_turns (hz2 i).2.1 hfi hT hal hturn (θ i) j

/-- The transfer to a proper domain. -/
theorem transfer_proper [IsProbabilityMeasure P] (h27 : Frozen27_5) (h28 : Frozen28_2)
    (hp : p.good) (hk : p.q < 4) (hU : properData U m) (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) p P 0 (θ i) h (fun x => γ x i))
    (hθ : ∀ n : ℤ, θ 1 - θ 0 ≠ n * (p.r / p.σ)) (hplane : PlaneFacts p) :
    ∀ᵐ x ∂P, ∀ j : ℤ, SheetFacts (Passage.logLine (around U 0) (γ x 0) p (θ 0) j)
      (Passage.logLine (around U 0) (γ x 1) p (θ 1) 0) p.q := by
  have hsh : ∀ᵐ x ∂P, ∀ a b : Finset (ℕ × ℕ), Pr (cw a) (cw b) → insideCompactly (cw b) U →
      Shadow p θ U (cw a) (γ x) := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hc : Pr (cw a) (cw b) ∧ insideCompactly (cw b) U
    · exact (ae_shadow h27 h28 hp hk hU hh hs hθ hplane hc.1 hc.2).mono fun _ hx _ _ => hx
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hc
  have hrg : ∀ᵐ x ∂P, ∀ i, N25_1Fin.Rg p (around U 0) (γ x i) ∧
      N28_2Fin.Fine (around U 0) (γ x i) := by
    rw [ae_all_iff]; intro i
    have hV := N30_2Around.properData_around (z := 0) (θ i * p.σ) hU.1 hU.2.2.2.1 hU.2.1
      hU.2.2.2.2 hU.2.2.1
    filter_upwards [N25_1Fin.rg_proper (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hV)
        (maximal_of hU.2.2.2.1 (hs i)),
      N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hk (properFits hU) (hs i)]
      with x h1 h2 using ⟨h1, h2⟩
  filter_upwards [hsh, hrg] with x h1 h2 j s hs t ht hst
  have h0 : points (around U 0) = points U := by rw [around_zero]
  have hex := (h2 0).1.ex
  rw [around_zero] at hex
  -- a later time at which the ray is alive
  have later : ∀ i, ∀ v ∈ Alive (around U 0) (γ x i), ∃ T ∈ Alive (around U 0) (γ x i), v < T :=
    fun i v hv => by
      have h3 : ∀ᶠ T in 𝓝[>] v, T ∈ Alive (around U 0) (γ x i) :=
        nhdsWithin_le_nhds (((h2 i).2.logArc 0).op.mem_nhds hv)
      obtain ⟨T, hT, hvT⟩ := (h3.and self_mem_nhdsWithin).exists
      exact ⟨T, hT, hvT⟩
  obtain ⟨T, hT, hsT⟩ := later 0 s hs
  obtain ⟨T', hT', htT⟩ := later 1 t ht
  obtain ⟨K, hK, hKc, hKm⟩ := past_compact (θ := θ 0) (h2 0).1 (h2 0).2 T hT
  obtain ⟨K', hK', hKc', hKm'⟩ := past_compact (θ := θ 1) (h2 1).1 (h2 1).2 T' hT'
  obtain ⟨a, b, hab, hb, hKa⟩ := exists_window hex (hKc.union hKc')
    ((union_subset hK hK').trans h0.subset)
  obtain ⟨y, N, hF, hC⟩ := h1 a b hab hb
  refine facts_at (hC 0 T hT (fun u hu => ?_) j) (hC 1 T' hT' (fun u hu => ?_) 0) hsT htT rfl rfl
    (hF j) hst
  · rw [← exp_line (p := p) (θ := θ 0) (j := 0) (h2 0).2 (low_alive hT hu)]
    exact hKa (Or.inl (hKm u hu))
  · rw [← exp_line (p := p) (θ := θ 1) (j := 0) (h2 1).2 (low_alive hT' hu)]
    exact hKa (Or.inr (hKm' u hu))

/-- In the plane two samples over one field are a conic pair. -/
theorem conic_of_samples [IsProbabilityMeasure P] (h27 : Frozen27_5) (h28 : Frozen28_2)
    (hp : p.good) (hk : p.q < 4) {h : Ω → PlaneField} (hh : HasLawOn P h (plaw p))
    (hs : ∀ i, RaySample (.plane p.r) p P 0 (θ i) h (fun x => γ x i)) :
    conicPair p P θ h γ := by
  obtain ⟨F, hF⟩ := N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S hSm _ hSe using fun i => exists_sample hp hF 0 (θ i)
  refine ⟨planeFits hp, inferInstance, hh, hs, ?_⟩
  refine N34_3.independentOver_of_ae_comp hh.1 (G := fun g i => S i g)
    (measurable_pi_iff.2 hSm) ?_
  filter_upwards [ae_all_iff.2 fun i => sample_eq hF (hSe i) hh (hs i)] with x hx
  exact funext hx

end IGBlueprint.Lib.PrintedP11

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [MeasurableSpace Ω]

/-- (a) The facts at a contact pass to samples on `b.U`. -/
theorem singular_transfer (b : Background) (p : Seed) (hp : p.good) (hk : p.q < 4)
    (hb : b.fits p) (h₀ : 0 ∈ points b.U) (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray) (hl : HasLawOn P h b.law)
    (hr : ∀ i, RaySample b p P 0 (θ i) h (fun x => γ x i))
    (hθ : ∀ n : ℤ, θ 1 - θ 0 ≠ n * (p.r / p.σ)) (hplane : PlaneFacts p) :
    ∀ᵐ x ∂P, ∀ m : ℤ,
      SheetFacts (Passage.logLine (around b.U 0) (γ x 0) p (θ 0) m)
        (Passage.logLine (around b.U 0) (γ x 1) p (θ 1) 0) p.q := by
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · exact PrintedP11.transfer_proper @N27_5Closed.n27_5 @N28_2Proof.n28_2 hp hk
      ⟨h1, h3, h₀, hU, h2⟩ ⟨hl.1, hl.2.trans (ite_eq_right hU)⟩ hr hθ hplane
  · have h4 := hplane θ hθ Ω P h γ
      (PrintedP11.conic_of_samples @N27_5Closed.n27_5 @N28_2Proof.n28_2 hp hk hl hr)
    have h5 : around (Background.plane p.r).U 0 = ⊤ := N25_1Fin.around_top rfl 0
    rw [h5]
    exact h4

end IGBlueprint.PrintedIV
