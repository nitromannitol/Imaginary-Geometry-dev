import IGBlueprint.Curves
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N4_5ZQ

/-! Measurability tools for the means of 78.1: the distributions of a family of functions with a jointly measurable
version; local integrability of the sections is a measurable event; compact inclusion in a component of a measurable
family of open sets, in any locally connected space with countably many compact connected neighbourhoods, and on the
sphere. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric LQGMetric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_1MeansMeas

/-! ### The mean -/

theorem measurableSet_locallyIntegrable {θ : Type*} [MeasurableSpace θ] (f : θ × ℂ → ℝ) (hf : Measurable f) :
    MeasurableSet {t | LocallyIntegrable (fun x => f (t, x))} := by
  have e : {t | LocallyIntegrable (fun x => f (t, x))} =
      ⋂ n : ℕ, {t | ∫⁻ x in closedBall (0 : ℂ) n, ‖f (t, x)‖ₑ < ∞} := by
    ext t
    have hs : AEStronglyMeasurable (fun x => f (t, x)) volume :=
      (hf.comp measurable_prodMk_left).aestronglyMeasurable
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h n
      exact (h.integrableOn_isCompact (isCompact_closedBall _ _)).2
    · intro h x
      obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ + 1)
      refine ⟨closedBall 0 n, ?_, hs.restrict, h n⟩
      refine mem_of_superset (ball_mem_nhds x one_pos) fun y hy => ?_
      have h1 : ‖y - x‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hy
      have h2 := norm_le_norm_add_norm_sub' y x
      rw [mem_closedBall, dist_zero_right]
      linarith
  rw [e]
  refine MeasurableSet.iInter fun n => measurableSet_lt ?_ measurable_const
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (closedBall (0 : ℂ) n)) hf.enorm

/-- The distributions of a family of locally integrable functions with a jointly measurable version. -/
theorem measurable_regular {θ : Type*} [MeasurableSpace θ] (f : θ × ℂ → ℝ) (hf : Measurable f) (m : θ → ℂ → ℝ)
    (G : Set θ) (hG : MeasurableSet G) (hae : ∀ t ∈ G, m t =ᵐ[volume] fun x => f (t, x))
    (hli : ∀ t ∈ G, LocallyIntegrable (m t)) (h0 : ∀ t ∉ G, m t = 0) :
    Measurable fun t => regular ⊤ (m t) := by
  classical
  refine measurable_distOn_iff.2 fun φ => ?_
  have e : (fun t => regular ⊤ (m t) φ) = G.indicator fun t => ∫ x, f (t, x) * φ x := by
    funext t
    have hl : LocallyIntegrable (m t) := by
      by_cases ht : t ∈ G
      · exact hli t ht
      · rw [h0 t ht]; exact locallyIntegrable_const 0
    rw [IGBlueprint.Lib.N25_2.regular_apply (hl.locallyIntegrableOn _)]
    by_cases ht : t ∈ G
    · rw [indicator_of_mem ht]
      refine integral_congr_ae ?_
      filter_upwards [hae t ht] with x hx
      rw [hx]
    · rw [indicator_of_notMem ht, h0 t ht]
      simp
  rw [e]
  refine Measurable.indicator ?_ hG
  have h : StronglyMeasurable fun q : θ × ℂ => f q * φ q.2 :=
    (hf.mul (φ.contDiff.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := volume)).measurable

/-! ### Compact sets in a component -/

/-- Compact inclusion in a component, from a countable family of compact connected neighbourhoods. -/
theorem measurable_component_of_family {X ι Ω : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] [Countable ι]
    [MeasurableSpace Ω] (c : ι → Set X) (hcp : ∀ i, IsPreconnected (c i)) (hcc : ∀ i, IsCompact (c i))
    (hc : ∀ (V : Set X) (x : X), IsOpen V → x ∈ V → ∃ i, c i ∈ 𝓝 x ∧ c i ⊆ V) {U : Ω → Set X}
    (ho : ∀ ω, IsOpen (U ω)) (hobs : ∀ K : Set X, IsCompact K → MeasurableSet {ω | K ⊆ U ω}) (a : X) {K : Set X}
    (hK : IsCompact K) : MeasurableSet {ω | K ⊆ connectedComponentIn (U ω) a} := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  set W : Finset ι → Set X := fun s => ⋃ i ∈ s, c i with hW
  have he : {ω | K ⊆ connectedComponentIn (U ω) a} =
      ⋃ s : Finset ι, {ω | K ⊆ W s ∧ a ∈ W s ∧ IsPreconnected (W s) ∧ W s ⊆ U ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    swap
    · rintro ⟨s, h1, h2, h3, h4⟩
      exact h1.trans (h3.subset_connectedComponentIn h2 h4)
    intro h
    have ha : a ∈ U ω := connectedComponentIn_nonempty_iff.1 ⟨y, h hy⟩
    set V := connectedComponentIn (U ω) a with hV
    have hVo : IsOpen V := (ho ω).connectedComponentIn
    have haV : a ∈ V := mem_connectedComponentIn ha
    set good : Finset ι → Prop := fun s => a ∈ W s ∧ W s ⊆ V ∧ IsPreconnected (W s) with hgood
    set T : Set X := {x | ∃ s, good s ∧ x ∈ W s} with hT
    have hWi : ∀ (s : Finset ι) (i : ι), W (insert i s) = c i ∪ W s := fun s i => by
      simp only [hW, Finset.set_biUnion_insert]
    have hadd : ∀ (s : Finset ι), good s → ∀ i, c i ⊆ V → (c i ∩ W s).Nonempty → good (insert i s) := by
      intro s hs i hiV ⟨z, hz1, hz2⟩
      refine ⟨?_, ?_, ?_⟩ <;> rw [hWi]
      · exact Or.inr hs.1
      · exact union_subset hiV hs.2.1
      · exact (hcp i).union z hz1 hz2 hs.2.2
    obtain ⟨i0, hi0, hi0V⟩ := hc V a hVo haV
    have hg0 : good {i0} := by
      have e : W {i0} = c i0 := by simp [hW]
      refine ⟨?_, ?_, ?_⟩ <;> rw [e]
      · exact mem_of_mem_nhds hi0
      · exact hi0V
      · exact hcp i0
    have haT : a ∈ T := ⟨{i0}, hg0, hg0.1⟩
    have key : ∀ x ∈ V, ∃ i, c i ∈ 𝓝 x ∧ c i ⊆ V ∧ ((c i ∩ T).Nonempty → ∃ s, good s ∧ c i ⊆ W s) := by
      intro x hx
      obtain ⟨i, hi, hiV⟩ := hc V x hVo hx
      refine ⟨i, hi, hiV, fun ⟨z, hz1, s, hs, hz2⟩ => ⟨insert i s, hadd s hs i hiV ⟨z, hz1, hz2⟩, ?_⟩⟩
      rw [hWi]
      exact subset_union_left
    have hVT : V ⊆ T := by
      have hsub : V ⊆ interior T ∪ interior Tᶜ := by
        intro x hx
        obtain ⟨i, hi, hiV, h'⟩ := key x hx
        by_cases hm : (c i ∩ T).Nonempty
        · obtain ⟨s, hs, his⟩ := h' hm
          exact Or.inl (mem_interior_iff_mem_nhds.2 (mem_of_superset hi fun z hz => ⟨s, hs, his hz⟩))
        · exact Or.inr (mem_interior_iff_mem_nhds.2 (mem_of_superset hi fun z hz hzT => hm ⟨z, hz, hzT⟩))
      have hpre : IsPreconnected V := isPreconnected_connectedComponentIn
      have haI : a ∈ interior T := by
        rcases hsub haV with h | h
        · exact h
        · exact absurd haT (interior_subset h)
      have := hpre.subset_left_of_subset_union isOpen_interior isOpen_interior
        (Disjoint.mono interior_subset interior_subset disjoint_compl_right) hsub ⟨a, haV, haI⟩
      exact this.trans interior_subset
    have hnb : ∀ x ∈ K, ∃ s, good s ∧ W s ∈ 𝓝 x := by
      intro x hx
      obtain ⟨i, hi, -, h'⟩ := key x (h hx)
      obtain ⟨s, hs, his⟩ := h' ⟨x, mem_of_mem_nhds hi, hVT (h hx)⟩
      exact ⟨s, hs, mem_of_superset hi his⟩
    choose! s hs hsn using hnb
    obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => W (s x)) hsn
    have hb : W (t.biUnion s) = ⋃ x ∈ t, W (s x) := by
      simp only [hW, Finset.set_biUnion_biUnion]
    have hat : ∀ x ∈ t, a ∈ W (s x) := fun x hx => (hs x (htK x hx)).1
    refine ⟨t.biUnion s, ?_, ?_, ?_, ?_⟩ <;> rw [hb]
    · exact ht
    · obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion₂.2 ⟨x, hx, hat x hx⟩
    · have e : (⋃ x ∈ t, W (s x)) = ⋃₀ ((fun x => W (s x)) '' ↑t) := by simp
      rw [e]
      refine isPreconnected_sUnion a _ ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hat x hx
      · rintro _ ⟨x, hx, rfl⟩
        exact (hs x (htK x hx)).2.2
    · exact iUnion₂_subset fun x hx => ((hs x (htK x hx)).2.1).trans (connectedComponentIn_subset _ _)
  rw [he]
  refine MeasurableSet.iUnion fun s => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hobs (W s) ?_)))
  exact s.isCompact_biUnion fun i _ => hcc i

/-- Countably many compact connected neighbourhoods on the sphere: rational balls and complements of balls. -/
def sphCell : (ℚ × ℚ × ℚ) ⊕ ℕ → Set Sph
  | .inl q => pt '' closedBall ((q.1 : ℝ) + (q.2.1 : ℝ) * I : ℂ) (q.2.2 : ℝ)
  | .inr n => (pt '' ball (0 : ℂ) n)ᶜ

theorem isCompact_sphCell : ∀ i, IsCompact (sphCell i)
  | .inl _ => (isCompact_closedBall _ _).image OnePoint.continuous_coe
  | .inr _ => (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl.isCompact

theorem isPreconnected_sphCell : ∀ i, IsPreconnected (sphCell i)
  | .inl _ => (convex_closedBall _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  | .inr n => by
    set S : Set ℂ := (ball (0 : ℂ) n)ᶜ with hS
    have hSp : IsPreconnected S := by
      have e : S = (fun p : ℝ × ℝ => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) '' (Ici (n : ℝ) ×ˢ univ) := by
        ext z
        constructor
        · intro hz
          refine ⟨(‖z‖, arg z), ⟨?_, mem_univ _⟩, norm_mul_exp_arg_mul_I z⟩
          have : ¬ dist z 0 < n := hz
          rw [dist_zero_right] at this
          exact le_of_not_gt this
        · rintro ⟨⟨r, a⟩, ⟨hr, -⟩, rfl⟩ h
          have h0 : (0 : ℝ) ≤ r := (Nat.cast_nonneg n).trans hr
          rw [mem_ball, dist_zero_right, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg h0] at h
          exact absurd h (not_lt.2 hr)
      rw [e]
      exact (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop)
    have hcl : sphCell (.inr n) = insert pole (pt '' S) := by
      ext s
      induction s using OnePoint.rec with
      | infty => exact ⟨fun _ => Or.inl rfl, fun _ ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h⟩
      | coe z =>
        constructor
        · intro h
          exact Or.inr ⟨z, fun hz => h ⟨z, hz, rfl⟩, rfl⟩
        · rintro (h | ⟨w, hw, h⟩) ⟨v, hv, h'⟩
          · exact OnePoint.coe_ne_infty z h
          · rw [OnePoint.coe_injective h] at hw
            exact hw (OnePoint.coe_injective h' ▸ hv)
    rw [hcl]
    refine (hSp.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset ?_ subset_closure)
    refine mem_closure_of_tendsto (b := Bornology.cobounded ℂ) (f := pt) ?_ ?_
    · have h : Tendsto (fun z : ℂ => (z : Sph)) (coclosedCompact ℂ) (𝓝 (OnePoint.infty : Sph)) :=
        OnePoint.tendsto_coe_infty
      rwa [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
    · have : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, (n : ℝ) ≤ ‖z‖ :=
        tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
      refine this.mono fun z hz => ⟨z, fun h => ?_, rfl⟩
      rw [mem_ball, dist_zero_right] at h
      exact absurd h (not_lt.2 hz)

theorem exists_sphCell (V : Set Sph) (x : Sph) (hV : IsOpen V) (hx : x ∈ V) :
    ∃ i, sphCell i ∈ 𝓝 x ∧ sphCell i ⊆ V := by
  induction x using OnePoint.rec with
  | infty =>
    have hK : IsCompact (pt ⁻¹' V)ᶜ := ((OnePoint.isOpen_iff_of_mem hx).1 hV).2
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    refine ⟨.inr n, ?_, fun s hs => ?_⟩
    · have hC : IsClosed (pt '' closedBall (0 : ℂ) n) :=
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
      refine mem_of_superset (hC.isOpen_compl.mem_nhds fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h) ?_
      exact compl_subset_compl.2 (image_mono ball_subset_closedBall)
    · induction s using OnePoint.rec with
      | infty => exact hx
      | coe z =>
        by_contra hz
        exact hs ⟨z, ball_subset_ball hn.le (hR hz), rfl⟩
  | coe z =>
    obtain ⟨q, hq, hqV⟩ := IGBlueprint.Lib.N4_5ZQ.exists_cb (hV.preimage OnePoint.continuous_coe) hx
    refine ⟨.inl q, ?_, ?_⟩
    · have : pt '' IGBlueprint.Lib.N4_5ZQ.cb q ∈ 𝓝 (pt z) := by
        rw [show 𝓝 (pt z) = map pt (𝓝 z) from OnePoint.nhds_coe_eq z]
        exact image_mem_map hq
      exact this
    · exact image_subset_iff.2 hqV

theorem measurable_sphComponent {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Set Sph} (ho : ∀ ω, IsOpen (U ω))
    (hobs : ∀ K : Set Sph, IsCompact K → MeasurableSet {ω | K ⊆ U ω}) (a : Sph) {K : Set Sph} (hK : IsCompact K) :
    MeasurableSet {ω | K ⊆ connectedComponentIn (U ω) a} :=
  measurable_component_of_family sphCell isPreconnected_sphCell isCompact_sphCell exists_sphCell ho hobs a hK

end IGBlueprint.Lib.N78_1MeansMeas
