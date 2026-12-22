import IGBlueprint.Lib.N38_1FinDefs

/-!
# Node 38.1: the counts of visits

`vis_of_approx`: the counts pass to limits, so `{(c, z) | Vis c δ k z}` is closed (`isClosed_vis`) and the sets of curves
used in the refinement are measurable (`measurable_good`). `vis_join`: the visits of a joined path. `vis_map`: the visits
in a chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N38_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable
attribute [-instance] curveTopology
attribute [local irreducible] sdist

variable {δ : ℝ} {k : ℕ} {z : Sph} {c : Curve}

theorem eq_of_sdist {x y : Sph} (h : sdist x y ≤ 0) : x = y :=
  dist_le_zero.1 ((dist_le_sdist x y).trans h)

theorem sdist_pos {x y : Sph} (h : x ≠ y) : 0 < sdist x y := by
  by_contra hn; exact h (eq_of_sdist (not_lt.1 hn))

/-- The counts pass to limits. -/
theorem vis_of_approx {f : ℕ → RawCurve} {g : RawCurve} {e : ℕ → unitInterval ≃o unitInterval} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hfg : ∀ n u, sdist (f n u) (g (e n u)) ≤ r n) {ζ : ℕ → Sph}
    (hζ : Tendsto ζ atTop (𝓝 z)) (h : ∀ n, vis (f n) δ k (ζ n)) : vis g δ k z := by
  choose t h1 h2 h3 using h
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_univ : IsCompact (univ : Set (ℕ → unitInterval))).tendsto_subseq
    (x := fun n j => e n (t n j)) (fun _ => mem_univ _)
  have hco : ∀ j, Tendsto (fun n => e (φ n) (t (φ n) j)) atTop (𝓝 (a j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp ha
  have hg : ∀ j, Tendsto (fun n => g (e (φ n) (t (φ n) j))) atTop (𝓝 (g (a j))) :=
    fun j => (g.continuous.tendsto (a j)).comp (hco j)
  have hr' := hr.comp hφ.tendsto_atTop
  have hζ' := hζ.comp hφ.tendsto_atTop
  refine ⟨a, fun i j hij => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact le_of_tendsto_of_tendsto' (hco i) (hco j) fun n => (e (φ n)).monotone (h1 (φ n) hij)
  · refine (eq_of_sdist ?_).symm
    refine le_of_tendsto_of_tendsto' (N17_2Moves.tendsto_sdist hζ' (hg (2 * i))) hr' fun n => ?_
    have h4 := hfg (φ n) (t (φ n) (2 * i))
    rw [h2 _ i hi] at h4
    exact h4
  · have h5 : Tendsto (fun n => sdist (ζ (φ n)) (g (e (φ n) (t (φ n) (2 * i + 1)))) + r (φ n)) atTop
        (𝓝 (sdist z (g (a (2 * i + 1))) + 0)) := (N17_2Moves.tendsto_sdist hζ' (hg _)).add hr'
    rw [add_zero] at h5
    refine ge_of_tendsto' h5 fun n => ?_
    have h4 := hfg (φ n) (t (φ n) (2 * i + 1))
    have h6 := h3 (φ n) i hi
    have h7 := sdist_triangle (ζ (φ n)) (g (e (φ n) (t (φ n) (2 * i + 1)))) (f (φ n) (t (φ n) (2 * i + 1)))
    rw [sdist_comm (g _)] at h7
    linarith

theorem vis_of_cost {f g : RawCurve} (h : matchCost f g = 0) (hf : vis f δ k z) : vis g δ k z := by
  have hk : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, mc f g e < 1 / ((n : ℝ) + 1) :=
    fun n => exists_mc_lt (by rw [h]; positivity)
  choose e he using hk
  exact vis_of_approx (f := fun _ => f) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n u => (le_mc f g (e n) u).trans (he n).le) tendsto_const_nhds fun _ => hf

/-- The counts may be read on any representative. -/
theorem vis_ofRaw (p : RawCurve) : Vis (Curve.ofRaw p) δ k z ↔ vis p δ k z := by
  have h : matchCost (Curve.ofRaw p).rep p = 0 := by
    rw [← dist_ofRaw, N17_2Chart.ofRaw_rep, dist_self]
  exact ⟨vis_of_cost h, vis_of_cost (by rw [matchCost_comm]; exact h)⟩

theorem isClosed_vis (δ : ℝ) (k : ℕ) : IsClosed {x : Curve × Sph | Vis x.1 δ k x.2} := by
  refine IsSeqClosed.isClosed fun c a hc hca => ?_
  have h1 := (continuous_fst.tendsto a).comp hca
  have h2 := (continuous_snd.tendsto a).comp hca
  have hd : Tendsto (fun n => dist (c n).1 a.1) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 h1
  have hk : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval,
      mc (c n).1.rep a.1.rep e < dist (c n).1 a.1 + 1 / ((n : ℝ) + 1) := fun n => exists_mc_lt (by
    rw [← dist_ofRaw, N17_2Chart.ofRaw_rep, N17_2Chart.ofRaw_rep]
    exact lt_add_of_pos_right _ (by positivity))
  choose e he using hk
  have hr : Tendsto (fun n : ℕ => dist (c n).1 a.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
  exact vis_of_approx hr (fun n u => (le_mc _ _ (e n) u).trans (he n).le) h2 hc

/-! ### Measurable sets of curves -/

theorem isClosed_ex {X : Type} [TopologicalSpace X] {S : Set (X × Sph)} (hS : IsClosed S) :
    IsClosed {c | ∃ z, (c, z) ∈ S} := by
  have h := isClosedMap_fst_of_compactSpace _ hS
  convert h using 1
  ext c
  constructor
  · rintro ⟨z, hz⟩; exact ⟨_, hz, rfl⟩
  · rintro ⟨⟨c', z⟩, hz, rfl⟩; exact ⟨z, hz⟩

/-- Finiteness of the fibres of a closed set is measurable. -/
theorem measurable_finite {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {S : Set (X × Sph)} (hS : IsClosed S) : MeasurableSet {c | {z | (c, z) ∈ S}.Finite} := by
  let T : ℕ → ℕ → Set X := fun N n => {c | ∃ u : Fin N → Sph, (∀ i, (c, u i) ∈ S) ∧
    ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (u i) (u j)}
  have hT : ∀ N n, IsClosed (T N n) := fun N n => by
    have h1 : IsClosed {x : X × (Fin N → Sph) | (∀ i, (x.1, x.2 i) ∈ S) ∧
        ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (x.2 i) (x.2 j)} := by
      have a1 : IsClosed {x : X × (Fin N → Sph) | ∀ i, (x.1, x.2 i) ∈ S} := by
        rw [show {x : X × (Fin N → Sph) | ∀ i, (x.1, x.2 i) ∈ S} = ⋂ i, {x | (x.1, x.2 i) ∈ S} by ext; simp]
        exact isClosed_iInter fun i => hS.preimage (by fun_prop)
      have a2 : IsClosed {x : X × (Fin N → Sph) | ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (x.2 i) (x.2 j)} := by
        rw [show {x : X × (Fin N → Sph) | ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (x.2 i) (x.2 j)} =
          ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x | 1 / ((n : ℝ) + 1) ≤ dist (x.2 i) (x.2 j)} by ext; simp]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const (by fun_prop)
      exact a1.inter a2
    have h := isClosedMap_fst_of_compactSpace _ h1
    convert h using 1
    ext c
    constructor
    · rintro ⟨u, hu⟩; exact ⟨(c, u), hu, rfl⟩
    · rintro ⟨⟨c', u⟩, hu, rfl⟩; exact ⟨u, hu⟩
  have e : {c | {z | (c, z) ∈ S}.Finite} = ⋃ N, ⋂ n, (T N n)ᶜ := by
    ext c
    simp only [mem_iUnion, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro hf
      refine ⟨hf.toFinset.card + 1, fun n => ?_⟩
      rintro ⟨u, hu, hd⟩
      have hi : Function.Injective u := fun i j hij => by
        by_contra hne
        have := hd i j hne
        rw [hij, dist_self] at this
        have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have h1 := Finset.card_le_card_of_injOn (s := Finset.univ) (t := hf.toFinset) u
        (fun i _ => by simpa using hu i) hi.injOn
      simp at h1
    · rintro ⟨N, hN⟩
      by_contra hf
      obtain ⟨s, hs, hc⟩ := (show {z | (c, z) ∈ S}.Infinite from hf).exists_subset_card_eq N
      let u : Fin N → Sph := fun i => (s.equivFin.symm (Fin.cast hc.symm i)).1
      have hi : Function.Injective u := fun i j hij => by
        have := s.equivFin.symm.injective (Subtype.ext hij)
        simpa using this
      obtain ⟨r, hr, hrd⟩ : ∃ r > 0, ∀ i j, i ≠ j → r ≤ dist (u i) (u j) := by
        have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p : Fin N × Fin N, p.1 ≠ p.2 → r ≤ dist (u p.1) (u p.2) := by
          refine eventually_all.2 fun p => ?_
          by_cases hp : p.1 = p.2
          · exact Eventually.of_forall fun r h => absurd hp h
          · have h0 : 0 < dist (u p.1) (u p.2) := dist_pos.2 fun h => hp (hi h)
            filter_upwards [Ioo_mem_nhdsGT h0] with r hr _
            exact hr.2.le
        obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨r, h3, fun i j hij => h2 (i, j) hij⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact hN n ⟨u, fun i => hs (s.equivFin.symm (Fin.cast hc.symm i)).2, fun i j hij => hn.le.trans (hrd i j hij)⟩
  rw [e]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => (hT N n).measurableSet.compl

/-- **The good curves are a measurable set.** -/
theorem measurable_good (ε : ℝ) {B : Set Sph} (hB : IsClosed B) : MeasurableSet {c : Curve | Good ε B c} := by
  have hB' : IsClosed {x : Curve × Sph | x.2 ∈ B} := hB.preimage continuous_snd
  have h1 := (isClosed_ex (hB'.inter (isClosed_vis ε 3))).measurableSet.compl
  have h2 := measurable_finite (hB'.inter (isClosed_vis ε 2))
  have h3 := (isClosed_ex (isClosed_vis ε 4)).measurableSet.compl
  have h4 := measurable_finite (isClosed_vis ε 3)
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext c
  constructor
  · rintro ⟨g1, g2, g3, g4⟩
    exact ⟨⟨⟨fun ⟨z, hz, hv⟩ => g1 z hz hv, g2⟩, fun ⟨z, hv⟩ => g3 z hv⟩, g4⟩
  · rintro ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩
    exact ⟨fun z hz hv => g1 ⟨z, hz, hv⟩, g2, fun z hv => g3 ⟨z, hv⟩, g4⟩

/-- Many visits to a fixed point. -/
theorem measurable_many (k : ℕ) (z : Sph) : MeasurableSet {c : Curve | Many c k z} := by
  have e : {c : Curve | Many c k z} = ⋃ n : ℕ, {c : Curve | Vis c (1 / ((n : ℝ) + 1)) k z} := by
    ext c
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨δ, hδ, t, h1, h2, h3⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact ⟨n, t, h1, h2, fun i hi => hn.le.trans (h3 i hi)⟩
    · rintro ⟨n, h⟩; exact ⟨_, by positivity, h⟩
  rw [e]
  exact MeasurableSet.iUnion fun n =>
    ((isClosed_vis _ k).preimage (Continuous.prodMk_left z)).measurableSet

end IGBlueprint.Lib.N38_1Fin
