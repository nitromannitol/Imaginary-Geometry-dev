import IGBlueprint.Lib.HydroBdry
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-!
# Hydro maps of path hulls

For a continuous path `η` in the closed upper half-plane, started on `ℝ`, the exterior
`ℍ \ fillH (η [0, t])` has locally connected frontier in the sphere (`locConn_frontier_track`), so
the hydro map exists with the `Extended` clause (`exists_isHydro_track`).

Route (IG.tex, the trace plus the real line is a locally connected continuum): the Cayley map
sends the exterior to the component of `(cayley '' track ∪ circle)ᶜ` through one of its points;
Torhorst's theorem (Leo's `isLocallyConnected_frontier_of_peano`) gives the frontier.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Bornology Metric
open scoped NNReal

namespace IGBlueprint.Lib.HydroTrack

open IGBlueprint InteractingSLE IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
  IGBlueprint.Lib.HydroBdry
open QuantumZipper.CA (cayley cayleyInv)

local notation "QH" => QuantumZipper.H

/-! ### Local connectedness -/

section LocConnLemmas

variable {X : Type*} [TopologicalSpace X]

theorem locConn_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (ha : LocConn A)
    (hb : LocConn B) : LocConn (A ∪ B) := by
  intro x hx O hO
  have hnb : ∀ {S : Set X}, IsClosed S → x ∉ S → 𝓝[S] x = ⊥ := fun hS hxS =>
    notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hS.closure_eq])
  rw [nhdsWithin_union]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · obtain ⟨V, hVs, hVc, hVn⟩ := ha x hxA O hO
    obtain ⟨W, hWs, hWc, hWn⟩ := hb x hxB O hO
    refine ⟨V ∪ W, union_subset (fun y hy => ⟨Or.inl (hVs hy).1, (hVs hy).2⟩)
      (fun y hy => ⟨Or.inr (hWs hy).1, (hWs hy).2⟩),
      IsPreconnected.union x (mem_of_mem_nhdsWithin hxA hVn) (mem_of_mem_nhdsWithin hxB hWn) hVc hWc,
      mem_sup.2 ⟨mem_of_superset hVn subset_union_left, mem_of_superset hWn subset_union_right⟩⟩
  · obtain ⟨V, hVs, hVc, hVn⟩ := ha x hxA O hO
    refine ⟨V, fun y hy => ⟨Or.inl (hVs hy).1, (hVs hy).2⟩, hVc, mem_sup.2 ⟨hVn, ?_⟩⟩
    rw [hnb hB hxB]
    exact mem_bot
  · obtain ⟨W, hWs, hWc, hWn⟩ := hb x hxB O hO
    refine ⟨W, fun y hy => ⟨Or.inr (hWs hy).1, (hWs hy).2⟩, hWc, mem_sup.2 ⟨?_, hWn⟩⟩
    rw [hnb hA hxA]
    exact mem_bot
  · exact absurd hx (by simp [hxA, hxB])

end LocConnLemmas

theorem locConn_pt_image {S : Set ℂ} (h : LocConn S) : LocConn (pt '' S) := by
  rintro _ ⟨y, hy, rfl⟩ O hO
  have hO' : pt ⁻¹' O ∈ 𝓝 y := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hO
  obtain ⟨V, hVs, hVc, hVn⟩ := h y hy _ hO'
  refine ⟨pt '' V, ?_, hVc.image _ OnePoint.continuous_coe.continuousOn, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_image_of_mem pt (hVs hv).1, (hVs hv).2⟩
  · obtain ⟨u, huo, hyu, hu⟩ := mem_nhdsWithin.1 hVn
    refine mem_nhdsWithin.2 ⟨pt '' u, OnePoint.isOpenMap_coe _ huo, mem_image_of_mem pt hyu, ?_⟩
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have := pt_injective hab
    subst this
    exact mem_image_of_mem pt (hu ⟨ha, hb⟩)

/-! ### Components and the plane chart -/

theorem pt_image_connectedComponentIn (S : Set ℂ) (z : ℂ) :
    pt '' connectedComponentIn S z = connectedComponentIn (pt '' S) (pt z) := by
  have hp : pole ∉ connectedComponentIn (pt '' S) (pt z) := fun h => by
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ h
    exact pt_ne_pole w hw
  have h1 := preimage_pt_connectedComponentIn hp
  rw [preimage_image_eq _ pt_injective] at h1
  rw [← h1, image_preimage_eq_of_subset]
  intro x hx
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hx
  exact ⟨w, hw⟩

/-- A component of the complement of `C ∪ circle`, `C` in the closed disc, through a point of the
open disc is a component of `ball \ C`. -/
theorem connectedComponentIn_ball {C : Set ℂ} {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1 \ C) :
    connectedComponentIn (ball (0 : ℂ) 1 \ C) w = connectedComponentIn (C ∪ sphere 0 1)ᶜ w := by
  refine Subset.antisymm (connectedComponentIn_mono _ fun y hy => ?_) ?_
  · rintro (h | h)
    · exact hy.2 h
    · exact (ne_of_lt (mem_ball_zero_iff.1 hy.1)) (mem_sphere_zero_iff_norm.1 h)
  · set K := connectedComponentIn (C ∪ sphere 0 1)ᶜ w
    have hwK : w ∈ K := mem_connectedComponentIn fun h => by
      rcases h with h | h
      · exact hw.2 h
      · exact (ne_of_lt (mem_ball_zero_iff.1 hw.1)) (mem_sphere_zero_iff_norm.1 h)
    have hsub : K ⊆ ball 0 1 ∪ {y : ℂ | 1 < ‖y‖} := fun y hy => by
      have hy' := connectedComponentIn_subset _ _ hy
      rcases lt_trichotomy ‖y‖ 1 with h | h | h
      · exact Or.inl (mem_ball_zero_iff.2 h)
      · exact absurd (Or.inr (mem_sphere_zero_iff_norm.2 h)) hy'
      · exact Or.inr h
    have hdisj : Disjoint (ball (0 : ℂ) 1) {y : ℂ | 1 < ‖y‖} :=
      disjoint_left.2 fun y h1 h2 => by
        have := mem_ball_zero_iff.1 h1
        exact lt_asymm this h2
    rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_ball
      (isOpen_lt continuous_const continuous_norm) hdisj hsub with h | h
    · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hwK fun y hy => ?_
      refine ⟨h hy, fun hyC => ?_⟩
      exact connectedComponentIn_subset _ _ hy (Or.inl hyC)
    · exact absurd (mem_ball_zero_iff.1 hw.1) (not_lt.2 (le_of_lt (h hwK)))

/-! ### The Cayley picture of a hull exterior -/

theorem mem_Hbar_ne {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 :=
  QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz

theorem injOn_cayley : InjOn cayley {z : ℂ | 0 ≤ z.im} := fun z₁ h₁ z₂ h₂ h => by
  rw [← QuantumZipper.CA.cayleyInv_cayley (mem_Hbar_ne h₁), h,
    QuantumZipper.CA.cayleyInv_cayley (mem_Hbar_ne h₂)]

theorem norm_cayley_le {z : ℂ} (hz : 0 ≤ z.im) : ‖cayley z‖ ≤ 1 := by
  have h := QuantumZipper.CA.one_sub_sq_norm_cayley z (mem_Hbar_ne hz)
  have hn : 0 ≤ 4 * z.im / Complex.normSq (z + Complex.I) :=
    div_nonneg (by linarith) (Complex.normSq_nonneg _)
  have h2 : ‖cayley z‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg (cayley z)]

theorem norm_cayley_of_im_eq {z : ℂ} (hz : z.im = 0) : ‖cayley z‖ = 1 := by
  have h := QuantumZipper.CA.one_sub_sq_norm_cayley z (mem_Hbar_ne hz.ge)
  rw [hz, mul_zero, zero_div, sub_eq_zero] at h
  have h0 := norm_nonneg (cayley z)
  nlinarith

section Track

variable {A : Set ℂ} (hA : IsCompact A) (hAc : IsConnected A) (hAl : LocConn A)
  (hAim : ∀ z ∈ A, 0 ≤ z.im) {a : ℂ} (haA : a ∈ A) (ha : a.im = 0)

/-- The compact set `cayley '' A ∪ circle`. -/
def Cset (A : Set ℂ) : Set ℂ := cayley '' A ∪ sphere 0 1

include hA hAim in
theorem isCompact_cayley_image : IsCompact (cayley '' A) :=
  hA.image_of_continuousOn (QuantumZipper.CA.continuousOn_cayley.mono fun z hz =>
    QuantumZipper.CA.ne_neg_I_iff.2 (mem_Hbar_ne (hAim z hz)))

include hA hAim in
theorem isCompact_Cset : IsCompact (Cset A) :=
  (isCompact_cayley_image hA hAim).union (isCompact_sphere 0 1)

include hAc hAim haA ha in
theorem isConnected_Cset : IsConnected (Cset A) := by
  have h1 : IsConnected (cayley '' A) := hAc.image _
    (QuantumZipper.CA.continuousOn_cayley.mono fun z hz =>
      QuantumZipper.CA.ne_neg_I_iff.2 (mem_Hbar_ne (hAim z hz)))
  have h2 : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 zero_le_one
  exact h1.union ⟨cayley a, mem_image_of_mem _ haA,
    mem_sphere_zero_iff_norm.2 (norm_cayley_of_im_eq ha)⟩ h2

include hA hAl hAim in
theorem locConn_Cset : LocConn (Cset A) := by
  have hl : LocConn (cayley '' A) := by
    have hh : ∀ z ∈ A, z + Complex.I ≠ 0 := fun z hz => mem_Hbar_ne (hAim z hz)
    -- `cayley` is a homeomorphism from `A` onto its image
    intro x hx O hO
    obtain ⟨z, hz, rfl⟩ := hx
    have hc : ContinuousAt cayley z := QuantumZipper.CA.continuousOn_cayley.continuousAt
      (isOpen_ne.mem_nhds (QuantumZipper.CA.ne_neg_I_iff.2 (hh z hz)))
    obtain ⟨V, hVs, hVc, hVn⟩ := hAl z hz _ (hc.preimage_mem_nhds hO)
    refine ⟨cayley '' V, ?_, hVc.image _ (QuantumZipper.CA.continuousOn_cayley.mono
      fun y hy => QuantumZipper.CA.ne_neg_I_iff.2 (hh y (hVs hy).1)), ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨mem_image_of_mem _ (hVs hv).1, (hVs hv).2⟩
    · -- the inverse `cayleyInv` is continuous at `cayley z`
      have hz1 : cayley z ≠ 1 := QuantumZipper.CA.cayley_ne_one (hh z hz)
      have hci : ContinuousAt cayleyInv (cayley z) :=
        QuantumZipper.CA.continuousOn_cayleyInv.continuousAt
          (isOpen_ne.mem_nhds hz1)
      obtain ⟨u, huo, hzu, hu⟩ := mem_nhdsWithin.1 hVn
      have hu' : cayleyInv ⁻¹' u ∈ 𝓝 (cayley z) := by
        refine hci.preimage_mem_nhds ?_
        rw [QuantumZipper.CA.cayleyInv_cayley (hh z hz)]
        exact huo.mem_nhds hzu
      refine mem_nhdsWithin.2 ?_
      obtain ⟨u', hu's, hu'o, hzu'⟩ := _root_.mem_nhds_iff.1 hu'
      refine ⟨u', hu'o, hzu', ?_⟩
      rintro _ ⟨hy, ⟨y, hy', rfl⟩⟩
      refine ⟨y, hu ⟨?_, hy'⟩, rfl⟩
      have := hu's hy
      rwa [mem_preimage, QuantumZipper.CA.cayleyInv_cayley (hh y hy')] at this
  have hs : LocConn (sphere (0 : ℂ) 1) :=
    @locConn_of_locallyConnectedSpace _ _ _ InteractingSLE.locallyConnectedSpace_sphere_one
  exact locConn_union (isCompact_cayley_image hA hAim).isClosed isClosed_sphere hl hs

end Track

theorem cayley_image_diff {A : Set ℂ} (hAim : ∀ z ∈ A, 0 ≤ z.im) :
    cayley '' (QH \ A) = ball (0 : ℂ) 1 \ cayley '' A := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
    refine ⟨QuantumZipper.CA.cayley_mem_ball hz, ?_⟩
    rintro ⟨a, ha, he⟩
    exact hzA (injOn_cayley (hAim a ha) (show (0 : ℝ) ≤ z.im from le_of_lt hz) he ▸ ha)
  · rintro ⟨hw, hwA⟩
    have hw1 : w ≠ 1 := fun h1 => by
      rw [h1, mem_ball_zero_iff, norm_one] at hw
      exact lt_irrefl _ hw
    refine ⟨cayleyInv w, ⟨QuantumZipper.CA.cayleyInv_mem_H hw, fun h => ?_⟩,
      QuantumZipper.CA.cayley_cayleyInv hw1⟩
    exact hwA ⟨_, h, QuantumZipper.CA.cayley_cayleyInv hw1⟩

/-- **Locally connected frontier of a hull exterior.** For a locally connected continuum `A` in the
closed upper half-plane meeting `ℝ`, the exterior `ℍ \ fillH A` has locally connected frontier in
the sphere. -/
theorem locallyConnectedSpace_frontier {A : Set ℂ} (hA : IsCompact A) (hAc : IsConnected A)
    (hAl : LocConn A) (hAim : ∀ z ∈ A, 0 ≤ z.im) {a : ℂ} (haA : a ∈ A) (ha : a.im = 0) :
    LocallyConnectedSpace (frontier (pt '' (QH \ fillH A))) := by
  obtain ⟨⟨z, hzE, hcc⟩, -⟩ := isFilling_fillH hA
  have hzA : z ∈ QH \ A := by
    have : z ∈ connectedComponentIn (QH \ A) z := hcc ▸ hzE
    exact connectedComponentIn_subset _ _ this
  set w := cayley z with hwdef
  have hw : w ∈ ball (0 : ℂ) 1 \ cayley '' A := cayley_image_diff hAim ▸ mem_image_of_mem _ hzA
  set R := connectedComponentIn (Cset A)ᶜ w with hRdef
  have hwC : w ∉ Cset A := fun h => by
    rcases h with h | h
    · exact hw.2 h
    · exact (ne_of_lt (mem_ball_zero_iff.1 hw.1)) (mem_sphere_zero_iff_norm.1 h)
  have hRo : IsOpen R := (isCompact_Cset hA hAim).isClosed.isOpen_compl.connectedComponentIn
  have hRb : Bornology.IsBounded R := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rw [hRdef, show Cset A = cayley '' A ∪ sphere 0 1 from rfl, ← connectedComponentIn_ball hw]
    exact fun y hy => (connectedComponentIn_subset _ _ hy).1
  -- the Cayley picture
  have hTE : T '' (pt '' (QH \ fillH A)) = pt '' R := by
    rw [← hcc, pt_image_connectedComponentIn,
      T.image_connectedComponentIn (mem_image_of_mem pt hzA), T_pt (mem_H_ne hzA.1)]
    have hTS : T '' (pt '' (QH \ A)) = pt '' (ball (0 : ℂ) 1 \ cayley '' A) := by
      rw [← cayley_image_diff hAim, image_image, image_image]
      exact image_congr fun y hy => T_pt (mem_H_ne hy.1)
    rw [hTS, ← pt_image_connectedComponentIn, connectedComponentIn_ball hw]
    rfl
  -- Torhorst
  have hl : LocallyConnectedSpace (Cset A) :=
    locallyConnectedSpace_of_locConn (locConn_Cset hA hAl hAim)
  obtain ⟨-, -, hfr⟩ := isLocallyConnected_frontier_of_peano (isCompact_Cset hA hAim)
    (isConnected_Cset hAc hAim haA ha) hl hwC
  have h1 : LocConn (pt '' frontier R) :=
    locConn_pt_image (@locConn_of_locallyConnectedSpace _ _ _ hfr)
  rw [← frontier_pt_image hRo hRb, ← hTE, ← T.image_frontier] at h1
  have h2 := h1.image_homeomorph T.symm
  rw [image_image] at h2
  simp only [Homeomorph.symm_apply_apply, image_id'] at h2
  exact locallyConnectedSpace_of_locConn h2

/-! ### Path tracks -/

section Path

variable {η : ℝ≥0 → ℂ} (hη : Continuous η) (t : ℝ≥0)

/-- The track `η [0, t]` as a range over a compact interval of `ℝ`. -/
theorem range_track : range (fun s : Icc (0 : ℝ) t => η s.1.toNNReal) = η '' Icc 0 t := by
  ext w
  constructor
  · rintro ⟨⟨s, hs0, hst⟩, rfl⟩
    refine ⟨s.toNNReal, ⟨bot_le, ?_⟩, rfl⟩
    exact Real.toNNReal_le_iff_le_coe.2 hst
  · rintro ⟨u, ⟨-, hu⟩, rfl⟩
    refine ⟨⟨u, u.2, hu⟩, ?_⟩
    simp

include hη in
theorem locConn_track : LocConn (η '' Icc 0 t) := by
  have : LocallyPathConnectedSpace (Icc (0 : ℝ) t) :=
    (convex_Icc (0 : ℝ) t).locallyPathConnectedSpace
  have : CompactSpace (Icc (0 : ℝ) t) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hc : Continuous (fun s : Icc (0 : ℝ) t => η s.1.toNNReal) :=
    hη.comp (continuous_real_toNNReal.comp continuous_subtype_val)
  have h := InteractingSLE.locallyConnectedSpace_range hc
  rw [range_track t] at h
  exact @locConn_of_locallyConnectedSpace _ _ _ h

include hη in
theorem isCompact_track : IsCompact (η '' Icc 0 t) :=
  isCompact_Icc.image hη

include hη in
theorem isConnected_track : IsConnected (η '' Icc 0 t) :=
  (isConnected_Icc (bot_le : (0 : ℝ≥0) ≤ t)).image _ hη.continuousOn

variable (him : ∀ s, 0 ≤ (η s).im) (h0 : (η 0).im = 0)
include hη him h0

theorem locallyConnectedSpace_frontier_track :
    LocallyConnectedSpace (frontier (pt '' (QH \ fillH (η '' Icc 0 t)))) :=
  locallyConnectedSpace_frontier (isCompact_track hη t) (isConnected_track hη t)
    (locConn_track hη t) (fun _ ⟨s, _, hs⟩ => hs ▸ him s) ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩ h0

/-- **Hydro map of a path hull.** The exterior `ℍ \ ε(IsFilling · η[0,t])` (the `exterior` of a
half path) has the hydro map with the `Extended` clause, with `2c = hcap`. -/
theorem exists_isHydro_track :
    ∃ (hK : IsHPHull (fillH (η '' Icc 0 t))) (f : SphereMap),
      Hydro.IsHydro (QH \ Classical.epsilon (fun K => InteractingSLE.IsFilling K (η '' Icc 0 t)))
        ⟨Hydro.hcapOf _ hK / 2, div_nonneg (Hydro.hcapOf_nonneg _ hK) zero_le_two⟩ f := by
  have hK := Hydro.isHPHull_fillH_track (t := t) hη.continuousOn h0.le
  refine ⟨hK, ?_⟩
  rw [Hydro.diff_epsilon_isFilling (isCompact_track hη t)]
  exact exists_isHydro hK (locallyConnectedSpace_frontier_track hη t him h0)

end Path

end IGBlueprint.Lib.HydroTrack
