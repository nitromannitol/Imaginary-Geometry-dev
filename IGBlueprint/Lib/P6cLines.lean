import IGBlueprint.Lib.P6cDefs
import IGBlueprint.Lib.P6bCircle
import IGBlueprint.Lib.PrintedIV1_10Punct
import IGBlueprint.Lib.N37_1Fin

/-!
# A flow line which does not tend to infinity has divergent capacity

Any domain, any harmonic mean which is bounded near every one-point component of the complement in
the plane. Suppose that the capacities of the line stay bounded. The line leaves every compact set, so
it has limit points on the sphere outside the domain. A limit point in a component with more than one
point is impossible, since the capacity would diverge there. So the component is one point, and the
line tends to it. If the point is infinity there is nothing to prove. Otherwise the whole line lies in
one of countably many windows on which the mean is bounded, and there the field of the domain is
absolutely continuous with respect to the field of a bounded domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ContDiff Manifold

namespace IGBlueprint.Lib.P6c

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV IGBlueprint.Lib.PrintedIV1_10
  IGBlueprint.Lib.N39_4Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-! ### Nested windows -/

/-- A smooth function which is zero exactly outside an open set and one on a closed subset. -/
theorem exists_cut {O F : Set ℂ} (hO : IsOpen O) (hF : IsClosed F) (hFO : F ⊆ O) :
    ∃ f : ℂ → ℝ, smooth f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, f x = 0 ↔ x ∉ O) ∧ EqOn f 1 F := by
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ)
    hO.isClosed_compl hF (disjoint_compl_left_iff_subset.2 hFO)
  refine ⟨f, contMDiff_iff_contDiff.1 f1, fun x => f2 (mem_range_self x), fun x => (f3 x).symm,
    fun x hx => (f4 x).1 hx⟩

/-- **No ray of bounded capacity stays in a window on which the mean is bounded.** -/
theorem window_null {U : Window} {m : ℂ → ℝ} (θ : ℝ) (hu : properMean U m)
    {s₀ s₂ s : Finset (ℕ × ℕ)} (h02 : closure (points (cw s₀)) ⊆ points (cw s₂))
    (h2 : closure (points (cw s₂)) ⊆ points (cw s))
    (hm : ∃ C, ∀ v ∈ points U, v ∈ points (cw s) → |m v| ≤ C) {z : ℂ} (hz : z ∈ points U)
    (hz0 : z ∈ points (cw s₀)) :
    ∀ᵐ h ∂gffLaw U m, ∀ γ, Tr θ U z γ h → Low θ U z h →
      ∃ T, T ∈ Alive (around U z) γ ∧ ¬ fr U z γ T ⊆ points (cw s₀) := by
  obtain ⟨O, o1, -, o3, o4⟩ := exists_exh hu hz
  set V : Window := ⟨connectedComponentIn (points U ∩ points (cw s)) z,
    (U.isOpen.inter (cw s).isOpen).connectedComponentIn⟩ with hVd
  set B : Window := ⟨connectedComponentIn (points U ∩ points (cw s₀)) z,
    (U.isOpen.inter (cw s₀).isOpen).connectedComponentIn⟩ with hBd
  have hVsub : points V ⊆ points U ∩ points (cw s) := connectedComponentIn_subset _ _
  have hBsub : points B ⊆ points U ∩ points (cw s₀) := connectedComponentIn_subset _ _
  have hVU : V ≤ U := fun w hw => (hVsub hw).1
  have h0s : points (cw s₀) ⊆ points (cw s) :=
    subset_closure.trans (h02.trans (subset_closure.trans h2))
  have hsmall : points U ∩ points (cw s₀) ⊆ points U ∩ points (cw s) := inter_subset_inter_right _ h0s
  have hzV : z ∈ points V := mem_connectedComponentIn (hsmall ⟨hz, hz0⟩)
  have hBV : B ≤ V := fun w hw =>
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show z ∈ points U ∩ points (cw s₀) from ⟨hz, hz0⟩))
      ((connectedComponentIn_subset _ _).trans hsmall) hw
  have hBU : B ≤ U := hBV.trans hVU
  have hVm : properMean V m :=
    ⟨⟨⟨z, hzV⟩, InteractingSLE.GFF.zbAdmissible_mono hVU hu.1.2⟩, fun e => hu.2.1 (top_le_iff.1 (e ▸ hVU)),
      isConnected_connectedComponentIn_iff.2 (hsmall ⟨hz, hz0⟩), hu.2.2.2.mono hVU⟩
  have hbd : ∀ t : Finset (ℕ × ℕ), Bornology.IsBounded (points (cw t)) := fun t =>
    (compact_cw t).isBounded.subset subset_closure
  have hVb : Bornology.IsBounded (points V) := (hbd s).subset (hVsub.trans inter_subset_right)
  have hmV : ∃ C, ∀ v ∈ points V, |m v| ≤ C := by
    obtain ⟨C, hC⟩ := hm
    exact ⟨C, fun v hv => hC v (hVsub hv).1 (hVsub hv).2⟩
  obtain ⟨ψ, ψ1, ψ2, ψ3, ψ4⟩ := exists_cut (cw s).isOpen isClosed_closure
    (h02.trans (subset_closure.trans h2))
  obtain ⟨χ, χ1, χ2, χ3, χ4⟩ := exists_cut (cw s₂).isOpen isClosed_closure h02
  have hψpos : {w : ℂ | 0 < ψ w} = points (cw s) := by
    ext w
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · exact not_not.1 fun hn => (show (0 : ℝ) < ψ w from hw).ne' ((ψ3 w).2 hn)
    · exact lt_of_le_of_ne (ψ2 w).1 fun e => (ψ3 w).1 e.symm hw
  have hψc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (compact_cw s) fun w hw => (ψ3 w).2 fun h => hw (subset_closure h)
  have hχsup : Function.support χ ⊆ points (cw s₂) := fun w hw => not_not.1 fun hn => hw ((χ3 w).2 hn)
  have hχc : HasCompactSupport χ := by
    refine HasCompactSupport.intro (compact_cw s₂) fun w hw => (χ3 w).2 fun h => hw (subset_closure h)
  have hχY : tsupport χ ⊆ points (cw s) := (closure_mono hχsup).trans h2
  have hclo : IsOpen ((points U ∩ points (cw s)) \ points V) := by
    refine isOpen_iff_forall_mem_open.2 fun w hw => ?_
    refine ⟨connectedComponentIn (points U ∩ points (cw s)) w, fun v hv => ?_,
      (U.isOpen.inter (cw s).isOpen).connectedComponentIn, mem_connectedComponentIn hw.1⟩
    refine ⟨connectedComponentIn_subset _ _ hv, fun hvV => hw.2 ?_⟩
    show w ∈ connectedComponentIn (points U ∩ points (cw s)) z
    rw [connectedComponentIn_eq (show v ∈ connectedComponentIn (points U ∩ points (cw s)) z from hvV),
      ← connectedComponentIn_eq hv]
    exact mem_connectedComponentIn hw.1
  have hac : (gffLaw U m).map (restrictField B) ≪ (gffLaw V m).map (restrictField B) := by
    refine ac_window hu.1.2 hu.2.2.2 hVU hBV (ψ := ψ) ψ1 (hψc.fderiv (𝕜 := ℝ)) (fun w hw => ?_)
      (by rw [hψpos]; exact fun w hw => (hVsub hw).2) (by rw [hψpos]; exact hclo) ⟨z, hzV⟩
    exact ψ4 (subset_closure (hBsub hw).2)
  obtain ⟨C, hC⟩ := capacity_cut (U := U) (V := V) (Y := points (cw s)) hVsub hclo (χ := χ)
    χ1 hχc (fun w => by rw [abs_le]; exact ⟨by linarith [(χ2 w).1], (χ2 w).2⟩) hχY
  have key : ∀ M : ℕ, ∀ᵐ k ∂gffLaw U m, restrictField B k ∉
      ⋂ n, ⋃ i ∈ {i : Rx | Wide U M i ∧ cw i.2 ≤ B}, restrictField (cw i.2) ⁻¹' rq θ z (O n) i := by
    intro M
    set E : Set (Fld B) := ⋂ n, ⋃ i ∈ {i : Rx | Wide U M i ∧ cw i.2 ≤ B},
      restrictField (cw i.2) ⁻¹' rq θ z (O n) i with hE
    have hEm : MeasurableSet E := MeasurableSet.iInter fun n =>
      MeasurableSet.biUnion (to_countable _) fun i hi =>
        N25_2.measurable_restrictField hi.2 (meas_rq (o1 n) i)
    have hV0 : properMean V 0 := mean_zero hVm
    have hnl := meanStep θ V m hVb hVm hmV z hzV (zero_low entryStep pathStep θ V hVb hV0 z hzV)
    have hVE : gffLaw V m (restrictField B ⁻¹' E) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hnl, exists_tr θ hVm hzV] with k hk ⟨γ, H⟩ hkE
      refine hk ⟨π ^ 2 / 2 * M + C, fun L hLV hL => ?_⟩
      obtain ⟨n, hn⟩ := o4 L (hLV.trans hVU) hL
      obtain ⟨i, hi, Y, hY, hYO⟩ := mem_iUnion₂.1 (mem_iInter.1 hkE n)
      rw [restrict_restrict hi.2 hBV] at hY
      obtain ⟨hT, hfr, hfO⟩ := (H.rd_iff i.1 (hi.2.trans hBV) (fun S => ¬ S ⊆ O n)).1 ⟨Y, hY, hYO⟩
      refine ⟨_, (H.seen_iff hzV).2 ⟨i.1, hT, rfl⟩, ?_, fun h => hfO (h.trans hn)⟩
      obtain ⟨-, g, hg, hgE⟩ := hi.1
      have h1 : capacity U (fr V z γ i.1) ≤ M :=
        capacity_le_of_plateau hg hgE (hfr.trans subset_closure)
      have h3' := hC (fr V z γ i.1) (points (cw s₀)) (H.cpt _).1 (H.sub hzV hT) (cw s₀).isOpen
        (fun w hw => (hBsub (hi.2 (hfr hw))).2) (fun w hw => χ4 (subset_closure hw))
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ π ^ 2 / 2 by positivity)
      linarith
    have hUE : gffLaw U m (restrictField B ⁻¹' E) = 0 := by
      have h1 : (gffLaw V m).map (restrictField B) E = 0 := by
        rw [Measure.map_apply (N25_2.measurable_restrictField hBV) hEm]
        exact hVE
      have h2' := hac h1
      rwa [Measure.map_apply (N25_2.measurable_restrictField hBU) hEm] at h2'
    exact measure_eq_zero_iff_ae_notMem.1 hUE
  filter_upwards [ae_all_iff.2 key] with h hM γ H hL
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM'⟩ := (H.low_iff hz o3 o4).1 hL
  refine hM M (mem_iInter.2 fun n => ?_)
  obtain ⟨i, hi, Y, hY, hYO⟩ := mem_iUnion₂.1 (mem_iInter.1 (mem_iInter.2 hM') n)
  obtain ⟨hT, hfr, hfO⟩ := (H.rd_iff i.1 hi.1 (fun S => ¬ S ⊆ O n)).1 ⟨Y, hY, hYO⟩
  obtain ⟨-, g, hg, hgE⟩ := hi
  have hKB : fr U z γ i.1 ⊆ points B :=
    (H.cpt _).2.isPreconnected.subset_connectedComponentIn (H.mem hT)
      (subset_inter (H.sub hz hT) (hcon _ hT))
  obtain ⟨t, t1, -, t3⟩ := exists_cw (O := points B ∩ points (cw i.2)) (H.cpt _).1 (H.cpt _).2
    (B.isOpen.inter (cw i.2).isOpen) (subset_inter hKB hfr)
  have htB : cw t ≤ B := fun w hw => (t3 (subset_closure hw)).1
  have hti : closure (points (cw t)) ⊆ closure (points (cw i.2)) :=
    (t3.trans inter_subset_right).trans subset_closure
  obtain ⟨Y', hY', hYO'⟩ := (H.rd_iff i.1 (htB.trans hBU) (fun S => ¬ S ⊆ O n)).2 ⟨hT, t1, hfO⟩
  refine mem_iUnion₂.2 ⟨(i.1, t), ⟨⟨htB.trans hBU, g, ?_, hgE⟩, htB⟩, Y', ?_, hYO'⟩
  · obtain ⟨g1, g2, g3, W, g4, g5, g6⟩ := hg
    exact ⟨g1, g2, g3, W, g4, hti.trans g5, g6⟩
  · rw [restrict_restrict htB hBU]
    exact hY'

/-! ### One-point components -/

/-- A one-point component of the complement has small neighbourhoods whose boundary lies in the
domain. -/
theorem exists_small {U : Window} {y : Sph} (hy : IsComp (onSphere U)ᶜ {y}) {O : Set Sph}
    (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ W : Set Sph, IsOpen W ∧ y ∈ W ∧ W ⊆ O ∧ frontier W ⊆ onSphere U := by
  have hopen : IsOpen (onSphere U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen
  obtain ⟨x, hx, he⟩ := hy
  have hxy : x = y := by
    have : x ∈ connectedComponentIn (onSphere U)ᶜ x := mem_connectedComponentIn hx
    rwa [← he] at this
  subst hxy
  set K : Set Sph := (onSphere U)ᶜ with hK
  have hKc : IsClosed K := hopen.isClosed_compl
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have h1 : connectedComponent (⟨x, hx⟩ : K) = {⟨x, hx⟩} := by
    refine Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.2 mem_connectedComponent)
    have h2 : (w : Sph) ∈ connectedComponentIn K x := by
      rw [connectedComponentIn_eq_image hx]; exact mem_image_of_mem _ hw
    rw [← he] at h2
    exact Subtype.ext h2
  have h3 : (⋂ F : { F : Set K // IsClopen F ∧ (⟨x, hx⟩ : K) ∈ F }, (F : Set K)) = {⟨x, hx⟩} := by
    rw [← connectedComponent_eq_iInter_isClopen, h1]
  set D : Set K := ((↑) ⁻¹' O)ᶜ with hD
  have hDc : IsCompact D := (hO.preimage continuous_subtype_val).isClosed_compl.isCompact
  have h4 : D ∩ ⋂ F : { F : Set K // IsClopen F ∧ (⟨x, hx⟩ : K) ∈ F }, (F : Set K) = ∅ := by
    rw [h3]
    refine eq_empty_of_forall_notMem fun w ⟨hw1, hw2⟩ => ?_
    rw [mem_singleton_iff] at hw2
    exact hw1 (by rw [hw2]; exact hyO)
  obtain ⟨u, hu⟩ := hDc.elim_finite_subfamily_closed (fun F : { F : Set K // IsClopen F ∧ (⟨x, hx⟩ : K) ∈ F } => (F : Set K))
    (fun F => F.2.1.1) (disjoint_iff_inter_eq_empty.2 h4)
  set F : Set K := ⋂ i ∈ u, (i : Set K) with hF
  have hFc : IsClopen F := isClopen_biInter_finset fun i _ => i.2.1
  have hxF : (⟨x, hx⟩ : K) ∈ F := mem_iInter₂.2 fun i _ => i.2.2
  have hFO : ∀ w ∈ F, (w : Sph) ∈ O := fun w hw => by
    by_contra hn
    exact disjoint_left.1 hu hn hw
  have hF1 : IsClosed ((↑) '' F : Set Sph) := hKc.isClosedEmbedding_subtypeVal.isClosedMap _ hFc.1
  have hF2 : IsClosed ((↑) '' Fᶜ : Set Sph) :=
    hKc.isClosedEmbedding_subtypeVal.isClosedMap _ hFc.2.isClosed_compl
  have hsub : ((↑) '' F : Set Sph) ⊆ O ∩ ((↑) '' Fᶜ : Set Sph)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨hFO w hw, ?_⟩
    rintro ⟨v, hv, e⟩
    exact hv (Subtype.ext e ▸ hw)
  obtain ⟨W, W1, W2, W3⟩ := normal_exists_closure_subset hF1 (hO.inter hF2.isOpen_compl) hsub
  refine ⟨W, W1, W2 (mem_image_of_mem _ hxF), subset_closure.trans (W3.trans inter_subset_left), fun w hw => ?_⟩
  rw [W1.frontier_eq] at hw
  by_contra hwK
  have hwK' : w ∈ K := hwK
  by_cases hmem : (⟨w, hwK'⟩ : K) ∈ F
  · exact hw.2 (W2 (mem_image_of_mem _ hmem))
  · exact (W3 hw.1).2 ⟨⟨w, hwK'⟩, hmem, rfl⟩

/-! ### The line -/

/-- The line leaves every compact set for good, for a sample. -/
theorem ae_escapes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U : Window} {m : ℂ → ℝ} {θ : ℝ}
    (hu : properMean U m) {z : ℂ} {h : Ω → Fld U} {γ : Ω → Ray}
    (hs : RaySample (.proper U m) (sd 2) P z θ h γ) : ∀ᵐ x ∂P, Ray.escapes U z (γ x) := by
  have hz : z ∈ points U := hs.1
  have h1 := N37_1Fin.n37_1 (sd 2) (around U z) (fun w => m (w + z) + θ * (sd 2).σ) N39_2Fin.fl2
    (good N39_2Fin.fl2)
    (N30_2Around.properData_around (θ * (sd 2).σ) hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 hz)
  have h2 : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd 2).σ) (h x)))
      (maximal (sd 2) (around U z) (fun w => m (w + z) + θ * (sd 2).σ)) := by
    have h3 := hs.2.2
    dsimp only at h3
    rwa [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hu.2.1)] at h3
  rw [← h2.2] at h1
  filter_upwards [ae_of_ae_map h2.1 h1] with x hx
  have hV : around U z ≠ ⊤ :=
    (N30_2Around.properData_around 0 hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 hz).2.2.2.1
  have e : around (around U z) 0 = around U z := by
    refine (ite_eq_right hV).trans ?_
    refine SetLike.coe_injective ?_
    show interior {w | w + 0 ∈ points (around U z)} = points (around U z)
    simp only [add_zero, ofPred_mem_eq]
    exact (around U z).isOpen.interior_eq
  intro L hLU hL
  have hL' : (fun v => v - z) '' L ⊆ points (around U z) := by
    rintro _ ⟨v, hv, rfl⟩
    exact N25_1Fin.mem_around.2 (by rw [sub_add_cancel]; exact hLU hv)
  obtain ⟨i, hi⟩ := hx _ hL' (hL.image (by fun_prop))
  refine ⟨i, fun t ht hti hmem => ?_⟩
  have h4 := hi t (by rw [e]; exact ht) (by rw [e]; exact hti)
  refine h4 ⟨_, hmem, ?_⟩
  show (Ray.atClock (around U z) (γ x) t).η t + z - z =
    (Ray.atClock (around (around U z) 0) (γ x) t).η t + 0
  rw [e, add_zero, add_sub_cancel_right]

/-- **A line with bounded capacities tends to a one-point component.** -/
theorem tends_to_point {U : Window} {θ : ℝ} {z : ℂ}
    (hz : z ∈ points U) {γ : Ray} {h : Fld U} (H : Tr θ U z γ h) (hesc : Ray.escapes U z γ)
    {M : ℝ} (hcap : ∀ T ∈ Alive (around U z) γ, capacity U (fr U z γ T) ≤ M) :
    ∃ y : Sph, IsComp (onSphere U)ᶜ {y} ∧
      Tendsto (fun t : Alive (around U z) γ => pt (posAt (around U z) γ t + z)) atTop (𝓝 y) := by
  set I := Alive (around U z) γ with hI
  set f : I → Sph := fun t => pt (posAt (around U z) γ t + z) with hf
  have hdown : ∀ {a b : ℝ}, b ∈ I → a ≤ b → a ∈ I := fun {a b} hb hab => by
    obtain ⟨n, hn⟩ := hb
    exact ⟨n, hab.trans hn⟩
  have h0 : Ray.endTime (around U z) γ 0 ∈ I := ⟨0, le_rfl⟩
  have : Nonempty I := ⟨⟨_, h0⟩⟩
  have hcont : Continuous f :=
    OnePoint.continuous_coe.comp
      ((continuousOn_iff_continuous_domRestrict.1 (N37_1Fin.cont_live H.rg H.fine)).add continuous_const)
  have hmemfr : ∀ t : I, posAt (around U z) γ t + z ∈ fr U z γ t := fun t => by
    rw [H.fr_eq t.2]
    exact mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩
  -- beyond the exit of each window there are times
  have hbeyond : ∀ i, ∃ t ∈ I, Ray.endTime (around U z) γ i < t := by
    intro i
    have hi : Ray.endTime (around U z) γ i ∈ I := ⟨i, le_rfl⟩
    obtain ⟨n, T, h1, h2⟩ := H.esc (L := fr U z γ (Ray.endTime (around U z) γ i)) (H.cpt _).1 (H.sub hz hi)
    have hT : (T : ℝ) ∈ I := ⟨n, h1.le⟩
    exact ⟨(T : ℝ), hT, not_le.1 fun hle => h2 (H.mono hi hle).2⟩
  -- the line leaves every compact set for good
  have hleave : ∀ L ⊆ points U, IsCompact L → ∀ᶠ t : I in atTop, posAt (around U z) γ t + z ∉ L := by
    intro L hLU hL
    obtain ⟨i, hi⟩ := hesc L hLU hL
    obtain ⟨t₀, ht₀, h1⟩ := hbeyond i
    filter_upwards [eventually_ge_atTop (⟨t₀, ht₀⟩ : I)] with t ht
    exact hi t t.2 (h1.trans_le ht)
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_mapClusterPt (u := f) (show map f atTop ≤ 𝓟 univ by simp)
  have hyU : y ∉ onSphere U := by
    rintro ⟨v, hv, rfl⟩
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hv)
    have h1 : pt '' ball v r ∈ 𝓝 (pt v) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
        (mem_image_of_mem _ (mem_ball_self hr))
    refine (mapClusterPt_iff_frequently.1 hy _ h1) ?_
    filter_upwards [hleave _ hrU (isCompact_closedBall _ _)] with t ht ⟨w, hw, e⟩
    exact ht (OnePoint.coe_injective e ▸ ball_subset_closedBall hw)
  have hcomp : ∀ t : I, IsCompact (fr U z γ t) ∧ fr U z γ t ⊆ points U ∧
      IsPreconnected (fr U z γ t) ∧ z ∈ fr U z γ t :=
    fun t => ⟨(H.cpt _).1, H.sub hz t.2, (H.cpt _).2.isPreconnected, H.mem t.2⟩
  -- its component is one point
  have hsing : (connectedComponentIn (onSphere U)ᶜ y).Subsingleton := by
    by_contra hnt
    rw [not_subsingleton_iff] at hnt
    induction y using OnePoint.rec with
    | infty =>
      have hb : ∀ A, IsComp (onSphere U)ᶜ A → pole ∈ A → A.Nontrivial := by
        rintro A ⟨x, hx, rfl⟩ hp
        rw [connectedComponentIn_eq hp]
        exact hnt
      obtain ⟨R, -, hR⟩ := barrier_infty (U := U) hb (x := z) (M + 1)
      have h1 : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 (OnePoint.infty : Sph) :=
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
          (by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e)
      obtain ⟨t, ht⟩ := (mapClusterPt_iff_frequently.1 hy _ h1).exists
      refine ht (mem_image_of_mem _ (ball_subset_closedBall ?_))
      exact hR _ (hcomp t).1 (hcomp t).2.1 (hcomp t).2.2.1 (hcomp t).2.2.2
        (lt_of_le_of_lt (hcap t t.2) (lt_add_one _)) (hmemfr t)
    | coe v =>
      have hv : v ∉ points U := fun h => hyU (mem_image_of_mem _ h)
      obtain ⟨ε, hε, hc⟩ := P6b.cost_near hz (M + 1) hv hnt
      have h1 : pt '' ball v ε ∈ 𝓝 (pt v) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
          (mem_image_of_mem _ (mem_ball_self hε))
      obtain ⟨t, w, hw, e⟩ := (mapClusterPt_iff_frequently.1 hy _ h1).exists
      have h2 := hc _ (hcomp t).1 (hcomp t).2.1 (hcomp t).2.2.1 (hcomp t).2.2.2
        ⟨_, hmemfr t, OnePoint.coe_injective e ▸ hw⟩
      linarith [hcap t t.2]
  have hyK : y ∈ (onSphere U)ᶜ := hyU
  have hyc : IsComp (onSphere U)ᶜ {y} :=
    ⟨y, hyK, (hsing.eq_singleton_of_mem (mem_connectedComponentIn hyK)).symm⟩
  refine ⟨y, hyc, (nhds_basis_opens y).tendsto_right_iff.2 fun O ⟨hyO, hO⟩ => ?_⟩
  obtain ⟨W, W1, W2, W3, W4⟩ := exists_small hyc hO hyO
  have hfc : IsClosed (pt ⁻¹' frontier W) := isClosed_frontier.preimage OnePoint.continuous_coe
  have hLc : IsCompact (pt ⁻¹' frontier W) := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.2 ?_
    have : (OnePoint.some : ℂ → Sph) '' (pt ⁻¹' frontier W) = frontier W := by
      refine image_preimage_eq_of_subset (W4.trans ?_)
      rintro _ ⟨v, -, rfl⟩
      exact ⟨v, rfl⟩
    rw [this]
    exact isClosed_frontier.isCompact
  have hLU : pt ⁻¹' frontier W ⊆ points U := fun w hw => by
    obtain ⟨v, hv, e⟩ := W4 hw
    exact OnePoint.coe_injective e ▸ hv
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hleave _ hLU hLc)
  have htail : IsPreconnected (f '' Ici t₀) := by
    have h1 : OrdConnected I := ⟨fun a _ b hb c hc => hdown hb hc.2⟩
    have h2 : ((↑) '' Ici t₀ : Set ℝ) = I ∩ Ici (t₀ : ℝ) := by
      ext a
      exact ⟨fun ⟨t, ht, e⟩ => e ▸ ⟨t.2, ht⟩, fun ha => ⟨⟨a, ha.1⟩, ha.2, rfl⟩⟩
    have h3 : IsPreconnected (Ici t₀) := Topology.IsInducing.subtypeVal.isPreconnected_image.1
      (by rw [h2]; exact (h1.inter ordConnected_Ici).isPreconnected)
    exact h3.image _ hcont.continuousOn
  have hcover : f '' Ici t₀ ⊆ W ∪ (closure W)ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h1 : f t ∈ closure W
    · refine Or.inl (by_contra fun h2 => ?_)
      exact ht₀ t ht (show f t ∈ frontier W by rw [W1.frontier_eq]; exact ⟨h1, h2⟩)
    · exact Or.inr h1
  have hmeet : (f '' Ici t₀ ∩ W).Nonempty := by
    obtain ⟨t, h1, h2⟩ := ((mapClusterPt_iff_frequently.1 hy W (W1.mem_nhds W2)).and_eventually
      (eventually_ge_atTop t₀)).exists
    exact ⟨_, mem_image_of_mem _ h2, h1⟩
  have h5 := htail.subset_left_of_subset_union W1 isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hcover hmeet
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact W3 (h5 (mem_image_of_mem _ ht))

/-- **A flow line which does not tend to infinity has divergent capacity.** -/
theorem lines {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m) (hM : boundedAtPunctures U m) :
    ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x)) ∨
        (goesToInfinity U z (γ x) ∧ IsComp (onSphere U)ᶜ {pole}) := by
  intro z γ hs
  have hz : z ∈ points U := hs.2.2.1
  have hl : HasLawOn P h (gffLaw U m) := by
    have := hs.2.1
    rwa [show (Background.proper U m).law = gffLaw U m from ite_eq_right hu.2.1] at this
  have hwin : ∀ᵐ k ∂gffLaw U m, ∀ (s₀ s₂ s : Finset (ℕ × ℕ)),
      closure (points (cw s₀)) ⊆ points (cw s₂) → closure (points (cw s₂)) ⊆ points (cw s) →
      (∃ C, ∀ v ∈ points U, v ∈ points (cw s) → |m v| ≤ C) → z ∈ points (cw s₀) →
      ∀ γ, Tr θ U z γ k → Low θ U z k →
        ∃ T, T ∈ Alive (around U z) γ ∧ ¬ fr U z γ T ⊆ points (cw s₀) := by
    refine ae_all_iff.2 fun s₀ => ae_all_iff.2 fun s₂ => ae_all_iff.2 fun s => ?_
    by_cases hc : closure (points (cw s₀)) ⊆ points (cw s₂) ∧ closure (points (cw s₂)) ⊆ points (cw s) ∧
        (∃ C, ∀ v ∈ points U, v ∈ points (cw s) → |m v| ≤ C) ∧ z ∈ points (cw s₀)
    · exact (window_null θ hu hc.1 hc.2.1 hc.2.2.1 hz hc.2.2.2).mono fun _ hk _ _ _ _ => hk
    · exact ae_of_all _ fun _ a b c d => absurd ⟨a, b, c, d⟩ hc
  rw [← hl.2] at hwin
  filter_upwards [ae_tr hu hl hs.2.2, ae_escapes hu hs.2.2, ae_of_ae_map hl.1 hwin,
    geo_low P U m θ h hu z γ hs] with x H hesc hW hgeo
  by_cases hL : Low θ U z (h x)
  swap
  · exact Or.inl (hgeo hL)
  refine Or.inr ?_
  -- the capacities of all the prefixes are bounded
  obtain ⟨M, hM'⟩ : ∃ M, ∀ T ∈ Alive (around U z) (γ x), capacity U (fr U z (γ x) T) ≤ M := by
    obtain ⟨M, hL'⟩ := hL
    refine ⟨M, fun T hT => ?_⟩
    obtain ⟨K, hK, hKc, hKn⟩ := hL' _ (H.sub hz hT) (H.cpt _).1
    obtain ⟨T', hT', rfl⟩ := (H.seen_iff hz).1 hK
    have hle : (T : ℝ) ≤ (T' : ℝ) := le_of_not_ge fun hle => hKn (H.mono hT hle).2
    exact (capacity_mono (H.cpt _).1 (H.sub hz hT') (H.mono hT' hle).2).trans hKc
  obtain ⟨y, hy, hlim⟩ := tends_to_point hz H hesc hM'
  have hdown : ∀ {a b : ℝ}, b ∈ Alive (around U z) (γ x) → a ≤ b → a ∈ Alive (around U z) (γ x) :=
    fun {a b} hb hab => by obtain ⟨n, hn⟩ := hb; exact ⟨n, hab.trans hn⟩
  have : Nonempty (Alive (around U z) (γ x)) := ⟨⟨_, ⟨0, le_rfl⟩⟩⟩
  induction y using OnePoint.rec with
  | infty =>
    refine ⟨fun R => ?_, hy⟩
    have h1 : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 (OnePoint.infty : Sph) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
        (by rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e)
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hlim h1)
    obtain ⟨i, hi⟩ := t₀.2
    refine ⟨i, fun t ht hti => not_le.1 fun hle => ?_⟩
    refine ht₀ ⟨t, ht⟩ (show (t₀ : ℝ) ≤ t from hi.trans hti.le) (mem_image_of_mem _ ?_)
    rw [mem_closedBall_zero_iff]
    exact hle
  | coe p =>
    exfalso
    have hpU : p ∉ points U := by
      obtain ⟨w, hw, e⟩ := hy
      have h1 : pt p ∈ connectedComponentIn (onSphere U)ᶜ w := by rw [← e]; rfl
      exact fun h => connectedComponentIn_subset _ _ h1 (mem_image_of_mem _ h)
    have htend : Tendsto (fun t : Alive (around U z) (γ x) => posAt (around U z) (γ x) t + z) atTop (𝓝 p) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff.2 hlim
    obtain ⟨r, C, hr, hC⟩ := hM p hy
    set I := Alive (around U z) (γ x) with hI
    set F : Set ℂ := ⋃ T : I, fr U z (γ x) T with hF
    set K : Set ℂ := closure F with hK
    have hFU : F ⊆ points U := iUnion_subset fun T => H.sub hz T.2
    have hzF : z ∈ F := mem_iUnion.2 ⟨Classical.arbitrary I, H.mem (Classical.arbitrary I).2⟩
    have hFc : IsPreconnected F :=
      isPreconnected_iUnion ⟨z, mem_iInter.2 fun T => H.mem T.2⟩ fun T => (H.cpt _).2.isPreconnected
    have hKc : IsConnected K := ⟨⟨z, subset_closure hzF⟩, hFc.closure⟩
    -- near the limit the line, elsewhere one prefix
    have hsplit : ∀ ρ > 0, ∃ T : I, F ⊆ fr U z (γ x) T ∪ closedBall p ρ := by
      intro ρ hρ
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (htend (closedBall_mem_nhds p hρ))
      refine ⟨t₀, iUnion_subset fun T => ?_⟩
      rw [H.fr_eq T.2]
      rintro w (rfl | ⟨a, ha, rfl⟩)
      · exact Or.inl (H.mem t₀.2)
      · by_cases hat : a ≤ (t₀ : ℝ)
        · refine Or.inl ?_
          rw [H.fr_eq t₀.2]
          exact mem_insert_of_mem _ ⟨a, hat, rfl⟩
        · exact Or.inr (ht₀ ⟨a, hdown T.2 ha⟩ (le_of_not_ge hat))
    have hKU : ∀ v ∈ K, v ≠ p → v ∈ points U := by
      intro v hv hvp
      have hd : 0 < dist v p := dist_pos.2 hvp
      obtain ⟨T, hT⟩ := hsplit (dist v p / 2) (by positivity)
      have h1 : v ∈ fr U z (γ x) T ∪ closedBall p (dist v p / 2) :=
        closure_minimal hT ((H.cpt _).1.isClosed.union isClosed_closedBall) hv
      rcases h1 with h1 | h1
      · exact H.sub hz T.2 h1
      · rw [mem_closedBall] at h1
        linarith
    have hKcpt : IsCompact K := by
      obtain ⟨T, hT⟩ := hsplit 1 one_pos
      exact ((H.cpt _).1.union (isCompact_closedBall p 1)).of_isClosed_subset isClosed_closure
        (closure_minimal hT ((H.cpt _).1.isClosed.union isClosed_closedBall))
    -- an open set around the closed line on which the mean is bounded
    have hK1 : IsCompact (K \ ball p r) := hKcpt.diff isOpen_ball
    have hK1U : K \ ball p r ⊆ points U := fun v hv =>
      hKU v hv.1 fun e => hv.2 (e ▸ mem_ball_self hr)
    obtain ⟨W, hW1, hW2, hW3, hW4⟩ := exists_open_between_and_isCompact_closure hK1 U.isOpen hK1U
    have hcont : ContinuousOn m (points U) := N25_2.continuousOn_of_harmonic hu.2.2.2
    obtain ⟨C', hC'⟩ := hW4.exists_bound_of_continuousOn (hcont.mono hW3)
    set O : Set ℂ := ball p r ∪ W with hO
    have hKO : K ⊆ O := fun v hv => by
      by_cases h1 : v ∈ ball p r
      · exact Or.inl h1
      · exact Or.inr (hW2 ⟨hv, h1⟩)
    obtain ⟨s, s1, -, s3⟩ := exists_cw hKcpt hKc (isOpen_ball.union hW1) hKO
    obtain ⟨s₂, t1, -, t3⟩ := exists_cw hKcpt hKc (cw s).isOpen s1
    obtain ⟨s₀, u1, -, u3⟩ := exists_cw hKcpt hKc (cw s₂).isOpen t1
    have hbound : ∃ C'', ∀ v ∈ points U, v ∈ points (cw s) → |m v| ≤ C'' := by
      refine ⟨max C C', fun v hv hvs => ?_⟩
      rcases s3 (subset_closure hvs) with h1 | h1
      · exact (hC v hv (by rwa [mem_ball, dist_eq_norm] at h1)).trans (le_max_left _ _)
      · exact (hC' v (subset_closure h1)).trans (le_max_right _ _)
    obtain ⟨T, hT, hTn⟩ := hW s₀ s₂ s u3 t3 hbound (u1 (subset_closure hzF)) (γ x) H hL
    refine hTn (Subset.trans ?_ u1)
    exact (subset_iUnion (fun T : I => fr U z (γ x) T) ⟨T, hT⟩).trans subset_closure

end IGBlueprint.Lib.P6c
