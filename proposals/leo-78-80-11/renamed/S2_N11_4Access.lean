import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N11_4SemiPartition
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N59_2CoverNeighborhood
import IGBlueprint.Lib.N59_2CoverLocalInjection
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.S2_N11_4FrameSplit

/-!
# Node 11.4: the region of a chord is locally connected at its launch

If the set cut out of the half plane stays connected after a boundary point `p` is removed, then `p`
has only one preimage under the chart, and so the region is locally connected at `p`. For the chord
of a departure this holds at the launch point, which is on every flank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4

/-! ### One preimage -/

theorem cayleyI_coe {z : ℂ} (hz : z ≠ 1) :
    diskToHalf I (pt z) = pt (I * (1 + z) / (1 - z)) := by
  show (if z = 1 then pole else pt ((I - z * star I) / (1 - z))) = _
  rw [if_neg hz]
  congr 2
  have e : star I = -I := conj_I
  rw [e]
  ring

theorem cayleyI_im {z : ℂ} (hz : z ≠ 1) :
    (I * (1 + z) / (1 - z)).im = (1 - normSq z) / normSq (1 - z) := by
  have h : normSq (1 - z) ≠ 0 := (normSq_pos.2 (sub_ne_zero.2 hz.symm)).ne'
  rw [div_im, ← sub_div]
  congr 1
  simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im, one_re, one_im,
    normSq_apply]
  ring

theorem cayleyI_mem_half {z : ℂ} (hz : ‖z‖ < 1) : diskToHalf I (pt z) ∈ half := by
  have hz1 : z ≠ 1 := fun h => by
    rw [h, norm_one] at hz
    exact lt_irrefl _ hz
  rw [cayleyI_coe hz1]
  refine mem_image_of_mem pt ?_
  show 0 < (I * (1 + z) / (1 - z)).im
  rw [cayleyI_im hz1]
  have h1 : normSq z < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  exact div_pos (by linarith) (normSq_pos.2 (sub_ne_zero.2 hz1.symm))

theorem cayleyI_surj {w : Sph} (hw : w ∈ closure half) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ diskToHalf I (pt z) = w := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨1, by rw [norm_one], ?_⟩
    exact if_pos rfl
  | coe w =>
    have hw0 : 0 ≤ w.im := im_nonneg_of_mem_closure_half hw
    have hne : w + I ≠ 0 := fun h => by
      have := congrArg Complex.im h
      rw [add_im, I_im, zero_im] at this
      linarith
    set z : ℂ := (w - I) / (w + I) with hz
    have hz1 : z ≠ 1 := fun h => by
      rw [hz, div_eq_one_iff_eq hne, sub_eq_add_neg] at h
      exact I_ne_zero (neg_eq_self.1 (add_left_cancel h))
    refine ⟨z, ?_, ?_⟩
    · rw [hz, norm_div, div_le_one (norm_pos_iff.2 hne)]
      have h : normSq (w - I) ≤ normSq (w + I) := by
        simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im, sub_zero, add_zero]
        nlinarith
      rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
    · have h1 : 1 - z = 2 * I / (w + I) := by
        rw [hz]
        field_simp
        ring
      have h2 : 1 + z = 2 * w / (w + I) := by
        rw [hz]
        field_simp
        ring
      rw [cayleyI_coe hz1, h1, h2]
      refine congrArg pt ?_
      have h3 : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      field_simp

/-- A boundary point whose removal leaves the cut out set connected has one preimage. -/
theorem preimage_unique {F U : Region} (hF : IsClosed F) (hU : IsComp Fᶜ U) {f : SphereMap}
    (hf : Extended f half U) {p : Sph} (hpF : p ∈ F) (hp : IsPreconnected (F \ {p}))
    {v u : Sph} (hv : v ∈ closure half) (hu : u ∈ closure half) (hfv : f v = p)
    (hfu : f u = p) : v = u := by
  have hI : (I : ℂ) ∈ QuantumZipper.H := by
    show (0 : ℝ) < I.im
    simp
  set K : SphereMap := diskToHalf I with hK
  have hKc : Continuous K := N59_2.diskToHalf_continuous hI
  have hKi : Function.Injective K := N59_2.diskToHalf_injective hI
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hmem : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → K (pt z) ∈ half := fun z hz =>
    cayleyI_mem_half (mem_ball_zero_iff.1 hz)
  have hmaps : MapsTo K disc half := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmem z hz
  have hcl : MapsTo K (closure disc) (closure half) := hmaps.closure hKc
  have hbij : BijOn K disc half := by
    refine ⟨hmaps, hKi.injOn, fun w hw => ?_⟩
    obtain ⟨z, hz, e⟩ := cayleyI_surj (subset_closure hw)
    refine ⟨pt z, mem_image_of_mem pt (mem_ball_zero_iff.2 (lt_of_le_of_ne hz fun h => ?_)), e⟩
    obtain ⟨w', hw', rfl⟩ := hw
    by_cases hz1 : z = 1
    · have e1 : K (pt z) = pole := by
        rw [hz1]
        exact if_pos rfl
      exact OnePoint.coe_ne_infty w' (e.symm.trans e1)
    · rw [cayleyI_coe hz1] at e
      have e' := congrArg Complex.im (OnePoint.coe_injective e)
      rw [cayleyI_im hz1, normSq_eq_norm_sq z, h, one_pow, sub_self, zero_div] at e'
      exact (ne_of_gt (show 0 < w'.im from hw')) e'.symm
  have hdisc : IsRegion disc :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball,
      ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image _ hpt.continuousOn⟩
  have hG : Extended (f ∘ K) disc U := by
    refine ⟨⟨hdisc, hf.1.2.1, hf.1.2.2.1.comp hbij, hf.1.2.2.2.1.comp hKc.continuousOn hmaps, ?_⟩,
      hf.2.comp hKc.continuousOn hcl⟩
    rintro z ⟨z', hz', e⟩ hnp
    obtain rfl := OnePoint.coe_injective e
    have hz1 : ∀ y ∈ ball (0 : ℂ) 1, y ≠ 1 := fun y hy h => by
      rw [h, mem_ball_zero_iff, norm_one] at hy
      exact lt_irrefl _ hy
    set m : ℂ → ℂ := fun y => I * (1 + y) / (1 - y) with hm
    have hev : localCoord (f ∘ K) =ᶠ[𝓝 z'] (localCoord f ∘ m) := by
      filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
      show value (f (K (pt y))) = value (f (pt (m y)))
      rw [hK, cayleyI_coe (hz1 y hy)]
    have hmd : DifferentiableAt ℂ m z' :=
      ((differentiableAt_id.const_add 1).const_mul I).div (differentiableAt_id.const_sub 1)
        (sub_ne_zero.2 (hz1 z' hz').symm)
    have he : K (pt z') = pt (m z') := by rw [hK, cayleyI_coe (hz1 z' hz')]
    have hin : pt (m z') ∈ half := he ▸ hmem z' hz'
    have hnp' : f (pt (m z')) ≠ pole := he ▸ hnp
    exact ((hf.1.2.2.2.2 (m z') hin hnp').comp z' hmd).congr_of_eventuallyEq hev
  have hacc : ∀ w ∈ closure half, f w = p →
      ∃ a ∈ accesses (f ∘ K) p, K a = w := by
    intro w hw hfw
    obtain ⟨z, hz, e⟩ := cayleyI_surj hw
    refine ⟨pt z, ⟨mem_image_of_mem pt ?_, show f (K (pt z)) = p by rw [hK, e]; exact hfw⟩, e⟩
    refine mem_sphere_zero_iff_norm.2 (le_antisymm hz (not_lt.1 fun h => ?_))
    have h1 : f (K (pt z)) ∈ U := hf.1.2.2.1.mapsTo (hmem z (mem_ball_zero_iff.2 h))
    rw [hK, e, hfw] at h1
    obtain ⟨x, -, hx⟩ := hU
    exact absurd hpF (connectedComponentIn_subset _ _ (hx ▸ h1))
  have hsub : componentsOf (F \ {p}) ⊆ {F \ {p}} := by
    rintro C ⟨z, hz, rfl⟩
    exact Subset.antisymm (connectedComponentIn_subset _ _) (hp.subset_connectedComponentIn hz
      Subset.rfl)
  have hle := SectorSeparation.accesses_le hF hU hG p ((finite_singleton _).subset hsub)
  have h1 : (accesses (f ∘ K) p).encard ≤ 1 :=
    hle.trans ((encard_le_encard hsub).trans_eq (encard_singleton _))
  obtain ⟨a, ha, hav⟩ := hacc v hv hfv
  obtain ⟨b, hb, hbu⟩ := hacc u hu hfu
  rw [← hav, ← hbu, encard_le_one_iff.1 h1 a b ha hb]

/-- The chart region is locally connected at a point with one preimage. -/
theorem localAt_of_unique {f : SphereMap} {U : Region} (hf : Extended f half U) {v : Sph}
    (hv : v ∈ closure half) (huniq : ∀ u ∈ closure half, f u = f v → u = v) :
    LocalAt U (f v) := by
  intro s hs
  obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hs
  have h1 : f ⁻¹' O ∈ 𝓝[half] v :=
    nhdsWithin_mono _ subset_closure ((hf.2 v hv).preimage_mem_nhdsWithin hO)
  obtain ⟨W, hW, hWn, hWc, hWh⟩ := half_local h1
  refine ⟨f '' W, ?_, ?_, hWc.image _ (hf.1.2.2.2.1.mono hWh)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hOs ⟨hW hx, hf.1.2.2.1.mapsTo (hWh hx)⟩
  obtain ⟨V, hVo, hvV, hVW⟩ := mem_nhdsWithin.1 hWn
  have hC : IsCompact (f '' (closure half \ V)) :=
    (isClosed_closure.sdiff hVo).isCompact.image_of_continuousOn (hf.2.mono sdiff_subset)
  have hp : f v ∉ f '' (closure half \ V) := by
    rintro ⟨u, ⟨hu, huV⟩, e⟩
    exact huV (huniq u hu e ▸ hvV)
  refine mem_of_superset (inter_mem_nhdsWithin U (hC.isClosed.isOpen_compl.mem_nhds hp)) ?_
  rintro y ⟨hy, hyC⟩
  obtain ⟨x, hx, rfl⟩ := hf.1.2.2.1.surjOn hy
  refine mem_image_of_mem f (hVW ⟨?_, hx⟩)
  by_contra hxV
  exact hyC (mem_image_of_mem f ⟨subset_closure hx, hxV⟩)

/-! ### Sets which stay connected after a point is removed -/

/-- Every point of `T` other than `p` is joined in `T`, away from `p`, to a point outside the half
plane. -/
def Reach (p : Sph) (T : Set Sph) : Prop :=
  ∀ y ∈ T, y ≠ p → ∃ C ⊆ T \ {p}, IsPreconnected C ∧ y ∈ C ∧ (C \ half).Nonempty

theorem punctured_preconnected {p : Sph} (hp : p ∉ pt '' {z : ℂ | z.im < 0}) {ι : Type*}
    (T : ι → Set Sph) (hT : ∀ i, Reach p (T i)) :
    IsPreconnected ((halfᶜ ∪ ⋃ i, T i) \ {p}) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  set L : Set Sph := pt '' {z : ℂ | z.im < 0} with hL
  have hLc : IsPreconnected L :=
    ((convex_halfSpace_im_lt 0).isPreconnected).image _ hpt.continuousOn
  have hLh : L ⊆ halfᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    rw [OnePoint.coe_injective e] at hw
    exact lt_asymm (show z.im < 0 from hz) hw
  have hpole : pole ∈ closure L := by
    have ht : Tendsto (fun y : ℝ => pt (-((y : ℂ) * I))) atTop (𝓝 (pole : Sph)) := by
      have h1 : Tendsto (fun y : ℝ => -((y : ℂ) * I)) atTop (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_abs_atTop_atTop.congr fun y => ?_
        rw [norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h1
      exact OnePoint.tendsto_coe_infty.comp h1
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact mem_image_of_mem pt (show (-((y : ℂ) * I)).im < 0 by simpa using hy)
  have hcl : halfᶜ ⊆ closure L := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact hpole
    | coe w =>
      have hw : w.im ≤ 0 := not_lt.1 fun h => hq (mem_image_of_mem pt h)
      refine image_closure_subset_closure_image hpt (mem_image_of_mem pt ?_)
      rw [Complex.closure_setOfPred_im_lt]
      exact hw
  have hL1 : L ⊆ halfᶜ \ {p} := fun q hq => ⟨hLh hq, fun h => hp (mem_singleton_iff.1 h ▸ hq)⟩
  have hbase : IsPreconnected (halfᶜ \ {p}) :=
    hLc.subset_closure hL1 (sdiff_subset.trans hcl)
  have hx0 : pt (-I) ∈ halfᶜ \ {p} :=
    hL1 (mem_image_of_mem pt (show (-I).im < 0 by simp))
  refine isPreconnected_of_forall (pt (-I)) fun y hy => ?_
  have hsub : halfᶜ \ {p} ⊆ (halfᶜ ∪ ⋃ i, T i) \ {p} :=
    sdiff_subset_sdiff_left subset_union_left
  rcases hy with ⟨h | h, hyp⟩
  · exact ⟨_, hsub, hx0, ⟨h, hyp⟩, hbase⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨C, hC, hCc, hyC, q, hqC, hqh⟩ := hT i y hi hyp
    refine ⟨halfᶜ \ {p} ∪ C, union_subset hsub (hC.trans (sdiff_subset_sdiff_left
      ((subset_iUnion T i).trans subset_union_right))), Or.inl hx0, Or.inr hyC, ?_⟩
    exact hbase.union q ⟨hqh, (hC hqC).2⟩ hqC hCc

/-- A simple curve from `p` to a point outside the half plane, or from such a point to `p`. -/
theorem reach_simple {c : Curve} (hs : c.Simple) {p : Sph}
    (h : c.start = p ∧ c.finish ∉ half ∨ c.finish = p ∧ c.start ∉ half) : Reach p c.trace := by
  rintro _ ⟨s, hs01, rfl⟩ hne
  have h0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hc := N1_2.continuousOn_run c
  rcases h with ⟨hp, he⟩ | ⟨hp, he⟩
  · have hsub : Icc s 1 ⊆ unitInterval := Icc_subset_Icc_left hs01.1
    refine ⟨c.run '' Icc s 1, ?_, isPreconnected_Icc.image _ (hc.mono hsub),
      mem_image_of_mem _ (left_mem_Icc.2 hs01.2), c.run 1,
      mem_image_of_mem _ (right_mem_Icc.2 hs01.2), he⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_image_of_mem _ (hsub ht), fun e => hne ?_⟩
    have ht0 : t = 0 := hs (hsub ht) h0 ((mem_singleton_iff.1 e).trans hp.symm)
    have hs0 : s = 0 := le_antisymm (ht0 ▸ ht.1) hs01.1
    rw [hs0]
    exact hp
  · have hsub : Icc 0 s ⊆ unitInterval := Icc_subset_Icc_right hs01.2
    refine ⟨c.run '' Icc 0 s, ?_, isPreconnected_Icc.image _ (hc.mono hsub),
      mem_image_of_mem _ (right_mem_Icc.2 hs01.1), c.run 0,
      mem_image_of_mem _ (left_mem_Icc.2 hs01.1), he⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_image_of_mem _ (hsub ht), fun e => hne ?_⟩
    have ht1 : t = 1 := hs (hsub ht) h1 ((mem_singleton_iff.1 e).trans hp.symm)
    have hs1 : s = 1 := le_antisymm hs01.2 (ht1 ▸ ht.2)
    rw [hs1]
    exact hp

/-- A curve through `p` which near `p` stays outside the half plane. -/
theorem reach_near {c : Curve} {p : Sph} (hp : p ∈ c.trace)
    (hn : ∀ᶠ z in 𝓝 p, z ∈ c.trace → z ∉ half) : Reach p c.trace := by
  rintro _ ⟨s, hs01, rfl⟩ hne
  obtain ⟨t0, ht0, hpt0⟩ := hp
  have hc := N1_2.continuousOn_run c
  have key : ∀ (J : Set ℝ) (t1 : ℝ), J ⊆ unitInterval → IsPreconnected J → s ∈ J →
      t1 ∈ unitInterval → c.run t1 = p → (𝓝[J] t1).NeBot → (∀ t ∈ J, c.run t ≠ p) →
      ∃ C ⊆ c.trace \ {p}, IsPreconnected C ∧ c.run s ∈ C ∧ (C \ half).Nonempty := by
    intro J t1 hJ hJc hsJ ht1 h1 hne1 hJp
    refine ⟨c.run '' J, ?_, hJc.image _ (hc.mono hJ), mem_image_of_mem _ hsJ, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨mem_image_of_mem _ (hJ ht), hJp t ht⟩
    have htend : Tendsto c.run (𝓝[J] t1) (𝓝 p) := h1 ▸ (hc t1 ht1).mono hJ
    obtain ⟨t, htn, htJ⟩ := ((htend.eventually hn).and self_mem_nhdsWithin).exists
    exact ⟨c.run t, mem_image_of_mem _ htJ, htn (mem_image_of_mem _ (hJ htJ))⟩
  have hst : s ≠ t0 := fun h => hne (h ▸ hpt0)
  rcases lt_or_gt_of_ne hst with h | h
  · have hsub : Icc s t0 ⊆ unitInterval := Icc_subset_Icc hs01.1 ht0.2
    set S := Icc s t0 ∩ c.run ⁻¹' {p} with hS
    have hSc : IsClosed S :=
      (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hSne : S.Nonempty := ⟨t0, right_mem_Icc.2 h.le, hpt0⟩
    have hSb : BddBelow S := bddBelow_Icc.mono inter_subset_left
    have ht1 : sInf S ∈ S := hSc.csInf_mem hSne hSb
    have hlt : s < sInf S := lt_of_le_of_ne ht1.1.1 fun e => hne (by rw [e]; exact ht1.2)
    refine key (Ico s (sInf S)) (sInf S) (fun t ht => hsub ⟨ht.1, ht.2.le.trans ht1.1.2⟩)
      isPreconnected_Ico ⟨le_rfl, hlt⟩ (hsub ht1.1) ht1.2 ?_ fun t ht e => ?_
    · rw [nhdsWithin_Ico_eq_nhdsLT hlt]
      infer_instance
    · exact absurd (csInf_le hSb ⟨⟨ht.1, ht.2.le.trans ht1.1.2⟩, e⟩) (not_le.2 ht.2)
  · have hsub : Icc t0 s ⊆ unitInterval := Icc_subset_Icc ht0.1 hs01.2
    set S := Icc t0 s ∩ c.run ⁻¹' {p} with hS
    have hSc : IsClosed S :=
      (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hSne : S.Nonempty := ⟨t0, left_mem_Icc.2 h.le, hpt0⟩
    have hSb : BddAbove S := bddAbove_Icc.mono inter_subset_left
    have ht1 : sSup S ∈ S := hSc.csSup_mem hSne hSb
    have hlt : sSup S < s := lt_of_le_of_ne ht1.1.2 fun e => hne (by rw [← e]; exact ht1.2)
    refine key (Ioc (sSup S) s) (sSup S) (fun t ht => hsub ⟨ht1.1.1.trans ht.1.le, ht.2⟩)
      isPreconnected_Ioc ⟨hlt, le_rfl⟩ (hsub ht1.1) ht1.2 ?_ fun t ht e => ?_
    · rw [nhdsWithin_Ioc_eq_nhdsGT hlt]
      infer_instance
    · exact absurd (le_csSup hSb ⟨⟨ht1.1.1.trans ht.1.le, ht.2⟩, e⟩) (not_le.2 ht.1)

/-! ### The departure chord -/

/-- A dilation as a homeomorphism of the sphere. -/
def dilationHomeo {a : ℝ} (ha : a ≠ 0) : Sph ≃ₜ Sph where
  toFun := dilation a
  invFun := dilation (a⁻¹ : ℝ)
  left_inv z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show pt (((a⁻¹ : ℝ) : ℂ) * ((a : ℂ) * w)) = pt w
      rw [← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ ha, ofReal_one, one_mul]
  right_inv z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe w =>
      show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * w)) = pt w
      rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ ha, ofReal_one, one_mul]
  continuous_toFun := N61_1.continuous_dilation ha
  continuous_invFun := N61_1.continuous_dilation (inv_ne_zero ha)

theorem dilationHomeo_zero {a : ℝ} (ha : a ≠ 0) : dilationHomeo ha (pt 0) = pt 0 := by
  show pt ((a : ℂ) * 0) = pt 0
  rw [mul_zero]

theorem dilationHomeo_pole {a : ℝ} (ha : a ≠ 0) : dilationHomeo ha pole = pole := rfl

theorem dilationHomeo_mem_half {a : ℝ} (ha : 0 < a) (z : Sph) :
    dilationHomeo ha.ne' z ∈ half ↔ z ∈ half := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    have key : ∀ y : ℂ, pt y ∈ half ↔ 0 < y.im := fun y =>
      ⟨fun ⟨u, hu, e⟩ => OnePoint.coe_injective e ▸ hu, fun h => mem_image_of_mem pt h⟩
    show pt ((a : ℂ) * w) ∈ half ↔ pt w ∈ half
    rw [key, key, im_ofReal_mul]
    exact mul_pos_iff_of_pos_left ha

theorem reach_of_image (h : Sph ≃ₜ Sph) (hh : ∀ z, h z ∈ half ↔ z ∈ half) {p : Sph}
    (hp : h p = p) {T : Set Sph} (hT : Reach p (h '' T)) : Reach p T := by
  intro y hy hne
  obtain ⟨C, hC, hCc, hyC, q, hqC, hqh⟩ := hT (h y) (mem_image_of_mem h hy)
    fun e => hne (h.injective (e.trans hp.symm))
  refine ⟨h.symm '' C, ?_, hCc.image _ h.symm.continuous.continuousOn,
    ⟨h y, hyC, h.symm_apply_apply y⟩, h.symm q, mem_image_of_mem _ hqC, fun hq => hqh ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨⟨w, hw, rfl⟩, hzp⟩ := hC hz
    rw [h.symm_apply_apply]
    refine ⟨hw, fun e => hzp ?_⟩
    rw [mem_singleton_iff.1 e, hp]
    rfl
  · have := (hh (h.symm q)).2 hq
    rwa [h.apply_symm_apply] at this

end Lib.N11_4

namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

theorem turn_zero (e : End) : e.turn (pt 0) = pt 0 ∨ e.turn (pt 0) = pole := by
  cases e
  · exact Or.inl rfl
  · right
    show dilation (-1) (invert (pt 0)) = pole
    have : invert (pt 0) = pole := if_pos rfl
    rw [this]
    rfl

theorem turn_turn_zero (e : End) : e.turn (e.turn (pt 0)) = pt 0 := by
  cases e
  · rfl
  · show dilation (-1) (invert (dilation (-1) (invert (pt 0)))) = pt 0
    have h1 : invert (pt 0) = pole := if_pos rfl
    have h2 : dilation (-1) pole = pole := rfl
    have h3 : invert pole = pt 0 := rfl
    rw [h1, h2, h3]
    show pt (((-1 : ℝ) : ℂ) * 0) = pt 0
    rw [mul_zero]

theorem continuous_turn (e : End) : Continuous e.turn := by
  cases e
  · exact continuous_id
  · exact N17_2Rev.continuous_exchange

theorem near_mem_nhds (e : End) (d : ℝ) : e.near d ∈ 𝓝 (e.turn (pt 0)) := by
  have h : {z : Sph | low (-d) z} ∈ 𝓝 (pt 0) := by
    have ho : IsOpen (pt '' ball (0 : ℂ) (Real.exp (-d))) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    refine mem_of_superset (ho.mem_nhds (mem_image_of_mem pt (mem_ball_self (Real.exp_pos _)))) ?_
    rintro _ ⟨w, hw, rfl⟩
    by_cases h0 : w = 0
    · exact Or.inl (congrArg pt h0)
    refine Or.inr ⟨OnePoint.coe_ne_infty w, ?_⟩
    show Real.log ‖w‖ < -d
    rw [Real.log_lt_iff_lt_exp (norm_pos_iff.2 h0)]
    exact mem_ball_zero_iff.1 hw
  have h2 := (continuous_turn e).continuousAt (x := e.turn (pt 0))
  rw [ContinuousAt, turn_turn_zero] at h2
  exact h2 h

theorem departSide_departSide (e : End) (s : Side) : departSide e (departSide e s) = s := by
  cases e <;> cases s <;> rfl

/-- **The region of a departure chord is locally connected at its launch.** -/
theorem depChord_localAt_launch (J : Junction) (κ : Shape) (x : DepChord) {r : Side → ℝ} {N₀ : ℕ}
    {B₀ : ℝ} (ok : x.OK J κ r N₀ B₀) :
    LocalAt (x.zoomed J κ).region (x.zoomed J κ).launch := by
  set a : ℝ := Real.exp (-(J.e.sign * x.height J κ)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  set h := dilationHomeo ha0.ne' with hh
  have hzf : (x.zoomed J κ).f = h ∘ x.d.f := rfl
  have hE : Extended (x.zoomed J κ).f half (x.zoomed J κ).region := ok.good.2.1
  have hfc : ContinuousOn x.d.f (closure half) := by
    have h1 := h.symm.continuous.comp_continuousOn hE.2
    refine h1.congr fun z _ => ?_
    rw [Function.comp_apply, hzf, Function.comp_apply, h.symm_apply_apply]
  set p := x.d.f (pt 0) with hp
  have hfix : ∀ q : Sph, q = pt 0 ∨ q = pole → h q = q := by
    rintro q (rfl | rfl)
    · exact dilationHomeo_zero ha0.ne'
    · exact dilationHomeo_pole ha0.ne'
  have hpt : p = J.e.turn (pt 0) := by
    refine h.injective ?_
    rw [hfix _ (turn_zero J.e)]
    exact ok.launch
  have hp01 : p = pt 0 ∨ p = pole := hpt ▸ turn_zero J.e
  have hhalf : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ N1_1.isOpen_H
  have hph : p ∉ half := by
    rcases hp01 with e | e <;> rw [e]
    · rintro ⟨w, hw, e'⟩
      obtain rfl := OnePoint.coe_injective e'
      exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
    · rintro ⟨w, -, e'⟩
      exact OnePoint.coe_ne_infty w e'
  have hplow : p ∉ pt '' {z : ℂ | z.im < 0} := by
    rcases hp01 with e | e <;> rw [e]
    · rintro ⟨w, hw, e'⟩
      rw [mem_setOf_eq, OnePoint.coe_injective e', zero_im] at hw
      exact lt_irrefl _ hw
    · rintro ⟨w, -, e'⟩
      exact OnePoint.coe_ne_infty w e'
  set F : Set Sph := halfᶜ ∪ ⋃ t, (x.c t).trace with hF
  have htc : ∀ t, IsCompact (x.c t).trace := fun t =>
    isCompact_Icc.image_of_continuousOn (N1_2.continuousOn_run _)
  have hfinS : Finite Side :=
    Finite.of_surjective (fun b : Bool => if b then Side.left else Side.right) fun s => by
      cases s
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have hFc : IsClosed F :=
    hhalf.isClosed_compl.union (isClosed_iUnion_of_finite fun t => (htc t).isClosed)
  have hUF : IsComp Fᶜ x.d.region := by
    have e : Fᶜ = half \ ⋃ t, (x.c t).trace := by
      rw [hF, compl_union, compl_compl, Set.sdiff_eq]
    rw [e]
    exact ok.region
  have hmem : ∀ t, p ∈ (x.c t).trace := by
    intro t
    set s := departSide J.e t with hs
    have hsub : s.physicalRay ⊆ closure half := by
      rintro _ ⟨y, -, rfl⟩
      refine image_closure_subset_closure_image OnePoint.continuous_coe
        (mem_image_of_mem pt ?_)
      change (y : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOfPred_lt_im]
      show (0 : ℝ) ≤ (y : ℂ).im
      rw [ofReal_im]
    have h0 : pt 0 ∈ closure s.physicalRay := by
      have h1 : (0 : ℝ) ∈ closure s.ray := by
        have e : s.ray = Ioi 0 ∨ s.ray = Iio 0 := by
          cases s
          · right
            ext y
            simp [Side.ray, Side.sign]
          · left
            ext y
            simp [Side.ray, Side.sign]
        rcases e with e | e <;> rw [e]
        · rw [closure_Ioi]
          exact self_mem_Ici
        · rw [closure_Iio]
          exact self_mem_Iic
      have h2 : Continuous realPt := OnePoint.continuous_coe.comp continuous_ofReal
      exact image_closure_subset_closure_image h2 (mem_image_of_mem realPt h1)
    have h3 : p ∈ closure (x.d.f '' s.physicalRay) :=
      ((hfc (pt 0) zero_mem_closure_half).mono hsub).mem_closure_image h0
    have h4 := closure_minimal (ok.banks s) (htc _).isClosed h3
    rwa [hs, departSide_departSide] at h4
  have hreach : ∀ t, Reach p (x.c t).trace := by
    intro t
    have hfl := ok.flanks t
    rcases hfo : J.flank κ t with _ | P
    · rw [hfo] at hfl
      refine reach_near (hmem t) ?_
      have hn := near_mem_nhds J.e (x.height J κ - 20 * J.L)
      rw [← hpt] at hn
      filter_upwards [hn] with z hz hzc hzh
      have hsub : closure t.physicalRay ⊆ halfᶜ := by
        refine closure_minimal ?_ hhalf.isClosed_compl
        rintro _ ⟨y, -, rfl⟩ ⟨w, hw, e'⟩
        obtain rfl := OnePoint.coe_injective e'
        exact lt_irrefl _ (show ((y : ℂ)).im > 0 from hw)
      exact hsub (hfl ⟨hzc, hz⟩) hzh
    · rw [hfo] at hfl
      set b : ℝ := Real.exp (-(J.e.sign * (x.D + P.off))) with hb
      have hb0 : 0 < b := Real.exp_pos _
      set k := dilationHomeo hb0.ne' with hk
      obtain ⟨⟨⟨hst, hfin, -⟩, hsim, -⟩, -⟩ := hfl
      have htr : (zoomEnd J.e (x.D + P.off) (x.c t)).trace = k '' (x.c t).trace :=
        N6_3Fin.map_trace_of k.continuous (x.c t)
      have hkp : k p = p := by
        rcases hp01 with e | e <;> rw [e]
        · exact dilationHomeo_zero hb0.ne'
        · exact dilationHomeo_pole hb0.ne'
      refine reach_of_image k (dilationHomeo_mem_half hb0) hkp (htr ▸ reach_simple hsim ?_)
      rcases hp01 with e | e
      · refine Or.inl ⟨hst.trans e.symm, ?_⟩
        rw [hfin]
        rintro ⟨w, -, e'⟩
        exact OnePoint.coe_ne_infty w e'
      · refine Or.inr ⟨hfin.trans e.symm, ?_⟩
        rw [hst]
        rintro ⟨w, hw, e'⟩
        obtain rfl := OnePoint.coe_injective e'
        exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  have hFp : IsPreconnected (F \ {p}) := punctured_preconnected hplow _ hreach
  -- the same in the coordinates of the box
  have hhp : h '' halfᶜ = halfᶜ := by
    ext z
    rw [h.image_eq_preimage_symm, mem_preimage, mem_compl_iff, mem_compl_iff,
      ← dilationHomeo_mem_half ha0 (h.symm z)]
    exact not_congr (by rw [← hh, h.apply_symm_apply])
  have hF' : IsClosed (h '' F) := h.isClosedMap _ hFc
  have hU' : IsComp (h '' F)ᶜ (x.zoomed J κ).region := by
    obtain ⟨z, hz, e⟩ := hUF
    have hcompl : h '' Fᶜ = (h '' F)ᶜ := image_compl_eq h.bijective
    refine ⟨h z, hcompl ▸ mem_image_of_mem h hz, ?_⟩
    have hreg : (x.zoomed J κ).region = h '' x.d.region := by
      show (h ∘ x.d.f) '' half = h '' (x.d.f '' half)
      rw [image_comp]
    rw [hreg, e, h.image_connectedComponentIn hz, hcompl]
  have hFp' : IsPreconnected (h '' F \ {h p}) := by
    rw [← image_singleton, ← image_sdiff h.injective]
    exact hFp.image _ h.continuous.continuousOn
  have hpF : h p ∈ h '' F := mem_image_of_mem h (Or.inl hph)
  refine localAt_of_unique hE zero_mem_closure_half fun u hu e => ?_
  exact preimage_unique hF' hU' hE hpF hFp' hu zero_mem_closure_half e rfl

end Lib.N11_4F
end IGBlueprint
