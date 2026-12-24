import IGBlueprint.Lib.PrintedP5S6aSides

/-!
# IG IV, Theorem 1.7: a simple arc seen from the circle

The exterior chart of a simple arc takes each end once and each inner point at most twice, so on the
circle it runs once forward and once backward along the arc. This tells the two sides apart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin

theorem componentsOf_preconnected {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) :
    (componentsOf S).encard ≤ 1 := by
  refine encard_le_one_iff.2 fun U V hU hV => ?_
  obtain ⟨x, hx, rfl⟩ := hU
  obtain ⟨y, hy, rfl⟩ := hV
  exact connectedComponentIn_eq (hS.subset_connectedComponentIn hx subset_rfl hy)

theorem componentsOf_two {X : Type} [TopologicalSpace X] {A B : Set X} (hA : IsPreconnected A)
    (hB : IsPreconnected B) : (componentsOf (A ∪ B)).encard ≤ 2 := by
  rcases A.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · rw [h0, empty_union]
    exact (componentsOf_preconnected hB).trans one_le_two
  rcases B.eq_empty_or_nonempty with h0 | ⟨b, hb⟩
  · rw [h0, union_empty]
    exact (componentsOf_preconnected hA).trans one_le_two
  have hsub : componentsOf (A ∪ B) ⊆
      {connectedComponentIn (A ∪ B) a, connectedComponentIn (A ∪ B) b} := by
    rintro U ⟨x, hx, rfl⟩
    rcases hx with hx | hx
    · exact Or.inl (connectedComponentIn_eq
        (hA.subset_connectedComponentIn ha subset_union_left hx)).symm
    · exact Or.inr (connectedComponentIn_eq
        (hB.subset_connectedComponentIn hb subset_union_right hx)).symm
  refine (encard_le_encard hsub).trans ((encard_insert_le _ _).trans ?_)
  rw [encard_singleton, one_add_one_eq_two]

theorem pt_mem_accesses {K : Set ℂ} (h : Hull K) {a y : ℂ} (ha : ‖a‖ = 1) (he : F K a = y) :
    pt a ∈ accesses (mapOf K) (pt y) := by
  have h0 : a ≠ 0 := fun h0 => by rw [h0, norm_zero] at ha; exact zero_ne_one ha
  refine ⟨⟨a, ?_, rfl⟩, by rw [h.mapOf_eq ha.le h0, he]⟩
  simpa [circle] using ha

theorem accesses_le_components {K : Set ℂ} (h : Hull K) (y : ℂ) {n : ℕ}
    (hn : (componentsOf (pt '' (K \ {y}))).encard ≤ n) :
    (accesses (mapOf K) (pt y)).encard ≤ n := by
  have he : pt '' K \ {pt y} = pt '' (K \ {y}) := by
    rw [image_sdiff pt_injective, image_singleton]
  rw [← he] at hn
  have hfin : (componentsOf (pt '' K \ {pt y})).Finite :=
    encard_lt_top_iff.1 (hn.trans_lt (ENat.natCast_lt_top n))
  exact (SectorSeparation.accesses_le h.isClosed_pt Hull.ext_isComp h.spec.1 (pt y) hfin).trans hn

theorem circle_fibre_one {K : Set ℂ} (h : Hull K) {y a b : ℂ} (hc : IsPreconnected (K \ {y}))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hay : F K a = y) (hby : F K b = y) : a = b := by
  have h1 := accesses_le_components h y (n := 1)
    (componentsOf_preconnected (hc.image _ OnePoint.continuous_coe.continuousOn))
  rw [Nat.cast_one] at h1
  exact pt_injective (encard_le_one_iff.1 h1 _ _ (pt_mem_accesses h ha hay) (pt_mem_accesses h hb hby))

theorem circle_fibre_two {K A B : Set ℂ} (h : Hull K) {y a b c : ℂ} (hA : IsPreconnected A)
    (hB : IsPreconnected B) (he : K \ {y} = A ∪ B) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hay : F K a = y) (hby : F K b = y) (hcy : F K c = y) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : False := by
  have h1 : (componentsOf (pt '' (K \ {y}))).encard ≤ (2 : ℕ) := by
    rw [he, image_union]
    exact componentsOf_two (hA.image _ OnePoint.continuous_coe.continuousOn)
      (hB.image _ OnePoint.continuous_coe.continuousOn)
  have h2 := accesses_le_components h y h1
  have h3 : ({pt a, pt b, pt c} : Set Sph) ⊆ accesses (mapOf K) (pt y) := by
    refine insert_subset (pt_mem_accesses h ha hay) (insert_subset (pt_mem_accesses h hb hby)
      (singleton_subset_iff.2 (pt_mem_accesses h hc hcy)))
  have h4 : ({pt a, pt b, pt c} : Set Sph).encard = 3 := by
    rw [encard_insert_of_notMem, encard_pair (fun h => hbc (pt_injective h))]
    · rfl
    rintro (h | h)
    · exact hab (pt_injective h)
    · exact hac (pt_injective h)
  have h5 := (h4 ▸ encard_le_encard h3).trans h2
  exact absurd h5 (by decide)

/-! ## The circle -/

theorem norm_cis' (u : ℝ) : ‖cis u‖ = 1 := by
  unfold cis
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_cis' : Continuous cis := by
  unfold cis
  fun_prop

theorem cis_add_int (u : ℝ) (m : ℤ) : cis (u + m * (2 * π)) = cis u := by
  unfold cis
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
  push_cast
  ring

theorem cis_inj_near {x y : ℝ} (h : |x - y| < 2 * π) (he : cis x = cis y) : x = y := by
  unfold cis at he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have h1 : x = y + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have h2 : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
    rwa [h1, add_sub_cancel_left] at h
  have h3 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h1, h4, Int.cast_zero, zero_mul, add_zero]

theorem cis_arg_of_norm {a : ℂ} (ha : ‖a‖ = 1) : cis a.arg = a := by
  unfold cis
  have := Complex.norm_mul_exp_arg_mul_I a
  rwa [ha, Complex.ofReal_one, one_mul] at this

namespace ArcData
variable {arc : ℝ → ℂ} (h : ArcData arc)
include h

theorem subset_closure_ext : baseArc arc ⊆ closure (ext (baseArc arc)) := by
  intro y hy
  have h1 : pt y ∈ closure (pt '' baseArc arc)ᶜ := by
    have := N30_1ArcSphereChart.arc_subset_sphere_frontier h.cont_sub h.inj_sub (mem_image_of_mem pt hy)
    exact frontier_subset_closure this
  have h2 : y ∈ closure (pt ⁻¹' (pt '' baseArc arc)ᶜ) :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage
      OnePoint.continuous_coe ((pt '' baseArc arc)ᶜ)).subset h1
  rwa [preimage_compl, preimage_image_eq _ pt_injective, ← h.ext_base] at h2

theorem exists_circle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ u : ℝ, F (baseArc arc) (cis u) = arc t - arc 0 := by
  have hm : arc t - arc 0 ∈ baseArc arc := ⟨t, ht, rfl⟩
  obtain ⟨a, ha, he⟩ := hull_circle h.hull hm (h.subset_closure_ext hm)
  exact ⟨a.arg, by rwa [cis_arg_of_norm ha]⟩

/-- On the circle the chart of the arc goes forward from one end to the other and back. -/
theorem circle_param : ∃ θ₀ θ₁ : ℝ, ∃ φ : ℝ → ℝ, θ₀ < θ₁ ∧ θ₁ < θ₀ + 2 * π ∧ Continuous φ ∧
    (∀ u (m : ℤ), φ (u + m * (2 * π)) = φ u) ∧ (∀ u, φ u ∈ Icc (0 : ℝ) 1) ∧
    (∀ u, F (baseArc arc) (cis u) = arc (φ u) - arc 0) ∧ φ θ₀ = 0 ∧ φ θ₁ = 1 ∧
    StrictMonoOn φ (Icc θ₀ θ₁) ∧ StrictAntiOn φ (Icc θ₁ (θ₀ + 2 * π)) := by
  have hmem : ∀ u, F (baseArc arc) (cis u) ∈ baseArc arc := fun u => h.hull.F_circle (norm_cis' u)
  let e0 : Icc (0 : ℝ) 1 ≃ (fun t => arc t - arc 0) '' Icc 0 1 := Equiv.Set.imageOfInjOn _ _ h.inj_sub
  have hc0 : Continuous e0 :=
    (continuousOn_iff_continuous_domRestrict.1 h.cont_sub).subtype_mk _
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let e : Icc (0 : ℝ) 1 ≃ₜ (fun t => arc t - arc 0) '' Icc 0 1 := hc0.homeoOfEquivCompactToT2
  let φ : ℝ → ℝ := fun u => (e.symm ⟨F (baseArc arc) (cis u), hmem u⟩ : ℝ)
  have hφc : Continuous φ := by
    have h1 : Continuous fun u => F (baseArc arc) (cis u) := by
      refine h.hull.F_cont.comp_continuous continuous_cis' fun u => ?_
      exact ⟨mem_closedBall_zero_iff.2 (norm_cis' u).le, Complex.exp_ne_zero _⟩
    exact continuous_subtype_val.comp (e.symm.continuous.comp (h1.subtype_mk hmem))
  have hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u => (e.symm _).2
  have hφF : ∀ u, F (baseArc arc) (cis u) = arc (φ u) - arc 0 := by
    intro u
    have h1 := e.apply_symm_apply ⟨F (baseArc arc) (cis u), hmem u⟩
    exact (congrArg Subtype.val h1).symm
  have hφv : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, F (baseArc arc) (cis u) = arc t - arc 0 → φ u = t :=
    fun u t ht he => h.inj_sub (hφI u) ht ((hφF u).symm.trans he)
  have hφp : ∀ u (m : ℤ), φ (u + m * (2 * π)) = φ u := by
    intro u m
    exact hφv _ _ (hφI u) (by rw [cis_add_int]; exact hφF u)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨θ₀, h0⟩ := h.exists_circle h01
  obtain ⟨u, h1⟩ := h.exists_circle h11
  have h2π := Real.two_pi_pos
  set θ₁ := toIocMod h2π θ₀ u with hθ₁
  have hθ₁e : θ₁ = u + ((-toIocDiv h2π θ₀ u : ℤ) : ℝ) * (2 * π) := by
    rw [hθ₁, ← self_sub_toIocDiv_zsmul h2π θ₀ u, zsmul_eq_mul]
    push_cast
    ring
  have hφ0 : φ θ₀ = 0 := hφv _ _ h01 h0
  have hφ1 : φ θ₁ = 1 := by
    rw [hθ₁e, hφp]
    exact hφv _ _ h11 h1
  have hmod := toIocMod_mem_Ioc h2π θ₀ u
  rw [← hθ₁] at hmod
  have hfull : φ (θ₀ + 2 * π) = 0 := by
    have := hφp θ₀ 1
    rw [Int.cast_one, one_mul] at this
    rw [this, hφ0]
  have hlt : θ₁ < θ₀ + 2 * π := by
    refine lt_of_le_of_ne hmod.2 fun he => ?_
    rw [he, hfull] at hφ1
    exact zero_ne_one hφ1
  have h01' : θ₀ < θ₁ := hmod.1
  -- three different points of the circle over one inner point of the arc are impossible
  have hthree : ∀ x y z : ℝ, x < y → y < z → z < x + 2 * π → φ x = φ y → φ y = φ z → φ x ≠ 0 →
      φ x ≠ 1 → False := by
    intro x y z hxy hyz hzx e1 e2 ne0 ne1
    set t := φ x with ht
    have htI : t ∈ Icc (0 : ℝ) 1 := hφI x
    have hK : baseArc arc \ {arc t - arc 0} =
        (fun s => arc s - arc 0) '' Ico 0 t ∪ (fun s => arc s - arc 0) '' Ioc t 1 := by
      ext w
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hne⟩
        rcases lt_trichotomy s t with hl | hl | hl
        · exact Or.inl ⟨s, ⟨hs.1, hl⟩, rfl⟩
        · exact absurd (hl ▸ rfl) hne
        · exact Or.inr ⟨s, ⟨hl, hs.2⟩, rfl⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans htI.2⟩
          exact ⟨⟨s, hsI, rfl⟩, fun he => hs.2.ne (h.inj_sub hsI htI he)⟩
        · have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨htI.1.trans hs.1.le, hs.2⟩
          exact ⟨⟨s, hsI, rfl⟩, fun he => hs.1.ne' (h.inj_sub hsI htI he)⟩
    have hpa : IsPreconnected ((fun s => arc s - arc 0) '' Ico 0 t) :=
      isPreconnected_Ico.image _ (h.cont_sub.mono fun s hs => ⟨hs.1, hs.2.le.trans htI.2⟩)
    have hpb : IsPreconnected ((fun s => arc s - arc 0) '' Ioc t 1) :=
      isPreconnected_Ioc.image _ (h.cont_sub.mono fun s hs => ⟨htI.1.trans hs.1.le, hs.2⟩)
    have hcis : ∀ a b : ℝ, a < b → b < a + 2 * π → cis a ≠ cis b := by
      intro a b hab hba he
      exact hab.ne (cis_inj_near (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hab)]; linarith) he)
    refine circle_fibre_two h.hull hpa hpb hK (norm_cis' x) (norm_cis' y) (norm_cis' z)
      (hφF x) ((hφF y).trans (by rw [← e1])) ((hφF z).trans (by rw [← e2, ← e1]))
      (hcis x y hxy (hyz.trans hzx)) (hcis x z (hxy.trans hyz) hzx) (hcis y z hyz (by linarith))
  -- the two ends have one point each
  have hend : ∀ x y : ℝ, x < y → y < x + 2 * π → φ x = φ y → (φ x = 0 ∨ φ x = 1) → False := by
    intro x y hxy hyx e1 ht
    have hpre : IsPreconnected (baseArc arc \ {arc (φ x) - arc 0}) := by
      rcases ht with ht | ht <;> rw [ht]
      · have : baseArc arc \ {arc 0 - arc 0} = (fun s => arc s - arc 0) '' Ioc 0 1 := by
          ext w
          constructor
          · rintro ⟨⟨s, hs, rfl⟩, hne⟩
            refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun hz => hne ?_, hs.2⟩, rfl⟩
            rw [← hz]
            rfl
          · rintro ⟨s, hs, rfl⟩
            exact ⟨⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩,
              fun he => hs.1.ne' (h.inj_sub ⟨hs.1.le, hs.2⟩ h01 he)⟩
        rw [this]
        exact isPreconnected_Ioc.image _ (h.cont_sub.mono Ioc_subset_Icc_self)
      · have : baseArc arc \ {arc 1 - arc 0} = (fun s => arc s - arc 0) '' Ico 0 1 := by
          ext w
          constructor
          · rintro ⟨⟨s, hs, rfl⟩, hne⟩
            refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun hz => hne ?_⟩, rfl⟩
            rw [hz]
            rfl
          · rintro ⟨s, hs, rfl⟩
            exact ⟨⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩,
              fun he => hs.2.ne (h.inj_sub ⟨hs.1, hs.2.le⟩ h11 he)⟩
        rw [this]
        exact isPreconnected_Ico.image _ (h.cont_sub.mono Ico_subset_Icc_self)
    have he := circle_fibre_one h.hull hpre (norm_cis' x) (norm_cis' y) (hφF x)
      ((hφF y).trans (by rw [← e1]))
    exact hxy.ne (cis_inj_near (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hxy)]; linarith) he)
  have hinjL : InjOn φ (Icc θ₀ θ₁) := by
    have key : ∀ x ∈ Icc θ₀ θ₁, ∀ y ∈ Icc θ₀ θ₁, x < y → φ x ≠ φ y := by
      intro x hx y hy hxy he
      have hyx : y < x + 2 * π := by linarith [hx.1, hy.2]
      by_cases ht : φ x = 0 ∨ φ x = 1
      · exact hend x y hxy hyx he ht
      · push Not at ht
        have htI := hφI x
        have h1 : φ x ∈ Ioo (φ (θ₀ + 2 * π)) (φ θ₁) := by
          rw [hfull, hφ1]
          exact ⟨lt_of_le_of_ne htI.1 ht.1.symm, lt_of_le_of_ne htI.2 ht.2⟩
        obtain ⟨z, hz, hze⟩ := intermediate_value_Ioo' hlt.le hφc.continuousOn h1
        exact hthree x y z hxy (hy.2.trans_lt hz.1) (by linarith [hz.2, hx.1]) he
          (by rw [← he, hze]) ht.1 ht.2
    intro x hx y hy he
    rcases lt_trichotomy x y with hl | hl | hl
    · exact absurd he (key x hx y hy hl)
    · exact hl
    · exact absurd he.symm (key y hy x hx hl)
  have hinjR : InjOn φ (Icc θ₁ (θ₀ + 2 * π)) := by
    have key : ∀ x ∈ Icc θ₁ (θ₀ + 2 * π), ∀ y ∈ Icc θ₁ (θ₀ + 2 * π), x < y → φ x ≠ φ y := by
      intro x hx y hy hxy he
      have hyx : y < x + 2 * π := by linarith [hx.1, hy.2]
      by_cases ht : φ x = 0 ∨ φ x = 1
      · exact hend x y hxy hyx he ht
      · push Not at ht
        have htI := hφI x
        have h1 : φ x ∈ Ioo (φ θ₀) (φ θ₁) := by
          rw [hφ0, hφ1]
          exact ⟨lt_of_le_of_ne htI.1 ht.1.symm, lt_of_le_of_ne htI.2 ht.2⟩
        obtain ⟨z, hz, hze⟩ := intermediate_value_Ioo h01'.le hφc.continuousOn h1
        have hz' : φ (z + 2 * π) = φ x := by
          have := hφp z 1
          rw [Int.cast_one, one_mul] at this
          rw [this, hze]
        exact hthree x y (z + 2 * π) hxy (by linarith [hy.2, hz.1]) (by linarith [hz.2, hx.1]) he
          (by rw [← he, hz']) ht.1 ht.2
    intro x hx y hy he
    rcases lt_trichotomy x y with hl | hl | hl
    · exact absurd he (key x hx y hy hl)
    · exact hl
    · exact absurd he.symm (key y hy x hx hl)
  refine ⟨θ₀, θ₁, φ, h01', hlt, hφc, hφp, hφI, hφF, hφ0, hφ1, ?_, ?_⟩
  · refine hφc.continuousOn.strictMonoOn_of_injOn_Icc h01'.le ?_ hinjL
    rw [hφ0, hφ1]
    exact zero_le_one
  · refine hφc.continuousOn.strictAntiOn_of_injOn_Icc hlt.le ?_ hinjR
    rw [hfull, hφ1]
    exact zero_le_one

end ArcData

end IGBlueprint.PrintedP5
