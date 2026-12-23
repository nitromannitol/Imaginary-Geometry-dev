import IGBlueprint.Laws

/-! 11.4, piece T: the general lemma for locality. Two points of one fibre of `π j` have a common partner in that
fibre, whose density is close to both, so their weighted references are close in total variation. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N11_4

/-- For one scale: a full set of points `z`, each close to almost every point of its fibre under the conditional law,
and that law depends only on `κ z` and `π z`. -/
private theorem partners {Z B K E : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace B] [MeasurableSpace K] [StandardBorelSpace K] [MeasurableSpace E] [StandardBorelSpace E]
    (lam : Measure Z) [IsFiniteMeasure lam] (κ : Z → K) (hκ : Measurable κ)
    (ν : Kernel K B) [IsFiniteKernel ν] (G : B × Z → ℝ≥0∞) (hG : Measurable G)
    (π : Z → E) (hπ : Measurable π) (δ : ℝ≥0∞)
    (h : ∀ᵐ k ∂lam.map κ, ∀ᵐ b ∂ν k, ∃ N : Set Z,
      (∀ᵐ z ∂(lam.map fun z => (κ z, z)).condKernel k, z ∈ N) ∧
      ∀ z ∈ N, ∀ t ∈ N, π z = π t → G (b, z) ≤ G (b, t) + δ) :
    ∃ c : Kernel (K × E) Z, IsMarkovKernel c ∧ ∀ᵐ z ∂lam, ∀ᵐ t ∂c (κ z, π z),
      ∀ᵐ b ∂ν (κ z), G (b, z) ≤ G (b, t) + δ ∧ G (b, t) ≤ G (b, z) + δ := by
  set J : Measure (K × Z) := lam.map fun z => (κ z, z) with hJ
  have hpair : Measurable fun z => (κ z, z) := hκ.prodMk measurable_id
  have : IsFiniteMeasure J := by rw [hJ]; infer_instance
  set ρ : Kernel K Z := J.condKernel with hρ
  set Λ : Measure K := lam.map κ with hΛ
  have hfst : J.fst = Λ := Measure.fst_map_prodMk hκ measurable_id
  have hdis : Λ ⊗ₘ ρ = J := by rw [← hfst]; exact J.disintegrate J.condKernel
  have hlam : ∀ P : Z → Prop, MeasurableSet {z | P z} → ((∀ᵐ z ∂lam, P z) ↔ ∀ᵐ k ∂Λ, ∀ᵐ z ∂ρ k, P z) := by
    intro P hP
    have hP' : MeasurableSet {q : K × Z | P q.2} := measurable_snd hP
    rw [← Measure.ae_compProd_iff hP', hdis, hJ, ae_map_iff hpair.aemeasurable hP']
  have hκk : ∀ᵐ k ∂Λ, ∀ᵐ z ∂ρ k, κ z = k := by
    have hm : MeasurableSet {q : K × Z | κ q.2 = q.1} :=
      measurableSet_eq_fun (hκ.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ q ∂J, κ q.2 = q.1 := by
      rw [hJ, ae_map_iff hpair.aemeasurable hm]
      exact Filter.Eventually.of_forall fun _ => rfl
    rw [← hdis] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have hemb : Measurable fun z => (π z, z) := hπ.prodMk measurable_id
  set η : Kernel K (E × Z) := ρ.map fun z => (π z, z) with hη
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.map ρ hemb
  set c : Kernel (K × E) Z := η.condKernel with hc
  have hηc : η.fst ⊗ₖ c = η := η.disintegrate η.condKernel
  have hηk : ∀ k, η k = (ρ k).map fun z => (π z, z) := fun k => Kernel.map_apply ρ hemb k
  have hfib : ∀ k (P : Z → Prop), MeasurableSet {z | P z} →
      ((∀ᵐ z ∂ρ k, P z) ↔ ∀ᵐ e ∂η.fst k, ∀ᵐ z ∂c (k, e), P z) := by
    intro k P hP
    have hP' : MeasurableSet {q : E × Z | P q.2} := measurable_snd hP
    rw [← Kernel.ae_compProd_iff hP', hηc, hηk, ae_map_iff hemb.aemeasurable hP']
  have hπe : ∀ k, ∀ᵐ e ∂η.fst k, ∀ᵐ z ∂c (k, e), π z = e := by
    intro k
    have hm : MeasurableSet {q : E × Z | π q.2 = q.1} :=
      measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
    have h1 : ∀ᵐ q ∂η k, π q.2 = q.1 := by
      rw [hηk, ae_map_iff hemb.aemeasurable hm]
      exact Filter.Eventually.of_forall fun _ => rfl
    rw [← hηc] at h1
    exact Kernel.ae_ae_of_ae_compProd h1
  set good : B → Z → Z → Prop := fun b z t => G (b, z) ≤ G (b, t) + δ ∧ G (b, t) ≤ G (b, z) + δ with hgood
  have hgm : ∀ {X : Type} [MeasurableSpace X] (b : X → B) (z t : X → Z), Measurable b → Measurable z →
      Measurable t → MeasurableSet {x | good (b x) (z x) (t x)} := by
    intro X _ b z t hb hz ht
    have h1 := hG.comp (hb.prodMk hz)
    have h2 := hG.comp (hb.prodMk ht)
    exact (measurableSet_le h1 (h2.add_const δ)).inter (measurableSet_le h2 (h1.add_const δ))
  set R : Z → Z → Prop := fun z t => ∀ᵐ b ∂ν (κ z), good b z t with hR
  have hRm : MeasurableSet {q : Z × Z | R q.1 q.2} := by
    have hS : MeasurableSet {x : (Z × Z) × B | ¬ good x.2 x.1.1 x.1.2} :=
      (hgm _ _ _ measurable_snd (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)).compl
    have h1 := Kernel.measurable_kernel_prodMk_left
      (κ := ν.comap (fun q : Z × Z => κ q.1) (hκ.comp measurable_fst)) hS
    refine (h1 (measurableSet_singleton 0)).congr ?_
    ext q
    simp only [hR, mem_preimage, mem_singleton_iff, mem_setOf_eq, Kernel.comap_apply, ae_iff]
    rfl
  refine ⟨c, inferInstance, ?_⟩
  have hTm : MeasurableSet {z | ∀ᵐ t ∂c (κ z, π z), R z t} := by
    have h1 := Kernel.measurable_kernel_prodMk_left (κ := c.comap (fun z => (κ z, π z)) (hκ.prodMk hπ)) hRm.compl
    refine (h1 (measurableSet_singleton 0)).congr ?_
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq, Kernel.comap_apply, ae_iff]
    rfl
  refine (hlam _ hTm).2 ?_
  filter_upwards [h, hκk] with k hk hkk
  refine (hfib k _ hTm).2 ?_
  set m : Kernel K (E × (Z × Z)) := η.fst ⊗ₖ (c ×ₖ c) with hm
  have hmk : ∀ P : E → Z → Z → Prop, MeasurableSet {q : E × (Z × Z) | P q.1 q.2.1 q.2.2} →
      (∀ᵐ e ∂η.fst k, ∀ᵐ q ∂(c (k, e)).prod (c (k, e)), P e q.1 q.2) →
      ∀ᵐ q ∂m k, P q.1 q.2.1 q.2.2 := by
    intro P hP h1
    rw [hm, Kernel.ae_compProd_iff hP]
    filter_upwards [h1] with e he
    rwa [Kernel.prod_apply]
  have h1 : ∀ᵐ b ∂ν k, ∀ᵐ q ∂m k, good b q.2.1 q.2.2 := by
    filter_upwards [hk] with b hb
    obtain ⟨N, hN, hNG⟩ := hb
    set N' := (toMeasurable (ρ k) Nᶜ)ᶜ with hN'
    have hN'm : MeasurableSet N' := (measurableSet_toMeasurable _ _).compl
    have hsub : N' ⊆ N := by
      intro z hz
      by_contra h
      exact hz (subset_toMeasurable _ _ h)
    have hfull : ∀ᵐ z ∂ρ k, z ∈ N' := by
      rw [ae_iff] at hN ⊢
      have : {a | a ∉ N'} = toMeasurable (ρ k) Nᶜ := by
        ext a; simp [hN']
      rw [this, measure_toMeasurable]
      exact hN
    refine hmk (fun _ z t => good b z t)
      (hgm _ _ _ measurable_const (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)) ?_
    filter_upwards [(hfib k (· ∈ N') hN'm).1 hfull, hπe k] with e heN heπ
    have h2 := heN.and heπ
    have h3 : MeasurableSet {q : Z × Z | good b q.1 q.2} :=
      hgm _ _ _ measurable_const measurable_fst measurable_snd
    refine (Measure.ae_prod_iff_ae_ae h3).2 ?_
    filter_upwards [h2] with z hz
    filter_upwards [h2] with t ht
    exact ⟨hNG z (hsub hz.1) t (hsub ht.1) (hz.2.trans ht.2.symm),
      hNG t (hsub ht.1) z (hsub hz.1) (ht.2.trans hz.2.symm)⟩
  have h2 : ∀ᵐ q ∂m k, ∀ᵐ b ∂ν k, good b q.2.1 q.2.2 := by
    refine (Measure.ae_ae_comm ?_).1 h1
    exact hgm _ _ _ measurable_fst (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  rw [hm] at h2
  have h3 := Kernel.ae_ae_of_ae_compProd h2
  filter_upwards [h3, (hfib k _ (measurableSet_eq_fun hκ measurable_const)).1 hkk, hπe k] with e he heκ heπ
  rw [Kernel.prod_apply] at he
  have h4 := Measure.ae_ae_of_ae_prod he
  filter_upwards [h4, heκ, heπ] with z hz hzκ hzπ
  rw [hzκ, hzπ]
  filter_upwards [hz] with t ht
  show ∀ᵐ b ∂ν (κ z), good b z t
  rw [hzκ]
  exact ht

/-- Words of the general lemma for locality (11.4, piece T), fibred over the data `κ` of `z` on
which the reference of the outer variable `b` depends (the cut points). -/
theorem fibred_common_partner {Z B K : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace B] [MeasurableSpace K] [StandardBorelSpace K]
    (lam : Measure Z) [IsFiniteMeasure lam] (κ : Z → K) (hκ : Measurable κ)
    (ν : Kernel K B) [IsFiniteKernel ν] (G : B × Z → ℝ≥0∞) (hG : Measurable G)
    (M : ℝ) (hM : ∀ p, G p ≤ ENNReal.ofReal M)
    {E : ℕ → Type} [∀ j, MeasurableSpace (E j)] [∀ j, StandardBorelSpace (E j)]
    (π : ∀ j, Z → E j) (hπ : ∀ j, Measurable (π j)) (hκπ : ∀ j z t, π j z = π j t → κ z = κ t)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (h : ∀ j, ∀ᵐ k ∂lam.map κ, ∀ᵐ b ∂ν k, ∃ N : Set Z,
      (∀ᵐ z ∂(lam.map fun z => (κ z, z)).condKernel k, z ∈ N) ∧
      ∀ z ∈ N, ∀ t ∈ N, π j z = π j t → G (b, z) ≤ G (b, t) + ENNReal.ofReal (ε j)) :
    ∃ T : Set Z, (∀ᵐ z ∂lam, z ∈ T) ∧ ∀ j, ∀ z ∈ T, ∀ t ∈ T, π j z = π j t →
      tv ((ν (κ z)).withDensity fun b => G (b, z)) ((ν (κ t)).withDensity fun b => G (b, t)) ≤
        2 * ε j * (ν (κ z)).real univ := by
  choose c hc hT using fun j => partners lam κ hκ ν G hG (π j) (hπ j) (ENNReal.ofReal (ε j)) (h j)
  refine ⟨{z | ∀ j, ∀ᵐ s ∂c j (κ z, π j z), ∀ᵐ b ∂ν (κ z),
      G (b, z) ≤ G (b, s) + ENNReal.ofReal (ε j) ∧ G (b, s) ≤ G (b, z) + ENNReal.ofReal (ε j)},
    ae_all_iff.2 hT, fun j z hz t ht he => ?_⟩
  have hk : κ t = κ z := (hκπ j z t he).symm
  have := hc j
  have h1 := hz j
  have h2 := ht j
  rw [hk, ← he] at h2
  obtain ⟨s, hzs, hts⟩ := (h1.and h2).exists
  rw [hk]
  set μ := ν (κ z) with hμ
  set d := ENNReal.ofReal (ε j) with hd
  have hGm : ∀ y, Measurable fun b => G (b, y) := fun y => hG.comp (measurable_id.prodMk measurable_const)
  have hle : ∀ (f g : B → ℝ≥0∞), Measurable g → (∀ᵐ b ∂μ, f b ≤ g b + d + d) → ∀ A, MeasurableSet A →
      μ.withDensity f A ≤ μ.withDensity g A + (d + d) * μ univ := by
    intro f g hg hfg A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA]
    calc ∫⁻ b in A, f b ∂μ ≤ ∫⁻ b in A, g b + (d + d) ∂μ :=
          lintegral_mono_ae (ae_restrict_of_ae (hfg.mono fun b hb => by rwa [add_assoc] at hb))
      _ = ∫⁻ b in A, g b ∂μ + (d + d) * μ A := by
          rw [lintegral_add_left hg, setLIntegral_const]
      _ ≤ _ := by gcongr; exact subset_univ _
  have hfin : ∀ y, ∀ A, μ.withDensity (fun b => G (b, y)) A ≠ ∞ := by
    intro y A
    have : IsFiniteMeasure (μ.withDensity fun b => G (b, y)) := by
      refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ?_ (lintegral_mono fun b => hM (b, y)))
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    exact measure_ne_top _ _
  have hup : ∀ᵐ b ∂μ, G (b, z) ≤ G (b, t) + d + d ∧ G (b, t) ≤ G (b, z) + d + d := by
    filter_upwards [hzs, hts] with b h3 h4
    exact ⟨h3.1.trans (add_le_add h4.2 le_rfl), h4.1.trans (add_le_add h3.2 le_rfl)⟩
  have hD : (d + d) * μ univ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
      (measure_ne_top _ _)
  have hDr : ((d + d) * μ univ).toReal = 2 * ε j * μ.real univ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hε j).le, measureReal_def]
    ring
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨A, hA, rfl⟩
  have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin t A, hD⟩)
    (hle _ _ (hGm t) (hup.mono fun b hb => hb.1) A hA)
  have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin z A, hD⟩)
    (hle _ _ (hGm z) (hup.mono fun b hb => hb.2) A hA)
  rw [ENNReal.toReal_add (hfin t A) hD, hDr] at h5
  rw [ENNReal.toReal_add (hfin z A) hD, hDr] at h6
  rw [abs_le]
  constructor <;> linarith

end IGBlueprint.Lib.N11_4
