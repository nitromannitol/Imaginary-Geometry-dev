import IGBlueprint.Lib.N79_1DlvSur
import IGBlueprint.Lib.N8_2Chain
import IGBlueprint.Lib.GaTransport79

/-!
# `TowerStep` of 79.1, the measure theory

`sep`: an event which is a function of `B` off a null set is an event of `B` (disjoint analytic images). `given_ext`: the law given `B` is the law given any `Z` which
is a function of `B`. `tower`: if `F` is a function of `B` on `H`, the law given `B` on `H` is, for almost every value of `F`, the law given `B` in the law given `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Dmh

open IGBlueprint

section
variable {Ω Y Z X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Z] [MeasurableSpace X]

/-- **An event which is a function of `B` is an event of `B`.** -/
theorem sep {μ : Measure Ω} {B : Ω → Y} (hB : AEMeasurable B μ) {U S : Set Ω} (hU : NullMeasurableSet U μ) (hS : ∀ᵐ h ∂μ, h ∈ S)
    (det : ∀ h ∈ S, ∀ h' ∈ S, B h = B h' → h ∈ U → h' ∈ U) : ∃ V, MeasurableSet V ∧ ∀ᵐ h ∂μ, h ∈ U ↔ B h ∈ V := by
  obtain ⟨U', -, mU, eU⟩ := hU.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ h ∂μ, h ∈ S ∧ B h = hB.mk B h ∧ (h ∈ U' ↔ h ∈ U) := by
    filter_upwards [hS, hB.ae_eq_mk, eU.mem_iff] with h a b c
    exact ⟨a, b, c⟩
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have good : ∀ h, h ∉ N → h ∈ S ∧ B h = hB.mk B h ∧ (h ∈ U' ↔ h ∈ U) := fun h hh => by
    by_contra hc
    exact hh (hN hc)
  let _ := upgradeStandardBorel Y
  have a1 : AnalyticSet (hB.mk B '' (Nᶜ ∩ U')) := (mN.compl.inter mU).analyticSet_image hB.measurable_mk
  have a2 : AnalyticSet (hB.mk B '' (Nᶜ \ U')) := (mN.compl.diff mU).analyticSet_image hB.measurable_mk
  obtain ⟨V, v1, v2, mV⟩ := a1.measurablySeparable a2 (by
    rw [disjoint_left]
    rintro _ ⟨h, ⟨hh, hu⟩, rfl⟩ ⟨h', ⟨hh', hu'⟩, e⟩
    obtain ⟨s, b, c⟩ := good h hh
    obtain ⟨s', b', c'⟩ := good h' hh'
    exact hu' (c'.2 (det h s h' s' (by rw [b, b', e]) (c.1 hu))))
  refine ⟨V, mV, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with h hh
  obtain ⟨-, b, c⟩ := good h hh
  constructor
  · intro hu
    rw [b]; exact v1 ⟨h, ⟨hh, c.2 hu⟩, rfl⟩
  · intro hv
    by_contra hu
    rw [b] at hv
    exact disjoint_left.1 v2 ⟨h, ⟨hh, fun h' => hu (c.1 h')⟩, rfl⟩ hv

/-- **More is known, but nothing new.** -/
theorem given_ext {ρ : Measure Ω} {B : Ω → Y} {G : Ω → X} {K : Y → Measure X} (h : Given ρ B G K) {W : Ω → Z} (hW : AEMeasurable W ρ) {π : Z → Y}
    (hπ : Measurable π) (hr : ∀ ω, π (W ω) = B ω) {S : Set Ω} (hS : ∀ᵐ h ∂ρ, h ∈ S) (det : ∀ h ∈ S, ∀ h' ∈ S, B h = B h' → W h = W h') :
    Given ρ W G (K ∘ π) := by
  have e : (ρ.map W).map π = ρ.map B := by
    rw [AEMeasurable.map_map_of_aemeasurable hπ.aemeasurable hW]
    exact congrArg (ρ.map ·) (funext hr)
  refine ⟨hW, h.2.1, ?_, ?_, fun A T hA hT => ?_⟩
  · have h3 := h.2.2.1
    rw [← e] at h3
    exact h3.comp_measurable hπ
  · have h4 := h.2.2.2.1
    rw [← e] at h4
    exact ae_of_ae_map hπ.aemeasurable h4
  · obtain ⟨V, mV, hV⟩ := sep h.1 (hW.nullMeasurableSet_preimage hA) hS (fun a ha b hb h1 h2 => by
      show W b ∈ A
      rw [← det a ha b hb h1]; exact h2)
    have e1 : ρ {ω | W ω ∈ A ∧ G ω ∈ T} = ρ {ω | B ω ∈ V ∧ G ω ∈ T} := by
      refine measure_congr (hV.mono fun ω hω => propext ?_)
      exact and_congr_left' hω
    rw [e1, h.2.2.2.2 V T mV hT]
    have e2 : (B ⁻¹' V : Set Ω) =ᵐ[ρ] W ⁻¹' A := hV.mono fun ω hω => propext hω.symm
    rw [setLIntegral_congr e2]
    exact lintegral_congr fun ω => by simp only [Function.comp_apply, hr]

/-- The conditional law on an event of the condition. -/
theorem given_on {ρ : Measure Ω} {B : Ω → Y} {G : Ω → X} {K : Y → Measure X} (h : Given ρ B G K) {U S : Set Ω} (hU : NullMeasurableSet U ρ)
    (hS : ∀ᵐ h ∂ρ, h ∈ S) (det : ∀ h ∈ S, ∀ h' ∈ S, B h = B h' → h ∈ U → h' ∈ U) : Given (ρ.restrict U) B G K := by
  obtain ⟨V, mV, hV⟩ := sep h.1 hU hS det
  have e : (B ⁻¹' V : Set Ω) =ᵐ[ρ] U := hV.mono fun ω hω => propext hω.symm
  rw [← Measure.restrict_congr_set e]
  exact N8_2Chain.given_restrict_pre h mV

omit [StandardBorelSpace Ω] [StandardBorelSpace Y] in
theorem given_uni [StandardBorelSpace X] [Nonempty X] {ρ : Measure Ω} [IsFiniteMeasure ρ] {B : Ω → Y} {G : Ω → X} {K L : Y → Measure X}
    (h : Given ρ B G K) (h' : Given ρ B G L) : ∀ᵐ x ∂ρ.map B, K x = L x := by
  obtain ⟨κ, m1, e1, j1⟩ := N1_1.map_pair_eq_compProd h
  obtain ⟨η, m2, e2, j2⟩ := N1_1.map_pair_eq_compProd h'
  filter_upwards [e1, e2, Kernel.ae_eq_of_compProd_eq (j1.symm.trans j2)] with x a b c
  rw [← a, ← b, c]

omit [StandardBorelSpace Ω] [StandardBorelSpace Y] in
theorem given_img {ρ : Measure Ω} {B : Ω → Y} {K : Y → Measure Ω} (h : Given ρ B id K) {r : Ω → X} (hr : Measurable r) :
    Given ρ B r (fun x => (K x).map r) := by
  refine ⟨h.1, hr.aemeasurable, (Measure.measurable_map r hr).comp_aemeasurable h.2.2.1, ?_, fun A T hA hT => ?_⟩
  · filter_upwards [h.2.2.2.1] with x hx
    exact (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 hx
  · refine (h.2.2.2.2 A (r ⁻¹' T) hA (hr hT)).trans ?_
    simp only [Measure.map_apply hr hT]

/-- **Two conditional laws of one situation.** `B` and `C` determine each other where both are good. -/
theorem two_laws [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] {ν : Measure Ω} [IsFiniteMeasure ν] {B : Ω → Y} {C : Ω → Z} {H H₂ S : Set Ω}
    (mH : NullMeasurableSet H ν) (mH₂ : NullMeasurableSet H₂ ν) {K₁ : Y → Measure Ω} (h₁ : Given (ν.restrict H) B id K₁) {r : Ω → X} (hr : Measurable r)
    {K₂ : Z → Measure X} (h₂ : Given (ν.restrict H₂) C r K₂) (hS : ∀ᵐ h ∂ν, h ∈ S)
    (d1 : ∀ h ∈ S, ∀ h' ∈ S, h ∈ H → B h = B h' → C h = C h') (d2 : ∀ h ∈ S, ∀ h' ∈ S, h ∈ H₂ → C h = C h' → B h = B h')
    (b1 : ∀ h h', B h = B h' → h ∈ H → h' ∈ H) (b2 : ∀ h h', C h = C h' → h ∈ H₂ → h' ∈ H₂) :
    Given (ν.restrict (H ∩ H₂)) B id K₁ ∧ ∀ᵐ h ∂ν.restrict (H ∩ H₂), (K₁ (B h)).map r = K₂ (C h) := by
  have s1 : ∀ᵐ h ∂ν.restrict H, h ∈ S ∩ H := (ae_restrict_of_ae hS).and (ae_restrict_mem₀ mH)
  have s2 : ∀ᵐ h ∂ν.restrict H₂, h ∈ S ∩ H₂ := (ae_restrict_of_ae hS).and (ae_restrict_mem₀ mH₂)
  have s3 : ∀ᵐ h ∂ν.restrict (H ∩ H₂), h ∈ S ∩ (H ∩ H₂) := (ae_restrict_of_ae hS).and (ae_restrict_mem₀ (mH.inter mH₂))
  have g1 : Given (ν.restrict (H ∩ H₂)) B id K₁ := by
    have := given_on h₁ (U := H₂) (mH₂.mono_ac Measure.restrict_le_self.absolutelyContinuous) s1
      fun h hh h' hh' e hu => b2 h h' (d1 h hh.1 h' hh'.1 hh.2 e) hu
    rwa [Measure.restrict_restrict₀ (mH₂.mono_ac Measure.restrict_le_self.absolutelyContinuous), inter_comm] at this
  have g2 : Given (ν.restrict (H ∩ H₂)) C r K₂ := by
    have := given_on h₂ (U := H) (mH.mono_ac Measure.restrict_le_self.absolutelyContinuous) s2
      fun h hh h' hh' e hu => b1 h h' (d2 h hh.1 h' hh'.1 hh.2 e) hu
    rwa [Measure.restrict_restrict₀ (mH.mono_ac Measure.restrict_le_self.absolutelyContinuous)] at this
  refine ⟨g1, ?_⟩
  have mW : AEMeasurable (fun h => (B h, C h)) (ν.restrict (H ∩ H₂)) := g1.1.prodMk g2.1
  have k1 := given_ext (given_img g1 hr) mW measurable_fst (fun _ => rfl) s3 fun h hh h' hh' e => Prod.ext e (d1 h hh.1 h' hh'.1 hh.2.1 e)
  have k2 := given_ext g2 mW measurable_snd (fun _ => rfl) s3 fun h hh h' hh' e => Prod.ext (d2 h hh.1 h' hh'.1 hh.2.2 e) e
  exact ae_of_ae_map mW (given_uni k1 k2)

end

/-- **The tower property.** -/
theorem tower {Ω Y Λ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace Λ]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Λ} {K : Λ → Measure Ω} (hK : Given P F id K) {H S : Set Ω} (mH : NullMeasurableSet H P)
    {B : Ω → Y} {K₁ : Y → Measure Ω} (h₁ : Given (P.restrict H) B id K₁) (hS : ∀ᵐ h ∂P, h ∈ S)
    (det : ∀ h ∈ S, ∀ h' ∈ S, h ∈ H → h' ∈ H → B h = B h' → F h = F h') : ∀ᵐ J ∂P.map F, Given ((K J).restrict H) B id K₁ := by
  have s1 : ∀ᵐ h ∂P.restrict H, h ∈ S ∩ H := (ae_restrict_of_ae hS).and (ae_restrict_mem₀ mH)
  have mW : AEMeasurable (fun h => (B h, F h)) (P.restrict H) := h₁.1.prodMk hK.1.restrict
  have g := given_ext h₁ mW measurable_fst (fun _ => rfl) s1 fun h hh h' hh' e => Prod.ext e (det h hh.1 h' hh'.1 hh.2 hh'.2 e)
  obtain ⟨κ, m1, e1, j1⟩ := N1_1.map_pair_eq_compProd hK
  obtain ⟨κ₁, m2, e2, -⟩ := N1_1.map_pair_eq_compProd h₁
  obtain ⟨H', -, mH', eH⟩ := mH.exists_measurable_superset_ae_eq
  obtain ⟨B', mB', eB⟩ := h₁.1
  have good : ∀ᵐ ω ∂P, (ω ∈ H' ↔ ω ∈ H) ∧ (ω ∈ H → B ω = B' ω ∧ κ₁ (B ω) = K₁ (B ω)) := by
    filter_upwards [eH.mem_iff, (ae_restrict_iff'₀ mH).1 eB, (ae_restrict_iff'₀ mH).1 (ae_of_ae_map h₁.1 e2)] with ω a b c
    exact ⟨a, fun h => ⟨b h, c h⟩⟩
  have mBH : ∀ {A : Set Y}, MeasurableSet A → MeasurableSet (H' ∩ B' ⁻¹' A) := fun hA => mH'.inter (mB' hA)
  -- the two joint laws of the pair, as kernels of the coarse value
  let η : Kernel Ω (Y × Ω) := (Kernel.deterministic B' mB') ×ₖ (κ₁.comap B' mB')
  let m : Kernel Λ (Y × Ω) := (κ.restrict mH').map fun ω => (B' ω, ω)
  let m' : Kernel Λ (Y × Ω) := η ∘ₖ (κ.restrict mH')
  have mBi : Measurable fun ω => (B' ω, ω) := mB'.prodMk measurable_id
  have hm : ∀ J {A : Set Y} {T : Set Ω}, MeasurableSet A → MeasurableSet T → m J (A ×ˢ T) = κ J ((H' ∩ B' ⁻¹' A) ∩ T) := fun J A T hA hT => by
    rw [Kernel.map_apply _ mBi, Measure.map_apply mBi (hA.prod hT), Kernel.restrict_apply, Measure.restrict_apply (mBi (hA.prod hT))]
    congr 1; ext ω; simp only [mem_inter_iff, mem_preimage, mem_prod]; tauto
  have hm' : ∀ J {A : Set Y} {T : Set Ω}, MeasurableSet A → MeasurableSet T → m' J (A ×ˢ T) = ∫⁻ ω in H' ∩ B' ⁻¹' A, κ₁ (B' ω) T ∂κ J := fun J A T hA hT => by
    rw [Kernel.comp_apply' _ _ _ (hA.prod hT), Kernel.restrict_apply, inter_comm, ← Measure.restrict_restrict (mB' hA), ← lintegral_indicator (mB' hA)]
    refine lintegral_congr fun ω => ?_
    rw [Kernel.prod_apply, Measure.prod_prod, Kernel.deterministic_apply, Kernel.comap_apply, Measure.dirac_apply' _ hA]
    by_cases h : B' ω ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (show ω ∈ B' ⁻¹' A from h), Pi.one_apply, one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem (show ω ∉ B' ⁻¹' A from h), zero_mul]
  have heq : P.map F ⊗ₘ m = P.map F ⊗ₘ m' := by
    refine Measure.ext_prod₃ fun {D A T} hD hA hT => ?_
    have mP : AEMeasurable (fun ω => (F ω, id ω)) P := hK.1.prodMk aemeasurable_id
    have l1 : (P.map F ⊗ₘ m) (D ×ˢ A ×ˢ T) = P (F ⁻¹' D ∩ ((H' ∩ B' ⁻¹' A) ∩ T)) := by
      rw [Measure.compProd_apply_prod hD (hA.prod hT)]
      simp only [hm _ hA hT]
      rw [← Measure.compProd_apply_prod hD ((mBH hA).inter hT), ← j1, Measure.map_apply_of_aemeasurable mP (hD.prod ((mBH hA).inter hT))]
      rfl
    have mk : Measurable fun ω => κ₁ (B' ω) T := (κ₁.measurable_coe hT).comp mB'
    have l2 : (P.map F ⊗ₘ m') (D ×ˢ A ×ˢ T) = ∫⁻ ω in F ⁻¹' D ∩ (H' ∩ B' ⁻¹' A), κ₁ (B' ω) T ∂P := by
      rw [Measure.compProd_apply_prod hD (hA.prod hT)]
      simp only [hm' _ hA hT]
      have := Measure.setLIntegral_compProd (μ := P.map F) (κ := κ) (f := fun x : Λ × Ω => κ₁ (B' x.2) T) (mk.comp measurable_snd) hD (mBH hA)
      rw [← this, ← j1, ← lintegral_indicator (hD.prod (mBH hA)), lintegral_map' (Measurable.indicator (f := fun x : Λ × Ω => κ₁ (B' x.2) T) (mk.comp measurable_snd) (hD.prod (mBH hA))).aemeasurable mP,
        ← lintegral_indicator₀ ((hK.1.nullMeasurableSet_preimage hD).inter (mBH hA).nullMeasurableSet)]
      rfl
    rw [l1, l2]
    have h5 := g.2.2.2.2 (A ×ˢ D) T (hA.prod hD) hT
    have nW : NullMeasurableSet ((fun h => (B h, F h)) ⁻¹' (A ×ˢ D)) (P.restrict H) := mW.nullMeasurableSet_preimage (hA.prod hD)
    rw [Measure.restrict_apply₀' mH, Measure.restrict_restrict₀ nW] at h5
    have a1 : P (F ⁻¹' D ∩ ((H' ∩ B' ⁻¹' A) ∩ T)) = P ({ω | (B ω, F ω) ∈ A ×ˢ D ∧ id ω ∈ T} ∩ H) := by
      refine measure_congr (good.mono fun ω hω => propext ?_)
      show (F ω ∈ D ∧ (ω ∈ H' ∧ B' ω ∈ A) ∧ ω ∈ T) ↔ (((B ω ∈ A ∧ F ω ∈ D) ∧ ω ∈ T) ∧ ω ∈ H)
      by_cases h : ω ∈ H
      · rw [hω.1, (hω.2 h).1]; tauto
      · rw [hω.1]; tauto
    have a2 : (F ⁻¹' D ∩ (H' ∩ B' ⁻¹' A) : Set Ω) =ᵐ[P] ((fun h => (B h, F h)) ⁻¹' (A ×ˢ D) ∩ H : Set Ω) := by
      refine good.mono fun ω hω => propext ?_
      show (F ω ∈ D ∧ (ω ∈ H' ∧ B' ω ∈ A)) ↔ ((B ω ∈ A ∧ F ω ∈ D) ∧ ω ∈ H)
      by_cases h : ω ∈ H
      · rw [hω.1, (hω.2 h).1]; tauto
      · rw [hω.1]; tauto
    rw [a1, h5, setLIntegral_congr a2]
    refine lintegral_congr_ae ((ae_restrict_iff'₀ ((nullMeasurableSet_restrict mH).1 nW)).2 ?_)
    · filter_upwards [good] with ω hω h
      show K₁ (B ω) T = κ₁ (B' ω) T
      rw [← (hω.2 h.2).2, (hω.2 h.2).1]
  filter_upwards [Kernel.ae_eq_of_compProd_eq heq, e1, Root79Transport.ae_given hK good] with J q k gJ
  have pJ : IsProbabilityMeasure (K J) := k ▸ inferInstance
  have nH : NullMeasurableSet H (K J) := ⟨H', mH', gJ.mono fun ω h => propext h.1.symm⟩
  have gH : ∀ᵐ ω ∂(K J).restrict H, B ω = B' ω ∧ κ₁ (B ω) = K₁ (B ω) := (ae_restrict_iff'₀ nH).2 (gJ.mono fun ω h => h.2)
  have aB : AEMeasurable B ((K J).restrict H) := ⟨B', mB', gH.mono fun ω h => h.1⟩
  have aK : ∀ᵐ x ∂((K J).restrict H).map B, K₁ x = κ₁ x := by
    rw [Measure.map_congr aB.ae_eq_mk]
    refine AeFactor.ae_map_of_ae aB.measurable_mk ?_
    filter_upwards [gH, aB.ae_eq_mk] with ω a b
    rw [← b]; exact a.2.symm
  refine ⟨aB, aemeasurable_id, ⟨κ₁, κ₁.measurable, aK⟩, aK.mono fun x h => h ▸ inferInstance, fun A T hA hT => ?_⟩
  have h6 := congrArg (fun μ : Measure (Y × Ω) => μ (A ×ˢ T)) q
  simp only [hm J hA hT, hm' J hA hT] at h6
  rw [k] at h6
  rw [Measure.restrict_apply₀' nH, Measure.restrict_restrict₀ (aB.nullMeasurableSet_preimage hA)]
  have a1 : K J ({ω | B ω ∈ A ∧ id ω ∈ T} ∩ H) = K J ((H' ∩ B' ⁻¹' A) ∩ T) := by
    refine measure_congr (gJ.mono fun ω hω => propext ?_)
    show ((B ω ∈ A ∧ ω ∈ T) ∧ ω ∈ H) ↔ ((ω ∈ H' ∧ B' ω ∈ A) ∧ ω ∈ T)
    by_cases h : ω ∈ H
    · rw [hω.1, (hω.2 h).1]; tauto
    · rw [hω.1]; tauto
  have a2 : (H' ∩ B' ⁻¹' A : Set Ω) =ᵐ[K J] (B ⁻¹' A ∩ H : Set Ω) := by
    refine gJ.mono fun ω hω => propext ?_
    show (ω ∈ H' ∧ B' ω ∈ A) ↔ (B ω ∈ A ∧ ω ∈ H)
    by_cases h : ω ∈ H
    · rw [hω.1, (hω.2 h).1]; tauto
    · rw [hω.1]; tauto
  rw [a1, h6, setLIntegral_congr a2]
  refine lintegral_congr_ae ((ae_restrict_iff'₀ ((nullMeasurableSet_restrict nH).1 (aB.nullMeasurableSet_preimage hA))).2 ?_)
  filter_upwards [gJ] with ω hω h
  rw [← (hω.2 h.2).2, (hω.2 h.2).1]

end IGBlueprint.Lib.N79_1Dmh
