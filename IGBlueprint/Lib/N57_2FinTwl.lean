import IGBlueprint.Lib.N57_2FinTwr

/-!
# Node 57.2: a sequence of finer data

`limit_kernels`: `Z` is on the event `S n` a function of `F n` and `Zb n (G n)`, where `G n` is independent of `F n` with law `ν n`, and `κb n` is a
conditional law for `ν n` given `Zb n`. The conditional laws given these data average to the conditional law given `Z`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y G' Y' : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace G'] [StandardBorelSpace G'] [Nonempty G'] [MeasurableSpace Y'] [StandardBorelSpace Y'] [Nonempty Y']

/-- The conditional law of one further observation, with its properties at a point. -/
structure Aver (P : Measure Ω) (Z : Ω → Y) (S : Set Ω) (F : Ω → X) (G : Ω → G') (Zb : G' → Y') (κb : Y' → Measure G')
    (κ : Y → Measure Ω) (N : Ω → Measure Ω) : Prop where
  prob : ∀ ω, IsProbabilityMeasure (N ω)
  meas : ∀ A, MeasurableSet A → Measurable fun ω => N ω A
  aver : ∀ᵐ ω ∂P, ∀ A, MeasurableSet A → ∫⁻ ω', N ω' A ∂κ (Z ω) = κ (Z ω) A
  null : ∀ p : Ω → Prop, (∀ᵐ ω ∂P, p ω) → ∀ᵐ ω ∂P, ∀ᵐ ω' ∂N ω, p ω'
  fib : ∀ᵐ ω ∂P, ω ∈ S → AEMeasurable G (N ω) ∧ (N ω).map G = κb (Zb (G ω)) ∧ ∀ᵐ ω' ∂N ω, ω' ∈ S ∧ F ω' = F ω ∧ Zb (G ω') = Zb (G ω)

theorem aver_of {Z : Ω → Y} (hZ : Measurable Z) {S : Set Ω} (hS : NullMeasurableSet S P) {F : Ω → X} {G : Ω → G'} {ν : Measure G'} [IsProbabilityMeasure ν]
    (hg : Given (P.restrict S) F G fun _ => ν) {Zb : G' → Y'} {κb : Y' → Measure G'} (hb : Given ν Zb id κb)
    {ψ : X × Y' → Y} (hψ : ∀ᵐ ω ∂P, ω ∈ S → Z ω = ψ (F ω, Zb (G ω))) :
    ∃ N, Aver P Z S F G Zb κb (fun z => condDistrib (id : Ω → Ω) Z P z) N := by
  classical
  obtain ⟨S', hSS, hS', hSe⟩ := hS.exists_measurable_superset_ae_eq
  obtain ⟨hF, hG, -, -, hr⟩ := hg
  obtain ⟨hZb, -, hκ, hκp, hκr⟩ := hb
  have hSm := hSe.mem_iff
  have hac : ∀ {p : G' → Prop}, (∀ᵐ y ∂ν, p y) → ∀ᵐ ω ∂P.restrict S, p (G ω) := fun hp => by
    refine ae_of_ae_map hG (Measure.AbsolutelyContinuous.ae_le (μ := (P.restrict S).map G) (ν := ν) (Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_) hp)
    rw [Measure.map_apply_of_aemeasurable hG hB]
    have h1 := hr univ B MeasurableSet.univ hB
    simp only [mem_univ, true_and] at h1
    show (P.restrict S) {ω | G ω ∈ B} = 0
    rw [h1, h0]; simp
  -- measurable versions
  set F1 := hF.mk F
  set G1 := hG.mk G
  set Z1 := hZb.mk Zb
  have hF1 : Measurable F1 := hF.measurable_mk
  have hG1 : Measurable G1 := hG.measurable_mk
  have hZ1 : Measurable Z1 := hZb.measurable_mk
  have hFG : ∀ᵐ ω ∂P, ω ∈ S → F ω = F1 ω ∧ G ω = G1 ω ∧ Zb (G ω) = Z1 (G ω) :=
    (ae_restrict_iff'₀ hS).1 (by filter_upwards [hF.ae_eq_mk, hG.ae_eq_mk, hac hZb.ae_eq_mk] with ω a b c using ⟨a, b, c⟩)
  -- the kernel of the plain law
  let κ1 : Y' → Measure G' := hκ.mk κb
  have hκ1 : Measurable κ1 := hκ.measurable_mk
  have hκe : ∀ᵐ y ∂ν, κb (Zb y) = κ1 (Zb y) := ae_of_ae_map hZb hκ.ae_eq_mk
  have hκq : ∀ᵐ y ∂ν, IsProbabilityMeasure (κb (Zb y)) := ae_of_ae_map hZb hκp
  have hU : MeasurableSet {y : Y' | κ1 y univ = 1} := (Measure.measurable_coe MeasurableSet.univ).comp hκ1 (measurableSet_singleton (1 : ℝ≥0∞))
  let ρ0 : Kernel Y' G' := Kernel.piecewise hU ⟨κ1, hκ1⟩ (Kernel.const Y' ν)
  have hρ0 : IsMarkovKernel ρ0 := ⟨fun y => by
    by_cases h : κ1 y univ = 1
    · have : ρ0 y = κ1 y := by show Kernel.piecewise hU _ _ y = _; rw [Kernel.piecewise_apply, ite_eq_left (show y ∈ {y : Y' | κ1 y univ = 1} from h)]; rfl
      rw [this]; exact ⟨h⟩
    · have : ρ0 y = ν := by show Kernel.piecewise hU _ _ y = _; rw [Kernel.piecewise_apply, ite_eq_right (show y ∉ {y : Y' | κ1 y univ = 1} from h)]; rfl
      rw [this]; infer_instance⟩
  have hρe : ∀ᵐ y ∂ν, ρ0 (Z1 y) = κb (Zb y) := by
    filter_upwards [hκe, hκq, hZb.ae_eq_mk] with y a b c
    have c' : Zb y = Z1 y := c
    have h : κ1 (Z1 y) univ = 1 := by rw [← c', ← a]; exact b.1
    show Kernel.piecewise hU _ _ (Z1 y) = _
    rw [Kernel.piecewise_apply, ite_eq_left (show Z1 y ∈ {y : Y' | κ1 y univ = 1} from h), a, ← c']; rfl
  -- the finer data
  let y0 : Y' := Classical.arbitrary Y'
  let x0 : X := Classical.arbitrary X
  let z0 : Y := Classical.arbitrary Y
  let T := Bool × X × Y' × Y
  let V : Ω → T := fun ω => if ω ∈ S' then (true, F1 ω, Z1 (G1 ω), z0) else (false, x0, y0, Z ω)
  have hV : Measurable V := Measurable.ite hS' (measurable_const.prodMk (hF1.prodMk ((hZ1.comp hG1).prodMk measurable_const)))
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk hZ)))
  have hVt : ∀ ω, ω ∈ S' → V ω = (true, F1 ω, Z1 (G1 ω), z0) := fun ω h => ite_eq_left h
  have hVf : ∀ ω, ω ∉ S' → V ω = (false, x0, y0, Z ω) := fun ω h => ite_eq_right h
  let D : Set T := {w | w.1 = true}
  have hD : MeasurableSet D := measurable_fst (measurableSet_singleton true)
  have hVD : ∀ ω, V ω ∈ D ↔ ω ∈ S' := fun ω => by
    by_cases h : ω ∈ S'
    · refine iff_of_true ?_ h; show (V ω).1 = true; rw [hVt ω h]
    · refine iff_of_false ?_ h; show ¬(V ω).1 = true; rw [hVf ω h]; simp
  have hVS : ∀ᵐ ω ∂P, V ω ∈ D ↔ ω ∈ S := hSm.mono fun ω h => (hVD ω).trans h
  let ρ : Kernel T G' := ρ0.comap (fun w : T => w.2.2.1) measurable_snd.snd.fst
  have hρ : IsMarkovKernel ρ := inferInstance
  let χ : T → Y := fun w => if w.1 = true then ψ (w.2.1, w.2.2.1) else w.2.2.2
  have hZV : ∀ᵐ ω ∂P, Z ω = χ (V ω) := by
    filter_upwards [hψ, hSm, hFG] with ω a b c
    by_cases h : ω ∈ S'
    · obtain ⟨c1, c2, c3⟩ := c (b.1 h)
      rw [hVt ω h]
      show _ = if true = true then ψ (F1 ω, Z1 (G1 ω)) else _
      rw [ite_eq_left rfl, a (b.1 h), c3, c1, c2]
    · rw [hVf ω h]; rfl
  -- the law of `G1` given the data on the event
  have hlaw : ∀ A B, MeasurableSet A → A ⊆ D → MeasurableSet B → P (V ⁻¹' A ∩ G1 ⁻¹' B) = ∫⁻ ω in V ⁻¹' A, ρ (V ω) B ∂P := by
    intro A B hA hAD hB
    let i : X × Y' → T := fun q => (true, q.1, q.2, z0)
    have hi : Measurable i := measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    let j : X × G' → T := fun q => i (q.1, Z1 q.2)
    have hj : Measurable j := hi.comp (measurable_fst.prodMk (hZ1.comp measurable_snd))
    have hpair : (P.restrict S).map (fun ω => (F1 ω, G1 ω)) = ((P.restrict S).map F1).prod ν := by
      refine Measure.ext_prod fun {A1 B1} h1 h2 => ?_
      rw [Measure.map_apply (hF1.prodMk hG1) (h1.prod h2), Measure.prod_prod, Measure.map_apply hF1 h1]
      have h3 := hr A1 B1 h1 h2
      rw [setLIntegral_const] at h3
      have h4 : (P.restrict S) ((fun ω => (F1 ω, G1 ω)) ⁻¹' A1 ×ˢ B1) = (P.restrict S) {ω | F ω ∈ A1 ∧ G ω ∈ B1} := by
        refine measure_congr ?_
        filter_upwards [hF.ae_eq_mk, hG.ae_eq_mk] with ω a b
        refine propext ?_
        show F1 ω ∈ A1 ∧ G1 ω ∈ B1 ↔ F ω ∈ A1 ∧ G ω ∈ B1
        rw [a, b]
      have h5 : (P.restrict S) (F1 ⁻¹' A1) = (P.restrict S) (F ⁻¹' A1) := by
        refine measure_congr ?_
        filter_upwards [hF.ae_eq_mk] with ω a
        refine propext ?_
        show F1 ω ∈ A1 ↔ F ω ∈ A1
        rw [a]
      rw [h4, h3, h5, mul_comm]
    have hr' : P.restrict S = P.restrict S' := (Measure.restrict_congr_set hSe).symm
    have hpre : V ⁻¹' A = S' ∩ (fun ω => (F1 ω, G1 ω)) ⁻¹' (j ⁻¹' A) := by
      ext ω
      by_cases h : ω ∈ S'
      · show V ω ∈ A ↔ _ ∧ j (F1 ω, G1 ω) ∈ A
        rw [hVt ω h]; exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩
      · exact iff_of_false (fun h1 => h ((hVD ω).1 (hAD h1))) fun h1 => h h1.1
    have hm : Measurable fun q : X × G' => ρ (j q) B := (ρ.measurable_coe hB).comp hj
    have hR : ∫⁻ ω in V ⁻¹' A, ρ (V ω) B ∂P = ∫⁻ q in j ⁻¹' A, ρ (j q) B ∂(((P.restrict S).map F1).prod ν) := by
      rw [← hpair, setLIntegral_map (hj hA) hm (hF1.prodMk hG1), hr', Measure.restrict_restrict ((hF1.prodMk hG1) (hj hA)), inter_comm, ← hpre]
      refine setLIntegral_congr_fun (hV hA) fun ω hω => ?_
      show ρ (V ω) B = ρ (j (F1 ω, G1 ω)) B
      rw [hVt ω ((hVD ω).1 (hAD hω))]
    have hL : P (V ⁻¹' A ∩ G1 ⁻¹' B) = (((P.restrict S).map F1).prod ν) (j ⁻¹' A ∩ Prod.snd ⁻¹' B) := by
      rw [← hpair, Measure.map_apply (hF1.prodMk hG1) ((hj hA).inter (measurable_snd hB)), hr', Measure.restrict_apply ((hF1.prodMk hG1) ((hj hA).inter (measurable_snd hB)))]
      congr 1
      rw [hpre]
      ext ω; constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨b, c⟩, a⟩
      · rintro ⟨⟨b, c⟩, a⟩; exact ⟨⟨a, b⟩, c⟩
    rw [hL, hR, Measure.prod_apply ((hj hA).inter (measurable_snd hB)), ← lintegral_indicator (hj hA),
      lintegral_prod _ (hm.indicator (hj hA)).aemeasurable]
    refine lintegral_congr fun x => ?_
    -- the plain law
    have hi' : Measurable fun y : Y' => i (x, y) := hi.comp (measurable_const.prodMk measurable_id)
    have hA2 : MeasurableSet {y : Y' | i (x, y) ∈ A} := hi' hA
    have h1 := hκr {y : Y' | i (x, y) ∈ A} B hA2 hB
    have hN2 : NullMeasurableSet (Zb ⁻¹' {y : Y' | i (x, y) ∈ A}) ν := hZb.nullMeasurableSet_preimage hA2
    have h2 : ν (Prod.mk x ⁻¹' (j ⁻¹' A ∩ Prod.snd ⁻¹' B)) = ν {ω | Zb ω ∈ {y : Y' | i (x, y) ∈ A} ∧ id ω ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hZb.ae_eq_mk] with y a
      refine propext ?_
      show i (x, Z1 y) ∈ A ∧ y ∈ B ↔ i (x, Zb y) ∈ A ∧ y ∈ B
      rw [a]
    rw [h2, h1, ← lintegral_indicator₀ hN2]
    refine lintegral_congr_ae ?_
    filter_upwards [hZb.ae_eq_mk, hρe] with y a b
    have a' : Zb y = Z1 y := a
    show indicator (Zb ⁻¹' {y : Y' | i (x, y) ∈ A}) (fun ω => κb (Zb ω) B) y = indicator (j ⁻¹' A) (fun q => ρ (j q) B) (x, y)
    by_cases h : i (x, Zb y) ∈ A
    · rw [indicator_of_mem (show y ∈ Zb ⁻¹' {y : Y' | i (x, y) ∈ A} from h),
        indicator_of_mem (show (x, y) ∈ j ⁻¹' A from (by show i (x, Z1 y) ∈ A; rw [← a']; exact h))]
      show _ = ρ0 (Z1 y) B
      rw [b]
    · rw [indicator_of_notMem (show y ∉ Zb ⁻¹' {y : Y' | i (x, y) ∈ A} from h),
        indicator_of_notMem (show (x, y) ∉ j ⁻¹' A from (by show i (x, Z1 y) ∉ A; rw [← a']; exact h))]
  refine ⟨fun ω => condDistrib (id : Ω → Ω) V P (V ω), fun ω => inferInstance,
    fun A hA => ((condDistrib (id : Ω → Ω) V P).measurable_coe hA).comp hV, cond_tower hV hZ hZV, fun p hp => cond_ae hV hp, ?_⟩
  have hV2 : ∀ᵐ ω ∂P, ω ∈ S → V ω = (true, F ω, Zb (G ω), z0) := by
    filter_upwards [hSm, hFG] with ω b c h
    obtain ⟨c1, c2, c3⟩ := c h
    rw [hVt ω (b.2 h), c3, c1, c2]
  have hρV : ∀ᵐ ω ∂P, ω ∈ S → ρ (V ω) = κb (Zb (G ω)) := by
    have h1 := (ae_restrict_iff'₀ hS).1 (hac hρe)
    filter_upwards [h1, hV2, hFG] with ω a b c h
    rw [b h]
    show ρ0 (Zb (G ω)) = _
    rw [(c h).2.2]; exact a h |>.trans (by rw [(c h).2.2])
  filter_upwards [cond_map hV hG1 hD ρ hlaw, cond_fibre hV (P := P), cond_ae hV hV2, cond_ae hV hVS, cond_ae hV hFG, hV2, hVS, hρV]
    with ω a1 a2 a3 a4 a5 a6 a7 a8 h
  have hS2 : ∀ᵐ ω' ∂condDistrib (id : Ω → Ω) V P (V ω), ω' ∈ S := by
    filter_upwards [a2, a4] with ω' b1 b2
    rw [b1] at b2; exact b2.1 (a7.2 h)
  have hG2 : G =ᵐ[condDistrib (id : Ω → Ω) V P (V ω)] G1 := by filter_upwards [hS2, a5] with ω' b1 b2 using (b2 b1).2.1
  refine ⟨hG1.aemeasurable.congr hG2.symm, ?_, ?_⟩
  · rw [Measure.map_congr hG2, a1 (a7.2 h), a8 h]
  · filter_upwards [a2, a3, hS2] with ω' b1 b2 b3
    rw [b2 b3, a6 h] at b1
    exact ⟨b3, congrArg (fun w : T => w.2.1) b1, congrArg (fun w : T => w.2.2.1) b1⟩

/-- **The limit**: if the laws `N n` average to `μ` and give the event the value `c` for large `n`, then `μ` does. -/
theorem lim_const {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ → Ω → Measure Ω} (hp : ∀ n ω, IsProbabilityMeasure (N n ω)) {A : Set Ω}
    (hm : ∀ n, Measurable fun ω => N n ω A) (ha : ∀ n, ∫⁻ ω, N n ω A ∂μ = μ A) {c : ℝ≥0∞} (hc : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, N n ω A = c) : μ A = c := by
  have h1 : Tendsto (fun n => ∫⁻ ω, N n ω A ∂μ) atTop (𝓝 (∫⁻ _, c ∂μ)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => 1) hm (fun n => ae_of_all _ fun ω => (hp n ω).measure_univ ▸ measure_mono (subset_univ A)) (by simp)
      (hc.mono fun ω h => tendsto_const_nhds.congr' (h.mono fun n hn => hn.symm))
  simp only [ha, lintegral_const, measure_univ, mul_one] at h1
  exact tendsto_nhds_unique tendsto_const_nhds h1

/-- A smaller event, known from the first observation, and less data. -/
theorem given_sub {X0 : Type} [MeasurableSpace X0] {D S : Set Ω} (hD : NullMeasurableSet D P) {F : Ω → X0} {G : Ω → G'} {ν : Measure G'} [IsProbabilityMeasure ν]
    (hg : Given (P.restrict D) F G fun _ => ν) {ρ : X0 → X} (hρ : Measurable ρ) {E : Set X} (hE : MeasurableSet E)
    (hS : ∀ ω, ω ∈ S ↔ ω ∈ D ∧ ρ (F ω) ∈ E) : Given (P.restrict S) (fun ω => ρ (F ω)) G (fun _ => ν) ∧ NullMeasurableSet S P := by
  obtain ⟨hF, hG, -, -, hr⟩ := hg
  have hF' : AEMeasurable (fun ω => ρ (F ω)) (P.restrict D) := hρ.comp_aemeasurable hF
  have e : S = D ∩ (fun ω => ρ (F ω)) ⁻¹' E := by ext ω; exact hS ω
  have hN : NullMeasurableSet ((fun ω => ρ (F ω)) ⁻¹' E) (P.restrict D) := hF'.nullMeasurableSet_preimage hE
  have hSn : NullMeasurableSet S P := by
    obtain ⟨T, -, hT, h1⟩ := hN.exists_measurable_superset_ae_eq
    refine (hT.nullMeasurableSet.inter hD).congr ?_
    filter_upwards [(ae_restrict_iff'₀ hD).1 h1.mem_iff] with ω a
    refine propext ?_
    show ω ∈ T ∧ ω ∈ D ↔ ω ∈ S
    rw [e]
    exact ⟨fun h => ⟨h.2, (a h.2).1 h.1⟩, fun h => ⟨(a h.1).2 h.2, h.1⟩⟩
  have hrs : P.restrict S = (P.restrict D).restrict ((fun ω => ρ (F ω)) ⁻¹' E) := by
    rw [Measure.restrict_restrict₀ hN, inter_comm, ← e]
  have hle : P.restrict S ≤ P.restrict D := by rw [hrs]; exact Measure.restrict_le_self
  refine ⟨⟨hF'.mono_measure hle, hG.mono_measure hle, aemeasurable_const, ae_of_all _ fun _ => inferInstance, fun A B hA hB => ?_⟩, hSn⟩
  have h1 := hr (ρ ⁻¹' (A ∩ E)) B (hρ (hA.inter hE)) hB
  rw [setLIntegral_const] at h1 ⊢
  rw [hrs, Measure.restrict_apply₀' hN, Measure.restrict_apply₀' hN]
  have e1 : {ω | ρ (F ω) ∈ A ∧ G ω ∈ B} ∩ (fun ω => ρ (F ω)) ⁻¹' E = {ω | F ω ∈ ρ ⁻¹' (A ∩ E) ∧ G ω ∈ B} := by
    ext ω; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [e1, h1]; rfl

end IGBlueprint.Lib.N57_2Fin
