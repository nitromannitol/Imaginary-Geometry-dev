import IGBlueprint.Lib.N27_5BankRay
import IGBlueprint.Lib.N27_5BankEsc
import IGBlueprint.Lib.N27_5BankResidual
import IGBlueprint.Lib.N27_5BankCompare
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N20_0RecordMeas
import IGBlueprint.Lib.N21_3CutNoise
import IGBlueprint.Lib.N26_6Base

/-! The unexplained part of the field has no trace on a bank chart of the past,
for almost every plane sample and every rational chart at once. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real NNReal Classical
open scoped N25Bank

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3

instance : Countable BankIndex := by
  refine Function.Injective.countable
    (f := fun i : BankIndex => (i.c, i.ρ, i.a, i.rot, i.sc)) ?_
  rintro ⟨c, ρ, a, rot, sc⟩ ⟨c', ρ', a', rot', sc'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1 h2 h3 h4 h5
  rfl

/-- A continuous path goes to zero at minus infinity exactly when it does so
along rational times. -/
theorem tendsto_atBot_zero_iff {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto f atBot (𝓝 0) ↔
      ∀ m : ℕ, ∃ N : ℕ, ∀ r : ℚ, (r : ℝ) < -(N : ℝ) → ‖f r‖ ≤ 1 / ((m : ℝ) + 1) := by
  constructor
  · intro h m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h1 := (Metric.tendsto_nhds.1 h) _ hpos
    obtain ⟨a, ha⟩ := eventually_atBot.1 h1
    obtain ⟨N, hN⟩ := exists_nat_ge (-a)
    refine ⟨N, fun r hr => ?_⟩
    have h2 := ha (r : ℝ) (by linarith)
    rw [dist_zero_right] at h2
    exact h2.le
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h m
    refine eventually_atBot.2 ⟨-(N : ℝ) - 1, fun t ht => ?_⟩
    rw [dist_zero_right]
    refine lt_of_le_of_lt ?_ hm
    have hcl : t ∈ closure (Iio (-(N : ℝ)) ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio
        (show t ∈ Iio (-(N : ℝ)) by rw [mem_Iio]; linarith)
    have hclosed : IsClosed {s : ℝ | ‖f s‖ ≤ 1 / ((m : ℝ) + 1)} :=
      isClosed_le hf.norm continuous_const
    refine closure_minimal ?_ hclosed hcl
    rintro s ⟨hs, r, rfl⟩
    exact hN r hs

theorem measurableSet_tendsto_atBot_zero {Ω : Type} [MeasurableSpace Ω] {η : Ω → ℝ → ℂ}
    (hη : ∀ x, Continuous (η x)) (hm : ∀ t, Measurable fun x => η x t) :
    MeasurableSet {x | Tendsto (η x) atBot (𝓝 0)} := by
  have h : {x | Tendsto (η x) atBot (𝓝 0)} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ r : ℚ, {x | (r : ℝ) < -(N : ℝ) → ‖η x r‖ ≤ 1 / ((m : ℝ) + 1)} := by
    ext x
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
    exact tendsto_atBot_zero_iff (hη x)
  rw [h]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun r => ?_
  by_cases hr : (r : ℝ) < -(N : ℝ)
  · have h1 : {x | (r : ℝ) < -(N : ℝ) → ‖η x r‖ ≤ 1 / ((m : ℝ) + 1)} =
        {x | ‖η x r‖ ≤ 1 / ((m : ℝ) + 1)} := by
      ext x; exact ⟨fun h => h hr, fun h _ => h⟩
    rw [h1]
    exact measurableSet_le (hm r).norm measurable_const
  · have h1 : {x | (r : ℝ) < -(N : ℝ) → ‖η x r‖ ≤ 1 / ((m : ℝ) + 1)} = univ := by
      ext x; exact ⟨fun _ => mem_univ _, fun _ h => absurd h hr⟩
    rw [h1]
    exact MeasurableSet.univ

theorem measurable_past (q : ℝ) : Measurable fun a : PlaneRay => a.past q := by
  refine measurable_pi_iff.2 fun s => ?_
  have h := N20_0.measurable_planeTuple
  have hU : Measurable fun a : PlaneRay => a.U := measurable_fst.comp h
  have hX : Measurable fun a : PlaneRay => a.X := measurable_fst.comp (measurable_snd.comp h)
  have hη : Measurable fun a : PlaneRay => a.η :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h))
  have h1 : Measurable fun a : PlaneRay => cis (a.U (min s q)) := by
    have hc : Measurable cis := by
      unfold cis
      fun_prop
    exact hc.comp ((measurable_pi_apply (min s q)).comp hU)
  exact h1.prodMk (((measurable_pi_apply (min s q)).comp hX).prodMk
    ((measurable_pi_apply (min s q)).comp hη))
theorem measurableSet_readSigma {Ω β : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {F : Ω → β} {T : Set β} (hT : MeasurableSet T) {A : Set Ω}
    (hA : MeasurableSet A) (h : ∀ᵐ x ∂P, x ∈ A ↔ F x ∈ T) : MeasurableSet[readSigma P F] A := by
  refine MeasurableSpace.measurableSet_generateFrom ⟨hA, F ⁻¹' T, ⟨T, hT, rfl⟩, ?_⟩
  filter_upwards [h] with x hx
  exact hx

/-- The pulled residual of a bank chart has no trace on the flat side, for a
continuous ray whose past is known to the conditioning `G`. -/
theorem ae_chart_residual_of {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : Ω → PlaneRay} (hm : Measurable r)
    (hrc : ∀ x, r x ∈ N20_0.planeCont) (q : ℚ) {G : MeasurableSpace Ω} (hGm : G ≤ mΩ)
    (hpast : ∀ S, MeasurableSet S → MeasurableSet[G] ((fun x => (r x).past q) ⁻¹' S))
    {V0 : Window} {Y : Ω → Fld V0}
    (hY : letI := mΩ; GreenGiven P G Y (fun _ => 0) (fun x => points V0 \ (r x).trace q))
    (hgood : ∀ᵐ x ∂P, Tendsto (r x).η atBot (𝓝 0) ∧ IsClosed ((r x).trace q))
    (z : ℂ) (i : BankIndex) (hsc : (0 : ℝ) < i.sc) (hz : z ∉ i.disk)
    (hdisk : ∀ w ∈ i.disk, w - z ∈ points V0) {T : Set Ω} (hT : MeasurableSet[G] T) :
    ∀ᵐ x ∂P, x ∈ T → qpt i.a ∈ i.disk \ pastSet (r x).η z q →
      bankChart (pastSet (r x).η z q)ᶜ 1 (bankMap (pastSet (r x).η z q) i) →
      Tendsto (fun n =>
        pullAdd (hCap 1) (fun w => bankMap (pastSet (r x).η z q) i w - z) (fun _ => 0) (Y x)
          (bankTest (hCap 1) (bumpIn (Ioo (1/2) 1)) n)) atTop (𝓝 0) := by
  letI : MeasurableSpace Ω := mΩ
  set G0 : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun x => (r x).past q) inferInstance with hG0
  letI : MeasurableSpace Ω := mΩ
  have hG0G : G0 ≤ G := by
    intro A hA
    obtain ⟨S, hS, rfl⟩ := hA
    exact hpast S hS
  -- the past, read measurably
  set H : Ω → ℝ → ℂ := fun x t => ((r x).past q t).2.2 with hH
  have hHc : ∀ x, Continuous (H x) := by
    intro x
    have h1 := (hrc x).1.2
    exact h1.comp (continuous_id.min continuous_const)
  have hHm : ∀ t, @Measurable Ω ℂ G0 _ fun x => H x t := by
    intro t
    have h1 : @Measurable Ω _ G0 _ (fun x => (r x).past q) := comap_measurable _
    exact measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply t).comp h1))
  set E0 : Set Ω := {x | Tendsto (H x) atBot (𝓝 0)} with hE0
  have hE0m : @MeasurableSet Ω G0 E0 := @measurableSet_tendsto_atBot_zero Ω G0 H hHc hHm
  set η : Ω → ℝ → ℂ := fun x t => if x ∈ E0 then H x t else 0 with hη
  have hηc : ∀ x, Continuous (η x) := by
    intro x
    by_cases h : x ∈ E0
    · simp only [hη, if_pos h]
      exact hHc x
    · simp only [hη, if_neg h]
      exact continuous_const
  have hη0 : ∀ x, Tendsto (η x) atBot (𝓝 0) := by
    intro x
    by_cases h : x ∈ E0
    · simp only [hη, if_pos h]
      exact h
    · simp only [hη, if_neg h]
      exact tendsto_const_nhds
  have hηm : ∀ t, @Measurable Ω ℂ G0 _ fun x => η x t := by
    intro t
    letI : MeasurableSpace Ω := G0
    have h0 : MeasurableSet {x : Ω | x ∈ E0} := hE0m
    exact Measurable.ite h0 (hHm t) measurable_const
  obtain ⟨g, E, hg, hE, hEg, hcov⟩ :=
    @exists_chart_data Ω G0 η hηc hη0 hηm z q i hsc hz
  set E2 : Set Ω := {x | qpt i.a ∈ i.disk \ pastSet (η x) z q} with hE2
  have hE2m : @MeasurableSet Ω G0 E2 := by
    by_cases ha : qpt i.a ∈ i.disk
    · have h := @measurableSet_disjoint_pastSet Ω G0 η hηc hηm z q {qpt i.a} isCompact_singleton
      have he : E2 = {x | ({qpt i.a} : Set ℂ) ⊆ (pastSet (η x) z q)ᶜ} := by
        ext x
        simp [hE2, ha]
      rw [he]
      exact h
    · have he : E2 = ∅ := by
        ext x
        simp [hE2, ha]
      rw [he]
      exact @MeasurableSet.empty Ω G0
  set A : Ω → Window := fun x => win (points V0 \ (r x).trace q) with hA
  have hAopen : ∀ᵐ x ∂P, points (A x) = points V0 \ (r x).trace q := by
    filter_upwards [hgood] with x h
    show interior (points V0 \ (r x).trace q) = points V0 \ (r x).trace q
    exact (V0.isOpen.sdiff h.2).interior_eq
  have hY' : GreenGiven P G Y (fun _ => 0) (points ∘ A) := by
    refine ⟨hY.1, hY.2.1, fun ψ => (hY.2.2 ψ).trans ?_⟩
    filter_upwards [hAopen] with x hx
    show _ = charGaussian _ (greenCov (points (A x)) ψ ψ)
    rw [hx]
  have hsame : ∀ᵐ x ∂P, pastSet (η x) z q = pastSet (r x).η z q := by
    filter_upwards [hgood] with x h
    have hHx : ∀ t, H x t = (r x).η (min t q) := fun t => rfl
    have hx0 : x ∈ E0 := by
      show Tendsto (H x) atBot (𝓝 0)
      refine h.1.congr' ?_
      filter_upwards [eventually_le_atBot (q : ℝ)] with t ht
      rw [hHx, min_eq_left ht]
    have h1 : (fun t => η x t + z) '' Iic (q : ℝ) = (fun t => (r x).η t + z) '' Iic (q : ℝ) := by
      refine image_congr fun t ht => ?_
      simp only [hη, if_pos hx0]
      rw [hHx, min_eq_left ht]
    unfold pastSet
    rw [h1]
  set f : Ω → ℂ → ℂ := fun x w => g x w - z with hf
  have hfm : @Measurable Ω (ℂ → ℂ) G _ f := by
    refine @measurable_pi_lambda Ω ℂ (fun _ => ℂ) G _ f fun w => ?_
    have h1 : @Measurable Ω ℂ G0 _ fun x => g x w := (measurable_pi_apply w).comp hg
    exact (h1.mono hG0G le_rfl).sub_const z
  set E1 : Set Ω := E ∩ E2 ∩ T with hE1
  have hE1m : MeasurableSet[G] E1 :=
    MeasurableSet.inter (MeasurableSet.inter (hG0G _ hE) (hG0G _ hE2m)) hT
  have hchart : ∀ᵐ x ∂P, x ∈ E1 → BankChartHyp[points (A x), (1 : ℝ), f x] := by
    filter_upwards [hAopen, hsame, hgood] with x hx hs h hxE
    obtain ⟨⟨h0, hd, hi, hm, hesc⟩, heq⟩ := hEg x hxE.1.1
    have hanch : qpt i.a ∈ i.disk \ pastSet (η x) z q := hxE.1.2
    have hdisk' := (bankMap_conformal (K := pastSet (η x) z q) isClosed_closure
      (isPreconnected_pastSet (hηc x) (hη0 x) z q) (subset_closure (mem_insert _ _)) i hsc hz
      hanch).2.2
    have hV : ∀ w ∈ halfDisk 1, g x w - z ∈ points V0 := by
      intro w hw
      rw [heq hw]
      exact hdisk _ (connectedComponentIn_subset _ _ (hdisk' hw)).1
    rw [hs] at hm hesc
    rw [hx]
    refine ⟨h0, hd.sub_const z, fun a ha b hb hab => hi ha hb (sub_left_inj.1 hab),
      fun w hw => ⟨hV w hw, fun hmem => hm hw ?_⟩, ?_⟩
    · refine subset_closure ?_
      rcases hmem with h0' | ⟨t, ht, htw⟩
      · refine Or.inl ?_
        have h2 : g x w - z = 0 := h0'
        exact sub_eq_zero.1 h2
      · refine Or.inr ⟨t, ht, ?_⟩
        show (r x).η t + z = g x w
        have h2 : (r x).η t = g x w - z := htw
        rw [h2]; ring
    intro t ht L hL hLc
    have hpast : pastSet (r x).η z q ⊆ (fun w => w + z) '' (r x).trace q := by
      refine closure_minimal ?_ ((Homeomorph.addRight z).isClosedMap _ h.2)
      refine insert_subset ⟨0, mem_insert _ _, zero_add z⟩ ?_
      rintro _ ⟨s, hs', rfl⟩
      exact ⟨_, mem_insert_of_mem _ ⟨s, hs', rfl⟩, rfl⟩
    have hL' : (fun w => w + z) '' L ⊆ (pastSet (r x).η z q)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩ hmem
      obtain ⟨u, hu, huv⟩ := hpast hmem
      have h2 : u = v := add_right_cancel huv
      exact (hL hv).2 (h2 ▸ hu)
    have hLc' : IsCompact ((fun w => w + z) '' L) := hLc.image (continuous_id.add continuous_const)
    filter_upwards [hesc t ht _ hL' hLc'] with w hw hmem
    exact hw ⟨_, hmem, sub_add_cancel _ _⟩
  have hb := N26_6.bumpIn_spec
  have hres := ae_bankTest_pull (P := P) (G := G) hGm (V := V0) (A := A) (Y := Y)
    (f := f) hY' (fun x => interior_subset.trans sdiff_subset) hfm hE1m hchart
    (ψ := bumpIn (Ioo (1/2) 1))
    hb.1 hb.2.1 (hb.2.2.1.trans (Ioo_subset_Ioo (by norm_num) le_rfl))
  filter_upwards [hres, hsame] with x hx hs hTx hanch hbc
  have hbc' : qpt i.a ∈ i.disk \ pastSet (η x) z q := by
    rw [hs]; exact hanch
  have hxE : x ∈ E := by
    refine hcov x hbc' ?_
    intro t ht L hL hLc
    rw [hs] at hL ⊢
    exact hbc.2.2.2.2 t ht L hL hLc
  have heq := (hEg x hxE).2
  rw [hs] at heq
  refine (hx ⟨⟨hxE, hbc'⟩, hTx⟩).congr fun n => ?_
  have h1 : points (hCap 1) = halfDisk 1 := (N26_2.isOpen_halfDisk 1).interior_eq
  rw [N29_1.pullAdd_eqOn (V := hCap 1) (f := f x)
    (f' := fun w => bankMap (pastSet (r x).η z q) i w - z) (g := (0 : ℂ → ℝ))
    (g' := fun _ => 0)
    (fun w hw => by
      rw [h1] at hw
      show g x w - z = bankMap (pastSet (r x).η z q) i w - z
      rw [heq hw]) (fun _ _ => rfl) (Y x)]

theorem ae_chart_residual {p : Seed} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : Ω → PlaneRay} (he : AEMeasurable e P)
    (hgood : ∀ᵐ x ∂P, GoodRay (e x)) (q : ℚ) {Y : Ω → PlaneField}
    (hY : GreenGiven P (readSigma P (fun x => (e x).record p.ρ q)) Y (fun _ => 0)
      (fun x => (e x).outside q))
    (z : ℂ) (i : BankIndex) (hsc : (0 : ℝ) < i.sc) (hz : z ∉ i.disk) :
    ∀ᵐ x ∂P, qpt i.a ∈ i.disk \ pastSet (e x).η z q →
      bankChart (pastSet (e x).η z q)ᶜ 1 (bankMap (pastSet (e x).η z q) i) →
      Tendsto (fun n =>
        pullAdd (hCap 1) (fun w => bankMap (pastSet (e x).η z q) i w - z) (fun _ => 0) (Y x)
          (bankTest (hCap 1) (bumpIn (Ioo (1/2) 1)) n)) atTop (𝓝 0) := by
  set r : Ω → PlaneRay := fun x => N20_0.planeContinuous (he.mk e x) with hr
  have hm : Measurable r := N20_0.measurable_planeContinuous.comp he.measurable_mk
  have hee : ∀ᵐ x ∂P, r x = e x := by
    filter_upwards [he.ae_eq_mk, hgood] with x h1 h2
    show N20_0.planeContinuous (he.mk e x) = e x
    rw [← h1]
    exact planeContinuous_eq_of_admissible h2.adm
  have hGm : readSigma P (fun x => (e x).record p.ρ q) ≤ mΩ :=
    MeasurableSpace.generateFrom_le fun A hA => hA.1
  have hpast : ∀ S, MeasurableSet S →
      MeasurableSet[readSigma P (fun x => (e x).record p.ρ q)]
        ((fun x => (r x).past q) ⁻¹' S) := by
    intro S hS
    refine measurableSet_readSigma (T := (fun rr => rr.2.1) ⁻¹' S)
      ((measurable_fst.comp measurable_snd) hS) (((measurable_past q).comp hm) hS) ?_
    filter_upwards [hee] with x hx
    show (r x).past q ∈ S ↔ (e x).past q ∈ S
    rw [hx]
  have hY' : GreenGiven P (readSigma P (fun x => (e x).record p.ρ q)) Y (fun _ => 0)
      (fun x => points ⊤ \ (r x).trace q) := by
    refine ⟨hY.1, hY.2.1, fun ψ => (hY.2.2 ψ).trans ?_⟩
    filter_upwards [hee] with x hx
    have h1 : points (⊤ : Window) \ (r x).trace q = (e x).outside q := by
      rw [hx]
      show (univ : Set ℂ) \ (e x).trace q = ((e x).trace q)ᶜ
      exact (compl_eq_univ_diff _).symm
    rw [h1]
  have hres := ae_chart_residual_of (P := P) hm (fun x => N20_0.planeContinuous_cont _) q hGm
    hpast (V0 := (⊤ : Window)) hY'
    (by
      filter_upwards [hee, hgood] with x hx h
      rw [hx]
      exact ⟨h.log.zero, (h.compact_trace q).isClosed⟩)
    z i hsc hz (fun _ _ => mem_univ _) (T := univ) MeasurableSet.univ
  filter_upwards [hres, hee] with x h hx
  rw [hx] at h
  exact h (mem_univ x)

end IGBlueprint.Lib.N27_5
