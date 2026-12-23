import IGBlueprint.Lib.N28_2P3MeaInv

/-!
# Node 28.2, piece P3, step 4: from the fibres to the joint law

`meas_goal`: if given the past the curve is read from the field in all inlays which the past determines, then almost
surely it is read in all inlays of its own past. The parameters with an inlay (`exists_params`) are an arbitrary set,
but on this set the correctly read samples have a code which is measurable for the trace (`exists_reading_code`), so the
samples which are read wrongly are the trace of a measurable set of the joint space, and `ae_of_fibres` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N28_2P2c (exists_shadow exists_trace exists_family exists_launch_code)

/-- **The parameters with an inlay.** Off a null set they carry a measurable centre, and the discs in the domains are
measurable for the trace. -/
theorem exists_params {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {N : Nest} {T : Set Y}
    {V : T → Set ℂ} (hV : ∀ t, IsOpen (V t)) (hVm : MeasurableSet {q : T × ℂ | q.2 ∈ V q.1}) {C : Set (T × ℂ)}
    (hC : MeasurableSet C) (hC1 : ∀ a z z', (a, z) ∈ C → (a, z') ∈ C → z = z') :
    ∃ (P : Set Y) (e : P → T) (z : P → ℂ), (∀ t, (e t : Y) = t) ∧ Measurable z ∧
      (∀ p r, MeasurableSet {t | closedBall p r ⊆ V (e t)}) ∧
      (∀ t, (e t, z t) ∈ C ∧ ∃ B β, Inlay N (V (e t)) (z t) B β) ∧
      ∀ᵐ u ∂μ, ∀ (hT : u ∈ T) z B β, ((⟨u, hT⟩ : T), z) ∈ C → Inlay N (V ⟨u, hT⟩) z B β → u ∈ P := by
  have hrd : ∀ n, MeasurableSet {q : T × ℂ | q.2 ∈ N28_2P2.rd n} := fun n =>
    measurable_snd isClosed_closedBall.measurableSet
  choose M hM hMa using fun n => exists_shadow μ ((hrd n).inter hVm.compl)
  choose M' hM' hMa' using fun n => exists_shadow μ (hC.inter (hrd n))
  let good (x : Y) : Prop := (∀ n, ∀ h : x ∈ T, (∃ w, ((⟨x, h⟩ : T), w) ∈ {q : T × ℂ | q.2 ∈ N28_2P2.rd n} ∩
    {q : T × ℂ | q.2 ∈ V q.1}ᶜ) ↔ x ∈ M n) ∧ ∀ n, ∀ h : x ∈ T, (∃ w, ((⟨x, h⟩ : T), w) ∈ C ∩
    {q : T × ℂ | q.2 ∈ N28_2P2.rd n}) ↔ x ∈ M' n
  have hgood : ∀ᵐ x ∂μ, good x := (ae_all_iff.2 hMa).and (ae_all_iff.2 hMa')
  let P : Set Y := {x | ∃ h : x ∈ T, good x ∧ ∃ c B β, ((⟨x, h⟩ : T), c) ∈ C ∧ Inlay N (V ⟨x, h⟩) c B β}
  let e (t : P) : T := ⟨t.1, t.2.choose⟩
  have he : ∀ t : P, good t.1 ∧ ∃ c B β, (e t, c) ∈ C ∧ Inlay N (V (e t)) c B β := fun t => t.2.choose_spec
  choose hg c B₀ β₀ hcC hI using he
  have hWm : ∀ n, MeasurableSet {t : P | N28_2P2.rd n ⊆ V (e t)} := fun n => by
    have h1 : {t : P | N28_2P2.rd n ⊆ V (e t)} = (Subtype.val ⁻¹' M n)ᶜ := by
      ext t
      rw [mem_compl_iff, mem_preimage, ← (hg t).1 n (e t).2]
      exact ⟨fun h ⟨w, h1, h2⟩ => h2 (h h1), fun h w hw => by_contra fun h2 => h ⟨w, hw, h2⟩⟩
    rw [h1]
    exact (measurable_subtype_coe (hM n)).compl
  have hcm : Measurable c := measurable_of_rat fun n => by
    have h1 : {t : P | c t ∈ N28_2P2.rd n} = Subtype.val ⁻¹' M' n := by
      ext t
      rw [mem_preimage, ← (hg t).2 n (e t).2]
      exact ⟨fun h => ⟨c t, hcC t, h⟩, fun ⟨w, h1, h2⟩ => by
        show c t ∈ N28_2P2.rd n
        rw [hC1 _ _ _ (hcC t) h1]; exact h2⟩
    rw [h1]
    exact measurable_subtype_coe (hM' n)
  refine ⟨P, e, c, fun _ => rfl, hcm, meas_disc_of_rat (fun t => hV (e t)) hWm, fun t => ⟨hcC t, B₀ t, β₀ t, hI t⟩, ?_⟩
  filter_upwards [hgood] with u h1 hT z B β hz hB
  exact ⟨hT, h1, z, B, β, hz, hB⟩

/-- **The samples which are read correctly**, for a measurable family of domains with an inlay: one measurable set for
all inlays and all lifts of the arguments. -/
theorem exists_reading_code {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side) {N : Nest} (hN : N.valid) {P : Type}
    [MeasurableSpace P] {O : Window} {W : P → Set ℂ} {z₀ : P → ℂ} {f : P × ℂ → ℂ} (hf : Measurable f)
    (hW : ∀ t, IsOpen (W t) ∧ W t ⊆ H ∧ DifferentiableOn ℂ (fun z => f (t, z)) (W t) ∧
      InjOn (fun z => f (t, z)) (W t) ∧ MapsTo (fun z => f (t, z)) (W t) (points O))
    (hWm : ∀ p r, MeasurableSet {t | closedBall p r ⊆ W t}) (hz₀ : Measurable z₀)
    (hI : ∀ t, ∃ B β, Inlay N (W t) (z₀ t) B β) :
    ∃ A : Set (P × (Curve × Fld O)), MeasurableSet A ∧ ∀ (t : P) (B : ℂ → ℂ) (β α : ℂ → ℝ),
      Inlay N (W t) (z₀ t) B β → Lift H (fun w => f (t, B w)) α → ∀ (x : Curve) (g : Fld O), x.start = pt 0 →
      x.trace ⊆ closure half → (ReadsIn k m s N B (fun w => f (t, B w)) α x g ↔ (t, (x, g)) ∈ A) := by
  have hw := N4_6.ready_one s hm
  have hoH : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1
  obtain ⟨F, a, hF, ha, hFa⟩ := exists_family hN (fun t => (hW t).1) (fun t => (hW t).2.1) hWm hz₀ hI
  obtain ⟨S, E₀, hS, -, hSE⟩ := exists_launch_code hN k hF ha
  have hχ : Measurable fun q : P × ℂ => f (q.1, F q.1 q.2) := hf.comp (measurable_fst.prodMk hF)
  have hBV : ∀ (t : P) B β, Inlay N (W t) (z₀ t) B β → MapsTo B H (W t) := fun t B β hB w hw =>
    connectedComponentIn_subset _ _ (hB.bij.mapsTo hw)
  have hEq : ∀ (t : P) B β, Inlay N (W t) (z₀ t) B β → EqOn (fun w => f (t, B w)) (fun w => f (t, F t w)) H :=
    fun t B β hB w hw => by
      show f (t, B w) = f (t, F t w)
      rw [(hFa t B β hB).1 hw]
  have hd : ∀ t, DifferentiableOn ℂ (fun w => f (t, F t w)) H := fun t => by
    obtain ⟨B, β, hB⟩ := hI t
    exact ((hW t).2.2.1.comp hB.holo (hBV t B β hB)).congr (hEq t B β hB).symm
  have hi : ∀ t, InjOn (fun w => f (t, F t w)) H := fun t => by
    obtain ⟨B, β, hB⟩ := hI t
    exact ((hW t).2.2.2.1.comp hB.bij.injOn (hBV t B β hB)).congr (hEq t B β hB)
  have hO : ∀ t, MapsTo (fun w => f (t, F t w)) H (points O) := fun t => by
    obtain ⟨B, β, hB⟩ := hI t
    exact ((hW t).2.2.2.2.comp (hBV t B β hB)).congr (hEq t B β hB)
  obtain ⟨E, hE, hEc⟩ := exists_field_code (χ := fun t w => f (t, F t w)) hN hχ hd hi hO (chi k)
  have h1 : Measurable fun q : P × (Curve × Fld O) => (S (q.1, q.2.1), E (q.1, q.2.2)) :=
    (hS.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hE.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨_, h1 (measurableSet_goodPair hk hm s hN), fun t B β α hB hα x g hx0 hx => ?_⟩
  obtain ⟨h1, h2⟩ := hFa t B β hB
  have h3 := (hSE t (launchOf (.one s 0 m) B β) (hB.valid hN (hW t).2.1 hw) (h1.mono hoH)
    (h2.mono ((N4_1.middle_subset_outer hN).trans hoH))).1 x hx0 hx
  obtain ⟨κ, hκ⟩ := hEc t _ α (hEq t B β hB) hα
  show _ ↔ GoodPair k m s N (S (t, x), E (t, g))
  rw [h3, hκ g, goodPair_shift]
  exact Iff.rfl

/-- **Step 4. From the fibres to the joint law.** -/
theorem meas_goal {k : ℝ} : MeasGoal k := by
  intro Ω Y _ _ J _ y K O h c m s N T V f C hk hm hN _ hy hK _ hh hc hgeo hf hV hVm hC hC1 R hR
  obtain ⟨P, e, z₀, he, hz₀, hWm, hI, hP⟩ := exists_params (J.map y) (N := N) (fun t => (hV t).1) hVm hC hC1
  have hem : Measurable e := Measurable.subtype_mk (h := fun t => (e t).2) (by
    simp only [he]; exact measurable_subtype_coe)
  obtain ⟨A, hA, hAc⟩ := exists_reading_code hk hm s hN (O := O) (W := fun t => V (e t))
    (f := fun q : P × ℂ => f (e q.1, q.2)) (hf.comp ((hem.comp measurable_fst).prodMk measurable_snd))
    (fun t => hV (e t)) hWm hz₀ fun t => (hI t).2
  obtain ⟨D, hD, hDt⟩ := exists_trace hA.compl
  have hD₂ : MeasurableSet {q : Y × Ω | (q.1, (hc.mk c q.2, hh.mk h q.2)) ∈ D} :=
    (measurable_fst.prodMk ((hc.measurable_mk.comp measurable_snd).prodMk (hh.measurable_mk.comp measurable_snd))) hD
  have hall := hgeo.and (hc.ae_eq_mk.and hh.ae_eq_mk)
  filter_upwards [ae_of_fibres hK hD₂, hR, N27_1Fin.fibre_ae hK hall, hall, ae_of_ae_map hy hP]
    with x h1 h2 h3 h4 h5 hT z hz B β α hB hα
  let t : P := ⟨y x, h5 hT z B β hz hB⟩
  have het : (⟨y x, hT⟩ : T) = e t := Subtype.ext (he t).symm
  have h2' := h2 hT
  rw [het] at hB hα hz h2'
  have hzt : z = z₀ t := hC1 _ _ _ hz (hI t).1
  rw [hzt] at hB hz
  have key : (y x, x) ∉ {q : Y × Ω | (q.1, (hc.mk c q.2, hh.mk h q.2)) ∈ D} := h1 (by
    filter_upwards [h2', h3] with x' a1 a2 a3
    refine (hDt t _).2 a3 ?_
    rw [← a2.2.1, ← a2.2.2]
    exact (hAc t B β α hB hα _ _ a2.1.1 a2.1.2).1 (a1 _ hz B β α hB hα))
  rw [het]
  refine (hAc t B β α hB hα _ _ h4.1.1 h4.1.2).2 ?_
  have h6 : (t, (hc.mk c x, hh.mk h x)) ∈ A := not_not.1 fun h7 => key ((hDt t (hc.mk c x, hh.mk h x)).1 h7)
  rwa [← h4.2.1, ← h4.2.2] at h6

end IGBlueprint.Lib.N28_2P3
