import IGBlueprint.Lib.N28_2P2cProj
import IGBlueprint.Lib.N28_2P2cFam
import IGBlueprint.Lib.N28_2P2cCode

/-!
# Node 28.2, piece P2c: the reading of a strand in an independent normalized chart

`ae_reads`: the reading function reads a strand of one force through the normalized map onto a cell which depends
measurably on an independent parameter. `ae_reads_on`: the same for a family over an arbitrary subset of the
parameters.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open InteractingSLE (ratDiscCenter ratDiscRadius exists_ratDisc)

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint.Lib.N28_2P2c

/-- The rational closed discs. -/
def rd (n : ℕ) : Set ℂ := closedBall (ratDiscCenter n) (ratDiscRadius n)

theorem meas_disc_of_rat {T : Type*} [MeasurableSpace T] {W : T → Set ℂ} (hWo : ∀ t, IsOpen (W t))
    (h : ∀ n, MeasurableSet {t | rd n ⊆ W t}) (p : ℂ) (r : ℝ) : MeasurableSet {t | closedBall p r ⊆ W t} := by
  have he : {t | closedBall p r ⊆ W t} = ⋃ S : Finset ℕ, ⋃ _ : closedBall p r ⊆ ⋃ n ∈ S, rd n,
      ⋂ n ∈ S, {t | rd n ⊆ W t} := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
    constructor
    · intro ht
      have h1 : closedBall p r ⊆ ⋃ n : {n // rd n ⊆ W t}, ball (ratDiscCenter n.1) (ratDiscRadius n.1) := fun w hw => by
        obtain ⟨n, hn, hn'⟩ := exists_ratDisc (hWo t) (ht hw)
        exact mem_iUnion.2 ⟨⟨n, hn'⟩, hn⟩
      obtain ⟨S, hS⟩ := (isCompact_closedBall p r).elim_finite_subcover _ (fun _ => isOpen_ball) h1
      classical
      refine ⟨S.image Subtype.val, fun w hw => ?_, fun n hn => ?_⟩
      · obtain ⟨n, hn, hwn⟩ := mem_iUnion₂.1 (hS hw)
        exact mem_iUnion₂.2 ⟨n.1, Finset.mem_image_of_mem _ hn, ball_subset_closedBall hwn⟩
      · obtain ⟨n', -, rfl⟩ := Finset.mem_image.1 hn
        exact n'.2
    · rintro ⟨S, h1, h2⟩
      exact h1.trans (iUnion₂_subset h2)
  rw [he]
  exact MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun _ => Finset.measurableSet_biInter _ fun n _ => h n

theorem measurable_of_rat {T : Type*} [MeasurableSpace T] {c : T → ℂ} (h : ∀ n, MeasurableSet {t | c t ∈ rd n}) :
    Measurable c := by
  refine measurable_of_isOpen fun O hO => ?_
  have he : c ⁻¹' O = ⋃ n, ⋃ _ : rd n ⊆ O, {t | c t ∈ rd n} := by
    ext t
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro ht
      obtain ⟨n, hn, hn'⟩ := exists_ratDisc hO ht
      exact ⟨n, hn', ball_subset_closedBall hn⟩
    · rintro ⟨n, h1, h2⟩
      exact h1 h2
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => h n

/-- **One map which is chosen measurably**, for a family over an arbitrary subset of the parameters. -/
theorem ae_reads_on {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side) {N : Nest} (hN : N.valid) {X : Type}
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {T : Set X} {V : T → Set ℂ}
    (hV : ∀ a, IsOpen (V a) ∧ V a ⊆ H) (hVm : MeasurableSet {q : T × ℂ | q.2 ∈ V q.1}) {C : Set (T × ℂ)}
    (hC : MeasurableSet C) (hC1 : ∀ a c c', (a, c) ∈ C → (a, c') ∈ C → c = c') :
    ∀ᵐ q ∂μ.prod (paired k (.one s 0 m)), ∀ (h : q.1 ∈ T) (c : ℂ), ((⟨q.1, h⟩ : T), c) ∈ C →
      ∀ (B : ℂ → ℂ) (β : ℂ → ℝ), Inlay N (V ⟨q.1, h⟩) c B β → Reads k m s N B β q.2 := by
  have hw := N4_6.ready_one s hm
  have hprob : IsProbabilityMeasure (paired k (.one s 0 m)) := N4_1.isProbabilityMeasure_paired hk.1 hw.1
  have hrd : ∀ n, MeasurableSet {q : T × ℂ | q.2 ∈ rd n} := fun n => measurable_snd isClosed_closedBall.measurableSet
  choose M hM hMa using fun n => exists_shadow μ ((hrd n).inter hVm.compl)
  choose M' hM' hMa' using fun n => exists_shadow μ (hC.inter (hrd n))
  let good (x : X) : Prop := (∀ n, ∀ h : x ∈ T, (∃ w, ((⟨x, h⟩ : T), w) ∈ {q : T × ℂ | q.2 ∈ rd n} ∩
    {q : T × ℂ | q.2 ∈ V q.1}ᶜ) ↔ x ∈ M n) ∧ ∀ n, ∀ h : x ∈ T, (∃ w, ((⟨x, h⟩ : T), w) ∈ C ∩
    {q : T × ℂ | q.2 ∈ rd n}) ↔ x ∈ M' n
  have hgood : ∀ᵐ x ∂μ, good x := (ae_all_iff.2 hMa).and (ae_all_iff.2 hMa')
  -- the parameters with an inlay
  let P : Set X := {x | ∃ h : x ∈ T, good x ∧ ∃ c B β, ((⟨x, h⟩ : T), c) ∈ C ∧ Inlay N (V ⟨x, h⟩) c B β}
  let e (t : P) : T := ⟨t.1, t.2.choose⟩
  have he : ∀ t : P, good t.1 ∧ ∃ c B β, (e t, c) ∈ C ∧ Inlay N (V (e t)) c B β := fun t => t.2.choose_spec
  choose hg c B₀ β₀ hcC hI using he
  have hWm : ∀ n, MeasurableSet {t : P | rd n ⊆ V (e t)} := fun n => by
    have h1 : {t : P | rd n ⊆ V (e t)} = (Subtype.val ⁻¹' M n)ᶜ := by
      ext t
      rw [mem_compl_iff, mem_preimage, ← (hg t).1 n (e t).2]
      exact ⟨fun h ⟨w, h1, h2⟩ => h2 (h h1), fun h w hw => by_contra fun h2 => h ⟨w, hw, h2⟩⟩
    rw [h1]
    exact (measurable_subtype_coe (hM n)).compl
  have hcm : Measurable c := measurable_of_rat fun n => by
    have h1 : {t : P | c t ∈ rd n} = Subtype.val ⁻¹' M' n := by
      ext t
      rw [mem_preimage, ← (hg t).2 n (e t).2]
      exact ⟨fun h => ⟨c t, hcC t, h⟩, fun ⟨w, h1, h2⟩ => by
        show c t ∈ rd n
        rw [hC1 _ _ _ (hcC t) h1]; exact h2⟩
    rw [h1]
    exact measurable_subtype_coe (hM' n)
  obtain ⟨F, a, hF, ha, hFa⟩ := exists_family hN (fun t => (hV (e t)).1) (fun t => (hV (e t)).2)
    (meas_disc_of_rat (fun t => (hV (e t)).1) hWm) hcm fun t => ⟨B₀ t, β₀ t, hI t⟩
  obtain ⟨S, E, hS, hE, hSE⟩ := exists_launch_code hN k hF ha
  -- what the code says for one inlay
  have hsub : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1
  have hcode : ∀ (t : P) (B : ℂ → ℂ) (β : ℂ → ℝ), Inlay N (V (e t)) (c t) B β →
      (∀ x : Curve, x.start = pt 0 → x.trace ⊆ closure half →
        S (t, x) = (launchOf (.one s 0 m) B β).segment N x) ∧
      ∀ g : HField, E (t, g) = coordField N.middle.inside B β (chi k) g := fun t B β h => by
    obtain ⟨h1, h2⟩ := hFa t B β h
    exact hSE t (launchOf (.one s 0 m) B β) (h.valid hN (hV (e t)).2 hw) (h1.mono hsub)
      (h2.mono ((N4_1.middle_subset_outer hN).trans hsub))
  obtain ⟨D, hD, hDt⟩ := exists_trace (measurableSet_wrong hk hm s hN hS hE)
  have hgeom : ∀ᵐ x ∂paired k (.one s 0 m), x.1.start = pt 0 ∧ x.1.trace ⊆ closure half := N4_1.ae_paired_geom hk.1 hw.1
  have hnull : ∀ t : P, paired k (.one s 0 m) (Prod.mk t.1 ⁻¹' D) = 0 := fun t => by
    have h1 := N28_2P1.landG_launch hk hm s hN ((hI t).valid hN (hV (e t)).2 hw) ((hI t).matches hN k m s)
    have h2 : ∀ᵐ x ∂paired k (.one s 0 m), (t.1, x) ∉ D := by
      filter_upwards [h1, hgeom] with x hx hxg hxD
      refine (hDt t x).2 hxD ?_
      obtain ⟨h3, h4⟩ := hcode t _ _ (hI t)
      rw [h3 x.1 hxg.1 hxg.2, h4 x.2]
      exact hx
    exact measure_eq_zero_iff_ae_notMem.2 h2
  let X₁ : Set X := {x | paired k (.one s 0 m) (Prod.mk x ⁻¹' D) = 0}
  have hX₁ : MeasurableSet X₁ := measurable_measure_prodMk_left hD (measurableSet_singleton 0)
  have hzero : μ.prod (paired k (.one s 0 m)) (D ∩ Prod.fst ⁻¹' X₁) = 0 := by
    refine (Measure.measure_prod_null (hD.inter (measurable_fst hX₁))).2 (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ X₁
    · exact measure_mono_null (fun y hy => hy.1) hx
    · show paired k (.one s 0 m) (Prod.mk x ⁻¹' (D ∩ Prod.fst ⁻¹' X₁)) = 0
      rw [show Prod.mk x ⁻¹' (D ∩ Prod.fst ⁻¹' X₁) = ∅ from eq_empty_of_forall_notMem fun y hy => hx hy.2]
      exact measure_empty
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero, Measure.quasiMeasurePreserving_fst.ae hgood,
    Measure.quasiMeasurePreserving_snd.ae hgeom] with q h1 h2 h3 hT c' hc' B β hB
  let t : P := ⟨q.1, hT, h2, c', B, β, hc', hB⟩
  have hct : c' = c t := hC1 _ _ _ hc' (hcC t)
  have h4 : (t, q.2) ∉ _ := fun h => h1 ⟨(hDt t q.2).1 h, hnull t⟩
  obtain ⟨h5, h6⟩ := hcode t B β (hct ▸ hB)
  have h7 := not_not.1 h4
  rw [h5 q.2.1 h3.1 h3.2, h6 q.2.2] at h7
  exact h7

/-- **The reading of a strand in an independent normalized chart.** -/
theorem ae_reads {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side) {N : Nest} (hN : N.valid) {X : Type}
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {V : X → Set ℂ} (hV : ∀ a, IsOpen (V a) ∧ V a ⊆ H)
    (hVm : MeasurableSet {q : X × ℂ | q.2 ∈ V q.1}) {C : Set (X × ℂ)} (hC : MeasurableSet C)
    (hC1 : ∀ a c c', (a, c) ∈ C → (a, c') ∈ C → c = c') :
    ∀ᵐ q ∂μ.prod (paired k (.one s 0 m)), ∀ c, (q.1, c) ∈ C → ∀ (B : ℂ → ℂ) (β : ℂ → ℝ),
      Inlay N (V q.1) c B β → Reads k m s N B β q.2 := by
  have hi : Measurable fun q : ↥(univ : Set X) × ℂ => (q.1.1, q.2) := by fun_prop
  have h1 : MeasurableSet {q : ↥(univ : Set X) × ℂ | q.2 ∈ V q.1.1} := hi hVm
  have h2 : MeasurableSet {q : ↥(univ : Set X) × ℂ | (q.1.1, q.2) ∈ C} := hi hC
  filter_upwards [ae_reads_on hk hm s hN μ (V := fun a : ↥(univ : Set X) => V a.1) (fun a => hV a.1) h1 h2
    fun a => hC1 a.1] with q h
  exact h (mem_univ _)

end IGBlueprint.Lib.N28_2P2
