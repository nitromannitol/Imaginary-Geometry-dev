import IGBlueprint.Lib.N28_2P3Goal
import IGBlueprint.Lib.N7_3FinGiven
import IGBlueprint.Lib.N1_1RestartJoin

/-!
# Node 28.2, piece P3, step 4: codes for the readings, and exceptional sets in the fibres

`exists_inverse`: the inverses of a measurable family of injective continuous maps are measurable in the parameter.
`exists_field_code`: the field read in a measurable family of charts, up to a constant which depends on the lift of the
argument. `measurableSet_goodPair`: the curves with fields which the reading function reads after some shift.
`ae_of_fibres`: a measurable set which is null in the fibre of the sample does not contain the sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open InteractingSLE (ratDiscCenter ratDiscRadius exists_ratDisc)

/-! ### Inverses -/

section Inverse

variable {T : Type*} [MeasurableSpace T] {χ : T → ℂ → ℂ}

/-- The values of a family of continuous maps on a compact set. -/
theorem meas_image {K : Set ℂ} (hK : IsCompact K) (hm : ∀ z, Measurable fun t => χ t z)
    (hc : ∀ t, ContinuousOn (χ t) K) (w : ℂ) : MeasurableSet {t | w ∈ χ t '' K} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have : Nonempty K := hne.to_subtype
  let u : ℕ → K := TopologicalSpace.denseSeq K
  have he : {t | w ∈ χ t '' K} = ⋂ n : ℕ, ⋃ j : ℕ, {t | dist (χ t (u j)) w < 1 / ((n : ℝ) + 1)} := by
    ext t
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    have hd : Continuous fun z : K => dist (χ t z) w := continuous_dist.comp ((hc t).domRestrict.prodMk continuous_const)
    constructor
    · rintro ⟨z, hz, rfl⟩ n
      have h1 : IsOpen {z' : K | dist (χ t z') (χ t z) < 1 / ((n : ℝ) + 1)} := isOpen_lt hd continuous_const
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq K).exists_mem_open h1
        ⟨⟨z, hz⟩, by show dist (χ t z) (χ t z) < _; rw [dist_self]; positivity⟩
      exact ⟨j, hj⟩
    · intro h
      have h0 : ContinuousOn (fun z => dist (χ t z) w) K :=
        continuous_dist.comp_continuousOn ((hc t).prodMk continuousOn_const)
      obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne h0
      refine ⟨z, hz, dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨j, hj⟩ := h n
      have h1 : dist (χ t z) w ≤ dist (χ t (u j)) w := hmin (u j).2
      linarith
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun j =>
    measurableSet_lt ((hm _).dist measurable_const) measurable_const

/-- **Inverses of a measurable family of injective maps.** -/
theorem exists_inverse {M : Set ℂ} (hM : IsOpen M) (hm : ∀ z, Measurable fun t => χ t z)
    (hc : ∀ t, ContinuousOn (χ t) M) (hi : ∀ t, InjOn (χ t) M) :
    ∃ g : T → ℂ → ℂ, (∀ w, Measurable fun t => g t w) ∧ (∀ t, ∀ z ∈ M, g t (χ t z) = z) ∧
      ∀ w, MeasurableSet {t | w ∈ χ t '' M} := by
  classical
  have hcov : ∀ (O : Set ℂ), IsOpen O → ∀ w, {t | w ∈ χ t '' (M ∩ O)} =
      ⋃ n, ⋃ _ : N28_2P2.rd n ⊆ M ∩ O, {t | w ∈ χ t '' N28_2P2.rd n} := fun O hO w => by
    ext t
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨n, hn, hn'⟩ := exists_ratDisc (hM.inter hO) hz
      exact ⟨n, hn', z, ball_subset_closedBall hn, rfl⟩
    · rintro ⟨n, hn, h⟩
      exact image_mono hn h
  have hop : ∀ (O : Set ℂ), IsOpen O → ∀ w, MeasurableSet {t | w ∈ χ t '' (M ∩ O)} := fun O hO w => by
    rw [hcov O hO w]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hn => meas_image (isCompact_closedBall _ _) hm
      (fun t => (hc t).mono (hn.trans inter_subset_left)) w
  have hall : ∀ w, MeasurableSet {t | w ∈ χ t '' M} := fun w => by
    have h := hop univ isOpen_univ w
    rwa [inter_univ] at h
  let g (t : T) (w : ℂ) : ℂ := if h : w ∈ χ t '' M then h.choose else 0
  have hg : ∀ t w, w ∈ χ t '' M → g t w ∈ M ∧ χ t (g t w) = w := fun t w h => by
    have e : g t w = h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  have hg0 : ∀ t w, w ∉ χ t '' M → g t w = 0 := fun t w h => dite_eq_right h
  refine ⟨g, fun w => measurable_of_isOpen fun O hO => ?_, fun t z hz => ?_, hall⟩
  · have he : (fun t => g t w) ⁻¹' O = {t | w ∈ χ t '' (M ∩ O)} ∪ ({t | w ∈ χ t '' M}ᶜ ∩ {_t | (0 : ℂ) ∈ O}) := by
      ext t
      simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases h : w ∈ χ t '' M
      · obtain ⟨h1, h2⟩ := hg t w h
        constructor
        · exact fun h3 => .inl ⟨_, ⟨h1, h3⟩, h2⟩
        · rintro (⟨z, hz, e⟩ | h3)
          · rw [hi t h1 hz.1 (h2.trans e.symm)]; exact hz.2
          · exact absurd h h3.1
      · rw [hg0 t w h]
        constructor
        · exact fun h3 => .inr ⟨h, h3⟩
        · rintro (h3 | h3)
          · exact absurd (image_mono inter_subset_left h3) h
          · exact h3.2
    rw [he]
    exact (hop O hO w).union ((hall w).compl.inter (.const _))
  · obtain ⟨h1, h2⟩ := hg t _ (mem_image_of_mem _ hz)
    exact hi t h1 hz h2

end Inverse

/-! ### The field in a measurable family of charts -/

/-- **One code for the field in a family of charts**, up to a constant. -/
theorem exists_field_code {T : Type*} [MeasurableSpace T] {N : Nest} (hN : N.valid) {O : Window} {χ : T → ℂ → ℂ}
    (hχ : Measurable fun q : T × ℂ => χ q.1 q.2) (hd : ∀ t, DifferentiableOn ℂ (χ t) H) (hi : ∀ t, InjOn (χ t) H)
    (hO : ∀ t, MapsTo (χ t) H (points O)) (σ : ℝ) :
    ∃ E : T × Fld O → Fld N.middle.inside, Measurable E ∧ ∀ t χ' α, EqOn χ' (χ t) H → Lift H χ' α →
      ∃ κ, ∀ h, E (t, h) = shift (coordField N.middle.inside χ' α σ h) κ := by
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  obtain ⟨θ, hθ, hθL⟩ := N4_6LiftCode.exists_physical_lift_code hχ
  obtain ⟨g, hg, hgl, hgi⟩ := exists_inverse (χ := χ) (M := points N.middle.inside) N.middle.inside.isOpen
    (fun z => hχ.comp (measurable_id.prodMk measurable_const)) (fun t => (hd t).continuousOn.mono hM)
    fun t => (hi t).mono hM
  obtain ⟨E, hE, hEe⟩ := N4_6FieldCode.exists_pullAdd_version (U := O) (V := N.middle.inside)
    (F := χ) (G := g) (D := fun t => χ t '' points N.middle.inside) (b := fun t z => -σ * θ (t, z))
    hgi hg (hθ.const_mul _)
  refine ⟨E, hE, fun t χ' α he hα => ?_⟩
  have hL := hθL t (hd t) (hi t)
  have hint : ∀ z ∈ H, ∃ n : ℤ, θ (t, z) - α z = n * fullTurn := fun z hz => by
    have h1 := hα.2 z hz
    rw [he.deriv QuantumZipper.isOpen_H hz] at h1
    exact N27_1Fin.argOf_diff (hL.2 z hz) h1
  have hk : ∀ z ∈ H, θ (t, z) - α z = θ (t, Complex.I) - α Complex.I := fun z hz =>
    N29_1.connected_turn_constant N28_2P2c.isPreconnected_H (hL.1.sub hα.1) hint hz
      (show 0 < Complex.I.im by simp)
  refine ⟨-(σ * (θ (t, Complex.I) - α Complex.I)), fun h => ?_⟩
  have hd' : DifferentiableOn ℂ χ' (points N.middle.inside) := ((hd t).congr he).mono hM
  have hi' : InjOn χ' (points N.middle.inside) := ((hi t).congr he.symm).mono hM
  have hO' : MapsTo χ' (points N.middle.inside) (points O) := fun z hz => by
    rw [he (hM hz)]; exact hO t (hM hz)
  rw [hEe t ((hd t).mono hM) ((hi t).mono hM) ((hO t).mono_left hM)
    (continuousOn_const.mul (hL.1.mono hM)) (hgl t) rfl h]
  have h1 := PlaneTurn.pullAdd_shift hd' hi' hO' (g := fun z => -σ * α z) (g' := fun z => -σ * θ (t, z))
    (continuousOn_const.mul (hα.1.mono hM)) 0 (σ * (θ (t, Complex.I) - α Complex.I))
    (fun z hz => by simp only; rw [← hk z (hM hz)]; ring) h
  rw [N25_2Pin.shift_zero, zero_sub] at h1
  rw [← N4_6FieldRead.pullAdd_congr_on h (he.mono hM) fun z _ => rfl]
  exact h1

/-! ### The good pairs -/

/-- The reading function reads the curve `x.1` in the field `x.2` after some shift. -/
def GoodPair (k m : ℝ) (s : Side) (N : Nest) (x : Curve × Fld N.middle.inside) : Prop :=
  x.1.Simple ∧ x.1.finish ∈ N.inner.edge.trace ∧ ∃ κ : ℝ,
    (∀ i : Side, BankVal N i (shift x.2 κ) ((Word.one s 0 m).heights k i.sign)) ∧ landG k m s N (shift x.2 κ) = x.1

theorem goodPair_shift {k m : ℝ} {s : Side} {N : Nest} {C : Curve} {η : Fld N.middle.inside} (c : ℝ) :
    GoodPair k m s N (C, shift η c) ↔ GoodPair k m s N (C, η) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [N25_2Pin.shift_shift]
  exact ⟨fun ⟨κ, h⟩ => ⟨c + κ, h⟩, fun ⟨κ, h⟩ => ⟨κ - c, by rwa [show c + (κ - c) = κ by ring]⟩⟩

theorem measurable_shift_joint {W : Window} {X : Type} [MeasurableSpace X] {η : X → Fld W} (hη : Measurable η)
    {κ : X → ℝ} (hκ : Measurable κ) : Measurable fun x => shift (η x) (κ x) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [N25_2Pin.shift_apply]
  exact (N25_2.measurable_fld_iff.1 hη φ).add (hκ.mul_const _)

/-- **The good pairs are a measurable set.** -/
theorem measurableSet_goodPair {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side) {N : Nest} (hN : N.valid) :
    MeasurableSet {x : Curve × Fld N.middle.inside | GoodPair k m s N x} := by
  have : Finite Side := Finite.of_injective (fun e : Side => decide (e = .left)) fun a b h => by
    cases a <;> cases b <;> simp_all
  let v : ℝ := (Word.one s 0 m).heights k Side.left.sign
  let κ (η : Fld N.middle.inside) : ℝ :=
    v - limUnder atTop fun n => η (bankTest N.middle.inside (bumpIn (bankOf N .left)) n)
  have hκ : Measurable κ := measurable_const.sub (StronglyMeasurable.limUnder fun n =>
    (N25_2.measurable_fld_iff.1 measurable_id _).stronglyMeasurable).measurable
  have hsh : Measurable fun x : Curve × Fld N.middle.inside => shift x.2 (κ x.2) :=
    measurable_shift_joint measurable_snd (hκ.comp measurable_snd)
  have he : {x : Curve × Fld N.middle.inside | GoodPair k m s N x} =
      (Prod.fst ⁻¹' {c : Curve | c.Simple} ∩ (fun x : Curve × Fld N.middle.inside => x.1.finish) ⁻¹' N.inner.edge.trace) ∩
        ((⋂ i : Side, (fun x : Curve × Fld N.middle.inside => shift x.2 (κ x.2)) ⁻¹'
          {η | BankVal N i η ((Word.one s 0 m).heights k i.sign)}) ∩
        {x | landG k m s N (shift x.2 (κ x.2)) = x.1}) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h => ⟨_, h⟩⟩
    rintro ⟨c, h1, h2⟩
    have h3 : κ x.2 = c := by
      have h4 := (N28_2P1.bankVal_shift hN .left x.2 c v).1 (h1 .left)
      show v - limUnder atTop _ = c
      rw [Tendsto.limUnder_eq h4]; ring
    rw [h3]; exact ⟨h1, h2⟩
  have := PathMeasurable.sph_borel
  rw [he]
  refine ((measurable_fst N4_5I.measurableSet_simple).inter
    ((N1_1.measurable_finish.comp measurable_fst) (N19_2.isCompact_trace _).isClosed.measurableSet)).inter
    ((MeasurableSet.iInter fun i => hsh (N28_2P1.measurableSet_bankVal i _)).inter ?_)
  exact measurableSet_eq_fun ((N28_2P1.landG_spec hk hm s hN).1.comp hsh) measurable_fst

/-! ### Exceptional sets in the fibres -/

/-- **A set which is null in the fibre of the sample does not contain the sample**, almost surely. -/
theorem ae_of_fibres {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {J : Measure Ω} [IsProbabilityMeasure J]
    {y : Ω → Y} {K : Y → Measure Ω} (hK : Given J y id K) {D : Set (Y × Ω)} (hD : MeasurableSet D) :
    ∀ᵐ x ∂J, (∀ᵐ x' ∂K (y x), (y x, x') ∉ D) → (y x, x) ∉ D := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure J
  obtain ⟨L, hL, hKL⟩ := N7_3Fin.exists_kernel_of_given hK
  have hKL' := ae_of_ae_map hK.1 hKL
  have hcl := N7_3Fin.cl_of_given hK hKL'
  let Y₁ : Set Y := {u | L u (Prod.mk u ⁻¹' D) = 0}
  have hY : MeasurableSet Y₁ := Kernel.measurable_kernel_prodMk_left hD (measurableSet_singleton 0)
  have hD₁ : MeasurableSet (D ∩ Prod.fst ⁻¹' Y₁) := hD.inter (measurable_fst hY)
  have h1 := hcl.test _ (measurable_one.indicator hD₁ (β := ℝ≥0∞))
  have h2 : ∀ ω, ∫⁻ x', (D ∩ Prod.fst ⁻¹' Y₁).indicator (1 : Y × Ω → ℝ≥0∞) (y ω, x') ∂L (y ω) = 0 := fun ω => by
    refine (lintegral_eq_zero_iff ((measurable_one.indicator hD₁).comp measurable_prodMk_left)).2 ?_
    by_cases hω : y ω ∈ Y₁
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hω] with x' hx'
      exact indicator_of_notMem (fun h => hx' h.1) _
    · exact .of_forall fun x' => indicator_of_notMem (fun h => hω h.2) _
  simp only [h2, lintegral_zero] at h1
  have hm : AEMeasurable (fun ω => (D ∩ Prod.fst ⁻¹' Y₁).indicator (1 : Y × Ω → ℝ≥0∞) (y ω, id ω)) J :=
    (measurable_one.indicator hD₁).comp_aemeasurable (hK.1.prodMk hK.2.1)
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h1, hKL'] with x h3 h4 h5 h6
  have h7 : y x ∈ Y₁ := by
    show L (y x) _ = 0
    rw [← h4]
    exact measure_eq_zero_iff_ae_notMem.2 h5
  have h8 : (D ∩ Prod.fst ⁻¹' Y₁).indicator (1 : Y × Ω → ℝ≥0∞) (y x, x) = 0 := h3
  rw [indicator_of_mem (show (y x, x) ∈ D ∩ Prod.fst ⁻¹' Y₁ from ⟨h6, h7⟩)] at h8
  exact one_ne_zero h8

end IGBlueprint.Lib.N28_2P3
