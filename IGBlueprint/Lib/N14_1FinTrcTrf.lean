import IGBlueprint.Lib.N14_1FinTrcTrfTst
import IGBlueprint.Lib.N14_1FinTrcTrfOri
import IGBlueprint.Lib.N14_1FinTrcTrfFib

/-!
# Node 11.4 for models without returns: the transfer from its parts

`cmpTrf_of_parts`: `LowP`, `UppP`, `PosW` give `CmpTrf`, for each side and each room condition. `trfB_of_parts`, `trfR_of_parts`: the
statements `TrfB k`, `TrfR k`.

The laws of the crossings of the good lower parts are compared through the word with one mark. There the hypothesis compares the
records. By `UppP` the chance of a good upper part is, up to a constant, a function of the crossing which is the same for both curves, so it
cancels where it is not `0` (`fibre_pos`); where it is `0` there is nothing to compare, by `PosW`. Then the upper parts are compared for each pair of
lower parts with the same crossing (`fibre_cmp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N11_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k a B : ℝ} {L : ℕ} {s : Side} {P Q : Tst} {X Z : Curve} {d d' b b' : ChordData}

theorem TwoS.fst {K : Curve → ChordData → Prop} {T : Tst} (h : TwoS K s T a L B X Z d d') (hK : ∀ X d, K X d → OutS s X d) :
    OneS s T a L B X d := ⟨h.cur, h.pic, hK _ _ h.ch, h.bdd, h.far⟩

theorem TwoS.snd {K : Curve → ChordData → Prop} {T : Tst} (h : TwoS K s T a L B X Z d d') (hK : ∀ X d, K X d → OutS s X d) :
    OneS s T a L B Z d' := ⟨h.cur', h.pic', hK _ _ h.ch', h.bdd', h.far'⟩

/-- The disintegration at the line `w` for an outward chord. -/
theorem rest_out (hk : ordinary k) (hQ : Q.ok) (h : OutS s X d) :
    ∃ (η : Measure Curve) (Ψ : Curve → Curve) (κ : Kernel Curve Curve), IsFiniteMeasure η ∧ Measurable Ψ ∧ IsFiniteKernel κ ∧
      (∀ D : Set (Curve × Curve), MeasurableSet D → d.law k {c | (Q.E.toW c).finish ∈ Q.E.w ∧ (Q.E.toW c, Q.E.fromW c) ∈ D} =
        ∫⁻ y, κ y {u | (Ψ y, u) ∈ D} ∂η) ∧
      ∀ᵐ y ∂η, κ y univ = 1 ∧ ∃ a t, Aft d Q.E a t (Ψ y) ∧ κ y = (d.after a t).law k := by
  obtain ⟨U, hU⟩ := h.strip
  have hd := good_of_strip h.legal hU h.up
  have hw : Q.E.w ⊆ half := (image_mono fun _ hz => hz.1).trans hQ.box.2.2
  have h0 : d.launch ∉ Q.E.w := fun e => by
    have h1 : d.launch = pt 0 := hU.1.2.1
    have h2 : (0 : ℝ) < (0 : ℂ).im := N17_2Chart.mem_half.1 (h1 ▸ hw e)
    simp at h2
  have hg : d.goal ∉ Q.E.w := fun e => by
    have h1 : d.goal = pole := hU.1.2.2
    obtain ⟨z, -, h2⟩ := hw (h1 ▸ e)
    exact OnePoint.coe_ne_infty _ h2
  obtain ⟨η, Ψ, κ, h1, h2, h3, h4, h5⟩ := rest hk hd h.legal hQ.box h0 hg
  refine ⟨η, Ψ, κ, h1, h2, h3, h4, ?_⟩
  filter_upwards [h5] with y ⟨a, t, hA, e⟩
  have := law_prob hk hA.good
  exact ⟨by rw [e]; exact measure_univ, a, t, hA, e⟩

/-- The set of the good pairs with the record in `A`. -/
def Dgood (Q : Tst) (A : Set Curve) : Set (Curve × Curve) := {p | LowG Q p.1 ∧ UppG Q p.2 ∧ (crs Q.E p.1).join p.2 ∈ A}

theorem meas_Dgood (hQ : Q.ok) {A : Set Curve} (hA : MeasurableSet A) : MeasurableSet (Dgood Q A) :=
  ((meas_low hQ).preimage measurable_fst).inter (((meas_upp hQ).preimage measurable_snd).inter
    ((CurveMeas.measurable_join.comp (((meas_crs hQ).comp measurable_fst).prodMk measurable_snd)) hA))

/-- The event of the test in terms of the two parts. -/
theorem event_eq (hQ : Q.ok) (A : Set Curve) : {c | Q.good c ∧ Q.E.fromV c ∈ A} =
    {c | (Q.E.toW c).finish ∈ Q.E.w ∧ (Q.E.toW c, Q.E.fromW c) ∈ Dgood Q A} := by
  ext c
  constructor
  · rintro ⟨h, h1⟩
    obtain ⟨h2, h3⟩ := (good_iff hQ).1 h
    refine ⟨h2.stop, h2, h3, ?_⟩
    show (Q.E.crossing c).join (Q.E.fromW c) ∈ A
    rwa [(good_tim hQ h2).glue]
  · rintro ⟨-, h2, h3, h1⟩
    refine ⟨(good_iff hQ).2 ⟨h2, h3⟩, ?_⟩
    rw [← (good_tim hQ h2).glue]; exact h1

theorem low_eq (Q : Tst) (S : Set Curve) : {c | LowG Q (Q.E.toW c) ∧ Q.E.toW c ∈ crs Q.E ⁻¹' S} =
    {c | (Q.E.toW c).finish ∈ Q.E.w ∧ (Q.E.toW c, Q.E.fromW c) ∈ {p : Curve × Curve | LowG Q p.1 ∧ crs Q.E p.1 ∈ S}} := by
  ext c
  exact ⟨fun h => ⟨h.1.stop, h⟩, fun h => h.2⟩

theorem TwoS.symm {K : Curve → ChordData → Prop} {T : Tst} (h : TwoS K s T a L B X Z d d') : TwoS K s T a L B Z X d' d :=
  ⟨h.cur', h.cur, h.pic', h.pic, h.same.symm, h.ch', h.ch, h.bdd', h.bdd, h.far', h.far,
    fun j t t' h1 h2 h3 h4 => (h.words j t' t h2 h1 h3.symm (h3 ▸ h4)).symm⟩

/-- **The transfer from its parts.** -/
theorem cmpTrf_of_parts (hk : ordinary k) (hQ : Q.ok) {ML MU : ℝ≥0∞} (h1 : LowP s k L B a P Q ML) (h2 : UppP s k L B a P Q MU)
    (h3 : PosW s k L B a P Q) (V : Curve → Prop) (M₀ : ℝ≥0∞) : CmpTrf s k L B a P Q V M₀ (MU * (ML * (M₀ * (MU * ML)))) := by
  intro X Z d d' b b' td tb e1 e2 e3 hb hb' _ hM A hA
  have od := td.fst fun _ _ h => h
  have od' := td.snd fun _ _ h => h
  have ob := tb.fst fun _ _ h => h
  have ob' := tb.snd fun _ _ h => h
  obtain ⟨η, Ψ, κ, i1, mΨ, i2, r1, r2⟩ := rest_out (Q := Q) hk hQ od.ch
  obtain ⟨η', Ψ', κ', i1', mΨ', i2', r1', r2'⟩ := rest_out (Q := Q) hk hQ od'.ch
  obtain ⟨β, Φ, τ, j1, mΦ, j2, q1, q2⟩ := rest_out (Q := Q) hk hQ ob.ch
  obtain ⟨β', Φ', τ', j1', mΦ', j2', q1', q2'⟩ := rest_out (Q := Q) hk hQ ob'.ch
  have mc := meas_crs hQ
  have mG := meas_low hQ
  have mU := meas_upp hQ
  have mGr : ∀ {Θ : Curve → Curve}, Measurable Θ → MeasurableSet {y : Curve | LowG Q (Θ y)} := fun hΘ => mG.preimage hΘ
  -- the laws of the crossings of the good lower parts
  have low : ∀ (x : ChordData) (ξ : Measure Curve) (Θ : Curve → Curve) (ν : Kernel Curve Curve), Measurable Θ →
      (∀ D : Set (Curve × Curve), MeasurableSet D → x.law k {c | (Q.E.toW c).finish ∈ Q.E.w ∧ (Q.E.toW c, Q.E.fromW c) ∈ D} =
        ∫⁻ y, ν y {u | (Θ y, u) ∈ D} ∂ξ) → (∀ᵐ y ∂ξ, ν y univ = 1) → ∀ S, MeasurableSet S →
      x.law k {c | LowG Q (Q.E.toW c) ∧ Q.E.toW c ∈ crs Q.E ⁻¹' S} = ξ.restrict {y | LowG Q (Θ y)} ((crs Q.E ∘ Θ) ⁻¹' S) := by
    intro x ξ Θ ν hΘ h4 h5 S hS
    have m1 : MeasurableSet ((crs Q.E ∘ Θ) ⁻¹' S ∩ {y : Curve | LowG Q (Θ y)}) := ((mc.comp hΘ) hS).inter (mGr hΘ)
    have m0 : MeasurableSet {p : Curve × Curve | LowG Q p.1 ∧ crs Q.E p.1 ∈ S} :=
      (mG.preimage measurable_fst).inter ((mc.comp measurable_fst) hS)
    rw [low_eq, h4 _ m0, Measure.restrict_apply ((mc.comp hΘ) hS), ← lintegral_indicator_one m1]
    refine lintegral_congr_ae ?_
    filter_upwards [h5] with y hy
    by_cases h6 : LowG Q (Θ y) ∧ crs Q.E (Θ y) ∈ S
    · rw [indicator_of_mem (show y ∈ (crs Q.E ∘ Θ) ⁻¹' S ∩ {y : Curve | LowG Q (Θ y)} from ⟨h6.2, h6.1⟩), Pi.one_apply, ← hy]
      congr 1; ext u; exact ⟨fun _ => trivial, fun _ => h6⟩
    · rw [indicator_of_notMem (show y ∉ (crs Q.E ∘ Θ) ⁻¹' S ∩ {y : Curve | LowG Q (Θ y)} from fun h => h6 ⟨h.2, h.1⟩)]
      have : {u : Curve | (Θ y, u) ∈ {p : Curve × Curve | LowG Q p.1 ∧ crs Q.E p.1 ∈ S}} = ∅ := by
        ext u; exact ⟨fun h => h6 h, fun h => h.elim⟩
      exact (congrArg (ν y) this).trans measure_empty
  have ld := low d η Ψ κ mΨ r1 (r2.mono fun y h => h.1)
  have ld' := low d' η' Ψ' κ' mΨ' r1' (r2'.mono fun y h => h.1)
  have lb := low b β Φ τ mΦ q1 (q2.mono fun y h => h.1)
  have lb' := low b' β' Φ' τ' mΦ' q1' (q2'.mono fun y h => h.1)
  -- the event of the test with the crossing in `S`
  have evt : ∀ (x : ChordData) (ξ : Measure Curve) (Θ : Curve → Curve) (ν : Kernel Curve Curve), Measurable Θ → IsFiniteKernel ν →
      (∀ D : Set (Curve × Curve), MeasurableSet D → x.law k {c | (Q.E.toW c).finish ∈ Q.E.w ∧ (Q.E.toW c, Q.E.fromW c) ∈ D} =
        ∫⁻ y, ν y {u | (Θ y, u) ∈ D} ∂ξ) → ∀ S, MeasurableSet S →
      x.law k {c | Q.good c ∧ Q.E.fromV c ∈ {x : Curve | x.through Q.E.w ∈ S}} =
        ∫⁻ y in (crs Q.E ∘ Θ) ⁻¹' S, ν y {u | UppG Q u} ∂(ξ.restrict {y | LowG Q (Θ y)}) := by
    intro x ξ Θ ν hΘ _ h4 S hS
    have e4 : {c | Q.good c ∧ Q.E.fromV c ∈ {x : Curve | x.through Q.E.w ∈ S}} = {c | (Q.E.toW c).finish ∈ Q.E.w ∧
        (Q.E.toW c, Q.E.fromW c) ∈ {p : Curve × Curve | (LowG Q p.1 ∧ crs Q.E p.1 ∈ S) ∧ UppG Q p.2}} := by
      ext c
      constructor
      · rintro ⟨h, h5⟩
        obtain ⟨h6, h7⟩ := (good_iff hQ).1 h
        refine ⟨h6.stop, ⟨h6, ?_⟩, h7⟩
        have : (Q.E.fromV c).through Q.E.w ∈ S := h5
        rwa [(good_tim hQ h6).recC] at this
      · rintro ⟨-, ⟨h6, h5⟩, h7⟩
        refine ⟨(good_iff hQ).2 ⟨h6, h7⟩, ?_⟩
        show (Q.E.fromV c).through Q.E.w ∈ S
        rw [(good_tim hQ h6).recC]; exact h5
    have m2 : MeasurableSet {p : Curve × Curve | (LowG Q p.1 ∧ crs Q.E p.1 ∈ S) ∧ UppG Q p.2} :=
      ((mG.preimage measurable_fst).inter ((mc.comp measurable_fst) hS)).inter (mU.preimage measurable_snd)
    have m1 := ((mc.comp hΘ) hS).inter (mGr hΘ)
    rw [e4, h4 _ m2, Measure.restrict_restrict ((mc.comp hΘ) hS), ← lintegral_indicator m1]
    refine lintegral_congr fun y => ?_
    by_cases h6 : LowG Q (Θ y) ∧ crs Q.E (Θ y) ∈ S
    · rw [indicator_of_mem (show y ∈ (crs Q.E ∘ Θ) ⁻¹' S ∩ {y : Curve | LowG Q (Θ y)} from ⟨h6.2, h6.1⟩)]
      congr 1; ext u; exact ⟨fun h => h.2, fun h => ⟨h6, h⟩⟩
    · rw [indicator_of_notMem (show y ∉ (crs Q.E ∘ Θ) ⁻¹' S ∩ {y : Curve | LowG Q (Θ y)} from fun h => h6 ⟨h.2, h.1⟩)]
      have : {u : Curve | (Θ y, u) ∈ {p : Curve × Curve | (LowG Q p.1 ∧ crs Q.E p.1 ∈ S) ∧ UppG Q p.2}} = ∅ := by
        ext u; exact ⟨fun h => h6 h.1, fun h => h.elim⟩
      exact (congrArg (ν y) this).trans measure_empty
  -- almost every lower part has its data
  have dat : ∀ (x : ChordData) (ξ : Measure Curve) (Θ : Curve → Curve) (ν : Kernel Curve Curve), Measurable Θ →
      (∀ᵐ y ∂ξ, ν y univ = 1 ∧ ∃ a t, Aft x Q.E a t (Θ y) ∧ ν y = (x.after a t).law k) →
      ∀ᵐ y ∂(ξ.restrict {y | LowG Q (Θ y)}), LowG Q (Θ y) ∧ ∃ a t, Aft x Q.E a t (Θ y) ∧ ν y = (x.after a t).law k :=
    fun x ξ Θ ν hΘ h => (ae_restrict_mem (mGr hΘ)).and (ae_restrict_of_ae (h.mono fun y h => h.2))
  have gb := dat b β Φ τ mΦ q2
  have gb' := dat b' β' Φ' τ' mΦ' q2'
  have gd := dat d η Ψ κ mΨ r2
  have gd' := dat d' η' Ψ' κ' mΨ' r2'
  -- the crossings where the good upper part has a positive chance
  have mw : ∀ S, MeasurableSet S → MeasurableSet {x : Curve | x.through Q.E.w ∈ S} := fun S hS => N37_3.measurable_through (w_closed hQ.box) hS
  have mτ : ∀ ν : Kernel Curve Curve, Measurable fun y => min (ν y {u | UppG Q u}) 1 := fun ν => (Kernel.measurable_coe ν mU).min measurable_const
  have cap : ∀ (ξ : Measure Curve) (Θ : Curve → Curve) (ν : Kernel Curve Curve), (∀ᵐ y ∂ξ, ν y univ = 1) → ∀ S : Set Curve,
      ∫⁻ y in S, ν y {u | UppG Q u} ∂(ξ.restrict {y | LowG Q (Θ y)}) = ∫⁻ y in S, min (ν y {u | UppG Q u}) 1 ∂(ξ.restrict {y | LowG Q (Θ y)}) :=
    fun ξ Θ ν h S => lintegral_congr_ae (ae_restrict_of_ae (ae_restrict_of_ae (h.mono fun y hy =>
      (min_eq_left ((measure_mono (subset_univ _)).trans hy.le)).symm)))
  obtain ⟨N, O, mN, mO, hO, c1, c2⟩ := fibre_pos (mc.comp mΦ) (mc.comp mΦ') (mτ τ) (mτ τ') gb gb' (fun _ => min_le_right _ _) (C := M₀) (M := MU)
    (fun S hS => by
      rw [← cap β Φ τ (q2.mono fun y h => h.1), ← cap β' Φ' τ' (q2'.mono fun y h => h.1), ← evt b β Φ τ mΦ j2 q1 S hS,
        ← evt b' β' Φ' τ' mΦ' j2' q1' S hS]
      exact hM _ (mw S hS))
    (by
      rintro u v ⟨l1, c, t, hc, e5⟩ ⟨l2, c', t', hc', e6⟩ he
      have h4 := h2 Z X b' b tb.symm c' t' c t _ _ hc' hc l2 l1 he.symm _ mU fun x hx => hx
      have := law_prob hk hc.good
      rw [← e5, ← e6] at h4
      have h5 : τ u {x | UppG Q x} ≤ 1 := by rw [e5]; exact prob_le_one
      rw [min_eq_left h5]
      exact (min_le_left _ _).trans h4)
  have e6 : b'.w.cum s 0 = d'.w.cum s 0 := (cum_zero od.ch od'.ch e1 e2 td.words tb.words e3).symm
  have cross : ∀ S, MeasurableSet S → (η.restrict {y | LowG Q (Ψ y)}) ((crs Q.E ∘ Ψ) ⁻¹' (S ∩ N)) ≤
      ML * (M₀ * (MU * ML)) * (η'.restrict {y | LowG Q (Ψ' y)}) ((crs Q.E ∘ Ψ') ⁻¹' S) := by
    intro S hS
    have s1 := h1 X d b od ob e1 e3 _ (mc (hS.inter mN))
    rw [ld _ (hS.inter mN), lb _ (hS.inter mN)] at s1
    have s5 := h1 Z b' d' ob' od' e2.symm e6 _ (mc hS)
    rw [ld' S hS, lb' S hS] at s5
    calc _ ≤ ML * (M₀ * (MU * (ML * (η'.restrict {y | LowG Q (Ψ' y)}) ((crs Q.E ∘ Ψ') ⁻¹' S)))) := by
          refine s1.trans (mul_le_mul' le_rfl ((c1 S hS).trans ?_))
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl s5)
      _ = _ := by ring
  have offO : ∀ᵐ y ∂(η.restrict {y | LowG Q (Ψ y)}), crs Q.E (Ψ y) ∉ O := by
    have s1 := h1 X d b od ob e1 e3 _ (mc mO)
    rw [ld _ mO, lb _ mO, hO, mul_zero, nonpos_iff_eq_zero] at s1
    exact measure_eq_zero_iff_ae_notMem.1 s1
  -- the records
  rw [event_eq hQ, r1 _ (meas_Dgood hQ hA), r1' _ (meas_Dgood hQ hA)]
  have mF : ∀ (Θ : Curve → Curve) (ν : Kernel Curve Curve), IsFiniteKernel ν → Measurable Θ →
      Measurable fun y => ν y {u | (Θ y, u) ∈ Dgood Q A} := fun Θ ν _ hΘ =>
    Kernel.measurable_kernel_prodMk_left (κ := ν) (((hΘ.comp measurable_fst).prodMk measurable_snd) (meas_Dgood hQ hA))
  have cutG : ∀ (ξ : Measure Curve) (Θ : Curve → Curve) (ν : Kernel Curve Curve), Measurable Θ →
      ∫⁻ y, ν y {u | (Θ y, u) ∈ Dgood Q A} ∂ξ = ∫⁻ y, ν y {u | (Θ y, u) ∈ Dgood Q A} ∂(ξ.restrict {y | LowG Q (Θ y)}) := by
    intro ξ Θ ν hΘ
    rw [← lintegral_indicator (mGr hΘ)]
    refine lintegral_congr fun y => ?_
    by_cases h6 : LowG Q (Θ y)
    · rw [indicator_of_mem (show y ∈ {y : Curve | LowG Q (Θ y)} from h6)]
    · rw [indicator_of_notMem (show y ∉ {y : Curve | LowG Q (Θ y)} from h6)]
      have : {u : Curve | (Θ y, u) ∈ Dgood Q A} = ∅ := by
        ext u; exact ⟨fun h => h6 h.1, fun h => h.elim⟩
      rw [this, measure_empty]
  rw [cutG η Ψ κ mΨ, cutG η' Ψ' κ' mΨ']
  set ηG := η.restrict {y | LowG Q (Ψ y)} with hηG
  have mNΨ : MeasurableSet ((crs Q.E ∘ Ψ) ⁻¹' N) := (mc.comp mΨ) mN
  -- outside `N` the good upper part has no chance
  have cutN : ∫⁻ y, κ y {u | (Ψ y, u) ∈ Dgood Q A} ∂ηG = ∫⁻ y in (crs Q.E ∘ Ψ) ⁻¹' N, κ y {u | (Ψ y, u) ∈ Dgood Q A} ∂ηG := by
    rw [← lintegral_indicator mNΨ]
    refine lintegral_congr_ae ?_
    filter_upwards [gd, offO] with y hy hyO
    by_cases h6 : crs Q.E (Ψ y) ∈ N
    · rw [indicator_of_mem (show y ∈ (crs Q.E ∘ Ψ) ⁻¹' N from h6)]
    · rw [indicator_of_notMem (show y ∉ (crs Q.E ∘ Ψ) ⁻¹' N from h6)]
      obtain ⟨u, ⟨l2, c', t', hc', e5⟩, he, h0⟩ := c2 _ h6 hyO
      obtain ⟨l1, c, t, hc, e4⟩ := hy
      have h7 : (b.after c' t').law k {u | UppG Q u} = 0 := by
        rw [← e5]
        rcases min_eq_iff.1 h0 with h | h
        · exact h.1
        · exact absurd h.1 one_ne_zero
      have h8 : κ y {u | UppG Q u} = 0 := by
        rw [e4]
        by_contra h
        exact h3 X d b od ob e1 e3 hb c t c' t' _ _ hc hc' l1 l2 he.symm h h7
      exact measure_mono_null (fun u hu => hu.2.1) h8
  rw [cutN]
  have gN : ∀ᵐ y ∂(ηG.restrict ((crs Q.E ∘ Ψ) ⁻¹' N)), LowG Q (Ψ y) ∧ ∃ a t, Aft d Q.E a t (Ψ y) ∧ κ y = (d.after a t).law k :=
    ae_restrict_of_ae gd
  refine (fibre_cmp (mc.comp mΨ) (mc.comp mΨ') (mF Ψ κ i2 mΨ) (mF Ψ' κ' i2' mΨ') gN gd' (C := ML * (M₀ * (MU * ML))) (M := MU)
    (fun S hS => ?_) ?_).trans (le_of_eq (by ring))
  · rw [Measure.restrict_apply ((mc.comp mΨ) hS)]
    exact cross S hS
  · rintro u v ⟨l1, c, t, hc, e5⟩ ⟨l2, c', t', hc', e6⟩ he
    have he : crs Q.E (Ψ u) = crs Q.E (Ψ' v) := he
    have m2 : MeasurableSet {x : Curve | UppG Q x ∧ (crs Q.E (Ψ u)).join x ∈ A} :=
      mU.inter ((CurveMeas.measurable_join.comp measurable_prodMk_left) hA)
    have h4 := h2 X Z d d' td c t c' t' _ _ hc hc' l1 l2 he _ m2 fun x hx => hx.1
    have e7 : {x : Curve | (Ψ u, x) ∈ Dgood Q A} = {x : Curve | UppG Q x ∧ (crs Q.E (Ψ u)).join x ∈ A} := by
      ext x; exact ⟨fun h => h.2, fun h => ⟨l1, h⟩⟩
    have e8 : {x : Curve | (Ψ' v, x) ∈ Dgood Q A} = {x : Curve | UppG Q x ∧ (crs Q.E (Ψ u)).join x ∈ A} := by
      rw [he]; ext x; exact ⟨fun h => h.2, fun h => ⟨l2, h⟩⟩
    show κ u _ ≤ MU * κ' v _
    rw [e7, e8, e5, e6]; exact h4

/-- The three quantifiers together. -/
theorem trf_uni (hk : ordinary k) (h1 : LowS s k) (h2 : UppS s k) (h3 : PosS s k) (V : ℝ → ℝ → Curve → Prop) : ∀ (L : ℕ) (B : ℝ), 0 < B →
    ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∀ M₀ : ℝ≥0∞, M₀ ≠ ∞ → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
        CmpTrf s k L B a (inT s a θ (turn e γ) G σ) (outT s a θ (turn e γ) G σ) (V a θ) M₀ M := by
  intro L B hB
  obtain ⟨a1, p1, h1⟩ := h1 L B hB
  obtain ⟨a2, p2, h2⟩ := h2 L B hB
  obtain ⟨a3, p3, h3⟩ := h3 L B hB
  refine ⟨max a1 (max a2 a3), p1.trans (le_max_left _ _), fun a ha θ h0 h01 e γ hγ G hG => ?_⟩
  obtain ⟨σ1, s1, h1⟩ := h1 a ((le_max_left _ _).trans ha) θ h0 h01 e γ hγ G hG
  obtain ⟨σ2, s2, h2⟩ := h2 a ((le_max_left _ _).trans ((le_max_right _ _).trans ha)) θ h0 h01 e γ hγ G hG
  obtain ⟨σ3, s3, h3⟩ := h3 a ((le_max_right _ _).trans ((le_max_right _ _).trans ha)) θ h0 h01 e γ hγ G hG
  refine ⟨min σ1 (min σ2 σ3), lt_min s1 (lt_min s2 s3), fun σ i0 i1 M₀ hM₀ => ?_⟩
  obtain ⟨M1, n1, h1⟩ := h1 σ i0 (i1.trans (min_le_left _ _))
  obtain ⟨M2, n2, h2⟩ := h2 σ i0 (i1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨-, -, h3⟩ := h3 σ i0 (i1.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hQ : (outT s a θ (turn e γ) G σ).ok := by
    cases s
    · exact lftT_ok hG
    · exact rayT_ok a h0 h01
  exact ⟨_, ENNReal.mul_ne_top n2 (ENNReal.mul_ne_top n1 (ENNReal.mul_ne_top hM₀ (ENNReal.mul_ne_top n2 n1))),
    cmpTrf_of_parts hk hQ h1 h2 h3 _ M₀⟩

theorem trfB_of_parts (hk : ordinary k) (h1 : LowS .left k) (h2 : UppS .left k) (h3 : PosS .left k) : TrfB k :=
  trf_uni hk h1 h2 h3 fun _ _ _ => True

theorem trfR_of_parts (hk : ordinary k) (h1 : LowS .right k) (h2 : UppS .right k) (h3 : PosS .right k) : TrfR k :=
  trf_uni hk h1 h2 h3 RoomP

end IGBlueprint.Lib.N14_1FinTrc
