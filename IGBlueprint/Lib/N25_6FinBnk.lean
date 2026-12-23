import IGBlueprint.Lib.N25_6FinDisk
import IGBlueprint.Lib.N28_3OpeningPairing
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 25.6: a bank of the middle cap

`Bank o N o'`: `o'` is a small opening with the word of `o` whose bank tests lie in the middle cap of
the nest `N` (`exists_bank`). The bank tests read the boundary height of the chordal experiment
(`model_reads`). `sec` is the measurable choice of the representative with the correct reading.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal ComplexConjugate Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N37_3 (idLaunch)

/-- A small opening with the same word whose half disk lies in the middle cap. -/
structure Bank (o : Opening) (N : Nest) (o' : Opening) : Prop where
  valid : o'.valid
  a : o'.a = o.a
  z : o'.z = o.z
  sub : points (hCap (2 * o'.R)) ⊆ points N.middle.inside

variable {o o' : Opening} {N : Nest}

theorem word_congr (ha : o'.a = o.a) (hz : o'.z = o.z) : o'.word = o.word := by
  cases o; cases o'
  cases ha; cases hz
  rfl

theorem Bank.word (h : Bank o N o') : o'.word = o.word := word_congr h.a h.z

theorem exists_bank (hv : o.valid) (hN : N.valid) : ∃ o', Bank o N o' := by
  have hM := hN.2.1
  have h0 : (0 : ℝ) ∈ N.middle.flat := ⟨hM.1.le, hM.2.1.le⟩
  have h0E : realPt 0 ∉ N.middle.edge.trace := fun h => zero_not_edge hM (by simpa [realPt] using h)
  obtain ⟨ε, hε, hb, -⟩ := N4_1.nhd_inside hM h0 h0E
  have hz : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
  set c := min (ε / 2) (o.z.im / 8) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hfin : {R : ℝ | 7 * R / 4 ∈ o.word.marks}.Finite := by
    refine (N4_1.marks_finite o.word).preimage (f := fun R : ℝ => 7 * R / 4) fun a _ b _ h => ?_
    have h : 7 * a / 4 = 7 * b / 4 := h
    linarith
  obtain ⟨R, hR, hRm⟩ := ((Ioo_infinite hc0).sdiff hfin).nonempty
  have h1 : R < ε / 2 := hR.2.trans_le (min_le_left _ _)
  have h2 : R < o.z.im / 8 := hR.2.trans_le (min_le_right _ _)
  refine ⟨⟨o.a, o.z, R, 7 * R / 4⟩, ⟨hv.1, hR.1, ?_, hv.2.2.2.1, ?_, ?_⟩, rfl, rfl, ?_⟩
  · show 8 * R < o.z.im
    linarith
  · show |7 * R / 4| ∈ Ioo (3 * R / 2) (2 * R)
    have := hR.1
    rw [abs_of_pos (by linarith)]
    constructor <;> linarith
  · exact hRm
  · intro w hw
    obtain ⟨hw1, hw2⟩ := PlaneTurn.mem_of_points_hCap hw
    have h3 : pt w ∈ onSphere N.middle.inside := hb w (by
      rw [mem_ball, Complex.ofReal_zero, dist_zero_right]
      exact hw2.trans (by show 2 * R < ε; linarith)) hw1
    obtain ⟨w', hw', e⟩ := h3
    exact OnePoint.coe_injective e ▸ hw'

/-- The bank tests as tests of the middle cap. -/
def bank (N : Nest) (o' : Opening) (n : ℕ) : Test N.middle.inside :=
  asTest N.middle.inside (bankTest (hCap (2 * o'.R)) (bumpIn o'.interval) n)

namespace Bank

variable (h : Bank o N o')
include h

theorem coe (n : ℕ) :
    (bank N o' n : ℂ → ℝ) = bankTest (hCap (2 * o'.R)) (bumpIn o'.interval) n :=
  N2_3.coe_asTest _ ((bankTest _ _ n).tsupport_subset.trans h.sub)

theorem mass_one : ∀ᶠ n in atTop, mass (bank N o' n) = 1 := by
  filter_upwards [BankTest.eventually_mass_bankTest h.valid] with n hn
  unfold mass at hn ⊢
  rw [h.coe]
  exact hn

theorem mem_interval {u : ℝ} (hu : u ∈ tsupport (bumpIn o'.interval)) :
    0 < |u| ∧ u ∉ o.word.marks ∧ ∀ q, o.word.heights q u = o.word.heights q o'.x := by
  obtain ⟨hI, hδ, -, -, hψ, -, -⟩ := BankTest.bump_spec h.valid
  set δ := Classical.epsilon fun d : ℝ => 0 < d ∧
      ∀ y ∈ Icc (o'.x - d) (o'.x + d), |y| ∈ Ioo (3 * o'.R / 2) (2 * o'.R) ∧ y ∉ o'.word.marks
  have hw := h.word
  have hR := h.valid.2.1
  have hsp : ∀ y ∈ Ioo (o'.x - δ) (o'.x + δ), |y| ∈ Ioo (3 * o'.R / 2) (2 * o'.R) ∧
      y ∉ o.word.marks := fun y hy => hw ▸ hδ.2 y ⟨hy.1.le, hy.2.le⟩
  have hu' : u ∈ Ioo (o'.x - δ) (o'.x + δ) := hI ▸ hψ hu
  have hd := hδ.1
  refine ⟨by linarith [(hsp u hu').1.1], (hsp u hu').2, fun q => ?_⟩
  have hD : ∀ y ∈ Ioo (o'.x - δ) (o'.x + δ), HasDerivAt (o.word.heights q) 0 y := fun y hy =>
    (hasDerivAt_const y (o.word.heights q y)).congr_of_eventuallyEq
      (N42_1Fin.heights_near q o.word (hsp y hy).2)
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hD y hy).differentiableAt.differentiableWithinAt) (fun y hy => (hD y hy).deriv) hu'
    ⟨by linarith, by linarith⟩

theorem tendsto_zero {f : ℂ → ℝ}
    (hf : ∀ u ∈ tsupport (bumpIn o'.interval), Tendsto f (𝓝[H] (u : ℂ)) (𝓝 0)) :
    Tendsto (fun n => ∫ z, f z * bank N o' n z) atTop (𝓝 0) := by
  simp only [h.coe]
  exact N29_1.bank_integral_tendsto_zero h.valid hf

theorem support {A : Set ℂ} (hA : ∀ u ∈ tsupport (bumpIn o'.interval), A ∈ 𝓝[H] (u : ℂ)) :
    ∀ᶠ n in atTop, tsupport (bank N o' n) ⊆ A := by
  simp only [h.coe]
  exact N29_1.eventually_bank_support_subset h.valid hA

/-- The bank tests average a function with a boundary value to this value. -/
theorem tendsto_value {f : ℂ → ℝ} (hc : ContinuousOn f (points N.middle.inside)) {c : ℝ}
    (hf : ∀ u ∈ tsupport (bumpIn o'.interval), Tendsto f (𝓝[H] (u : ℂ)) (𝓝 c)) :
    Tendsto (fun n => ∫ z, f z * bank N o' n z) atTop (𝓝 c) := by
  have h1 := h.tendsto_zero (f := fun z => f z - c) fun u hu => by
    simpa using (hf u hu).sub_const c
  have h2 := h1.add_const c
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [h.mass_one] with n hn
  have i1 := N4_6FieldCompose.integrable_mul_test hc (bank N o' n)
  have i2 := N4_6FieldCompose.integrable_mul_test
    (continuousOn_const (s := points N.middle.inside) (c := c)) (bank N o' n)
  have e : (fun z => (f z - c) * bank N o' n z) =
      fun z => f z * bank N o' n z - c * bank N o' n z := by funext z; ring
  rw [e, integral_sub i1 i2, integral_const_mul, show (∫ z, bank N o' n z) = 1 from hn]
  ring

theorem mean_value (hN : N.valid) (q : ℝ) :
    Tendsto (fun n => ∫ z, o.word.mean q z * bank N o' n z) atTop
      (𝓝 (o.word.heights q o'.x)) := by
  refine h.tendsto_value ((N2_2Integrand.continuousOn_mean o.word q).mono (middle_le hN))
    fun u hu => ?_
  obtain ⟨-, h1, h2⟩ := h.mem_interval hu
  rw [← h2 q]
  exact (N2_2Integrand.mean_ext o.word q).2.2 u h1

theorem variance : ∃ C ≥ 0, ∀ᶠ n in atTop, greenCov QuantumZipper.H (bank N o' n) (bank N o' n) ≤
    C * (1 / 2 : ℝ) ^ n := by
  simp only [h.coe]
  exact N28_3.bank_variance_geometric h.valid

/-- **The chordal experiment has the correct reading.** -/
theorem model_reads {k : ℝ} (hk : 0 < k) (hN : N.valid) (hw : o.word.ready) :
    ∀ᵐ x ∂o.model.experiment N k, Tendsto (fun n => x.2 (bank N o' n)) atTop
      (𝓝 (o.word.heights k o'.x)) := by
  have hV := middle_le hN
  have hS : MeasurableSet {x : Curve × Fld N.middle.inside |
      Tendsto (fun n => x.2 (bank N o' n)) atTop (𝓝 (o.word.heights k o'.x))} :=
    measurableSet_tendsto _ fun n => (N2_3R.measurable_fld_iff.1 measurable_id _).comp measurable_snd
  have hG := N25_2.gff_gffLaw N37_3.hWin_adm (m := o.word.mean k)
    ((N2_2Integrand.continuousOn_mean o.word k).locallyIntegrableOn hWin.isOpen.measurableSet)
  obtain ⟨C, hC, hvar⟩ := h.variance
  let φ : ℕ → HTest := fun n => asTest hWin (bank N o' n)
  have hφ : ∀ n, (φ n : ℂ → ℝ) = bank N o' n := fun n =>
    N2_3.coe_asTest _ ((bank N o' n).tsupport_subset.trans hV)
  have h1 := N28_3.ae_centered_gff_geometric hG φ C hC (hvar.mono fun n hn => by
    rw [hφ]; exact hn)
  have h2 : ∀ᵐ x ∂paired k o.word, Tendsto (fun n => restrictField N.middle.inside x.2 (bank N o' n))
      atTop (𝓝 (o.word.heights k o'.x)) := by
    refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable
      (p := fun g : HField => Tendsto (fun n => restrictField N.middle.inside g (bank N o' n))
      atTop (𝓝 (o.word.heights k o'.x))) ?_
    rw [N37_3.paired_snd hk hw.1]
    filter_upwards [h1] with g hg
    have h3 := hg.add (h.mean_value hN k)
    rw [zero_add] at h3
    refine h3.congr fun n => ?_
    rw [N2_3R.restrictField_apply hV]
    show g (φ n) - (∫ z, o.word.mean k z * φ n z) + _ = g (φ n)
    rw [hφ]; ring
  have hv := model_experiment hk hN hw.1
  rw [hv.2]
  refine (ae_map_iff ?_ hS).2 h2
  exact (N4_1.experiment_aemeasurable hN (N37_3.idLaunch_valid hN hw) hk).congr
    (hv.1.mono fun x hx => by
      show (o.model.segment N x.1, _) = _
      rw [hx]
      exact Prod.ext rfl (N37_3.localField_id hN k o.word x.2))

end Bank

/-! ### The representative with the correct reading -/

section Sec

variable {M : Window} (β : ℕ → Test M) (r c : ℝ)

/-- The shift by a multiple of `r` which has the reading `c`. -/
def sec (g : Fld M) : Fld M :=
  shift g ((round ((c - limUnder atTop fun n => g (β n)) / r) : ℤ) * r)

theorem measurable_sec : Measurable (sec β r c) := by
  refine N2_3R.measurable_fld_iff.2 fun φ => ?_
  have hm : ∀ ψ : Test M, Measurable fun g : Fld M => g ψ := fun ψ =>
    N2_3R.measurable_fld_iff.1 measurable_id ψ
  have h1 : Measurable fun g : Fld M => limUnder atTop fun n => g (β n) :=
    measurable_limUnder fun n => hm (β n)
  have h2 : Measurable fun g : Fld M =>
      ((round ((c - limUnder atTop fun n => g (β n)) / r) : ℤ) : ℝ) := by
    simp only [round_eq]
    exact (measurable_from_top (f := fun j : ℤ => (j : ℝ))).comp
      (Int.measurable_floor.comp (((measurable_const.sub h1).div_const r).add_const _))
  have e : (fun g : Fld M => sec β r c g φ) = fun g => g φ +
      ((round ((c - limUnder atTop fun n => g (β n)) / r) : ℤ) : ℝ) * r * mass φ :=
    funext fun g => N25_2Pin.shift_apply _ _ _
  rw [e]
  exact (hm φ).add ((h2.mul_const r).mul_const _)

variable {β r c}

theorem sec_shift (hr : 0 < r) (hβ : ∀ᶠ n in atTop, mass (β n) = 1) {g : Fld M}
    (hg : Tendsto (fun n => g (β n)) atTop (𝓝 c)) (j : ℤ) : sec β r c (shift g (j * r)) = g := by
  have h1 : Tendsto (fun n => shift g (j * r) (β n)) atTop (𝓝 (c + j * r)) := by
    refine (hg.add_const (j * r)).congr' ?_
    filter_upwards [hβ] with n hn
    rw [N25_2Pin.shift_apply, hn, mul_one]
  have h2 : (c - limUnder atTop fun n => shift g (j * r) (β n)) / r = ((-j : ℤ) : ℝ) := by
    rw [h1.limUnder_eq]
    push_cast
    field_simp
    ring
  unfold sec
  rw [h2, round_intCast]
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
  push_cast
  ring

end Sec

end IGBlueprint.Lib.N25_6Fin
