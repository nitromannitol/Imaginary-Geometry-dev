import IGBlueprint.Lib.PrintedP5B7Line
import IGBlueprint.Lib.PrintedP5Means
import IGBlueprint.Lib.PrintedP5HeightRead
import IGBlueprint.Lib.PrintedP5Stops
import IGBlueprint.Lib.PrintedP5P8dCommon
import IGBlueprint.Lib.N29_7TerminalLimit
import IGBlueprint.Lib.N21_2FinKnown
import IGBlueprint.Lib.N21_3Chart

/-!
# The law of a test given one whole line and its height

`nor_line_of_mean`: if the mean of the field off a stopped line is a function of the stopped line and of its
height, then every test, given the whole line and its height, is normal, with variance the Green covariance off
the line.

The stops increase. At the reference size `q` the record "stopped line and height at `q`" is, on the event that
the stop is past `q`, equivalent to the record "stopped line and mean", for which the law is known. These records
increase with the stop. In the limit they give the whole line, and on the event that `q` is the reference size of
the line they are equivalent to the record of the statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N46_2Fin (Arcy)

section Records

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
  {F : Ω → X} {G : Ω → Y} {s : Set Ω}

private theorem lineLaw_le {D : X → Y} (hD : Measurable D) (h : ∀ᵐ x ∂P, G x = D (F x)) :
    readSigma P G ≤ readSigma P F := by
  intro A hA
  obtain ⟨hAm, C, hC, hAC⟩ := N21_2FinK.mem_readSigma.1 hA
  refine N21_2FinK.mem_readSigma.2 ⟨hAm, D ⁻¹' C, hD hC, ?_⟩
  filter_upwards [hAC, h] with x h1 h2
  rw [h1, h2]; rfl

/-- A record is read in any σ-algebra which contains the null sets and makes it measurable. -/
private theorem lineLaw_le_of {Ω X : Type} {m mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {F : Ω → X} (hF : Measurable F) (hFm : Measurable[m] F)
    (hnull : ∀ Z : Set Ω, MeasurableSet Z → P Z = 0 → MeasurableSet[m] Z) : readSigma P F ≤ m := by
  intro A hA
  obtain ⟨hAm, C, hC, hAC⟩ := N21_2FinK.mem_readSigma.1 hA
  have h1 : MeasurableSet[m] (A \ F ⁻¹' C) := hnull _ (hAm.diff (hF hC))
    (measure_eq_zero_iff_ae_notMem.2 (hAC.mono fun x h hx => hx.2 (h.1 hx.1)))
  have h2 : MeasurableSet[m] (F ⁻¹' C \ A) := hnull _ ((hF hC).diff hAm)
    (measure_eq_zero_iff_ae_notMem.2 (hAC.mono fun x h hx => hx.2 (h.2 hx.1)))
  have e : A = (F ⁻¹' C ∪ (A \ F ⁻¹' C)) \ (F ⁻¹' C \ A) := by
    ext x
    by_cases ha : x ∈ A <;> by_cases hc : x ∈ F ⁻¹' C <;> simp [ha, hc]
  rw [e]
  exact ((hFm hC).union h1).diff h2

private theorem lineLaw_meas {Ω X Y : Type} {m : MeasurableSpace Ω} [MeasurableSpace X] [MeasurableSpace Y]
    {R : ℕ → Ω → X} {K : Ω → Y} (hR : ∀ n, Measurable[m] (R n)) (hK : Measurable[m] K) :
    Measurable[m] fun f => (fun n => R n f, K f) :=
  (measurable_pi_iff.2 hR).prodMk hK

/-- Two records which are functions of each other on a set which both see have the same events there. -/
private theorem lineLaw_inter (hsF : MeasurableSet[readSigma P F] s) (hsG : MeasurableSet[readSigma P G] s)
    {α : X → Y} (hα : Measurable α) (hGF : ∀ᵐ x ∂P, x ∈ s → G x = α (F x))
    {β : Y → X} (hβ : Measurable β) (hFG : ∀ᵐ x ∂P, x ∈ s → F x = β (G x)) (t : Set Ω) :
    MeasurableSet[readSigma P F] (s ∩ t) ↔ MeasurableSet[readSigma P G] (s ∩ t) := by
  constructor
  · intro h
    obtain ⟨hm, C, hC, hC'⟩ := N21_2FinK.mem_readSigma.1 h
    obtain ⟨-, E, hE, hE'⟩ := N21_2FinK.mem_readSigma.1 hsG
    refine N21_2FinK.mem_readSigma.2 ⟨hm, E ∩ β ⁻¹' C, hE.inter (hβ hC), ?_⟩
    filter_upwards [hC', hE', hFG] with x h1 h2 h3
    constructor
    · intro hx
      refine ⟨h2.1 hx.1, ?_⟩
      show β (G x) ∈ C
      rw [← h3 hx.1]
      exact h1.1 hx
    · intro hx
      have hxs : x ∈ s := h2.2 hx.1
      exact h1.2 (by rw [h3 hxs]; exact hx.2)
  · intro h
    obtain ⟨hm, C, hC, hC'⟩ := N21_2FinK.mem_readSigma.1 h
    obtain ⟨-, E, hE, hE'⟩ := N21_2FinK.mem_readSigma.1 hsF
    refine N21_2FinK.mem_readSigma.2 ⟨hm, E ∩ α ⁻¹' C, hE.inter (hα hC), ?_⟩
    filter_upwards [hC', hE', hGF] with x h1 h2 h3
    constructor
    · intro hx
      refine ⟨h2.1 hx.1, ?_⟩
      show α (F x) ∈ C
      rw [← h3 hx.1]
      exact h1.1 hx
    · intro hx
      have hxs : x ∈ s := h2.2 hx.1
      exact h1.2 (by rw [h3 hxs]; exact hx.2)

private theorem lineLaw_condExp [IsFiniteMeasure P] (hsF : MeasurableSet[readSigma P F] s)
    (h : ∀ t : Set Ω, MeasurableSet[readSigma P F] (s ∩ t) ↔ MeasurableSet[readSigma P G] (s ∩ t))
    (f : Ω → ℂ) : ∀ᵐ x ∂P, x ∈ s → condExp (readSigma P F) P f x = condExp (readSigma P G) P f x :=
  ae_imp_of_ae_restrict (condExp_ae_eq_restrict_of_measurableSpace_eq_on
    (N21_3.readSigma_le P F) (N21_3.readSigma_le P G) hsF h)

end Records

/-! ## The walls of the stopped lines -/

private theorem lineLaw_offTime_le {a : OffRay} (ha : Continuous a.u) {r s : ℝ} (hs : Stops.Hit a s)
    (hr : r ∈ Icc 0 s) : offTime a r ≤ offTime a s := by
  have hl := offTime_least ha hs
  obtain ⟨x, hx, hxr⟩ := intermediate_value_Icc hl.1.1 (size_cont ha _)
    (show r ∈ Icc (a.size 0) (a.size (offTime a s)) from
      ⟨(size_start ha).trans_le hr.1, hr.2.trans_eq hl.1.2.symm⟩)
  exact ((offTime_least ha ⟨x, hx.1, hxr⟩).2 ⟨hx.1, hxr⟩).trans hx.2

private theorem lineLaw_offTime_pos {a : OffRay} (ha : Continuous a.u) {s : ℝ} (hs : Stops.Hit a s)
    (h0 : 0 < s) : 0 < offTime a s := by
  have hl := offTime_least ha hs
  refine lt_of_le_of_ne hl.1.1 fun h => ?_
  have h1 := hl.1.2
  rw [← h, size_start ha] at h1
  exact h0.ne h1

private theorem lineLaw_sample {a : OffRay} {q : ℚ} (h : Stops.Hit a q) :
    a.sample q = some (offStopped a q) := by
  unfold OffRay.sample offStopped offTime
  exact ite_eq_left h

/-- The closure of the increasing stopped lines is the closure of the whole record. -/
private theorem lineLaw_closure {a : OffRay} (ha : Continuous a.u) {S : ℕ → ℝ}
    (hS : ∀ n, 0 < S n ∧ Stops.Hit a (S n))
    (he : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, a.size t ≤ S n) :
    closure (⋃ n, offSet (offStopped a (S n))) = offWhole a.sample := by
  have hc : Continuous fun s => Complex.exp (a.u s) := Complex.continuous_exp.comp ha
  refine Subset.antisymm (closure_minimal (iUnion_subset fun n => ?_) ?_) (closure_mono ?_)
  · have hτ : 0 < offTime a (S n) := lineLaw_offTime_pos ha (hS n).2 (hS n).1
    rw [offSet_stopped ha]
    change (fun s => Complex.exp (a.u s)) '' Icc 0 (offTime a (S n)) ⊆ offWhole a.sample
    rw [← closure_Ico hτ.ne]
    refine (image_closure_subset_closure_image hc).trans (closure_mono ?_)
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hs.1) (size_cont ha s)
    have hM : a.size x < S n := by
      by_contra hcon
      obtain ⟨y, hy, hyS⟩ := intermediate_value_Icc hx.1 (size_cont ha x)
        (show S n ∈ Icc (a.size 0) (a.size x) from
          ⟨(size_start ha).trans_le (hS n).1.le, le_of_not_gt hcon⟩)
      have := (offTime_least ha (hS n).2).2 ⟨hy.1, hyS⟩
      linarith [hy.2, hx.2, hs.2]
    have h0 : 0 ≤ a.size x := by
      have := hmax (left_mem_Icc.2 hs.1)
      simpa [size_start ha] using this
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hM
    have hq : Stops.Hit a q := Stops.hit_below ha (hS n).2 ⟨h0.trans hq1.le, hq2.le⟩
    have hsq : s ≤ offTime a q := by
      by_contra hcon
      have hl := offTime_least ha hq
      have := hmax (show offTime a q ∈ Icc 0 s from ⟨hl.1.1, (lt_of_not_ge hcon).le⟩)
      simp only [mem_ofPred_eq, hl.1.2] at this
      linarith
    refine mem_iUnion.2 ⟨q, mem_iUnion₂.2 ⟨offStopped a q, lineLaw_sample hq, ?_⟩⟩
    rw [offSet_stopped ha]
    exact ⟨s, ⟨hs.1, hsq⟩, rfl⟩
  · exact isClosed_closure
  · refine iUnion_subset fun q => iUnion₂_subset fun c hcq => ?_
    have hq : Stops.Hit a q := by
      by_contra h
      rw [Stops.sample_none h] at hcq
      exact Option.not_mem_none c hcq
    rw [lineLaw_sample hq] at hcq
    obtain rfl : offStopped a q = c := Option.some.inj hcq
    have hl := offTime_least ha hq
    obtain ⟨n, hn⟩ := (he _ hl.1.1).exists
    rw [hl.1.2] at hn
    refine Subset.trans ?_ (subset_iUnion _ n)
    rw [offSet_stopped ha, offSet_stopped ha]
    exact image_mono (Icc_subset_Icc_right (lineLaw_offTime_le ha (hS n).2 ⟨Stops.hit_nonneg hq, hn⟩))

/-- The Green covariance off the stopped lines tends to the covariance off the whole line. -/
private theorem lineLaw_green {U : Window} (hU : Greenian U ∨ U = ⊤) {a : OffRay} (ha : Arcy a) {S : ℕ → ℝ}
    (hS : ∀ n, 0 < S n ∧ Stops.Hit a (S n)) (hm : Monotone S)
    (he : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, a.size t ≤ S n) (φ : Test U) :
    Tendsto (fun n => greenCov (points U \ offSet (offStopped a (S n))) φ φ) atTop
      (𝓝 (greenCov (points U \ offWhole a.sample) φ φ)) := by
  have hc : Continuous fun s => Complex.exp (a.u s) := Complex.continuous_exp.comp ha.1
  have hτ : ∀ n, 0 < offTime a (S n) := fun n => lineLaw_offTime_pos ha.1 (hS n).2 (hS n).1
  have h := IGBlueprint.PrintedIV.greenCov_walls_tendsto (ι := Unit) U hU
    (fun _ n => offSet (offStopped a (S n))) (fun _ n => isClosed_offSet ha.1 _)
    (fun _ n => by
      rw [offSet_stopped ha.1]
      exact (isConnected_Icc (hτ n).le).image _ hc.continuousOn)
    (fun _ => by
      rw [offSet_stopped ha.1]
      obtain ⟨d, hd, -, hi⟩ := ha.2 (offTime a (S 0) / 2) (half_pos (hτ 0))
      set τ := offTime a (S 0) with hτ0
      have hτp : 0 < τ := hτ 0
      set e := min d (τ / 4) with hedef
      have he0 : 0 < e := lt_min hd (by linarith)
      have hed : e ≤ d := min_le_left _ _
      have heτ : e ≤ τ / 4 := min_le_right _ _
      refine ⟨a.pos (τ / 2), ⟨τ / 2, ⟨by linarith, by linarith⟩, rfl⟩,
        a.pos (τ / 2 + e), ⟨τ / 2 + e, ⟨by linarith, by linarith⟩, rfl⟩, fun hcon => ?_⟩
      have := hi (show τ / 2 ∈ Icc (τ / 2 - d) (τ / 2 + d) from ⟨by linarith, by linarith⟩)
        (show τ / 2 + e ∈ Icc (τ / 2 - d) (τ / 2 + d) from ⟨by linarith, by linarith⟩) hcon
      linarith)
    (fun _ i j hij => by
      simp only [offSet_stopped ha.1]
      exact image_mono (Icc_subset_Icc_right
        (lineLaw_offTime_le ha.1 (hS j).2 ⟨(hS i).1.le, hm hij⟩)))
    φ
  simp only [iUnion_const] at h
  rwa [lineLaw_closure ha.1 hS he] at h

/-- A test which the gauge allows has the same character at integer multiples before and after the pin. -/
private theorem lineLaw_pin {b : Background} {p : Seed} (hb : offCoreFits b p) (hP : 0 < period p.q)
    (h0 : 0 ∈ points b.U) (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) (g : Fld b.U) (t : ℤ) :
    cis ((t : ℝ) * b.gauge.pin g φ) = cis ((t : ℝ) * g φ) := by
  by_cases hU : b.U = ⊤
  · obtain ⟨n, hn⟩ := hφ hU
    have hg : b.gauge = .turns (period p.q) := by
      rcases hb with ⟨-, hU'⟩ | rfl
      · exact absurd hU hU'
      · rfl
    rw [hg, Lib.N25_2Pin.pin_turns ⟨0, h0⟩ hP]
    unfold Lib.N25_2Pin.canon
    rw [Lib.N25_2Pin.shift_apply]
    generalize (-⌊g (unitTest b.U) / period p.q⌋ : ℤ) = k
    have e : (t : ℝ) * (g φ + (k : ℝ) * period p.q * mass φ) =
        (t : ℝ) * g φ + ((t * k * n : ℤ) : ℝ) * (2 * π) := by
      push_cast
      linear_combination ((t : ℝ) * (k : ℝ)) * hn
    rw [e]
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h1 : Complex.exp ((((((t * k * n : ℤ) : ℝ) * (2 * π)) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I (t * k * n)]
      congr 1
      push_cast
      ring
    rw [h1, mul_one]
  · have hg : b.gauge = .absolute := by
      rcases hb with ⟨hb', -⟩ | rfl
      · rcases hb'.1 with ⟨-, -, -, hg⟩ | ⟨hg, -⟩
        · exact hg
        · exact absurd hg hU
      · exact absurd rfl hU
    rw [hg]; rfl

/-- The law at one stop, given the stopped line and the pinned mean. -/
private theorem lineLaw_stop {b : Background} [IsProbabilityMeasure b.law] {F : Fld b.U → OffRay}
    {T : Fld b.U → ℝ} {M : Fld b.U → Fld b.U} (hM : LineMean b F T M) {R : Fld b.U → Curve}
    {Q : Fld b.U → Fld b.U} (hQ : Measurable Q)
    (hgood : ∀ᵐ f ∂b.law, Continuous (F f).u ∧ offStopped (F f) (T f) = R f ∧ b.gauge.pin (M f) = Q f)
    (φ : Test b.U) (t : ℤ) (hpin : ∀ g : Fld b.U, cis ((t : ℝ) * b.gauge.pin g φ) = cis ((t : ℝ) * g φ)) :
    ∀ᵐ f ∂b.law, condExp (readSigma b.law fun f => (R f, Q f)) b.law (fun f => cis ((t : ℝ) * f φ)) f =
      charGaussian ((t : ℝ) * Q f φ) ((t : ℝ) ^ 2 * greenCov (points b.U \ offSet (R f)) φ φ) := by
  have hG' : readSigma b.law (fun h => (offStopped (F h) (T h), b.gauge.pin (M h))) ≤
      readSigma b.law (fun f => (R f, Q f)) := by
    refine lineLaw_le (D := id) measurable_id ?_
    filter_upwards [hgood] with f h
    simp only [id_eq, h.2.1, h.2.2]
  have hG'' : readSigma b.law (fun f => (R f, Q f)) ≤
      readSigma b.law (fun h => (offStopped (F h) (T h), b.gauge.pin (M h))) := by
    refine lineLaw_le (D := id) measurable_id ?_
    filter_upwards [hgood] with f h
    simp only [id_eq, h.2.1, h.2.2]
  have hGG := le_antisymm hG' hG''
  have hgreen := hM.mean.2.2.2.2.2.2 ((t : ℝ) • φ)
  rw [hGG] at hgreen
  have hMae : AEMeasurable M b.law := hM.mean.2.1
  set Z : Fld b.U → ℂ := fun f => cis ((id f - M f) ((t : ℝ) • φ)) with hZdef
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  have heval : ∀ ψ : Test b.U, Measurable fun g : Fld b.U => g ψ := fun ψ =>
    LQGMetric.measurable_distOn_iff.1 measurable_id ψ
  set c : Fld b.U → ℝ := fun f => Q f φ with hcdef
  have hcm : Measurable[readSigma b.law fun f => (R f, Q f)] c := by
    intro S hS
    refine N21_2FinK.mem_readSigma.2 ⟨(heval φ).comp hQ hS, {z | z.2 φ ∈ S},
      (heval φ).comp measurable_snd hS, ae_of_all _ fun f => Iff.rfl⟩
  set C : Fld b.U → ℂ := fun f => cis ((t : ℝ) * c f) with hCdef
  have hCm : StronglyMeasurable[readSigma b.law fun f => (R f, Q f)] C :=
    (hcis.measurable.comp (hcm.const_mul (t : ℝ))).stronglyMeasurable
  have hsplit : (fun f => cis ((t : ℝ) * f φ)) =ᵐ[b.law] C * Z := by
    filter_upwards [hgood] with f h
    have h1 : (id f - M f) ((t : ℝ) • φ) = (t : ℝ) * (f φ - M f φ) := by
      rw [map_smul, smul_eq_mul]
      rfl
    have h2 : cis ((t : ℝ) * M f φ) = C f := by
      rw [← hpin (M f), h.2.2]
    simp only [Pi.mul_apply, hZdef]
    rw [h1, ← h2]
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hnorm : ∀ x : ℝ, ‖cis x‖ = 1 := fun x => Lib.norm_cis x
  have hZi : Integrable Z b.law := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun f => (hnorm _).le)
    have h1 : AEMeasurable (fun f => (t : ℝ) * (f φ - M f φ)) b.law :=
      ((heval φ).aemeasurable.sub ((heval φ).comp_aemeasurable hMae)).const_mul _
    refine ((hcis.measurable.comp_aemeasurable h1).congr (ae_of_all _ fun f => ?_)).aestronglyMeasurable
    simp only [Function.comp_apply, hZdef]
    rw [map_smul, smul_eq_mul]
    rfl
  have hCZi : Integrable (C * Z) b.law :=
    hZi.bdd_mul (c := 1) (hCm.mono (N21_3.readSigma_le _ _)).aestronglyMeasurable
      (ae_of_all _ fun f => (hnorm _).le)
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hCm
    (show Integrable (fun w => ContinuousLinearMap.mul ℝ ℂ (C w) (Z w)) b.law from hCZi) hZi
  filter_upwards [condExp_congr_ae (m := readSigma b.law fun f => (R f, Q f)) hsplit, hpull, hgreen,
    hgood] with f h1 h2 h3 h
  refine h1.trans (h2.trans ?_)
  show C f * condExp (readSigma b.law fun f => (R f, Q f)) b.law Z f = _
  have h4 : condExp (readSigma b.law fun f => (R f, Q f)) b.law Z f =
      charGaussian 0 ((t : ℝ) ^ 2 * greenCov (points b.U \ offSet (R f)) φ φ) := by
    refine h3.trans ?_
    have hopen : IsOpen (points b.U \ offSet (offStopped (F f) (T f))) := by
      refine b.U.isOpen.sdiff ?_
      exact isClosed_offSet h.1 _
    have hpts : points (win (points b.U \ offSet (offStopped (F f) (T f)))) =
        points b.U \ offSet (R f) := by
      rw [← h.2.1]
      exact hopen.interior_eq
    have hsm : greenCov (points b.U \ offSet (R f)) ((t : ℝ) • φ : Test b.U) ((t : ℝ) • φ : Test b.U) =
        (t : ℝ) ^ 2 * greenCov (points b.U \ offSet (R f)) φ φ :=
      Lib.N29_7.Limit.zeroGFFTestCov_smul_any _ _ _
    simp only [Function.comp_apply, hpts, hsm]
    rfl
  rw [h4]
  unfold charGaussian C cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## Gluing the laws on countably many events -/

private theorem lineLaw_piece {Ω : Type} [MeasurableSpace Ω] (B : ℕ → Set Ω) (hB : ∀ k, MeasurableSet (B k))
    (c : ℕ → Ω → ℝ) (hc : ∀ k, Measurable (c k)) :
    ∃ cw : Ω → ℝ, Measurable cw ∧ ∀ k, EqOn cw (c k) (disjointed B k) :=
  exists_measurable_piecewise (disjointed B) (fun k => MeasurableSet.disjointed hB k) c hc
    fun _ _ hik f hf => absurd (disjoint_disjointed B hik) (not_disjoint_iff.2 ⟨f, hf.1, hf.2⟩)

private theorem lineLaw_glue {Ω : Type} {H mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {Y V : Ω → ℝ}
    (B : ℕ → Set Ω) (hB : ∀ k, MeasurableSet[H] (B k)) (hcover : ∀ᵐ f ∂P, ∃ k, f ∈ B k)
    (c : ℕ → Ω → ℝ) (hc : ∀ (k : ℕ) (S : Set ℝ), MeasurableSet S → MeasurableSet[H] (B k ∩ c k ⁻¹' S))
    (hlaw : ∀ (k : ℕ) (t : ℤ), ∀ᵐ f ∂P, f ∈ B k →
      condExp H P (fun f => cis ((t : ℝ) * Y f)) f =
        charGaussian ((t : ℝ) * c k f) ((t : ℝ) ^ 2 * V f)) :
    NorZ P H univ Y V := by
  set c' : ℕ → Ω → ℝ := fun k f => if f ∈ B k then c k f else 0 with hc'def
  have hc'm : ∀ k, Measurable[H] (c' k) := by
    intro k S hS
    have e : c' k ⁻¹' S = (B k ∩ c k ⁻¹' S) ∪ ((B k)ᶜ ∩ (fun _ => (0 : ℝ)) ⁻¹' S) := by
      ext f
      by_cases hf : f ∈ B k <;> simp [hc'def, hf]
    rw [e]
    exact (hc k S hS).union ((hB k).compl.inter (MeasurableSet.const _))
  obtain ⟨cw, hcwm, hcw⟩ := @lineLaw_piece Ω H B hB c' hc'm
  refine ⟨cw, hcwm, fun t => ?_⟩
  filter_upwards [ae_all_iff.2 fun k => hlaw k t, hcover] with f h1 h2 _
  have h3 : f ∈ ⋃ k, disjointed B k := by
    rw [iUnion_disjointed]
    exact mem_iUnion.2 h2
  obtain ⟨k, hk'⟩ := mem_iUnion.1 h3
  have hkB : f ∈ B k := disjointed_subset B k hk'
  rw [h1 k hkB, hcw k hk']
  simp only [hc'def, ite_eq_left hkB]

/-- The variance of a normal law is measurable for the σ-algebra of the condition. -/
private theorem lineLaw_variance {Ω : Type} {H mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} {Y V : Ω → ℝ}
    (h : NorZ P H univ Y V) : AEStronglyMeasurable[H] V P := by
  obtain ⟨c, -, hc⟩ := h
  have hV : V =ᵐ[P] fun f => -2 * Real.log ‖condExp H P (fun f => cis (((1 : ℤ) : ℝ) * Y f)) f‖ := by
    filter_upwards [hc 1] with f h
    rw [h (mem_univ f)]
    have h2 : ∀ m w : ℝ, ‖charGaussian m w‖ = Real.exp (-w / 2) := fun m w => by
      unfold charGaussian
      rw [Complex.norm_exp]
      congr 1
      simp [neg_div]
    rw [h2, Real.log_exp]
    push_cast
    ring
  refine AEStronglyMeasurable.congr ?_ hV.symm
  exact ((Real.measurable_log.comp stronglyMeasurable_condExp.norm.measurable).const_mul
    (-2)).stronglyMeasurable.aestronglyMeasurable

/-- **The law of one line**, given the mean of a stopped line as a function of the line and of its height. -/
theorem nor_line_of_mean {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U)
    {v : ℝ} {F : Fld b.U → OffRay} (hF : OffGraph b p u v F)
    {W : ArcRule} {N : ℝ → Fld b.U → ℤ} (hN : IsHeight b p v F W N)
    {T : ℕ → Fld b.U → ℝ} (hT : ∀ n, LineStop b F (T n))
    (hm : ∀ᵐ f ∂b.law, Monotone fun n => T n f)
    (he : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f)
    (hmean : ∀ (S : Fld b.U → ℝ) (M : Fld b.U → Fld b.U), LineStop b F S → LineMean b F S M → ∀ q : ℝ, 0 < q →
      ∃ g : Curve × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, q ≤ S f →
        b.gauge.pin (M f) = g (offStopped (F f) (S f), if b.U = ⊤ then 0 else N q f))
    (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) :
    AEStronglyMeasurable[readSigma b.law (lineRecord b F N)]
        (fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ) b.law ∧
      NorZ b.law (readSigma b.law (lineRecord b F N)) univ (fun f => f φ)
        (fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ) := by
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  have hP : 0 < period p.q := Lib.N26_1.period_pos hflow
  have : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hflow
  have : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn _
  have hD : Greenian b.U ∨ b.U = ⊤ := by
    rcases hb with ⟨hb', -⟩ | rfl
    · rcases hb'.1 with ⟨hg, -⟩ | ⟨hg, -⟩
      · exact Or.inl hg
      · exact Or.inr hg
    · exact Or.inr rfl
  have hpinφ := lineLaw_pin hb hP h0 φ hφ
  have hae : AEMeasurable F b.law := hF.1.aemeasurable
  have hmax : ∀ᵐ f ∂b.law, (F f).maximal b.U u := hF.2.mono fun _ h => h.1.1
  choose M hM using fun n => exists_lineMean hb hp hk h0 hu hF (hT n)
  have hRae : ∀ n, AEMeasurable (fun f => offStopped (F f) (T n f)) b.law := fun n =>
    aemeasurable_reachedStop hae hmax (hT n)
  set R : ℕ → Fld b.U → Curve := fun n => (hRae n).mk _ with hRdef
  have hR : ∀ n, Measurable (R n) := fun n => (hRae n).measurable_mk
  have hPae : ∀ n, AEMeasurable (fun f => b.gauge.pin (M n f)) b.law := fun n => (hM n).mean.2.2.1.1
  set Q : ℕ → Fld b.U → Fld b.U := fun n => (hPae n).mk _ with hQdef
  have hQ : ∀ n, Measurable (Q n) := fun n => (hPae n).measurable_mk
  set K : ℝ → Fld b.U → ℤ := fun q f => if b.U = ⊤ then 0 else N q f with hKdef
  have hK : ∀ q, Measurable (K q) := fun q => Measurable.ite (MeasurableSet.const _) measurable_const (hN.meas q)
  have hgood : ∀ᵐ f ∂b.law, Arcy (F f) ∧ (∀ n, 0 < T n f ∧ Stops.Hit (F f) (T n f)) ∧
      (Monotone fun n => T n f) ∧ (∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F f).size t ≤ T n f) ∧
      (∀ n, offStopped (F f) (T n f) = R n f) ∧ (∀ n, b.gauge.pin (M n f) = Q n f) := by
    filter_upwards [hmax, ae_all_iff.2 fun n => (hT n).2, hm, he, ae_all_iff.2 fun n => (hRae n).ae_eq_mk,
      ae_all_iff.2 fun n => (hPae n).ae_eq_mk] with f h1 h2 h3 h4 h5 h6
    exact ⟨arcy_of_maximal h1, h2, h3, h4, h5, h6⟩
  have hsize : ∀ᵐ f ∂b.law, ∀ n, curveSize (R n f) = T n f := by
    filter_upwards [hgood] with f h n
    rw [← h.2.2.2.2.1 n]
    exact curveSize_stopped h.1.1 (h.2.1 n).2
  set Y : Fld b.U → ℝ := fun f => f φ with hYdef
  set V : ℕ → Fld b.U → ℝ := fun n f => greenCov (points b.U \ offSet (R n f)) φ φ with hVdef
  set Vw : Fld b.U → ℝ := fun f => greenCov (points b.U \ offWhole (F f).sample) φ φ with hVwdef
  have hlim : ∀ᵐ f ∂b.law, Tendsto (fun n => V n f) atTop (𝓝 (Vw f)) := by
    filter_upwards [hgood] with f h
    simp only [hVdef, ← h.2.2.2.2.1]
    exact lineLaw_green hD h.1 h.2.1 h.2.2.1 h.2.2.2.1 φ
  have hlaw : ∀ (n : ℕ) (t : ℤ), ∀ᵐ f ∂b.law,
      condExp (readSigma b.law fun f => (R n f, Q n f)) b.law (fun f => cis ((t : ℝ) * Y f)) f =
        charGaussian ((t : ℝ) * Q n f φ) ((t : ℝ) ^ 2 * V n f) := fun n t =>
    lineLaw_stop (hM n) (hQ n)
      (hgood.mono fun _ h => ⟨h.1.1, h.2.2.2.2.1 n, h.2.2.2.2.2 n⟩) φ t (fun g => hpinφ g t)
  -- the records of the line and the height at a reference size
  set Hq : ℝ → ℕ → MeasurableSpace (Fld b.U) := fun q n => readSigma b.law fun f => (R n f, K q f) with hHqdef
  have hHqle := fun q n => N21_3.readSigma_le b.law fun f => (R n f, K q f)
  have hHqmono : ∀ q, Monotone (Hq q) := by
    intro q
    refine monotone_nat_of_le_succ fun n => ?_
    obtain ⟨cut, hcut, hc⟩ := reachedStop_cut hmax (hT n) (hT (n + 1)) (hm.mono fun _ h => h n.le_succ)
    refine lineLaw_le (D := fun z => (cut z.1, z.2))
      ((hcut.comp measurable_fst).prodMk measurable_snd) ?_
    filter_upwards [hc, hgood] with f h1 h
    show (R n f, K q f) = (cut (R (n + 1) f), K q f)
    rw [← h.2.2.2.2.1 n, ← h.2.2.2.2.1 (n + 1), ← h1]
  set pair : ℝ → Fld b.U → (ℕ → Curve) × ℤ := fun q f => (fun n => R n f, K q f) with hpairdef
  have hpairm : ∀ q, Measurable (pair q) := fun q => (measurable_pi_iff.2 hR).prodMk (hK q)
  have hsup : ∀ q, ⨆ n, Hq q n = readSigma b.law (pair q) := by
    intro q
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · exact lineLaw_le (D := fun z : (ℕ → Curve) × ℤ => (z.1 n, z.2))
        (((measurable_pi_apply n).comp measurable_fst).prodMk measurable_snd) (ae_of_all _ fun _ => rfl)
    have hmemR : ∀ n, Measurable[Hq q n] fun f => (R n f, K q f) := fun n S hS =>
      N21_2FinK.mem_readSigma.2 ⟨(hR n).prodMk (hK q) hS, S, hS, ae_of_all _ fun _ => Iff.rfl⟩
    refine lineLaw_le_of (hpairm q) (lineLaw_meas (fun n => ?_) ?_) fun Z hZ h0Z => ?_
    · exact (measurable_fst.comp (hmemR n)).mono (le_iSup (Hq q) n) le_rfl
    · exact (measurable_snd.comp (hmemR 0)).mono (le_iSup (Hq q) 0) le_rfl
    · have h1 : MeasurableSet[Hq q 0] Zᶜ :=
        N21_3.measurableSet_readSigma_of_ae _ _ hZ.compl (measure_eq_zero_iff_ae_notMem.1 h0Z)
      have h2 : MeasurableSet[Hq q 0] Z := by simpa using h1.compl
      exact le_iSup (Hq q) 0 _ h2
  -- the reference size is read from the stopped lines
  set Dset : ℕ → Set (ℕ → Curve) := fun j => {x | (∃ n, 1 / ((j : ℝ) + 1) ≤ curveSize (x n)) ∧
    ∀ i < j, ¬ ∃ n, 1 / ((i : ℝ) + 1) ≤ curveSize (x n)} with hDsetdef
  have hex : ∀ r : ℝ, MeasurableSet {x : ℕ → Curve | ∃ n, r ≤ curveSize (x n)} := by
    intro r
    rw [ofPred_exists]
    exact .iUnion fun n => measurableSet_le measurable_const (measurable_curveSize.comp (measurable_pi_apply n))
  have hDm : ∀ j, MeasurableSet (Dset j) := by
    intro j
    have e : Dset j = {x | ∃ n, 1 / ((j : ℝ) + 1) ≤ curveSize (x n)} ∩
        ⋂ i < j, {x | ∃ n, 1 / ((i : ℝ) + 1) ≤ curveSize (x n)}ᶜ := by
      ext x
      simp only [hDsetdef, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    rw [e]
    exact (hex _).inter (.iInter fun i => .iInter fun _ => (hex _).compl)
  have hhit : ∀ᵐ f ∂b.law, ∀ j : ℕ, Stops.Hit (F f) (1 / ((j : ℝ) + 1)) ↔
      ∃ n, 1 / ((j : ℝ) + 1) ≤ curveSize (R n f) := by
    filter_upwards [hgood, hsize] with f h hs j
    constructor
    · rintro ⟨t, ht, htj⟩
      obtain ⟨n, hn⟩ := (h.2.2.2.1 t ht).exists
      exact ⟨n, by rw [hs n, ← htj]; exact hn⟩
    · rintro ⟨n, hn⟩
      rw [hs n] at hn
      exact Stops.hit_below h.1.1 (h.2.1 n).2 ⟨by positivity, hn⟩
  set D : ℕ → Set (Fld b.U) := fun j => (fun f n => R n f) ⁻¹' Dset j with hDdef
  have href : ∀ᵐ f ∂b.law, ∀ j, f ∈ D j → refSize (F f) 1 = 1 / ((j : ℝ) + 1) := by
    filter_upwards [hhit] with f h j hj
    have hle : ∀ i : ℕ, 1 / ((i : ℝ) + 1) ≤ 1 := fun i => by
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℝ) ≤ (i : ℝ) from i.cast_nonneg]
    have hl : IsLeast {i : ℕ | 1 / ((i : ℝ) + 1) ≤ 1 ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = 1 / ((i : ℝ) + 1)} j := by
      refine ⟨⟨hle j, (h j).2 hj.1⟩, fun i hi => ?_⟩
      by_contra hcon
      exact hj.2 i (lt_of_not_ge hcon) ((h i).1 hi.2)
    unfold refSize
    rw [hl.csInf_eq]
  -- the whole line is read from the stopped lines, and conversely
  obtain ⟨-, join, hjoin, hjoin'⟩ := reachedStop_generate (q := 1) hae hmax hT
    (he.mono fun f h t ht _ => (h t ht).exists)
  have hpast : ∀ n, Recovers b.law (fun f => offPast (F f) 1) (fun f => offStopped (F f) (T n f)) := fun n =>
    reachedStop_of_past hae hmax (hT n) ((hT n).2.mono fun _ h => Stops.hit_le_one h.2)
  choose back hback hback' using fun n => (hpast n).2
  have hjR : ∀ᵐ f ∂b.law, join (fun n => R n f) = (F f).sample := by
    filter_upwards [hjoin', hgood] with f h1 h
    have e : (fun n => R n f) = fun n => offStopped (F f) (T n f) := funext fun n => (h.2.2.2.2.1 n).symm
    rw [← offPast_eq_sample (F f) le_rfl, ← h1, e]
  have hRb : ∀ᵐ f ∂b.law, (fun n => R n f) = fun n => back n (F f).sample := by
    filter_upwards [ae_all_iff.2 hback', hgood] with f h1 h
    funext n
    rw [← offPast_eq_sample (F f) le_rfl, h1 n, h.2.2.2.2.1]
  have hrec : ∀ f, lineRecord b F N f = ((F f).sample, K (refSize (F f) 1) f) := fun f => rfl
  have hDH : ∀ j, MeasurableSet[readSigma b.law (lineRecord b F N)] (D j) := by
    intro j
    refine N21_2FinK.mem_readSigma.2 ⟨measurable_pi_iff.2 hR (hDm j),
      (fun z => fun n => back n z.1) ⁻¹' Dset j,
      (measurable_pi_iff.2 fun n => (hback n).comp measurable_fst) (hDm j), ?_⟩
    filter_upwards [hRb] with f h
    simp only [hDdef, mem_preimage, hrec, h]
  have hDq : ∀ q j, MeasurableSet[readSigma b.law (pair q)] (D j) := fun q j =>
    N21_2FinK.mem_readSigma.2 ⟨measurable_pi_iff.2 hR (hDm j), Prod.fst ⁻¹' Dset j,
      measurable_fst (hDm j), ae_of_all _ fun _ => Iff.rfl⟩
  have htrans : ∀ (j : ℕ) (t : Set (Fld b.U)),
      MeasurableSet[readSigma b.law (pair (1 / ((j : ℝ) + 1)))] (D j ∩ t) ↔
        MeasurableSet[readSigma b.law (lineRecord b F N)] (D j ∩ t) := by
    intro j t
    refine lineLaw_inter (hDq _ j) (hDH j) (α := fun z => (join z.1, z.2))
      ((hjoin.comp measurable_fst).prodMk measurable_snd) ?_
      (β := fun z => (fun n => back n z.1, z.2))
      ((measurable_pi_iff.2 fun n => (hback n).comp measurable_fst).prodMk measurable_snd) ?_ t
    · filter_upwards [hjR, href] with f h1 h2 hf
      simp only [hrec, hpairdef, h1, h2 j hf]
    · filter_upwards [hRb, href] with f h1 h2 hf
      simp only [hrec, hpairdef, h1, h2 j hf]
  -- the law on one event
  set E : ℝ → ℕ → Set (Fld b.U) := fun q m => {f | q ≤ curveSize (R m f)} with hEdef
  have hEm : ∀ q m, MeasurableSet (E q m) := fun q m =>
    measurableSet_le measurable_const (measurable_curveSize.comp (hR m))
  have hpiece : ∀ (j m : ℕ), NorZ b.law (readSigma b.law (pair (1 / ((j : ℝ) + 1))))
      (E (1 / ((j : ℝ) + 1)) m) Y Vw := by
    intro j m
    set q : ℝ := 1 / ((j : ℝ) + 1) with hqdef
    have hq : 0 < q := by positivity
    have hstage : ∀ n, m ≤ n → NorZ b.law (Hq q n) (E q m) Y (V n) := by
      intro n hmn
      obtain ⟨g, hg, hg'⟩ := hmean (T n) (M n) (hT n) (hM n) q hq
      obtain ⟨gN, hgN, hgN'⟩ : ∃ gN : Curve × Fld b.U → ℤ, Measurable gN ∧ ∀ᵐ f ∂b.law, q ≤ T n f →
          K q f = gN (offStopped (F f) (T n f), b.gauge.pin (M n f)) := by
        by_cases hU : b.U = ⊤
        · exact ⟨fun _ => 0, measurable_const, ae_of_all _ fun f _ => by simp [hKdef, hU]⟩
        · obtain ⟨gN, hgN, h⟩ := read_height_of_mean hb hp hk hF hN (hT n) (hM n) hq hU
          refine ⟨gN, hgN, h.mono fun f hf hqf => ?_⟩
          simp only [hKdef, ite_eq_right hU]
          exact hf hqf
      have hs1 : MeasurableSet[readSigma b.law fun f => (R n f, Q n f)] (E q n) :=
        N21_2FinK.mem_readSigma.2 ⟨hEm q n, {z | q ≤ curveSize z.1},
          measurableSet_le measurable_const (measurable_curveSize.comp measurable_fst),
          ae_of_all _ fun _ => Iff.rfl⟩
      have hs2 : MeasurableSet[Hq q n] (E q n) :=
        N21_2FinK.mem_readSigma.2 ⟨hEm q n, {z | q ≤ curveSize z.1},
          measurableSet_le measurable_const (measurable_curveSize.comp measurable_fst),
          ae_of_all _ fun _ => Iff.rfl⟩
      have hQg : ∀ᵐ f ∂b.law, f ∈ E q n → Q n f = g (R n f, K q f) := by
        filter_upwards [hg', hgood, hsize] with f h1 h h2 hf
        have hqT : q ≤ T n f := by
          rw [← h2 n]
          exact hf
        rw [← h.2.2.2.2.2 n, h1 hqT, h.2.2.2.2.1 n]
      have hKg : ∀ᵐ f ∂b.law, f ∈ E q n → K q f = gN (R n f, Q n f) := by
        filter_upwards [hgN', hgood, hsize] with f h1 h h2 hf
        have hqT : q ≤ T n f := by
          rw [← h2 n]
          exact hf
        rw [h1 hqT, h.2.2.2.2.1 n, h.2.2.2.2.2 n]
      have hloc := lineLaw_inter (P := b.law) hs1 hs2 (α := fun z => (z.1, gN z))
        (measurable_fst.prodMk hgN) (hKg.mono fun f h hf => by simp only [h hf])
        (β := fun z => (z.1, g z)) (measurable_fst.prodMk hg) (hQg.mono fun f h hf => by simp only [h hf])
      have hgK : Measurable[Hq q n] fun f => g (R n f, K q f) := by
        have h1 : Measurable[Hq q n] fun f => (R n f, K q f) := fun S hS =>
          N21_2FinK.mem_readSigma.2 ⟨(hR n).prodMk (hK q) hS, S, hS, ae_of_all _ fun _ => Iff.rfl⟩
        exact hg.comp h1
      refine ⟨fun f => g (R n f, K q f) φ,
        (LQGMetric.measurable_distOn_iff.1 measurable_id φ).comp hgK, fun t => ?_⟩
      filter_upwards [hlaw n t, lineLaw_condExp hs1 hloc (fun f => cis ((t : ℝ) * Y f)), hQg,
        hsize, hgood] with f h1 h2 h3 h4 h hf
      have hfn : f ∈ E q n := by
        show q ≤ curveSize (R n f)
        have hfm : q ≤ curveSize (R m f) := hf
        rw [h4 m] at hfm
        rw [h4 n]
        exact hfm.trans (h.2.2.1 hmn)
      rw [← h2 hfn, h1, h3 hfn]
    have h := limNorZ b.law (fun k => Hq q (m + k)) (E q m) Y Vw (fun k => V (m + k))
      (fun i k hik => hHqmono q (by omega)) (fun k => hHqle q _) (hEm q m)
      (LQGMetric.measurable_distOn_iff.1 measurable_id φ).aemeasurable
      (fun k => hstage _ (by omega))
      (hlim.mono fun f h _ => by
        simp only [Nat.add_comm m]
        exact (tendsto_add_atTop_iff_nat m).2 h)
    have e : ⨆ k, Hq q (m + k) = readSigma b.law (pair q) := by
      rw [← hsup q]
      refine le_antisymm (iSup_le fun k => le_iSup (Hq q) _) (iSup_le fun n => ?_)
      exact le_iSup_of_le n (hHqmono q (Nat.le_add_left n m))
    rwa [e] at h
  -- gluing
  choose c hcm hc using fun z : ℕ × ℕ => hpiece z.1 z.2
  set B : ℕ → Set (Fld b.U) := fun k =>
    D k.unpair.1 ∩ E (1 / ((k.unpair.1 : ℝ) + 1)) k.unpair.2 with hBdef
  have hEq : ∀ q m, MeasurableSet[readSigma b.law (pair q)] (E q m) := fun q m =>
    N21_2FinK.mem_readSigma.2 ⟨hEm q m, {z | q ≤ curveSize (z.1 m)},
      measurableSet_le measurable_const
        (measurable_curveSize.comp ((measurable_pi_apply m).comp measurable_fst)),
      ae_of_all _ fun _ => Iff.rfl⟩
  have hcover : ∀ᵐ f ∂b.law, ∃ k, f ∈ B k := by
    filter_upwards [hgood, hhit, hsize] with f h h1 h2
    have hne : ∃ j : ℕ, Stops.Hit (F f) (1 / ((j : ℝ) + 1)) := by
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (h.2.1 0).1
      exact ⟨j, Stops.hit_below h.1.1 (h.2.1 0).2 ⟨by positivity, hj.le⟩⟩
    obtain ⟨m, hm'⟩ := (h1 (Nat.find hne)).1 (Nat.find_spec hne)
    refine ⟨Nat.pair (Nat.find hne) m, ?_⟩
    simp only [hBdef, Nat.unpair_pair]
    exact ⟨⟨⟨m, hm'⟩, fun i hi hcon => Nat.find_min hne hi ((h1 i).2 hcon)⟩, hm'⟩
  have hnor : NorZ b.law (readSigma b.law (lineRecord b F N)) univ Y Vw := by
    refine lineLaw_glue B (fun k => (htrans _ _).1 ((hDq _ _).inter (hEq _ _)))
      hcover (fun k => c k.unpair) (fun k S hS => ?_) (fun k t => ?_)
    · have h2 : MeasurableSet[readSigma b.law (pair (1 / ((k.unpair.1 : ℝ) + 1)))]
          (D k.unpair.1 ∩ (E (1 / ((k.unpair.1 : ℝ) + 1)) k.unpair.2 ∩ c k.unpair ⁻¹' S)) :=
        (hDq _ _).inter ((hEq _ _).inter (hcm _ hS))
      have h3 := (htrans _ _).1 h2
      rwa [← inter_assoc] at h3
    · have hs : MeasurableSet[readSigma b.law (pair (1 / ((k.unpair.1 : ℝ) + 1)))] (D k.unpair.1) := hDq _ _
      filter_upwards [hc k.unpair t, lineLaw_condExp hs (htrans k.unpair.1) (fun f => cis ((t : ℝ) * Y f))]
        with f h1 h2 hf
      rw [← h2 hf.1]
      exact h1 hf.2
  exact ⟨lineLaw_variance hnor, hnor⟩

end IGBlueprint.PrintedP5
