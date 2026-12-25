import IGBlueprint.Lib.PrintedP5B7
import IGBlueprint.Lib.PrintedP5B7Defs
import IGBlueprint.Lib.PrintedP5B7Whole
import IGBlueprint.Lib.PrintedP5HeightRead
import IGBlueprint.Lib.PrintedP5Means
import IGBlueprint.Lib.PrintedP5Stops
import IGBlueprint.Lib.PrintedP5SizePoint
import IGBlueprint.Lib.PrintedP5SizeCut
import IGBlueprint.Lib.PrintedP5Near
import IGBlueprint.Lib.PrintedP5Read
import IGBlueprint.Lib.N30_5FinMkNor
import IGBlueprint.Lib.N30_5FinMkLim
import IGBlueprint.Lib.N29_7TerminalLimit
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N46_1TailRead
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_2

/-!
# The field given the whole of one line and a part of the other

Two lines are run from two starting points. The whole of the second line, the first line up to a
given size, and the heights which are seen at the reference sizes are recorded. Given this record
the value of the field on a test function is normal; its variance is the Green covariance of the
domain off the recorded parts of the lines, and its mean is a function of the record.

The proof first conditions on the two lines stopped at two stopping times, where the mean of the
field is known by hypothesis. It then lets the stopping times grow, so that the stopped lines fill
up the recorded parts, and finally glues the events on which the reference sizes take given values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical symmDiff

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.PrintedP5.Stops (Hit len measurable_len len_stopped hit_below hit_nonneg sample_some sample_none)
open IGBlueprint.Lib.N46_2Fin (Arcy size_lt)
open IGBlueprint.Lib.N30_2Ker (readSigma_le readSigma_mono measurable_mk_readSigma measurable_eval_fld)

/-! ## Normal variables given a σ-algebra, for integer multiples -/

section Generic

variable {Ω : Type} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

-- Adapted from the proof of `nor_mono` for integer multiples.
/-- A smaller event and an almost surely equal variance. -/
private theorem norZ_mono {E E' : Set Ω} {Y V V' : Ω → ℝ} (h : NorZ P G E Y V)
    (hE : ∀ᵐ x ∂P, x ∈ E' → x ∈ E ∧ V x = V' x) : NorZ P G E' Y V' := by
  obtain ⟨c, hc, h1⟩ := h
  refine ⟨c, hc, fun t => ?_⟩
  filter_upwards [h1 t, hE] with x h2 h3 h4
  rw [h2 (h3 h4).1, (h3 h4).2]

/-- On a null event every variable is normal. -/
private theorem norZ_of_null {E : Set Ω} {Y V : Ω → ℝ} (h : ∀ᵐ x ∂P, x ∉ E) : NorZ P G E Y V :=
  ⟨fun _ => 0, measurable_const, fun _ => h.mono fun _ hx hxE => absurd hxE hx⟩

-- Adapted from the proof of `nor_local` for integer multiples.
/-- Two σ-algebras with the same trace on an event `E₀` which contains `E`. -/
private theorem norZ_local [IsProbabilityMeasure P] {E E₀ : Set Ω} {Y V : Ω → ℝ}
    (hG : G ≤ mΩ) (hG' : G' ≤ mΩ) (h₀ : MeasurableSet[G] E₀)
    (ht : ∀ T, MeasurableSet[G] (E₀ ∩ T) ↔ MeasurableSet[G'] (E₀ ∩ T)) (h : NorZ P G E Y V)
    (hE : ∀ᵐ x ∂P, x ∈ E → x ∈ E₀) : NorZ P G' E Y V := by
  obtain ⟨c, hc, h1⟩ := h
  have h₀' : MeasurableSet[G'] E₀ := by
    have := (ht univ).1 (by rwa [inter_univ]); rwa [inter_univ] at this
  refine ⟨E₀.indicator c, fun B hB => ?_, fun t => ?_⟩
  · have e : E₀.indicator c ⁻¹' B = (E₀ ∩ c ⁻¹' B) ∪ (E₀ᶜ ∩ {x | (0 : ℝ) ∈ B}) := by
      ext x
      by_cases hx : x ∈ E₀ <;> simp [hx]
    rw [e]
    exact MeasurableSet.union ((ht _).1 (MeasurableSet.inter h₀ (hc hB)))
      (MeasurableSet.inter h₀'.compl (MeasurableSet.const _))
  · have h2 := (ae_restrict_iff' (hG _ h₀)).1
      (condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := P) (f := fun y => cis ((t : ℝ) * Y y)) hG hG' h₀ ht)
    filter_upwards [h1 t, h2, hE] with x a1 a2 a6 hx
    rw [indicator_of_mem (a6 hx), ← a2 (a6 hx)]
    exact a1 hx

-- Adapted from the proof of `nor_glue` for integer multiples.
/-- Countably many events which cover `E`. -/
private theorem norZ_glue {E : Set Ω} {Y V : Ω → ℝ} {A : ℕ → Set Ω}
    (hA : ∀ k, MeasurableSet[G] (A k)) (h : ∀ k, NorZ P G (A k ∩ E) Y V)
    (hc : ∀ᵐ x ∂P, x ∈ E → ∃ k, x ∈ A k) : NorZ P G E Y V := by
  choose c hcm hce using h
  have hex : ∀ x, ∃ k, x ∈ A k ∨ ∀ l, x ∉ A l := fun x => by
    by_cases hx : ∃ k, x ∈ A k
    · obtain ⟨k, hk⟩ := hx; exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr fun l hl => hx ⟨l, hl⟩⟩
  refine ⟨fun x => c (Nat.find (hex x)) x, Measurable.find hcm (fun k => ?_) hex, fun t => ?_⟩
  · have e : {x | x ∈ A k ∨ ∀ l, x ∉ A l} = A k ∪ ⋂ l, (A l)ᶜ := by ext x; simp
    rw [e]
    exact (hA k).union (MeasurableSet.iInter fun l => (hA l).compl)
  · filter_upwards [ae_all_iff.2 fun k => hce k t, hc] with x h1 h2 hx
    obtain ⟨k, hk⟩ := h2 hx
    have h3 : x ∈ A (Nat.find (hex x)) := (Nat.find_spec (hex x)).resolve_right fun h => h k hk
    exact h1 _ ⟨h3, hx⟩

private theorem norm_charGaussian (a v : ℝ) : ‖charGaussian a v‖ = Real.exp (-(v / 2)) := by
  rw [N30_5Fin.charG_cis, norm_mul, N30_5Fin.norm_cisR, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- The variance of a normal variable given `G` is known to `G`: it is read off the modulus of the
conditional characteristic function at one. -/
private theorem aesm_of_norZ {Y V : Ω → ℝ} (h : NorZ P G univ Y V) :
    AEStronglyMeasurable[G] V P := by
  obtain ⟨c, -, h1⟩ := h
  have h0 : StronglyMeasurable[G] (condExp G P fun y => cis (((1 : ℤ) : ℝ) * Y y)) :=
    stronglyMeasurable_condExp
  refine ⟨fun x => -2 * Real.log ‖condExp G P (fun y => cis (((1 : ℤ) : ℝ) * Y y)) x‖, ?_, ?_⟩
  · let _ : MeasurableSpace Ω := G
    exact (h0.measurable.norm.log.const_mul _).stronglyMeasurable
  · filter_upwards [h1 1] with x hx
    rw [hx (mem_univ x), norm_charGaussian, Real.log_exp]
    push_cast
    ring

/-- A null set is in every read σ-algebra. -/
private theorem measurableSet_readSigma_of_null {X : Type} [MeasurableSpace X] {F : Ω → X} {S : Set Ω}
    (hS : MeasurableSet S) (h0 : P S = 0) : MeasurableSet[readSigma P F] S :=
  N22_1Fin.mem_readSigma.2 ⟨hS, ∅, MeasurableSet.empty, (measure_eq_zero_iff_ae_notMem.1 h0).mono
    fun _ hx => iff_of_false hx (notMem_empty _)⟩

/-- If a variable is almost surely a measurable function of a sequence of variables, then what it
reads is read by the sequence. -/
private theorem read_le_iSup {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] {Q : ℕ → Ω → X} {R : Ω → Z}
    (hQ : ∀ k, AEMeasurable (Q k) P) {g : (ℕ → X) → Z} (hg : Measurable g)
    (hgR : ∀ᵐ x ∂P, g (fun k => Q k x) = R x) : readSigma P R ≤ ⨆ k, readSigma P (Q k) := by
  refine (readSigma_mono (G := fun x k => Q k x) hg hgR).trans ?_
  have hk : ∀ k, Measurable[⨆ k, readSigma P (Q k)] ((hQ k).mk (Q k)) := fun k =>
    (measurable_mk_readSigma (hQ k)).mono (le_iSup (fun k => readSigma P (Q k)) k) le_rfl
  have hΦ : Measurable[⨆ k, readSigma P (Q k)] fun x k => (hQ k).mk (Q k) x := by
    let _ : MeasurableSpace Ω := ⨆ k, readSigma P (Q k)
    exact Measurable.of_eval hk
  have hae : ∀ᵐ x ∂P, (fun k => (hQ k).mk (Q k) x) = fun k => Q k x := by
    filter_upwards [ae_all_iff.2 fun k => (hQ k).ae_eq_mk] with x hx
    funext k
    exact (hx k).symm
  intro A hA
  obtain ⟨hAm, C, hC, hAC⟩ := N22_1Fin.mem_readSigma.1 hA
  have hA' : MeasurableSet[⨆ k, readSigma P (Q k)] ((fun x k => (hQ k).mk (Q k) x) ⁻¹' C) := hΦ hC
  have hA'm : MeasurableSet ((fun x k => (hQ k).mk (Q k) x) ⁻¹' C) :=
    iSup_le (fun k => readSigma_le (P := P) (Q k)) _ hA'
  have hnull : P (((fun x k => (hQ k).mk (Q k) x) ⁻¹' C) ∆ A) = 0 := by
    refine measure_symmDiff_eq_zero_iff.2 (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hAC, hae] with x h1 h2
    show (fun k => (hQ k).mk (Q k) x) ∈ C ↔ x ∈ A
    rw [h2]
    exact h1.symm
  have hS : MeasurableSet[⨆ k, readSigma P (Q k)] (((fun x k => (hQ k).mk (Q k) x) ⁻¹' C) ∆ A) :=
    le_iSup (fun k => readSigma P (Q k)) 0 _
      (measurableSet_readSigma_of_null (F := Q 0) (hA'm.symmDiff hAm) hnull)
  rw [← symmDiff_symmDiff_cancel_left ((fun x k => (hQ k).mk (Q k) x) ⁻¹' C) A]
  exact hA'.symmDiff hS

/-- Two records which determine each other on an event, almost surely, give the same normal law
on that event. -/
private theorem norZ_swap [IsProbabilityMeasure P] {X X' : Type} [MeasurableSpace X] [MeasurableSpace X']
    {F : Ω → X} {F' : Ω → X'} (hF : AEMeasurable F P) {D : Set X} (hD : MeasurableSet D) {D' : Set X'}
    (hD' : MeasurableSet D') {g : X → X'} (hg : Measurable g) {g' : X' → X} (hg' : Measurable g')
    (hDD : ∀ᵐ x ∂P, F x ∈ D ↔ F' x ∈ D') (hgF : ∀ᵐ x ∂P, F x ∈ D → g (F x) = F' x)
    (hgF' : ∀ᵐ x ∂P, F' x ∈ D' → g' (F' x) = F x) {E : Set Ω} {Y V : Ω → ℝ}
    (h : NorZ P (readSigma P F) E Y V) (hE : ∀ᵐ x ∂P, x ∈ E → F x ∈ D) :
    NorZ P (readSigma P F') E Y V := by
  refine norZ_local (P := P) (readSigma_le (P := P) F) (readSigma_le (P := P) F')
    (measurable_mk_readSigma hF hD) (fun T => ?_) h ?_
  · rw [N22_1Fin.mem_readSigma, N22_1Fin.mem_readSigma]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨C, hC, h1⟩
      refine ⟨D' ∩ g' ⁻¹' C, hD'.inter (hg' hC), ?_⟩
      filter_upwards [h1, hF.ae_eq_mk, hDD, hgF'] with x h1 h2 h3 h5
      have h6 : hF.mk F x ∈ D ↔ F x ∈ D := by rw [h2]
      simp only [mem_inter_iff, mem_preimage] at h1 ⊢
      by_cases h7 : F x ∈ D
      · rw [h5 (h3.1 h7)]
        tauto
      · tauto
    · rintro ⟨C, hC, h1⟩
      refine ⟨D ∩ g ⁻¹' C, hD.inter (hg hC), ?_⟩
      filter_upwards [h1, hF.ae_eq_mk, hgF] with x h1 h2 h5
      have h6 : hF.mk F x ∈ D ↔ F x ∈ D := by rw [h2]
      simp only [mem_inter_iff, mem_preimage] at h1 ⊢
      by_cases h7 : F x ∈ D
      · rw [h5 h7]
        tauto
      · tauto
  · filter_upwards [hE, hF.ae_eq_mk] with x h1 h2 h3
    show hF.mk F x ∈ D
    rw [← h2]
    exact h1 h3

end Generic

/-! ## Reference sizes and the heights which are seen -/

private theorem measurable_seenHeights (b : Background) {Ω : Type} [MeasurableSpace Ω] {n₁ n₂ : Ω → ℤ}
    (h1 : Measurable n₁) (h2 : Measurable n₂) : Measurable fun x => seenHeights b (n₁ x) (n₂ x) := by
  unfold seenHeights
  split_ifs
  · exact (h1.sub h2).prodMk measurable_const
  · exact h1.prodMk h2

private theorem cast_rho (i : ℕ) : ((1 / ((i : ℚ) + 1) : ℚ) : ℝ) = 1 / ((i : ℝ) + 1) := by
  simp

/-- The record of a line up to the size `q` holds a curve at the rational size `r` exactly when `r` is
at most `q` and the line reaches the size `r`. -/
private theorem offPast_ne_none (a : OffRay) (q : ℝ) (r : ℚ) :
    offPast a q r ≠ none ↔ (r : ℝ) ≤ q ∧ Hit a r := by
  show (if (r : ℝ) ≤ q then a.sample r else none) ≠ none ↔ _
  by_cases h : (r : ℝ) ≤ q
  · rw [ite_eq_left h]
    by_cases hh : Hit a r
    · rw [sample_some hh]
      exact iff_of_true (Option.some_ne_none _) ⟨h, hh⟩
    · rw [sample_none hh]
      exact iff_of_false (fun h' => h' rfl) fun h' => hh h'.2
  · rw [ite_eq_right h]
    exact iff_of_false (fun h' => h' rfl) fun h' => h h'.1

/-- The reference size is the first size `1 / (j + 1)` which the record holds. -/
private theorem refSize_eq {a : OffRay} {q : ℝ} {j : ℕ} (hj : offPast a q (1 / ((j : ℚ) + 1)) ≠ none)
    (hmin : ∀ i < j, offPast a q (1 / ((i : ℚ) + 1)) = none) : refSize a q = 1 / ((j : ℝ) + 1) := by
  have hmem : ∀ i : ℕ, (1 / ((i : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((i : ℝ) + 1)) ↔
      offPast a q (1 / ((i : ℚ) + 1)) ≠ none := fun i => by
    have h2 := offPast_ne_none a q (1 / ((i : ℚ) + 1))
    rw [cast_rho] at h2
    exact h2.symm
  have hj' : j ∈ {i : ℕ | 1 / ((i : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((i : ℝ) + 1)} :=
    (hmem j).2 hj
  have hS : sInf {i : ℕ | 1 / ((i : ℝ) + 1) ≤ q ∧ ∃ t : ℝ, 0 ≤ t ∧ a.size t = 1 / ((i : ℝ) + 1)} = j := by
    refine le_antisymm (Nat.sInf_le hj') (not_lt.1 fun hlt => ?_)
    exact (hmem _).1 (Nat.sInf_mem ⟨j, hj'⟩) (hmin _ hlt)
  unfold refSize
  rw [hS]

/-- A line which reaches a positive size holds a curve at some size `1 / (i + 1)` below `q`. -/
private theorem exists_first {a : OffRay} (ha : Continuous a.u) {q T : ℝ} (hq : 0 < q) (hT : 0 < T)
    (hh : Hit a T) : ∃ i : ℕ, offPast a q (1 / ((i : ℚ) + 1)) ≠ none := by
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt (lt_min hq hT)
  refine ⟨i, (offPast_ne_none a q _).2 ?_⟩
  rw [cast_rho]
  exact ⟨hi.le.trans (min_le_left _ _), hit_below ha hh ⟨by positivity, hi.le.trans (min_le_right _ _)⟩⟩

private theorem measurableSet_first (j : ℕ) : MeasurableSet {m : ℚ → Option Curve |
    m (1 / ((j : ℚ) + 1)) ≠ none ∧ ∀ i < j, m (1 / ((i : ℚ) + 1)) = none} := by
  have e : {m : ℚ → Option Curve | m (1 / ((j : ℚ) + 1)) ≠ none ∧ ∀ i < j, m (1 / ((i : ℚ) + 1)) = none} =
      {m | m (1 / ((j : ℚ) + 1)) ≠ none} ∩ ⋂ i ∈ Iio j, {m | m (1 / ((i : ℚ) + 1)) ≠ none}ᶜ := by
    ext m
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Iio, mem_compl_iff, ne_eq, not_not]
  rw [e]
  exact (N46_1.measurableSet_ne_none _).inter
    (MeasurableSet.biInter (Set.to_countable _) fun i _ => (N46_1.measurableSet_ne_none _).compl)

/-- Stopping times cut at the size `q` still pass every size up to `q`. -/
private theorem pass_min {a : OffRay} {T S : ℕ → ℝ} {q : ℝ} (hS : ∀ n, S n = min q (T n))
    (h : ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, a.size t ≤ T n) (m : ℕ) :
    ∀ t : ℝ, 0 ≤ t → a.size t ≤ q → ∃ k, a.size t ≤ S (m + k) := by
  intro t ht htq
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h t ht)
  exact ⟨N, by rw [hS]; exact le_min htq (hN _ (Nat.le_add_left N m))⟩

/-! ## The pinned mean -/

/-- Two fields with the same class modulo the constants `j * r` differ by such a constant. -/
private theorem shift_of_reduce {U : Window} {r : ℝ} {x y : Fld U} (hr : reduceField r x = reduceField r y) :
    ∃ j : ℤ, y = shift x ((j : ℝ) * r) := by
  have h1 := Quot.eqvGen_exact hr
  clear hr
  induction h1 with
  | rel x y h => exact h
  | refl x => exact ⟨0, by rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]⟩
  | symm x y _ ih =>
    obtain ⟨j, hj⟩ := ih
    refine ⟨-j, ?_⟩
    rw [hj, N25_2Pin.shift_shift, Int.cast_neg, neg_mul, add_neg_cancel, N25_2Pin.shift_zero]
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨j, hj⟩ := ih1
    obtain ⟨l, hl⟩ := ih2
    exact ⟨j + l, by rw [hl, hj, N25_2Pin.shift_shift, Int.cast_add, add_mul]⟩

/-- On a resonant test function, integer multiples of the field do not see the class modulo the period. -/
private theorem cis_shift_resonant {U : Window} {r : ℝ} {φ : Test U} (hφ : resonant r φ) (x y : Fld U)
    (hr : reduceField r x = reduceField r y) (t : ℤ) : cis ((t : ℝ) * y φ) = cis ((t : ℝ) * x φ) := by
  obtain ⟨n, hn⟩ := hφ
  obtain ⟨j, hj⟩ := shift_of_reduce hr
  rw [hj, N25_2Pin.shift_apply, mul_add, N30_2Ker.cis_add]
  have e : (t : ℝ) * ((j : ℝ) * r * mass φ) = ((t * j * n : ℤ) : ℝ) * (2 * π) := by
    rw [mul_assoc (j : ℝ), hn]
    push_cast
    ring
  have h1 : cis (((t * j * n : ℤ) : ℝ) * (2 * π)) = 1 := by
    unfold cis
    rw [← Complex.exp_int_mul_two_pi_mul_I (t * j * n)]
    congr 1
    push_cast
    ring
  rw [e, h1, mul_one]

/-- The pinned field and the field have the same integer multiples on the test function. -/
private theorem cis_pin {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    {φ : Test b.U} (hφ : b.U = ⊤ → resonant (period p.q) φ) (h : Fld b.U) (t : ℤ) :
    cis ((t : ℝ) * b.gauge.pin h φ) = cis ((t : ℝ) * h φ) := by
  rcases hb with ⟨hb, hU⟩ | rfl
  · rcases hb.1 with ⟨-, -, -, hg⟩ | ⟨hg, -⟩
    · rw [hg]
      rfl
    · exact absurd hg hU
  · have hP : 0 < period p.q := Lib.N26_1.period_pos ⟨hp.1, hk⟩
    exact cis_shift_resonant (hφ rfl) h _ (N21_2.reduce_rep hP (reduceField (period p.q) h)).symm t

/-- **A split mean gives a normal law.** If the mean `M` of the field splits off a centred Green
field given a record and the pinned mean, then the field on `φ` is normal given that record. -/
private theorem norZ_of_split {b : Background} {X : Type} [MeasurableSpace X] [IsProbabilityMeasure b.law]
    {R : Fld b.U → X} {A : Fld b.U → Window} {M : Fld b.U → Fld b.U}
    (hR : AEMeasurable (fun f => (R f, b.gauge.pin (M f))) b.law)
    (hM : SplitMean b b.law (readSigma b.law fun f => (R f, b.gauge.pin (M f))) id A M) (φ : Test b.U)
    (hpin : ∀ (h : Fld b.U) (t : ℤ), cis ((t : ℝ) * b.gauge.pin h φ) = cis ((t : ℝ) * h φ)) :
    NorZ b.law (readSigma b.law fun f => (R f, b.gauge.pin (M f))) univ (fun f => f φ)
      (fun f => greenCov (points (A f)) φ φ) := by
  obtain ⟨-, hMm, -, -, -, -, hcond⟩ := hM
  have hmk : Measurable[readSigma b.law fun f => (R f, b.gauge.pin (M f))] (hR.mk _) :=
    measurable_mk_readSigma hR
  have hc : Measurable[readSigma b.law fun f => (R f, b.gauge.pin (M f))] fun f => (hR.mk _ f).2 φ :=
    (measurable_eval_fld φ).comp (measurable_snd.comp hmk)
  refine ⟨_, hc, fun t => ?_⟩
  have hae : ∀ᵐ f ∂b.law, (hR.mk _ f).2 = b.gauge.pin (M f) :=
    hR.ae_eq_mk.mono fun f hf => (congrArg Prod.snd hf).symm
  have e : (fun f : Fld b.U => cis ((t : ℝ) * f φ)) =ᵐ[b.law]
      fun f => cis ((t : ℝ) * (hR.mk _ f).2 φ) * cis ((t : ℝ) * (f φ - M f φ)) := by
    filter_upwards [hae] with f hf
    rw [hf, hpin (M f) t, ← N30_2Ker.cis_add]
    congr 1
    ring
  have hY : AEMeasurable (fun f : Fld b.U => f φ) b.law := (measurable_eval_fld φ).aemeasurable
  have hY' : AEMeasurable (fun f : Fld b.U => f φ - M f φ) b.law :=
    hY.sub ((measurable_eval_fld φ).comp_aemeasurable hMm)
  have hq : Measurable[readSigma b.law fun f => (R f, b.gauge.pin (M f))]
      fun f => cis ((t : ℝ) * (hR.mk _ f).2 φ) :=
    N30_5FinMk.measurable_cis.comp (hc.const_mul _)
  have hpull : condExp (readSigma b.law fun f => (R f, b.gauge.pin (M f))) b.law
      (fun f => cis ((t : ℝ) * (hR.mk _ f).2 φ) * cis ((t : ℝ) * (f φ - M f φ)))
      =ᵐ[b.law] fun f => cis ((t : ℝ) * (hR.mk _ f).2 φ) *
        condExp (readSigma b.law fun f => (R f, b.gauge.pin (M f))) b.law
          (fun f => cis ((t : ℝ) * (f φ - M f φ))) f :=
    condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hq.aestronglyMeasurable
      ((N30_5FinMk.integrable_cis hY t).congr e) (N30_5FinMk.integrable_cis hY' t)
  have hgg : condExp (readSigma b.law fun f => (R f, b.gauge.pin (M f))) b.law
      (fun f => cis ((t : ℝ) * (f φ - M f φ))) =ᵐ[b.law]
      fun f => charGaussian 0 ((t : ℝ) ^ 2 * greenCov (points (A f)) φ φ) := by
    have h0 : condExp (readSigma b.law fun f => (R f, b.gauge.pin (M f))) b.law
        (fun f => cis ((f - M f) ((t : ℝ) • φ))) =ᵐ[b.law]
        fun f => charGaussian 0 (greenCov (points (A f)) ((t : ℝ) • φ) ((t : ℝ) • φ)) := hcond ((t : ℝ) • φ)
    have e1 : (fun f : Fld b.U => cis ((f - M f) ((t : ℝ) • φ))) = fun f => cis ((t : ℝ) * (f φ - M f φ)) := by
      funext f
      simp only [N30_2Ker.fld_sub_apply, map_smul, smul_eq_mul, mul_sub]
    rw [e1] at h0
    refine h0.trans (Eventually.of_forall fun f => ?_)
    have e2 : greenCov (points (A f)) ((t : ℝ) • φ) ((t : ℝ) • φ) = (t : ℝ) ^ 2 * greenCov (points (A f)) φ φ :=
      N29_7.Limit.zeroGFFTestCov_smul_any _ _ _
    exact congrArg (charGaussian 0) e2
  filter_upwards [condExp_congr_ae (m := readSigma b.law fun f => (R f, b.gauge.pin (M f))) e, hpull, hgg]
    with f a1 a2 a3 _
  beta_reduce
  rw [a1, a2, a3, N30_2Ker.charGaussian_eq ((t : ℝ) * (hR.mk _ f).2 φ)]
  exact mul_comm _ _

/-! ## The geometry of the stopped lines -/

private theorem le_offTime {a : OffRay} (ha : Arcy a) {s t : ℝ} (hs : Hit a s)
    (h : a.size t ≤ s) : t ≤ offTime a s := by
  by_contra hlt
  have hlt' := not_le.1 hlt
  have h1 := (offTime_least ha.1 hs).1
  have h2 := size_lt ha h1.1 hlt'
  rw [h1.2] at h2
  linarith

private theorem mem_offSet {a : OffRay} (ha : Continuous a.u) {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ offTime a s) :
    a.pos t ∈ offSet (offStopped a s) := by
  rw [offSet_stopped ha]
  exact mem_image_of_mem _ ⟨ht, hts⟩

private theorem isConnected_offSet {a : OffRay} (ha : Continuous a.u) (s : ℝ) :
    IsConnected (offSet (offStopped a s)) := by
  rw [offSet_stopped ha]
  exact (isConnected_Icc (offTime_nonneg a s)).image _ (Complex.continuous_exp.comp ha).continuousOn

private theorem offSet_mono {a : OffRay} (ha : Arcy a) {s s' : ℝ} (hs : Hit a s) (hs' : Hit a s')
    (h : s ≤ s') : offSet (offStopped a s) ⊆ offSet (offStopped a s') := by
  rw [offSet_stopped ha.1, offSet_stopped ha.1]
  have h1 := (offTime_least ha.1 hs).1
  exact image_mono (Icc_subset_Icc le_rfl (le_offTime ha hs' (h1.2.le.trans h)))

private theorem offSet_nontrivial {a : OffRay} (ha : Arcy a) {s : ℝ} (hs : Hit a s) (hs0 : 0 < s) :
    (offSet (offStopped a s)).Nontrivial := by
  have h1 := (offTime_least ha.1 hs).1
  have hT : 0 < offTime a s := by
    rcases h1.1.eq_or_lt with h | h
    · have h2 := h1.2
      rw [← h, size_start ha.1] at h2
      linarith
    · exact h
  obtain ⟨d, hd, -, hinj⟩ := ha.2 (offTime a s / 2) (by linarith)
  set e := min d (offTime a s / 2) with he
  have he0 : 0 < e := lt_min hd (by linarith)
  have he1 : e ≤ d := min_le_left _ _
  have he2 : e ≤ offTime a s / 2 := min_le_right _ _
  rw [offSet_stopped ha.1]
  refine ⟨a.pos (offTime a s / 2), mem_image_of_mem _ ⟨by linarith, by linarith⟩,
    a.pos (offTime a s / 2 + e / 2), mem_image_of_mem _ ⟨by linarith, by linarith⟩, fun h => ?_⟩
  have h3 := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h
  linarith

/-- The stopped lines along sizes which pass every size up to `q'` fill the record up to `q'`. -/
private theorem closure_stopped {a : OffRay} (ha : Arcy a) {s : ℕ → ℝ} {q' : ℝ}
    (hs : ∀ k, 0 < s k ∧ Hit a (s k)) (hsq : ∀ k, s k ≤ q')
    (hpass : ∀ t, 0 ≤ t → a.size t ≤ q' → ∃ k, a.size t ≤ s k) :
    closure (⋃ k, offSet (offStopped a (s k))) = offWhole (offPast a q') := by
  have key : ∀ k t, 0 ≤ t → a.size t < s k → a.pos t ∈ ⋃ r : ℚ, ⋃ c ∈ offPast a q' r, offSet c := by
    intro k t ht hlt
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have hr0 : 0 ≤ (r : ℝ) := (hit_nonneg (s := a.size t) ⟨t, ht, rfl⟩).trans hr1.le
    have hh : Hit a r := hit_below ha.1 (hs k).2 ⟨hr0, hr2.le⟩
    refine mem_iUnion.2 ⟨r, mem_iUnion₂.2 ⟨offStopped a r, ?_, mem_offSet ha.1 ht (le_offTime ha hh hr1.le)⟩⟩
    show (if (r : ℝ) ≤ q' then a.sample r else none) = some (offStopped a r)
    rw [ite_eq_left (hr2.le.trans (hsq k)), sample_some hh]
  unfold offWhole
  refine subset_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · refine iUnion_subset fun k => ?_
    rw [offSet_stopped ha.1]
    rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
    have h1 := (offTime_least ha.1 (hs k).2).1
    have hle : a.size t ≤ s k := h1.2 ▸ size_mono ha ht0 htT
    rcases hle.lt_or_eq with hlt | heq
    · exact subset_closure (key k t ht0 hlt)
    · have ht : 0 < t := by
        rcases ht0.eq_or_lt with h | h
        · rw [← h, size_start ha.1] at heq
          linarith [(hs k).1]
        · exact h
      refine mem_closure_of_tendsto (b := 𝓝[<] t)
        ((Complex.continuous_exp.comp ha.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with t' ht'
      exact key k t' ht'.1.le ((size_lt ha ht'.1.le ht'.2).trans_eq heq)
  · refine iUnion_subset fun r => iUnion₂_subset fun c hc => ?_
    change (if (r : ℝ) ≤ q' then a.sample r else none) = some c at hc
    by_cases hrq : (r : ℝ) ≤ q'
    · rw [ite_eq_left hrq] at hc
      by_cases hh : Hit a r
      · rw [sample_some hh, Option.some_inj] at hc
        subst hc
        rw [offSet_stopped ha.1]
        rintro _ ⟨t, ⟨ht0, htT⟩, rfl⟩
        have h1 := (offTime_least ha.1 hh).1
        have hle : a.size t ≤ r := h1.2 ▸ size_mono ha ht0 htT
        obtain ⟨k, hk⟩ := hpass t ht0 (hle.trans hrq)
        exact mem_iUnion.2 ⟨k, mem_offSet ha.1 ht0 (le_offTime ha (hs k).2 hk)⟩
      · rw [sample_none hh] at hc
        cases hc
    · rw [ite_eq_right hrq] at hc
      cases hc

/-! ## The two lines stopped at two stopping times -/

/-- **One step.** Given the two lines stopped at two stopping times and the heights seen at the sizes
`r₁` and `r₂`, the field is normal on the event that the lines pass these sizes. -/
private theorem norZ_stage {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    (hmean : ∀ (S₁ S₂ : Fld b.U → ℝ) (M : Fld b.U → Fld b.U), LineStop b F₁ S₁ → LineStop b F₂ S₂ →
      PairMean b F₁ F₂ S₁ S₂ M → ∀ q₁ q₂ : ℝ, 0 < q₁ → 0 < q₂ →
      ∃ g : (Curve × Curve) × ℤ × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, q₁ ≤ S₁ f → q₂ ≤ S₂ f →
        b.gauge.pin (M f) =
          g ((offStopped (F₁ f) (S₁ f), offStopped (F₂ f) (S₂ f)), seenHeights b (N₁ q₁ f) (N₂ q₂ f)))
    (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) {S₁ S₂ : Fld b.U → ℝ}
    (hS₁ : LineStop b F₁ S₁) (hS₂ : LineStop b F₂ S₂) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {E : Set (Fld b.U)} (hE : ∀ᵐ f ∂b.law, f ∈ E → r₁ ≤ S₁ f ∧ r₂ ≤ S₂ f) :
    NorZ b.law (readSigma b.law fun f => ((offStopped (F₁ f) (S₁ f), offStopped (F₂ f) (S₂ f)),
        seenHeights b (N₁ r₁ f) (N₂ r₂ f))) E (fun f => f φ)
      (fun f => greenCov (points b.U \ (offSet (offStopped (F₁ f) (S₁ f)) ∪ offSet (offStopped (F₂ f) (S₂ f))))
        φ φ) := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp ⟨hp.1, hk⟩
  obtain ⟨M, hM⟩ := exists_pairMean hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hS₁ hS₂
  have hR : AEMeasurable (fun f => ((offStopped (F₁ f) (S₁ f), offStopped (F₂ f) (S₂ f)), b.gauge.pin (M f)))
      b.law := hM.reads.1.prodMk hM.mean.2.2.1.1
  have h1 := norZ_mono (E' := E) (V' := fun f => greenCov (points b.U \ (offSet (offStopped (F₁ f) (S₁ f)) ∪
      offSet (offStopped (F₂ f) (S₂ f)))) φ φ) (norZ_of_split hR hM.mean φ (cis_pin hb hp hk hφ)) (by
    filter_upwards [line_good hF₁, line_good hF₂] with f hf₁ hf₂ _
    refine ⟨mem_univ f, ?_⟩
    have e : points (win (points b.U \ (offSet (offStopped (F₁ f) (S₁ f)) ∪ offSet (offStopped (F₂ f) (S₂ f))))) =
        points b.U \ (offSet (offStopped (F₁ f) (S₁ f)) ∪ offSet (offStopped (F₂ f) (S₂ f))) :=
      (b.U.isOpen.sdiff ((isClosed_offSet hf₁.1.1 _).union (isClosed_offSet hf₂.1.1 _))).interior_eq
    exact congrArg (fun D => greenCov D φ φ) e)
  obtain ⟨gh, hgh, hgh'⟩ := read_heights_of_mean hb hp hk hF₁ hF₂ hN hS₁ hS₂ hM hr₁ hr₂
  obtain ⟨gm, hgm, hgm'⟩ := hmean S₁ S₂ M hS₁ hS₂ hM r₁ r₂ hr₁ hr₂
  have hlen : ∀ᵐ f ∂b.law, len (offStopped (F₁ f) (S₁ f)) = S₁ f ∧ len (offStopped (F₂ f) (S₂ f)) = S₂ f := by
    filter_upwards [hS₁.2, hS₂.2, line_good hF₁, line_good hF₂] with f a1 a2 a3 a4
    exact ⟨len_stopped a3.1.1 a1.2, len_stopped a4.1.1 a2.2⟩
  refine norZ_swap
    (F := fun f => ((offStopped (F₁ f) (S₁ f), offStopped (F₂ f) (S₂ f)), b.gauge.pin (M f)))
    (F' := fun f => ((offStopped (F₁ f) (S₁ f), offStopped (F₂ f) (S₂ f)), seenHeights b (N₁ r₁ f) (N₂ r₂ f)))
    (D := {z : (Curve × Curve) × Fld b.U | r₁ ≤ len z.1.1 ∧ r₂ ≤ len z.1.2})
    (D' := {z : (Curve × Curve) × (ℤ × ℤ) | r₁ ≤ len z.1.1 ∧ r₂ ≤ len z.1.2})
    (g := fun z : (Curve × Curve) × Fld b.U => (z.1, gh z))
    (g' := fun z : (Curve × Curve) × (ℤ × ℤ) => (z.1, gm z)) hR ?_ ?_ (measurable_fst.prodMk hgh)
    (measurable_fst.prodMk hgm) (ae_of_all _ fun f =>
      show r₁ ≤ len (offStopped (F₁ f) (S₁ f)) ∧ r₂ ≤ len (offStopped (F₂ f) (S₂ f)) ↔
        r₁ ≤ len (offStopped (F₁ f) (S₁ f)) ∧ r₂ ≤ len (offStopped (F₂ f) (S₂ f)) from Iff.rfl) ?_ ?_ h1 ?_
  · exact (measurableSet_le measurable_const (measurable_len.comp (measurable_fst.comp measurable_fst))).inter
      (measurableSet_le measurable_const (measurable_len.comp (measurable_snd.comp measurable_fst)))
  · exact (measurableSet_le measurable_const (measurable_len.comp (measurable_fst.comp measurable_fst))).inter
      (measurableSet_le measurable_const (measurable_len.comp (measurable_snd.comp measurable_fst)))
  · filter_upwards [hgh', hlen] with f a1 a2 hD
    have hD' : r₁ ≤ len (offStopped (F₁ f) (S₁ f)) ∧ r₂ ≤ len (offStopped (F₂ f) (S₂ f)) := hD
    rw [a2.1, a2.2] at hD'
    exact Prod.ext rfl (a1 hD'.1 hD'.2).symm
  · filter_upwards [hgm', hlen] with f a1 a2 hD
    have hD' : r₁ ≤ len (offStopped (F₁ f) (S₁ f)) ∧ r₂ ≤ len (offStopped (F₂ f) (S₂ f)) := hD
    rw [a2.1, a2.2] at hD'
    exact Prod.ext rfl (a1 hD'.1 hD'.2).symm
  · filter_upwards [hE, hlen] with f a1 a2 hf
    show r₁ ≤ len (offStopped (F₁ f) (S₁ f)) ∧ r₂ ≤ len (offStopped (F₂ f) (S₂ f))
    rw [a2.1, a2.2]
    exact a1 hf

/-! ## Letting the stopping times grow -/

/-- **Fixed reference sizes.** With the heights seen at the fixed sizes `r₁ ≤ q` and `r₂ ≤ 1`, the
field given the whole of line 2 and line 1 up to the size `q` is normal on an event on which the
lines reach these sizes. -/
private theorem norZ_level {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    (hmean : ∀ (S₁ S₂ : Fld b.U → ℝ) (M : Fld b.U → Fld b.U), LineStop b F₁ S₁ → LineStop b F₂ S₂ →
      PairMean b F₁ F₂ S₁ S₂ M → ∀ q₁ q₂ : ℝ, 0 < q₁ → 0 < q₂ →
      ∃ g : (Curve × Curve) × ℤ × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, q₁ ≤ S₁ f → q₂ ≤ S₂ f →
        b.gauge.pin (M f) =
          g ((offStopped (F₁ f) (S₁ f), offStopped (F₂ f) (S₂ f)), seenHeights b (N₁ q₁ f) (N₂ q₂ f)))
    (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) {q r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁q : r₁ ≤ q)
    (hr₂ : 0 < r₂) (hr₂1 : r₂ ≤ 1) {E : Set (Fld b.U)} (hE : MeasurableSet E)
    (hhit : ∀ᵐ f ∂b.law, f ∈ E → Hit (F₁ f) r₁ ∧ Hit (F₂ f) r₂) :
    NorZ b.law (readSigma b.law fun f => ((F₂ f).sample, offPast (F₁ f) q, seenHeights b (N₁ r₁ f) (N₂ r₂ f)))
      E (fun f => f φ) (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ) := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp ⟨hp.1, hk⟩
  have hq : 0 < q := hr₁.trans_le hr₁q
  have hmax₁ : ∀ᵐ f ∂b.law, (F₁ f).maximal b.U u₁ := hF₁.2.mono fun _ h => h.1.1
  have hmax₂ : ∀ᵐ f ∂b.law, (F₂ f).maximal b.U u₂ := hF₂.2.mono fun _ h => h.1.1
  have ha₁ : AEMeasurable F₁ b.law := hF₁.1.aemeasurable
  have ha₂ : AEMeasurable F₂ b.law := hF₂.1.aemeasurable
  -- The stopping times cut at the sizes `q` and `1`.
  obtain ⟨S₁, hS₁e⟩ : ∃ S : ℕ → Fld b.U → ℝ, ∀ n f, S n f = min q (T₁ n f) :=
    ⟨fun n f => min q (T₁ n f), fun _ _ => rfl⟩
  obtain ⟨S₂, hS₂e⟩ : ∃ S : ℕ → Fld b.U → ℝ, ∀ n f, S n f = min 1 (T₂ n f) :=
    ⟨fun n f => min 1 (T₂ n f), fun _ _ => rfl⟩
  have hS₁ : ∀ n, LineStop b F₁ (S₁ n) := fun n => by
    rw [show S₁ n = fun f => min q (T₁ n f) from funext (hS₁e n)]
    exact reachedStop_min hmax₁ (hT₁ n) hq
  have hS₂ : ∀ n, LineStop b F₂ (S₂ n) := fun n => by
    rw [show S₂ n = fun f => min 1 (T₂ n f) from funext (hS₂e n)]
    exact reachedStop_min hmax₂ (hT₂ n) one_pos
  have hS₁q : ∀ n f, S₁ n f ≤ q := fun n f => (hS₁e n f).trans_le (min_le_left _ _)
  have hS₂1 : ∀ n f, S₂ n f ≤ 1 := fun n f => (hS₂e n f).trans_le (min_le_left _ _)
  have hmS₁ : ∀ᵐ f ∂b.law, Monotone fun n => S₁ n f := hm₁.mono fun f hf n n' h => by
    show S₁ n f ≤ S₁ n' f
    rw [hS₁e, hS₁e]
    exact min_le_min le_rfl (hf h)
  have hmS₂ : ∀ᵐ f ∂b.law, Monotone fun n => S₂ n f := hm₂.mono fun f hf n n' h => by
    show S₂ n f ≤ S₂ n' f
    rw [hS₂e, hS₂e]
    exact min_le_min le_rfl (hf h)
  have hhS₁ : ∀ᵐ f ∂b.law, ∀ n, 0 < S₁ n f ∧ Hit (F₁ f) (S₁ n f) := ae_all_iff.2 fun n => (hS₁ n).2
  have hhS₂ : ∀ᵐ f ∂b.law, ∀ n, 0 < S₂ n f ∧ Hit (F₂ f) (S₂ n f) := ae_all_iff.2 fun n => (hS₂ n).2
  -- The records of the stages.
  obtain ⟨R, hRe⟩ : ∃ R : ℕ → Fld b.U → (Curve × Curve) × ℤ × ℤ, ∀ n f,
      R n f = ((offStopped (F₁ f) (S₁ n f), offStopped (F₂ f) (S₂ n f)), seenHeights b (N₁ r₁ f) (N₂ r₂ f)) :=
    ⟨fun n f => ((offStopped (F₁ f) (S₁ n f), offStopped (F₂ f) (S₂ n f)), seenHeights b (N₁ r₁ f) (N₂ r₂ f)),
      fun _ _ => rfl⟩
  have hRfun : ∀ n, R n = fun f =>
      ((offStopped (F₁ f) (S₁ n f), offStopped (F₂ f) (S₂ n f)), seenHeights b (N₁ r₁ f) (N₂ r₂ f)) :=
    fun n => funext (hRe n)
  have hseen : Measurable fun f => seenHeights b (N₁ r₁ f) (N₂ r₂ f) :=
    measurable_seenHeights b (hN.fst.meas r₁) (hN.snd.meas r₂)
  have hR : ∀ n, AEMeasurable (R n) b.law := fun n => by
    rw [hRfun n]
    exact ((aemeasurable_reachedStop ha₁ hmax₁ (hS₁ n)).prodMk
      (aemeasurable_reachedStop ha₂ hmax₂ (hS₂ n))).prodMk hseen.aemeasurable
  have hle : ∀ n, readSigma b.law (R n) ≤ readSigma b.law fun f => ((F₂ f).sample, offPast (F₁ f) q,
      seenHeights b (N₁ r₁ f) (N₂ r₂ f)) := fun n => by
    obtain ⟨-, c₁, hc₁, h1⟩ := reachedStop_of_past ha₁ hmax₁ (hS₁ n) (ae_of_all _ (hS₁q n))
    obtain ⟨-, c₂, hc₂, h2⟩ := reachedStop_of_past ha₂ hmax₂ (hS₂ n) (ae_of_all _ (hS₂1 n))
    refine readSigma_mono (f := fun z : (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ =>
      ((c₁ z.2.1, c₂ z.1), z.2.2)) (by fun_prop) ?_
    filter_upwards [h1, h2] with f e1 e2
    simp only [hRe, ← e1, ← e2, offPast_eq_sample (F₂ f) le_rfl]
  have hstep : ∀ n, readSigma b.law (R n) ≤ readSigma b.law (R (n + 1)) := fun n => by
    obtain ⟨c₁, hc₁, h1⟩ := reachedStop_cut hmax₁ (hS₁ n) (hS₁ (n + 1))
      (hmS₁.mono fun f hf => hf (Nat.le_succ n))
    obtain ⟨c₂, hc₂, h2⟩ := reachedStop_cut hmax₂ (hS₂ n) (hS₂ (n + 1))
      (hmS₂.mono fun f hf => hf (Nat.le_succ n))
    refine readSigma_mono (f := fun z : (Curve × Curve) × ℤ × ℤ => ((c₁ z.1.1, c₂ z.1.2), z.2)) (by fun_prop) ?_
    filter_upwards [h1, h2] with f e1 e2
    simp only [hRe, e1, e2]
  have hmono : ∀ m, Monotone fun n => readSigma b.law (R (m + n)) := fun m =>
    monotone_nat_of_le_succ fun n => hstep (m + n)
  have hsup : ∀ m, ⨆ n, readSigma b.law (R (m + n)) = readSigma b.law fun f => ((F₂ f).sample,
      offPast (F₁ f) q, seenHeights b (N₁ r₁ f) (N₂ r₂ f)) := fun m => by
    refine le_antisymm (iSup_le fun n => hle _) ?_
    obtain ⟨-, g₁, hg₁, h1⟩ := reachedStop_generate ha₁ hmax₁ (T := fun n => S₁ (m + n)) (fun n => hS₁ (m + n))
      (he₁.mono fun f hf => pass_min (S := fun n => S₁ n f) (T := fun n => T₁ n f) (fun n => hS₁e n f) hf m)
    obtain ⟨-, g₂, hg₂, h2⟩ := reachedStop_generate ha₂ hmax₂ (T := fun n => S₂ (m + n)) (fun n => hS₂ (m + n))
      (he₂.mono fun f hf => pass_min (S := fun n => S₂ n f) (T := fun n => T₂ n f) (fun n => hS₂e n f) hf m)
    refine read_le_iSup (Q := fun n => R (m + n)) (fun n => hR (m + n))
      (g := fun s : ℕ → (Curve × Curve) × ℤ × ℤ => (g₂ fun n => (s n).1.2, g₁ fun n => (s n).1.1, (s 0).2))
      (by fun_prop) ?_
    filter_upwards [h1, h2] with f e1 e2
    rw [← offPast_eq_sample (F₂ f) le_rfl, ← e1, ← e2]
    simp only [hRe]
  -- The events on which the stages pass the reference sizes.
  have hDm : MeasurableSet {z : (Curve × Curve) × ℤ × ℤ | r₁ ≤ len z.1.1 ∧ r₂ ≤ len z.1.2} :=
    (measurableSet_le measurable_const (measurable_len.comp (measurable_fst.comp measurable_fst))).inter
      (measurableSet_le measurable_const (measurable_len.comp (measurable_snd.comp measurable_fst)))
  have hlen : ∀ᵐ f ∂b.law, ∀ n, len (offStopped (F₁ f) (S₁ n f)) = S₁ n f ∧
      len (offStopped (F₂ f) (S₂ n f)) = S₂ n f := by
    filter_upwards [hhS₁, hhS₂, line_good hF₁, line_good hF₂] with f a1 a2 a3 a4 n
    exact ⟨len_stopped a3.1.1 (a1 n).2, len_stopped a4.1.1 (a2 n).2⟩
  obtain ⟨A, hAm, hAe⟩ : ∃ A : ℕ → Set (Fld b.U), (∀ m, MeasurableSet[readSigma b.law (R m)] (A m)) ∧
      ∀ m, ∀ᵐ f ∂b.law, (f ∈ A m ↔ r₁ ≤ S₁ m f ∧ r₂ ≤ S₂ m f) := by
    refine ⟨fun m => (hR m).mk (R m) ⁻¹' {z | r₁ ≤ len z.1.1 ∧ r₂ ≤ len z.1.2},
      fun m => measurable_mk_readSigma (hR m) hDm, fun m => ?_⟩
    filter_upwards [(hR m).ae_eq_mk, hlen] with f e1 e2
    show r₁ ≤ len ((hR m).mk (R m) f).1.1 ∧ r₂ ≤ len ((hR m).mk (R m) f).1.2 ↔ _
    simp only [← e1, hRe, (e2 m).1, (e2 m).2]
  -- Each stage, on the event that it passes the reference sizes.
  have hstage : ∀ m n, NorZ b.law (readSigma b.law (R (m + n))) (A m ∩ E) (fun f => f φ)
      (fun f => greenCov (points b.U \ ⋃ i : Bool, cond i (offSet (offStopped (F₂ f) (S₂ (m + n) f)))
        (offSet (offStopped (F₁ f) (S₁ (m + n) f)))) φ φ) := fun m n => by
    rw [hRfun]
    refine norZ_mono (norZ_stage hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hmean φ hφ (hS₁ (m + n)) (hS₂ (m + n)) hr₁ hr₂
      (E := A m ∩ E) ?_) ?_
    · filter_upwards [hAe m, hmS₁, hmS₂] with f e1 e2 e3 hf
      have h1 := e1.1 hf.1
      exact ⟨h1.1.trans (e2 (Nat.le_add_right m n)), h1.2.trans (e3 (Nat.le_add_right m n))⟩
    · refine ae_of_all _ fun f hf => ⟨hf, ?_⟩
      show greenCov (points b.U \ (offSet (offStopped (F₁ f) (S₁ (m + n) f)) ∪
          offSet (offStopped (F₂ f) (S₂ (m + n) f)))) φ φ =
        greenCov (points b.U \ ⋃ i : Bool, cond i (offSet (offStopped (F₂ f) (S₂ (m + n) f)))
          (offSet (offStopped (F₁ f) (S₁ (m + n) f)))) φ φ
      rw [← union_eq_iUnion, union_comm]
  have hD : Greenian b.U ∨ b.U = ⊤ := by
    rcases hb with ⟨hb, -⟩ | rfl
    · rcases hb.1 with ⟨hg, -⟩ | ⟨hU, -⟩
      · exact Or.inl hg
      · exact Or.inr hU
    · exact Or.inr rfl
  -- The limit of the stages, on each event.
  have hlim : ∀ m, NorZ b.law (readSigma b.law fun f => ((F₂ f).sample, offPast (F₁ f) q,
      seenHeights b (N₁ r₁ f) (N₂ r₂ f))) (A m ∩ E) (fun f => f φ)
      (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ) := fun m => by
    rw [← hsup m]
    refine norZ_mono (norZ_walls_limit b.law hD (fun (i : Bool) n f => cond i
        (offSet (offStopped (F₂ f) (S₂ (m + n) f))) (offSet (offStopped (F₁ f) (S₁ (m + n) f))))
      (fun n => readSigma b.law (R (m + n))) (hmono m) (fun n => readSigma_le (P := b.law) _) (A m ∩ E)
      ((readSigma_le (P := b.law) (R m) _ (hAm m)).inter hE) (fun f => f φ) (measurable_eval_fld φ).aemeasurable
      φ ?_ (hstage m)) ?_
    · filter_upwards [hhS₁, hhS₂, hmS₁, hmS₂, line_good hF₁, line_good hF₂] with f a1 a2 a3 a4 a5 a6 _
      refine ⟨fun i n => ?_, fun i => ?_, fun i => ?_⟩
      · cases i
        · exact ⟨isClosed_offSet a5.1.1 _, isConnected_offSet a5.1.1 _⟩
        · exact ⟨isClosed_offSet a6.1.1 _, isConnected_offSet a6.1.1 _⟩
      · cases i
        · exact offSet_nontrivial a5.1 (a1 (m + 0)).2 (a1 (m + 0)).1
        · exact offSet_nontrivial a6.1 (a2 (m + 0)).2 (a2 (m + 0)).1
      · cases i
        · exact fun n n' h => offSet_mono a5.1 (a1 (m + n)).2 (a1 (m + n')).2 (a3 (Nat.add_le_add_left h m))
        · exact fun n n' h => offSet_mono a6.1 (a2 (m + n)).2 (a2 (m + n')).2 (a4 (Nat.add_le_add_left h m))
    · filter_upwards [hhS₁, hhS₂, line_good hF₁, line_good hF₂, he₁, he₂] with f a1 a2 a5 a6 a7 a8 hf
      refine ⟨hf, ?_⟩
      have e1 : closure (⋃ n, offSet (offStopped (F₁ f) (S₁ (m + n) f))) = offWhole (offPast (F₁ f) q) :=
        closure_stopped a5.1 (fun n => a1 (m + n)) (fun n => hS₁q _ f)
          (pass_min (S := fun n => S₁ n f) (T := fun n => T₁ n f) (fun n => hS₁e n f) a7 m)
      have e2 : closure (⋃ n, offSet (offStopped (F₂ f) (S₂ (m + n) f))) = offWhole (F₂ f).sample := by
        rw [← offPast_eq_sample (F₂ f) le_rfl]
        exact closure_stopped a6.1 (fun n => a2 (m + n)) (fun n => hS₂1 _ f)
          (pass_min (S := fun n => S₂ n f) (T := fun n => T₂ n f) (fun n => hS₂e n f) a8 m)
      have e3 : (⋃ i : Bool, ⋃ n, cond i (offSet (offStopped (F₂ f) (S₂ (m + n) f)))
          (offSet (offStopped (F₁ f) (S₁ (m + n) f)))) =
          (⋃ n, offSet (offStopped (F₂ f) (S₂ (m + n) f))) ∪ ⋃ n, offSet (offStopped (F₁ f) (S₁ (m + n) f)) := by
        rw [union_eq_iUnion]
        refine iUnion_congr fun i => ?_
        cases i <;> rfl
      show greenCov (points b.U \ closure (⋃ i : Bool, ⋃ n, cond i (offSet (offStopped (F₂ f) (S₂ (m + n) f)))
          (offSet (offStopped (F₁ f) (S₁ (m + n) f))))) φ φ =
        greenCov (points b.U \ (offWhole (F₂ f).sample ∪ offWhole (offPast (F₁ f) q))) φ φ
      rw [e3, closure_union, e1, e2]
  -- Gluing the events.
  refine norZ_glue (A := A) (fun m => hle m _ (hAm m)) hlim ?_
  filter_upwards [hhit, he₁, he₂, ae_all_iff.2 hAe] with f a1 a2 a3 a4 hf
  obtain ⟨⟨t₁, ht₁, e₁⟩, ⟨t₂, ht₂, e₂⟩⟩ := a1 hf
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (a2 t₁ ht₁)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 (a3 t₂ ht₂)
  refine ⟨max K₁ K₂, (a4 _).2 ⟨?_, ?_⟩⟩
  · rw [hS₁e]
    exact le_min hr₁q (e₁.symm.le.trans (hK₁ _ (le_max_left _ _)))
  · rw [hS₂e]
    exact le_min hr₂1 (e₂.symm.le.trans (hK₂ _ (le_max_right _ _)))

/-! ## Gluing over the reference sizes -/

/-- **The normal law given the whole record.** -/
private theorem norZ_whole {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    (hmean : ∀ (S₁ S₂ : Fld b.U → ℝ) (M : Fld b.U → Fld b.U), LineStop b F₁ S₁ → LineStop b F₂ S₂ →
      PairMean b F₁ F₂ S₁ S₂ M → ∀ q₁ q₂ : ℝ, 0 < q₁ → 0 < q₂ →
      ∃ g : (Curve × Curve) × ℤ × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, q₁ ≤ S₁ f → q₂ ≤ S₂ f →
        b.gauge.pin (M f) =
          g ((offStopped (F₁ f) (S₁ f), offStopped (F₂ f) (S₂ f)), seenHeights b (N₁ q₁ f) (N₂ q₂ f)))
    {q : ℝ} (hq : 0 < q) (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) :
    NorZ b.law (readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ q)) univ (fun f => f φ)
      (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ) := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp ⟨hp.1, hk⟩
  have hmax₁ : ∀ᵐ f ∂b.law, (F₁ f).maximal b.U u₁ := hF₁.2.mono fun _ h => h.1.1
  have hmax₂ : ∀ᵐ f ∂b.law, (F₂ f).maximal b.U u₂ := hF₂.2.mono fun _ h => h.1.1
  have hW₁ : AEMeasurable (fun f => offPast (F₁ f) q) b.law := aemeasurable_offPast hF₁.1.aemeasurable hmax₁ q
  have hW₂ : AEMeasurable (fun f => (F₂ f).sample) b.law :=
    (aemeasurable_offPast hF₂.1.aemeasurable hmax₂ 1).congr
      (ae_of_all _ fun f => offPast_eq_sample (F₂ f) le_rfl)
  have hW : AEMeasurable (fun f => ((F₂ f).sample, offPast (F₁ f) q)) b.law := hW₂.prodMk hW₁
  have hmz : Measurable fun z : (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ => (z.1, z.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpair : readSigma b.law (fun f => ((F₂ f).sample, offPast (F₁ f) q)) ≤
      readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ q) :=
    readSigma_mono (f := fun z : (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ => (z.1, z.2.1)) hmz
      (ae_of_all _ fun _ => rfl)
  -- The events on which the reference sizes are `1 / (j₁ + 1)` and `1 / (j₂ + 1)`.
  obtain ⟨Dj, hDm, hDe⟩ : ∃ Dj : ℕ × ℕ → Set ((ℚ → Option Curve) × (ℚ → Option Curve)),
      (∀ j, MeasurableSet (Dj j)) ∧ ∀ j z, z ∈ Dj j ↔
        (z.2 (1 / ((j.1 : ℚ) + 1)) ≠ none ∧ ∀ i < j.1, z.2 (1 / ((i : ℚ) + 1)) = none) ∧
        (z.1 (1 / ((j.2 : ℚ) + 1)) ≠ none ∧ ∀ i < j.2, z.1 (1 / ((i : ℚ) + 1)) = none) :=
    ⟨fun j => Prod.snd ⁻¹' {m | m (1 / ((j.1 : ℚ) + 1)) ≠ none ∧ ∀ i < j.1, m (1 / ((i : ℚ) + 1)) = none} ∩
      Prod.fst ⁻¹' {m | m (1 / ((j.2 : ℚ) + 1)) ≠ none ∧ ∀ i < j.2, m (1 / ((i : ℚ) + 1)) = none},
      fun j => (measurable_snd (measurableSet_first j.1)).inter (measurable_fst (measurableSet_first j.2)),
      fun _ _ => Iff.rfl⟩
  have hcov : ∀ᵐ f ∂b.law, f ∈ univ → ∃ k, f ∈ hW.mk _ ⁻¹' Dj (Nat.unpair k) := by
    filter_upwards [hW.ae_eq_mk, line_good hF₁, line_good hF₂, (hT₁ 0).2, (hT₂ 0).2] with f e a1 a2 a3 a4 _
    have hx₁ : ∃ i : ℕ, offPast (F₁ f) q (1 / ((i : ℚ) + 1)) ≠ none := exists_first a1.1.1 hq a3.1 a3.2
    have hx₂ : ∃ i : ℕ, (F₂ f).sample (1 / ((i : ℚ) + 1)) ≠ none := by
      rw [← offPast_eq_sample (F₂ f) le_rfl]
      exact exists_first a2.1.1 one_pos a4.1 a4.2
    refine ⟨Nat.pair (sInf {i : ℕ | offPast (F₁ f) q (1 / ((i : ℚ) + 1)) ≠ none})
      (sInf {i : ℕ | (F₂ f).sample (1 / ((i : ℚ) + 1)) ≠ none}), ?_⟩
    show hW.mk _ f ∈ Dj (Nat.unpair (Nat.pair _ _))
    rw [Nat.unpair_pair, ← e]
    exact (hDe _ _).2 ⟨⟨Nat.sInf_mem hx₁, fun i hi => not_not.1 (Nat.notMem_of_lt_sInf hi)⟩,
      ⟨Nat.sInf_mem hx₂, fun i hi => not_not.1 (Nat.notMem_of_lt_sInf hi)⟩⟩
  refine norZ_glue (A := fun k => hW.mk _ ⁻¹' Dj (Nat.unpair k))
    (fun k => hpair _ (measurable_mk_readSigma hW (hDm _))) (fun k => ?_) hcov
  generalize Nat.unpair k = j
  obtain ⟨j₁, j₂⟩ := j
  have hin : ∀ᵐ f ∂b.law, f ∈ hW.mk _ ⁻¹' Dj (j₁, j₂) ∩ univ →
      ((F₂ f).sample, offPast (F₁ f) q) ∈ Dj (j₁, j₂) := by
    filter_upwards [hW.ae_eq_mk] with f e hf
    rw [e]
    exact hf.1
  by_cases hjq : 1 / ((j₁ : ℝ) + 1) ≤ q
  swap
  · refine norZ_of_null ?_
    filter_upwards [hin] with f h1 hf
    have h2 := (hDe _ _).1 (h1 hf)
    dsimp only at h2
    have h3 := (offPast_ne_none (F₁ f) q (1 / ((j₁ : ℚ) + 1))).1 h2.1.1
    rw [cast_rho] at h3
    exact hjq h3.1
  have hr₁ : (0 : ℝ) < 1 / ((j₁ : ℝ) + 1) := by positivity
  have hr₂ : (0 : ℝ) < 1 / ((j₂ : ℝ) + 1) := by positivity
  have hr₂1 : 1 / ((j₂ : ℝ) + 1) ≤ 1 := by
    have hj₂ : (0 : ℝ) ≤ j₂ := Nat.cast_nonneg j₂
    exact (div_le_one (by positivity)).2 (by linarith)
  have hEm : MeasurableSet (hW.mk _ ⁻¹' Dj (j₁, j₂) ∩ univ) := (hW.measurable_mk (hDm _)).inter MeasurableSet.univ
  have hhit : ∀ᵐ f ∂b.law, f ∈ hW.mk _ ⁻¹' Dj (j₁, j₂) ∩ univ →
      Hit (F₁ f) (1 / ((j₁ : ℝ) + 1)) ∧ Hit (F₂ f) (1 / ((j₂ : ℝ) + 1)) := by
    filter_upwards [hin] with f h1 hf
    have h2 := (hDe _ _).1 (h1 hf)
    dsimp only at h2
    rw [← offPast_eq_sample (F₂ f) le_rfl] at h2
    have h3 := (offPast_ne_none (F₁ f) q (1 / ((j₁ : ℚ) + 1))).1 h2.1.1
    have h4 := (offPast_ne_none (F₂ f) 1 (1 / ((j₂ : ℚ) + 1))).1 h2.2.1
    rw [cast_rho] at h3 h4
    exact ⟨h3.2, h4.2⟩
  have hlev := norZ_level hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hmean φ hφ hr₁ hjq hr₂ hr₂1
    hEm hhit
  have hrs : ∀ f : Fld b.U, ((F₂ f).sample, offPast (F₁ f) q) ∈ Dj (j₁, j₂) →
      refSize (F₁ f) q = 1 / ((j₁ : ℝ) + 1) ∧ refSize (F₂ f) 1 = 1 / ((j₂ : ℝ) + 1) := fun f hf => by
    have h2 := (hDe _ _).1 hf
    dsimp only at h2
    rw [← offPast_eq_sample (F₂ f) le_rfl] at h2
    exact ⟨refSize_eq (a := F₁ f) (q := q) (j := j₁) h2.1.1 h2.1.2,
      refSize_eq (a := F₂ f) (q := 1) (j := j₂) h2.2.1 h2.2.2⟩
  have hF : AEMeasurable (fun f => ((F₂ f).sample, offPast (F₁ f) q,
      seenHeights b (N₁ (1 / ((j₁ : ℝ) + 1)) f) (N₂ (1 / ((j₂ : ℝ) + 1)) f))) b.law :=
    hW₂.prodMk (hW₁.prodMk (measurable_seenHeights b (hN.fst.meas _) (hN.snd.meas _)).aemeasurable)
  refine norZ_swap (F' := wholeRecord b F₁ F₂ N₁ N₂ q) hF
    (D := (fun z : (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ => (z.1, z.2.1)) ⁻¹' Dj (j₁, j₂))
    (D' := (fun z : (ℚ → Option Curve) × (ℚ → Option Curve) × ℤ × ℤ => (z.1, z.2.1)) ⁻¹' Dj (j₁, j₂))
    (hmz (hDm _)) (hmz (hDm _)) measurable_id measurable_id (ae_of_all _ fun _ => Iff.rfl) ?_ ?_ hlev
    (hin.mono fun _ h hf => h hf)
  · refine ae_of_all _ fun f hf => ?_
    obtain ⟨e1, e2⟩ := hrs f hf
    show ((F₂ f).sample, offPast (F₁ f) q,
        seenHeights b (N₁ (1 / ((j₁ : ℝ) + 1)) f) (N₂ (1 / ((j₂ : ℝ) + 1)) f)) =
      ((F₂ f).sample, offPast (F₁ f) q, seenHeights b (N₁ (refSize (F₁ f) q) f) (N₂ (refSize (F₂ f) 1) f))
    rw [e1, e2]
  · refine ae_of_all _ fun f hf => ?_
    obtain ⟨e1, e2⟩ := hrs f hf
    show ((F₂ f).sample, offPast (F₁ f) q, seenHeights b (N₁ (refSize (F₁ f) q) f) (N₂ (refSize (F₂ f) 1) f)) =
      ((F₂ f).sample, offPast (F₁ f) q,
        seenHeights b (N₁ (1 / ((j₁ : ℝ) + 1)) f) (N₂ (1 / ((j₂ : ℝ) + 1)) f))
    rw [e1, e2]

/-- **The field given the whole of line 2 and line 1 up to a size.** Given the whole of line 2, line 1
up to the size `q` and the heights which are seen, the field on a test function `φ` is normal with the
Green covariance of the domain off these lines, and this variance is known to the record. -/
theorem nor_whole_of_means {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {W₁ W₂ : ArcRule} {N₁ N₂ : ℝ → Fld b.U → ℤ} (hN : IsHeightPair b p v₁ v₂ F₁ F₂ W₁ W₂ N₁ N₂)
    {T₁ T₂ : ℕ → Fld b.U → ℝ} (hT₁ : ∀ n, LineStop b F₁ (T₁ n)) (hT₂ : ∀ n, LineStop b F₂ (T₂ n))
    (hm₁ : ∀ᵐ f ∂b.law, Monotone fun n => T₁ n f) (hm₂ : ∀ᵐ f ∂b.law, Monotone fun n => T₂ n f)
    (he₁ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₁ f).size t ≤ T₁ n f)
    (he₂ : ∀ᵐ f ∂b.law, ∀ t : ℝ, 0 ≤ t → ∀ᶠ n in atTop, (F₂ f).size t ≤ T₂ n f)
    (hmean : ∀ (S₁ S₂ : Fld b.U → ℝ) (M : Fld b.U → Fld b.U), LineStop b F₁ S₁ → LineStop b F₂ S₂ →
      PairMean b F₁ F₂ S₁ S₂ M → ∀ q₁ q₂ : ℝ, 0 < q₁ → 0 < q₂ →
      ∃ g : (Curve × Curve) × ℤ × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, q₁ ≤ S₁ f → q₂ ≤ S₂ f →
        b.gauge.pin (M f) =
          g ((offStopped (F₁ f) (S₁ f), offStopped (F₂ f) (S₂ f)), seenHeights b (N₁ q₁ f) (N₂ q₂ f)))
    {q : ℝ} (hq : 0 < q) (φ : Test b.U) (hφ : b.U = ⊤ → resonant (period p.q) φ) :
    AEStronglyMeasurable[readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ q)]
        (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ) b.law ∧
      NorZ b.law (readSigma b.law (wholeRecord b F₁ F₂ N₁ N₂ q)) univ (fun f => f φ)
        (fun f => greenCov (wholeDomain b F₁ F₂ q f) φ φ) := by
  have hmain := norZ_whole hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hN hT₁ hT₂ hm₁ hm₂ he₁ he₂ hmean hq φ hφ
  exact ⟨aesm_of_norZ hmain, hmain⟩

end IGBlueprint.PrintedP5
