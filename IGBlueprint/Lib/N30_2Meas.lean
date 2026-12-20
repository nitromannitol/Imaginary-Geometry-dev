import IGBlueprint.Lib.N30_2Rec

/-!
# Node 30.2: measurable read-out of the integers

`PlaneRay.index e t` is the integer part of the lift `e.U t` in turns. Two facts make the
integers of a run measurable:

* on the measurable set of rays with continuous lift and trace (a coordinate of the σ-field of
  `PlaneRay`), evaluation of the lift at a random time is a limit of evaluations at dyadic
  times (`evalU`, `measurable_evalU`);
* a ray stopped at its exit time (`e.exitRay W = e`, part of `Ray.consistent`) has the same
  lift at the base time `min t (exitTime)` of a cut as at the cut `t` itself
  (`index_baseTime`).

Under the regularity `Reg` of the zeroth stopped lift of every label (almost surely) and
compactness, the integers are recovered from the full record alone (`recovers_J_of_R`, K2) and
are a.e. measurable from the rays and the schedule (`aemeasurable_Jv`, K1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N30_2Meas

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N30_2Rec

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-! ## Integers of a lift -/

/-- The integer part in turns of a real lift. -/
def idxv (u : ℝ) : ℤ := ⌊(u - fracTurn u) / fullTurn + 1 / 2⌋

lemma measurable_idxv : Measurable idxv := by
  unfold idxv fracTurn cis
  have h1 : Measurable fun u : ℝ => (Complex.exp ((u : ℂ) * Complex.I)).arg :=
    Complex.measurable_arg.comp (by fun_prop)
  exact (((measurable_id.sub h1).div_const _).add_const _).floor

lemma fracTurn_add_int (u : ℝ) (k : ℤ) : fracTurn (u + k * fullTurn) = fracTurn u := by
  unfold fracTurn cis fullTurn
  congr 1
  rw [show ((u + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
    (u : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma idxv_add_int (u : ℝ) (k : ℤ) : idxv (u + k * fullTurn) = idxv u + k := by
  unfold idxv
  rw [fracTurn_add_int]
  have e : (u + k * fullTurn - fracTurn u) / fullTurn + 1 / 2 =
      ((u - fracTurn u) / fullTurn + 1 / 2) + (k : ℝ) := by
    field_simp [fullTurn_ne_zero]
    ring
  rw [e, Int.floor_add_intCast]

lemma exists_turns (u : ℝ) : ∃ k : ℤ, u = fracTurn u + k * fullTurn := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hsum := toIocMod_add_toIocDiv_zsmul hp (-Real.pi) u
  have hmem := toIocMod_mem_Ioc hp (-Real.pi) u
  refine ⟨toIocDiv hp (-Real.pi) u, ?_⟩
  rw [zsmul_eq_mul] at hsum
  have hu : u = toIocMod hp (-Real.pi) u + (toIocDiv hp (-Real.pi) u : ℝ) * (2 * Real.pi) := by
    linarith
  have hfr : fracTurn u = toIocMod hp (-Real.pi) u := by
    unfold fracTurn cis
    have h1 : ((u : ℂ) * Complex.I) = ((toIocMod hp (-Real.pi) u : ℝ) : ℂ) * Complex.I +
        ((toIocDiv hp (-Real.pi) u : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      conv_lhs => rw [hu]
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_mul_I]
    apply Complex.arg_cos_add_sin_mul_I
    refine ⟨hmem.1, ?_⟩
    have := hmem.2
    linarith
  rw [hfr, fullTurn]
  linarith

lemma floor_int_add_half' (k : ℤ) : ⌊(k : ℝ) + 1 / 2⌋ = k := floor_int_add_half k

/-- `PlaneRay.index` is `idxv` of the lift. -/
lemma index_eq_idxv (e : PlaneRay) (t : ℝ) : e.index t = idxv (e.U t) := by
  unfold PlaneRay.index
  have hs := Classical.epsilon_spec (exists_turns (e.U t))
  set k := Classical.epsilon fun n : ℤ => e.U t = fracTurn (e.U t) + n * fullTurn
  unfold idxv
  have e1 : (e.U t - fracTurn (e.U t)) / fullTurn = k := by
    rw [div_eq_iff fullTurn_ne_zero]; linarith
  rw [e1, floor_int_add_half']

/-- For a ray stopped at its exit, the base time of a cut gives the same integer as the cut. -/
lemma index_baseTime {e : PlaneRay} {W : Window} (he : e.exitRay W = e) (t : ℝ) :
    e.index (min t (e.exitTime W)) = e.index t := by
  rw [index_eq_idxv, index_eq_idxv]
  congr 1
  have hU : e.U = e.U ∘ min (e.exitTime W) := by
    conv_lhs => rw [← he]
    rfl
  conv_rhs => rw [hU]
  rw [Function.comp_apply, min_comm]

/-! ## Evaluation of the lift at a random time -/

/-- Rays with continuous lift and trace (a coordinate of the σ-field). -/
def Cont (a : PlaneRay) : Prop := Continuous a.U ∧ Continuous a.η

lemma measurableSet_cont : MeasurableSet {a : PlaneRay | Cont a} := by
  have : {a : PlaneRay | Cont a} =
      obs ⁻¹' {o | o.2.2.2.1 = true} := by
    ext a; simp [obs, Cont]
  rw [this]
  exact measurable_obs
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      (measurableSet_singleton true))

/-- The lift at a time, set to `0` off the continuous rays. -/
def evalU (p : PlaneRay × ℝ) : ℝ := if Cont p.1 then p.1.U p.2 else 0

/-- Dyadic approximation of `evalU`. -/
def evalUk (k : ℕ) (p : PlaneRay × ℝ) : ℝ :=
  if Cont p.1 then p.1.U ((⌈p.2 * 2 ^ k⌉ : ℤ) / 2 ^ k) else 0

lemma measurable_evalUk (k : ℕ) : Measurable (evalUk k) := by
  unfold evalUk
  refine Measurable.ite (measurable_fst measurableSet_cont) ?_ measurable_const
  have h1 : Measurable fun q : PlaneRay × ℤ => q.1.U ((q.2 : ℝ) / 2 ^ k) :=
    measurable_from_prod_countable_left fun j => by exact measurable_rayU ((j : ℝ) / 2 ^ k)
  exact h1.comp (measurable_fst.prodMk ((measurable_snd.mul_const _).ceil))

lemma tendsto_dyadic (t : ℝ) :
    Tendsto (fun k : ℕ => ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k) atTop (𝓝 t) := by
  have hle : ∀ k : ℕ, t ≤ ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k := fun k => by
    rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have hge : ∀ k : ℕ, ((⌈t * 2 ^ k⌉ : ℤ) : ℝ) / 2 ^ k ≤ t + (1 / 2) ^ k := fun k => by
    rw [div_le_iff₀ (by positivity)]
    have := Int.ceil_lt_add_one (t * 2 ^ k)
    have e : (t + (1 / 2) ^ k) * 2 ^ k = t * 2 ^ k + 1 := by
      rw [add_mul, ← mul_pow]; norm_num
    linarith
  have hlim : Tendsto (fun k : ℕ => t + (1 / 2 : ℝ) ^ k) atTop (𝓝 t) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_add t
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hle hge

lemma measurable_evalU : Measurable evalU := by
  refine measurable_of_tendsto_metrizable (f := fun k => evalUk k) measurable_evalUk ?_
  refine tendsto_pi_nhds.2 fun p => ?_
  unfold evalUk evalU
  by_cases hc : Cont p.1
  · simp only [hc, if_true]
    exact (hc.1.tendsto _).comp (tendsto_dyadic p.2)
  · simp only [hc, if_false]
    exact tendsto_const_nhds

/-! ## Cut times -/

/-- The time of a cut (`0` otherwise). -/
def tcv : RayCut → ℝ
  | .cut s => s
  | _ => 0

/-- The same through the code of a cut. -/
def tcvCode (o : Option (Option ℝ)) : ℝ :=
  if (optCode o).1 = true ∧ (optCode (optCode o).2).1 = true then (optCode (optCode o).2).2 else 0

lemma measurable_tcv : Measurable tcv := by
  have e : tcv = tcvCode ∘ RayCut.encode := by
    funext c; cases c <;> simp [tcv, tcvCode, RayCut.encode, optCode]
  rw [e]
  refine Measurable.comp ?_ (comap_measurable RayCut.encode)
  unfold tcvCode
  refine Measurable.ite ?_ ?_ measurable_const
  · refine MeasurableSet.inter ?_ ?_
    · exact (measurable_fst.comp measurable_optCode) (measurableSet_singleton true)
    · exact (measurable_fst.comp (measurable_optCode.comp (measurable_snd.comp measurable_optCode)))
        (measurableSet_singleton true)
  · exact measurable_snd.comp (measurable_optCode.comp (measurable_snd.comp measurable_optCode))

/-! ## Regular rays -/

/-- The zeroth stopped lift of a ray is regular: continuous, and stopped at its exit from the
first window of the exhaustion. -/
def Reg (W : Window) (γ : Ray) : Prop :=
  Cont (γ 0) ∧ (γ 0).exitRay (exhauster W 0) = γ 0

lemma cont_absolute {a : PlaneRay} (ha : Cont a) (t : ℝ) : Cont (a.absolute t) :=
  ⟨ha.1.comp (continuous_const.min continuous_id), ha.2.comp (continuous_const.min continuous_id)⟩

lemma cont_addIndex {a : PlaneRay} (ha : Cont a) (j : ℤ) : Cont (a.addIndex j) :=
  ⟨ha.1.add continuous_const, ha.2⟩

/-- The integer of a positive cut request on a regular ray is `idxv` of the lift at the cut. -/
lemma request_index {U : Window} {z : Fin n → ℂ} {γ : Fin n → Ray} {r : Request n} {t : ℝ}
    (hc : r.atCut = .cut t) (hreg : Reg (around U (z r.label)) (γ r.label)) :
    r.index U z γ = idxv (evalU (γ r.label 0, t)) := by
  unfold Request.index RayCut.index RayCut.baseTime
  rw [hc]
  simp only
  unfold Ray.endTime
  rw [index_baseTime hreg.2, index_eq_idxv]
  unfold evalU
  simp only [hreg.1, ↓reduceIte]

/-! ## K2: the integers from the full record -/

variable [NeZero n]

/-- The integers read from the full record: the stored lift at its own cut. -/
def FR (l : Reports n) : Fin m → ℤ := fun i =>
  if (entry l i).2.1 = RayCut.seed then 0 else idxv (evalU (((entry l i).2.2.2 0), tcv (entry l i).2.1))


lemma measurable_FR : Measurable (FR (n := n) (m := m)) := by
  refine Measurable.of_eval fun i => ?_
  unfold FR
  have hc : Measurable fun l : Reports n => (entry l i).2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_entry i))
  refine Measurable.ite (hc measurableSet_seed) measurable_const ?_
  refine measurable_idxv.comp (measurable_evalU.comp ?_)
  exact ((measurable_pi_apply 0).comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_entry i))))).prodMk (measurable_tcv.comp hc)

/-- Under regularity and compactness, `FR` of the full record is the vector of integers. -/
theorem FR_eq (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m)
    (hfull : ∀ i, (s i).atCut ≠ .full)
    (hreg : ∀ i, (s i).atCut ≠ .seed → Reg (around U (z (s i).label)) (γ (s i).label)) :
    FR (Schedule.record U z γ s .all) = Jv U z γ s := by
  funext i
  unfold FR
  rw [entry_record]
  simp only [rep1, Request.shows, Jv]
  by_cases hs : (s i).atCut = .seed
  · simp [hs]
  obtain ⟨t, ht⟩ : ∃ t, (s i).atCut = .cut t := by
    cases h : (s i).atCut with
    | seed => exact absurd h hs
    | cut t => exact ⟨t, rfl⟩
    | full => exact absurd h (hfull i)
  have hreq := request_index (U := U) (z := z) (γ := γ) ht (hreg i hs)
  have hC := (hreg i hs).1
  simp only [hs, ↓reduceIte, ne_eq, not_false_eq_true]
  rw [hreq, ht]
  simp only [RayCut.sample, tcv, Ray.addIndex]
  unfold evalU
  simp only [cont_addIndex (cont_absolute hC t), hC, ↓reduceIte]
  simp only [PlaneRay.addIndex, PlaneRay.absolute, Function.comp_apply, min_self]
  rw [idxv_add_int]
  ring

/-- **K2.** Under a.s. regularity and compactness, the integers are recovered from the full
record alone. -/
theorem recovers_J_of_R {P : Measure Ω} {U : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n m}
    (hR : AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .all) P)
    (hfull : ∀ᵐ x ∂P, ∀ i, (s x i).atCut ≠ .full)
    (hreg : ∀ᵐ x ∂P, ∀ l, Reg (around U (z l)) (γ x l)) :
    Recovers P (fun x => Schedule.record U z (γ x) (s x) .all)
      (fun x => Jv U z (γ x) (s x)) := by
  refine ⟨hR, FR, measurable_FR, ?_⟩
  filter_upwards [hfull, hreg] with x h1 h2
  exact FR_eq U z (γ x) (s x) h1 (fun i _ => h2 _)

/-- **Clause 3 of `marked`**: the full record recovers the geometric record and the integers. -/
theorem recovers_ZJ_of_R {P : Measure Ω} {U : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n m}
    (hR : AEMeasurable (fun x => Schedule.record U z (γ x) (s x) .all) P)
    (hfull : ∀ᵐ x ∂P, ∀ i, (s x i).atCut ≠ .full)
    (hreg : ∀ᵐ x ∂P, ∀ l, Reg (around U (z l)) (γ x l)) :
    Recovers P (fun x => Schedule.record U z (γ x) (s x) .all)
      (fun x => (Schedule.record U z (γ x) (s x) .geometric, Jv U z (γ x) (s x))) := by
  refine ⟨hR, fun l => (toZ (l, FR (m := m) l), FR (m := m) l),
    (measurable_toZ.comp (measurable_id.prodMk (measurable_FR (m := m)))).prodMk
      (measurable_FR (m := m)), ?_⟩
  filter_upwards [hfull, hreg] with x h1 h2
  have hJ := FR_eq U z (γ x) (s x) h1 (fun i _ => h2 _)
  simp only [hJ, toZ_eq]

/-! ## K1: the integers from the rays and the schedule -/

omit [NeZero n] in
/-- The origin from the seed flags and the integers of the requests. -/
def Oc (U : Window) (p : (Fin m → Bool) × (Fin m → ℤ)) : ℤ :=
  if U = ⊤ then ((List.finRange m).find? (fun k => !p.1 k)).elim 0 p.2 else 0

omit [NeZero n] in
/-- The relative integers from the seed flags and the integers of the requests. -/
def Fc (U : Window) (p : (Fin m → Bool) × (Fin m → ℤ)) : Fin m → ℤ :=
  fun i => if p.1 i then 0 else p.2 i - Oc U p

omit [NeZero n] in
lemma measurable_Fc (U : Window) : Measurable (Fc (m := m) U) := measurable_of_countable _

omit [NeZero n] in
/-- Seed flags of a schedule. -/
def flags (s : Schedule n m) : Fin m → Bool := fun k => if (s k).atCut = RayCut.seed then true else false

omit [NeZero n] in
lemma Jv_eq_Fc (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m) :
    Jv U z γ s = Fc U (flags s, fun k => if (s k).atCut = .seed then 0 else (s k).index U z γ) := by
  funext i
  unfold Jv Fc flags
  by_cases hi : (s i).atCut = .seed
  · simp [hi]
  simp only [hi, ↓reduceIte, ne_eq, not_false_eq_true, Bool.false_eq_true]
  congr 1
  unfold Request.origin Oc
  split_ifs with hU
  · rw [List.ofFn_eq_map, List.find?_map]
    have hp : ((fun r : Request n => r.atCut != RayCut.seed) ∘ s) =
        fun k => !(if (s k).atCut = RayCut.seed then true else false) := by
      funext k
      simp only [Function.comp_apply]
      by_cases h : (s k).atCut = RayCut.seed <;> simp [h]
    rw [hp]
    cases hf : (List.finRange m).find? (fun k => !(if (s k).atCut = RayCut.seed then true else false))
      with
    | none => rfl
    | some k =>
      have hk := List.find?_some hf
      have hk' : ¬ (s k).atCut = RayCut.seed := by
        intro h; simp [h] at hk
      simp [hk']
  · rfl

omit [NeZero n] in
lemma measurable_atCut : Measurable fun r : Request n => r.atCut :=
  (measurable_fst.comp measurable_snd).comp (comap_measurable _)

omit [NeZero n] in
lemma measurable_label : Measurable fun r : Request n => r.label :=
  measurable_fst.comp (comap_measurable _)

omit [NeZero n] in
/-- The measurable data from which the integers are computed. -/
def Gdata (q : (Fin n → Ray) × Schedule n m) : (Fin m → Bool) × (Fin m → ℤ) :=
  (flags q.2, fun k => if (q.2 k).atCut = RayCut.seed then 0 else
    idxv (evalU (q.1 (q.2 k).label 0, tcv (q.2 k).atCut)))

omit [NeZero n] in
lemma measurable_Gdata : Measurable (Gdata (n := n) (m := m)) := by
  have hc : ∀ k : Fin m, Measurable fun q : (Fin n → Ray) × Schedule n m => (q.2 k).atCut :=
    fun k => measurable_atCut.comp ((measurable_pi_apply k).comp measurable_snd)
  have hl : ∀ k : Fin m, Measurable fun q : (Fin n → Ray) × Schedule n m => (q.2 k).label :=
    fun k => measurable_label.comp ((measurable_pi_apply k).comp measurable_snd)
  have hap : Measurable fun p : (Fin n → Ray) × Fin n => p.1 p.2 :=
    measurable_from_prod_countable_left fun l => by exact measurable_pi_apply l
  refine Measurable.prodMk (Measurable.of_eval fun k => ?_) (Measurable.of_eval fun k => ?_)
  · exact Measurable.ite ((hc k) measurableSet_seed) measurable_const measurable_const
  · refine Measurable.ite ((hc k) measurableSet_seed) measurable_const ?_
    refine measurable_idxv.comp (measurable_evalU.comp ?_)
    exact ((measurable_pi_apply 0).comp (hap.comp (measurable_fst.prodMk (hl k)))).prodMk
      (measurable_tcv.comp (hc k))

omit [NeZero n] in
lemma Jv_eq_Gdata (U : Window) (z : Fin n → ℂ) (γ : Fin n → Ray) (s : Schedule n m)
    (hfull : ∀ i, (s i).atCut ≠ .full)
    (hreg : ∀ l, Reg (around U (z l)) (γ l)) :
    Jv U z γ s = Fc U (Gdata (γ, s)) := by
  rw [Jv_eq_Fc]
  unfold Gdata
  congr 2
  funext k
  by_cases hk : (s k).atCut = .seed
  · simp [hk]
  obtain ⟨t, ht⟩ : ∃ t, (s k).atCut = .cut t := by
    cases h : (s k).atCut with
    | seed => exact absurd h hk
    | cut t => exact ⟨t, rfl⟩
    | full => exact absurd h (hfull k)
  simp only [hk, ↓reduceIte]
  rw [request_index ht (hreg _), ht]
  rfl

omit [NeZero n] in
/-- **K1.** Under a.s. regularity and compactness the integers are a.e. measurable. -/
theorem aemeasurable_Jv {P : Measure Ω} {U : Window} {z : Fin n → ℂ} {γ : Ω → Fin n → Ray}
    {s : Ω → Schedule n m} (hγ : AEMeasurable γ P) (hs : AEMeasurable s P)
    (hfull : ∀ᵐ x ∂P, ∀ i, (s x i).atCut ≠ .full)
    (hreg : ∀ᵐ x ∂P, ∀ l, Reg (around U (z l)) (γ x l)) :
    AEMeasurable (fun x => Jv U z (γ x) (s x)) P := by
  refine (((measurable_Fc U).comp measurable_Gdata).comp_aemeasurable (hγ.prodMk hs)).congr ?_
  filter_upwards [hfull, hreg] with x h1 h2
  exact (Jv_eq_Gdata U z (γ x) (s x) h1 h2).symm

/-! ## Regularity from the laws -/

omit [NeZero n] in
lemma cont_of_stopped {e : PlaneRay} {T : ℝ} (hst : e.absolute T = e)
    (hU : ContinuousOn e.U (Iic T)) (hη : ContinuousOn e.η (Iic T)) : Cont e := by
  rw [← hst]
  exact ⟨hU.comp_continuous (continuous_const.min continuous_id) (fun t => mem_Iic.mpr (min_le_left _ _)),
    hη.comp_continuous (continuous_const.min continuous_id) (fun t => mem_Iic.mpr (min_le_left _ _))⟩

omit [NeZero n] in
lemma continuous_of_forall_Iic {X : Type} [TopologicalSpace X] {f : ℝ → X}
    (h : ∀ T, ContinuousOn f (Iic T)) : Continuous f :=
  continuous_iff_continuousAt.2 fun t =>
    (h (t + 1)).continuousAt (Iic_mem_nhds (by linarith))

omit [NeZero n] in
lemma absolute_absolute (a : PlaneRay) (T : ℝ) : (a.absolute T).absolute T = a.absolute T := by
  simp only [PlaneRay.absolute, PlaneRay.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext t <;> simp [Function.comp_apply, min_self, ← min_assoc]

omit [NeZero n] in
/-- A ray with continuous trace stays stopped at its exit time. -/
lemma exitRay_exitRay {a : PlaneRay} (hη : Continuous a.η) (W : Window) :
    (a.exitRay W).exitRay W = a.exitRay W := by
  set T := a.exitTime W with hT
  set S := {t | a.η t ∉ points W} with hS
  have hTS : T = sInf S := rfl
  suffices h : (a.absolute T).exitTime W = T by
    show (a.absolute T).absolute ((a.absolute T).exitTime W) = a.absolute T
    rw [h, absolute_absolute]
  show sInf {t | (a.η ∘ min T) t ∉ points W} = T
  have hcl : IsClosed S := (W.isOpen.isClosed_compl).preimage hη
  rcases S.eq_empty_or_nonempty with h0 | hne
  · have hT0 : T = 0 := by rw [hTS, h0, Real.sInf_empty]
    have : {t | (a.η ∘ min T) t ∉ points W} = ∅ := by
      ext t
      simp only [mem_setOf_eq, Function.comp_apply, mem_empty_iff_false, iff_false, not_not]
      by_contra hc
      have : min T t ∈ S := hc
      rw [h0] at this
      exact this
    rw [this, Real.sInf_empty, hT0]
  by_cases hbdd : BddBelow S
  · have hmem : T ∈ S := hcl.csInf_mem hne hbdd
    have : {t | (a.η ∘ min T) t ∉ points W} = Ici T := by
      ext t
      simp only [mem_setOf_eq, Function.comp_apply, mem_Ici]
      constructor
      · intro ht
        by_contra hlt
        push_neg at hlt
        have hmin : min T t = t := min_eq_right hlt.le
        rw [hmin] at ht
        exact absurd (csInf_le hbdd ht) (not_le.mpr hlt)
      · intro ht
        rw [min_eq_left ht]
        exact hmem
    rw [this, csInf_Ici]
  · have hT0 : T = 0 := by rw [hTS]; exact Real.sInf_of_not_bddBelow hbdd
    have hnb : ¬ BddBelow {t | (a.η ∘ min T) t ∉ points W} := by
      rintro ⟨M, hM⟩
      apply hbdd
      refine ⟨min M T, fun t ht => ?_⟩
      by_contra hlt
      push_neg at hlt
      have htT : t ≤ T := hlt.le.trans (min_le_right _ _)
      have : t ∈ {t | (a.η ∘ min T) t ∉ points W} := by
        show a.η (min T t) ∉ points W
        rw [min_eq_right htT]
        exact ht
      exact absurd (hM this) (not_le.mpr (hlt.trans_le (min_le_left _ _)))
    rw [Real.sInf_of_not_bddBelow hnb, hT0]

omit [NeZero n] in
/-- Regularity in a proper domain, from 22.1. The proper data of the translated window is a
hypothesis. -/
theorem reg_proper {P : Measure Ω} {b : Background} {p : Seed} {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hp : p.good) (hU : b.U ≠ ⊤)
    (hs : RaySample b p P z θ h γ)
    (hprop : properData (around b.U z) (fun w => b.m (w + z) + θ * p.σ)) :
    ∀ᵐ x ∂P, Reg (around b.U z) (γ x) := by
  obtain ⟨-, -, hlaw⟩ := hs
  simp only [hU, ↓reduceIte] at hlaw
  set V := around b.U z with hV
  set m' := fun w => b.m (w + z) + θ * p.σ with hm'
  obtain ⟨hexit, ⟨V', hV'⟩, hmax, -⟩ := n22_1 p V m' hp hprop
  have hex : Exhausts V (exhauster V) := Classical.epsilon_spec ⟨V', hV'⟩
  have hM : Maximal p V m' (exhauster V) (maximal p V m') := by
    obtain ⟨J, hJ, -⟩ := hmax _ hex
    exact Classical.epsilon_spec ⟨J, hJ⟩
  have hW : exitWindow (exhauster V 0) V := (hex.1 0).1
  have hEP : ExitPrescription p m' (exhauster V 0) (exitJoint p m' (exhauster V 0) V) := by
    obtain ⟨⟨J', hJ', -⟩, -, -⟩ := hexit _ hW
    exact Classical.epsilon_spec ⟨J', hJ'⟩
  have h1 : ∀ᵐ y ∂(maximal p V m'), Reg V y.1 := by
    obtain ⟨-, hcons, hlaws⟩ := hM
    obtain ⟨h0m, h0e⟩ := hlaws 0
    have hA : ∀ᵐ q ∂(exitJoint p m' (exhauster V 0) V), Cont q.1 := by
      filter_upwards [hEP.2.1] with q hq
      obtain ⟨hst, hadm, -⟩ := hq
      exact cont_of_stopped hst.2.2 hadm.1.2.1 hadm.1.2.2.1
    rw [← h0e] at hA
    have hB := ae_of_ae_map h0m hA
    filter_upwards [hcons, hB] with y hy1 hy2
    exact ⟨hy2, (hy1 0).1.2.2⟩
  rw [← hlaw.2] at h1
  exact ae_of_ae_map hlaw.1 h1

omit [NeZero n] in
/-- Regularity in the plane, from the entrance law (existence: 21.2). -/
theorem reg_plane {P : Measure Ω} {b : Background} {p : Seed} {z : ℂ} {θ : ℝ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hU : b.U = ⊤)
    (hs : RaySample b p P z θ h γ) (hE : IsEntrance p (entrance p)) :
    ∀ᵐ x ∂P, Reg (around b.U z) (γ x) := by
  obtain ⟨-, -, hlaw⟩ := hs
  simp only [hU, ↓reduceIte] at hlaw
  obtain ⟨e, ⟨hem, hee⟩, hseq⟩ := hlaw
  have hA : ∀ᵐ q ∂(entrance p), Cont q.1 := by
    filter_upwards [hE.2.1.2.2.1] with q hq
    exact ⟨continuous_of_forall_Iic fun T => (hq.2 T).1.2.1,
      continuous_of_forall_Iic fun T => (hq.2 T).1.2.2.1⟩
  rw [← hee] at hA
  have hB := ae_of_ae_map hem hA
  have haround : around b.U z = ⊤ := by simp [around, hU]
  rw [haround]
  filter_upwards [hB, hseq] with x hx hsx
  obtain ⟨i, -, hγ⟩ := hsx
  have hc : Cont ((e x).addIndex i) := cont_addIndex hx i
  rw [hγ]
  refine ⟨cont_absolute hc _, ?_⟩
  exact exitRay_exitRay hc.2 _

/-! ## In the language of surveys -/

omit [NeZero n] in
/-- The entrance law satisfies its prescription (from 21.2). -/
lemma isEntrance_entrance {p : Seed} (hp : p.good) : IsEntrance p (entrance p) :=
  Classical.epsilon_spec (n21_2 p hp).2

omit [NeZero n] in
/-- A.s. regularity of all labels of a survey. In a proper domain it uses the proper data of
each translated window (`hprop`). -/
theorem reg_of_samples (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} (hf : d.samples P h γ)
    (hprop : d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ)) :
    ∀ᵐ x ∂P, ∀ l, Reg (around d.b.U (d.z l)) (γ x l) := by
  obtain ⟨hp, -, -, hfam⟩ := hf
  obtain ⟨-, -, -, hsam, -⟩ := hfam
  refine ae_all_iff.2 fun l => ?_
  by_cases hU : d.b.U = ⊤
  · exact reg_plane (γ := fun x => γ x l) hU (hsam l) (isEntrance_entrance hp)
  · exact reg_proper (γ := fun x => γ x l) hp hU (hsam l) (hprop hU l)

omit [NeZero n] in
lemma aemeasurable_rays (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} (hf : d.samples P h γ) : AEMeasurable γ P := by
  obtain ⟨-, -, -, hfam⟩ := hf
  obtain ⟨-, -, -, hsam, -⟩ := hfam
  exact AEMeasurable.of_eval fun l => (hsam l).2.1

omit [NeZero n] in
/-- **K1 for a survey.** -/
theorem aemeasurable_Jv_of_samples (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ)
    (hs : AEMeasurable s P) (hc : ∀ᵐ x ∂P, Schedule.noFull (s x))
    (hprop : d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ)) :
    AEMeasurable (fun x => Jv d.b.U d.z (γ x) (s x)) P :=
  aemeasurable_Jv (aemeasurable_rays d hf) hs hc (reg_of_samples d hf hprop)

/-- **Clause 3 of `marked` for a survey** (K2), given `R` a.e. measurable. -/
theorem recovers_ZJ_of_samples (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ)
    (hR : AEMeasurable (fun x => Schedule.record d.b.U d.z (γ x) (s x) .all) P)
    (hc : ∀ᵐ x ∂P, Schedule.noFull (s x))
    (hprop : d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ)) :
    Recovers P (fun x => Schedule.record d.b.U d.z (γ x) (s x) .all)
      (fun x => (Schedule.record d.b.U d.z (γ x) (s x) .geometric, Jv d.b.U d.z (γ x) (s x))) :=
  recovers_ZJ_of_R hR hc (reg_of_samples d hf hprop)

/-- **Clauses 1, 3 and 4 of `marked`** for a legal compact survey run: `Z` a.e. measurable,
`Recovers R (Z, J)` and `Recovers (Z, J) R`. -/
theorem recovery_clauses (d : Survey n) {P : Measure Ω} {h : Ω → Fld d.b.U}
    {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hf : d.samples P h γ)
    (ha : Schedule.adapted d.b.U d.z P γ s .geometric ∨ Schedule.adapted d.b.U d.z P γ s .all)
    (hc : ∀ᵐ x ∂P, Schedule.noFull (s x))
    (hprop : d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ)) :
    let Z := fun x => Schedule.record d.b.U d.z (γ x) (s x) .geometric
    let R := fun x => Schedule.record d.b.U d.z (γ x) (s x) .all
    let J := fun x => Jv d.b.U d.z (γ x) (s x)
    AEMeasurable Z P ∧ Recovers P R (fun x => (Z x, J x)) ∧ Recovers P (fun x => (Z x, J x)) R := by
  intro Z R J
  have hs : AEMeasurable s P := by
    rcases ha with ha | ha
    · exact ha.1
    · exact ha.1
  have hJ : AEMeasurable J P := aemeasurable_Jv_of_samples d hf hs hc hprop
  have hZR : AEMeasurable Z P ∧ AEMeasurable R P := by
    rcases ha with ha | ha
    · have hZ := aemeasurable_record_geometric ha
      exact ⟨hZ, aemeasurable_R_of hZ hJ⟩
    · have hR := aemeasurable_record_all ha
      exact ⟨aemeasurable_Z_of hR hJ, hR⟩
  exact ⟨hZR.1, recovers_ZJ_of_samples d hf hZR.2 hc hprop, recovers_R_of (hZR.1.prodMk hJ)⟩

end IGBlueprint.Lib.N30_2Meas
