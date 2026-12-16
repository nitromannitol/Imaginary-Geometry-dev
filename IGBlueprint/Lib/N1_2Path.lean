import IGBlueprint.Lib.N1_2Stage

/-!
# Clauses 2 and 3 of node 1.2

The point mass at the zero-driver stage `stage0 s x` has path law `dirac axisCurve`: the stage is
a measurable singleton, and its path is the axis after the reparametrization
`v ↦ v² / (v² + 4(1−v)²)` of `[0,1]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

/-! ### The stage is a measurable singleton -/

theorem stage_ext {a b : Stage} (hW : a.W = b.W) (hV : a.V = b.V) (hl : a.life = b.life)
    (hη : a.η = b.η) : a = b := by
  rcases a with ⟨⟨W, V, l⟩, η⟩
  rcases b with ⟨⟨W', V', l'⟩, η'⟩
  obtain rfl : W = W' := hW
  obtain rfl : V = V' := hV
  obtain rfl : l = l' := hl
  obtain rfl : η = η' := hη
  rfl

theorem measurableSet_singleton_stage0 (s : Side) (x : ℝ) :
    MeasurableSet ({stage0 s x} : Set Stage) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hS : Measurable (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) :=
    comap_measurable _
  have hDr : Measurable (fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) :=
    comap_measurable _
  have mD : Measurable (fun a : Stage => a.toDrive) := measurable_fst.comp hS
  have mη : Measurable (fun a : Stage => a.η) := measurable_fst.comp (measurable_snd.comp hS)
  have mηb : Measurable (fun a : Stage => decide (Continuous a.η)) :=
    measurable_snd.comp (measurable_snd.comp hS)
  have mW : Measurable (fun a : Stage => a.W) := (measurable_fst.comp hDr).comp mD
  have mV : Measurable (fun a : Stage => a.V) :=
    (measurable_fst.comp (measurable_snd.comp hDr)).comp mD
  have ml : Measurable (fun a : Stage => a.life) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hDr))).comp mD
  have mb : Measurable (fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) :=
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hDr))).comp mD
  have mVt : ∀ (s' : Side) (i : ℕ) (t : ℝ≥0), Measurable (fun a : Stage => a.V s' i t) :=
    fun s' i t => (measurable_pi_apply t).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply s').comp mV))
  have hmeas : MeasurableSet ({a : Stage | decide (Continuous a.η) = true} ∩
      {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true} ∩ {a | a.life = ⊤} ∩
      ⋂ t ∈ D, ({a : Stage | a.W t = 0} ∩ {a | a.η t = eta0 t} ∩
        ⋂ i : ℕ, ({a | a.V .left i t = (stage0 s x).V .left i t} ∩
          {a | a.V .right i t = (stage0 s x).V .right i t}))) := by
    refine (((mηb (measurableSet_singleton true)).inter (mb (measurableSet_singleton true))).inter
      (ml (measurableSet_singleton ⊤))).inter (MeasurableSet.biInter hDc fun t _ => ?_)
    exact ((((measurable_pi_apply t).comp mW) (measurableSet_singleton 0)).inter
      (((measurable_pi_apply t).comp mη) (measurableSet_singleton _))).inter
      (MeasurableSet.iInter fun i => ((mVt .left i t) (measurableSet_singleton _)).inter
        ((mVt .right i t) (measurableSet_singleton _)))
  convert hmeas using 1
  ext a
  constructor
  · rintro rfl
    refine ⟨⟨⟨decide_eq_true continuous_eta0,
      decide_eq_true ⟨(stage0_frozen s x).1, (stage0_frozen s x).2.1⟩⟩, rfl⟩,
      Set.mem_iInter₂.2 fun t _ => ⟨⟨rfl, rfl⟩, Set.mem_iInter.2 fun i => ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hηc : Continuous a.η := of_decide_eq_true h1
    obtain ⟨hWc, hVc⟩ := of_decide_eq_true h2
    have h4' := fun t ht => Set.mem_iInter₂.1 h4 t ht
    have hW : a.W = (stage0 s x).W :=
      Continuous.ext_on hDd hWc continuous_const fun t ht => (h4' t ht).1.1
    have hη : a.η = (stage0 s x).η :=
      Continuous.ext_on hDd hηc continuous_eta0 fun t ht => (h4' t ht).1.2
    have hV : a.V = (stage0 s x).V := by
      funext s' i
      refine Continuous.ext_on hDd (hVc s' i) ((stage0_frozen s x).2.1 s' i) fun t ht => ?_
      have := Set.mem_iInter.1 (h4' t ht).2 i
      cases s'
      · exact this.1
      · exact this.2
    exact Set.mem_singleton_iff.2 (stage_ext hW hV h3 hη)

theorem ae_dirac_stage {a₀ : Stage} (hm : MeasurableSet ({a₀} : Set Stage))
    {p : Stage → Prop} (h : p a₀) : ∀ᵐ a ∂(Measure.dirac a₀), p a := by
  have h0 : Measure.dirac a₀ ({a₀}ᶜ) = 0 := by
    rw [Measure.dirac_apply' _ hm.compl]
    simp
  refine ae_iff.2 (measure_mono_null (fun a ha => ?_) h0)
  intro hEq
  rw [Set.mem_singleton_iff.1 hEq] at ha
  exact ha h

/-! ### The path of the stage is the axis -/

/-- The clock change taking the axis clock to the stage clock. -/
def gclock (v : ℝ) : ℝ := v ^ 2 / (v ^ 2 + 4 * (1 - v) ^ 2)

theorem gden_pos (v : ℝ) : 0 < v ^ 2 + 4 * (1 - v) ^ 2 := by
  nlinarith [sq_nonneg (5 * v - 4)]

theorem gclock_mem {v : ℝ} : gclock v ∈ unitInterval := by
  have hd := gden_pos v
  exact ⟨div_nonneg (sq_nonneg _) hd.le, (div_le_one hd).2 (by nlinarith [sq_nonneg (1 - v)])⟩

theorem gclock_lt {v w : ℝ} (hv : v ∈ unitInterval) (hw : w ∈ unitInterval) (h : v < w) :
    gclock v < gclock w := by
  unfold gclock
  rw [div_lt_div_iff₀ (gden_pos v) (gden_pos w)]
  have ha0 : 0 ≤ v * (1 - w) := mul_nonneg hv.1 (by linarith [hw.2])
  have hab : v * (1 - w) < w * (1 - v) := by nlinarith
  have := mul_self_lt_mul_self ha0 hab
  nlinarith

theorem gclock_zero : gclock 0 = 0 := by simp [gclock]

theorem gclock_one : gclock 1 = 1 := by simp [gclock]

/-- `gclock` on `[0,1]`. -/
def gI (v : unitInterval) : unitInterval := ⟨gclock v, gclock_mem⟩

theorem gI_strictMono : StrictMono gI := fun v w h => gclock_lt v.2 w.2 h

theorem gI_surjective : Function.Surjective gI := by
  intro u
  have hc : ContinuousOn gclock (Icc 0 1) := by
    show ContinuousOn (fun v : ℝ => v ^ 2 / (v ^ 2 + 4 * (1 - v) ^ 2)) (Icc 0 1)
    exact ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun v _ => (gden_pos v).ne'
  obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc zero_le_one hc
    (show (u : ℝ) ∈ Icc (gclock 0) (gclock 1) by rw [gclock_zero, gclock_one]; exact u.2)
  exact ⟨⟨v, hv⟩, Subtype.ext hgv⟩

theorem gclock_key {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1) :
    gclock v < 1 ∧ 2 * Real.sqrt (gclock v / (1 - gclock v)) = v / (1 - v) := by
  have hd := gden_pos v
  have hd' := hd.ne'
  have h1v : 0 < 1 - v := by linarith
  have h1v' := h1v.ne'
  have hlt : gclock v < 1 := (div_lt_one hd).2 (by nlinarith)
  refine ⟨hlt, ?_⟩
  have hg1 : 1 - gclock v = 4 * (1 - v) ^ 2 / (v ^ 2 + 4 * (1 - v) ^ 2) := by
    unfold gclock
    field_simp
    ring
  have hq : gclock v / (1 - gclock v) = (v / (2 * (1 - v))) ^ 2 := by
    rw [hg1]
    unfold gclock
    field_simp
    ring
  rw [hq, Real.sqrt_sq (div_nonneg h0 (by linarith)), ← mul_div_assoc,
    mul_div_mul_left _ _ two_ne_zero]

theorem fromTime_gclock (s : Side) (x : ℝ) {v : ℝ} (hv : v ∈ unitInterval) :
    (stage0 s x).fromTime (gclock v) =
      (fun t : ℝ => if t < 1 then north (t / (1 - t)) else pole) v := by
  rcases hv.2.lt_or_eq with h1 | rfl
  · obtain ⟨hlt, hk⟩ := gclock_key hv.1 h1
    simp only [Stage.fromTime, if_pos hlt, if_pos h1, north]
    show pt (eta0 _) = _
    rw [eta0, Real.coe_toNNReal _ (div_nonneg (gclock_mem (v := v)).1 (by linarith)), hk]
  · simp [Stage.fromTime, Stage.endPoint, gclock_one, stage0]

/-- **The path of the zero-driver stage is the axis.** -/
theorem stage0_path (s : Side) (x : ℝ) : (stage0 s x).path = axisCurve := by
  have hf := continuousOn_fromTime (a := stage0 s x) rfl continuous_eta0 tendsto_eta0
  have hg := continuousOn_axisFun
  set p := Classical.epsilon fun p : RawCurve => ∀ u, p u = (stage0 s x).fromTime u with hpdef
  set r := Classical.epsilon fun p : RawCurve =>
    ∀ u, p u = (fun t : ℝ => if t < 1 then north (t / (1 - t)) else pole) u with hrdef
  have hp : ∀ u, p u = (stage0 s x).fromTime u := fun u => ofFun_spec hf u
  have hr : ∀ u, r u = (fun t : ℝ => if t < 1 then north (t / (1 - t)) else pole) u :=
    fun u => ofFun_spec hg u
  let G : unitInterval ≃o unitInterval :=
    StrictMono.orderIsoOfSurjective gI gI_strictMono gI_surjective
  have hG : ∀ u, ((G u : unitInterval) : ℝ) = gclock u := fun u => by
    rw [show G u = gI u from
      congrFun (StrictMono.coe_orderIsoOfSurjective gI gI_strictMono gI_surjective) u]
    rfl
  have hrp : matchCost r p = 0 := by
    refine le_antisymm ?_ (matchCost_nonneg r p)
    unfold matchCost
    have hnn : ∀ c ∈ {c | ∃ e : unitInterval ≃o unitInterval,
        c = sSup (range fun u => sdist (r u) (p (e u)))}, 0 ≤ c := by
      rintro c ⟨e, rfl⟩
      exact Real.sSup_nonneg (by rintro _ ⟨u, rfl⟩; exact sdist_nonneg _ _)
    refine (csInf_le ⟨0, hnn⟩ ⟨G, rfl⟩).trans (le_of_eq ?_)
    have h0 : (fun u => sdist (r u) (p (G u))) = fun _ => 0 := by
      funext u
      rw [hr, hp, hG, fromTime_gclock s x u.2, sdist_self]
    rw [h0, Set.range_const, csSup_singleton]
  exact (Quot.sound (r := fun f g : RawCurve => matchCost f g = 0) hrp).symm

/-! ### Clauses 2 and 3 -/

theorem hasLawOn_stage0 (s : Side) (x : ℝ) :
    HasLawOn (Measure.dirac (stage0 s x)) Stage.path (Measure.dirac axisCurve) := by
  have hae : Stage.path =ᵐ[Measure.dirac (stage0 s x)] fun _ => axisCurve :=
    ae_dirac_stage (measurableSet_singleton_stage0 s x) (p := fun a => a.path = axisCurve)
      (stage0_path s x)
  refine ⟨⟨fun _ => axisCurve, measurable_const, hae⟩, ?_⟩
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- **Clause 3 of node 1.2** (`geodesic` read as `Measure.dirac axisCurve`). -/
theorem clause3 (s : Side) : ∀ x : ℝ, 0 ≤ x → ∃ ν, IsStageLaw 0 (.one s (s.sign*x) 0) ν ∧
    HasLawOn ν Stage.path (Measure.dirac axisCurve) ∧ (∀ᵐ a ∂ν, ∀ t, a.W t = 0) :=
  fun x hx => ⟨_, (isStageLaw_stage0 s hx).1, hasLawOn_stage0 s x,
    ae_dirac_stage (measurableSet_singleton_stage0 s x) (p := fun a : Stage => ∀ t, a.W t = 0)
      fun _ => rfl⟩

/-- **Clause 2 of node 1.2**: `OneForceConclusion s (fun _ => geodesic) 0 0`, unfolded
(`geodesic` read as `Measure.dirac axisCurve`, `QuadraticVariation` as `QVBody`). -/
theorem clause2 (s : Side) :
    0 ≤ (0 : ℝ) ∧ -2 < (0 : ℝ) ∧ ∀ x : ℝ, 0 ≤ x →
      ∃ ν, IsStageLaw 0 (.one s (s.sign*x) 0) ν ∧
        HasLawOn ν Stage.path (Measure.dirac axisCurve) ∧ QVBody ν 0 ∧
        (∀ᵐ a ∂ν, a.life = ⊤ ∧ a.toDrive.transports (.one s (s.sign*x) 0)) ∧
        ((0 : ℝ) = 0 → Deterministic (Measure.dirac axisCurve) ∧
          ∀ᵐ a ∂ν, ∀ t : ℝ≥0, (a.V s 0 t - a.W t)^2 = x^2 + 2*(0+2)*(t : ℝ)) := by
  refine ⟨le_rfl, by norm_num, fun x hx => ⟨_, (isStageLaw_stage0 s hx).1,
    hasLawOn_stage0 s x, ?_, ?_, fun _ => ⟨⟨axisCurve, rfl⟩, ?_⟩⟩⟩
  · exact qv_zero_of_W_zero (ae_dirac_stage (measurableSet_singleton_stage0 s x)
      (p := fun a : Stage => ∀ t, a.W t = 0) fun _ => rfl)
  · exact ae_dirac_stage (measurableSet_singleton_stage0 s x)
      (p := fun a : Stage => a.life = ⊤ ∧ a.toDrive.transports (.one s (s.sign*x) 0))
      ⟨rfl, (isStageLaw_stage0 s hx).2⟩
  · refine ae_dirac_stage (measurableSet_singleton_stage0 s x)
      (p := fun a : Stage => ∀ t : ℝ≥0, (a.V s 0 t - a.W t)^2 = x^2 + 2*(0+2)*(t : ℝ))
      fun t => ?_
    show ((if s = s ∧ (0 : ℕ) = 0 then s.sign * Real.sqrt (x ^ 2 + 4 * (t : ℝ)) else 0) - 0) ^ 2
      = _
    rw [if_pos ⟨rfl, rfl⟩, sub_zero, mul_pow, Real.sq_sqrt (by positivity)]
    have hs : s.sign ^ 2 = 1 := by cases s <;> norm_num [Side.sign]
    rw [hs]
    ring

end IGBlueprint.Lib.N1_2
