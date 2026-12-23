import IGBlueprint.Lib.N22_1FinPlane
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N22_1FinCons
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N26_1FinShift

/-!
# Node 22.1: the lift of the plane ray read at a fixed time

`lift k s a` is the lift of the plane ray `a` whose turn at the time `s` is `k`. Its history at a
later stop is read from the past of `a` (`read_lift`), and a stop of the lifted ray stopped at the
exit from `V` gives a stop of the plane ray (`stop_lift`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

theorem fullTurn_ne : fullTurn ≠ 0 := by unfold fullTurn; positivity

theorem turn_add (u : ℝ) (n : ℤ) : turn (u + n * fullTurn) = turn u + n := by
  rw [turn_eq_iff]
  have h1 : fracTurn (u + n * fullTurn) = fracTurn u := by
    unfold fracTurn
    congr 1
    rw [N21_2.cis_add]
    have : cis (n * fullTurn) = 1 := (N21_1.cis_eq_one_iff _).2 ⟨n, by unfold fullTurn; ring⟩
    rw [this, mul_one]
  rw [h1]
  have := turn_spec u
  push_cast; linarith

/-- the lift of `a` whose turn at the time `s` is `k` -/
def lift (k : ℤ) (s : ℝ) (a : PlaneRay) : PlaneRay := a.addIndex (k - turn (a.U s))

theorem addIndex_absolute (a : PlaneRay) (n : ℤ) (t : ℝ) :
    (a.addIndex n).absolute t = (a.absolute t).addIndex n := rfl

theorem addIndex_eq_lift {k : ℤ} {s : ℝ} {a : PlaneRay} {n : ℤ} (h : turn ((a.addIndex n).U s) = k) :
    a.addIndex n = lift k s a := by
  have h1 : turn (a.U s) + n = k := by rw [← h]; exact (turn_add _ _).symm
  unfold lift
  congr 1
  omega

theorem measurable_addIndexP : Measurable fun y : ℤ × PlaneRay => y.2.addIndex y.1 :=
  measurable_from_prod_countable_right fun n => N26_1Fin.measurable_addIndex n

theorem measurable_turnAt (s : ℝ) : Measurable fun a : PlaneRay => turn (a.U s) :=
  measurable_turn.comp (measurable_rayU s)

theorem measurable_lift (k : ℤ) (s : ℝ) : Measurable (lift k s) :=
  measurable_addIndexP.comp (((measurable_of_countable fun n : ℤ => k - n).comp
    (measurable_turnAt s)).prodMk measurable_id)

theorem good_lift {a : PlaneRay} (h : a ∈ Good) (k : ℤ) (s : ℝ) : lift k s a ∈ Good :=
  N26_1Fin.good_addIndex h _

/-- **Two rays with the same past have the same lift up to that time.** -/
theorem lift_absolute_eq {a a' : PlaneRay} (ha : a ∈ Good) (ha' : a' ∈ Good) {s t : ℝ}
    (hs : s ≤ t) (h : a.past t = a'.past t) (k : ℤ) :
    (lift k s a).absolute t = (lift k s a').absolute t := by
  have h1 : ∀ v, cis (a.U (min v t)) = cis (a'.U (min v t)) := fun v => congrArg (·.1) (congrFun h v)
  have h2 : ∀ v, a.X (min v t) = a'.X (min v t) := fun v => congrArg (·.2.1) (congrFun h v)
  have h3 : ∀ v, a.η (min v t) = a'.η (min v t) := fun v => congrArg (·.2.2) (congrFun h v)
  let D : ℝ → ℝ := fun v => (a'.U (min v t) - a.U (min v t)) / fullTurn
  have hDc : Continuous D := by
    have hm : Continuous fun v : ℝ => min v t := continuous_id.min continuous_const
    exact ((ha'.1.comp hm).sub (ha.1.comp hm)).div_const _
  have hD : ∀ v, ∃ n : ℤ, D v = n := fun v => by
    have h4 : cis (a'.U (min v t) - a.U (min v t)) = 1 := by
      have h5 := N21_2.cis_add (a'.U (min v t) - a.U (min v t)) (a.U (min v t))
      rw [sub_add_cancel, ← h1 v] at h5
      have h6 : cis (a.U (min v t)) ≠ 0 := by
        intro h0; have := norm_cis1 (a.U (min v t)); rw [h0, norm_zero] at this; norm_num at this
      exact mul_right_cancel₀ h6 (by rw [one_mul]; exact h5.symm)
    obtain ⟨n, hn⟩ := (N21_1.cis_eq_one_iff _).1 h4
    refine ⟨n, ?_⟩
    show _ / _ = _
    rw [div_eq_iff fullTurn_ne, hn]; unfold fullTurn; ring
  have hconst : ∀ v, D v = D s := by
    have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
      ⟨(Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph).discreteTopology⟩
    intro v
    exact isPreconnected_univ.constant_of_mapsTo hdisc
      hDc.continuousOn (fun w _ => by obtain ⟨n, hn⟩ := hD w; exact ⟨n, hn.symm⟩) (mem_univ v)
      (mem_univ s)
  obtain ⟨n, hn⟩ := hD s
  have hU : ∀ v, a'.U (min v t) = a.U (min v t) + n * fullTurn := fun v => by
    have h4 : (a'.U (min v t) - a.U (min v t)) / fullTurn = n := (hconst v).trans hn
    rw [div_eq_iff fullTurn_ne] at h4; linarith
  have ht : turn (a'.U s) = turn (a.U s) + n := by
    have := hU s
    rw [min_eq_left hs] at this
    rw [this, turn_add]
  unfold lift
  rw [addIndex_absolute, addIndex_absolute, ht]
  unfold PlaneRay.addIndex PlaneRay.absolute
  simp only [PlaneRay.mk.injEq]
  refine ⟨funext fun v => ?_, funext fun v => ?_, funext fun v => ?_⟩
  · show a.U (min t v) + _ = a'.U (min t v) + _
    rw [min_comm, hU v]; push_cast; ring
  · show a.X (min t v) = a'.X (min t v)
    rw [min_comm]; exact h2 v
  · show a.η (min t v) = a'.η (min t v)
    rw [min_comm]; exact h3 v

theorem continuous_past {a : PlaneRay} (h : a ∈ Good) (t : ℝ) : Continuous (a.past t) := by
  have := h.1; have := h.2.1; have := h.2.2; have := continuous_cis'
  unfold PlaneRay.past
  fun_prop

section Read

variable {P : Measure PlaneRay} [IsFiniteMeasure P] (hP : ∀ᵐ a ∂P, a ∈ Good)
include hP

theorem aemeasurable_past_at {σ : PlaneRay → ℝ} (hσ : AEMeasurable σ P) (v : ℝ) :
    AEMeasurable (fun a : PlaneRay => a.past (σ a) v) P := by
  have h1 := aemeasurable_absolute hP hσ
  have h2 : Measurable fun e : PlaneRay => (cis (e.U v), e.X v, e.η v) :=
    (continuous_cis'.measurable.comp (measurable_rayU v)).prodMk
      ((measurable_rayX v).prodMk (measurable_rayη v))
  refine (h2.comp_aemeasurable h1).congr (Eventually.of_forall fun a => ?_)
  show (cis (a.U (min (σ a) v)), a.X (min (σ a) v), a.η (min (σ a) v)) = _
  rw [min_comm]; rfl

/-- **The history of the lift at a stop is read from the past of the plane ray.** -/
theorem read_lift {σ : PlaneRay → ℝ} (hσ : AEMeasurable σ P) (s : ℝ)
    (k : ℤ) : ∃ g : ℝ × (ℝ → ℂ × ℝ × ℂ) → PlaneRay, Measurable g ∧
      ∀ᵐ a ∂P, (lift k (min s (σ a)) a).absolute (σ a) = g (σ a, a.past (σ a)) := by
  have : Nonempty PlaneRay := ⟨default⟩
  have h0 : StandardBorelSpace (ℚ → ℂ × ℝ × ℂ) := inferInstance
  have h0' : StandardBorelSpace (ℝ × (ℚ → ℂ × ℝ × ℂ)) := StandardBorelSpace.prod
  have hF : AEMeasurable (fun a : PlaneRay => (σ a, fun q : ℚ => a.past (σ a) q)) P :=
    hσ.prodMk (aemeasurable_pi_iff.2 fun q => aemeasurable_past_at hP hσ q)
  have hG : AEMeasurable (fun a : PlaneRay => (lift k (min s (σ a)) a).absolute (σ a)) P := by
    have h1 := (measurable_of_countable fun n : ℤ => k - n).comp_aemeasurable
      (measurable_turn.comp_aemeasurable
        (aemeasurable_U_at hP (hτ := (aemeasurable_const (b := s)).min hσ)))
    exact measurable_addIndexP.comp_aemeasurable (h1.prodMk (aemeasurable_absolute hP hσ))
  obtain ⟨g, hg, hgG⟩ := N26_1Fin.inj_factor (stdAe_ray hP) hF hG measurable_rayCode
    measurable_rayDecode (hP.mono fun a ha => rayDecode_rayCode (good_absolute (good_lift ha k _) _))
    (E := Good) hP (by
      rintro a ha a' ha' he
      have h1 : σ a = σ a' := congrArg Prod.fst he
      have h2 : (fun q : ℚ => a.past (σ a) q) = fun q : ℚ => a'.past (σ a') q :=
        congrArg Prod.snd he
      show (lift k (min s (σ a)) a).absolute (σ a) = (lift k (min s (σ a')) a').absolute (σ a')
      rw [← h1] at h2 ⊢
      refine lift_absolute_eq ha ha' (min_le_right _ _) ?_ k
      exact (Rat.denseRange_cast (𝕜 := ℝ)).equalizer (continuous_past ha _) (continuous_past ha' _) h2)
  refine ⟨fun y => g (y.1, fun q : ℚ => y.2 q), hg.comp (measurable_fst.prodMk
    (measurable_pi_iff.2 fun q => (measurable_pi_apply (q : ℝ)).comp measurable_snd)), hgG⟩

end Read

/-! ### Stops -/

/-- the stop of the plane ray made from a stop of the lifted ray stopped at the exit from `V` -/
def pull (V : Window) (k : ℤ) (s : ℝ) (τ : PlaneRay → ℝ) (a : PlaneRay) : ℝ :=
  min (a.exitTime V) (max s (τ ((lift k s a).exitRay V)))

theorem exitTime_addIndex (a : PlaneRay) (n : ℤ) (V : Window) :
    (a.addIndex n).exitTime V = a.exitTime V := rfl

/-- the good rays which leave the window -/
def Out (V : Window) : Set PlaneRay := {e | e ∈ Good ∧ ∃ s, e.η s ∉ points V}

theorem measurableSet_out (V : Window) : MeasurableSet (Out V) := by
  have hK : IsClosed (points V)ᶜ := V.isOpen.isClosed_compl
  have he : Out V = ⋃ n : ℕ, Good ∩ hits (points V)ᶜ (-n) n := by
    ext e
    have := nonempty_iff (K := (points V)ᶜ) (e := e)
    simp only [mem_iUnion] at this ⊢
    exact ⟨fun ⟨h1, h2⟩ => (this.1 h2).imp fun n hn => ⟨h1, hn⟩,
      fun ⟨n, h1, h2⟩ => ⟨h1, this.2 ⟨n, h2⟩⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_good_hits hK _ _

section Stop

variable {V : Window} {P J₁ : Measure PlaneRay} [IsFiniteMeasure P]
  (hP : ∀ᵐ a ∂P, a ∈ Good ∧ Leaves V a)
  (hq : ∀ R : PlaneRay → Prop, (∀ᵐ e ∂J₁, R e) → ∀ᵐ a ∂P, ∀ j : ℤ, R ((a.addIndex j).exitRay V))
include hP hq

theorem stop_lift {τ : PlaneRay → ℝ} (hτ : RecordStop J₁ PlaneRay.absolute τ) (k : ℤ) (s : ℝ) :
    RecordStop P PlaneRay.past (pull V k s τ) := by
  have hG : ∀ᵐ a ∂P, a ∈ Good := hP.mono fun _ h => h.1
  have hq' : ∀ R : PlaneRay → Prop, (∀ᵐ e ∂J₁, R e) → ∀ᵐ a ∂P, R ((lift k s a).exitRay V) :=
    fun R hR => (hq R hR).mono fun a ha => ha _
  have hLm : Measurable fun a : PlaneRay => onGood (fun e => e.exitRay V) (lift k s a) :=
    (measurable_onGood (measurable_exitRay V)).comp (measurable_lift k s)
  refine ⟨?_, fun t => ?_⟩
  · refine (aemeasurable_exitTime hG V).min (aemeasurable_const.max ?_)
    refine (hτ.1.measurable_mk.comp hLm).aemeasurable.congr ?_
    filter_upwards [hq' _ hτ.1.ae_eq_mk, hG] with a h1 h2
    show hτ.1.mk τ (onGood _ _) = _
    rw [onGood_eq (good_lift h2 k s)]; exact h1.symm
  · obtain ⟨C, hC, h⟩ := known_iff.1 (hτ.2 t)
    obtain ⟨g, hg, hgL⟩ := read_lift hG (σ := fun _ => t) aemeasurable_const s k
    refine known_iff.2 ⟨(fun w : ℝ → ℂ × ℝ × ℂ => g (t, w)) ⁻¹' (Out V ∪ {_e | s ≤ t} ∩ C),
      (hg.comp measurable_prodMk_left) ((measurableSet_out V).union
        ((MeasurableSet.const _).inter hC)), ?_⟩
    filter_upwards [hP, hq' _ h, hgL] with a h1 h2 h3
    show pull V k s τ a ≤ t ↔ g (t, a.past t) ∈ Out V ∪ {_e | s ≤ t} ∩ C
    rw [← h3]
    have hgood := good_absolute (good_lift h1.1 k (min s t)) t
    have hx : (lift k (min s t) a).absolute t ∈ Out V ↔ a.exitTime V ≤ t := by
      constructor
      · rintro ⟨-, u, hu⟩
        by_contra hlt
        exact hu (h1.2.2 _ ((min_le_left t u).trans_lt (not_le.1 hlt)))
      · intro hle
        refine ⟨hgood, a.exitTime V, ?_⟩
        show a.η (min t (a.exitTime V)) ∉ _
        rw [min_eq_right hle]; exact h1.2.1
    rw [mem_union, hx, mem_inter_iff]
    unfold pull
    rw [min_le_iff, max_le_iff]
    by_cases hle : a.exitTime V ≤ t
    · simp only [hle, true_or]
    · simp only [hle, false_or]
      refine and_congr_right fun hst => ?_
      have h4 : τ ((lift k s a).exitRay V) ≤ t ↔ ((lift k s a).exitRay V).absolute t ∈ C := h2
      rw [h4]
      have : ((lift k s a).exitRay V).absolute t = (lift k (min s t) a).absolute t := by
        unfold PlaneRay.exitRay
        rw [absolute_absolute_min, min_eq_left hst]
        congr 1
        exact min_eq_left (not_le.1 hle).le
      rw [this]

end Stop

end IGBlueprint.Lib.N22_1Fin
