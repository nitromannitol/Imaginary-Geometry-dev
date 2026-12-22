import IGBlueprint.Lib.N27_3K8Loc
import IGBlueprint.Lib.N27_5FinLRKer
import IGBlueprint.Lib.N28_2FinMove

/-!
# Node 27.1, piece Q4: the kernel of the exit ray with its turn

`turnOf r O g`: the integer of a field `g` on `O` (its unit test, in units of the period). `base hp V O`: the
plane ray stopped at the exit from `V`, with the turn which belongs to the canonical lift of the plane field on
`O`. `rayKer hp V O g`: the conditional law of `base` given the field modulo the period, turned by the integer
of `g`. `proper_given`: this is the conditional law of the exit ray in every proper window, given the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N27_1Q4

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N27_3K8
open IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin LQGMetric
open N21_2Fin (GivenL)

variable {p : Seed} {U V O : Window} {m : ℂ → ℝ}

/-! ### The integer of a field -/

/-- The integer of a field, read by the unit test. -/
def turnOf (r : ℝ) (O : Window) (g : Fld O) : ℤ := ⌊g (unitTest O) / r⌋

theorem measurable_turnOf (r : ℝ) (O : Window) : Measurable (turnOf r O) :=
  Int.measurable_floor.comp ((measurable_distOn_apply _).div_const _)

theorem turnOf_shift {r : ℝ} (hr : 0 < r) (hO : (points O).Nonempty) (g : Fld O) (l : ℤ) :
    turnOf r O (shift g (l * r)) = turnOf r O g + l := by
  unfold turnOf
  rw [N25_2Pin.shift_apply, N25_2Pin.mass_unitTest hO, mul_one, add_div, mul_div_cancel_right₀ _ hr.ne',
    Int.floor_add_intCast]

/-- The turn of a code. -/
def turnCode (q : ℤ × RayPath) : RayPath := rayCode ((rayDecode q.2).addIndex q.1)

theorem measurable_turnCode : Measurable turnCode :=
  measurable_rayCode.comp (measurable_addIndexP.comp
    (measurable_fst.prodMk (measurable_rayDecode.comp measurable_snd)))

theorem turnCode_eq {e : PlaneRay} (he : e ∈ Good) (l : ℤ) : turnCode (l, rayCode e) = rayCode (e.addIndex l) := by
  unfold turnCode; rw [rayDecode_rayCode he]

/-! ### The base ray -/

theorem exists_base (hp : p.good) : ∃ M, StopData (entrance p) (fun _ => (0 : ℝ)) M
    fun x => 0 - turn (x.1.U 0) := by
  have := (pres hp).1
  obtain ⟨M₁, n₁, h₁⟩ := exists_stopData (pres hp) (N22_1Fin.stop_const (ν := entrance p) 0)
  obtain ⟨M₀, h₀⟩ := relift hp (pres hp) h₁ 0 (Eventually.of_forall fun _ => le_rfl) 0
  rw [min_self] at h₀
  exact ⟨M₀, h₀⟩

/-- The integer which matches the canonical lift of the plane field. -/
def ix (hp : p.good) (y : PlanePair p) : ℤ :=
  idx (exists_base hp).choose (fun x => 0 - turn (x.1.U 0)) y

theorem ix_data (hp : p.good) : StopData (entrance p) (fun _ => (0 : ℝ)) (exists_base hp).choose
    fun x => 0 - turn (x.1.U 0) := (exists_base hp).choose_spec

theorem aemeasurable_ix (hp : p.good) : AEMeasurable (ix hp) (entrance p) := by
  have := (pres hp).1
  have h1 : ∀ k, AEMeasurable (fun x => (exists_base hp).choose x (nearTest k)) (entrance p) := fun k =>
    ((mean_aesm (F := hist fun _ => (0 : ℝ)) (ix_data hp).green _).mono (fst_le _)).aemeasurable
  have h2 : AEMeasurable (fun x : PlanePair p => nIdx p.r
      (fun k => dif Prod.snd (exists_base hp).choose (nearTest k) x)) (entrance p) := by
    refine (measurable_nIdx p.r).comp_aemeasurable (aemeasurable_pi_iff.2 fun k => ?_)
    exact ((measurable_distOn_apply _).comp ((N21_2.measurable_rep (r_pos hp)).comp
      measurable_snd)).aemeasurable.sub (h1 k)
  have h3 : Measurable fun x : PlanePair p => 0 - turn (x.1.U 0) :=
    (measurable_of_countable fun n : ℤ => 0 - n).comp ((measurable_turnAt 0).comp measurable_fst)
  exact (measurable_of_countable fun y : ℤ × ℤ => y.1 + y.2).comp_aemeasurable (h2.prodMk h3.aemeasurable)

/-- The turn of the base ray. -/
def ib (hp : p.good) (O : Window) (y : PlanePair p) : ℤ :=
  ix hp y - turnOf p.r O (restrictField O y.2.rep)

/-- The code of the base ray. -/
def base (hp : p.good) (V O : Window) (y : PlanePair p) : RayPath :=
  rayCode (cutRay V (y.1.addIndex (ib hp O y)))

theorem aemeasurable_base (hp : p.good) (V O : Window) : AEMeasurable (base hp V O) (entrance p) := by
  have h1 : AEMeasurable (ib hp O) (entrance p) :=
    (measurable_of_countable fun y : ℤ × ℤ => y.1 - y.2).comp_aemeasurable
      ((aemeasurable_ix hp).prodMk ((measurable_turnOf p.r O).comp ((N25_2.measurable_restrictField le_top).comp
        ((N21_2.measurable_rep (r_pos hp)).comp measurable_snd))).aemeasurable)
  exact (measurable_rayCode.comp ((measurable_cutRay V).comp measurable_addIndexP)).comp_aemeasurable
    (h1.prodMk measurable_fst.aemeasurable)

/-- The turned base ray. -/
theorem turn_base (hp : p.good) {y : PlanePair p} (hy : y.1 ∈ Good) (l : ℤ) :
    turnCode (l, base hp V O y) = rayCode ((y.1.addIndex (ib hp O y + l)).exitRay V) := by
  have h1 := N26_1Fin.good_addIndex hy (ib hp O y)
  have h2 : (y.1.addIndex (ib hp O y)).exitRay V ∈ Good := good_absolute h1 _
  unfold base
  rw [cutRay_eq h1, turnCode_eq h2, ← N22_1Fin.exitRay_addIndex, addIndex_addIndex]

/-! ### The kernel -/

/-- The conditional law of the base ray given the plane field in `O` modulo the period. -/
def baseKer (hp : p.good) (V O : Window) : Kernel (ModField O p.r) RayPath :=
  have := (pres hp).1
  condDistrib (base hp V O) (pr O) (entrance p)

instance (hp : p.good) (V O : Window) : IsMarkovKernel (baseKer hp V O) := by
  have := (pres hp).1
  unfold baseKer; infer_instance

/-- **The kernel.** -/
def rayKer (hp : p.good) (V O : Window) : Kernel (Fld O) RayPath :=
  ((Kernel.deterministic (turnOf p.r O) (measurable_turnOf _ _)) ×ₖ
    (baseKer hp V O).comap (reduceField p.r) (measurable_reduceField p.r)).map turnCode

instance (hp : p.good) (V O : Window) : IsMarkovKernel (rayKer hp V O) := by
  unfold rayKer; exact Kernel.IsMarkovKernel.map _ measurable_turnCode

theorem rayKer_apply (hp : p.good) (V O : Window) (g : Fld O) : rayKer hp V O g =
    (baseKer hp V O (reduceField p.r g)).map fun c => turnCode (turnOf p.r O g, c) := by
  unfold rayKer
  rw [Kernel.map_apply _ measurable_turnCode, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.comap_apply, Measure.dirac_prod, Measure.map_map measurable_turnCode measurable_prodMk_left]
  rfl

/-! ### Proper windows -/

theorem setup_given {T : ℝ} {M₁ : PlanePair p → PlaneField} (S : Setup p (entrance p) m V O U T M₁) :
    GivenL S.law Prod.snd (fun y => rayCode y.1)
      ((rayKer S.hp V O).comap (restrictField O) (N25_2.measurable_restrictField (subset_closure.trans S.hOU.2))) := by
  have hp := S.hp
  have := S.prob
  have := (pres hp).1
  have hOU : O ≤ U := subset_closure.trans S.hOU.2
  have hO : (points O).Nonempty := ⟨0, S.h0⟩
  have hb := aemeasurable_base hp V O
  have h1 : Given S.Q Prod.snd (hb.mk _ ∘ Prod.fst)
      (fun h => condDistrib (hb.mk _) (pr O) (entrance p) (rd p.r O h)) :=
    N27_1Fin.paste_given hp S.hJ S.hsnd S.hU S.hOU hO hb.measurable_mk
  have h2 := N21_2Fin.givenL_of_given (K := (baseKer hp V O).comap (rd p.r O) (measurable_rd hOU)) h1
    (ae_of_all _ fun x => by
      show condDistrib _ _ _ _ = condDistrib _ _ _ _
      rw [condDistrib_congr hb.ae_eq_mk Filter.EventuallyEq.rfl])
  have hT : Measurable fun q : Fld U × RayPath => turnCode (turnOf p.r O (restrictField O q.1), q.2) :=
    measurable_turnCode.comp ((((measurable_turnOf p.r O).comp (N25_2.measurable_restrictField hOU)).comp
      measurable_fst).prodMk measurable_snd)
  have hK : ∀ f : Fld U, ((baseKer hp V O).comap (rd p.r O) (measurable_rd hOU) f).map
      (fun c => turnCode (turnOf p.r O (restrictField O f), c)) =
        (rayKer hp V O).comap (restrictField O) (N25_2.measurable_restrictField hOU) f := fun f => by
    rw [Kernel.comap_apply, Kernel.comap_apply, rayKer_apply]; rfl
  have h3 := h2.output hT (ae_of_all _ fun x => hK x.2)
  have h4 : GivenL S.Q (Prod.snd ∘ S.pairMap) ((fun y => rayCode y.1) ∘ S.pairMap)
      ((rayKer hp V O).comap (restrictField O) (N25_2.measurable_restrictField hOU)) := by
    refine h3.congr (ae_of_all _ fun x => rfl) ?_
    filter_upwards [S.pairMap_eq, S.ae_of_plane S.ae_good_plane, S.ae_of_plane hb.ae_eq_mk,
      gap_turn S (ix_data hp)] with x x1 x2 x3 ⟨l, x4, x5⟩
    show turnCode (turnOf p.r O (restrictField O x.2), hb.mk _ x.1) = rayCode (S.pairMap x).1
    rw [x1, ← x3, turn_base hp x2, x4, turnOf_shift (r_pos hp) hO]
    unfold ray
    rw [x5]
    congr 3
    show ib hp O x.1 + _ = ix hp x.1 + l
    unfold ib; omega
  exact N27_5FinLR.givenL_map S.measurable_pairMap measurable_snd (measurable_rayCode.comp measurable_fst) h4

/-- **The exit ray in a proper window, given the field.** -/
theorem proper_given (hp : p.good) (h0 : (0 : ℂ) ∈ points V) (hVc : IsConnected (points V))
    (hVO : insideCompactly V O) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → Ray} {X : Ω → Fld U}
    (hU : properData U m) (hOU : insideCompactly O U)
    (hl : HasLawOn P (fun x => (γ x, X x)) (maximal p U m)) :
    Given P X (fun x => rayCode (Ray.stop U V (γ x))) fun f => rayKer hp V O (restrictField O f) := by
  have hE := exitLaws_of h22 hp hU
  have hP : IsProbabilityMeasure P := by
    have h1 := hE.max.1
    rw [← hl.2] at h1
    exact (Measure.isProbabilityMeasure_map_iff hl.1).1 h1
  have hV : exitWindow V U := ⟨h0, hVc, hVO.1, hVO.2.trans (subset_closure.trans hOU.2)⟩
  obtain ⟨T, M₁, S⟩ := exists_setup hp hU h0 hOU hVO
  have h1 := setup_given S
  have h2 := law_stop hE hl hV
  rw [eq_exitJoint (uniqueExit p hp U m hU V hV) S.prescription, ← h2.2] at h1
  exact (h1.of_map h2.1).given

end IGBlueprint.Lib.N27_1Q4
