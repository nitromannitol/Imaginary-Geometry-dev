import IGBlueprint.Lib.N24_1FinGau
import IGBlueprint.Lib.N28_3OpeningPairing
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.BankTest
import IGBlueprint.S24WindowData

/-!
# Node 24.1: the anchored representative

The chart pullback `k0` of a field on the punctured disk; the chart quotient of a reduced field is
the class of `k0` (`quotient_reduce`); the anchored representative is the shift of `k0` by the
period which the bank reading selects, a Borel function of the reduced field (`measurable_anchored`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The opening chart data used by the reductions. -/
structure ChartOK (o : Opening) (p : Seed) : Prop where
  valid : o.valid
  diff : DifferentiableOn ℂ o.f (points (hCap (2 * o.R)))
  inj : InjOn o.f (points (hCap (2 * o.R)))
  maps : MapsTo o.f (points (hCap (2 * o.R))) (points punctured)
  corr : ContinuousOn (o.correction p.q p.b) (points (hCap (2 * o.R)))

theorem chartOK_of {o : Opening} (p : Seed) (hv : o.valid) {w v ρ : ℝ}
    (ha : o.a = CircleWord.reciprocal w v ρ) : ChartOK o p := by
  obtain ⟨a, z, R, x⟩ := o
  change a = _ at ha
  subst ha
  have hR : 0 < R := hv.2.1
  have hz : 8 * R < z.im := hv.2.2.1
  obtain ⟨h1, h2, h3⟩ := PlaneTurn.opening_chart w v ρ z R x hR hz
  refine ⟨hv, h1, h2, h3, (PlaneTurn.continuousOn_correction w v ρ z R x hR hz p.q p.b).mono ?_⟩
  intro u hu
  have := (PlaneTurn.mem_of_points_hCap hu).2
  change ‖u‖ < 2 * R at this
  rw [mem_ball, dist_zero_right]
  linarith

theorem punctured_le : punctured ≤ dWin := fun z hz => by
  have h : z ∈ interior (D \ {0}) := hz
  exact interior_mono sdiff_subset h

variable {o : Opening} {p : Seed}

/-- The chart pullback. -/
def k0 (o : Opening) (p : Seed) (K : Fld punctured) : Fld (hCap (2 * o.R)) :=
  pullAdd (hCap (2 * o.R)) o.f (o.correction p.q p.b) K

theorem measurable_k0 (hc : ChartOK o p) : Measurable (k0 o p) := by
  obtain ⟨P, -, hP⟩ := N21_2Fin.pullAdd_formula hc.diff hc.inj hc.maps
  refine N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun K => k0 o p K φ) = fun K : Fld punctured => K (P φ) +
      ∫ z, o.correction p.q p.b z * φ z := funext fun K => hP _ hc.corr K φ
  rw [e]
  exact (N2_3R.measurable_fld_iff.1 measurable_id _).add_const _

/-- The chart pullback reads the disk field. -/
theorem localField_k0 (hc : ChartOK o p) (h0 : o.calibration p.q p.b p.C = 0) (h : DiskField) :
    o.localField p.q p.b p.C h = k0 o p (restrictField punctured h) := by
  set V := hCap (2 * o.R)
  obtain ⟨P, hPv, -, hP⟩ := N21_2Fin.pullAdd_formula_with_testValues hc.diff hc.inj hc.maps
  have hd0 : ∀ z ∈ points V, deriv o.f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hc.diff hc.inj hz
  have hs : ∀ φ : Test V, tsupport (P φ) ⊆ o.f '' tsupport φ := fun φ => by
    have hK : IsCompact (o.f '' tsupport φ) :=
      φ.hasCompactSupport.isCompact.image_of_continuousOn (hc.diff.continuousOn.mono φ.tsupport_subset)
    refine closure_minimal (fun y hy => ?_) hK.isClosed
    have hy' : P φ y ≠ 0 := hy
    rw [hPv] at hy'
    have hyV : y ∈ o.f '' points V := by by_contra h; exact hy' (indicator_of_notMem h _)
    rw [indicator_of_mem hyV] at hy'
    obtain ⟨z, hz, rfl⟩ := hyV
    rw [hc.inj.leftInvOn_invFunOn hz] at hy'
    exact ⟨z, subset_tsupport _ (right_ne_zero_of_mul hy'), rfl⟩
  have key : PullAdd o.f (fun z => o.correction p.q p.b z - o.calibration p.q p.b p.C) h
      (k0 o p (restrictField punctured h)) := by
    intro φ
    refine ⟨asTest dWin (P φ), ?_, fun z hz => ?_, ?_⟩
    · rw [N2_3.coe_asTest (P φ) ((P φ).tsupport_subset.trans punctured_le)]
      exact (hs φ).trans (image_mono φ.tsupport_subset)
    · rw [N2_3.coe_asTest (P φ) ((P φ).tsupport_subset.trans punctured_le), hPv,
        indicator_of_mem (mem_image_of_mem o.f hz), hc.inj.leftInvOn_invFunOn hz]
      have hder : deriv (Function.invFunOn o.f (points V)) (o.f z) = (deriv o.f z)⁻¹ :=
        (SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hc.diff hc.inj
          (fun z hz => hc.inj.leftInvOn_invFunOn hz) ⟨z, hz, rfl⟩).deriv.trans
          (by rw [hc.inj.leftInvOn_invFunOn hz])
      rw [hder, norm_inv]
      have hn : ‖deriv o.f z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
      field_simp
    · unfold k0
      rw [hP _ hc.corr, N2_3R.restrictField_apply punctured_le, h0]
      simp only [sub_zero]
  exact N4_1.pullAdd_unique hd0 (Classical.epsilon_spec
    (p := PullAdd o.f (fun z => o.correction p.q p.b z - o.calibration p.q p.b p.C) h) ⟨_, key⟩) key

theorem punctured_nonempty : (points punctured).Nonempty := by
  rw [PlaneTurn.points_punctured]
  refine ⟨((1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
  · simp

/-- **The chart quotient of a reduced field.** -/
theorem quotient_reduce (hc : ChartOK o p) (hr : 0 < p.r) (K : Fld punctured) :
    o.quotient p (reduceField p.r K) = reduceField p.r (k0 o p K) := by
  show reduceField p.r (pullAdd _ o.f _ (reduceField p.r K).rep) = _
  rw [N25_2Pin.rep_reduce punctured_nonempty hr, N25_2Pin.canon]
  have h := N21_2Fin.pullAdd_shift hc.diff hc.inj hc.maps hc.corr
    ((-⌊K (unitTest punctured) / p.r⌋ : ℤ) * p.r) 0 (g' := o.correction p.q p.b)
    (fun z _ => by simp) K
  rw [h, sub_zero]
  exact (N25_2Pin.reduce_eq_iff.2 ⟨_, rfl⟩).symm

/-- The fields whose chart pullback is read at the height plus `j` periods. -/
def Rd (o : Opening) (p : Seed) (j : ℤ) : Set (Fld punctured) :=
  {K | Tendsto (fun n => k0 o p K (bankTest _ (bumpIn o.interval) n)) atTop
    (𝓝 (o.word.heights p.q o.x + j * p.r))}

theorem measurableSet_Rd (hc : ChartOK o p) (j : ℤ) : MeasurableSet (Rd o p j) :=
  measurableSet_tendsto _ fun _ => N2_3R.measurable_fld_iff.1 (measurable_k0 hc) _

theorem reads_shift_iff (hv : o.valid) {q c : ℝ} (k : Fld (hCap (2 * o.R))) :
    o.reads q (shift k c) ↔ Tendsto (fun n => k (bankTest _ (bumpIn o.interval) n)) atTop
      (𝓝 (o.word.heights q o.x - c)) := by
  have hev : ∀ᶠ n in atTop, (shift k c) (bankTest _ (bumpIn o.interval) n) =
      k (bankTest _ (bumpIn o.interval) n) + c := by
    filter_upwards [BankTest.eventually_mass_bankTest hv] with n hn
    rw [N25_2Pin.shift_apply, hn, mul_one]
  constructor
  · intro h
    have h1 := (Tendsto.congr' hev h).sub_const c
    simpa using h1
  · intro h
    refine Tendsto.congr' (hev.mono fun n hn => hn.symm) ?_
    simpa using h.add_const c

/-- The solutions of the anchoring problem. -/
theorem anchor_iff (hc : ChartOK o p) (hr : 0 < p.r) (K : Fld punctured) (k : Fld (hCap (2 * o.R))) :
    (reduceField p.r k = o.quotient p (reduceField p.r K) ∧ o.reads p.q k) ↔
      ∃ j : ℤ, K ∈ Rd o p j ∧ k = shift (k0 o p K) ((-j : ℤ) * p.r) := by
  rw [quotient_reduce hc hr]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨j, rfl⟩ := N25_2Pin.reduce_eq_iff.1 h1.symm
    refine ⟨-j, ?_, by rw [neg_neg]⟩
    have h3 := (reads_shift_iff hc.valid _).1 h2
    show Tendsto _ _ _
    convert h3 using 2
    push_cast; ring
  · rintro ⟨j, h1, rfl⟩
    refine ⟨(N25_2Pin.reduce_eq_iff.2 ⟨_, rfl⟩).symm, (reads_shift_iff hc.valid _).2 ?_⟩
    have h1' : Tendsto _ _ _ := h1
    convert h1' using 2
    push_cast; ring

theorem Rd_unique (hr : 0 < p.r) {K : Fld punctured} {i j : ℤ} (hi : K ∈ Rd o p i)
    (hj : K ∈ Rd o p j) : i = j := by
  have h := tendsto_nhds_unique (show Tendsto _ _ _ from hi) hj
  have h2 : (i : ℝ) * p.r = j * p.r := by linarith
  exact_mod_cast mul_right_cancel₀ hr.ne' h2

theorem existsUnique_anchor (hc : ChartOK o p) (hr : 0 < p.r) {K : Fld punctured} {j : ℤ}
    (hj : K ∈ Rd o p j) :
    ∃! k, reduceField p.r k = o.quotient p (reduceField p.r K) ∧ o.reads p.q k :=
  ⟨_, (anchor_iff hc hr K _).2 ⟨j, hj, rfl⟩, fun k hk => by
    obtain ⟨i, hi, rfl⟩ := (anchor_iff hc hr K k).1 hk
    rw [Rd_unique hr hi hj]⟩

theorem anchored_of_mem (hc : ChartOK o p) (hr : 0 < p.r) {K : Fld punctured} {j : ℤ}
    (hj : K ∈ Rd o p j) :
    o.anchored p (reduceField p.r K) = shift (k0 o p K) ((-j : ℤ) * p.r) :=
  (existsUnique_anchor hc hr hj).unique (Classical.epsilon_spec
    (p := fun k => reduceField p.r k = o.quotient p (reduceField p.r K) ∧ o.reads p.q k)
    (existsUnique_anchor hc hr hj).exists) ((anchor_iff hc hr K _).2 ⟨j, hj, rfl⟩)

theorem anchored_of_notMem (hc : ChartOK o p) (hr : 0 < p.r) {K : Fld punctured}
    (hK : ∀ j, K ∉ Rd o p j) :
    o.anchored p (reduceField p.r K) =
      Classical.epsilon fun _ : Fld (hCap (2 * o.R)) => False := by
  unfold Opening.anchored
  congr 1
  funext k
  refine propext ⟨fun h => ?_, False.elim⟩
  obtain ⟨j, hj, -⟩ := (anchor_iff hc hr K k).1 h
  exact hK j hj

/-- **The anchored representative is a Borel function of the reduced field.** -/
theorem measurable_anchored (hc : ChartOK o p) (hr : 0 < p.r) : Measurable (o.anchored p) := by
  intro S hS
  show MeasurableSet (reduceField p.r ⁻¹' (o.anchored p ⁻¹' S))
  set c0 := Classical.epsilon fun _ : Fld (hCap (2 * o.R)) => False with hc0
  have hsh : ∀ c : ℝ, Measurable fun k : Fld (hCap (2 * o.R)) => shift k c := fun c =>
    N25_2.measurable_add_fld _
  have e : reduceField p.r ⁻¹' (o.anchored p ⁻¹' S) =
      (⋃ j : ℤ, Rd o p j ∩ {K | shift (k0 o p K) ((-j : ℤ) * p.r) ∈ S}) ∪
        ((⋃ j : ℤ, Rd o p j)ᶜ ∩ {_K | c0 ∈ S}) := by
    ext K
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
      not_exists]
    by_cases hK : ∃ j, K ∈ Rd o p j
    · obtain ⟨j, hj⟩ := hK
      rw [anchored_of_mem hc hr hj]
      constructor
      · intro h; exact Or.inl ⟨j, hj, h⟩
      · rintro (⟨i, hi, h⟩ | ⟨h, -⟩)
        · rwa [Rd_unique hr hj hi]
        · exact absurd hj (h j)
    · push_neg at hK
      rw [anchored_of_notMem hc hr hK]
      constructor
      · intro h; exact Or.inr ⟨hK, h⟩
      · rintro (⟨i, hi, -⟩ | ⟨-, h⟩)
        · exact absurd hi (hK i)
        · exact h
  rw [e]
  exact (MeasurableSet.iUnion fun j => (measurableSet_Rd hc j).inter
    (((hsh _).comp (measurable_k0 hc)) hS)).union
    ((MeasurableSet.iUnion fun j => measurableSet_Rd hc j).compl.inter (MeasurableSet.const _))

end IGBlueprint.Lib.N24_1Fin
