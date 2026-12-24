import IGBlueprint.Lib.PrintedP4UnionFree
import IGBlueprint.Lib.PrintedP4UnionMany
import IGBlueprint.Lib.PrintedP4UnionCont

/-!
# The interior line at its free tip, among several flow lines

The general form of `union_free_tip_germ`, on the records of `union_law_many`. The stop `j` is the
last stop of the interior line `i`. If the tip there is off the traces drawn by all the other lines,
the line leaves it as the flow line of the field read in the cap charts at the tip, inside the
complement of all stopped traces.

Two inputs are named: for each line, that the line before its entrance into an open set is read from
the field away from the set (`hline` for the boundary lines, `hray` for the interior lines). What is
proved here is the induction over the stops: on the event that the traces of the other lines miss a
disk, the records of the earlier stops are read from the field off a smaller disk and the past of
the line `i`.

The times of one interior line are increasing in the number of the stop (`hmono`): without this an
earlier record may show the line beyond the tip.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real
open InteractingSLE InteractingSLE.Restart InteractingSLE.Sec6 IGBlueprint.Lib
open LQGMetric (DistOn TestOn)

namespace IGBlueprint.PrintedIV

open LineLocal (exists_factor aeSigma)

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-- The closed traces drawn by the stops of all lines other than the interior line `i`. -/
def otherSeen (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (i : Fin q) (ω : Ω) : Set ℂ :=
  ⋃ (l : Fin N) (_ : ξ l ≠ .inr i), stopTrace η z γ k θ ξ σ ρ l ω

/-- **The read of a boundary line**: before its entrance into an open set of the half plane, the
line is a measurable function of the field away from the set. -/
def LineReads (P : Measure Ω) (b : Steps) (h : Ω → HField) (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞) :
    Prop :=
  ∀ (u₀ : ℂ → ℝ), InteractingSLE.IsBoundedHarmonicExtension b.value b.changes u₀ →
      ∀ (U : TopologicalSpace.Opens ℂ), (U : Set ℂ) ⊆ QuantumZipper.H →
      ∀ (G : HField → HField), Measurable G →
      InteractingSLE.GFF.IsMarkovDecomposition U InteractingSLE.upperHalfPlaneOpens
        (InteractingSLE.WholeField.centredField h u₀)
        (fun ω => G (InteractingSLE.WholeField.centredField h u₀ ω)) P →
      ∃ (T : HField → ℝ≥0∞) (R : HField × ℝ≥0∞ → ℝ≥0∞ × (ℚ≥0 → ℂ)), Measurable T ∧ Measurable R ∧
        ∀ᵐ ω ∂P,
          T (InteractingSLE.LocalSets.markovCompl G (InteractingSLE.WholeField.centredField h u₀ ω)) =
            firstEntrance U (fun q : ℚ≥0 => η ω (min ((q : ℝ≥0) : ℝ≥0∞) (ζ ω)).toNNReal) ∧
          ∀ s : ℝ≥0∞,
            s ≤ T (InteractingSLE.LocalSets.markovCompl G (InteractingSLE.WholeField.centredField h u₀ ω)) →
            R (InteractingSLE.LocalSets.markovCompl G (InteractingSLE.WholeField.centredField h u₀ ω), s) =
              linePast η ζ s ω

/-- **The read of an interior line**: up to its hit of the closure of an open set away from the
start, the line is a measurable function of the field away from the set. -/
def RayReads (P : Measure Ω) (h : Ω → HField) (z : ℂ) (γ : Ω → Ray) : Prop :=
  ∀ (u₀ : ℂ → ℝ) (W : TopologicalSpace.Opens ℂ), z ∉ closure (W : Set ℂ) →
      ∀ (G : HField → HField),
      InteractingSLE.GFF.IsMarkovDecomposition W InteractingSLE.upperHalfPlaneOpens
        (InteractingSLE.WholeField.centredField h u₀)
        (fun ω => G (InteractingSLE.WholeField.centredField h u₀ ω)) P →
      ∃ (T : HField → EReal) (L : HField → ℝ → ℂ), Measurable T ∧ Measurable (Function.uncurry L) ∧
        ∀ᵐ ω ∂P,
          (∀ t : ℝ, (t : EReal) < T (InteractingSLE.LocalSets.markovCompl G
                (InteractingSLE.WholeField.centredField h u₀ ω)) →
              Ray.live (around hWin z) (γ ω) t ∧
              Ray.logPath (around hWin z) (γ ω) t = L (InteractingSLE.LocalSets.markovCompl G
                (InteractingSLE.WholeField.centredField h u₀ ω)) t) ∧
          (∀ t : ℝ, T (InteractingSLE.LocalSets.markovCompl G
                (InteractingSLE.WholeField.centredField h u₀ ω)) ≤ t →
              Ray.live (around hWin z) (γ ω) t →
              ∃ τ : ℝ, (τ : EReal) = T (InteractingSLE.LocalSets.markovCompl G
                  (InteractingSLE.WholeField.centredField h u₀ ω)) ∧
                Ray.live (around hWin z) (γ ω) τ ∧
                Complex.exp (Ray.logPath (around hWin z) (γ ω) τ) + z ∈ closure (W : Set ℂ))

namespace UnionFreeMany

/-! ### Reading from the field off a disk -/

/-- A function of the part of the field away from the disk of radius `s` is a function of the field
off the closed disk of any smaller radius. -/
theorem far_of_markov (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (u₀ : ℂ → ℝ) (hu₀ : InteractingSLE.IsBoundedHarmonicExtension b.value b.changes u₀)
    (c : ℂ) (t s : ℝ) (ht : 0 < t) (hts : t < s) (hs : s < c.im)
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) = Metric.ball c s)
    (G : HField → HField)
    (hd : InteractingSLE.GFF.IsMarkovDecomposition U InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField h u₀)
      (fun ω => G (InteractingSLE.WholeField.centredField h u₀ ω)) P)
    {T : Type} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (f : HField → T) (hf : Measurable f) :
    ∃ F : Fld (win (points hWin \ Metric.closedBall c t)) → T, Measurable F ∧
      ∀ᵐ ω ∂P, f (InteractingSLE.LocalSets.markovCompl G (InteractingSLE.WholeField.centredField h u₀ ω))
        = F (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω)) := by
  have hOp : IsOpen (points hWin \ Metric.closedBall c t) :=
    hWin.isOpen.sdiff Metric.isClosed_closedBall
  set O : Window := win (points hWin \ Metric.closedBall c t) with hOdef
  have hOpts : points O = points hWin \ Metric.closedBall c t :=
    IGBlueprint.Lib.N30_4FinCur.points_win hOp
  have hOH : O ≤ hWin := by
    show points O ⊆ points hWin
    rw [hOpts]; exact sdiff_subset
  set h₀ : Ω → HField := InteractingSLE.WholeField.centredField h u₀ with hh₀
  have hz : LQGMetric.IsZeroBoundaryGFF hWin h₀ P :=
    InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀
  have hh₀m : Measurable h₀ := hz.measurable
  have hUH : (U : Set ℂ) ⊆ QuantumZipper.H := by
    intro z hz'
    rw [hU] at hz'
    have h1 : ‖z - c‖ < s := by simpa [dist_eq_norm] using hz'
    have h2 := (Complex.abs_im_le_norm (z - c)).trans_lt h1
    rw [Complex.sub_im, abs_lt] at h2
    show 0 < z.im
    linarith
  set Y : Ω → Fld O := fun ω => restrictField O (h ω)
  have hYm : Measurable Y := (N2_3R.measurable_restrictField hOH).comp hh.1
  set χ : ContDiffBump c := ⟨(2 * t + s) / 3, (t + 2 * s) / 3, by linarith, by linarith⟩ with hχ
  have hχW : tsupport (χ : ℂ → ℝ) ⊆ U := by
    rw [χ.tsupport_eq, hU]
    exact Metric.closedBall_subset_ball (show (t + 2 * s) / 3 < s by linarith)
  have hχO : tsupport (fun z => 1 - χ z) ∩ QuantumZipper.H ⊆ points O := by
    rintro z ⟨h1, h2⟩
    rw [hOpts]
    refine ⟨h2, fun h3 => ?_⟩
    have h4 : tsupport (fun z => 1 - χ z) ⊆ (Metric.ball c ((2 * t + s) / 3))ᶜ := by
      refine closure_minimal (fun w hw hw' => hw ?_) Metric.isOpen_ball.isClosed_compl
      show 1 - χ w = 0
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw'), sub_self]
    exact h4 h1 (Metric.closedBall_subset_ball (show t < (2 * t + s) / 3 by linarith) h3)
  have hsig : InteractingSLE.LocalSets.fieldSigmaOn h₀ (points O) ≤ aeSigma (observed Y) P := by
    refine iSup₂_le fun ψ hψ => ?_
    have hm : Measurable[observed Y] fun ω => h₀ ω ψ := by
      let ψ' : Test O := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩
      have e : (fun ω => h₀ ω ψ) = fun ω => Y ω ψ' - ∫ z, u₀ z * ψ z := by
        funext ω
        rw [hh₀, InteractingSLE.WholeField.centredField_apply h hu₀.1]
        congr 1
        rw [show Y ω ψ' = h ω (asTest hWin ψ') from N2_3R.restrictField_apply hOH _ _,
          N2_3R.asTest_eq hOH]
        congr 1
        ext z
        simp [N2_3R.incl, TestFunction.monoCLM_apply, hOH, ψ']
        rfl
      rw [e]
      exact (((LQGMetric.measurable_distOn_apply ψ').comp (comap_measurable Y))).sub_const _
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨_, hm hB, ae_of_all _ fun _ => Iff.rfl⟩
  set M : Ω → HField := fun ω => InteractingSLE.LocalSets.markovCompl G (h₀ ω) with hM
  have hcompl : MeasurableSpace.comap M inferInstance ≤ aeSigma (observed Y) P := by
    refine Measurable.comap_le ?_
    refine (@LQGMetric.measurable_distOn_iff _ Ω (aeSigma (observed Y) P) _).2 fun Φ => ?_
    obtain ⟨Z, hZ, hZe⟩ := InteractingSLE.LocalSets.exists_measurable_markovCompl_germ (W := U)
      (O := points O) hz hUH hd χ.contDiff (fun z => ⟨χ.nonneg, χ.le_one⟩) χ.hasCompactSupport
      hχW hχO Φ
    intro B hB
    obtain ⟨A, hA, hAe⟩ := hsig _ (hZ hB)
    refine ⟨A, hA, ?_⟩
    filter_upwards [hZe, hAe] with ω h1 h2
    rw [← h2]
    show _ ∈ B ↔ Z ω ∈ B
    rw [← h1]
  exact exists_factor (f := fun ω => f (M ω)) fun B hB => hcompl _ ⟨_, hf hB, rfl⟩

/-! ### Dyadic approximations on the ray's clock -/

def below (x : ℝ) (n : ℕ) : ℚ := (⌊x * 2 ^ n⌋ : ℚ) / 2 ^ n

def above (x : ℝ) (n : ℕ) : ℚ := (⌈x * 2 ^ n⌉ : ℚ) / 2 ^ n

lemma below_le (x : ℝ) (n : ℕ) : (below x n : ℝ) ≤ x := by
  rw [below]; push_cast
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

lemma le_above (x : ℝ) (n : ℕ) : x ≤ (above x n : ℝ) := by
  rw [above]; push_cast
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

lemma tendsto_half : Tendsto (fun n : ℕ => (1 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  simpa only [one_div, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)

lemma tendsto_below (x : ℝ) : Tendsto (fun n => (below x n : ℝ)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ => x - 1 / 2 ^ n) atTop (𝓝 x) := by
    simpa using tendsto_half.const_sub x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) (below_le x)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  show x - 1 / 2 ^ n ≤ (below x n : ℝ)
  rw [below]; push_cast
  rw [le_div_iff₀ h2, sub_mul, div_mul_cancel₀ _ h2.ne']
  exact (Int.sub_one_lt_floor _).le

lemma tendsto_above (x : ℝ) : Tendsto (fun n => (above x n : ℝ)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ => x + 1 / 2 ^ n) atTop (𝓝 x) := by
    simpa using tendsto_half.const_add x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (le_above x) (fun n => ?_)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  show (above x n : ℝ) ≤ x + 1 / 2 ^ n
  rw [above]; push_cast
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  exact (Int.ceil_lt_add_one _).le

/-- The values of a path at measurably chosen rational times of countably many kinds. -/
lemma measurable_eval {α : Type*} [MeasurableSpace α] {f : α → ℚ → ℂ} (hf : Measurable f)
    {m : α → ℤ} (hm : Measurable m) (g : ℤ → ℚ) : Measurable fun a => f a (g (m a)) := by
  have h : Measurable fun y : ℤ × (ℚ → ℂ) => y.2 (g y.1) :=
    measurable_from_prod_countable_right fun n => measurable_pi_apply (g n)
  exact h.comp (hm.prodMk hf)

/-- The past of a ray at time `r`, from its values at rational times. -/
def rayRead (T : EReal) (L : ℚ → ℂ) (r : ℝ) : ℚ → ℂ := fun v =>
  if ((min (v : ℝ) r : ℝ) : EReal) < T then
    limUnder atTop fun n => L (below (min (v : ℝ) r) n) else 0

/-- The past of a ray at time `r`, from its past at a later time. -/
def rayCut (r : ℝ) (P : ℚ → ℂ) : ℚ → ℂ := fun v =>
  if (v : ℝ) < r then P v else limUnder atTop fun n => P (above r n)

lemma measurable_rayRead {α : Type*} [MeasurableSpace α] {T : α → EReal} {L : α → ℚ → ℂ}
    {r : α → ℝ} (hT : Measurable T) (hL : Measurable L) (hr : Measurable r) :
    Measurable fun a => rayRead (T a) (L a) (r a) := by
  refine measurable_pi_iff.2 fun v => ?_
  have hmin : Measurable fun a => min (v : ℝ) (r a) := measurable_const.min hr
  refine Measurable.ite (measurableSet_lt (measurable_coe_real_ereal.comp hmin) hT) ?_
    measurable_const
  refine (StronglyMeasurable.limUnder (l := atTop) fun n =>
    Measurable.stronglyMeasurable ?_).measurable
  exact measurable_eval hL (Int.measurable_floor.comp (hmin.mul_const _))
    (fun m => (m : ℚ) / 2 ^ n)

lemma measurable_rayCut {α : Type*} [MeasurableSpace α] {r : α → ℝ} {P : α → ℚ → ℂ}
    (hr : Measurable r) (hP : Measurable P) : Measurable fun a => rayCut (r a) (P a) := by
  refine measurable_pi_iff.2 fun v => ?_
  refine Measurable.ite (measurableSet_lt measurable_const hr)
    ((measurable_pi_apply v).comp hP) ?_
  refine (StronglyMeasurable.limUnder (l := atTop) fun n =>
    Measurable.stronglyMeasurable ?_).measurable
  exact measurable_eval hP (Int.measurable_ceil.comp (hr.mul_const _))
    (fun m => (m : ℚ) / 2 ^ n)

/-! ### A ray's past at an earlier time -/

/-- The value of the past at time `t`. -/
def valAt (V : Window) (γ : Ray) (t : ℝ) : ℂ := if Ray.live V γ t then Ray.logPath V γ t else 0

lemma live_mono {V : Window} {γ : Ray} {s t : ℝ} (hst : s ≤ t) (ht : Ray.live V γ t) :
    Ray.live V γ s := by
  obtain ⟨n, hn⟩ := ht
  exact ⟨n, hst.trans hn⟩

lemma continuousAt_logPath {p : Seed} {V : Window} {γ : Ray} (S : UnionFree.Sound p V γ) {t : ℝ}
    (ht : Ray.live V γ t) : ContinuousAt (Ray.logPath V γ) t := by
  refine S.fine.walks.continuousAt_logPath ht ?_
  obtain ⟨m, hm⟩ := ht
  rw [(S.fine.walks.read hm).2]
  exact S.ne hm

/-- The past at `r` is the right limit of the past at a later time. -/
lemma rayCut_eq {p : Seed} {V : Window} {γ : Ray} (S : UnionFree.Sound p V γ) {u r : ℝ}
    (hr : r ≤ u) :
    rayCut r (fun v : ℚ => valAt V γ (min (v : ℝ) u)) = fun v : ℚ => valAt V γ (min (v : ℝ) r) := by
  funext v
  rw [rayCut]
  split_ifs with hv
  · rw [min_eq_left hv.le, min_eq_left (hv.le.trans hr)]
  rw [min_eq_right (not_lt.1 hv)]
  refine Tendsto.limUnder_eq ?_
  have ha : ∀ n, r ≤ min (above r n : ℝ) u := fun n => le_min (le_above r n) hr
  have hlim : Tendsto (fun n => min (above r n : ℝ) u) atTop (𝓝 r) := by
    have h1 : Tendsto (fun n => min (above r n : ℝ) u) atTop (𝓝 (min r u)) :=
      (tendsto_above r).min tendsto_const_nhds
    rwa [min_eq_left hr] at h1
  by_cases hl : Ray.live V γ r
  · obtain ⟨n, hn⟩ := S.fine.walks.level hl
    have hnear : ∀ᶠ t in 𝓝 r, valAt V γ t = Ray.logPath V γ t := by
      filter_upwards [Iio_mem_nhds hn] with t ht
      exact if_pos ⟨n, le_of_lt ht⟩
    have hc : ContinuousAt (valAt V γ) r :=
      (continuousAt_logPath S hl).congr (hnear.mono fun _ h => h.symm)
    exact hc.tendsto.comp hlim
  · have hd : ∀ t, r ≤ t → valAt V γ t = 0 := fun t ht => if_neg fun h => hl (live_mono ht h)
    rw [hd r le_rfl]
    exact tendsto_const_nhds.congr fun n => (hd _ (ha n)).symm

/-- The reading of a ray from far away is its past, as long as it has not reached the time `T`. -/
lemma rayRead_eq {p : Seed} {V : Window} {γ : Ray} (S : UnionFree.Sound p V γ) {T : EReal}
    {L : ℚ → ℂ} (hL : ∀ v : ℚ, ((v : ℝ) : EReal) < T → L v = Ray.logPath V γ v)
    (hlive : ∀ t : ℝ, (t : EReal) < T → Ray.live V γ t) {r : ℝ}
    (hr : ∀ t : ℝ, Ray.live V γ t → t ≤ r → (t : EReal) < T) :
    rayRead T L r = fun v : ℚ => valAt V γ (min (v : ℝ) r) := by
  funext v
  rw [rayRead]
  split_ifs with hv
  · have hl := hlive _ hv
    refine Tendsto.limUnder_eq ?_
    have e : ∀ n, L (below (min (v : ℝ) r) n) = Ray.logPath V γ (below (min (v : ℝ) r) n) :=
      fun n => hL _ ((EReal.coe_le_coe_iff.2 (below_le _ n)).trans_lt hv)
    simp only [e]
    rw [valAt, if_pos hl]
    exact (continuousAt_logPath S hl).tendsto.comp (tendsto_below _)
  · exact (if_neg fun h => hv (hr _ h (min_le_right _ _))).symm

/-! ### Stopping times read from rational times -/

/-- A time in `[0, ∞]` is the infimum of the rationals where a test succeeds, if the test is right
up to some bound above the time. -/
lemma iInf_nnrat {σ B : ℝ≥0∞} {c : ℚ≥0 → Prop}
    (hc : ∀ n : ℚ≥0, ((n : ℝ≥0) : ℝ≥0∞) ≤ B → (c n ↔ σ ≤ ((n : ℝ≥0) : ℝ≥0∞)))
    (hB : σ ≤ B) (hB' : σ < ⊤ → σ < B) :
    (⨅ n : ℚ≥0, if c n then ((n : ℝ≥0) : ℝ≥0∞) else ⊤) = σ := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (le_iInf fun n => ?_)
  · have h1 : σ < min a B := lt_min ha (hB' (ha.trans_le le_top))
    obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h1
    have e : ((r.toNNRat : ℝ≥0) : ℝ≥0∞) = (Real.toNNReal r : ℝ≥0∞) := by
      congr 1
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (by exact_mod_cast hr0)]
      conv_rhs => rw [← Rat.coe_toNNRat r hr0, Rat.cast_nnratCast]
      rfl
    have h2 : c r.toNNRat :=
      (hc _ (e ▸ (hr2.trans_le (min_le_right _ _)).le)).2 (e ▸ hr1.le)
    refine iInf_le_of_le r.toNNRat ?_
    rw [if_pos h2, e]
    exact (hr2.trans_le (min_le_left _ _)).le
  · split_ifs with h
    · rcases le_or_gt σ ((n : ℝ≥0) : ℝ≥0∞) with h' | h'
      · exact h'
      · exact (hc n (h'.le.trans hB)).1 h
    · exact le_top

/-- The same on the ray's clock. -/
lemma iInf_rat {r : ℝ} {B : EReal} {c : ℚ → Prop}
    (hc : ∀ v : ℚ, ((v : ℝ) : EReal) < B → (c v ↔ r ≤ v)) (hB : (r : EReal) < B) :
    (⨅ v : ℚ, if c v then (((v : ℝ)) : EReal) else ⊤).toReal = r := by
  have key : (⨅ v : ℚ, if c v then (((v : ℝ)) : EReal) else ⊤) = (r : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_) (le_iInf fun v => ?_)
    · obtain ⟨v, hv1, hv2⟩ := EReal.lt_iff_exists_rat_btwn.1 (lt_min ha hB)
      have h1 : c v := (hc v (hv2.trans_le (min_le_right _ _))).2 (EReal.coe_lt_coe_iff.1 hv1).le
      refine iInf_le_of_le v ?_
      rw [if_pos h1]
      exact (hv2.trans_le (min_le_left _ _)).le
    · split_ifs with h
      · rcases le_or_gt r (v : ℝ) with h' | h'
        · exact EReal.coe_le_coe_iff.2 h'
        · exact EReal.coe_le_coe_iff.2 ((hc v ((EReal.coe_lt_coe_iff.2 h').trans hB)).1 h)
      · exact le_top
  rw [key, EReal.toReal_coe]

/-- The same when every test is right up to the time `u` which bounds the time. -/
lemma iInf_rat_le {r u : ℝ} {c : ℚ → Prop} (hc : ∀ v : ℚ, (v : ℝ) ≤ u → (c v ↔ r ≤ v))
    (hr : r ≤ u) :
    (min (⨅ v : ℚ, if (v : ℝ) ≤ u ∧ c v then (((v : ℝ)) : EReal) else ⊤) (u : EReal)).toReal = r := by
  have key : min (⨅ v : ℚ, if (v : ℝ) ≤ u ∧ c v then (((v : ℝ)) : EReal) else ⊤) (u : EReal)
      = (r : EReal) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
      (le_min (le_iInf fun v => ?_) (EReal.coe_le_coe_iff.2 hr))
    · rcases hr.lt_or_eq with hlt | heq
      · obtain ⟨v, hv1, hv2⟩ :=
          EReal.lt_iff_exists_rat_btwn.1 (lt_min ha (EReal.coe_lt_coe_iff.2 hlt))
        have h0 : (v : ℝ) ≤ u := (EReal.coe_lt_coe_iff.1 (hv2.trans_le (min_le_right _ _))).le
        have h1 : c v := (hc v h0).2 (EReal.coe_lt_coe_iff.1 hv1).le
        refine (min_le_left _ _).trans (iInf_le_of_le v ?_)
        rw [if_pos ⟨h0, h1⟩]
        exact (hv2.trans_le (min_le_left _ _)).le
      · exact (min_le_right _ _).trans (heq ▸ ha.le)
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 ((hc v h.1).1 h.2)
      · exact le_top
  rw [key, EReal.toReal_coe]

/-! ### The reads of the two kinds of line -/

/-- The boundary line, up to any time before its entrance into a disk, from the field off a smaller
disk; the bound `B` is above every stopping time whose trace misses the disk. -/
theorem line_far (P : Measure Ω) [IsProbabilityMeasure P]
    (k x φ : ℝ) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ)
    (hline : LineReads P b h η ζ)
    (c : ℂ) (t s : ℝ) (ht : 0 < t) (hts : t < s) (hs : s < c.im) :
    ∃ Pf : Fld (win (points hWin \ Metric.closedBall c t)) → ℝ≥0∞ × (ℚ≥0 → ℂ), Measurable Pf ∧
      ∀ᵐ ω ∂P, ∀ σ : ℝ≥0∞, σ ≤ ζ ω →
        (∀ v : ℝ≥0, (v : ℝ≥0∞) ≤ σ → η ω v ∉ Metric.closedBall c s) →
        ∃ B : ℝ≥0∞, σ ≤ B ∧ (σ < ⊤ → σ < B) ∧ ∀ a ≤ B,
          pastCut a (Pf (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω)))
            = linePast η ζ a ω := by
  obtain ⟨u₀, hu₀, -⟩ := InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  set U : TopologicalSpace.Opens ℂ := ⟨Metric.ball c s, Metric.isOpen_ball⟩ with hU
  have hUH : (U : Set ℂ) ⊆ QuantumZipper.H := by
    intro z hz'
    have h1 : ‖z - c‖ < s := by simpa [hU, dist_eq_norm] using hz'
    have h2 := (Complex.abs_im_le_norm (z - c)).trans_lt h1
    rw [Complex.sub_im, abs_lt] at h2
    show 0 < z.im
    linarith
  obtain ⟨G, hGm, hGd⟩ := InteractingSLE.GFF.exists_markovMap_upperHalfPlane hUH
  have hd := hGd (InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀)
  obtain ⟨T, R, hT, hR, hTR⟩ := hline u₀ hu₀ U hUH G hGm hd
  obtain ⟨F, hF, hFe⟩ := far_of_markov P b h hh u₀ hu₀ c t s ht hts hs U rfl G hd
    (fun M => (T M, R (M, T M))) (hT.prodMk (hR.comp (measurable_id.prodMk hT)))
  refine ⟨fun y => (F y).2, hF.snd, ?_⟩
  have hcut := ae_pastCut P k x φ b h η ζ hη
  have htr : ∀ᵐ ω ∂P, Continuous fun v : ℝ≥0 => η ω (min (v : ℝ≥0∞) (ζ ω)).toNNReal := by
    obtain ⟨_, _, _, _, _, _, -, -, htr⟩ := hη
    filter_upwards [htr] with ω hω
    have hne : ∀ v : ℝ≥0, min (v : ℝ≥0∞) (ζ ω) ≠ ⊤ := fun v =>
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have h1 : Continuous fun v : ℝ≥0 => (min (v : ℝ≥0∞) (ζ ω)).toNNReal :=
      ENNReal.continuousOn_toNNReal.comp_continuous (ENNReal.continuous_coe.min continuous_const) hne
    have h2 : Continuous fun v : ℝ≥0 => η ω (min (v : ℝ≥0∞) (ζ ω)).toNNReal - x :=
      hω.2.1.comp_continuous h1 fun v => by
        show (((min (v : ℝ≥0∞) (ζ ω)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ζ ω
        rw [ENNReal.coe_toNNReal (hne v)]
        exact min_le_right _ _
    exact (h2.add (continuous_const (y := (x : ℂ)))).congr fun v => sub_add_cancel _ _
  filter_upwards [hFe, hTR, hcut, htr] with ω h1 h2 h3 h4 σ hσ hav
  set path : ℚ≥0 → ℂ := fun q => η ω (min ((q : ℝ≥0) : ℝ≥0∞) (ζ ω)).toNNReal with hpath
  set B := firstEntrance U path with hB
  have hPf : (F (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω))).2
      = linePast η ζ B ω := by
    rw [← h1]
    exact (h2.2 _ le_rfl).trans (by rw [h2.1])
  have hread : ∀ a ≤ B, pastCut a (F (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω))).2
      = linePast η ζ a ω := fun a ha => by
    rw [hPf]
    exact (h3 a B ha).symm
  -- the entrance into the disk is after `σ`
  have hsub : ∀ z, z ∉ Metric.closedBall c s → z ∉ (U : Set ℂ) := fun z hz h' =>
    hz (Metric.ball_subset_closedBall h')
  have hmin : ∀ v : ℝ≥0, min (v : ℝ≥0∞) (ζ ω) ≤ σ →
      η ω (min (v : ℝ≥0∞) (ζ ω)).toNNReal ∉ (U : Set ℂ) := fun v hv => by
    refine hsub _ (hav _ ?_)
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
    exact hv
  rcases hσ.lt_or_eq with hlt | heq
  · have hfin : σ ≠ ⊤ := hlt.ne_top
    set m : ℝ≥0 := σ.toNNReal with hm
    have hmc : (m : ℝ≥0∞) = σ := ENNReal.coe_toNNReal hfin
    have hηm : η ω (min (m : ℝ≥0∞) (ζ ω)).toNNReal ∉ Metric.closedBall c s := by
      rw [hmc, min_eq_left hσ]
      exact hav _ (by rw [← hm, hmc])
    have hnear := h4.continuousAt.preimage_mem_nhds
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (show
        η ω (min (m : ℝ≥0∞) (ζ ω)).toNNReal ∈ (Metric.closedBall c s)ᶜ from hηm))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnear
    set δ' : ℝ≥0 := ⟨δ / 2, by positivity⟩ with hδ'
    have hδ'0 : 0 < δ' := by
      show (0 : ℝ) < δ / 2
      positivity
    have hle : ((m + δ' : ℝ≥0) : ℝ≥0∞) ≤ B := by
      refine le_iInf₂ fun q hq => le_of_not_gt fun hgt => ?_
      have hq' : (q : ℝ≥0) < m + δ' := ENNReal.coe_lt_coe.1 hgt
      rcases le_or_gt (q : ℝ≥0) m with hqm | hqm
      · exact hmin q ((min_le_left _ _).trans (hmc ▸ ENNReal.coe_le_coe.2 hqm)) hq
      · refine hsub _ (hball (show (q : ℝ≥0) ∈ Metric.ball m δ from ?_)) hq
        rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hqm.le))]
        have h5 : ((q : ℝ≥0) : ℝ) < m + δ / 2 := by exact_mod_cast hq'
        linarith
    have hlt' : σ < B := by
      refine lt_of_lt_of_le ?_ hle
      rw [← hmc]
      exact ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ hδ'0)
    exact ⟨B, hlt'.le, fun _ => hlt', hread⟩
  · have htop : B = ⊤ := by
      refine top_unique (le_iInf₂ fun q hq => absurd hq (hmin q ?_))
      exact (min_le_right _ _).trans heq.ge
    exact ⟨B, htop ▸ le_top, fun h' => htop ▸ h', hread⟩

/-- The interior line before it hits a closed disk, from the field off a smaller disk. -/
theorem ray_far (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (z : ℂ) (γ : Ω → Ray)
    (hray : RayReads P h z γ)
    (c : ℂ) (t s : ℝ) (ht : 0 < t) (hts : t < s) (hs : s < c.im) :
    ∃ (Tf : Fld (win (points hWin \ Metric.closedBall c t)) → EReal)
      (Lf : Fld (win (points hWin \ Metric.closedBall c t)) → ℚ → ℂ), Measurable Tf ∧ Measurable Lf ∧
      ∀ᵐ ω ∂P, z ∉ Metric.closedBall c s →
        let y := restrictField (win (points hWin \ Metric.closedBall c t)) (h ω)
        (∀ v : ℚ, ((v : ℝ) : EReal) < Tf y → Lf y v = Ray.logPath (around hWin z) (γ ω) v) ∧
        (∀ a : ℝ, (a : EReal) < Tf y → Ray.live (around hWin z) (γ ω) a) ∧
        (∀ a : ℝ, Tf y ≤ a → Ray.live (around hWin z) (γ ω) a →
          ∃ τ : ℝ, (τ : EReal) = Tf y ∧ Ray.live (around hWin z) (γ ω) τ ∧
            Complex.exp (Ray.logPath (around hWin z) (γ ω) τ) + z ∈ Metric.closedBall c s) := by
  by_cases hz : z ∈ Metric.closedBall c s
  · exact ⟨fun _ => ⊥, fun _ _ => 0, measurable_const, measurable_const,
      ae_of_all _ fun _ h' => absurd hz h'⟩
  obtain ⟨u₀, hu₀, -⟩ := InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hb
  set U : TopologicalSpace.Opens ℂ := ⟨Metric.ball c s, Metric.isOpen_ball⟩ with hU
  have hUH : (U : Set ℂ) ⊆ QuantumZipper.H := by
    intro z hz'
    have h1 : ‖z - c‖ < s := by simpa [hU, dist_eq_norm] using hz'
    have h2 := (Complex.abs_im_le_norm (z - c)).trans_lt h1
    rw [Complex.sub_im, abs_lt] at h2
    show 0 < z.im
    linarith
  have hcl : closure (U : Set ℂ) = Metric.closedBall c s :=
    closure_ball c (ht.trans hts).ne'
  obtain ⟨G, -, hGd⟩ := InteractingSLE.GFF.exists_markovMap_upperHalfPlane hUH
  have hd := hGd (InteractingSLE.Restart.isZeroBoundaryGFF_centredField_of_isGFFWithBoundaryData hh hu₀)
  obtain ⟨T, L, hT, hL, hTL⟩ := hray u₀ U (hcl ▸ hz) G hd
  obtain ⟨F, hF, hFe⟩ := far_of_markov P b h hh u₀ hu₀ c t s ht hts hs U rfl G hd
    (fun M => (T M, fun v : ℚ => L M v)) (hT.prodMk (measurable_pi_iff.2 fun v =>
      hL.comp (measurable_id.prodMk measurable_const)))
  refine ⟨fun y => (F y).1, fun y => (F y).2, hF.fst, hF.snd, ?_⟩
  filter_upwards [hFe, hTL] with ω h1 h2 _
  dsimp only
  rw [← h1]
  refine ⟨fun v hv => ((h2.1 v hv).2).symm, fun a ha => (h2.1 a ha).1, fun a ha hl => ?_⟩
  obtain ⟨τ, h3, h4, h5⟩ := h2.2 a ha hl
  exact ⟨τ, h3, h4, hcl ▸ h5⟩

/-! ### The ray as a passage -/

lemma ray_pos (z : ℂ) (γ : Ray) (k θ t : ℝ) :
    (Passage.ray hWin z γ k θ).pos t = Complex.exp (Ray.logPath (around hWin z) γ t) + z := by
  show Complex.exp (deck 0 (Ray.logPath (around hWin z) γ t)) + z = _
  congr 2
  simp [deck]

/-- The starting point is on the closed trace up to any time. -/
lemma start_mem_closure {z : ℂ} {γ : Ray} {k θ r : ℝ}
    (S : UnionFree.Sound (.flow k 0 0) (around hWin z) γ) :
    z ∈ closure ((Passage.ray hWin z γ k θ).pos '' ((Passage.ray hWin z γ k θ).I ∩ Iic r)) := by
  have h1 : Tendsto (γ 0).η atBot (𝓝 0) := (S.geo (m := 0)).1
  have h2 : Tendsto (fun t => (γ 0).η t + z) atBot (𝓝 z) := by
    simpa using h1.add_const z
  refine mem_closure_of_tendsto h2 ?_
  filter_upwards [eventually_le_atBot (min (Ray.endTime (around hWin z) γ 0) r)] with t ht
  have h3 : t ≤ Ray.endTime (around hWin z) γ 0 := ht.trans (min_le_left _ _)
  have hl : Ray.live (around hWin z) γ t := ⟨0, h3⟩
  refine ⟨t, ⟨hl, ht.trans (min_le_right _ _)⟩, ?_⟩
  have h4 : N25_6Fin.posAt (around hWin z) γ t = (γ 0).η t := (S.fine.walks.read h3).2
  have h5 : N25_6Fin.posAt (around hWin z) γ t ≠ 0 := h4 ▸ S.ne h3
  rw [ray_pos, S.fine.walks.exp_logPath hl h5, h4]

end UnionFreeMany

open UnionFreeMany in
/-- **An interior line at its free tip, among several flow lines**, given for each line that it is
read, before its entrance into an open set, from the field away from the set. -/
theorem union_free_tip_germ_many_of_reads (P : Measure Ω) [IsProbabilityMeasure P]
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hord : AdaptedStops P η ζ z γ k θ ξ σ ρ)
    (hmono : ∀ j l : Fin N, j < l → ξ j = ξ l → ∀ᵐ ω ∂P, ρ j ω ≤ ρ l ω)
    (j : Fin N) (i : Fin q) (hj : ξ j = .inr i) (hlast : ∀ l : Fin N, j < l → ξ l ≠ .inr i)
    (hline : ∀ i, LineReads P b h (η i) (ζ i))
    (hray : ∀ i, RayReads P h (z i) (γ i)) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      ρ j ω ∈ A.I → A.pos (ρ j ω) ∉ otherSeen η z γ k θ ξ σ ρ i ω →
        tipGerm (z i) (γ i ω) k (θ i) (h ω) (otherSeen η z γ k θ ξ σ ρ i ω)
          (manyRest η z γ k θ ξ σ ρ ω) (ρ j ω) := by
  have hS : ∀ i', ∀ᵐ ω ∂P, UnionFree.Sound (.flow k 0 0) (around hWin (z i')) (γ i' ω) :=
    fun i' => UnionFree.ae_sound hk hb (hγ i')
  -- the earlier stops of the line `i` are before the stop `j`
  have hmo : ∀ᵐ ω ∂P, ∀ l, l ≤ j → ξ l = .inr i → ρ l ω ≤ ρ j ω := by
    refine ae_all_iff.2 fun l => ?_
    by_cases hl : l < j ∧ ξ l = .inr i
    · filter_upwards [hmono l j hl.1 (hl.2.trans hj.symm)] with ω h1 _ _
      exact h1
    · refine ae_of_all _ fun ω h1 h2 => ?_
      rcases h1.lt_or_eq with h3 | h3
      · exact absurd ⟨h3, h2⟩ hl
      · rw [h3]
  have hT : ∀ ω, IsClosed (otherSeen η z γ k θ ξ σ ρ i ω) := fun ω =>
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => by
      unfold stopTrace
      rcases ξ l with a | a <;> exact isClosed_closure
  have hloc : ∀ (c : ℂ) (t r : ℝ), 0 < t → t < r → r < c.im → ∀ u : ℝ,
      ∃ F : Set (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)), MeasurableSet F ∧
        ∀ᵐ ω ∂P, Disjoint (otherSeen η z γ k θ ξ σ ρ i ω) (Metric.ball c r) →
          (ρ j ω ≤ u ↔ (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
            rayPast (z i) (γ i) k (θ i) u ω) ∈ F) := by
    intro c t r ht htr hr u
    obtain ⟨s, hts, hsr⟩ := exists_between htr
    have hsc : s < c.im := hsr.trans hr
    have hball : Metric.closedBall c s ⊆ Metric.ball c r := Metric.closedBall_subset_ball hsr
    choose Pb hPb hbf using fun i' => line_far P k (x i') (φ i') b hb h hh (η i') (ζ i') (hη i')
      (hline i') c t s ht hts hsc
    choose Tr Lr hTr hLr hrf using fun i' =>
      ray_far P b hb h hh (z i') (γ i') (hray i') c t s ht hts hsc
    -- one step: the record of the stop `l` from the earlier records
    have step : ∀ l : Fin N, ∃ g : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
        (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) →
          (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)), Measurable g ∧
        ∃ flag : Set ((Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ))), MeasurableSet flag ∧
        ∀ᵐ ω ∂P, Disjoint (otherSeen η z γ k θ ξ σ ρ i ω) (Metric.ball c r) →
          ∀ A : Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)),
            (∀ l' < l, A l' = stopRec η ζ z γ k θ ξ σ ρ l' ω) →
            let y := (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
              rayPast (z i) (γ i) k (θ i) u ω)
            (ξ l = .inr i → ((A, y) ∈ flag ↔ ρ l ω ≤ u)) ∧
              ((ξ l = .inr i → ρ l ω ≤ u) → g (A, y) = stopRec η ζ z γ k θ ξ σ ρ l ω) := by
      intro l
      have hres : Measurable fun w : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) =>
            fun l' : {l' : Fin N // l' < l} => w.1 l'.1 :=
        measurable_pi_iff.2 fun l' => (measurable_pi_apply _).comp measurable_fst
      have hfar : Measurable fun w : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) => w.2.1 :=
        measurable_fst.comp measurable_snd
      have hown : Measurable fun w : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
          (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) => w.2.2 :=
        measurable_snd.comp measurable_snd
      -- the trace of this stop misses the disk
      have hmiss : ∀ ω, ξ l ≠ .inr i →
          Disjoint (otherSeen η z γ k θ ξ σ ρ i ω) (Metric.ball c r) →
          Disjoint (stopTrace η z γ k θ ξ σ ρ l ω) (Metric.ball c r) := fun ω hl hdis =>
        hdis.mono_left (subset_iUnion₂ (s := fun l (_ : ξ l ≠ .inr i) =>
          stopTrace η z γ k θ ξ σ ρ l ω) l hl)
      rcases hξ : ξ l with i' | i'
      · -- a boundary line
        have hne : ξ l ≠ .inr i := by rw [hξ]; exact Sum.inl_ne_inr
        have hC : ∀ n : ℚ≥0, ∃ C : Set (({l' : Fin N // l' < l} →
              (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℝ≥0∞ × (ℚ≥0 → ℂ))),
            MeasurableSet C ∧ ∀ᵐ ω ∂P, (σ l ω ≤ ((n : ℝ≥0) : ℝ≥0∞) ↔
              ((fun l' : {l' : Fin N // l' < l} => stopRec η ζ z γ k θ ξ σ ρ l'.1 ω),
                linePast (η i') (ζ i') ((n : ℝ≥0) : ℝ≥0∞) ω) ∈ C) := fun n => by
          obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := hord.1 l i' hξ ((n : ℝ≥0) : ℝ≥0∞)
          exact ⟨C, hC, hB⟩
        choose C hCm hC using hC
        set c' : ℚ≥0 → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → Prop := fun n w =>
          ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1),
            pastCut ((n : ℝ≥0) : ℝ≥0∞) (Pb i' w.2.1)) ∈ C n with hc'
        set S : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
            (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → ℝ≥0∞ := fun w =>
          ⨅ n : ℚ≥0, if c' n w then ((n : ℝ≥0) : ℝ≥0∞) else ⊤ with hSdef
        have hSm : Measurable S := by
          refine Measurable.iInf fun n => Measurable.ite ?_ measurable_const measurable_const
          exact (hres.prodMk (measurable_pastCut.comp
            (measurable_const.prodMk ((hPb i').comp hfar)))) (hCm n)
        refine ⟨fun w => .inl (S w, pastCut (S w) (Pb i' w.2.1)), measurable_inl.comp
          (hSm.prodMk (measurable_pastCut.comp (hSm.prodMk ((hPb i').comp hfar)))),
          univ, MeasurableSet.univ, ?_⟩
        filter_upwards [hbf i', ae_all_iff.2 hC, hσζ l i' hξ] with ω h1 h2 h3 hdis A hA y
        refine ⟨fun h' => absurd (hξ ▸ h') (by rw [hξ]; exact Sum.inl_ne_inr), fun _ => ?_⟩
        have hav : ∀ v : ℝ≥0, (v : ℝ≥0∞) ≤ σ l ω → η i' ω v ∉ Metric.closedBall c s := by
          intro v hv hmem
          have h4 : η i' ω v ∈ stopTrace η z γ k θ ξ σ ρ l ω := by
            unfold stopTrace
            rw [hξ]
            exact subset_closure (mem_image_of_mem _ hv)
          exact disjoint_left.1 (hmiss ω hne hdis) h4 (hball hmem)
        obtain ⟨B, hB1, hB2, hB3⟩ := h1 (σ l ω) h3 hav
        have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
            fun l' : {l' : Fin N // l' < l} => stopRec η ζ z γ k θ ξ σ ρ l'.1 ω :=
          funext fun l' => hA _ l'.2
        have hSe : S (A, y) = σ l ω := by
          refine iInf_nnrat (c := fun n => c' n (A, y)) (fun n hn => ?_) hB1 hB2
          show ((fun l' : {l' : Fin N // l' < l} => A l'.1), pastCut _ (Pb i' y.1)) ∈ C n ↔ _
          rw [hA', show pastCut ((n : ℝ≥0) : ℝ≥0∞) (Pb i' y.1) = _ from hB3 _ hn]
          exact (h2 n).symm
        show Sum.inl (S (A, y), pastCut (S (A, y)) (Pb i' y.1)) = _
        rw [hSe, show pastCut (σ l ω) (Pb i' y.1) = _ from hB3 _ hB1]
        unfold stopRec
        rw [hξ]
        rfl
      · have hC : ∀ v : ℚ, ∃ C : Set (({l' : Fin N // l' < l} →
              (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) × (ℚ → ℂ)),
            MeasurableSet C ∧ ∀ᵐ ω ∂P, (ρ l ω ≤ v ↔
              ((fun l' : {l' : Fin N // l' < l} => stopRec η ζ z γ k θ ξ σ ρ l'.1 ω),
                rayPast (z i') (γ i') k (θ i') v ω) ∈ C) := fun v => by
          obtain ⟨B, ⟨C, hC, rfl⟩, hB⟩ := hord.2 l i' hξ v
          exact ⟨C, hC, hB⟩
        choose C hCm hC using hC
        by_cases hi : i' = i
        · -- an earlier stop of the line `i` itself
          subst hi
          set c' : ℚ → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → Prop := fun v w =>
            ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1), fun a => w.2.2 (min a v)) ∈ C v with hc'
          obtain ⟨Bu, ⟨Cu, hCu, rfl⟩, hCue⟩ := hord.2 l i' hξ u
          set S : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → ℝ := fun w =>
            (min (⨅ v : ℚ, if (v : ℝ) ≤ u ∧ c' v w then ((v : ℝ) : EReal) else ⊤) (u : EReal)).toReal
            with hSdef
          have hSm : Measurable S := by
            refine measurable_ereal_toReal.comp ((Measurable.iInf fun v =>
              Measurable.ite ?_ measurable_const measurable_const).min measurable_const)
            have h1 : MeasurableSet {w | c' v w} :=
              (hres.prodMk (measurable_pi_iff.2 fun a => (measurable_pi_apply _).comp hown)) (hCm v)
            by_cases hv : (v : ℝ) ≤ u
            · simpa only [hv, true_and] using h1
            · simp only [hv, false_and, setOf_false, MeasurableSet.empty]
          refine ⟨fun w => .inr (S w, rayCut (S w) w.2.2), measurable_inr.comp
            (hSm.prodMk (measurable_rayCut hSm hown)),
            {w | ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1), w.2.2) ∈ Cu},
            (hres.prodMk hown) hCu, ?_⟩
          filter_upwards [ae_all_iff.2 hC, hS i', hCue] with ω h2 S' h3 _ A hA y
          have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
              fun l' : {l' : Fin N // l' < l} => stopRec η ζ z γ k θ ξ σ ρ l'.1 ω :=
            funext fun l' => hA _ l'.2
          refine ⟨fun _ => ?_, fun hu => ?_⟩
          · show ((fun l' : {l' : Fin N // l' < l} => A l'.1), y.2) ∈ Cu ↔ _
            rw [hA']
            exact h3.symm
          have hu' : ρ l ω ≤ u := hu rfl
          have hpast : ∀ v : ℚ, (v : ℝ) ≤ u →
              (fun a => y.2 (min a v)) = rayPast (z i') (γ i') k (θ i') v ω := by
            intro v hv
            funext a
            show valAt (around hWin (z i')) (γ i' ω) (min ((min a v : ℚ) : ℝ) u) =
              valAt (around hWin (z i')) (γ i' ω) (min (a : ℝ) v)
            rw [min_eq_left ((Rat.cast_le.2 (min_le_right a v)).trans hv), Rat.cast_min]
          have hSe : S (A, y) = ρ l ω := by
            refine iInf_rat_le (c := fun v => c' v (A, y)) (fun v hv => ?_) hu'
            show ((fun l' : {l' : Fin N // l' < l} => A l'.1), fun a => y.2 (min a v)) ∈ C v ↔ _
            rw [hA', hpast v hv]
            exact (h2 v).symm
          have hcut : rayCut (ρ l ω) y.2 = rayPast (z i') (γ i') k (θ i') (ρ l ω) ω :=
            rayCut_eq S' hu'
          show Sum.inr (S (A, y), rayCut (S (A, y)) y.2) = _
          rw [hSe, hcut]
          unfold stopRec
          rw [hξ]
          rfl
        · -- another interior line
          have hne : ξ l ≠ .inr i := by rw [hξ]; exact fun h' => hi (Sum.inr_injective h')
          set c' : ℚ → (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → Prop := fun v w =>
            ((fun l' : {l' : Fin N // l' < l} => w.1 l'.1),
              rayRead (Tr i' w.2.1) (Lr i' w.2.1) v) ∈ C v with hc'
          set S : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → ℝ := fun w =>
            (⨅ v : ℚ, if c' v w then ((v : ℝ) : EReal) else ⊤).toReal with hSdef
          have hread : ∀ {r' : (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) ×
              (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) → ℝ}, Measurable r' →
              Measurable fun w => rayRead (Tr i' w.2.1) (Lr i' w.2.1) (r' w) := fun hr' =>
            measurable_rayRead ((hTr i').comp hfar) ((hLr i').comp hfar) hr'
          have hSm : Measurable S := by
            refine measurable_ereal_toReal.comp (Measurable.iInf fun v =>
              Measurable.ite ?_ measurable_const measurable_const)
            exact (hres.prodMk (hread measurable_const)) (hCm v)
          refine ⟨fun w => .inr (S w, rayRead (Tr i' w.2.1) (Lr i' w.2.1) (S w)), measurable_inr.comp
            (hSm.prodMk (hread hSm)), univ, MeasurableSet.univ, ?_⟩
          filter_upwards [ae_all_iff.2 hC, hS i', hrf i'] with ω h2 S' h3 hdis A hA y
          refine ⟨fun h' => absurd (Sum.inr_injective h') hi, fun _ => ?_⟩
          have htr : stopTrace η z γ k θ ξ σ ρ l ω =
              closure ((Passage.ray hWin (z i') (γ i' ω) k (θ i')).pos ''
                ((Passage.ray hWin (z i') (γ i' ω) k (θ i')).I ∩ Iic (ρ l ω))) := by
            unfold stopTrace
            rw [hξ]
            rfl
          have hm := hmiss ω hne hdis
          rw [htr] at hm
          have hz : z i' ∉ Metric.closedBall c s := fun h' =>
            disjoint_left.1 hm (start_mem_closure S') (hball h')
          obtain ⟨hL, hlive, hhit⟩ := h3 hz
          set Tv := Tr i' y.1 with hTv
          have hbefore : ∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a → a ≤ ρ l ω →
              (a : EReal) < Tv := by
            intro a hla ha
            by_contra hcon
            obtain ⟨τ, h4, h5, h6⟩ := hhit a (not_lt.1 hcon) hla
            have h7 : τ ≤ a := EReal.coe_le_coe_iff.1 (h4 ▸ not_lt.1 hcon)
            refine disjoint_left.1 hm (subset_closure ⟨τ, ⟨h5, h7.trans ha⟩, ?_⟩) (hball h6)
            exact ray_pos _ _ _ _ _
          obtain ⟨B, hB, hBr⟩ : ∃ B : EReal, (ρ l ω : EReal) < B ∧
              ∀ r' : ℝ, (r' : EReal) < B → ∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a →
                a ≤ r' → (a : EReal) < Tv := by
            by_cases hlt : (ρ l ω : EReal) < Tv
            · exact ⟨Tv, hlt, fun r' hr' a _ ha => (EReal.coe_le_coe_iff.2 ha).trans_lt hr'⟩
            refine ⟨⊤, EReal.coe_lt_top _, fun r' _ a hla _ => ?_⟩
            rcases le_or_gt a (ρ l ω) with h4 | h4
            · exact hbefore a hla h4
            · exact absurd (hbefore _ (live_mono h4.le hla) le_rfl) hlt
          have hval : ∀ r' : ℝ, (∀ a : ℝ, Ray.live (around hWin (z i')) (γ i' ω) a → a ≤ r' →
                (a : EReal) < Tv) →
              rayRead Tv (Lr i' y.1) r' = rayPast (z i') (γ i') k (θ i') r' ω := fun r' hr' =>
            rayRead_eq S' hL hlive hr'
          have hA' : (fun l' : {l' : Fin N // l' < l} => A l'.1) =
              fun l' : {l' : Fin N // l' < l} => stopRec η ζ z γ k θ ξ σ ρ l'.1 ω :=
            funext fun l' => hA _ l'.2
          have hSe : S (A, y) = ρ l ω := by
            refine iInf_rat (c := fun v => c' v (A, y)) (fun v hv => ?_) hB
            show ((fun l' : {l' : Fin N // l' < l} => A l'.1), rayRead Tv (Lr i' y.1) v) ∈ C v ↔ _
            rw [hA', hval v (hBr v hv)]
            exact (h2 v).symm
          show Sum.inr (S (A, y), rayRead Tv (Lr i' y.1) (S (A, y))) = _
          rw [hSe, hval _ (hbefore)]
          unfold stopRec
          rw [hξ]
          rfl
    choose g hg flag hflag hstep using step
    -- the records, one stop after the other
    set R : ℕ → (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) →
        (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))) := fun n =>
      Nat.rec (motive := fun _ => (Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ)) →
          (Fin N → (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ))))
        (fun _ _ => .inr (0, fun _ => 0))
        (fun n R y l => if l.val = n then g l (R y, y) else R y l) n with hR
    have hRm : ∀ n, Measurable (R n) := by
      intro n
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        refine measurable_pi_iff.2 fun l => ?_
        show Measurable fun y => if l.val = n then g l (R n y, y) else R n y l
        split_ifs
        · exact (hg l).comp (ih.prodMk measurable_id)
        · exact (measurable_pi_apply l).comp ih
    refine ⟨{y | ∀ l : Fin N, l ≤ j → ξ l = .inr i → (R l.val y, y) ∈ flag l}, ?_, ?_⟩
    · rw [setOf_forall]
      refine MeasurableSet.iInter fun l => ?_
      by_cases hl : l ≤ j ∧ ξ l = .inr i
      · simp only [hl.1, hl.2, forall_const]
        exact ((hRm _).prodMk measurable_id) (hflag l)
      · have : {y : Fld (win (points hWin \ Metric.closedBall c t)) × (ℚ → ℂ) |
            l ≤ j → ξ l = .inr i → (R l.val y, y) ∈ flag l} = univ :=
          eq_univ_of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hl
        rw [this]
        exact MeasurableSet.univ
    filter_upwards [ae_all_iff.2 hstep, hmo] with ω h1 h2 hdis
    set y := (restrictField (win (points hWin \ Metric.closedBall c t)) (h ω),
      rayPast (z i) (γ i) k (θ i) u ω) with hy
    have hrec : ∀ n : ℕ, (∀ l : Fin N, l.val < n → ξ l = .inr i → ρ l ω ≤ u) →
        ∀ l : Fin N, l.val < n → R n y l = stopRec η ζ z γ k θ ξ σ ρ l ω := by
      intro n
      induction n with
      | zero => exact fun _ l hl => absurd hl (Nat.not_lt_zero _)
      | succ n ih =>
        intro H l hl
        have ih' := ih fun l hl => H l (Nat.lt_succ_of_lt hl)
        show (if l.val = n then g l (R n y, y) else R n y l) = _
        split_ifs with hln
        · exact (h1 l hdis (R n y) fun l' hl' => ih' l' (hln ▸ hl')).2 (H l hl)
        · exact ih' l (lt_of_le_of_ne (Nat.lt_succ_iff.1 hl) hln)
    have hflagl : ∀ l : Fin N, (∀ l' : Fin N, l'.val < l.val → ξ l' = .inr i → ρ l' ω ≤ u) →
        ξ l = .inr i → ((R l.val y, y) ∈ flag l ↔ ρ l ω ≤ u) := fun l H hl =>
      (h1 l hdis (R l.val y) fun l' hl' => hrec _ H l' hl').1 hl
    constructor
    · intro hu l hl hli
      have hall : ∀ l' : Fin N, l' ≤ j → ξ l' = .inr i → ρ l' ω ≤ u := fun l' h3 h4 =>
        (h2 l' h3 h4).trans hu
      exact (hflagl l (fun l' h3 => hall l' ((Fin.lt_def.2 h3).le.trans hl)) hli).2 (hall l hl hli)
    · intro hF
      have hall : ∀ n : ℕ, ∀ l : Fin N, l.val = n → l ≤ j → ξ l = .inr i → ρ l ω ≤ u := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro l hln hl hli
          refine (hflagl l (fun l' h3 h4 => ?_) hli).1 (hF l hl hli)
          exact ih _ (hln ▸ h3) l' rfl ((Fin.lt_def.2 h3).le.trans hl) h4
      exact hall _ j rfl le_rfl hj
  filter_upwards [UnionFree.tip_germ_of_local (τ := ρ j) (T := otherSeen η z γ k θ ξ σ ρ i)
    hk hb hlaw (hγ i) hT hloc, hmo] with ω h1 h2
  intro A hI hpos
  -- the complement of the other traces and of the line `i` is the complement of all traces
  have hset : H \ (otherSeen η z γ k θ ξ σ ρ i ω ∪ closure (A.pos '' (A.I ∩ Iic (ρ j ω))))
      = manyRest η z γ k θ ξ σ ρ ω := by
    have htr : ∀ l, ξ l = .inr i → stopTrace η z γ k θ ξ σ ρ l ω =
        closure (A.pos '' (A.I ∩ Iic (ρ l ω))) := fun l hl => by
      unfold stopTrace
      rw [hl]
      rfl
    unfold manyRest
    congr 1
    refine Subset.antisymm (union_subset ?_ ?_) (iUnion_subset fun l => ?_)
    · exact iUnion₂_subset fun l _ => subset_iUnion (fun l => stopTrace η z γ k θ ξ σ ρ l ω) l
    · rw [← htr j hj]
      exact subset_iUnion (fun l => stopTrace η z γ k θ ξ σ ρ l ω) j
    · by_cases hl : ξ l = .inr i
      · have hlj : l ≤ j := le_of_not_gt fun h' => hlast l h' hl
        rw [htr l hl]
        exact (closure_mono (image_mono (inter_subset_inter_right _
          (Iic_subset_Iic.2 (h2 l hlj hl))))).trans subset_union_right
      · exact (subset_iUnion₂ (s := fun l (_ : ξ l ≠ .inr i) =>
          stopTrace η z γ k θ ξ σ ρ l ω) l hl).trans subset_union_left
  rw [← hset]
  exact h1 hI hpos

end IGBlueprint.PrintedIV
