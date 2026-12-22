import IGBlueprint.Lib.N27_4_CoverDefs
import IGBlueprint.Lib.N27_4ClearMeas
import IGBlueprint.Lib.N27_4TwoSlitFiber
import InteractingSLE.Foundations.Measure.AnalyticUniversal

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.N27_4HeldCut
open IGBlueprint.N27_4LandingBank IGBlueprint.N27_4CapBoundary
open QuantumZipper (fwdHull fwdMapInv Hbar)
open QuantumZipper.RS (shiftDrive)
local notation "ZH" => QuantumZipper.H
open QuantumZipper.CA.Koebe


/-- Real boundary points of an extension are read off the rational samples just inside. -/
theorem cover_memArc {φ : ℂ → ℂ} (hφ : ContinuousOn φ (closure (halfDisk 2))) {G : ℝ → ℂ}
    (hG : ∀ x : ℝ, |x| < 1 → G x = φ x) (z : ℂ) :
    z ∈ φ '' (Complex.ofReal '' Ioo (-1) 1) ↔
      ∃ r : ℚ, (r : ℝ) < 1 ∧ ∀ m : ℕ, ∃ q : ℚ, |(q : ℝ)| ≤ r ∧
        dist z (G q) < 1 / ((m : ℝ) + 1) := by
  have hmem : ∀ x : ℝ, |x| ≤ 1 → (x : ℂ) ∈ closure (halfDisk 2) := by
    intro x hx
    have ht : Tendsto (fun n : ℕ => (x : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * I) atTop (𝓝 (x : ℂ)) := by
      have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have := ((Complex.continuous_ofReal.tendsto 0).comp h0).mul_const I
      simpa using this.const_add (x : ℂ)
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : (1 / ((n : ℝ) + 2) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (le_add_of_nonneg_left (Nat.cast_nonneg n))
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · show (0 : ℝ) < ((x : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * I).im
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add, mul_one]; exact hpos
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
      linarith
  have hψ : ∀ r : ℝ, r < 1 → ContinuousOn (fun x : ℝ => φ x) (Icc (-r) r) := fun r hr =>
    hφ.comp Complex.continuous_ofReal.continuousOn fun x hx =>
      hmem x ((abs_le.2 hx).trans hr.le)
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx1 : |x| < 1 := abs_lt.2 hx
    obtain ⟨r, hxr, hr1⟩ := exists_rat_btwn hx1
    have hxI : x ∈ Icc (-(r : ℝ)) r := abs_le.1 hxr.le
    refine ⟨r, hr1, fun m => ?_⟩
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 (hψ r hr1 x hxI)
      (1 / ((m : ℝ) + 1)) (by positivity)
    have hgap : 0 < min δ ((r : ℝ) - |x|) := lt_min hδ (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - min δ ((r : ℝ) - |x|) < x by linarith)
    have hqx : |(q : ℝ) - x| < min δ ((r : ℝ) - |x|) := by
      rw [abs_lt]; constructor <;> linarith
    have hqr : |(q : ℝ)| ≤ r := by
      have h1 := abs_sub_abs_le_abs_sub (q : ℝ) x
      linarith [hqx.trans_le (min_le_right _ _)]
    refine ⟨q, hqr, ?_⟩
    rw [hG q (hqr.trans_lt hr1), dist_comm]
    refine hclose (abs_le.1 hqr) ?_
    rw [Real.dist_eq]
    exact hqx.trans_le (min_le_left _ _)
  · rintro ⟨r, hr1, hm⟩
    choose q hq hd using hm
    obtain ⟨x, hx, n, hn, hlim⟩ := (isCompact_Icc (a := -(r : ℝ)) (b := r)).tendsto_subseq
      (x := fun m => ((q m : ℚ) : ℝ)) fun m => abs_le.1 (hq m)
    have hx1 : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 ((abs_le.2 hx).trans_lt hr1)
    refine ⟨x, ⟨x, hx1, rfl⟩, ?_⟩
    have h1 : Tendsto (fun i => φ ((q (n i) : ℚ) : ℝ)) atTop (𝓝 (φ x)) :=
      (hψ r hr1 x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hlim, Eventually.of_forall fun i => abs_le.1 (hq (n i))⟩)
    have h2 : Tendsto (fun i => φ ((q (n i) : ℚ) : ℝ)) atTop (𝓝 z) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn.tendsto_atTop)
      rw [dist_comm, ← hG _ ((hq (n i)).trans_lt hr1)]
      exact (hd (n i)).le
    exact tendsto_nhds_unique h1 h2

/-- The value of the chart at a real point, as a Borel limit from above. -/
def coverBoundary {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin) (x : ℝ) : ℂ :=
  limUnder atTop fun n : ℕ => localRec_F Ψ j w ((x : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * I)

theorem measurable_coverBoundary {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} (hΨ : Measurable Ψ) (j : LocalRecSpec p) (x : ℝ) :
    Measurable fun w => coverBoundary Ψ j w x :=
  (StronglyMeasurable.limUnder (l := atTop) fun _ =>
    ((measurable_localRec_maps Ψ hΨ j).2.2.2.2.2.2.1 _).stronglyMeasurable).measurable

theorem coverBoundary_eq {δ : ℝ} {g : GatePair} {p : CorridorNestSpec g δ}
    {Ψ : Fld p.obsWin → Curve × Curve} {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hc : ContinuousOn (localRec_Fext Ψ j w) (closure (halfDisk 2))) {x : ℝ} (hx : |x| < 1) :
    coverBoundary Ψ j w x = localRec_Fext Ψ j w x := by
  have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have ht : Tendsto (fun n : ℕ => (x : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * I) atTop (𝓝 (x : ℂ)) := by
    have := ((Complex.continuous_ofReal.tendsto 0).comp h0).mul_const I
    simpa using this.const_add (x : ℂ)
  have hin : ∀ n : ℕ, (x : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * I ∈ halfDisk 2 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : (1 / ((n : ℝ) + 2) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (le_add_of_nonneg_left (Nat.cast_nonneg n))
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · show (0 : ℝ) < ((x : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * I).im
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, zero_add, mul_one]; exact hpos
    · refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
      linarith
  have hw : Tendsto (fun n : ℕ => (x : ℂ) + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * I) atTop
      (𝓝[closure (halfDisk 2)] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => subset_closure (hin n)⟩
  have hxm : (x : ℂ) ∈ closure (halfDisk 2) :=
    mem_closure_of_tendsto ht (Eventually.of_forall hin)
  refine Tendsto.limUnder_eq (((hc (x : ℂ) hxm).tendsto.comp hw).congr fun n => ?_)
  exact if_pos (hin n).1

theorem uncovered_meas {k δ_col : ℝ} {e : Side} {g : GatePair} (hk : flowing k)
    (hg : g.ordered k e) {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {t_L t_R : ℚ} {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ}
    {uL_of uR_of : HField → ℝ} (hc : ClearInputs k e g p Ψ t_L t_R E f₀ a₀ uL_of uR_of)
    (hv : ClearValid k e g p Ψ E f₀ a₀) :
    NullMeasurableSet (uncovered k e g p Ψ E f₀ a₀) ((refWordL k (e.sign * g.height k)).field k) := by
  set μ := (refWordL k (e.sign * g.height k)).field k with hμ
  haveI : IsProbabilityMeasure μ := (refPair_couplings hk hg.2.2).1
  have hf₀_c : ∀ᵐ h ∂refLaw k e g E, ContinuousOn (f₀ h) H := hc.geom.mono fun h hh => by
    obtain ⟨-, -, -, -, hd, -⟩ := hh
    exact hd.continuousOn
  have hη : ∀ᵐ h ∂refLaw k e g E, Continuous (refReceiver k e g h).η := hc.geom.mono fun h hh => by
    obtain ⟨-, -, -, -, -, -, -, -, hL, -, -, -, -, -, -, hR, -⟩ := hh
    cases e
    · exact N2_5.continuous_eta_of_generated hR
    · exact N2_5.continuous_eta_of_generated hL
  obtain ⟨G, hGm, hG⟩ := exists_measurable_clearEvent fun j =>
    nullMeasurableSet_clearEvent (j := j) hc.hΨ hc.hE hc.hf₀ hf₀_c hη hc.hT
  set T := hc.hT.mk with hT
  have hTm : Measurable T := hc.hT.measurable_mk
  have hrun1 : Measurable fun q : HField × (ℝ × ℝ) => value ((Ψ (T q.1)).1.run q.2.1) :=
    N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp
      (measurable_snd.fst.prodMk (measurable_fst.comp (hc.hΨ.comp (hTm.comp measurable_fst)))))
  have hrun2 : Measurable fun q : HField × (ℝ × ℝ) => value ((Ψ (T q.1)).2.run q.2.2) :=
    N1_1.measurable_value.comp (measurable_curve_run_uncurry.comp
      (measurable_snd.snd.prodMk (measurable_snd.comp (hc.hΨ.comp (hTm.comp measurable_fst)))))
  let C : LocalRecSpec p → Set (HField × (ℝ × ℝ)) := fun j => {q |
    localRec_sRec Ψ j (T q.1) ≤ q.2.1 ∧ localRec_tRec Ψ j (T q.1) ≤ q.2.2 ∧
    q.2.2 < localRec_tFin Ψ j (T q.1) ∧
    value ((Ψ (T q.1)).1.run q.2.1) = value ((Ψ (T q.1)).2.run q.2.2) ∧
    ∃ r : ℚ, (r : ℝ) < 1 ∧ ∀ m : ℕ, ∃ u : ℚ, |(u : ℝ)| ≤ r ∧
      dist (value ((Ψ (T q.1)).1.run q.2.1)) (coverBoundary Ψ j (T q.1) u) < 1 / ((m : ℝ) + 1)}
  have hC : ∀ j, MeasurableSet (C j) := by
    intro j
    obtain ⟨ht, hs, -⟩ := measurable_localRec_times Ψ hc.hΨ j
    have hfin := (measurable_localRec_maps Ψ hc.hΨ j).2.2.2.2.2.2.2.2
    have hTq : Measurable fun q : HField × (ℝ × ℝ) => T q.1 := hTm.comp measurable_fst
    refine (measurableSet_le (hs.comp hTq) measurable_snd.fst).inter
      ((measurableSet_le (ht.comp hTq) measurable_snd.snd).inter
      ((measurableSet_lt measurable_snd.snd (hfin.comp hTq)).inter
      ((measurableSet_eq_fun hrun1 hrun2).inter ?_)))
    have he : {q : HField × (ℝ × ℝ) | ∃ r : ℚ, (r : ℝ) < 1 ∧ ∀ m : ℕ, ∃ u : ℚ, |(u : ℝ)| ≤ r ∧
        dist (value ((Ψ (T q.1)).1.run q.2.1)) (coverBoundary Ψ j (T q.1) u) < 1 / ((m : ℝ) + 1)}
        = ⋃ r : ℚ, ⋃ (_ : (r : ℝ) < 1), ⋂ m : ℕ, ⋃ u : ℚ, ⋃ (_ : |(u : ℝ)| ≤ r),
          {q | dist (value ((Ψ (T q.1)).1.run q.2.1)) (coverBoundary Ψ j (T q.1) u)
            < 1 / ((m : ℝ) + 1)} := by
      ext q
      simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop]
    change MeasurableSet {q : HField × (ℝ × ℝ) | _}
    rw [he]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun _ =>
        measurableSet_lt (hrun1.dist ((measurable_coverBoundary hc.hΨ j u).comp hTq))
          measurable_const
  have hpts : MeasurableSet (points p.obsWin) := by
    rw [p.obsWin_points]
    exact (p.b.isOpen_obsSet g.x g.y).measurableSet
  haveI : Countable (LocalRecSpec p) := inferInstance
  let S : Set (HField × (ℝ × ℝ)) := {q | q.1 ∈ E} ∩ {q | q.2.1 ∈ Ioo (0 : ℝ) 1} ∩
    {q | q.2.2 ∈ Ioo (0 : ℝ) 1} ∩
    {q | value ((Ψ (T q.1)).1.run q.2.1) = value ((Ψ (T q.1)).2.run q.2.2)} ∩
    {q | value ((Ψ (T q.1)).1.run q.2.1) ∈ points p.obsWin} ∩
    ⋂ j, ({q | q.1 ∈ G j} ∩ C j)ᶜ
  have hS : MeasurableSet S :=
    ((((((hc.hE.preimage measurable_fst).inter
      (measurableSet_Ioo.preimage measurable_snd.fst)).inter
      (measurableSet_Ioo.preimage measurable_snd.snd)).inter
      (measurableSet_eq_fun hrun1 hrun2)).inter (hpts.preimage hrun1)).inter
      (MeasurableSet.iInter fun j => (((hGm j).preimage measurable_fst).inter (hC j)).compl))
  refine (InteractingSLE.nullMeasurableSet_setOf_exists hS μ).congr (Filter.eventuallyEqSet_iff.2 ?_)
  have hae : ∀ᵐ h ∂refLaw k e g E, refVisible k e g p f₀ a₀ h = T h ∧
      (∀ j, h ∈ G j ↔ h ∈ clearEvent k e g p Ψ f₀ a₀ j) ∧
      (∀ j, h ∈ clearEvent k e g p Ψ f₀ a₀ j →
        ContinuousOn (localRec_Fext Ψ j (refVisible k e g p f₀ a₀ h)) (closure (halfDisk 2))) := by
    filter_upwards [hc.hT.ae_eq_mk, hG, ae_all_iff.2 hv] with h h1 h2 h3
    refine ⟨h1, h2, fun j hj => ?_⟩
    obtain ⟨hr, -, -, -, -, ⟨x, y, hreal, -⟩, -⟩ := h3 j hj
    have hcont := hreal.2.1
    rw [hr] at hcont
    exact hcont
  filter_upwards [(ae_restrict_iff' hc.hE).1 hae] with h hh
  by_cases hE : h ∈ E
  swap
  · refine iff_of_false ?_ fun hu => hE hu.1
    rintro ⟨st, hst⟩
    exact hE hst.1.1.1.1.1
  obtain ⟨hTh, hGh, hcont⟩ := hh hE
  have hcov : ∀ j, ∀ s t : ℝ, h ∈ clearEvent k e g p Ψ f₀ a₀ j →
      ((localRec_Robs Ψ j (refVisible k e g p f₀ a₀ h)).covers
        (boundaryPassage k g.α (Ψ (refVisible k e g p f₀ a₀ h)).1)
        (boundaryPassage k g.β (Ψ (refVisible k e g p f₀ a₀ h)).2) s t ↔ (h, (s, t)) ∈ C j) := by
    intro j s t hj
    have hφ := hcont j hj
    have harc := cover_memArc hφ (G := coverBoundary Ψ j (refVisible k e g p f₀ a₀ h))
      (fun x hx => coverBoundary_eq hφ hx)
      (value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run s))
    change (_ ≤ s ∧ t ∈ Ico _ _ ∧ value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run s) =
      value ((Ψ (refVisible k e g p f₀ a₀ h)).2.run t) ∧
      value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run s) ∈
        localRec_Fext Ψ j (refVisible k e g p f₀ a₀ h) '' (Complex.ofReal '' Ioo (-1) 1)) ↔ _
    rw [harc]
    change _ ↔ (localRec_sRec Ψ j (T h) ≤ s ∧ localRec_tRec Ψ j (T h) ≤ t ∧ _ ∧ _ ∧ _)
    rw [← hTh]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2.1, h2.2, h3, h4⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, ⟨h2, h3⟩, h4, h5⟩⟩
  constructor
  · rintro ⟨⟨s, t⟩, ⟨⟨⟨⟨_, hs⟩, ht⟩, heq⟩, hp⟩, hno⟩
    change value ((Ψ (T h)).1.run s) = value ((Ψ (T h)).2.run t) at heq
    change value ((Ψ (T h)).1.run s) ∈ points p.obsWin at hp
    rw [← hTh] at heq hp
    refine ⟨hE, s, hs, t, ht, heq, hp, ?_⟩
    rintro ⟨j, hj, hcv⟩
    exact mem_iInter.1 hno j ⟨(hGh j).2 hj, (hcov j s t hj).1 hcv⟩
  · rintro ⟨_, s, hs, t, ht, heq, hp, hno⟩
    change value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run s) =
      value ((Ψ (refVisible k e g p f₀ a₀ h)).2.run t) at heq
    change value ((Ψ (refVisible k e g p f₀ a₀ h)).1.run s) ∈ points p.obsWin at hp
    rw [hTh] at heq hp
    refine ⟨(s, t), ⟨⟨⟨⟨hE, hs⟩, ht⟩, heq⟩, hp⟩, mem_iInter.2 fun j => ?_⟩
    rintro ⟨hj, hCj⟩
    have hj' := (hGh j).1 hj
    exact hno ⟨j, hj', (hcov j s t hj').2 hCj⟩

end IGBlueprint.Lib.N27_4
