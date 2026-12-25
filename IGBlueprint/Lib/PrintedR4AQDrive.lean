import IGBlueprint.Lib.PrintedR4APathQ

/-!
# The drive under the limit law

The stopped paths under the limit law have the path properties of an integrated drive. The
lifetime is positive and is not attained. The limit path is an adapted drive with ordered force
points for its own filtration.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology Metric InteractingSLE InteractingSLE.StoppedPath
  InteractingSLE.Coupling QuantumZipper
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {nL nR : ℕ} {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {Br : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {M : ℝ≥0 → Ω → ℝ} {σ : ℕ → Ω → ℝ≥0} {κ : ℝ} {z : ℂ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {Q : Measure (SkelObs (DState nL nR))} {Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR)}
  {c : ℕ → SkelObs (DState nL nR) → ℝ≥0} {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)}

/-- The imaginary part read on a stopped path only reads the path up to the time. -/
theorem stateIm_eq {f g : C(ℝ≥0, DState nL nR)} {s : ℝ≥0} (h : ∀ t ≤ s, f t = g t) :
    stateIm z (f, s) = stateIm z (g, s) := by
  unfold stateIm
  rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn (W' := fun r : ℝ => (g (min r.toNNReal s)).1 - (g 0).1)]
  intro r _
  simp only [h _ (min_le_right _ _), h 0 zero_le]

/-- A positive imaginary part on a stopped path does not increase at earlier times. -/
theorem stateIm_anti (hz : 0 < z.im) {f : C(ℝ≥0, DState nL nR)} {s t : ℝ≥0} (hst : s ≤ t)
    (h : 0 < stateIm z (f, t)) : stateIm z (f, t) ≤ stateIm z (f, s) := by
  have hW : Continuous fun r : ℝ => (f (min r.toNNReal t)).1 - (f 0).1 :=
    (continuous_fst.comp (f.continuous.comp
      (continuous_real_toNNReal.min continuous_const))).sub continuous_const
  have hex : ∃ u, IsForwardSol (fun r : ℝ => (f (min r.toNNReal t)).1 - (f 0).1) z t u := by
    by_contra hn
    have h0 : stateIm z (f, t) = 0 := by
      show (fwdMap _ _ _).im = 0
      rw [fwdMap, dif_neg hn, Complex.zero_im]
    exact h.ne' h0
  obtain ⟨u, hu⟩ := hex
  have hst' : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hst
  have hs : stateIm z (f, s) = (u s).im := by
    unfold stateIm
    rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn
      (W' := fun r : ℝ => (f (min r.toNNReal t)).1 - (f 0).1),
      fwdMap_eq hW hz hu ⟨s.coe_nonneg, hst'⟩]
    intro r hr
    have hr' : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
    simp only [min_eq_left hr', min_eq_left (hr'.trans hst)]
  have ht : stateIm z (f, t) = (u t).im := by
    unfold stateIm
    rw [fwdMap_eq hW hz hu ⟨t.coe_nonneg, le_rfl⟩]
  rw [hs, ht]
  exact (im_isForwardSol_le hW hz hu).1 ⟨s.coe_nonneg, hst'⟩ ⟨t.coe_nonneg, le_rfl⟩ hst'

/-- A point of the upper half plane is outside the hull at some positive time before the
lifetime. -/
theorem exists_pos_time_notMem {w : ℝ≥0 → ℝ} {z' : ℝ≥0∞}
    (hw : ContinuousOn w {t | (t : ℝ≥0∞) < z'}) (h0 : 0 < z') (hz : 0 < z.im) :
    ∃ t : ℝ≥0, 0 < t ∧ (t : ℝ≥0∞) < z' ∧ z ∉ fwdHull (fun s : ℝ => w s.toNNReal) t := by
  obtain ⟨s, hs0, hsz⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h0
  have hs : 0 < s := ENNReal.coe_pos.1 hs0
  set W' : ℝ → ℝ := fun r => w (min r.toNNReal s) with hW'
  have hW : Continuous W' := by
    refine hw.comp_continuous (continuous_real_toNNReal.min continuous_const) fun r => ?_
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) hsz
  obtain ⟨T, hT, u, hu⟩ := exists_isForwardSol_small hW hz
  set t : ℝ≥0 := min T.toNNReal s / 2 with ht
  have hm : 0 < min T.toNNReal s := lt_min (Real.toNNReal_pos.2 hT) hs
  have ht0 : 0 < t := half_pos hm
  have htm : t < min T.toNNReal s := half_lt_self hm
  have hts : t < s := htm.trans_le (min_le_right _ _)
  have htT : (min T.toNNReal s : ℝ) ≤ T := by
    refine (min_le_left _ _).trans ?_
    rw [Real.coe_toNNReal T hT.le]
  refine ⟨t, ht0, (ENNReal.coe_lt_coe.2 hts).trans hsz, fun hmem => ?_⟩
  have hu' : IsForwardSol W' z (min T.toNNReal s : ℝ≥0) u :=
    isForwardSol_restrict hu (NNReal.coe_nonneg _) (by rw [NNReal.coe_min] at *; exact htT)
  have hu'' : IsForwardSol (fun r : ℝ => w r.toNNReal) z (min T.toNNReal s : ℝ≥0) u := by
    refine (InteractingSLE.Ito.isForwardSol_iff_of_eqOn (W' := W') (fun r hr => ?_) u).2 hu'
    have hr' : r.toNNReal ≤ s :=
      (Real.toNNReal_le_iff_le_coe.2 hr.2).trans (min_le_right _ _)
    simp only [hW', min_eq_left hr']
  have h := (FwdHolo.mem_compl_fwdHull_iff (W := fun r : ℝ => w r.toNNReal) (z := z)
    t.coe_nonneg).2 ⟨hz, _, NNReal.coe_lt_coe.2 htm, u, hu''⟩
  exact h.2 hmem

variable {x₀ : DState nL nR} {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ}

/-- **The stopped paths under the limit law are those of an integrated drive.** -/
theorem LimitDrive.ae_stopped
    (hL : LimitDrive P X VL VR ζ M σ z ρL ρR x₀ Q Z c Y) (hz : 0 < z.im)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o)) :
    ∀ᵐ y ∂Q, ∀ n, StoppedSLE vL₀ vR₀ ρL ρR (Z n y) (c n y) ∧ 0 < stateIm z (Z n y, c n y) := by
  refine ae_all_iff.2 fun n => ?_
  set S : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)) :=
    {p | StoppedSLE vL₀ vR₀ ρL ρR p.1 (p.2 n) ∧ 0 < stateIm z (p.1, p.2 n)} with hSdef
  have hm : Measurable fun p : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) => (p.1, p.2 n) :=
    measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
  have hS : MeasurableSet S :=
    (hm (measurableSet_stoppedSLE vL₀ vR₀ ρL ρR)).inter
      (measurableSet_lt measurable_const ((measurable_stateIm z).comp hm))
  have h : ∀ᵐ o ∂P, (Y n o, fun k => σ (min k n) o) ∈ S := by
    filter_upwards [hL.stopped n, hL.lt, hL.sol, hI] with o h1 h2 h3 h4
    have hval : ∀ t ≤ σ n o, Y n o t = (X t o, (fun i => VL i t o), fun i => VR i t o) :=
      fun t ht => by
        rw [h1 t, min_eq_left ht, killedState,
          if_pos (lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) (h2 n))]
    show StoppedSLE vL₀ vR₀ ρL ρR (Y n o) (σ (min n n) o) ∧ 0 < stateIm z (Y n o, σ (min n n) o)
    rw [min_self]
    refine ⟨stoppedSLE_of_integrated h4 (h2 n) hval, ?_⟩
    have hX0 : X 0 o = 0 := h4.1
    obtain ⟨u, hu⟩ := h3 n
    have hcont : ContinuousOn (fun t => X t o) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ o} := h4.2.2.2.1
    have hW : Continuous fun r : ℝ => X (min r.toNNReal (σ n o)) o :=
      hcont.comp_continuous (continuous_real_toNNReal.min continuous_const) fun r =>
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) (h2 n)
    have hEq : EqOn (fun r : ℝ => X (min r.toNNReal (σ n o)) o) (fun r : ℝ => X r.toNNReal o)
        (Icc 0 (σ n o : ℝ)) := fun r hr => by
      simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
    have hu' := (InteractingSLE.Ito.isForwardSol_iff_of_eqOn hEq u).2 hu
    have hIm : stateIm z (Y n o, σ n o) = (u (σ n o)).im := by
      unfold stateIm
      rw [InteractingSLE.Ito.fwdMap_congr_of_eqOn
        (W' := fun r : ℝ => X (min r.toNNReal (σ n o)) o),
        fwdMap_eq hW hz hu' ⟨(σ n o).coe_nonneg, le_rfl⟩]
      intro r _
      show (Y n o (min r.toNNReal (σ n o))).1 - (Y n o 0).1 = _
      rw [hval _ (min_le_right _ _), hval 0 zero_le]
      simp only [hX0, sub_zero]
    rw [hIm]
    exact (im_isForwardSol_le hW hz hu').2 _ ⟨(σ n o).coe_nonneg, le_rfl⟩
  refine (ae_of_stopped_law hL.mZ hL.mc hL.mY hL.mσ n (hL.law n) hS h).mono fun y hy => ?_
  have hy' : StoppedSLE vL₀ vR₀ ρL ρR (Z n y) (c (min n n) y)
      ∧ 0 < stateIm z (Z n y, c (min n n) y) := hy
  rwa [min_self] at hy'

/-- **The lifetime under the limit law is positive.** -/
theorem LimitDrive.ae_pos [IsFiniteMeasure P]
    (hL : LimitDrive P X VL VR ζ M σ z ρL ρR x₀ Q Z c Y) (hz : 0 < z.im)
    (h0 : ∀ᵐ o ∂P, M 0 o = 1)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o)) :
    ∀ᵐ y ∂Q, 0 < limLife c y := by
  have hmσ : ∀ J, MeasurableSet {o | σ J o = 0} := fun J => hL.mσ J (measurableSet_singleton 0)
  have hQ : ∀ J, Q {y | c J y = 0} = P {o | σ J o = 0} := by
    intro J
    have hS : MeasurableSet {p : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | p.2 J = 0} :=
      ((measurable_pi_apply J).comp measurable_snd) (measurableSet_singleton 0)
    have h := congrArg (fun μ => μ {p : C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0) | p.2 J = 0}) (hL.law J)
    rw [Measure.map_apply ((hL.mZ J).prodMk (measurable_pi_iff.2 fun k => hL.mc _)) hS,
      Measure.map_apply ((hL.mY J).prodMk (measurable_pi_iff.2 fun k => hL.mσ _)) hS] at h
    have h' : Q {y | c (min J J) y = 0} = doleans P M (σ J) {o | σ (min J J) o = 0} := h
    rw [min_self] at h'
    rw [h', doleans, withDensity_apply _ (hmσ J), ← setLIntegral_one]
    refine setLIntegral_congr_fun_ae (hmσ J) (h0.mono fun o h1 h2 => ?_)
    have h2' : σ J o = 0 := h2
    rw [h2', h1, ENNReal.ofReal_one]
  have hP : P (⋂ J, {o | σ J o = 0}) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hL.lt, hL.exhaust, hI] with o h1 h2 h3 hmem
    have hz0 : (0 : ℝ≥0∞) < ζ o := lt_of_le_of_lt zero_le (h1 0)
    obtain ⟨t, ht0, htz, hth⟩ := exists_pos_time_notMem (w := fun t => X t o) h3.2.2.2.1 hz0 hz
    obtain ⟨n, hn⟩ := h2 t htz hth
    exact (ht0.trans_le hn).ne' (mem_iInter.1 hmem n)
  have hlim : Tendsto (fun J => P {o | σ J o = 0}) atTop (𝓝 0) := by
    rw [← hP]
    refine tendsto_measure_iInter_atTop (fun J => (hmσ J).nullMeasurableSet)
      (fun i j hij o (ho : σ j o = 0) => ?_) ⟨0, measure_ne_top _ _⟩
    exact le_antisymm ((hL.mono o hij).trans ho.le) zero_le
  have hzero : Q (⋂ J, {y | c J y = 0}) = 0 := by
    refine le_antisymm (ge_of_tendsto' hlim fun J => ?_) zero_le
    rw [← hQ J]
    exact measure_mono (iInter_subset _ J)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with y hy
  refine lt_of_le_of_ne zero_le fun h => hy (mem_iInter.2 fun J => ?_)
  have h1 : (c J y : ℝ≥0∞) ≤ 0 := h.symm ▸ le_iSup (fun n => (c n y : ℝ≥0∞)) J
  exact le_antisymm (ENNReal.coe_le_coe.1 h1) zero_le

/-- **The lifetime under the limit law is not attained.** -/
theorem LimitDrive.ae_lt_limLife [IsFiniteMeasure P]
    (hL : LimitDrive P X VL VR ζ M σ z ρL ρR x₀ Q Z c Y) (hz : 0 < z.im)
    (h0 : ∀ᵐ o ∂P, M 0 o = 1)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o)) :
    ∀ᵐ y ∂Q, ∀ n, (c n y : ℝ≥0∞) < limLife c y := by
  obtain ⟨K, hK, hKN, hcover⟩ := exists_compacts_belowThreshold ρL ρR
  have haway : ∀ᵐ y ∂Q, ∀ k m e : ℕ, ∀ t : ℝ≥0, 0 < t → t ≤ m → (t : ℝ≥0∞) = limLife c y →
      (∀ J, 1 / ((e : ℝ) + 1) ≤ stateIm z (Z J y, c J y)) →
      ∀ L ∈ K k, ¬ Tendsto (fun s => limPath Z s y) (𝓝[<] t) (𝓝 L) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun m => ae_all_iff.2 fun e =>
      hL.away (K k) (hK k) (hKN k) m _ (by positivity)
  filter_upwards [haway, hL.consistent, hL.ae_stopped hz hI, hL.ae_pos hz h0 hI]
    with y hy hcons hst hpos N
  refine lt_of_le_of_ne (le_iSup (fun n => (c n y : ℝ≥0∞)) N) fun hN => ?_
  set t := c N y with ht
  have ht0 : 0 < t := by
    rw [← hN] at hpos
    exact ENNReal.coe_pos.1 hpos
  have hcJ : ∀ J, N ≤ J → c J y = t := by
    intro J hJ
    refine le_antisymm (ENNReal.coe_le_coe.1 ?_) (hcons.1 hJ)
    rw [hN]
    exact le_iSup (fun n => (c n y : ℝ≥0∞)) J
  have hδ : 0 < stateIm z (Z N y, t) := (hst N).2
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hδ
  have hJ : ∀ J, 1 / ((e : ℝ) + 1) ≤ stateIm z (Z J y, c J y) := by
    intro J
    refine he.le.trans ?_
    rcases le_total N J with h | h
    · rw [hcJ J h]
      refine le_of_eq (stateIm_eq fun s hs => ?_)
      rw [hcons.2 N J h s, min_eq_left hs]
    · have e1 : stateIm z (Z J y, c J y) = stateIm z (Z N y, c J y) := by
        refine stateIm_eq fun s hs => ?_
        rw [hcons.2 J N h s, min_eq_left hs]
      rw [e1]
      exact stateIm_anti hz (hcons.1 h) hδ
  have hp : Z N y t ∈ belowThreshold ρL ρR := (hst N).1.below t le_rfl
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover hp)
  obtain ⟨m, hm⟩ := exists_nat_ge t
  refine hy k m e t ht0 hm hN hJ _ hk ?_
  refine ((Z N y).continuous.continuousWithinAt (s := Iio t) (x := t)).tendsto.congr' ?_
  refine eventually_mem_nhdsWithin.mono fun s hs => ?_
  exact (limPath_eq hcons (n := N) (le_of_lt hs)).symm

/-! ### The drive -/

/-- The path of the state under the limit law, killed at the lifetime, with the life indicator. -/
def qKilled (Z : ℕ → SkelObs (DState nL nR) → C(ℝ≥0, DState nL nR))
    (c : ℕ → SkelObs (DState nL nR) → ℝ≥0) (t : ℝ≥0) (y : SkelObs (DState nL nR)) :
    DState nL nR × Prop :=
  (killedState (fun s y => (limPath Z s y).1) (fun i s y => (limPath Z s y).2.1 i)
    (fun i s y => (limPath Z s y).2.2 i) (limLife c) t y, (t : ℝ≥0∞) < limLife c y)

theorem measurable_limPath (hZ : ∀ n, Measurable (Z n)) (t : ℝ≥0) :
    Measurable (limPath Z t) := by
  have h : ∀ n, StronglyMeasurable fun y => Z n y t := fun n =>
    ((continuous_eval_const t).measurable.comp (hZ n)).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) h).measurable

theorem measurable_limLife (hc : ∀ n, Measurable (c n)) : Measurable (limLife c) :=
  .iSup fun n => measurable_coe_nnreal_ennreal.comp (hc n)

theorem measurable_qKilled (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n)) (t : ℝ≥0) :
    Measurable (qKilled Z c t) := by
  have hs : MeasurableSet {y | (t : ℝ≥0∞) < limLife c y} :=
    measurableSet_lt measurable_const (measurable_limLife hc)
  refine Measurable.prodMk ?_ (measurableSet_setOf.1 hs)
  exact Measurable.ite hs (measurable_limPath hZ t) measurable_const

/-- The filtration of the drive under the limit law. -/
def qFilt (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (SkelObs (DState nL nR))) where
  seq t := ⨆ s, ⨆ _ : s ≤ t, MeasurableSpace.comap (qKilled Z c s) inferInstance
  mono' _ _ hst := iSup₂_le fun s hs => le_iSup₂_of_le s (hs.trans hst) le_rfl
  le' _ := iSup₂_le fun s _ => (measurable_qKilled hZ hc s).comap_le

theorem measurable_qKilled_qFilt (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n))
    (t : ℝ≥0) : Measurable[qFilt hZ hc t] (qKilled Z c t) :=
  Measurable.of_comap_le (le_iSup₂_of_le t le_rfl le_rfl)

theorem adaptedBefore_qFilt (hZ : ∀ n, Measurable (Z n)) (hc : ∀ n, Measurable (c n))
    {g : DState nL nR → ℝ} (hg : Measurable g) :
    AdaptedBefore (qFilt hZ hc) (limLife c) fun t y => g (limPath Z t y) := by
  intro t A hA
  have hB : MeasurableSet {p : DState nL nR × Prop | p.2 ∧ g p.1 ∈ A} :=
    (measurable_snd (measurableSet_setOf.2 measurable_id)).inter ((hg.comp measurable_fst) hA)
  have e : {y | (t : ℝ≥0∞) < limLife c y ∧ g (limPath Z t y) ∈ A}
      = qKilled Z c t ⁻¹' {p | p.2 ∧ g p.1 ∈ A} := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, qKilled, killedState]
    refine and_congr_right fun h => ?_
    rw [if_pos h]
  rw [e]
  exact measurable_qKilled_qFilt hZ hc t hB

/-- **The limit path is an adapted drive with ordered force points.** -/
theorem LimitDrive.cfDrive
    (hL : LimitDrive P X VL VR ζ M σ z ρL ρR (0, vL₀, vR₀) Q Z c Y) (hz : 0 < z.im)
    (hI : ∀ᵐ o ∂P, IsIntegratedSLEPath κ vL₀ vR₀ ρL ρR (fun t => X t o) (fun i t => VL i t o)
      (fun i t => VR i t o) (fun t => Br t o) (ζ o)) :
    CfDrive Q (qFilt hL.mZ hL.mc) (fun t y => (limPath Z t y).1)
      (fun i t y => (limPath Z t y).2.1 i) (fun i t y => (limPath Z t y).2.2 i) (limLife c) := by
  refine ⟨adaptedBefore_qFilt _ _ measurable_fst,
    fun i => adaptedBefore_qFilt _ _ (g := fun p => p.2.1 i)
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)),
    fun i => adaptedBefore_qFilt _ _ (g := fun p => p.2.2 i)
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)), ?_⟩
  filter_upwards [hL.consistent, hL.start, hL.ae_stopped hz hI] with y hcons hstart hst
  have hc : ContinuousOn (fun t => limPath Z t y) {t : ℝ≥0 | (t : ℝ≥0∞) < limLife c y} := by
    intro t ht
    obtain ⟨n, hn⟩ := lt_limLife_iff.1 ht
    refine (ContinuousAt.congr (Z n y).continuous.continuousAt ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hn] with s hs
    exact (limPath_eq hcons (le_of_lt hs)).symm
  have h0 : limPath Z 0 y = (0, vL₀, vR₀) := by
    rw [limPath_eq hcons (n := 0) zero_le, hstart 0]
  have hord : ∀ t : ℝ≥0, (t : ℝ≥0∞) < limLife c y → limPath Z t y ∈ orderSet nL nR := by
    intro t ht
    obtain ⟨n, hn⟩ := lt_limLife_iff.1 ht
    rw [limPath_eq hcons hn.le]
    exact (hst n).1.order t hn.le
  refine ⟨congrArg Prod.fst h0, continuous_fst.comp_continuousOn hc,
    fun i => ((continuous_apply i).comp
      (continuous_fst.comp continuous_snd)).comp_continuousOn hc,
    fun i => ((continuous_apply i).comp
      (continuous_snd.comp continuous_snd)).comp_continuousOn hc,
    fun t ht i => (hord t ht).2.1 i, fun t ht i => (hord t ht).2.2.1 i⟩

end IGBlueprint.PrintedIV.R4A
