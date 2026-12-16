import IGBlueprint.Chordal
import InteractingSLE.Spec.Sec2.MartingaleFinalFlow

/-!
# Node 2.6: the deterministic part

For a real point `x` above the start of a continuous driver, a complex solution of the centred
forward Loewner flow stays real (Grönwall on the imaginary part), so exposure is the positive real
flow `Alive` of `InteractingSLE.MartChar.RealFlow`. Alive times are open to the right. Hence a
run with a finite lifetime either swallows `x` by then or leaves it exposed at the lifetime
(`swallows_or_exposed`). Node 2.6 then reduces to finite swallowing on an infinite lifetime
(`n2_6_of_core`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N2_6

open IGBlueprint InteractingSLE.MartChar.RealFlow

/-! ### Complex solutions from real points are real -/

theorem abs_im_two_div_le {z : ℂ} {m : ℝ} (hm : 0 < m) (hz : m ≤ ‖z‖) :
    |(2 / z).im| ≤ 2 / m ^ 2 * |z.im| := by
  have hz0 : 0 < ‖z‖ := hm.trans_le hz
  have h1 : (2 / z).im = -(2 * z.im) / ‖z‖ ^ 2 := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq]
    norm_num
    all_goals ring
  rw [h1, abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℝ) < ‖z‖ ^ 2),
    div_le_iff₀ (by positivity)]
  have h2 : m ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hm.le hz 2
  have h3 : 2 / m ^ 2 * |z.im| * ‖z‖ ^ 2 = 2 * |z.im| * (‖z‖ ^ 2 / m ^ 2) := by ring
  rw [h3]
  have h4 : 1 ≤ ‖z‖ ^ 2 / m ^ 2 := (one_le_div (by positivity)).2 h2
  nlinarith [abs_nonneg z.im]

theorem im_eq_zero_of_isForwardSol {w : ℝ → ℝ} {x v : ℝ} (hv : 0 ≤ v) {u : ℝ → ℂ}
    (hu : QuantumZipper.IsForwardSol w (x : ℂ) v u) : ∀ s ∈ Icc 0 v, (u s).im = 0 := by
  obtain ⟨hc, hsol⟩ := hu
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hv)
    (continuous_norm.comp_continuousOn hc)
  have hm0 : 0 < ‖u s₀‖ := norm_pos_iff.2 (hsol s₀ hs₀).1
  have hmle : ∀ s ∈ Icc 0 v, ‖u s₀‖ ≤ ‖u s‖ := fun s hs => hmin hs
  set g : ℝ → ℂ := fun s => 2 / u (projIcc 0 v hv s) with hg
  have hgc : Continuous g := by
    have hu' : Continuous fun s => u (projIcc 0 v hv s) :=
      hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun s => (projIcc 0 v hv s).2)
    exact continuous_const.div hu' fun s => (hsol _ (projIcc 0 v hv s).2).1
  have hgeq : ∀ s ∈ Icc 0 v, g s = 2 / u s := fun s hs => by
    simp only [hg, projIcc_of_mem hv hs]
  set G : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, g s with hG
  have hGu : ∀ t ∈ Icc 0 v, (u t).im = (G t).im := fun t ht => by
    rw [(hsol t ht).2]
    have : ∫ s in (0 : ℝ)..t, 2 / u s = G t := intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le ht.1] at hs
      exact (hgeq s ⟨hs.1, hs.2.trans ht.2⟩).symm
    rw [this]
    simp
  have hGd : ∀ t, HasDerivAt (fun t => (G t).im) (g t).im t := fun t => by
    have h1 := (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun t => (G t).im)
    (f' := fun t => (g t).im) (K := 2 / ‖u s₀‖ ^ 2) (a := 0) (b := v)
    (fun t _ => (hGd t).continuousAt.continuousWithinAt)
    (fun t _ => (hGd t).hasDerivWithinAt)
    (by simp [hG])
    (fun t ht => by
      have ht' : t ∈ Icc 0 v := ⟨ht.1, ht.2.le⟩
      simp only [Real.norm_eq_abs]
      rw [hgeq t ht', ← hGu t ht']
      exact abs_im_two_div_le hm0 (hmle t ht'))
  intro s hs
  rw [hGu s hs]
  exact hz s hs

/-! ### Exposure is the positive real flow -/

theorem alive_of_isForwardSol {w : ℝ → ℝ} {x v : ℝ} (hv : 0 ≤ v) (hx : w 0 < x) {u : ℝ → ℂ}
    (hu : QuantumZipper.IsForwardSol w (x : ℂ) v u) : Alive w x v := by
  have him := im_eq_zero_of_isForwardSol hv hu
  obtain ⟨hc, hsol⟩ := hu
  have hreal : ∀ s ∈ Icc 0 v, u s = ((u s).re : ℂ) := fun s hs =>
    Complex.ext (by simp) (by simp [him s hs])
  have hXc : ContinuousOn (fun s => (u s).re) (Icc 0 v) := Complex.continuous_re.comp_continuousOn hc
  have hne : ∀ s ∈ Icc 0 v, (u s).re ≠ 0 := fun s hs h0 => by
    have := (hsol s hs).1
    rw [hreal s hs, h0, Complex.ofReal_zero] at this
    exact this rfl
  have hX0 : 0 < (u 0).re := by
    have h := (hsol 0 ⟨le_rfl, hv⟩).2
    rw [intervalIntegral.integral_same, add_zero] at h
    rw [h]
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hpos : ∀ s ∈ Icc 0 v, 0 < (u s).re := fun s hs => by
    by_contra hle
    push_neg at hle
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1 (hXc.mono (Icc_subset_Icc_right hs.2))
      ⟨hle, hX0.le⟩
    exact hne r ⟨hr.1, hr.2.trans hs.2⟩ hr0
  refine ⟨fun s => (u s).re, hXc, fun t ht => ⟨hpos t ht, ?_⟩⟩
  have hI : ∫ s in (0 : ℝ)..t, 2 / u s = ((∫ s in (0 : ℝ)..t, 2 / (u s).re : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    show 2 / u s = (((2 / (u s).re : ℝ)) : ℂ)
    conv_lhs => rw [hreal s ⟨hs.1, hs.2.trans ht.2⟩]
    simp
  have h := congrArg Complex.re (hsol t ht).2
  rw [hI] at h
  simpa using h

theorem isForwardSol_of_alive {w : ℝ → ℝ} {x v : ℝ} (h : Alive w x v) :
    ∃ u, QuantumZipper.IsForwardSol w (x : ℂ) v u := by
  obtain ⟨X, hXc, hX⟩ := h
  refine ⟨fun s => (X s : ℂ), Complex.continuous_ofReal.comp_continuousOn hXc, fun t ht => ?_⟩
  refine ⟨Complex.ofReal_ne_zero.2 (hX t ht).1.ne', ?_⟩
  have hI : ∫ s in (0 : ℝ)..t, 2 / (X s : ℂ) = ((∫ s in (0 : ℝ)..t, 2 / X s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show 2 / (X s : ℂ) = ((2 / X s : ℝ) : ℂ)
    simp
  show (X t : ℂ) = (x : ℂ) - (w t : ℂ) + ∫ s in (0 : ℝ)..t, 2 / (X s : ℂ)
  rw [hI, (hX t ht).2, Complex.ofReal_add, Complex.ofReal_sub]

/-- Alive times are open to the right. -/
theorem alive_extend {w : ℝ → ℝ} (hw : Continuous w) {y s : ℝ} (hs : 0 ≤ s) (h : Alive w y s) :
    ∃ δ > 0, Alive w y (s + δ) := by
  obtain ⟨n, hn⟩ := (alive_iff_regFlow hw hs).1 h
  set ε : ℝ := 1 / ((n : ℝ) + 1) / 2 with hεdef
  have hn1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hε : 0 < ε := by positivity
  have hεlt : ε < 1 / ((n : ℝ) + 1) := by rw [hεdef]; linarith
  have hc : ∀ r ∈ Icc 0 s, 1 / ((n : ℝ) + 1) ≤ cflow w y r := fun r hr => by
    rw [cflow_eq_regFlow hw hn1 hn hr]
    exact hn r hr
  have heq := (h.isPosSol hw).eqOn_regFlow hw hε hs fun r hr => hεlt.le.trans (hc r hr)
  have hXs : ε < regFlow w ε y s := by
    rw [heq ⟨hs, le_rfl⟩]
    exact hεlt.trans_le (hc s ⟨hs, le_rfl⟩)
  have hev : ∀ᶠ r in 𝓝[Ici 0] s, ε < regFlow w ε y r :=
    Filter.Tendsto.eventually_const_lt hXs (continuousOn_regFlow hw hε y s hs)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ / 2, by positivity, _, isPosSol_regFlow hw hε fun r hr => ?_⟩
  rcases le_or_gt r s with hrs | hrs
  · rw [heq ⟨hr.1, hrs⟩]
    exact hεlt.le.trans (hc r ⟨hr.1, hrs⟩)
  · refine (hball ⟨?_, hr.1⟩).le
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [hr.2]

/-! ### Swallowed or exposed at a finite lifetime -/

theorem exposed_iff_alive (a : Drive) (_hW : Continuous a.W) {x : ℝ} (hx : a.W 0 < x)
    (v : ℝ≥0) : a.exposed x v ↔ Alive a.realDriver x v := by
  have hx' : a.realDriver 0 < x := by
    show a.W (0 : ℝ).toNNReal < x
    rw [Real.toNNReal_zero]
    exact hx
  constructor
  · rintro ⟨u, hu⟩
    exact alive_of_isForwardSol v.2 hx' hu
  · exact isForwardSol_of_alive

theorem exposed_mono (a : Drive) {x : ℝ} {v v' : ℝ≥0} (h : a.exposed x v) (hv : v' ≤ v) :
    a.exposed x v' := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨u, hc.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hv)),
    fun t ht => hu t ⟨ht.1, ht.2.trans (NNReal.coe_le_coe.2 hv)⟩⟩

/-- **The deterministic dichotomy.** With a continuous driver and `x` above its start, a finite
lifetime either swallows `x` by then or leaves `x` exposed at the lifetime. -/
theorem swallows_or_exposed (a : Drive) (hW : Continuous a.W) {x : ℝ} (hx : a.W 0 < x)
    (hl : a.life < ⊤) : (∃ t, a.swallows x t) ∨ a.exposed x a.life.toNNReal := by
  have hwc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hE := exposed_iff_alive a hW hx
  by_cases hL : a.exposed x a.life.toNNReal
  · exact Or.inr hL
  left
  set S : Set ℝ≥0 := {v | ¬ a.exposed x v} with hSdef
  have hSne : S.Nonempty := ⟨_, hL⟩
  set τ := sInf S with hτ
  have hbelow : ∀ v, v < τ → a.exposed x v := fun v hv => by
    by_contra hnv
    exact absurd (csInf_le (OrderBot.bddBelow S) hnv) (not_le.2 hv)
  have hnot : ¬ a.exposed x τ := by
    intro hτe
    obtain ⟨δ, hδ, hδa⟩ := alive_extend hwc τ.2 ((hE τ).1 hτe)
    have hδe : a.exposed x (τ + δ.toNNReal) := by
      refine (hE _).2 ?_
      rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le]
      exact hδa
    have hlt : τ < τ + δ.toNNReal := lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ)
    obtain ⟨v, hvS, hv⟩ := exists_lt_of_csInf_lt hSne hlt
    exact hvS (exposed_mono a hδe hv.le)
  have h0 : a.exposed x 0 := by
    refine (hE 0).2 (alive_of_forall_lt hwc le_rfl fun s hs => ?_)
    have : s = 0 := le_antisymm hs.2 hs.1
    rw [this]
    show a.W (0 : ℝ).toNNReal < x
    rw [Real.toNNReal_zero]
    exact hx
  refine ⟨τ, ?_⟩
  unfold Drive.swallows
  refine ⟨fun h => hnot (h ▸ h0), ?_, hnot, hbelow⟩
  have hτL : τ ≤ a.life.toNNReal := csInf_le (OrderBot.bddBelow S) hL
  calc (τ : ℝ≥0∞) ≤ (a.life.toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.2 hτL
    _ = a.life := ENNReal.coe_toNNReal hl.ne

/-! ### Reduction of node 2.6 -/

theorem measurable_driveObs : Measurable (fun a : Drive =>
    (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)))) :=
  fun _ hs => ⟨_, hs, rfl⟩

theorem measurable_stageObs : Measurable (fun a : Stage =>
    (a.toDrive, a.η, decide (Continuous a.η))) :=
  fun _ hs => ⟨_, hs, rfl⟩

/-- Regular samples: continuous driver started at `0`. -/
def Good : Set Stage :=
  {a | decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) = true ∧ a.W 0 = 0}

theorem measurableSet_good : MeasurableSet Good := by
  have hD : Measurable fun a : Stage => a.toDrive := measurable_fst.comp measurable_stageObs
  have h1 : Measurable fun a : Stage => decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_driveObs.comp hD)))
  have h2 : Measurable fun a : Stage => a.W 0 :=
    (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_driveObs.comp hD))
  exact (h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton 0))

theorem ae_good {q : ℝ} {w : Word} {ν : Measure Stage} (hS : IsStageLaw q w ν) :
    ∀ᵐ a ∂ν, a ∈ Good := by
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hEv⟩, hfg⟩, ⟨-, rfl⟩⟩ := hS
  obtain ⟨-, hevo⟩ := hEv
  have hω : ∀ᵐ ω ∂e.law, X ω ∈ Good := by
    filter_upwards [hfg, hevo.2.2.2.2] with ω hfg' hpath'
    exact ⟨decide_eq_true ⟨hfg'.1.1, hfg'.1.2.1⟩, hpath'.1⟩
  rw [ae_iff]
  show (e.law.map X) Goodᶜ = 0
  rw [Measure.map_apply_of_aemeasurable hXm.aemeasurable measurableSet_good.compl]
  exact ae_iff.1 hω

/-- **Node 2.6 from finite swallowing on an infinite lifetime.** -/
theorem n2_6_of_core {q : ℝ} {w : Word} {ν : Measure Stage} (hS : IsStageLaw q w ν)
    {x : ℝ} (hx0 : 0 ≤ x)
    (hcore : ∀ᵐ a ∂ν, a.life = ⊤ → x ≠ 0 → ∃ t, a.toDrive.swallows x t) :
    ∀ᵐ a ∂ν, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) := by
  filter_upwards [ae_good hS, hcore] with a ha hc
  by_cases hx : x = 0
  · exact Or.inl hx
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
  have hWc : Continuous a.W := (of_decide_eq_true ha.1).1
  by_cases hl : a.life = ⊤
  · exact Or.inr (Or.inl (hc hl hx))
  · have hlt : a.life < ⊤ := lt_top_iff_ne_top.2 hl
    have hW0 : a.toDrive.W 0 < x := by
      show a.W 0 < x
      rw [ha.2]
      exact hxpos
    rcases swallows_or_exposed a.toDrive hWc hW0 hlt with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hlt, h⟩)

theorem sites_right_nonneg {w : Word} (hw : w.ordered) {x : ℝ} (hx : x ∈ w.sites .right) :
    0 ≤ x := by
  obtain ⟨b, hb⟩ := hx
  have hb' : (x, b) ∈ w.right := hb
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hb'
  have h := hw.2.2.2 i
  have hxi : w.xR i = x := by
    show (w.right.get i).1 = x
    rw [hi]
  rw [← hxi]
  exact h

/-- Node 2.6 with its frozen hypotheses, from the existence of the stage law and the core. -/
theorem n2_6_reduced (q : ℝ) (w : Word) (hw : w.ready) (x : ℝ) (hx : IsGreatest (w.sites .right) x)
    (hS : IsStageLaw q w (stageLaw q w))
    (hcore : ∀ᵐ a ∂stageLaw q w, a.life = ⊤ → x ≠ 0 → ∃ t, a.toDrive.swallows x t) :
    ∀ᵐ a ∂stageLaw q w, x = 0 ∨ (∃ t, a.toDrive.swallows x t) ∨
      (a.life < ⊤ ∧ a.toDrive.exposed x a.life.toNNReal) :=
  n2_6_of_core hS (sites_right_nonneg hw.1 hx.1) hcore

end IGBlueprint.Lib.N2_6
