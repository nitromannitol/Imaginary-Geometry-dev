import IGBlueprint.Lib.N21_2FinFiber
import IGBlueprint.Lib.N21_2FinKnown

/-! # Node 21.2: the past of the ray at a stopping time, read through countably many numbers

`obs θ r` lists the inward path stopped at `θ` at the rational times. `recOf` recovers the radial
record from it, and `decObs` recovers it from the plane record. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N20_0 N21_3

/-! ## The continuous lift of an angle -/

/-- The increment of the angle of a path on the circle, over the `N`-th uniform partition. -/
def liftSum (c : ℝ → ℂ) (s t : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (c (s + (t - s) * ((i + 1 : ℕ) / N)) / c (s + (t - s) * (i / N))).arg

/-- The increment of the angle of a path on the circle. -/
def liftInc (c : ℝ → ℂ) (s t : ℝ) : ℝ := limUnder atTop (liftSum c s t)

theorem measurable_liftInc (s t : ℝ) : Measurable fun c : ℝ → ℂ => liftInc c s t := by
  have h : ∀ N : ℕ, Measurable fun c : ℝ → ℂ => liftSum c s t N := fun N => by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have h1 : Measurable fun c : ℝ → ℂ => c (s + (t - s) * ((i + 1 : ℕ) / N)) := measurable_pi_apply _
    have h2 : Measurable fun c : ℝ → ℂ => c (s + (t - s) * (i / N)) := measurable_pi_apply _
    exact Complex.measurable_arg.comp (h1.div h2)
  exact (StronglyMeasurable.limUnder fun N => (h N).stronglyMeasurable).measurable

theorem liftInc_cis {u : ℝ → ℝ} (hu : Continuous u) (s t : ℝ) :
    liftInc (fun r => cis (u r)) s t = u t - u s := by
  have hK : IsCompact (uIcc s t) := isCompact_uIcc
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hu.continuousOn)
    π Real.pi_pos
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, s + (t - s) * x ∈ uIcc s t := fun x hx => by
    rcases le_total s t with hst | hst
    · rw [uIcc_of_le hst]
      constructor <;> nlinarith [hx.1, hx.2]
    · rw [uIcc_of_ge hst]
      constructor <;> nlinarith [hx.1, hx.2]
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|t - s| / δ)
  filter_upwards [eventually_gt_atTop N₀] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsmall : |t - s| / N < δ := by
    rw [div_lt_iff₀ hNpos, mul_comm]
    rw [div_lt_iff₀ hδ] at hN₀
    exact hN₀.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN.le) hδ.le)
  have hstep : ∀ i ∈ Finset.range N,
      (cis (u (s + (t - s) * ((i + 1 : ℕ) / N))) / cis (u (s + (t - s) * (i / N)))).arg =
        u (s + (t - s) * ((i + 1 : ℕ) / N)) - u (s + (t - s) * ((i : ℕ) / N)) := fun i hi => by
    have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hi
    have h1 : ((i + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hNpos]; push_cast; exact hiN⟩
    have h2 : ((i : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hNpos]; linarith⟩
    have h3 := h _ (hmem _ h1) _ (hmem _ h2) (by
      rw [Real.dist_eq]
      have e : s + (t - s) * (((i + 1 : ℕ) : ℝ) / N) - (s + (t - s) * (((i : ℕ) : ℝ) / N)) = (t - s) / N := by
        push_cast; ring
      rw [e, abs_div, abs_of_pos hNpos]; exact hsmall)
    rw [Real.dist_eq, abs_lt] at h3
    have e2 : cis (u (s + (t - s) * ((i + 1 : ℕ) / N))) / cis (u (s + (t - s) * (i / N))) =
        cis (u (s + (t - s) * ((i + 1 : ℕ) / N)) - u (s + (t - s) * ((i : ℕ) / N))) := by
      unfold cis
      rw [← Complex.exp_sub]
      congr 1
      push_cast; ring
    rw [e2]
    exact N21_2FinK.arg_cis ⟨h3.1, h3.2.le⟩
  show _ = liftSum _ s t N
  unfold liftSum
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun i : ℕ => u (s + (t - s) * ((i : ℕ) / N)))]
  rw [div_self hNpos.ne']
  simp

/-! ## The observations -/

/-- The stopping time and the stopped path at the rational times. -/
abbrev Obs := ℝ≥0 × (ℚ → ℝ) × (ℚ → ℝ)

def obs (θ : ℝ≥0) (r : Radial) : Obs :=
  (θ, fun j => r.W (min θ (j : ℝ).toNNReal), fun j => r.V 0 (min θ (j : ℝ).toNNReal))

/-- The rational approximations of a time from below. -/
def ratBelow (n : ℕ) (u : ℝ≥0) : ℚ := (⌊u * (2 : ℝ≥0) ^ n⌋₊ : ℚ) / 2 ^ n

theorem tendsto_ratBelow (u : ℝ≥0) : Tendsto (fun n => ((ratBelow n u : ℚ) : ℝ).toNNReal) atTop (𝓝 u) := by
  refine (tendsto_dyad u).congr fun n => ?_
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (by unfold ratBelow; positivity)]
  unfold dyad ratBelow
  push_cast
  rfl

/-- The path read from its values at the rational times. -/
def pathOf (f : ℚ → ℝ) (u : ℝ≥0) : ℝ := limUnder atTop fun n => f (ratBelow n u)

theorem measurable_pathOf (u : ℝ≥0) : Measurable fun f : ℚ → ℝ => pathOf f u :=
  (StronglyMeasurable.limUnder fun n =>
    (measurable_pi_apply (ratBelow n u)).stronglyMeasurable).measurable

theorem pathOf_eq {w : ℝ≥0 → ℝ} (hw : Continuous w) (θ u : ℝ≥0) :
    pathOf (fun j => w (min θ (j : ℝ).toNNReal)) u = w (min θ u) :=
  ((hw.tendsto _).comp (tendsto_const_nhds.min (tendsto_ratBelow u))).limUnder_eq

/-- The radial record recovered from the observations. -/
def recOf (ρ : ℝ) (y : Obs) : RadRecord :=
  (y.1, (fun u => pathOf y.2.1 u, fun i u => if i = 0 then pathOf y.2.2 u else 0, ⊤),
    CircleWord.reciprocal (liminf (fun n => y.2.1 (ratBelow n y.1)) atTop)
      (liminf (fun n => y.2.2 (ratBelow n y.1)) atTop) ρ)

theorem measurable_recOf (ρ : ℝ) : Measurable (recOf ρ) := by
  have hr : ∀ n : ℕ, Measurable fun y : Obs => ratBelow n y.1 := fun n => by
    have h1 : Measurable fun u : ℝ≥0 => ⌊u * (2 : ℝ≥0) ^ n⌋₊ := Nat.measurable_floor.comp (measurable_id.mul_const _)
    exact (measurable_from_top (f := fun k : ℕ => (k : ℚ) / 2 ^ n)).comp (h1.comp measurable_fst)
  have he : ∀ n : ℕ, ∀ {f : Obs → ℚ → ℝ}, Measurable f → Measurable fun y : Obs => f y (ratBelow n y.1) := by
    intro n f hf
    exact (measurable_from_prod_countable_right (f := fun x : ℚ × (ℚ → ℝ) => x.2 x.1)
      fun j => measurable_pi_apply j).comp ((hr n).prodMk hf)
  refine measurable_fst.prodMk (((Measurable.of_eval fun u => (measurable_pathOf u).comp measurable_snd.fst).prodMk
    ((Measurable.of_eval fun i => Measurable.of_eval fun u => ?_).prodMk measurable_const)).prodMk ?_)
  · by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact (measurable_pathOf u).comp measurable_snd.snd
    · simp only [hi, ite_false]; exact measurable_const
  · exact (measurable_reciprocalWord ρ).comp ((Measurable.liminf fun n => he n measurable_snd.fst).prodMk
      (Measurable.liminf fun n => he n measurable_snd.snd))

/-- The record of an inward path from a reciprocal word is recovered from the observations. -/
theorem recOf_obs {r : Radial} (hr : r ∈ N21_3.Cset) (hl : r.life = ⊤) (hV : ∀ i ≠ 0, r.V i = fun _ => 0)
    (w v ρ : ℝ) (θ : ℝ≥0) : recOf ρ (obs θ r) = r.record (CircleWord.reciprocal w v ρ) θ := by
  have hlim : ∀ {f : ℝ≥0 → ℝ}, Continuous f →
      liminf (fun n => f (min θ ((ratBelow n θ : ℚ) : ℝ).toNNReal)) atTop = f θ := fun {f} hf => by
    have h := (hf.tendsto _).comp ((tendsto_const_nhds (x := θ)).min (tendsto_ratBelow θ))
    rw [min_self] at h
    exact h.liminf_eq
  unfold recOf obs Radial.record Radial.past
  simp only []
  rw [hlim hr.1, hlim (hr.2 0)]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) rfl)
  · funext u; exact pathOf_eq hr.1 θ u
  · funext i u
    show (if i = 0 then pathOf _ u else 0) = r.V i (min θ u)
    by_cases hi : i = 0
    · rw [ite_eq_left hi, hi]; exact pathOf_eq (hr.2 0) θ u
    · rw [ite_eq_right hi, hV i hi]
  · show (⊤ : ℝ≥0∞) = if r.life ≤ (θ : ℝ≥0∞) then r.life else ⊤
    rw [hl]; simp

/-! ## Decoding the plane record -/

/-- The record at an earlier time. -/
def stopRec (ρ s : ℝ) (z : PlaneRecord) : PlaneRecord :=
  (s, fun t => z.2.1 (min t s), CircleWord.reciprocal (-(z.2.1 s).1.arg)
    (-(z.2.1 s).1.arg - (z.2.1 s).2.1) ρ)

theorem measurable_stopRec (ρ s : ℝ) : Measurable (stopRec ρ s) := by
  have h1 : Measurable fun z : PlaneRecord => z.2.1 s := (measurable_pi_apply s).comp measurable_snd.fst
  have h2 : Measurable fun z : PlaneRecord => -(z.2.1 s).1.arg := (Complex.measurable_arg.comp h1.fst).neg
  exact measurable_const.prodMk ((Measurable.of_eval fun t =>
    (measurable_pi_apply (min t s)).comp measurable_snd.fst).prodMk
      ((measurable_reciprocalWord ρ).comp (h2.prodMk (h2.sub h1.snd.fst))))

theorem stopRec_eq (e : PlaneRay) (ρ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    stopRec ρ s (e.record ρ t) = e.record ρ s := by
  unfold stopRec PlaneRay.record PlaneRay.past PlaneRay.initial PlaneRay.v PlaneRay.w
  simp only [min_eq_left hst]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext u
  simp only [min_eq_left ((min_le_right u s).trans hst)]

/-- The observations of the inward path, read from the plane record. -/
def decObs (s : ℝ) (z : PlaneRecord) : Obs :=
  ((z.1 - s).toNNReal,
    fun j => -(z.2.1 s).1.arg - liftInc (fun t => (z.2.1 t).1) s (s + (j : ℝ).toNNReal),
    fun j => -(z.2.1 s).1.arg - liftInc (fun t => (z.2.1 t).1) s (s + (j : ℝ).toNNReal) -
      (z.2.1 (s + (j : ℝ).toNNReal)).2.1)

theorem measurable_decObs (s : ℝ) : Measurable (decObs s) := by
  have h1 : ∀ t : ℝ, Measurable fun z : PlaneRecord => z.2.1 t := fun t =>
    (measurable_pi_apply t).comp measurable_snd.fst
  have h2 : Measurable fun z : PlaneRecord => -(z.2.1 s).1.arg := (Complex.measurable_arg.comp (h1 s).fst).neg
  have h3 : Measurable fun z : PlaneRecord => fun t => (z.2.1 t).1 := Measurable.of_eval fun t => (h1 t).fst
  have h4 : ∀ j : ℚ, Measurable fun z : PlaneRecord =>
      -(z.2.1 s).1.arg - liftInc (fun t => (z.2.1 t).1) s (s + (j : ℝ).toNNReal) := fun j =>
    h2.sub ((measurable_liftInc s _).comp h3)
  exact (measurable_fst.sub_const s).real_toNNReal.prodMk ((Measurable.of_eval h4).prodMk
    (Measurable.of_eval fun j => (h4 j).sub (h1 _).snd.fst))

theorem decObs_eq {e : PlaneRay} (hU : Continuous e.U) (ρ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    decObs s (e.record ρ t) = obs (t - s).toNNReal (e.inward s) := by
  have hmin : ∀ j : ℚ, min (s + ((j : ℝ).toNNReal : ℝ)) t = s + (min (t - s).toNNReal (j : ℝ).toNNReal : ℝ≥0) := by
    intro j
    rw [NNReal.coe_min, Real.coe_toNNReal _ (sub_nonneg.2 hst), min_comm, ← min_add_add_left, add_sub_cancel]
  have hL : ∀ j : ℚ, liftInc (fun u => cis (e.U (min u t))) s (s + (j : ℝ).toNNReal) =
      e.U (s + (min (t - s).toNNReal (j : ℝ).toNNReal : ℝ≥0)) - e.U s := fun j => by
    rw [liftInc_cis (u := fun u => e.U (min u t)) (hU.comp (continuous_id.min continuous_const)),
      min_eq_left hst, hmin]
  have hW : ∀ j : ℚ, -(cis (e.U (min s t))).arg - liftInc (fun u => cis (e.U (min u t))) s (s + (j : ℝ).toNNReal) =
      (e.inward s).W (min (t - s).toNNReal (j : ℝ).toNNReal) := fun j => by
    rw [hL, min_eq_left hst]; rfl
  refine Prod.ext rfl (Prod.ext (funext hW) (funext fun j => ?_))
  show -(cis (e.U (min s t))).arg - liftInc (fun u => cis (e.U (min u t))) s (s + (j : ℝ).toNNReal) -
    e.X (min (s + (j : ℝ).toNNReal) t) = (e.inward s).V 0 (min (t - s).toNNReal (j : ℝ).toNNReal)
  rw [hW, hmin]
  rfl

/-- The plane record recovered from the record at `s` and the observations. -/
theorem recGlue_obs {e : PlaneRay} (he : FineRay e) (hc : e ∈ planeCont) (ρ : ℝ) {s t : ℝ} (hst : s ≤ t) :
    recGlue ρ s (e.record ρ s, recOf ρ (obs (t - s).toNNReal (e.inward s))) = e.record ρ t := by
  have hV : ∀ i ≠ 0, (e.inward s).V i = fun _ => 0 := fun i hi => by
    funext u
    show (if i = 0 then _ else (0 : ℝ)) = 0
    rw [ite_eq_right hi]
  rw [recOf_obs (inward_mem_Cset hc s) rfl hV 0 0 ρ, recGlue_eq he]
  congr 1
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring

end IGBlueprint.Lib.N21_2Fin
