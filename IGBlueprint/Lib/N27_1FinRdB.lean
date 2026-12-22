import IGBlueprint.Lib.N27_1FinRdA
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinFam

/-!
# Node 27.1: Borel readings of a maximal ray

`mesh`: a continuous argument along a compact time interval is the limit of sums of principal
arguments of quotients. `exists_read`: the set of live times, the logarithmic path and the normalized
arguments of its secants are jointly Borel in the ray and the times, on all rays which satisfy the
almost sure conditions `Fine` and have continuous coordinates.
-/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N22_1Fin (Good onGood onGood_eq measurable_onGood)

theorem arg_eq_of {x : ℝ} {w : ℂ} (h : ArgOf x w) (hx : |x| < π) : w.arg = x := by
  obtain ⟨n, hn⟩ := argOf_diff (argOf_arg h.1) h
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  have h3 := abs_lt.1 hx
  have hf : fullTurn = 2 * π := rfl
  rw [hf] at hn
  have h4 : (-1 : ℝ) < n := by
    by_contra h5
    have := mul_le_mul_of_nonneg_right (not_lt.1 h5) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith [h3.2]
  have h5 : (n : ℝ) < 1 := by
    by_contra h6
    have := mul_le_mul_of_nonneg_right (not_lt.1 h6) (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith [h3.1]
  have h6 : (-1 : ℤ) < n := by exact_mod_cast h4
  have h7 : n < (1 : ℤ) := by exact_mod_cast h5
  have h8 : n = 0 := by omega
  rw [h8] at hn
  simp only [Int.cast_zero, zero_mul] at hn
  linarith

theorem argOf_div' {a b : ℝ} {z w : ℂ} (ha : ArgOf a z) (hb : ArgOf b w) : ArgOf (a - b) (z / w) := by
  have h1 : ArgOf (-b) w⁻¹ := by
    refine ⟨inv_ne_zero hb.1, ?_⟩
    conv_lhs => rw [hb.2]
    have h2 : cis (-b) = (cis b)⁻¹ := by
      unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [mul_inv, h2, norm_inv]; push_cast; rfl
  have h := N27_2.arg_mul ha h1
  rwa [← sub_eq_add_neg, ← div_eq_mul_inv] at h

/-- the points of a regular mesh -/
def meshPt (a l : ℝ) (N i : ℕ) : ℝ := a + i * (l / N)

/-- The increment of a continuous argument is the limit of the sums of principal arguments. -/
theorem mesh {a l : ℝ} (hl : 0 ≤ l) {θ : ℝ → ℝ} {w : ℝ → ℂ} (hθ : ContinuousOn θ (Icc a (a + l)))
    (h : ∀ u ∈ Icc a (a + l), ArgOf (θ u) (w u)) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, (w (meshPt a l N (i + 1)) / w (meshPt a l N i)).arg) atTop
      (𝓝 (θ (a + l) - θ a)) := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hθ) π Real.pi_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (l / δ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (N₀ + 1)] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos N₀).trans_le hN
  have hstep : l / N < δ := by
    rw [div_lt_iff₀ hN0, ← div_lt_iff₀' hδ]
    exact hN₀.trans (by exact_mod_cast Nat.lt_of_succ_le hN)
  have hs0 : 0 ≤ l / N := div_nonneg hl hN0.le
  have hmem : ∀ i ≤ N, meshPt a l N i ∈ Icc a (a + l) := fun i hi => by
    have h1 : (i : ℝ) * (l / N) ≤ N * (l / N) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hs0
    rw [mul_div_cancel₀ _ hN0.ne'] at h1
    exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hs0), add_le_add le_rfl h1⟩
  have hterm : ∀ i ∈ Finset.range N, (w (meshPt a l N (i + 1)) / w (meshPt a l N i)).arg =
      θ (meshPt a l N (i + 1)) - θ (meshPt a l N i) := fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have h1 := hmem (i + 1) hi'
    have h2 := hmem i hi'.le
    refine arg_eq_of (argOf_div' (h _ h1) (h _ h2)) ?_
    have h3 := hu _ h1 _ h2 (by
      rw [Real.dist_eq]
      unfold meshPt
      push_cast
      rw [show a + ((i : ℝ) + 1) * (l / N) - (a + i * (l / N)) = l / N by ring, abs_of_nonneg hs0]
      exact hstep)
    rwa [Real.dist_eq] at h3
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun i => θ (meshPt a l N i))]
  unfold meshPt
  rw [mul_div_cancel₀ _ hN0.ne', Nat.cast_zero, zero_mul, add_zero]

/-- dyadic approximation of a time from below -/
def dy (m : ℕ) (j : ℤ) : ℝ := j / 2 ^ m

theorem dy_le (m : ℕ) (t : ℝ) : dy m ⌊t * 2 ^ m⌋ ≤ t := by
  unfold dy
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem dy_tendsto (t : ℝ) : Tendsto (fun m : ℕ => dy m ⌊t * 2 ^ m⌋) atTop (𝓝 t) := by
  have h : Tendsto (fun m : ℕ => t - (1 / 2 : ℝ) ^ m) atTop (𝓝 (t - 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_sub t
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun m => ?_) fun m => dy_le m t
  show t - (1 / 2 : ℝ) ^ m ≤ dy m ⌊t * 2 ^ m⌋
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  unfold dy
  rw [le_div_iff₀ hp, sub_mul, ← mul_pow]
  norm_num
  linarith [Int.lt_floor_add_one (t * 2 ^ m)]

variable {V : Window} {γ : Ray}

/-- The rays on which the readings are correct. -/
structure Nice (V : Window) (γ : Ray) : Prop where
  fine : Fine V γ
  good : ∀ n, γ n ∈ Good

theorem Nice.tipped (h : Nice V γ) {n : ℕ} {t : ℝ} (ht : t ≤ Ray.endTime V γ n) : Tipped t (γ n) :=
  ⟨h.good n, (h.fine.walks.geo n).1, ((h.fine.walks.geo n).2.2.2 t ht).2.1⟩

theorem lim_meas {X : Type} [MeasurableSpace X] {f : ℕ → X → ℂ} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => limUnder atTop fun n => f n x :=
  (StronglyMeasurable.limUnder fun n => (hf n).stronglyMeasurable).measurable

theorem lim_measR {X : Type} [MeasurableSpace X] {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => limUnder atTop fun n => f n x :=
  (StronglyMeasurable.limUnder fun n => (hf n).stronglyMeasurable).measurable

/-- Borel readings of the live times, of the logarithmic path and of its normalized secants. -/
structure Reading (V : Window) (L : Set (Ray × ℝ)) (P : Ray × ℝ → ℂ) (A : Ray × ℝ × ℝ → ℝ) : Prop where
  mL : MeasurableSet L
  mP : Measurable P
  mA : Measurable A
  eL : ∀ γ, Nice V γ → ∀ t, (γ, t) ∈ L ↔ t ∈ Alive V γ
  eP : ∀ γ, Nice V γ → ∀ t ∈ Alive V γ, P (γ, t) = Ray.logPath V γ t
  eA : ∀ γ, Nice V γ → ∀ t ∈ Alive V γ, ∀ s < t,
    A (γ, s, t) = logSecants (Alive V γ) (Ray.logPath V γ) s t

theorem exists_fixed_read (V : Window) : ∃ Q : ℝ → Ray → ℂ, (∀ t, Measurable (Q t)) ∧
    ∀ γ, Nice V γ → ∀ t ∈ Alive V γ, Q t γ = Ray.logPath V γ t := by
  choose M hM hMe using exists_tip_read
  let Q : ℝ → Ray → ℂ := fun t γ => limUnder atTop fun n => M t (γ n)
  have hQ : ∀ t, Measurable (Q t) := fun t => lim_meas fun n => (hM t).comp (measurable_pi_apply n)
  refine ⟨Q, hQ, fun γ h t ht => ?_⟩
  obtain ⟨n₀, hn₀⟩ := ht
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hle : t ≤ Ray.endTime V γ n := hn₀.trans (h.fine.walks.past hn).1
  have hr := h.fine.walks.read hle
  rw [hMe t _ (h.tipped hle) (by rw [← hr.2]; exact h.fine.ne_zero ⟨n₀, hn₀⟩), hr.1]

theorem exists_path_read (V : Window) : ∃ P : Ray × ℝ → ℂ, Measurable P ∧
    ∀ γ, Nice V γ → ∀ t ∈ Alive V γ, P (γ, t) = Ray.logPath V γ t := by
  obtain ⟨Q, hQ, hQe⟩ := exists_fixed_read V
  refine ⟨fun x => limUnder atTop fun m : ℕ => Q (dy m ⌊x.2 * 2 ^ m⌋) x.1, lim_meas fun m => ?_, ?_⟩
  · have h1 : Measurable fun y : Ray × ℤ => Q (dy m y.2) y.1 :=
      measurable_from_prod_countable_left fun j => hQ (dy m j)
    exact h1.comp (measurable_fst.prodMk (Int.measurable_floor.comp (measurable_snd.mul_const _)))
  · intro γ h t ht
    have hc := h.fine.walks.continuousAt_logPath ht (h.fine.ne_zero ht)
    refine Tendsto.limUnder_eq ((hc.tendsto.comp (dy_tendsto t)).congr fun m => ?_)
    exact (hQe γ h _ (low_alive ht (dy_le m t))).symm

/-- **Borel readings exist.** -/
theorem exists_read (V : Window) : ∃ L P A, Reading V L P A := by
  obtain ⟨P, hP, hPe⟩ := exists_path_read V
  let τ : ℕ → Ray → ℝ := fun n γ => onGood (fun e => e.exitTime (exhauster V n)) (γ n)
  have hτ : ∀ n, Measurable (τ n) := fun n =>
    (measurable_onGood (N22_1Fin.measurable_exitTime (exhauster V n))).comp (measurable_pi_apply n)
  let g : ℕ → ℕ → Ray × ℝ × ℝ → ℝ := fun m N x =>
    (P (x.1, x.2.2) - P (x.1, x.2.1 - m)).arg + ∑ i ∈ Finset.range N,
      ((P (x.1, x.2.2) - P (x.1, meshPt (x.2.1 - m) m N (i + 1))) /
        (P (x.1, x.2.2) - P (x.1, meshPt (x.2.1 - m) m N i))).arg
  have hs : Measurable fun x : Ray × ℝ × ℝ => x.2.1 := measurable_snd.fst
  have hPt : Measurable fun x : Ray × ℝ × ℝ => P (x.1, x.2.2) :=
    hP.comp (measurable_fst.prodMk measurable_snd.snd)
  have hPs : ∀ f : ℝ → ℝ, Measurable f → Measurable fun x : Ray × ℝ × ℝ => P (x.1, f x.2.1) :=
    fun f hf => hP.comp (measurable_fst.prodMk (hf.comp hs))
  have hg : ∀ m N, Measurable (g m N) := fun m N => by
    refine (Complex.measurable_arg.comp (hPt.sub (hPs (fun s => s - m) (measurable_id.sub_const _)))).add
      (Finset.measurable_sum _ fun i _ => Complex.measurable_arg.comp ?_)
    have h1 : ∀ j : ℕ, Measurable fun s : ℝ => meshPt (s - m) m N j := fun j =>
      (measurable_id.sub_const _).add_const _
    exact (hPt.sub (hPs _ (h1 (i + 1)))).div (hPt.sub (hPs _ (h1 i)))
  refine ⟨⋃ n, {x | x.2 ≤ τ n x.1}, P, fun x => limUnder atTop fun m => limUnder atTop fun N => g m N x,
    MeasurableSet.iUnion fun n => measurableSet_le measurable_snd ((hτ n).comp measurable_fst), hP,
    lim_measR fun m => lim_measR fun N => hg m N, ?_, hPe, ?_⟩
  · intro γ h t
    simp only [mem_iUnion]
    refine exists_congr fun n => ?_
    show t ≤ τ n γ ↔ t ≤ Ray.endTime V γ n
    rw [show τ n γ = Ray.endTime V γ n from onGood_eq (f := fun e => e.exitTime (exhauster V n)) (h.good n)]
  · intro γ h t ht s hst
    have hL : LogArc (Alive V γ) (Ray.logPath V γ) := by
      have h1 := h.fine.logArc 0
      have h2 : deck 0 ∘ Ray.logPath V γ = Ray.logPath V γ := funext fun t => by simp [deck]
      rwa [h2] at h1
    set v := Ray.logPath V γ with hv
    set I := Alive V γ with hI
    have hlow : ∀ u ≤ t, u ∈ I := fun u hu => low_alive ht hu
    have hsp := hL.spec
    have h1 : ∀ m : ℕ, limUnder atTop (fun N => g m N (γ, s, t)) =
        (v t - v (s - m)).arg + (logSecants I v s t - logSecants I v (s - m) t) := fun m => by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hsub : Icc (s - m) (s - m + m) ⊆ {u | u ∈ I ∧ u < t} := fun u hu => by
        have : u ≤ s := by linarith [hu.2]
        exact ⟨hlow _ (this.trans hst.le), this.trans_lt hst⟩
      have h2 := mesh (a := s - m) (l := m) hm0 (θ := fun u => logSecants I v u t)
        (w := fun u => v t - v u)
        (hsp.1.1.comp ((continuous_id.prodMk continuous_const).continuousOn) fun u hu =>
          ⟨(hsub hu).1, ht, (hsub hu).2⟩)
        fun u hu => hsp.1.2 (u, t) ⟨(hsub hu).1, ht, (hsub hu).2⟩
      rw [sub_add_cancel] at h2
      refine Tendsto.limUnder_eq ((h2.const_add ((v t - v (s - m)).arg)).congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with N hN
      show _ = g m N (γ, s, t)
      have hmem : ∀ i ≤ N, meshPt (s - m) m N i ∈ I := fun i hi => by
        have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
        have h3 : (i : ℝ) * (m / N) ≤ m := by
          rw [mul_div_assoc', div_le_iff₀ hN0, mul_comm]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hm0
        refine hlow _ ?_
        unfold meshPt
        linarith
      show _ = (P (γ, t) - P (γ, s - m)).arg + ∑ i ∈ Finset.range N,
        ((P (γ, t) - P (γ, meshPt (s - m) m N (i + 1))) / (P (γ, t) - P (γ, meshPt (s - m) m N i))).arg
      rw [hPe γ h t ht, hPe γ h (s - m) (hlow _ (by linarith))]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [hPe γ h _ (hmem (i + 1) hi'), hPe γ h _ (hmem i hi'.le)]
    show limUnder atTop (fun m => limUnder atTop fun N => g m N (γ, s, t)) = _
    simp only [h1]
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    have h3 : Tendsto (fun m : ℕ => s - (m : ℝ)) atTop atBot :=
      tendsto_atBot_add_const_left _ s (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) |>.congr
        fun m => by simp [sub_eq_add_neg]
    filter_upwards [h3.eventually (hsp.2 t ht)] with m hm
    rw [hm]; ring

end IGBlueprint.Lib.N27_1Fin
