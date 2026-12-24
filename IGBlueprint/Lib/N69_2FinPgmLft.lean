import IGBlueprint.Lib.N69_2FinPgmMn
import IGBlueprint.Lib.N69_2FinSta
import IGBlueprint.Lib.N69_2FinBnkGrf

/-!
# Node 69.2, `PortGerm`: preparations for the assembly

`exists_book`: a book of tests which fits to a word and a point. `lap_src`: the side and the number of turns of the bank at the source of a later copy.
**`lift_head`**: the lift of a common start at the source. `lines_ok`: the lines from the rational points are flow stages, almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (Ahead arc_simple clean clean_valid clean_value)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N67_1Fin (Pic)
open IGBlueprint.Lib.N69_3Fin (jS)

/-- **A book of tests.** -/
theorem exists_book (w : Word) (u : ℂ) : ∃ D : HitBook, D.forProfile w u := by
  set F : Set ℂ := insert 1 ((fun x : ℝ => value (roundIn u (realPt x))) '' (w.breaks : Set ℝ)) with hF
  have hFf : F.Finite := (w.breaks.finite_toSet.image _).insert 1
  have hcl : circle ⊆ closure (circle \ F) := fun z hz => by
    have hz1 : ‖z‖ = 1 := by simpa [circle] using hz
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; exact zero_ne_one hz1
    have hd : HasDerivAt (fun t : ℝ => z * Complex.exp (t * Complex.I)) (z * (Complex.exp ((0:ℝ) * Complex.I) * (1 * Complex.I))) 0 :=
      (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const Complex.I).cexp).const_mul z
    have hd0 : z * (Complex.exp ((0:ℝ) * Complex.I) * (1 * Complex.I)) ≠ 0 := by simp [hz0]
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), z * Complex.exp ((t:ℂ) * Complex.I) ∈ circle \ F := by
      have h2 : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), ∀ f ∈ F, z * Complex.exp ((t:ℂ) * Complex.I) ≠ f := (eventually_all_finite hFf).2 fun f _ => hd.eventually_ne hd0
      filter_upwards [h2] with t ht
      refine ⟨?_, fun h => ht _ h rfl⟩
      simp [circle, hz1, Complex.norm_exp_ofReal_mul_I]
    have h3 : Tendsto (fun t : ℝ => z * Complex.exp (t * Complex.I)) (𝓝[≠] 0) (𝓝 z) := by
      have := hd.continuousAt.tendsto
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h3 h1
  obtain ⟨c, hc, hcc, hcd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace (circle \ F)).exists_countable_dense_subset
  have h1 : (1:ℂ) ∈ circle := by simp [circle]
  have hcl' : circle ⊆ closure c := hcl.trans (closure_minimal hcd isClosed_closure)
  obtain ⟨f, rfl⟩ := hcc.exists_eq_range (closure_nonempty_iff.1 ⟨1, hcl' h1⟩)
  have hf : ∀ i, f i ∈ circle ∧ f i ∉ F := fun i => hc (mem_range_self i)
  refine ⟨⟨f, ∅⟩, ⟨?_, hcl'⟩, fun i h => (hf i).2 (Or.inl h), fun x hx i h => (hf i).2 (Or.inr ⟨x, hx, ?_⟩)⟩
  · rintro _ ⟨i, rfl⟩; exact ⟨(hf i).1, by simp⟩
  · exact (congrArg value h).symm

variable {K : ℝ} {a : Arrival} {i m : ℕ} {Ψ : SphereMap} {u : ℂ} {S : Curve} {l : ℝ} {σ : Side}

/-- **The side and the turns at the source of a later copy.** -/
theorem lap_src (hS : StemGood u a S l) (hi : i ≠ 0) (hin : i ≤ a.index.natAbs) (h : σ.sign * lapS a l i ∈ Ioo (-(m + 1 : ℝ)) (-m)) :
    σ = jS a ∧ (turnV a i : ℝ) = -((jS a).sign * m) := by
  obtain ⟨-, h2, h3⟩ := turn_of h
  have h1 := hS.lap
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
  unfold lapS shfV at h2 h3
  unfold turnV
  by_cases hn : a.index < 0
  · have e1 : ((i:ℤ):ℝ) ≤ -(a.index:ℝ) := by
      have : (i:ℤ) ≤ -a.index := by omega
      exact_mod_cast this
    rw [ite_eq_left hn, ite_eq_left hn] at h2 h3
    rw [ite_eq_left hn, N69_3Fin.jS_neg hn]
    have h4 : l + ((i:ℤ):ℝ) < 0 := by linarith [h1.2]
    obtain rfl := h3.1 h4
    have h5 : ⌊l + ((i:ℤ):ℝ)⌋ = a.index + i - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [h1.1], by push_cast; linarith [h1.2]⟩
    rw [ite_eq_left h4, h5] at h2
    refine ⟨rfl, ?_⟩
    rw [← h2]; push_cast; ring
  · have e1 : ((i:ℤ):ℝ) ≤ (a.index:ℝ) := by
      have : (i:ℤ) ≤ a.index := by omega
      exact_mod_cast this
    rw [ite_eq_right hn, ite_eq_right hn] at h2 h3
    rw [ite_eq_right hn, N69_3Fin.jS_pos hn]
    have h4 : ¬ l + 1 + ((-(i:ℤ) : ℤ):ℝ) < 0 := by push_cast at e1 ⊢; linarith [h1.1]
    obtain rfl : σ = .left := by cases σ; exacts [rfl, absurd (h3.2 rfl) h4]
    have h5 : ⌊l + 1 + ((-(i:ℤ) : ℤ):ℝ)⌋ = a.index - i := Int.floor_eq_iff.2 ⟨by push_cast; linarith [h1.1], by push_cast; linarith [h1.2]⟩
    rw [ite_eq_right h4, h5] at h2
    exact ⟨rfl, h2⟩

/-! ### The lift at the source -/

variable {X Z W : Curve} {F O R : SphereMap} {φ κ : ℝ → ℝ} {t : ℝ}

/-- A piece at the start whose image is near the source. -/
theorem head_near (hO : ContinuousOn O W.trace) {N : Set Sph} (hN : N ∈ 𝓝 (O (W.run 0))) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioc (0:ℝ) 1) : ∃ p ∈ Ioc 0 p₀, ∀ x ∈ Icc 0 p, O (W.run x) ∈ N := by
  have h1 : ContinuousOn (fun x => O (W.run x)) (Icc 0 1) := hO.comp (N17_2Window.continuous_run W).continuousOn fun x hx => mem_image_of_mem _ hx
  have h2 : ∀ᶠ x in 𝓝[Icc 0 1] (0:ℝ), O (W.run x) ∈ N := (h1 0 ⟨le_rfl, zero_le_one⟩).eventually_mem hN
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine ⟨min (ε/2) p₀, ⟨lt_min (by linarith) hp₀.1, min_le_right _ _⟩, fun x hx => h3 ⟨?_, hx.1, (hx.2.trans (min_le_right _ _)).trans hp₀.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
  linarith [hx.2.trans (min_le_left _ _)]

/-- The image moves at once. -/
theorem head_move (hT : (W.map O).Simple) (q : Pic O W κ) (sq : StrictMonoOn κ (Icc 0 1)) {N : Set Sph} (hN : N ∈ 𝓝 (O (W.run 0))) (hi : InjOn F N)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, F (O (W.run x)) = R (W.run x)) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioc (0:ℝ) 1) : ∃ p ∈ Ioc 0 p₀, R (W.run p) ≠ R (W.run 0) := by
  obtain ⟨p, hp, h1⟩ := head_near q.cont hN hp₀
  have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hp.1.le, hp.2.trans hp₀.2⟩
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨p, hp, fun e => ?_⟩
  rw [← hh p hpI, ← hh 0 I0] at e
  have h2 := hi (h1 p ⟨hp.1.le, le_rfl⟩) (h1 0 ⟨le_rfl, hp.1.le⟩) e
  rw [← q.run p hpI, ← q.run 0 I0] at h2
  exact (sq I0 hpI hp.1).ne' (hT (q.mem hpI) (q.mem I0) h2)

/-- The image of a start is not a point. -/
theorem head_nontrivial (hT : (W.map O).Simple) (q : Pic O W κ) (sq : StrictMonoOn κ (Icc 0 1)) {N : Set Sph} (hN : N ∈ 𝓝 (O (W.run 0))) (hi : InjOn F N)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, F (O (W.run x)) = R (W.run x)) (hR : ContinuousOn R W.trace) {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) : ((W.part 0 p).map R).Nontrivial := by
  obtain ⟨x, hx, hne⟩ := head_move hT q sq hN hi hh hp
  show ((W.part 0 p).map R).trace.Nontrivial
  rw [(N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl (hR.mono (N67_1Fin.part_sub le_rfl hp.1.le hp.2))).2.2, N47_3Fin.trace_part W le_rfl hp.1.le hp.2]
  exact ⟨_, ⟨_, ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨0, ⟨le_rfl, hp.1.le⟩, rfl⟩, rfl⟩, hne⟩

/-- **The lift at the source.** -/
theorem lift_head (hZ : Z.Simple) (hT : (W.map O).Simple) (pZ : Pic F Z φ) (sp : StrictMonoOn φ (Icc 0 1)) (q : Pic O W κ) (sq : StrictMonoOn κ (Icc 0 1))
    (ht : t ∈ Ico (0 : ℝ) 1) (hr : Z.run t = O (W.run 0)) {N : Set Sph} (hN : N ∈ 𝓝 (Z.run t)) (hi : InjOn F N) (hFc : ∀ x ∈ N, ContinuousAt F x)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, F (O (W.run x)) = R (W.run x)) (hR : ContinuousOn R W.trace) (h : Ahead (Z.map F) (W.map R) (φ t) 0) : Ahead Z (W.map O) t 0 := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hN' : N ∈ 𝓝 (O (W.run 0)) := hr ▸ hN
  obtain ⟨p, hp, h1⟩ := head_near q.cont hN' ⟨one_pos, le_rfl⟩
  have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hp.1.le, hp.2⟩
  have hκ : 0 < κ p := by rw [← q.zero]; exact sq I0 hpI hp.1
  have hκ1 := (q.mem hpI).2
  -- the short piece
  set T := (W.part 0 p).map O with hTd
  have eT : T = (W.map O).part 0 (κ p) := by rw [hTd, ← q.part 0 p le_rfl hp.1.le hp.2, q.zero]
  have hTs : T.Simple := by rw [eT]; exact arc_simple hT le_rfl hκ hκ1
  have hOc : ContinuousOn O (W.part 0 p).trace := q.cont.mono (N67_1Fin.part_sub le_rfl hp.1.le hp.2)
  have htr : T.trace = O '' (W.run '' Icc 0 p) := by
    rw [hTd, (N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl hOc).2.2, N47_3Fin.trace_part W le_rfl hp.1.le hp.2]
  have hTN : T.trace ⊆ N := by rw [htr]; rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact h1 x hx
  have hFT : ContinuousOn F T.trace := fun x hx => (hFc x (hTN hx)).continuousWithinAt
  have eR : T.map F = (W.part 0 p).map R := by
    rw [hTd, N17_2Chart.map_map (N4_1.isCompact_trace _) (N4_1.isCompact_trace T) subset_rfl hOc (fun x hx => by
      rw [htr, ← N47_3Fin.trace_part W le_rfl hp.1.le hp.2]; exact mem_image_of_mem _ hx) hFT]
    refine N60_4Fin.map_congr fun x hx => ?_
    rw [N47_3Fin.trace_part W le_rfl hp.1.le hp.2] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    exact hh x ⟨hx.1, hx.2.trans hp.2⟩
  have T0 : T.run 0 = O (W.run 0) := by
    have h2 := q.run 0 I0
    rw [q.zero] at h2
    rw [eT]; exact (N47_3Fin.run_part_zero _ _ _).trans h2
  obtain ⟨κ', q'⟩ : ∃ κ', Pic F T κ' := N67_1Fin.exists_pic (s := 0) (t := 1) hFT I0 ⟨zero_le_one, le_rfl⟩ fun e => by
    have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact zero_ne_one (hTs I0 h01 (hi (hTN (mem_image_of_mem _ I0)) (hTN (mem_image_of_mem _ h01)) e))
  -- the common piece is short
  obtain ⟨y, hy, ey⟩ := N69_4Fin.map_prefix hR hpI
  have hy0 : 0 < y := hy.1.lt_of_ne fun e => by
    obtain ⟨b, hb, b', hb', hne⟩ := head_nontrivial hT q sq hN' hi hh hR hp
    rw [← ey, ← e, N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton] at hb hb'
    exact hne (hb.trans hb'.symm)
  have hRl : 0 < N1_1.Lc (W.map R) := N36_3.Lc_pos_of_nontrivial (by
    have h2 := head_nontrivial hT q sq hN' hi hh hR (p := 1) ⟨one_pos, le_rfl⟩
    rwa [N1_1.part_zero_one] at h2)
  obtain ⟨p₁, hp₁, q₁, hq₁, e₁⟩ := h
  obtain ⟨p₂, hp₂, e₂⟩ := N67_1Fin.fwd_cut hRl le_rfl hp₁ hq₁ e₁ (c := min q₁ y) ⟨lt_min hq₁.1 hy0, min_le_left _ _⟩
  have hm : min q₁ y / y ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (lt_min hq₁.1 hy0).le hy0.le, (div_le_one hy0).2 (min_le_right _ _)⟩
  have h5 : Ahead (Z.map F) (T.map F) (φ t) 0 := by
    refine ⟨p₂, ⟨hp₂.1, hp₂.2.trans hp₁.2⟩, min q₁ y / y, ⟨div_pos (lt_min hq₁.1 hy0) hy0, hm.2⟩, ?_⟩
    rw [e₂, eR, ← ey, N35_3Zer.part_part _ hy hm, mul_div_cancel₀ _ hy0.ne']
  obtain ⟨p₃, hp₃, q₃, hq₃, e₃⟩ := lift_zero hZ hTs pZ sp q' ht (hr.trans T0.symm) hN hi h5
  refine ⟨p₃, hp₃, κ p * q₃, ⟨mul_pos hκ hq₃.1, mul_le_one₀ hκ1 hq₃.1.le hq₃.2⟩, ?_⟩
  rw [e₃, eT, N35_3Zer.part_part _ (q.mem hpI) ⟨hq₃.1.le, hq₃.2⟩]

/-- **The lines are flow stages**, almost surely, for the angles of the banks. -/
theorem lines_ok {C : Set Sample} (hK : narrow K) (w : Word) (hC : Carrier (dual K) C) :
    ∀ᵐ g ∂w.field K, ∀ (s σ : Side) (m : ℕ), LinesOk (dual K) C (w.outerSteps K) (N65_4Fin.turnAngle s σ m) (centeredOut (dual K) g) := by
  have hk := N56_9Fin.flowing_dual hK.1
  have hb := N47_2Fin.outerSteps_valid K w
  have hl := N56_9Fin.out_law K w
  have hm : AEMeasurable (centeredOut (dual K)) (w.field K) := (N56_9Fin.meas_out _).aemeasurable
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ae_all_iff.2 fun m => ae_all_iff.2 fun y : ℚ => ?_
  by_cases hr : (lnW (dual K) (clean (w.outerSteps K)) y (N65_4Fin.turnAngle s σ m)).ready
  · have h1 := line_flw hk hC hb (clean_valid hb) (fun y hy => clean_value hb hy) y (N65_4Fin.turnAngle s σ m) hr
    rw [← hl] at h1
    exact (ae_of_ae_map hm h1).mono fun g h _ => h
  · exact Eventually.of_forall fun g h => absurd h hr

end IGBlueprint.Lib.N69_2Fin
