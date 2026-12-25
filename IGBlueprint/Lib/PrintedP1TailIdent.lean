import IGBlueprint.Lib.PrintedP1TailPair
import IGBlueprint.Lib.PrintedP1TailMean
import IGBlueprint.Lib.PrintedP1WholeClosure
import IGBlueprint.Lib.PrintedP1TailMiss
import IGBlueprint.Lib.PrintedP1StopLifts

/-!
# The squares of the differences of the grounded means are integrable off the later path

For the grounded means `g j` at the exits of the windows and an earlier window `i`, the integral of
`(g j - g i)²` over a part of a ball which the later path misses has a bound whose expectation is bounded
uniformly in `j`. The two-stop bound gives a uniform bound of the expectation at each point, and Fatou's
lemma on sums over lattices gives the integral.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
  QuantumZipper QuantumZipper.K3 LQGMetric
open scoped NNReal Real ContDiff ENNReal

namespace IGBlueprint.PrintedIV.Tail

open IGBlueprint.Lib IGBlueprint.Lib.N22_1 IGBlueprint.PrintedIV.Exhaust
  IGBlueprint.PrintedIV.UpTo IGBlueprint.Lib.N22_1Fin

variable {U : Window}

/-- **The square integrals of the differences of the grounded means have bounds with a uniformly
bounded expectation.** -/
theorem exists_sq_bound (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ)
    (hU : properData U m) (W : ℕ → Window) (hW : Exhausts U W) (J : Measure (MaxPair U))
    (hJ : PrintedMaximal p m W J) (F : MaxPair U → ℕ → ℝ × PlaneRay)
    (Mi : ℕ → MaxPair U → Fld U)
    (σ : Ray → WithTop ℝ)
    (hF : ∀ᵐ x ∂J, (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
      ∀ i, (F x i).1 = (x.1 i).exitTime (W i) ∧
      (F x (i+1)).2.absolute (F x i).1 = (F x i).2 ∧ (F x i).2.grounded p m (F x i).1 (Mi i x))
    (hlift : ExitLiftsEnd p m W J σ F) (i : ℕ) (c : ℂ) (ρ₀ : ℝ) (hρ : 0 < ρ₀) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ Q : ℕ → MaxPair U → ℝ≥0∞, (∀ k, AEMeasurable (Q k) J) ∧
      (∀ k, ∫⁻ x, Q k x ∂J ≤ B) ∧ ∀ᵐ x ∂J,
        (∀ j, ((x.1 j).exitTime (W j) : WithTop ℝ) ≤ σ x.1) →
        Disjoint (closedBall c (2 * ρ₀))
        (⋃ j, (x.1 j).η '' Icc ((x.1 i).exitTime (W i)) ((x.1 j).exitTime (W j))) →
      ∀ g : ℕ → ℂ → ℝ,
        (∀ k, IGBlueprint.Harmonic (points U \ (x.1 k).trace ((x.1 k).exitTime (W k))) (g k) ∧
          Represents (Mi k x) (points U \ (x.1 k).trace ((x.1 k).exitTime (W k))) (g k)) →
        ∀ k, ∫⁻ w in (points U \ (x.1 i).trace ((x.1 i).exitTime (W i))) ∩ ball c ρ₀,
          ENNReal.ofReal ((g (i + k) w - g i w) ^ 2) ≤ Q k x := by
  have := hJ.1
  set C : Set ℂ := closedBall c (2 * ρ₀) with hC
  have hCc : IsClosed C := isClosed_closedBall
  have h0i : (0 : ℂ) ∈ points (W i) := (hW.1 i).1.1
  obtain ⟨K, hK0, hK⟩ := pair_bound p hp U m hU (W i) h0i C hCc c (R := 2 * ρ₀) hρ
  let pr : ℕ → MaxPair U → ExitPair U := fun k x => (x.1 (i + k), x.2)
  have hpr : ∀ k, Measurable (pr k) := fun k => measurable_piece (i + k)
  have h := fun k => hK (W (i + k)) (hW.1 (i + k)).1 (exhausts_mono hW (Nat.le_add_right i k))
    (J.map (pr k)) (hJ.2.2 (i + k))
  choose N1 N2 M1 M2 hl1 hl2 hback hsame hg1 hg2 hm1 hm2 hb using h
  choose NT hNT hNTF using hlift
  set T1 : PlaneRay → ℝ := fun a => a.exitTime (W i) with hT1
  set T2 : ℕ → PlaneRay → ℝ := fun k => hitStop C (W i) (W (i + k)) with hT2
  set e1 : ℕ → ExitPair U → PlaneRay := fun k y => liftRay (y.1.noLift (T1 y.1)) (N1 k y) with he1
  set e2 : ℕ → ExitPair U → PlaneRay := fun k y => liftRay (y.1.noLift (T2 k y.1)) (N2 k y)
    with he2
  set r : ℕ → ℝ := fun n => ρ₀ / (4 * ((n : ℝ) + 1)) with hr
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hr4 : ∀ n, r n ≤ ρ₀ / 4 := fun n =>
    div_le_div_of_nonneg_left hρ.le (by norm_num) (by
      have : (0 : ℝ) ≤ (n : ℝ) := n.cast_nonneg
      linarith)
  -- the square of the difference at one point, on the law of a later window
  let G : ℕ → ℂ → ℝ → ExitPair U → ℝ≥0∞ := fun k z s =>
    {y | (T1 y.1, e1 k y) ∈ missSet U z s}.indicator
      fun y => ENNReal.ofReal ((M2 k y (bumpTest U z s) - M1 k y (bumpTest U z s)) ^ 2)
  have hnull : ∀ k z s, NullMeasurableSet {y | (T1 y.1, e1 k y) ∈ missSet U z s} (J.map (pr k)) :=
    fun k z s => (hl1 k).1.nullMeasurableSet_preimage (measurableSet_missSet z s)
  have hdm : ∀ k (ρ : Test U), AEMeasurable
      (fun y => ENNReal.ofReal ((M2 k y ρ - M1 k y ρ) ^ 2)) (J.map (pr k)) := fun k ρ =>
    ((((LQGMetric.measurable_distOn_apply ρ).comp_aemeasurable (hm2 k)).sub
      ((LQGMetric.measurable_distOn_apply ρ).comp_aemeasurable (hm1 k))).pow_const 2).ennreal_ofReal
  have hGm : ∀ k z s, AEMeasurable (G k z s) (J.map (pr k)) := fun k z s =>
    (hdm k _).indicator₀ (hnull k z s)
  have hGle : ∀ k z n, z ∈ ball c ρ₀ → ∫⁻ y, G k z (r n) y ∂(J.map (pr k)) ≤ ENNReal.ofReal K := by
    intro k z n hz
    by_cases hzU : closedBall z (r n) ⊆ points U
    swap
    · have : G k z (r n) = 0 := by
        funext y
        refine indicator_of_notMem (fun hy => ?_) _
        simp [missSet, hzU] at hy
      simp [this]
    have hz2 : ball z ρ₀ ⊆ ball c (2 * ρ₀) := ball_subset_ball' (by
      have := mem_ball.1 hz
      linarith)
    rw [lintegral_indicator₀ (hnull k z (r n))]
    refine hb k z (r n) (bumpTest U z (r n)) (missSet U z (r n)) (measurableSet_missSet _ _)
      (coe_bumpTest (hr0 n) hzU) (hr0 n) (hr4 n) (hz2.trans ball_subset_closedBall) hz2 ?_
    filter_upwards [(hJ.2.2 (i + k)).2.1 |> fun h => (show ∀ᵐ y ∂J.map (pr k),
      Adm p (W (i + k)) y.1 from h)] with y hy hS
    rw [coe_bumpTest (hr0 n) hzU]
    refine tsupport_ringBump_off (continuous_stopped_plane hy.1 hy.2.1).1.2 hy.tendsto (hr0 n) hzU
      (e := e1 k y) (fun q hq => ?_) hS
    show y.1.η (min (T1 y.1) q) = y.1.η q
    rw [min_eq_right hq.le]
  -- the sums over the lattices, on the law of the whole path
  let H : ℕ → ℕ → ℕ → MaxPair U → ℝ≥0∞ := fun k N n x =>
    ∑ a ∈ latticeBall c ρ₀ N, G k (latticePoint N a) (r n) (pr k x)
  have hHm : ∀ k N n, AEMeasurable (H k N n) J := fun k N n =>
    Finset.aemeasurable_fun_sum _ fun a _ => (hGm k _ _).comp_measurable (hpr k)
  have hHle : ∀ k N n, ∫⁻ x, H k N n x ∂J
      ≤ (latticeBall c ρ₀ N).card * ENNReal.ofReal K := by
    intro k N n
    rw [lintegral_finsetSum' (f := fun a x => G k (latticePoint N a) (r n) (pr k x)) _
      fun a _ => (hGm k _ _).comp_measurable (hpr k), ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun a ha => ?_
    rw [← lintegral_map' (hGm k _ _) (hpr k).aemeasurable]
    exact hGle k _ n (latticePoint_mem ha)
  set w : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal ((((N : ℝ) + 1) ^ 2)⁻¹) with hw
  let Q : ℕ → MaxPair U → ℝ≥0∞ := fun k x => liminf (fun N => liminf (H k N · x) atTop * w N) atTop
  have hIm : ∀ k N, AEMeasurable (fun x => liminf (H k N · x) atTop * w N) J := fun k N =>
    (aem_liminf (hHm k N)).mul_const _
  have hQm : ∀ k, AEMeasurable (Q k) J := fun k => aem_liminf (hIm k)
  set B : ℝ≥0∞ := ENNReal.ofReal ((2 * ρ₀ + 1) ^ 2 * K) with hB
  have hQle : ∀ k, ∫⁻ x, Q k x ∂J ≤ B := by
    intro k
    refine (lintegral_liminf_le' (hIm k)).trans (liminf_le_of_frequently_le'
      (Frequently.of_forall fun N => ?_))
    rw [lintegral_mul_const'' _ (aem_liminf (hHm k N))]
    have h1 : ∫⁻ x, liminf (H k N · x) atTop ∂J
        ≤ (latticeBall c ρ₀ N).card * ENNReal.ofReal K :=
      (lintegral_liminf_le' (hHm k N)).trans (liminf_le_of_frequently_le'
        (Frequently.of_forall fun n => hHle k N n))
    refine (mul_le_mul_left h1 _).trans ?_
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [hw, hB, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hK0)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (card_latticeBall c hρ N) hK0).trans_eq ?_
    ring
  refine ⟨B, ENNReal.ofReal_ne_top, Q, hQm, hQle, ?_⟩
  -- what holds for one outcome
  have htr : ∀ᵐ x ∂J, ∀ k, (e2 k (pr k x)).absolute (T1 (pr k x).1) = e1 k (pr k x) ∧
      e2 k (pr k x) = (liftRay ((pr k x).1.noLift ((pr k x).1.exitTime (W (i + k))))
        (NT (i + k) (pr k x))).absolute (T2 k (pr k x).1) ∧
      (e1 k (pr k x)).grounded p m (T1 (pr k x).1) (M1 k (pr k x)) ∧
      (e2 k (pr k x)).grounded p m (T2 k (pr k x).1) (M2 k (pr k x)) :=
    ae_all_iff.2 fun k => ae_of_ae_map (hpr k).aemeasurable
      ((hback k).and ((hsame k _ (hNT (i + k))).and ((hg1 k).and (hg2 k))))
  filter_upwards [htr, maximal_adm hJ, hJ.2.1, hF, ae_all_iff.2 hNTF]
    with x hxt ha hcons hxFσ hxNσ hσ hdis g hg k
  have hxF := hxFσ hσ
  have hxN := fun n => hxNσ n hσ
  set T : ℕ → ℝ := fun j => (x.1 j).exitTime (W j) with hT
  set Γ : ℕ → Set ℂ := fun j => (x.1 j).trace (T j) with hΓ
  have hc : ∀ j, Continuous (x.1 j).η := fun j =>
    (continuous_stopped_plane (ha j).1 (ha j).2.1).1.2
  have hΓc : ∀ j, IsCompact (Γ j) := fun j =>
    IGBlueprint.PrintedIV.Same.isCompact_trace_cont (ha j).continuous_η (ha j).tendsto _
  have hΓU : ∀ j, Γ j ⊆ points U := fun j =>
    (IGBlueprint.Lib.N22_1Fin.Adm.trace_subset (ha j) (hW.1 j).1.1 le_rfl).trans
      (hW.1 j).1.2.2.2
  obtain ⟨hr1, hr2, hr3⟩ := read_earlier hW hcons ha (Nat.le_add_right i k)
  set j := i + k with hj
  have h13 : T i ≤ T j := hr3
  have h2i : (x.1 j).exitTime (W i) = T i := hr2.symm
  have hT1x : T1 (pr k x).1 = T i := hr2.symm
  have hηi : ∀ u ≤ T i, (x.1 i).η u = (x.1 j).η u := fun u hu => by
    conv_lhs => rw [hr1]
    show (x.1 j).η (min (T i) u) = _
    rw [min_eq_right hu]
  have hΓj : Γ j = Γ i ∪ (x.1 j).η '' Icc (T i) (T j) := by
    have e : (x.1 i).η '' Iic (T i) = (x.1 j).η '' Iic (T i) := image_congr hηi
    show insert 0 ((x.1 j).η '' Iic (T j)) = insert 0 ((x.1 i).η '' Iic (T i)) ∪ _
    rw [e, insert_union, ← image_union, Iic_union_Icc_eq_Iic h13]
  have hmiss : ∀ v, T i ≤ v → v ≤ T j → (x.1 j).η v ∉ C := fun v h1 h2 hv =>
    disjoint_left.1 hdis hv (mem_iUnion.2 ⟨j, v, ⟨h1, h2⟩, rfl⟩)
  -- the path does not hit the ball before the exit
  have h2x : T2 k (pr k x).1 = T j := by
    have h01 : (x.1 j).exitTime (W i) ≤ T j := h2i ▸ h13
    have hb' := exit_le_hitStop hCc (hc j) h01
    refine le_antisymm hb'.2 ?_
    rcases (hitStop_le_iff hCc (hc j) h01).1 (le_refl (hitStop C (W i) (W j) (x.1 j))) with
      h | ⟨v, h1, h2, h3⟩
    · exact h
    · exact absurd h3 (hmiss v (h2i ▸ h1) (h2.trans hb'.2))
  -- the lifts of the two stops are those of `F`
  have hFj : (F x j).2 = liftRay ((x.1 j).noLift (T j)) (NT j (pr k x)) := hxN j
  have hFabs : ∀ n, i ≤ n → (F x n).2.absolute (T i) = (F x i).2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h := (hxF i).2.1
      rw [(hxF i).1] at h
      rw [← h, UpTo.absolute_absolute, min_self]
    | succ n hn ih =>
      have h := (hxF n).2.1
      rw [(hxF n).1] at h
      have hle : T i ≤ T n := by
        obtain ⟨-, h2, h3⟩ := read_earlier hW hcons ha hn
        exact h3
      rw [← ih, ← h, UpTo.absolute_absolute, min_eq_right hle]
  have he2x : e2 k (pr k x) = (F x j).2 := by
    rw [(hxt k).2.1, h2x, hFj]
    exact absolute_liftRay_noLift _ _ _
  have he1x : e1 k (pr k x) = (F x i).2 := by
    rw [← (hxt k).1, he2x, hT1x]
    exact hFabs j (Nat.le_add_right i k)
  have htrF : ∀ n, (F x n).2.trace (T n) = Γ n := fun n => by
    rw [hxN n]
    show insert (0 : ℂ) ((fun s => (x.1 n).η (min (T n) s)) '' Iic (T n)) =
      insert 0 ((x.1 n).η '' Iic (T n))
    exact congrArg (insert (0 : ℂ)) (image_congr fun s (hs : s ≤ T n) => by rw [min_eq_right hs])
  -- the two grounded means are the given ones off the traces
  have hM1 : ∀ φ : Test U, tsupport φ ⊆ points U \ Γ i → M1 k (pr k x) φ = Mi i x φ := by
    intro φ hφ
    have h1 := (hxt k).2.2.1
    rw [he1x, hT1x] at h1
    have h2 := (hxF i).2.2
    rw [(hxF i).1] at h2
    exact grounded_agree (by rw [htrF]; exact hΓc i) (by rw [htrF]; exact hΓU i) h1 h2 φ
      (by rwa [htrF])
  have hM2 : ∀ φ : Test U, tsupport φ ⊆ points U \ Γ j → M2 k (pr k x) φ = Mi j x φ := by
    intro φ hφ
    have h1 := (hxt k).2.2.2
    rw [he2x, h2x] at h1
    have h2 := (hxF j).2.2
    rw [(hxF j).1] at h2
    exact grounded_agree (by rw [htrF]; exact hΓc j) (by rw [htrF]; exact hΓU j) h1 h2 φ
      (by rwa [htrF])
  -- the lattice sums
  set O : Set ℂ := (points U \ Γ i) ∩ ball c (2 * ρ₀) with hO
  have hOo : IsOpen O := (U.isOpen.sdiff (hΓc i).isClosed).inter isOpen_ball
  have hOj : O ⊆ points U \ Γ j := by
    rintro z ⟨hz, hzc⟩
    refine ⟨hz.1, ?_⟩
    rw [hΓj]
    rintro (h | ⟨v, hv, rfl⟩)
    · exact hz.2 h
    · exact hmiss v hv.1 hv.2 (ball_subset_closedBall hzc)
  have hOi : O ⊆ points U \ Γ i := inter_subset_left
  have hu : ContinuousOn (fun z => g j z - g i z) O := fun z hz =>
    (((hg j).1 z (hOj hz)).1.continuousAt.sub
      ((hg i).1 z (hOi hz)).1.continuousAt).continuousWithinAt
  have hOb : (points U \ Γ i) ∩ ball c ρ₀ = O ∩ ball c ρ₀ := by
    rw [hO, inter_assoc,
      inter_eq_right.2 (ball_subset_ball (by linarith : ρ₀ ≤ 2 * ρ₀))]
  show ∫⁻ z in (points U \ Γ i) ∩ ball c ρ₀, ENNReal.ofReal ((g j z - g i z) ^ 2) ≤ Q k x
  rw [hOb]
  refine lintegral_sq_le_lattice hOo hu c ρ₀ (fun N => liminf (H k N · x) atTop)
    fun N S hS hSO => ?_
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hev : ∀ a ∈ S, ∀ᶠ n in atTop, G k (latticePoint N a) (r n) (pr k x)
      = ENNReal.ofReal ((g j (latticePoint N a) - g i (latticePoint N a)) ^ 2) := by
    intro a ha'
    set z := latticePoint N a with hz
    have hzO : z ∈ O := hSO a ha'
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hOo z hzO
    have hrt : Tendsto r atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ρ₀ / 4)
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      rw [hr, div_mul_div_comm, mul_one]
    filter_upwards [hrt.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))] with n hn
    have h2r : ball z (2 * r n) ⊆ O := (ball_subset_ball (by linarith)).trans hδO
    have hcl : closedBall z (r n) ⊆ O :=
      (closedBall_subset_ball (by linarith [hr0 n])).trans h2r
    have hzU : closedBall z (r n) ⊆ points U := fun v hv => (hOi (hcl hv)).1
    have hmem : (T1 (pr k x).1, e1 k (pr k x)) ∈ missSet U z (r n) := by
      simp only [missSet, ite_eq_left hzU, mem_setOf_eq]
      intro q hq hqb
      rw [hT1x] at hq
      rw [he1x, hxN i] at hqb
      have e : (liftRay ((x.1 i).noLift (T i)) (NT i (x.1 i, x.2))).η q = (x.1 i).η q := by
        show (x.1 i).η (min (T i) q) = _
        rw [min_eq_right hq.le]
      change (liftRay ((x.1 i).noLift (T i)) (NT i (x.1 i, x.2))).η q ∈ _ at hqb
      rw [e] at hqb
      exact (hOi (h2r hqb)).2 (mem_insert_of_mem _ (mem_image_of_mem _ (show (q : ℝ) ≤ T i from
        hq.le)))
    have hsi : tsupport (bumpTest U z (r n)) ⊆ points U \ Γ i := by
      rw [coe_bumpTest (hr0 n) hzU]
      exact (tsupport_ringBump z (hr0 n)).trans (hcl.trans hOi)
    have hsj : tsupport (bumpTest U z (r n)) ⊆ points U \ Γ j := by
      rw [coe_bumpTest (hr0 n) hzU]
      exact (tsupport_ringBump z (hr0 n)).trans (hcl.trans hOj)
    show _ = _
    rw [show G k z (r n) (pr k x) = ENNReal.ofReal ((M2 k (pr k x) (bumpTest U z (r n))
        - M1 k (pr k x) (bumpTest U z (r n))) ^ 2) from indicator_of_mem (by exact hmem) _,
      hM1 _ hsi, hM2 _ hsj, (hg j).2 _ hsj, (hg i).2 _ hsi, coe_bumpTest (hr0 n) hzU,
      integral_mul_ringBump (U.isOpen.sdiff (hΓc j).isClosed) (hg j).1 (hr0 n) (hcl.trans hOj),
      integral_mul_ringBump (U.isOpen.sdiff (hΓc i).isClosed) (hg i).1 (hr0 n) (hcl.trans hOi)]
  filter_upwards [(S.eventually_all).2 hev] with n hn
  rw [Finset.sum_congr rfl fun a ha' => (hn a ha').symm]
  exact Finset.sum_le_sum_of_subset hS

end IGBlueprint.PrintedIV.Tail
