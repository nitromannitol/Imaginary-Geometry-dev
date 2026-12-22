import IGBlueprint.Lib.N27_3ShoreDefs
import IGBlueprint.Lib.N27_3GeoStage
import IGBlueprint.Lib.N4_6ForwardMarks
import IGBlueprint.Lib.N5_2
import InteractingSLE.Spec.Sec2.T2426Cert
import InteractingSLE.Spec.Sec4.Prob41Flow

/-! The chart shift of node 27.3. The start of the incoming line is a force
point of the receiver word, so the recorded force value at the cut time is the
forward image of that start. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Exist.Staged N2_3KK N42_1CanonRun
  N42_1GeomCarrier N42_1ForceCode N42_1RegularWord
open InteractingSLE.MartChar.RealFlow (rightImg gImg cflow)
open QuantumZipper (IsForwardSol fwdMap)

variable {k : ℝ} {g : GatePair}

/-- The boundary data jumps at the start of the incoming line. -/
theorem start_mem_jumpSet (hk : 0 < k) (hg : g.valid k) :
    g.y ∈ PiecewiseConstantBoundaryData.jumpSet g.steps.value g.steps.changes := by
  obtain ⟨r, hr, hf⟩ := hg.2.2.2
  have hlam : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have hl : ∀ t ∈ Ioo (g.y - r) g.y, g.steps.value t = -lam k - g.β * chi k := by
    intro t ht
    have h := hf (t - g.y) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by intro h0; linarith [ht.2])
    rw [show g.y + (t - g.y) = t by ring, if_pos (by linarith [ht.2])] at h
    exact h
  have hright : ∀ t ∈ Ioo g.y (g.y + r), g.steps.value t = lam k - g.β * chi k := by
    intro t ht
    have h := hf (t - g.y) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (by intro h0; linarith [ht.1])
    rw [show g.y + (t - g.y) = t by ring, if_neg (by linarith [ht.1])] at h
    exact h
  refine Finset.mem_filter.2 ⟨?_, ?_⟩
  · by_contra hy
    obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.1 (hg.1 g.y hy)
    have hu : 0 < min r ε / 2 := by have := lt_min hr hε; linarith
    have hur : min r ε / 2 < r := by linarith [min_le_left r ε]
    have hue : min r ε / 2 < ε := by linarith [min_le_right r ε]
    have h1 := hl (g.y - min r ε / 2) ⟨by linarith, by linarith⟩
    have h2 := hright (g.y + min r ε / 2) ⟨by linarith, by linarith⟩
    rw [he (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)] at h1 h2
    linarith
  · rw [InteractingSLE.Sec4.leftLim_eq_of_forall (b := g.steps.value) (by linarith) hl,
      InteractingSLE.Sec4.rightLim_eq_of_forall (b := g.steps.value) (by linarith) hright]
    intro h
    linarith

theorem start_mark_right (hk : 0 < k) (hg : g.valid k) (h : g.x < g.y) :
    ∃ j, (recWord k g).xR j = g.y - g.x := by
  have hm : g.y ∈ (PiecewiseConstantBoundaryData.jumpSet g.steps.value g.steps.changes).filter
      (g.x < ·) := Finset.mem_filter.2 ⟨start_mem_jumpSet hk hg, h⟩
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ rfl] at hm
  obtain ⟨i, hi⟩ := hm
  refine ⟨⟨i.val + 1, by simp [recWord, Steps.word, flowLineNR]⟩, ?_⟩
  have e : (recWord k g).xR ⟨i.val + 1, by simp [recWord, Steps.word, flowLineNR]⟩ =
      flowLineXR g.steps.value g.steps.changes g.x i.succ := by
    simp [recWord, Steps.word, Word.xR] <;> rfl
  rw [e]
  unfold flowLineXR
  exact (Fin.cons_succ (α := fun _ => ℝ) _ _ i).trans (by rw [hi])

theorem start_mark_left (hk : 0 < k) (hg : g.valid k) (h : g.y < g.x) :
    ∃ i, (recWord k g).xL i = g.y - g.x := by
  have hm : g.y ∈ (PiecewiseConstantBoundaryData.jumpSet g.steps.value g.steps.changes).filter
      (· < g.x) := Finset.mem_filter.2 ⟨start_mem_jumpSet hk hg, h⟩
  rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ rfl] at hm
  obtain ⟨i, hi⟩ := hm
  refine ⟨⟨i.rev.val + 1, by
    simp only [recWord, Steps.word, List.length_ofFn, flowLineNL]
    exact Nat.succ_lt_succ i.rev.isLt⟩, ?_⟩
  have e : (recWord k g).xL ⟨i.rev.val + 1, by
        simp only [recWord, Steps.word, List.length_ofFn, flowLineNL]
        exact Nat.succ_lt_succ i.rev.isLt⟩ =
      flowLineXL g.steps.value g.steps.changes g.x i.rev.succ := by
    simp [recWord, Steps.word, Word.xL] <;> rfl
  rw [e]
  unfold flowLineXL
  exact (Fin.cons_succ (α := fun _ => ℝ) _ _ i.rev).trans (by rw [Fin.rev_rev, hi])

/-- The record at time `q` holds the driver and the force values at time `q`. -/
theorem keyVals_shoreKey {a : Stage} (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (q : ℝ≥0) :
    keyVals (shoreKey k g a q) =
      (a.W q, fun i : Fin (recWord k g).left.length => a.V .left i q,
        fun j : Fin (recWord k g).right.length => a.V .right j q) := by
  have hm : min (((⌈q⌉₊ : ℚ≥0)) : ℝ≥0) q = q := by
    refine min_eq_right ?_
    push_cast
    exact Nat.le_ceil q
  change (StageLaw.reg a.W (min (((⌈q⌉₊ : ℚ≥0)) : ℝ≥0) q),
      (fun i : Fin (recWord k g).left.length =>
        StageLaw.reg (a.V .left i) (min (((⌈q⌉₊ : ℚ≥0)) : ℝ≥0) q)),
      (fun j : Fin (recWord k g).right.length =>
        StageLaw.reg (a.V .right j) (min (((⌈q⌉₊ : ℚ≥0)) : ℝ≥0) q))) = _
  rw [hm, StageLaw.reg_eq hW]
  simp only [StageLaw.reg_eq (hV _ _)]

/-- The chart shift is the forward image of the incoming start. -/
theorem fwdMap_start_eq_keyShift (hk : 0 < k) (hg : g.valid k) {a : Stage}
    (h : Good k (recWord k g, a)) {q : ℝ≥0} (hq : (q : ℝ≥0∞) < a.life)
    (halive : ∃ v, IsForwardSol a.toDrive.realDriver ((g.y - g.x : ℝ) : ℂ) q v) :
    fwdMap a.toDrive.realDriver q ((g.y - g.x : ℝ) : ℂ) =
      (keyShift (shoreKey k g a q) : ℂ) := by
  obtain ⟨hreg, -, ⟨β, hP⟩, -, -, -⟩ := good_spec h
  have hW : Continuous a.W := hreg.1.1
  have hV : ∀ s i, Continuous (a.V s i) := hreg.1.2.1
  have hVc : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
  have hV0 : a.toDrive.realDriver 0 = 0 := by
    change a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero]
    exact hreg.2.2.1
  have hVq : a.toDrive.realDriver (q : ℝ) = a.W q := by
    change a.W (q : ℝ).toNNReal = a.W q
    rw [Real.toNNReal_coe]
  have him : (fwdMap a.toDrive.realDriver q ((g.y - g.x : ℝ) : ℂ)).im = 0 := by
    obtain ⟨v, hv⟩ := halive
    rw [QuantumZipper.F1.fwdMap_eq_of_isForwardSol hv ⟨q.coe_nonneg, le_rfl⟩]
    exact QuantumZipper.im_isForwardSol_real hVc q.coe_nonneg hv q ⟨q.coe_nonneg, le_rfl⟩
  have hforce := N4_6ForwardMarks.force_images_actual hW hP hq
  have hw : (recWord k g).ordered := N5_2.word_ordered g.steps k g.x g.α
  suffices hre : (fwdMap a.toDrive.realDriver q ((g.y - g.x : ℝ) : ℂ)).re =
      keyShift (shoreKey k g a q) from
    Complex.ext (by simpa using hre) (by simpa using him)
  have hKV := keyVals_shoreKey (k := k) (g := g) hW hV q
  rcases lt_or_gt_of_ne hg.2.1 with hxy | hxy
  · have hX : 0 < g.y - g.x := by linarith
    have hex := start_mark_right hk hg hxy
    have hks : keyShift (shoreKey k g a q) = a.V .right hex.choose q - a.W q := by
      unfold keyShift
      rw [dif_pos hex, hKV]
    have hval : a.V .right hex.choose q =
        rightImg a.toDrive.realDriver (g.y - g.x) q := by
      have h1 := hforce.1 hex.choose
      rw [hex.choose_spec] at h1
      exact h1
    have hal : MartChar.RealFlow.Alive a.toDrive.realDriver (g.y - g.x) q :=
      (Certify2426.exists_isForwardSol_iff_alive hVc (by rw [hV0]; exact hX)).1 halive
    rw [hks, hval, MartChar.RealFlow.rightImg_eq_gImg hVc q.coe_nonneg hal, gImg, hVq,
      Certify2426.re_fwdMap_eq_cflow hVc (by rw [hV0]; exact hX) q.coe_nonneg halive]
    ring
  · have hX : g.y - g.x < 0 := by linarith
    have hex := start_mark_left hk hg hxy
    have hnr : ¬ ∃ j, (recWord k g).xR j = g.y - g.x := by
      rintro ⟨j, hj⟩
      have h0 : 0 ≤ (recWord k g).xR j := hw.2.2.2 j
      linarith
    have hks : keyShift (shoreKey k g a q) = a.V .left hex.choose q - a.W q := by
      unfold keyShift
      rw [dif_neg hnr, dif_pos hex, hKV]
    have hval : a.V .left hex.choose q =
        -rightImg (-a.toDrive.realDriver) (-(g.y - g.x)) q := by
      have h1 := hforce.2 hex.choose
      rw [hex.choose_spec] at h1
      exact h1
    have hal : MartChar.RealFlow.Alive (-a.toDrive.realDriver) (-(g.y - g.x)) q := by
      obtain ⟨v, hv⟩ := halive
      have h1 := Certify2426.isForwardSol_neg hv
      rw [← Complex.ofReal_neg] at h1
      refine (Certify2426.exists_isForwardSol_iff_alive (W := -a.toDrive.realDriver) hVc.neg
        ?_).1 ⟨_, h1⟩
      change -a.toDrive.realDriver 0 < -(g.y - g.x)
      rw [hV0]
      linarith
    have hfm : (fwdMap a.toDrive.realDriver q ((g.y - g.x : ℝ) : ℂ)).re =
        -cflow (-a.toDrive.realDriver) (-(g.y - g.x)) q :=
      Certify2426.re_fwdMap_eq_neg_cflow hVc (by rw [hV0]; exact hX) q.coe_nonneg halive
    rw [hks, hval, MartChar.RealFlow.rightImg_eq_gImg hVc.neg q.coe_nonneg hal, gImg, hfm]
    change _ = -(-a.toDrive.realDriver (q : ℝ) + cflow (-a.toDrive.realDriver) (-(g.y - g.x)) q)
      - a.W q
    rw [hVq]
    ring

end IGBlueprint.Lib.N27_3
