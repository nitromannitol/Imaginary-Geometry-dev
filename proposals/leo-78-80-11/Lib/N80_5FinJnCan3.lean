import IGBlueprint.Lib.N80_5FinJnCan2

/-! # Node 80.5: `CanonicalReading`: the initial path is read canonically (3 of 3)

Taken over from the other group, `80.5/CanonicalReading.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

noncomputable section PartsAll

set_option autoImplicit false

section PartRay

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric

open TopologicalSpace (NonemptyCompacts)

open scoped NNReal Real

namespace IGBlueprint.Piece.Ray

open IGBlueprint IGBlueprint.Lib

local instance : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] N21_3.ncSigma N21_3.ncBorel CurveBorel.sphMetric
  CurveBorel.sph_secondCountable

attribute [-instance] IGBlueprint.curveTopology

theorem exists_zero {α : Type*} [MeasurableSpace α] (f : α → ℂ → ℝ)
    (hf : ∀ w, Measurable fun a => f a w) :
    ∃ Z : α → ℂ, Measurable Z ∧ ∀ a, ContinuousOn (f a) half → (∀ w, 0 ≤ f a w) →
      ∀ w₀ ∈ half, f a w₀ = 0 → (∀ w ∈ half, f a w = 0 → w = w₀) → Z a = w₀ := by
  classical
  have hex : ∀ (n : ℕ) (a : α), ∃ k : ℕ, f a (dseq k) < 1 / (n + 1) ∨
      ∀ j, ¬ f a (dseq j) < 1 / (n + 1) := by
    intro n a
    by_cases h : ∃ j, f a (dseq j) < 1 / (n + 1)
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr (not_exists.1 h)⟩
  set κ : ℕ → α → ℕ := fun n a => Nat.find (hex n a) with hκ
  have hκm : ∀ n, Measurable (κ n) := by
    intro n
    refine measurable_find (hex n) fun k => ?_
    refine (measurableSet_lt (hf _) measurable_const).union ?_
    show MeasurableSet {a | ∀ j, ¬ f a (dseq j) < 1 / ((n : ℝ) + 1)}
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => (measurableSet_lt (hf _) measurable_const).compl
  have hd : ∀ n, Measurable fun a => dseq (κ n a) := fun n =>
    (measurable_from_nat (f := dseq)).comp (hκm n)
  refine ⟨fun a => ⟨limsup (fun n => (dseq (κ n a)).re) atTop,
    limsup (fun n => (dseq (κ n a)).im) atTop⟩, ?_, ?_⟩
  · have h1 : Measurable fun a => limsup (fun n => (dseq (κ n a)).re) atTop :=
      Measurable.limsup fun n => Complex.measurable_re.comp (hd n)
    have h2 : Measurable fun a => limsup (fun n => (dseq (κ n a)).im) atTop :=
      Measurable.limsup fun n => Complex.measurable_im.comp (hd n)
    exact Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2)
  intro a hc h0 w₀ hw₀ hz huniq
  have hsmall : ∀ n : ℕ, f a (dseq (κ n a)) < 1 / (n + 1) := by
    intro n
    have hj : ∃ j, f a (dseq j) < 1 / (n + 1) := by
      have h1 := (hc w₀ hw₀)
      have h2 : ∀ᶠ w in 𝓝[half] w₀, f a w < 1 / (n + 1) :=
        h1.eventually (gt_mem_nhds (by rw [hz]; positivity))
      obtain ⟨u, hu, husub⟩ := mem_nhdsWithin.1 h2
      have hopen : IsOpen (Subtype.val ⁻¹' u : Set half) := hu.preimage continuous_subtype_val
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq half).exists_mem_open hopen
        ⟨⟨w₀, hw₀⟩, husub.1⟩
      exact ⟨k, husub.2 ⟨hk, (TopologicalSpace.denseSeq half k).2⟩⟩
    rcases Nat.find_spec (hex n a) with h | h
    · exact h
    · obtain ⟨j, hj⟩ := hj
      exact absurd hj (h j)
  have hlim : Tendsto (fun n => dseq (κ n a)) atTop (𝓝 w₀) := by
    have hcomp : IsCompact half := isCompact_closedBall _ _
    have hmem : ∀ n, dseq (κ n a) ∈ half := fun n => (TopologicalSpace.denseSeq half _).2
    refine hcomp.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) fun w hw hcl => ?_
    refine huniq w hw ?_
    obtain ⟨φ, hφ, hlim⟩ := TopologicalSpace.FirstCountableTopology.tendsto_subseq hcl
    have h1 : Tendsto (fun n => f a (dseq (κ (φ n) a))) atTop (𝓝 (f a w)) :=
      (hc w hw).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hmem _⟩)
    have h2 : Tendsto (fun n => f a (dseq (κ (φ n) a))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => h0 _) (fun n => (hsmall (φ n)).le.trans ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact tendsto_nhds_unique h1 h2
  have h1 : limsup (fun n => (dseq (κ n a)).re) atTop = w₀.re :=
    ((Complex.continuous_re.tendsto w₀).comp hlim).limsup_eq
  have h2 : limsup (fun n => (dseq (κ n a)).im) atTop = w₀.im :=
    ((Complex.continuous_im.tendsto w₀).comp hlim).limsup_eq
  exact Complex.ext h1 h2

/-- the radial solutions do not decrease in modulus -/
theorem norm_diskSol_mono {W : Angle} {t : ℝ≥0} {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W t z y)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) : ‖y u‖ ≤ ‖y t‖ := by
  have hD : ∀ v ∈ Icc (0 : ℝ) t, ‖y v‖ < 1 := fun v hv => mem_ball_zero_iff.1 (h.2.1 hv)
  have hyc : ContinuousOn y (Icc 0 (t : ℝ)) := fun v hv => (h.2.2 v hv).continuousWithinAt
  have hre : ∀ ξ : ℂ, ‖ξ‖ < 1 → 0 ≤ (radQ ξ).re := by
    intro ξ hξ
    have e : (radQ ξ).re = (1 - Complex.normSq ξ) / Complex.normSq (1 - ξ) := by
      unfold radQ
      rw [Complex.div_re, ← add_div]
      congr 1
      simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.normSq_apply]
      ring
    rw [e]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg ξ]
  set N : ℝ → ℝ := fun v => (y v).re * (y v).re + (y v).im * (y v).im with hN
  have hNn : ∀ v, N v = ‖y v‖ ^ 2 := fun v => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hmono : MonotoneOn N (Icc 0 (t : ℝ)) := by
    set d : ℝ → ℂ := fun v => y v * radQ (y v * cis (-W v.toNNReal)) with hd
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun v => (d v).re * (y v).re + (y v).re * (d v).re +
        ((d v).im * (y v).im + (y v).im * (d v).im))
      (convex_Icc _ _) ?_ (fun v hv => ?_) (fun v hv => ?_)
    · exact ((Complex.continuous_re.comp_continuousOn hyc).mul
        (Complex.continuous_re.comp_continuousOn hyc)).add
        ((Complex.continuous_im.comp_continuousOn hyc).mul
          (Complex.continuous_im.comp_continuousOn hyc))
    · have hv' := interior_subset hv
      have h1 := (h.2.2 v hv').mono (interior_subset (s := Icc (0 : ℝ) t))
      have r : HasDerivWithinAt (fun v => (y v).re) (d v).re (interior (Icc (0 : ℝ) t)) v :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt v h1
      have i : HasDerivWithinAt (fun v => (y v).im) (d v).im (interior (Icc (0 : ℝ) t)) v :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt v h1
      exact (r.mul r).add (i.mul i)
    · have hv' := interior_subset hv
      set ξ := y v * cis (-W v.toNNReal) with hξ
      have h2 : ‖ξ‖ < 1 := by rw [hξ, norm_mul, norm_cis, mul_one]; exact hD v hv'
      have e : (d v).re * (y v).re + (y v).re * (d v).re +
          ((d v).im * (y v).im + (y v).im * (d v).im) =
          2 * ((y v).re * (y v).re + (y v).im * (y v).im) * (radQ ξ).re := by
        simp only [hd, ← hξ, Complex.mul_re, Complex.mul_im]
        ring
      rw [e]
      have := hre ξ h2
      have : 0 ≤ (y v).re * (y v).re + (y v).im * (y v).im :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      positivity
  have h1 := hmono hu ⟨t.coe_nonneg, le_rfl⟩ hu.2
  rw [hNn, hNn] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

def z0 : ℂ := 1 / 2

theorem norm_z0 : ‖z0‖ = 1 / 2 := by simp [z0]

theorem z0_mem : z0 ∈ D := mem_ball_zero_iff.2 (by rw [norm_z0]; norm_num)

/-- **The radial field at time `0` read from the preimages of `z0`.** -/
theorem tendsto_preimage {W : Angle} (hW : Continuous W) {t : ℕ → ℝ≥0} (ht0 : ∀ n, 0 < t n)
    (ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 0)) {w : ℕ → ℂ} {y : ℕ → ℝ → ℂ}
    (hy : ∀ n, DiskSol W (t n) (w n) (y n)) (hend : ∀ n, y n (t n) = z0) :
    Tendsto (fun n => (z0 - w n) / (t n : ℝ)) atTop (𝓝 (z0 * radQ (z0 * cis (-W 0)))) := by
  set G : ℂ → ℝ≥0 → ℂ := fun v u => v * radQ (v * cis (-W u)) with hG
  have hle : ∀ n, ∀ u ∈ Icc (0 : ℝ) (t n), ‖y n u‖ ≤ 1 / 2 := fun n u hu => by
    have := norm_diskSol_mono (hy n) hu
    rwa [hend n, norm_z0] at this
  have hQ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 / 2 → ‖radQ ξ‖ ≤ 3 := by
    intro ξ hξ
    have h1 : 1 / 2 ≤ ‖1 - ξ‖ := by
      have := norm_sub_norm_le (1 : ℂ) ξ
      rw [norm_one] at this
      linarith
    unfold radQ
    rw [norm_div, div_le_iff₀ (by linarith)]
    have := norm_add_le (1 : ℂ) ξ
    rw [norm_one] at this
    linarith
  have hbd : ∀ n, ∀ u ∈ Icc (0 : ℝ) (t n), ‖G (y n u) u.toNNReal‖ ≤ 3 / 2 := by
    intro n u hu
    have h1 := hle n u hu
    have h2 := hQ (y n u * cis (-W u.toNNReal)) (by rwa [norm_mul, norm_cis, mul_one])
    simp only [hG, norm_mul]
    nlinarith [norm_nonneg (y n u), norm_nonneg (radQ (y n u * cis (-W u.toNNReal)))]
  have hderiv : ∀ n, ∀ u ∈ Icc (0 : ℝ) (t n),
      HasDerivWithinAt (y n) (G (y n u) u.toNNReal) (Icc 0 (t n : ℝ)) u := fun n u hu =>
    (hy n).2.2 u hu
  have hnear : ∀ n, ∀ u ∈ Icc (0 : ℝ) (t n), ‖y n u - z0‖ ≤ 3 / 2 * (t n : ℝ) := by
    intro n u hu
    have htm : (t n : ℝ) ∈ Icc (0 : ℝ) (t n) := ⟨(t n).coe_nonneg, le_rfl⟩
    have h1 := (convex_Icc (0 : ℝ) (t n)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hderiv n) (hbd n) htm hu
    rw [hend n] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2)]
    linarith [hu.1]
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hcont : ContinuousAt (fun p : ℂ × ℝ => p.1 * radQ (p.1 * cis (-W p.2.toNNReal))) (z0, 0) := by
    have hc : Continuous fun p : ℂ × ℝ => cis (-W p.2.toNNReal) := by
      unfold cis
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (hW.comp (continuous_real_toNNReal.comp continuous_snd)).neg).mul continuous_const)
    have h1 : Continuous fun p : ℂ × ℝ => p.1 * cis (-W p.2.toNNReal) := continuous_fst.mul hc
    refine continuousAt_fst.mul ?_
    unfold radQ
    refine (continuousAt_const.add h1.continuousAt).div
      (continuousAt_const.sub h1.continuousAt) ?_
    intro h
    have h2 : ‖z0 * cis (-W (0 : ℝ).toNNReal)‖ = 1 / 2 := by rw [norm_mul, norm_cis, mul_one, norm_z0]
    rw [sub_eq_zero] at h
    rw [show z0 * cis (-W (0 : ℝ).toNNReal) = 1 from h.symm, norm_one] at h2
    norm_num at h2
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (δ / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have htn : (0 : ℝ) < t n := by exact_mod_cast ht0 n
  have hsmall : (t n : ℝ) < δ / 2 := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos htn] at this
  set L := z0 * radQ (z0 * cis (-W 0)) with hL
  have hclose : ∀ u ∈ Icc (0 : ℝ) (t n), ‖G (y n u) u.toNNReal - L‖ ≤ ε / 2 := by
    intro u hu
    have h1 : dist ((y n u, u) : ℂ × ℝ) (z0, 0) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm]
        exact (hnear n u hu).trans_lt (by linarith)
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        linarith [hu.2]
    have h2 := hc h1
    rw [dist_eq_norm] at h2
    simp only [Real.toNNReal_zero] at h2
    exact h2.le
  have htm : (t n : ℝ) ∈ Icc (0 : ℝ) (t n) := ⟨(t n).coe_nonneg, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) (t n) := ⟨le_rfl, (t n).coe_nonneg⟩
  have h1 := (convex_Icc (0 : ℝ) (t n)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => y n u - (u : ℂ) * L) (f' := fun u => G (y n u) u.toNNReal - L) (C := ε / 2)
    (fun u hu => by
      have h2 : HasDerivWithinAt (fun u : ℝ => (u : ℂ) * L) L (Icc 0 (t n : ℝ)) u := by
        have := ((hasDerivWithinAt_id u (Icc 0 (t n : ℝ))).ofReal_comp).mul_const L
        simpa using this
      exact (hderiv n u hu).sub h2) hclose h0m htm
  simp only [hend n, (hy n).1, Complex.ofReal_zero, zero_mul, sub_zero] at h1
  rw [Real.norm_of_nonneg (t n).coe_nonneg] at h1
  have htc : ((t n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htn.ne'
  rw [dist_eq_norm]
  have e : (z0 - w n) / ((t n : ℝ) : ℂ) - L = (z0 - (t n : ℝ) * L - w n) / ((t n : ℝ) : ℂ) := by
    field_simp
    ring
  rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg (t n).coe_nonneg, div_lt_iff₀ htn]
  refine h1.trans_lt ?_
  have := mul_pos hε htn
  nlinarith

theorem cis_of_quot {a q : ℂ} (ha : ‖a‖ < 1) (hq : q = radQ a) : (q - 1) / (q + 1) = a := by
  have h1 : (1 : ℂ) - a ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at ha
    exact lt_irrefl _ ha
  have e1 : q - 1 = 2 * a / (1 - a) := by rw [hq]; unfold radQ; field_simp; ring
  have e2 : q + 1 = 2 / (1 - a) := by rw [hq]; unfold radQ; field_simp; ring
  rw [e1, e2]
  field_simp

/-- **The circle driver is a Borel function of the time and the path.** -/
theorem exists_driver :
    ∃ u : ℝ × Starts → ℝ → ℂ, (∀ s, Measurable fun p => u p s) ∧
      ∀ e : PlaneRay, ∀ he : e.generated, ∀ T s : ℝ,
        u (T, stopped e T (he T)) s = cis (e.U (min s T)) := by
  obtain ⟨G, hG, hGread⟩ := N27_1.exists_hull_chart
  -- the preimage of `z0` under the radial map from `q` to `q + h`
  have hsel : ∀ q h : ℝ × Starts → ℝ, Measurable q → Measurable h →
      ∃ Z : ℝ × Starts → ℂ, Measurable Z ∧ ∀ e : PlaneRay, ∀ he : e.generated, ∀ T : ℝ,
        ∀ r : ℝ≥0, (r : ℝ) = h (T, stopped e T (he T)) →
          q (T, stopped e T (he T)) + h (T, stopped e T (he T)) ≤ T →
          Z (T, stopped e T (he T)) = radialInv (e.inward (q (T, stopped e T (he T)))).W r z0 := by
    intro q h hq hh
    set f : ℝ × Starts → ℂ → ℝ := fun p w =>
      dist (G (piece (q p) p.2, w)) (G (piece (q p + h p) p.2, z0)) with hf
    have hfm : ∀ w, Measurable fun p => f p w := by
      intro w
      refine Measurable.dist ?_ ?_
      · exact hG.comp ((measurable_piece hq measurable_snd).prodMk measurable_const)
      · exact hG.comp ((measurable_piece (hq.add hh) measurable_snd).prodMk measurable_const)
    obtain ⟨Z, hZ, hZu⟩ := exists_zero f hfm
    refine ⟨Z, hZ, fun e he T r hr hle => ?_⟩
    set p : ℝ × Starts := (T, stopped e T (he T)) with hp
    set s := q p with hs
    have hsr : s + (r : ℝ) ≤ T := by rw [hr]; exact hle
    have hsT : s ≤ T := le_trans (by linarith [r.coe_nonneg]) hsr
    have hK : ∀ q' ≤ T, (piece q' p.2 : Set ℂ) = e.trace q' := fun q' hq' =>
      initial_stopped e T (he T) q' hq'
    have hstep := (((he T).2.2.2 s hsT).2.2.2 r hsr)
    have hat := ((he T).2.2.2 s hsT).2.1.1
    set W := (e.inward s).W with hW
    have hWc : Continuous fun v : ℝ => W v.toNNReal := by
      show Continuous fun v : ℝ => e.w s - (e.U (s + v.toNNReal) - e.U s)
      exact continuous_const.sub (((continuousU_of_generated he).comp (continuous_const.add
        (NNReal.continuous_coe.comp continuous_real_toNNReal))).sub continuous_const)
    set w₀ := radialInv W r z0 with hw₀
    have hw₀D : ‖w₀‖ ≤ 1 / 2 := by
      have h1 := N20_1.norm_radialInv_le (W := W) (T := r) hWc.continuousOn (r := 1 / 2)
        (by norm_num) (z := z0) norm_z0.le
      refine h1.trans ?_
      have : Real.exp (-((r : ℝ) * (1 - 1 / 2) / (1 + 1 / 2))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg
          (mul_nonneg r.coe_nonneg (by norm_num)) (by norm_num)))
      nlinarith
    have hw₀h : w₀ ∈ half := mem_closedBall_zero_iff.2 hw₀D
    have hsub : half ⊆ D := fun w hw =>
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num))
    have hGs : ∀ w ∈ half, G (piece s p.2, w) = e.inv s (pt w) := fun w hw =>
      hGread e he s _ (hK s hsT) w (subset_closure (hsub hw))
    have hGt : G (piece (s + h p) p.2, z0) = e.inv s (pt w₀) := by
      rw [← hr, hGread e he (s + r) _ (hK _ hsr) z0 (subset_closure z0_mem)]
      exact hstep.2.2 z0 (subset_closure z0_mem)
    have hfs : ∀ w, f p w = dist (G (piece s p.2, w)) (e.inv s (pt w₀)) := fun w => by
      simp only [hf, ← hs, hGt]
    have hcont : ContinuousOn (fun w => e.inv s (pt w)) half := by
      refine hat.1.2.comp OnePoint.continuous_coe.continuousOn fun w hw => ?_
      exact subset_closure ⟨w, hsub hw, rfl⟩
    have hinj : InjOn (e.inv s) disc := hat.1.1.2.2.1.injOn
    refine hZu p ?_ (fun w => dist_nonneg) w₀ hw₀h ?_ ?_
    · have hd : ContinuousOn (fun w => dist (e.inv s (pt w)) (e.inv s (pt w₀))) half :=
        fun w hw => (hcont w hw).dist continuousWithinAt_const
      refine hd.congr fun w hw => ?_
      rw [hfs, hGs w hw]
    · rw [hfs, hGs w₀ hw₀h, dist_self]
    · intro w hw h0
      rw [hfs, hGs w hw, dist_eq_zero] at h0
      exact OnePoint.coe_injective (hinj ⟨w, hsub hw, rfl⟩ ⟨w₀, hsub hw₀h, rfl⟩ h0)
  -- the driver before the time `T`
  have hbefore : ∀ q : ℝ × Starts → ℝ, Measurable q →
      ∃ v : ℝ × Starts → ℂ, Measurable v ∧ ∀ e : PlaneRay, ∀ he : e.generated, ∀ T : ℝ,
        q (T, stopped e T (he T)) < T → v (T, stopped e T (he T)) = cis (e.U (q (T, stopped e T (he T)))) := by
    intro q hq
    set h : ℕ → ℝ × Starts → ℝ := fun n p => (p.1 - q p) / (n + 1) with hh
    have hhm : ∀ n, Measurable (h n) := fun n => (measurable_fst.sub hq).div_const _
    choose Z hZ hZr using fun n => hsel q (h n) hq (hhm n)
    set Q : ℕ → ℝ × Starts → ℂ := fun n p => (z0 - Z n p) / ((h n p : ℝ) : ℂ) / z0 with hQ
    set v : ℕ → ℝ × Starts → ℂ := fun n p => (Q n p - 1) / (Q n p + 1) / z0 with hv
    have hvm : ∀ n, Measurable (v n) := by
      intro n
      have hQm : Measurable (Q n) :=
        ((measurable_const.sub (hZ n)).div
          (Complex.measurable_ofReal.comp (hhm n))).div_const _
      exact ((hQm.sub_const _).div (hQm.add_const _)).div_const _
    refine ⟨fun p => ⟨limsup (fun n => (v n p).re) atTop, limsup (fun n => (v n p).im) atTop⟩,
      ?_, fun e he T hlt => ?_⟩
    · have h1 : Measurable fun p => limsup (fun n => (v n p).re) atTop :=
        Measurable.limsup fun n => Complex.measurable_re.comp (hvm n)
      have h2 : Measurable fun p => limsup (fun n => (v n p).im) atTop :=
        Measurable.limsup fun n => Complex.measurable_im.comp (hvm n)
      exact Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2)
    set p : ℝ × Starts := (T, stopped e T (he T)) with hp
    set s := q p with hs
    have hpos : ∀ n, 0 < h n p := fun n => div_pos (sub_pos.2 hlt) (by positivity)
    set r : ℕ → ℝ≥0 := fun n => (h n p).toNNReal with hr
    have hrc : ∀ n, (r n : ℝ) = h n p := fun n => Real.coe_toNNReal _ (hpos n).le
    have hsr : ∀ n, s + h n p ≤ T := by
      intro n
      have : h n p ≤ T - s := div_le_self (sub_pos.2 hlt).le (by simp)
      linarith
    set W := (e.inward s).W with hW
    have hWc : Continuous W := by
      show Continuous fun x : ℝ≥0 => e.w s - (e.U (s + x) - e.U s)
      exact continuous_const.sub (((continuousU_of_generated he).comp
        (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
    have hsol : ∀ n, ∃ y, DiskSol W (r n) (Z n p) y ∧ y (r n) = z0 := by
      intro n
      have hstep := (((he T).2.2.2 s hlt.le).2.2.2 (r n) (by rw [hrc]; exact hsr n))
      have hdg := hstep.1
      have e1 : Z n p = radialInv W (r n) z0 := hZr n e he T (r n) (hrc n) (hsr n)
      have hmem : Z n p ∈ radialDomain W (r n) := by rw [e1]; exact hdg.2.2.1.mapsTo z0_mem
      have hmap : radialMap W (r n) (Z n p) = z0 := by rw [e1]; exact hdg.2.2.2.1.1 z0_mem
      have hy : DiskSol W (r n) (Z n p) (Classical.epsilon (DiskSol W (r n) (Z n p))) :=
        Classical.epsilon_spec (p := DiskSol W (r n) (Z n p)) hmem
      exact ⟨_, hy, hmap⟩
    choose y hy hend using hsol
    have htend : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T - s)
      simp only [mul_one_div, mul_zero] at this
      exact this.congr fun n => (hrc n).symm
    have hlim := tendsto_preimage hWc (fun n => by
      have := hpos n
      rw [← hrc n] at this
      exact_mod_cast this) htend hy hend
    have hz : z0 ≠ 0 := by simp [z0]
    have hQlim : Tendsto (fun n => Q n p) atTop (𝓝 (radQ (z0 * cis (-W 0)))) := by
      have h1 := hlim.div_const z0
      rw [mul_div_cancel_left₀ _ hz] at h1
      refine h1.congr fun n => ?_
      simp only [hQ, hrc]
    have ha : ‖z0 * cis (-W 0)‖ < 1 := by rw [norm_mul, norm_cis, mul_one, norm_z0]; norm_num
    have hQ1 : radQ (z0 * cis (-W 0)) + 1 ≠ 0 := by
      intro h0
      have h1 : (1 : ℂ) - z0 * cis (-W 0) ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        rw [← h, norm_one] at ha
        exact lt_irrefl _ ha
      unfold radQ at h0
      rw [div_add_one h1, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · rw [show (1 : ℂ) + z0 * cis (-W 0) + (1 - z0 * cis (-W 0)) = 2 by ring] at h0
        norm_num at h0
      · exact h1 h0
    have hvlim : Tendsto (fun n => v n p) atTop (𝓝 (cis (-W 0))) := by
      have h1 := ((hQlim.sub_const 1).div (hQlim.add_const 1) hQ1).div_const z0
      rw [cis_of_quot ha rfl, mul_div_cancel_left₀ _ hz] at h1
      exact h1
    have hcis : cis (-W 0) = cis (e.U s) := by
      have h0 : -W 0 = -(e.w s) := by
        show -(e.w s - (e.U (s + (0 : ℝ≥0)) - e.U s)) = _
        simp
      rw [h0]
      unfold PlaneRay.w fracTurn
      rw [neg_neg]
      have h1 := Complex.norm_mul_exp_arg_mul_I (cis (e.U s))
      rw [norm_cis, Complex.ofReal_one, one_mul] at h1
      exact h1
    have h1 : limsup (fun n => (v n p).re) atTop = (cis (e.U s)).re := by
      rw [← hcis]
      exact ((Complex.continuous_re.tendsto _).comp hvlim).limsup_eq
    have h2 : limsup (fun n => (v n p).im) atTop = (cis (e.U s)).im := by
      rw [← hcis]
      exact ((Complex.continuous_im.tendsto _).comp hvlim).limsup_eq
    exact Complex.ext h1 h2
  -- all times
  choose v0 hv0m hv0 using fun s : ℝ => hbefore (fun _ => s) measurable_const
  choose v1 hv1m hv1 using fun n : ℕ =>
    hbefore (fun p => p.1 - 1 / (n + 1)) (measurable_fst.sub_const _)
  set vT : ℝ × Starts → ℂ := fun p =>
    ⟨limsup (fun n => (v1 n p).re) atTop, limsup (fun n => (v1 n p).im) atTop⟩ with hvT
  have hvTm : Measurable vT := by
    have h1 : Measurable fun p => limsup (fun n => (v1 n p).re) atTop :=
      Measurable.limsup fun n => Complex.measurable_re.comp (hv1m n)
    have h2 : Measurable fun p => limsup (fun n => (v1 n p).im) atTop :=
      Measurable.limsup fun n => Complex.measurable_im.comp (hv1m n)
    exact Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2)
  refine ⟨fun p s => if s < p.1 then v0 s p else vT p, fun s => ?_, fun e he T s => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) (hv0m s) hvTm
  by_cases hs : s < T
  · show (if s < T then _ else _) = _
    rw [if_pos hs, min_eq_left hs.le]
    exact hv0 s e he T hs
  · show (if s < T then _ else _) = _
    rw [if_neg hs, min_eq_right (not_lt.1 hs)]
    have hlim : Tendsto (fun n => v1 n (T, stopped e T (he T))) atTop (𝓝 (cis (e.U T))) := by
      have hc : Continuous fun x => cis (e.U x) := by
        unfold cis
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuousU_of_generated he)).mul continuous_const)
      have h1 : Tendsto (fun n : ℕ => T - 1 / ((n : ℝ) + 1)) atTop (𝓝 T) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub T
      refine ((hc.tendsto T).comp h1).congr fun n => ?_
      refine (hv1 n e he T ?_).symm
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      show T - 1 / ((n : ℝ) + 1) < T
      linarith
    refine Complex.ext ?_ ?_
    · exact ((Complex.continuous_re.tendsto _).comp hlim).limsup_eq
    · exact ((Complex.continuous_im.tendsto _).comp hlim).limsup_eq

/-- **A ray is read from its stub up to the stub time.** -/
theorem ray_reading :
    ∃ (τ : Curve → ℝ) (H u : Curve → ℝ → ℂ), Measurable τ ∧ (∀ s, Measurable fun c => H c s) ∧
      (∀ s, Measurable fun c => u c s) ∧ (∀ c, Continuous (H c)) ∧
      (∀ (e : PlaneRay) (T : ℝ), e.geometricTo T → τ (e.prefixTo T) = T ∧
        ∀ s, H (e.prefixTo T) s = e.η (min s T)) ∧
      ∀ e : PlaneRay, e.generated → ∀ T s : ℝ, u (e.prefixTo T) s = cis (e.U (min s T)) := by
  obtain ⟨ψ, hψ, hψe⟩ := exists_code
  obtain ⟨u, hu, hue⟩ := exists_driver
  classical
  have hzero : (0 : C(ℝ, ℂ)) ∈ Starts := tendsto_const_nhds
  have hmem : ∀ c : Curve, (if (ψ c).2 ∈ Starts then (ψ c).2 else 0) ∈ Starts := fun c => by
    split_ifs with h
    · exact h
    · exact hzero
  set φ : Curve → Starts := fun c => ⟨if (ψ c).2 ∈ Starts then (ψ c).2 else 0, hmem c⟩ with hφ
  have hφm : Measurable φ :=
    (Measurable.ite (measurableSet_starts.preimage (measurable_snd.comp hψ))
      (measurable_snd.comp hψ) measurable_const).subtype_mk
  refine ⟨fun c => (ψ c).1, fun c => (ψ c).2, fun c s => u ((ψ c).1, φ c) s,
    measurable_fst.comp hψ, fun s => ?_, fun s => ?_, fun c => (ψ c).2.continuous,
    fun e T he => ?_, fun e he T s => ?_⟩
  · exact ((continuous_eval_const s).measurable.comp (measurable_snd.comp hψ))
  · exact (hu s).comp ((measurable_fst.comp hψ).prodMk hφm)
  · obtain ⟨h1, h2⟩ := hψe e T he
    exact ⟨h1, h2⟩
  obtain ⟨h1, h2⟩ := hψe e T (he T)
  have h3 : (ψ (e.prefixTo T)).2 = (stopped e T (he T)).1 := ContinuousMap.ext h2
  have h4 : φ (e.prefixTo T) = stopped e T (he T) := by
    have h5 : (ψ (e.prefixTo T)).2 ∈ Starts := by rw [h3]; exact (stopped e T (he T)).2
    refine Subtype.ext ?_
    show (if (ψ (e.prefixTo T)).2 ∈ Starts then (ψ (e.prefixTo T)).2 else 0) = _
    rw [if_pos h5]
    exact h3
  show u ((ψ (e.prefixTo T)).1, φ (e.prefixTo T)) s = _
  rw [h1, h4]
  exact hue e he T s

end IGBlueprint.Piece.Ray

end PartRay

section PartAssemble

open MeasureTheory Set Filter Topology Metric

open scoped NNReal Real

namespace IGBlueprint.Piece.Assemble

open IGBlueprint IGBlueprint.Lib

theorem cis_add' (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fracTurn_add {a k : ℝ} (hk : cis k = 1) : fracTurn (a + k) = fracTurn a := by
  unfold fracTurn
  rw [cis_add', hk, mul_one]

/-- A ray which agrees up to `T` with a geometric ray, the driver up to a whole number of turns,
is geometric up to `T`. -/
theorem geometric_congr {b e : PlaneRay} {T k : ℝ} (he : e.geometricTo T) (hk : cis k = 1)
    (hU : ∀ s ≤ T, b.U s = e.U s + k) (hη : ∀ s ≤ T, b.η s = e.η s)
    (hX : ∀ s ≤ T, b.X s ∈ Icc 0 fullTurn) (hUc : Continuous b.U) (hηc : Continuous b.η) :
    b.geometricTo T := by
  refine ⟨he.1.congr' ?_, hUc.continuousOn, hηc.continuousOn, fun s hs => ?_⟩
  · filter_upwards [eventually_le_atBot T] with s hs using (hη s hs).symm
  have htrace : ∀ s ≤ T, b.trace s = e.trace s := fun s hs => by
    unfold PlaneRay.trace
    congr 1
    exact image_congr fun v hv => hη v ((mem_Iic.1 hv).trans hs)
  have hinv : ∀ s ≤ T, b.inv s = e.inv s := fun s hs => by
    unfold PlaneRay.inv
    rw [htrace s hs]
  have hw : b.w s = e.w s := by
    unfold PlaneRay.w
    rw [hU s hs, fracTurn_add hk]
  have hW : ∀ t : ℝ≥0, s + t ≤ T → EqOn (b.inward s).W (e.inward s).W (Iic t) := by
    intro t ht v hv
    have hv' : s + v ≤ T := by
      have : (v : ℝ) ≤ t := by exact_mod_cast (mem_Iic.1 hv)
      linarith
    show b.w s - (b.U (s + v) - b.U s) = e.w s - (e.U (s + v) - e.U s)
    rw [hw, hU _ hv', hU s hs]
    ring
  obtain ⟨-, hat, htip, hstep⟩ := he.2.2.2 s hs
  refine ⟨hX s hs, ?_, ?_, fun t ht => ?_⟩
  · unfold PlaneRay.atTip
    rw [htrace s hs, hinv s hs, hw, hη s hs]
    exact hat
  · refine htip.congr fun t ht => ?_
    exact N27_1.DiskCongr.radialTip_congr (hW t ht) le_rfl
  obtain ⟨h1, h2, h3⟩ := hstep t ht
  have htip' : (b.inward s).tip t = (e.inward s).tip t :=
    N27_1.DiskCongr.radialTip_congr (hW t ht) le_rfl
  have hinv' : (b.inward s).inv t = (e.inward s).inv t :=
    N27_1.DiskCongr.radialInv_congr (hW t ht)
  refine ⟨N27_1.DiskCongr.diskGenerated_congr (hW t ht).symm h1, ?_, fun z hz => ?_⟩
  · rw [hinv s hs, htip', hη _ ht]
    exact h2
  · rw [hinv _ ht, hinv s hs, hinv']
    exact h3 z hz

theorem passive_congr {b e : PlaneRay} {T : ℝ} (hU : ∀ s ≤ T, b.U s = e.U s)
    (hX : ∀ s ≤ T, b.X s = e.X s) (h : e.passiveTo T) : b.passiveTo T := by
  have hcut : ∀ s ≤ T, b.cut s = e.cut s := fun s hs => by
    unfold PlaneRay.cut
    rw [hX s hs]
  have hold : ∀ s t, s < t → t ≤ T → ∀ x y, b.oldPoint s t x y ↔ e.oldPoint s t x y := by
    intro s t hst ht x y
    have hle : ∀ v ∈ Icc s t, b.U v = e.U v := fun v hv => hU v (hv.2.trans ht)
    have hs := hle s ⟨le_rfl, hst.le⟩
    have ht' := hle t ⟨hst.le, le_rfl⟩
    constructor <;> rintro ⟨g, h1, h2, h3⟩
    · refine ⟨g, hs ▸ h1, ht' ▸ h2, fun v hv => ?_⟩
      rw [← hle v hv]
      exact h3 v hv
    · refine ⟨g, hs.symm ▸ h1, ht'.symm ▸ h2, fun v hv => ?_⟩
      rw [hle v hv]
      exact h3 v hv
  refine ⟨fun s t hst ht x y hxy => ?_, fun s t hst ht => ?_⟩
  · rw [hcut s (hst.le.trans ht), hcut t ht]
    exact h.1 s t hst ht x y ((hold s t hst ht x y).1 hxy)
  have hS : {y | ∃ x, b.oldPoint s t x y} = {y | ∃ x, e.oldPoint s t x y} := by
    ext y
    exact exists_congr fun x => hold s t hst ht x y
  intro S hne
  have h' := h.2 s t hst ht
  simp only [S] at hne ⊢
  rw [hS] at hne ⊢
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hcut t ht]
    exact (h' hne).1
  · rw [hcut t ht]
    rw [hcut s (hst.le.trans ht)] at hy
    exact (h' hne).2 y ((hold s t hst ht _ y).1 hy)

theorem measurable_lift {α : Type} [MeasurableSpace α] (z : α → ℝ → ℂ)
    (hz : ∀ s, Measurable fun x => z x s) (a r : ℝ) :
    Measurable fun x => N21_3.liftInc (z x) a r := by
  have hy : Measurable fun x => fun s => (z x s, (0 : ℂ)) :=
    measurable_pi_iff.2 fun s => (hz s).prodMk measurable_const
  have h := (N21_3.measurable_liftInc a r).comp hy
  simpa only [Function.comp_def] using h

/-- **A measurable choice of the ray up to its exit.** -/
theorem assemble {α : Type} [MeasurableSpace α] {P : Measure α} {V : Window}
    (hV0 : (0 : ℂ) ∈ points V) (c : α → Curve) (hc : Measurable c) (g : α → ℝ → ℂ)
    (h : ∀ᵐ x ∂P, ∃ (e₀ e₁ : PlaneRay) (T : ℝ), e₀.generated ∧ e₁.geometricTo T ∧
      c x = e₀.prefixTo T ∧ c x = e₁.prefixTo T ∧ g x = e₁.η ∧ ∃ s ≤ T, e₁.η s ∉ points V) :
    ∃ a : α → PlaneRay, AEMeasurable a P ∧ ∀ᵐ x ∂P, (a x).stoppedAt V ∧
      (a x).canonicalTo ((a x).exitTime V) ∧ ∀ s ≤ (a x).exitTime V, (a x).η s = g x s := by
  classical
  have hVo : IsOpen (points V) := V.isOpen
  set good : α → Prop := fun x => ∃ (e₀ e₁ : PlaneRay) (T : ℝ), e₀.generated ∧ e₁.geometricTo T ∧
      c x = e₀.prefixTo T ∧ c x = e₁.prefixTo T ∧ g x = e₁.η ∧ ∃ s ≤ T, e₁.η s ∉ points V
    with hgood
  set E : Set α := (toMeasurable P {x | ¬ good x})ᶜ with hE
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEg : ∀ x ∈ E, good x := fun x hx => by
    by_contra hn
    exact hx (subset_toMeasurable _ _ hn)
  have hEae : ∀ᵐ x ∂P, x ∈ E := by
    refine compl_mem_ae_iff.2 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 h
  obtain ⟨τ₀, H, u, -, hH, hu, hHc, hread, hreadu⟩ := Ray.ray_reading
  obtain ⟨S, hSm, hS⟩ := Sep.separator_exists
  set H' : α → ℝ → ℂ := fun x s => if x ∈ E then H (c x) s else 0 with hH'
  set z : α → ℝ → ℂ := fun x s => if x ∈ E then u (c x) s else 1 with hz
  set Φ : α → ℝ → ℝ := fun x s => Complex.arg (z x 0) +
    (if 0 ≤ s then N21_3.liftInc (z x) 0 s else -(N21_3.liftInc (z x) s (-s))) with hΦ
  set W : α → ℝ → ℝ := fun x s => if x ∈ E then Φ x s else 0 with hW
  have hzm : ∀ s, Measurable fun x => z x s := fun s =>
    Measurable.ite hEm ((hu s).comp hc) measurable_const
  have hlm : ∀ a r : ℝ, Measurable fun x => N21_3.liftInc (z x) a r := by
    exact measurable_lift z hzm
  have hWm : ∀ s, Measurable fun x => W x s := by
    intro s
    refine Measurable.ite hEm ?_ measurable_const
    refine ((Complex.measurable_arg.comp (hzm 0))).add ?_
    by_cases hs : 0 ≤ s
    · simp only [if_pos hs]; exact hlm _ _
    · simp only [if_neg hs]; exact (hlm _ _).neg
  have hH'm : ∀ s, Measurable fun x => H' x s := fun s =>
    Measurable.ite hEm ((hH s).comp hc) measurable_const
  have hH'c : ∀ x, Continuous (H' x) := by
    intro x
    by_cases hx : x ∈ E
    · have : H' x = H (c x) := funext fun s => if_pos hx
      rw [this]; exact hHc _
    · have : H' x = fun _ => 0 := funext fun s => if_neg hx
      rw [this]; exact continuous_const
  -- what is known at a good point
  have key : ∀ x ∈ E, ∃ (e₀ e₁ : PlaneRay) (T k : ℝ), e₀.generated ∧ g x = e₁.η ∧ cis k = 1 ∧
      (∀ s, W x s = e₀.U (min s T) + k) ∧ (∀ s, H' x s = e₀.η (min s T)) ∧
      (∀ s, H' x s = e₁.η (min s T)) ∧ ∃ s ≤ T, e₁.η s ∉ points V := by
    intro x hx
    obtain ⟨e₀, e₁, T, h0, h1, hc0, hc1, hg, hex⟩ := hEg x hx
    have hUc : Continuous e₀.U := Ray.continuousU_of_generated h0
    set Vf : ℝ → ℝ := fun s => e₀.U (min s T) with hVf
    have hVc : Continuous Vf := hUc.comp (continuous_id.min continuous_const)
    have hzx : z x = fun s => cis (Vf s) := funext fun s => by
      show (if x ∈ E then u (c x) s else 1) = _
      rw [if_pos hx, hc0]
      exact hreadu e₀ h0 T s
    set k := Complex.arg (cis (Vf 0)) - Vf 0 with hk
    have hk1 : cis k = 1 := by
      have e1 : cis (Complex.arg (cis (Vf 0))) = cis (Vf 0) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (cis (Vf 0))
        rw [norm_cis, Complex.ofReal_one, one_mul] at h1
        exact h1
      have e2 : cis k * cis (Vf 0) = 1 * cis (Vf 0) := by
        rw [← cis_add', one_mul, hk, sub_add_cancel]
        exact e1
      refine mul_right_cancel₀ ?_ e2
      intro h0
      have := norm_cis (Vf 0)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    refine ⟨e₀, e₁, T, k, h0, hg, hk1, fun s => ?_, fun s => ?_, fun s => ?_, hex⟩
    · show (if x ∈ E then Φ x s else 0) = Vf s + k
      rw [if_pos hx]
      simp only [hΦ, hzx]
      split_ifs with hs
      · rw [N21_3.liftInc_eq hVc 0 hs, zero_add, hk]; ring
      · rw [N21_3.liftInc_eq hVc s (by linarith : (0 : ℝ) ≤ -s), add_neg_cancel, hk]; ring
    · show (if x ∈ E then H (c x) s else 0) = _
      rw [if_pos hx, hc0]
      exact (hread e₀ T (h0 T)).2 s
    · show (if x ∈ E then H (c x) s else 0) = _
      rw [if_pos hx, hc1]
      exact (hread e₁ T h1).2 s
  have hWc : ∀ x, Continuous (W x) := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨e₀, -, T, k, h0, -, -, hWx, -⟩ := key x hx
      have : W x = fun s => e₀.U (min s T) + k := funext hWx
      rw [this]
      exact ((Ray.continuousU_of_generated h0).comp (continuous_id.min continuous_const)).add
        continuous_const
    · have : W x = fun _ => 0 := funext fun s => if_neg hx
      rw [this]; exact continuous_const
  set τ : α → ℝ := fun x => if x ∈ E then sInf {s | H' x s ∉ points V} else 0 with hτ
  -- the exit
  have hexit : ∀ x ∈ E, H' x (τ x) ∉ points V ∧ (∀ s < τ x, H' x s ∈ points V) ∧
      (∀ r, τ x ≤ r ↔ ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ≤ r ∧
        infDist (H' x q) (points V)ᶜ < 1 / ((n : ℝ) + 1)) ∧
      True := by
    intro x hx
    obtain ⟨e₀, e₁, T, k, h0, -, -, -, h0', h1, s₁, hs₁, hns⟩ := key x hx
    set Z : Set ℝ := {s | H' x s ∉ points V} with hZ
    have hτx : τ x = sInf Z := if_pos hx
    have hs₁Z : s₁ ∈ Z := by
      show H' x s₁ ∉ points V
      rw [h1, min_eq_left hs₁]
      exact hns
    have hVne : (points V)ᶜ.Nonempty := ⟨_, hs₁Z⟩
    have hδ : 0 < infDist 0 (points V)ᶜ :=
      (hVo.isClosed_compl.notMem_iff_infDist_pos hVne).1 (not_not.2 hV0)
    have h00 : Tendsto (H' x) atBot (𝓝 0) := by
      have h2 : Tendsto e₀.η atBot (𝓝 0) := (h0 0).1
      refine h2.congr' ?_
      filter_upwards [eventually_le_atBot T] with s hs
      show e₀.η s = H' x s
      rw [h0', min_eq_left hs]
    have hfar : ∀ᶠ s in atBot, infDist 0 (points V)ᶜ / 2 < infDist (H' x s) (points V)ᶜ :=
      (((continuous_infDist_pt _).tendsto 0).comp h00).eventually (lt_mem_nhds (by linarith))
    obtain ⟨M₀, hM₀⟩ := eventually_atBot.1 hfar
    have hbdd : BddBelow Z := by
      refine ⟨M₀, fun s hs => ?_⟩
      by_contra hlt
      have h2 := hM₀ s (not_le.1 hlt).le
      rw [infDist_zero_of_mem (show H' x s ∈ (points V)ᶜ from hs)] at h2
      linarith
    have hcl : IsClosed Z := hVo.isClosed_compl.preimage (hH'c x)
    have hmem : τ x ∈ Z := hτx ▸ hcl.csInf_mem ⟨_, hs₁Z⟩ hbdd
    have hbefore : ∀ s < τ x, H' x s ∈ points V := fun s hs => by
      by_contra hn
      exact absurd (csInf_le hbdd (show s ∈ Z from hn)) (not_le.2 (hτx ▸ hs))
    have hd : Continuous fun s => infDist (H' x s) (points V)ᶜ :=
      (continuous_infDist_pt _).comp (hH'c x)
    refine ⟨hmem, hbefore, fun r => ⟨fun hr n => ?_, fun hq => ?_⟩, trivial⟩
    · have h2 : ∀ᶠ s in 𝓝 (τ x), infDist (H' x s) (points V)ᶜ < 1 / ((n : ℝ) + 1) :=
        (hd.tendsto _).eventually (gt_mem_nhds (by
          rw [infDist_zero_of_mem (show H' x (τ x) ∈ (points V)ᶜ from hmem)]
          positivity))
      obtain ⟨d, hd0, hball⟩ := Metric.eventually_nhds_iff.1 h2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show τ x - d < τ x by linarith)
      refine ⟨q, hq2.le.trans hr, hball ?_⟩
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith
    · choose q hqr hqd using hq
      have hlow : ∀ᶠ n : ℕ in atTop, (q n : ℝ) ∈ Icc M₀ r := by
        have h2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < infDist 0 (points V)ᶜ / 2 :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (gt_mem_nhds (by linarith))
        filter_upwards [h2] with n hn
        refine ⟨?_, hqr n⟩
        by_contra hlt
        have h3 := hM₀ _ (not_le.1 hlt).le
        exact absurd ((hqd n).trans (hn.trans h3)) (lt_irrefl _)
      obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hlow.frequently
      have h4 : infDist (H' x s) (points V)ᶜ = 0 := by
        have h5 : Tendsto (fun n => infDist (H' x (q (φ n))) (points V)ᶜ) atTop
            (𝓝 (infDist (H' x s) (points V)ᶜ)) := (hd.tendsto s).comp hlim
        refine tendsto_nhds_unique h5 (squeeze_zero (fun _ => infDist_nonneg) (fun n => ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat)
        have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
        exact (hqd (φ n)).le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
      have h6 : s ∈ Z := (hVo.isClosed_compl.mem_iff_infDist_zero hVne).2 h4
      exact hτx ▸ (csInf_le hbdd h6).trans hs.2
  have hτm : Measurable τ := by
    refine measurable_of_Iic fun r => ?_
    have e : τ ⁻¹' Iic r = (E ∩ ⋂ n : ℕ, ⋃ q : ℚ, {x | (q : ℝ) ≤ r ∧
        infDist (H' x q) (points V)ᶜ < 1 / ((n : ℝ) + 1)}) ∪ (Eᶜ ∩ {_x | 0 ≤ r}) := by
      ext x
      by_cases hx : x ∈ E
      · have h1 := (hexit x hx).2.2.1 r
        simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hx, true_and, mem_iInter,
          mem_iUnion, mem_setOf_eq, mem_compl_iff, not_true, false_and, or_false]
        exact h1
      · have h1 : τ x = 0 := if_neg hx
        simp [hx, h1]
    rw [e]
    refine (hEm.inter (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_)).union
      (hEm.compl.inter (MeasurableSet.const _))
    exact (MeasurableSet.const _).inter (measurableSet_lt
      ((continuous_infDist_pt _).measurable.comp (hH'm _)) measurable_const)
  have hXm : ∀ s, Measurable fun x => S (W x) s := hSm α W hWc hWm
  have hXc : ∀ x, Continuous (S (W x)) := fun x => (hS _ (hWc x)).1
  set a : α → PlaneRay := fun x =>
    ⟨fun s => W x (min s (τ x)), fun s => S (W x) (min s (τ x)), fun s => H' x (min s (τ x))⟩
    with ha
  have hjoint : ∀ {β : Type} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
      [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] (F : α → ℝ → β), (∀ x, Continuous (F x)) →
      (∀ s, Measurable fun x => F x s) → ∀ s : ℝ, Measurable fun x => F x (min s (τ x)) := by
    intro β _ _ _ _ _ F hFc hFm s
    have h1 : StronglyMeasurable (Function.uncurry fun (v : ℝ) (x : α) => F x v) := by
      exact stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hFc
        fun v => (hFm v).stronglyMeasurable
    exact h1.measurable.comp ((measurable_const.min hτm).prodMk measurable_id)
  have ham : Measurable a := by
    refine measurable_comap_iff.2 ?_
    have f1 : ∀ x, Continuous (a x).U ∧ Continuous (a x).η := fun x =>
      ⟨(hWc x).comp (continuous_id.min continuous_const),
        (hH'c x).comp (continuous_id.min continuous_const)⟩
    have f2 : ∀ x, Continuous (a x).X := fun x =>
      (hXc x).comp (continuous_id.min continuous_const)
    refine (measurable_pi_iff.2 fun s => hjoint W hWc hWm s).prodMk
      ((measurable_pi_iff.2 fun s => hjoint (fun x => S (W x)) hXc hXm s).prodMk
        ((measurable_pi_iff.2 fun s => hjoint H' hH'c hH'm s).prodMk (Measurable.prodMk ?_ ?_)))
    · convert measurable_const (a := true) using 1
      funext x
      exact decide_eq_true (f1 x)
    · convert measurable_const (a := true) using 1
      funext x
      exact decide_eq_true (f2 x)
  refine ⟨a, ham.aemeasurable, ?_⟩
  filter_upwards [hEae] with x hx
  obtain ⟨hout, hbefore, -, -⟩ := hexit x hx
  obtain ⟨e₀, e₁, T, k, h0, hg, hk, hWx, h00, h1, s₁, hs₁, hns⟩ := key x hx
  have hτT : τ x ≤ T := by
    refine le_trans (not_lt.1 fun hlt => ?_) hs₁
    have h2 := hbefore s₁ hlt
    rw [h1, min_eq_left hs₁] at h2
    exact hns h2
  have hexa : (a x).exitTime V = τ x := by
    have e : {s | (a x).η s ∉ points V} = Ici (τ x) := by
      ext s
      show H' x (min s (τ x)) ∉ points V ↔ τ x ≤ s
      refine ⟨fun hn => ?_, fun hs => ?_⟩
      · by_contra hlt
        rw [min_eq_left (not_le.1 hlt).le] at hn
        exact hn (hbefore s (not_le.1 hlt))
      · rwa [min_eq_right hs]
    unfold PlaneRay.exitTime
    rw [e, csInf_Ici]
  have hη : ∀ s ≤ τ x, (a x).η s = H' x s := fun s hs => by
    show H' x (min s (τ x)) = _
    rw [min_eq_left hs]
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · unfold PlaneRay.stoppedAt
    simp only [hexa]
    refine ⟨?_, fun s hs => ?_, ?_⟩
    · rw [hη _ le_rfl]; exact hout
    · rw [hη _ hs.le]; exact hbefore s hs
    · unfold PlaneRay.exitRay PlaneRay.absolute
      rw [hexa]
      have e : ∀ v, min (min (τ x) v) (τ x) = min v (τ x) := fun v => by
        rw [min_eq_left ((min_le_left _ _).trans le_rfl), min_comm]
      simp only [ha, Function.comp_def, e]
  · rw [hexa]
    have hU : ∀ s ≤ τ x, (a x).U s = e₀.U s + k := fun s hs => by
      show W x (min s (τ x)) = _
      rw [min_eq_left hs, hWx, min_eq_left (hs.trans hτT)]
    refine ⟨geometric_congr (h0 (τ x)) hk hU (fun s hs => ?_) (fun s _ => ?_)
      ((hWc x).comp (continuous_id.min continuous_const))
      ((hH'c x).comp (continuous_id.min continuous_const)), ?_⟩
    · rw [hη s hs, h00, min_eq_left (hs.trans hτT)]
    · exact (hS _ (hWc x)).2.1 _
    · have hp : (⟨W x, S (W x), H' x⟩ : PlaneRay).passiveTo (τ x) :=
        (hS _ (hWc x)).2.2 _ rfl rfl _
      refine passive_congr (fun s hs => ?_) (fun s hs => ?_) hp
      · show W x (min s (τ x)) = W x s
        rw [min_eq_left hs]
      · show S (W x) (min s (τ x)) = S (W x) s
        rw [min_eq_left hs]
  · rw [hexa] at hs
    rw [hη s hs, h1, min_eq_left (hs.trans hτT), hg]

end IGBlueprint.Piece.Assemble

end PartAssemble

end PartsAll

namespace IGBlueprint.Root80_5

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

theorem canonicalReading_holds : CanonicalReading := by
  intro M _ V hV P _ hae
  have hstub : Measurable fun x : markedHistory M => (x.1 0).stub := by
    have h0 : Measurable fun x : markedHistory M => x.1 0 :=
      (measurable_pi_apply 0).comp measurable_fst
    have h1 : Measurable fun I : AnnularCut => I.stub := by
      have h2 : Measurable fun I : AnnularCut =>
          (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) :=
        comap_measurable _
      exact measurable_fst.comp (measurable_snd.comp h2)
    exact h1.comp h0
  refine Piece.Assemble.assemble (P := P) (V := V) hV.1 (fun x => (x.1 0).stub) hstub
    (fun x => ((x.1 0).geometricRay).η) ?_
  filter_upwards [hae] with x hx
  obtain ⟨hm, -, s, hs, hns⟩ := hx
  obtain ⟨e₀, hg, hst, -⟩ := hm.2.2.2.2.2.2.2.1
  have h1 : ((x.1 0).geometricRay).geometricTo (x.1 0).time ∧
      (x.1 0).stub = ((x.1 0).geometricRay).prefixTo (x.1 0).time :=
    Classical.epsilon_spec (p := fun e : PlaneRay => e.geometricTo (x.1 0).time ∧
      (x.1 0).stub = e.prefixTo (x.1 0).time) ⟨e₀, hg _, hst⟩
  exact ⟨e₀, (x.1 0).geometricRay, (x.1 0).time, hg, h1.1, hst, h1.2, rfl, s, hs, hns⟩

end IGBlueprint.Root80_5

