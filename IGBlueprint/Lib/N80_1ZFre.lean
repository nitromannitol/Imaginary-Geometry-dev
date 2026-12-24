import IGBlueprint.Lib.N80_1ZOrd
import IGBlueprint.Lib.N80_1Gap
import IGBlueprint.Lib.N27_5BankMatch
import IGBlueprint.Lib.N4_3Rep

/-! Taken over from the other group (`80.1/Sep80Free.lean`, commit 2e96c945), texts and names unchanged. -/


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-! # 80.1: the tip of the grown line is free at almost every level

One thing is taken from the reference: `RefCoupling`, a coupling of the field with a radial one-force run along which
the first line, up to a level of the strip, is the run. -/

namespace IGBlueprint.QSep80
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QRoot80
local notation "𝕀" => unitInterval

attribute [local irreducible] IGBlueprint.Lib.N80Gap.gapAt

/-- **RefRuns**, the reference form of the lines. A coupling `κ` of the field with a radial one-force run (`run` of an
auxiliary variable), such that for almost every outcome the first line `B`, stopped on the level `x`, is the run: `Pt` is
its path in the capacity time of the run, `φ` the map from the strip to the disk of the stub, `e` the ray that continues
the stub. It follows from `ref_line` and `ref_follows`, moved to the Gaussian law with `collar_equivalent`. -/
def RefCoupling (p : PairParameters) (I : AnnularCut) (x : ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (κ : Kernel (Fld I.window) Y) (_ : IsMarkovKernel κ) (run : Y → Radial)
    (w v μ : ℝ), Measurable run ∧ v + 2 * π - w ∈ Icc 0 (2 * π) ∧
    (I.gaussian p ⊗ₘ κ).map (fun ω => run ω.2) ≪ radial p.q μ (CircleWord.reciprocal w v p.ρ) ∧
    ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ), ∃ (e : PlaneRay) (B : Curve) (τ : ℝ≥0) (Pt : ℝ≥0 → ℂ) (φ : ℂ → ℂ),
      e.generated ∧ I.lineBefore p ω.1 false B ∧ (∃ z : ℂ, B.finish = pt z ∧ z.re = x) ∧ 0 < τ ∧
      ContinuousOn Pt (Icc 0 τ) ∧ B = Curve.ofFun (fun s => pt (Pt (s.toNNReal * τ))) ∧
      (∀ (z : ℂ) (k : ℤ), φ (z + (fullTurn : ℂ) * k * Complex.I) = φ z) ∧
      (∀ u ∈ Ioc 0 τ, 0 < (Pt u).re → φ (Pt u) = (run ω.2).tip u) ∧
      (∀ u ∈ Ioc 0 τ, ‖(run ω.2).tip u‖ < 1 → 0 < (Pt u).re) ∧
      ∀ u ∈ Ioc 0 τ, I.stub.join ((Curve.ofFun (fun s => pt (Pt (s.toNNReal * u)))).map (I.logPoint ∘ value))
        = e.prefixTo (I.time + u)

/-- The tip of the grown line is in the open strip and on no lift of the line before it. -/
def FreeTips (p : PairParameters) (I : AnnularCut) : Prop :=
  ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)), ∀ᵐ h ∂I.gaussian p, ∀ J, I.grownIn p h s J →
    ∀ A (T : ℝ), I.lineBefore p h false A → T ∈ Ioo (0 : ℝ) 1 →
      J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) → I.grownAlong (A.part 0 T) J →
      A.run T ∈ I.strip ∧ ∀ k : ℤ, k ≠ 0 → A.run T ∉ (liftShift (A.part 0 T) k).trace

/-- A line stays at a positive distance from the far edge of the strip. -/
theorem exists_level (I : AnnularCut) (hm : 0 < I.modulus) (A : Curve) (hA : A.trace ⊆ I.strip ∪ I.base) (T : ℝ)
    (hT : T ∈ 𝕀) : ∃ n : ℕ, ∀ t ∈ Icc 0 T, (value (A.run t)).re < I.modulus - I.modulus / (n + 2) := by
  have hz : ∀ x ∈ A.trace, ∃ z : ℂ, pt z = x ∧ z.re < I.modulus := by
    intro x hx
    rcases hA hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨z, rfl, (show z.re ∈ Ioo 0 I.modulus from hz).2⟩
    · have h0 : z.re = 0 := hz
      exact ⟨z, rfl, h0 ▸ hm⟩
  have hv : ContinuousOn value A.trace := by
    intro x hx
    obtain ⟨z, rfl, -⟩ := hz x hx
    exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, A.run t ∈ A.trace := fun t ht => ⟨t, ⟨ht.1, ht.2.trans hT.2⟩, rfl⟩
  have hc : ContinuousOn (fun t => (value (A.run t)).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn
      (hv.comp (IGBlueprint.Lib.N17_2Window.continuous_run A).continuousOn hmem)
  obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT.1) hc
  obtain ⟨z, hzt, hzm⟩ := hz _ (hmem t0 ht0)
  have hlt : (value (A.run t0)).re < I.modulus := by
    rw [← hzt]
    exact hzm
  obtain ⟨n, hn⟩ := exists_nat_gt (I.modulus / (I.modulus - (value (A.run t0)).re))
  refine ⟨n, fun t ht => lt_of_le_of_lt (hmax ht) ?_⟩
  have hd := sub_pos.2 hlt
  rw [div_lt_iff₀ hd] at hn
  have : I.modulus / (n + 2) < I.modulus - (value (A.run t0)).re := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  show (value (A.run t0)).re < _
  linarith

theorem free_tips (p : PairParameters) (hp : p.good) (M : OuterObservation) (hgp : GaussianProb p) (gr : Grow p M)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (hM : I.outer = M)
    (nest : ∀ᵐ h ∂I.gaussian p, ∀ A B, I.lineBefore p h false A → I.lineBefore p h false B →
      A.Prefix B ∨ B.Prefix A)
    (coup : ∀ x ∈ Ioo 0 I.modulus, RefCoupling p I x) : FreeTips p I := by
  have := hgp I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq : flowing p.q := hp.1
  have hρ : -2 < p.ρ := by
    have hr : 0 < p.r := hp.2.1.trans hp.2.2
    have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
    have := div_pos hr hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have key : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)), ∀ᵐ h ∂I.gaussian p, ∀ J, I.grownIn p h s J →
      ∀ A (T : ℝ), I.lineBefore p h false A → T ∈ Ioo (0 : ℝ) 1 →
      J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) →
      (∀ t ∈ Icc 0 T, (value (A.run t)).re < I.modulus - I.modulus / (n + 2)) →
      A.run T ∈ I.strip ∧ ∀ k : ℤ, k ≠ 0 → A.run T ∉ (liftShift (A.part 0 T) k).trace := by
    intro n
    set x := I.modulus - I.modulus / (n + 2) with hx
    have hxm : x ∈ Ioo 0 I.modulus := by
      have h2 : (0 : ℝ) < n + 2 := by positivity
      have h1 : I.modulus / (n + 2) < I.modulus := by
        rw [div_lt_iff₀ h2]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have h3 := div_pos hm h2
      exact ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
    obtain ⟨Y, hY, κ, hκ, run, w, v, μ, hrun, hwv, hac, hcp⟩ := coup x hxm
    set N : Set (ℝ × (Fld I.window × Y)) :=
      {z | I.time < z.1 ∧ IGBlueprint.Lib.N80Gap.gapAt (z.1 - I.time) (run z.2.2) ∉ Ioo 0 (2 * π)} with hNdef
    have hN : MeasurableSet N := by
      refine (measurableSet_lt measurable_const measurable_fst).inter ?_
      have hf : Measurable fun z : ℝ × (Fld I.window × Y) => (z.1 - I.time, run z.2.2) :=
        (measurable_fst.sub_const I.time).prodMk (hrun.comp (measurable_snd.comp measurable_snd))
      have hG : Measurable fun z : ℝ × (Fld I.window × Y) =>
          IGBlueprint.Lib.N80Gap.gapAt (z.1 - I.time) (run z.2.2) :=
        Measurable.comp (g := fun y : ℝ × Radial => IGBlueprint.Lib.N80Gap.gapAt y.1 y.2)
          IGBlueprint.Lib.N80Gap.measurable_gapAt hf
      exact hG measurableSet_Ioo.compl
    have hgap : ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ),
        (∀ᵐ u ∂volume, (0 : ℝ) < u → IGBlueprint.Lib.N80Gap.gapAt u (run ω.2) ∈ Ioo 0 (2 * π)) ∧
        ∀ u : ℝ≥0, 0 < u → IGBlueprint.Lib.N80Gap.gapAt u (run ω.2) ∈ Ioo 0 (2 * π) →
          ‖(run ω.2).tip u‖ < 1 ∧ ∀ s < u, (run ω.2).tip u ≠ (run ω.2).tip s :=
      ae_of_ae_map (hrun.comp measurable_snd).aemeasurable
        (hac.ae_le (IGBlueprint.Lib.N80Gap.ae_gap_tip p.q p.ρ μ w v hq hρ hwv))
    have h0 : ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ), ∀ᵐ t ∂(volume : Measure ℝ), (t, ω) ∉ N := by
      filter_upwards [hgap] with ω hω
      have h := (measurePreserving_sub_right volume I.time).quasiMeasurePreserving.ae hω.1
      filter_upwards [h] with t ht hmem
      exact hmem.2 (ht (sub_pos.2 hmem.1))
    have hlev := ae_level_time p M hgp gr I hI hs hM (ordered_of_nested p M I hI hM nest) κ N hN h0
    filter_upwards [hlev] with s hsl
    refine ae_fst_of_compProd (I.gaussian p) κ (Q := fun h => ∀ J, I.grownIn p h s J →
      ∀ A (T : ℝ), I.lineBefore p h false A → T ∈ Ioo (0 : ℝ) 1 →
      J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) →
      (∀ t ∈ Icc 0 T, (value (A.run t)).re < x) →
      A.run T ∈ I.strip ∧ ∀ k : ℤ, k ≠ 0 → A.run T ∉ (liftShift (A.part 0 T) k).trace) ?_
    filter_upwards [hsl, hcp, hgap, ae_compProd_fst (I.gaussian p) κ nest] with ω h1 h2 h3 h4 J hJg A T hline hT
      hstub hwithin
    obtain ⟨e, B, τ, Pt, φ, hg, hB, ⟨zB, hzB, hzBx⟩, hτ, hPt, hBo, hper, hφ, hin, hclock⟩ := h2
    have hTI : T ∈ 𝕀 := Ioo_subset_Icc_self hT
    set X := A.part 0 T with hX
    have hrunA : ∀ c ∈ 𝕀, ∀ u ∈ 𝕀, (A.part 0 c).run u = A.run (c * u) := fun c hc u hu =>
      IGBlueprint.Lib.N14_1.run_prefix hc hu
    have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
    have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
    have XB : X.Prefix B := by
      rcases h4 A B hline hB with ⟨t, ht, e'⟩ | ⟨t, ht, e'⟩
      · exact ⟨t * T, unitInterval.mul_mem ht hTI, by rw [hX, ← e', IGBlueprint.Lib.N1_1.part_part B ht hTI]⟩
      · have hTt : T < t := by
          by_contra hle
          have hf : B.finish = A.run t := by
            show B.run 1 = A.run t
            rw [← e', hrunA t ht 1 h1I, mul_one]
          have := hwithin t ⟨ht.1, not_lt.1 hle⟩
          rw [← hf, hzB] at this
          change zB.re < x at this
          exact lt_irrefl _ (hzBx ▸ this)
        have ht0 : 0 < t := hT.1.trans hTt
        have hq' : T / t ∈ 𝕀 := ⟨div_nonneg hTI.1 ht.1, (div_le_one ht0).2 hTt.le⟩
        refine ⟨T / t, hq', ?_⟩
        rw [← e', IGBlueprint.Lib.N1_1.part_part A ht hq', mul_div_cancel₀ _ ht0.ne', hX]
    set F : ℝ → Sph := fun s => pt (Pt (s.toNNReal * τ)) with hF
    have hmaps : MapsTo (fun s : ℝ => s.toNNReal * τ) 𝕀 (Icc 0 τ) := fun s hs =>
      ⟨bot_le, mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hs.2)⟩
    have hFc : ContinuousOn F 𝕀 :=
      OnePoint.continuous_coe.comp_continuousOn
        (hPt.comp (continuous_real_toNNReal.mul continuous_const).continuousOn hmaps)
    rw [hBo] at XB
    obtain ⟨s0, hs0, hXs⟩ := (IGBlueprint.Lib.N11_1FinFin.prefix_iff (F := F) hFc).1 XB
    set u : ℝ≥0 := s0.toNNReal * τ with hu
    have hXo : X = Curve.ofFun (fun s => pt (Pt (s.toNNReal * u))) := by
      rw [hXs]
      refine IGBlueprint.Lib.N5_2.ofFun_congr fun y _ => ?_
      show pt (Pt ((s0 * y).toNNReal * τ)) = pt (Pt (y.toNNReal * u))
      rw [Real.toNNReal_mul hs0.1, hu, mul_comm s0.toNNReal y.toNNReal, mul_assoc]
    have hsub : Icc (0 : ℝ) s0 ⊆ 𝕀 := Icc_subset_Icc_right hs0.2
    have hXfin : X.finish = pt (Pt u) := by
      have hc : ContinuousOn (fun y => F (s0 * y)) 𝕀 :=
        hFc.comp (continuous_const.mul continuous_id).continuousOn fun y hy => unitInterval.mul_mem hs0 hy
      rw [hXs]
      unfold IGBlueprint.Lib.N11_1FinFin.upTo
      rw [IGBlueprint.Lib.N27_5.finish_ofFun' hc, mul_one]
    have hXtr : X.trace = F '' Icc 0 s0 := by
      rw [hXs]
      exact IGBlueprint.Lib.N11_1FinFin.trace_upTo hs0.1 (hFc.mono hsub)
    have hXend : X.finish = A.run T := by
      show X.run 1 = A.run T
      rw [hX, hrunA T hTI 1 h1I, mul_one]
    have hTu : A.run T = pt (Pt u) := hXend.symm.trans hXfin
    have hXstart : X.start = A.start := by
      show X.run 0 = A.run 0
      rw [hX, hrunA T hTI 0 h0I, mul_zero]
    have hne : X.finish ≠ X.start := by
      rw [hXend, hXstart]
      exact fun h => hT.1.ne' (hline.1 hTI h0I h)
    have hs0' : 0 < s0 := by
      refine hs0.1.lt_of_ne fun h => hne ?_
      have hsing : X.trace = {F 0} := by rw [hXtr, ← h, Icc_self, image_singleton]
      have hmem : ∀ c ∈ 𝕀, X.run c = F 0 := fun c hc => by
        have : X.run c ∈ X.trace := ⟨c, hc, rfl⟩
        rwa [hsing] at this
      show X.run 1 = X.run 0
      rw [hmem 1 h1I, hmem 0 h0I]
    have hu0 : 0 < u := mul_pos (Real.toNNReal_pos.2 hs0') hτ
    have huτ : u ∈ Ioc 0 τ := ⟨hu0, (hmaps hs0).2⟩
    have htime : J.time = I.time + u := by
      have hJm : J.marked := by
        obtain ⟨-, -, -, hJm, -⟩ := hJg
        exact hJm
      obtain ⟨e', hg', hJs⟩ := IGBlueprint.QClock.cut_ray J hJm
      have hst : e'.prefixTo J.time = e.prefixTo (I.time + u) := by
        rw [← hJs, hstub, hXo]
        exact hclock u huτ
      have htr : e'.trace J.time = e.trace (I.time + u) := by
        have h := congrArg Curve.trace hst
        rw [IGBlueprint.QClock.prefix_trace hg', IGBlueprint.QClock.prefix_trace hg] at h
        exact (image_injective.2 (fun _ _ h => OnePoint.coe_injective h)) h
      refine IGBlueprint.QClock.time_of_V hg' hg ?_
      unfold IGBlueprint.QClock.V
      rw [htr]
    have hnot := h1 J hJg
    have hgu : IGBlueprint.Lib.N80Gap.gapAt u (run ω.2) ∈ Ioo 0 (2 * π) := by
      by_contra hc
      refine hnot ⟨?_, ?_⟩
      · show I.time < J.time
        rw [htime]
        exact lt_add_of_pos_right _ (NNReal.coe_pos.2 hu0)
      · show IGBlueprint.Lib.N80Gap.gapAt (J.time - I.time) (run ω.2) ∉ Ioo 0 (2 * π)
        rw [htime, add_sub_cancel_left]
        exact hc
    obtain ⟨hdisk, hnew⟩ := h3.2 u hu0 hgu
    have hre : 0 < (Pt u).re := hin u huτ hdisk
    have hrex : (Pt u).re < x := by
      have := hwithin T ⟨hT.1.le, le_rfl⟩
      rw [hTu] at this
      exact this
    refine ⟨?_, fun k hk hmem => ?_⟩
    · rw [hTu]
      exact ⟨Pt u, ⟨hre, hrex.trans hxm.2⟩, rfl⟩
    have hlift : (liftShift X k).trace = atInfinity (deck k) '' X.trace :=
      IGBlueprint.Lib.N30_2Trace.trace_map _ (continuous_deck k)
    rw [hlift, hTu, hXtr] at hmem
    obtain ⟨y, ⟨c, hc, rfl⟩, hy⟩ := hmem
    set u' : ℝ≥0 := c.toNNReal * τ with hu'
    have hpt : Pt u = Pt u' + (fullTurn : ℂ) * k * Complex.I := by
      have h : atInfinity (deck k) (F c) = pt (Pt u' + (fullTurn : ℂ) * k * Complex.I) := rfl
      exact (OnePoint.coe_injective (h.symm.trans hy)).symm
    have hle : u' ≤ u := by
      rw [hu', hu]
      exact mul_le_mul_left (Real.toNNReal_le_toNNReal hc.2) _
    have hne' : u' ≠ u := by
      intro h
      rw [h] at hpt
      have h0 : (fullTurn : ℂ) * k * Complex.I = 0 := by
        have := congrArg (fun z => z - Pt u) hpt
        simpa using this.symm
      have hft : (fullTurn : ℂ) ≠ 0 := by
        unfold fullTurn
        exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      rcases mul_eq_zero.1 h0 with h0 | h0
      · rcases mul_eq_zero.1 h0 with h0 | h0
        · exact hft h0
        · exact hk (by exact_mod_cast h0)
      · exact Complex.I_ne_zero h0
    have hre' : 0 < (Pt u').re := by
      have h := congrArg Complex.re hpt
      simp [Complex.mul_re, Complex.mul_im] at h
      linarith
    have hu'0 : 0 < u' := by
      refine pos_of_ne_zero fun h => ?_
      have hB0 : B.start = pt (Pt 0) := by
        have h0 : (Curve.ofFun F).start = F 0 := IGBlueprint.Lib.N4_3Rep.start_ofFun hFc
        rw [hBo, h0]
        simp [hF]
      have hbase : B.start = pt (I.driver * Complex.I) := hB.2.1
      have h00 : Pt 0 = I.driver * Complex.I := OnePoint.coe_injective (hB0.symm.trans hbase)
      rw [h, h00] at hre'
      simp at hre'
    have htip : (run ω.2).tip u = (run ω.2).tip u' := by
      rw [← hφ u huτ hre, ← hφ u' ⟨hu'0, hle.trans huτ.2⟩ hre', hpt, hper]
    exact hnew u' (lt_of_le_of_ne hle hne') htip
  unfold FreeTips
  filter_upwards [ae_all_iff.2 key] with s hsk
  filter_upwards [ae_all_iff.2 hsk] with h hh J hJg A T hline hT hstub _
  obtain ⟨n, hn⟩ := exists_level I hm A hline.2.2.2.1 T (Ioo_subset_Icc_self hT)
  exact hh n J hJg A T hline hT hstub hn

/-- F1 and F2 from free tips. -/
theorem sep_fresh_of_free (p : PairParameters) (M : OuterObservation)
    (free : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → FreeTips p I) : Sep p M ∧ Fresh p M := by
  have both : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
      ∀ᵐ s ∂(volume.restrict (Ioo 0 I.modulus)), ∀ᵐ h ∂I.gaussian p,
        ∀ J, I.grownIn p h s J → J.separated ∧ J.stub.finish ∉ I.fill := by
    intro I hI hs hM
    filter_upwards [free I hI hs hM] with s hsf
    filter_upwards [hsf] with h hfr J hJg
    have hfr := hfr J hJg
    obtain ⟨A, hline, -, hJmk, -, -, -, T, hT, hstub, hgrown⟩ := hJg
    obtain ⟨hin, hk⟩ := hfr A T hline hT hstub hgrown
    have hst : (A.part 0 T).start = pt (I.driver * Complex.I) := by
      rw [IGBlueprint.Lib.N31_6.start_part]
      have h0 : A.run 0 = A.start := rfl
      rw [h0, hline.2.1]
      rfl
    have hfi : (A.part 0 T).finish = A.run T := IGBlueprint.Lib.N1_1J.part_finish A 0 T
    exact ⟨separated_of_free_tip hI hJmk hgrown hst (hfi ▸ hin) (fun k hk0 => hfi ▸ hk k hk0),
      fresh_of_free_tip hI hJmk hgrown (hfi ▸ hin)⟩
  refine ⟨fun I hI hs hM => ?_, fun I hI hs hM => ?_⟩
  · filter_upwards [both I hI hs hM] with s h
    filter_upwards [h] with h' hh J hJ using (hh J hJ).1
  · filter_upwards [both I hI hs hM] with s h
    filter_upwards [h] with h' hh J hJ using (hh J hJ).2

/-- F1 and F2 of the root of 80.1 from `Grow`, the nesting of lines and the reference coupling. -/
theorem sep_fresh_of_coupling (p : PairParameters) (hp : p.good) (M : OuterObservation) (hgp : GaussianProb p)
    (gr : Grow p M)
    (nest : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ᵐ h ∂I.gaussian p, ∀ A B,
      I.lineBefore p h false A → I.lineBefore p h false B → A.Prefix B ∨ B.Prefix A)
    (coup : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ x ∈ Ioo 0 I.modulus, RefCoupling p I x) :
    Sep p M ∧ Fresh p M :=
  sep_fresh_of_free p M fun I hI hs hM =>
    free_tips p hp M hgp gr I hI hs hM (nest I hI hs hM) (coup I hI hs hM)

end IGBlueprint.QSep80
