import IGBlueprint.Lib.PrintedR4ACoveredExists
import IGBlueprint.Lib.PrintedR4AGermsOff

/-!
# Covering from the sampled clause

A field with a drive whose line is simple, fills as a line does and carries the sampled clause on
stretches off the real axis is covered before its cut.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open QuantumZipper (H fwdHull)
open InteractingSLE LQGMetric
open SupercriticalConformalCovariance.GM24 (smoothDist)

/-- The covering, for any coupling with a simple line and the sampled clause. -/
theorem covered_of_sampled {k α β x θ : ℝ} {z : ℂ} {b : Steps} (hk : flowing k)
    (hα : -chi k < α) (hz : 0 < z.im) (hb : b.valid) (hr : (b.word k x θ).ready)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h' : Ω → DistOn upperHalfPlaneOpens} {W : ℝ≥0 → Ω → ℝ}
    {WL : Fin (b.word k x θ).left.length → ℝ≥0 → Ω → ℝ}
    {WR : Fin (b.word k x θ).right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hm : Measurable h')
    (hlaw₀ : HasLawOn μ (fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω))
      (gffLaw hWin (mirrorMean b α β z)))
    (hpath : ∀ᵐ ω ∂μ, SingularPath (b.word k x θ).xL (b.word k x θ).xR (b.word k x θ).ρL
        (b.word k x θ).ρR (z - x) (fun t => W t ω) (fun i t => WL i t ω) (fun i t => WR i t ω)
        (ζ ω) ∧
      traceFn (fun t => W t ω) 0 = 0 ∧
      ContinuousOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
        IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
          (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
      InjOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω})
    (hsample : ∀ G : HField → Prop, (∀ᵐ g ∂(b.word k x θ).field k, G g) → ∀ O : Opens ℂ,
      O ≤ upperHalfPlaneOpens → IsCompact (closure (O : Set ℂ)) → ∀ᵐ p ∂μ, ∀ (q : ℚ) (t : ℝ≥0),
        (q : ℝ).toNNReal ≤ t → (t : ℝ≥0∞) < ζ p →
        Disjoint (closure (O : Set ℂ))
          (fwdHull (fun s : ℝ => W s.toNNReal p) ((q : ℝ).toNNReal : ℝ)) →
        (∀ u, (q : ℝ).toNNReal ≤ u → u ≤ t →
          (∀ i, W u p ≠ WL i u p) ∧ ∀ i, W u p ≠ WR i u p) →
        (∀ u, (q : ℝ).toNNReal ≤ u → u ≤ t → 0 < (traceFn (fun r => W r p) u).im) →
        ∃ (l : List (ℚ × ℚ)) (m : ℕ) (K : ℂ → ℝ) (g : HField),
          CutWindow α β (z - x) (polyV (z - x) l) l.length K (winC (z - x) l m) ∧
          fwdHull (fun s : ℝ => W s.toNNReal p) t ⊆ winC (z - x) l m ∧
          G g ∧
          restrictField O (g + smoothDist upperHalfPlaneOpens
              (fun y => mirrorPart α β (z - x) y - K y)) = restrictField O (h' p) ∧
          ∀ X : Stage, X = sampleStage (k, b.word k x θ, g) →
            N2_3.Regular (b.word k x θ) X ∧ (t : ℝ≥0∞) < X.life ∧ ∀ u ≤ t, W u p = X.W u ∧
              (∀ i, WL i u p = X.toDrive.left (b.word k x θ) i u) ∧
              ∀ i, WR i u p = X.toDrive.right (b.word k x θ) i u) :
    CoveredBeforeCut k α β b x θ z μ
      (fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω))
      (fun ω t => traceFn (fun r => W r ω) t + x) ζ := by
  have hzx : 0 < (z - (x : ℂ)).im := by simpa using hz
  set h : Ω → HField := fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω)
    with hh_def
  set η : Ω → ℝ≥0 → ℂ := fun ω t => traceFn (fun r => W r ω) t + x with hη_def
  obtain ⟨hG, F, u, hu, hgerm⟩ := germs_line_off (k := k) (α := α) (β := β) (x := x) (θ := θ)
    (z := z) hk hα hz hb hr hm hlaw₀ hpath hsample
  refine ⟨u, hu, ?_⟩
  filter_upwards [hpath, hgerm] with ω hω hg
  obtain ⟨hS, h0, hcont, hfill, -⟩ := hω
  obtain ⟨hcontin, hGh, hΛ⟩ := hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hthr, hζ0, -⟩ := hS
  have hζ : 0 < ζ ω := by
    refine pos_iff_ne_zero.2 fun hzero => ?_
    exact hr.2 (hζ0 hzero)
  have hf0 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → traceFn (fun r => W r ω) t - (z - x) ≠ 0 := by
    intro t ht hc
    have hc' : traceFn (fun r => W r ω) t = z - x := sub_eq_zero.1 hc
    obtain ⟨⟨y, hy, hcc⟩, -⟩ := hfill t ht
    refine (hthr t ht).2 (by_contra fun hn => ?_)
    have h1 : z - x ∈ connectedComponentIn
        (QuantumZipper.H \ (traceFn (fun r => W r ω) '' Icc 0 t)) y := by
      rw [hcc]
      exact ⟨hzx, hn⟩
    exact (connectedComponentIn_subset _ _ h1).2 ⟨t, ⟨zero_le, le_rfl⟩, hc'⟩
  have hc₀ : exp (log (-(z - x))) = traceFn (fun r => W r ω) 0 - (z - x) := by
    rw [h0, zero_sub, exp_log]
    refine neg_ne_zero.2 fun hc => ?_
    rw [hc] at hzx
    exact lt_irrefl _ hzx
  have hfc : ContinuousOn (fun m : ℝ => traceFn (fun r => W r ω) m.toNNReal - (z - x))
      (before (ζ ω)) :=
    (hcont.sub continuousOn_const).comp continuous_real_toNNReal.continuousOn fun m hm => hm
  obtain ⟨L, hLc, hLe, hL0⟩ := exists_lift_log hζ hfc (fun m hm => hf0 _ hm)
    (c := log (-(z - x))) (by rw [Real.toNNReal_zero]; exact hc₀)
  refine ⟨L, hLc.mono fun q hq => hq.2, by rw [hL0, neg_sub], fun q _ hq => ?_,
    fun s t hs hst htζ him => ?_⟩
  · rw [hLe q hq]
    show _ = traceFn (fun r => W r ω) q.toNNReal + (x : ℂ) - z
    ring
  have hv : θ * chi k / (sd k).σ * (sd k).σ = θ * chi k :=
    div_mul_cancel₀ _ (σ_ne (good hk) hk.2)
  obtain ⟨c, htc, hcζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htζ
  have htcR : t < c := by
    have h1 : t.toNNReal < c := ENNReal.coe_lt_coe.1 htc
    exact (Real.le_coe_toNNReal t).trans_lt (NNReal.coe_lt_coe.2 h1)
  have hbef : ∀ m : ℝ, m ≤ c → m ∈ before (ζ ω) := fun m hm =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hm)) hcζ
  set Λ : ℝ → ℂ := fun m => L (min m c) with hΛdef
  have hΛc : Continuous Λ :=
    hLc.comp_continuous (continuous_id.min continuous_const) fun m => hbef _ (min_le_right _ _)
  have hΛL : ∀ m : ℝ, m ≤ c → Λ m = L m := fun m hm => by
    show L (min m c) = L m
    rw [min_eq_left hm]
  have htr : ∀ r ∈ Icc s t, exp (L r) = traceFn (fun r => W r ω) r.toNNReal - (z - x) ∧
      0 < (traceFn (fun r => W r ω) r.toNNReal).im := by
    intro r hr
    refine ⟨hLe r (hbef r (hr.2.trans htcR.le)), ?_⟩
    have h1 : 0 < (traceFn (fun r => W r ω) r.toNNReal + (x : ℂ)).im := him r hr
    simpa using h1
  have germ_at : ∀ r ∈ Icc s t, ∃ i, ∃ q : ℝ, 0 < q ∧
      Germ (fun m => exp (Λ m))
        (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
          (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))).pos r q ∧
      (offGraph (.proper (around hWin z) (fun w => mirrorMean b α β z (w + z)))
          (Seed.flow k α β) (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))).u q
        = Λ r := by
    intro r hr
    have hrc : r < c := hr.2.trans_lt htcR
    obtain ⟨i, q, hq, hg, hl⟩ := hΛ L hLc hLe hL0 r (hs.trans_le hr.1) (hbef r hrc.le) (htr r hr).2
    refine ⟨i, q, hq, germ_congr_left hg ?_, hl.trans (hΛL r hrc.le).symm⟩
    filter_upwards [Iio_mem_nhds hrc] with m hm
    rw [hΛL m (le_of_lt hm)]
  obtain ⟨i, q₀, hq₀, hgm, hlog⟩ := germ_at s ⟨le_rfl, hst.le⟩
  have hR := reg_of_cont (p := Seed.flow k α β) (hk := hk) (hG := hG) (F := F) (w := 0) hv hGh
    (hcontin i)
  obtain ⟨σ, hσc, hσm, hσ0, hσ⟩ := follow_on (p := Seed.flow k α β) hR hΛc hst hq₀ hgm hlog
    (fun r hr => by
      obtain ⟨j, q, hq, hg, hl⟩ := germ_at r ⟨hr.1.le, hr.2.le⟩
      exact ⟨_, q, (reg_of_cont (p := Seed.flow k α β) (hk := hk) (hG := hG) (F := F) (w := 0)
        hv hGh (hcontin j)).fl q hq, hg, hl⟩)
    (fun r hr => by
      rw [hΛL r (hr.2.trans htcR.le), (htr r hr).1]
      refine N25_1Fin.mem_around.2 (show 0 < (_ - (z - (x : ℂ)) + z).im from ?_)
      have e : ∀ a : ℂ, a - (z - x) + z = a + x := fun a => by ring
      rw [e]
      simpa using (htr r hr).2)
  exact ⟨i, σ, hσm, hσc, hσ0, fun q hq => (hσ q hq).trans (hΛL q (hq.2.trans htcR.le))⟩

end IGBlueprint.PrintedIV.R4A
