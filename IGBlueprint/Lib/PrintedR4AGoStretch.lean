import IGBlueprint.Lib.PrintedR4AGoGermStep
import IGBlueprint.Lib.PrintedR4AGoBranch
import IGBlueprint.Lib.PrintedR4AGoInj
import IGBlueprint.Lib.PrintedR4AGoCollide
import IGBlueprint.Lib.PrintedR4AGoMiss
import IGBlueprint.Lib.PrintedR4ADens

/-!
# The singular line off the real axis is locally a line of the field

Let the field, the driving function and the force points be a coupling with the sampled clause of
the word of the boundary data. Almost surely the line is, near each of its times off the real axis,
one of countably many regular lines of the field moved to the cone point, at the same logarithm.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace Metric Complex
open scoped NNReal ENNReal Real ComplexConjugate
open QuantumZipper (H fwdHull)
open InteractingSLE LQGMetric InteractingSLE.Dimension
open SupercriticalConformalCovariance.GM24 (smoothDist)

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin

/-- **A germ of a line of the field at every time off the real axis.** The logarithm is the
continuous one of the line, seen from the cone point, which starts at the principal value. -/
theorem germs_line {k α β x θ : ℝ} {z : ℂ} (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    {b : Steps} (hb : b.valid) (hr : (b.word k x θ).ready)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h' : Ω → DistOn upperHalfPlaneOpens} {W : ℝ≥0 → Ω → ℝ}
    {WL : Fin (b.word k x θ).left.length → ℝ≥0 → Ω → ℝ}
    {WR : Fin (b.word k x θ).right.length → ℝ≥0 → Ω → ℝ} {ζ' : Ω → ℝ≥0∞} (hm : Measurable h')
    (hgff : IsZeroBoundaryGFF upperHalfPlaneOpens (fun ω => h' ω - smoothDist upperHalfPlaneOpens
      (qU₀ k α β (b.word k x θ).ρL (b.word k x θ).ρR (z - x) (b.word k x θ).xL
        (b.word k x θ).xR)) μ)
    (hpath : ∀ᵐ ω ∂μ, SingularPath (b.word k x θ).xL (b.word k x θ).xR (b.word k x θ).ρL
        (b.word k x θ).ρR (z - x) (fun t => W t ω) (fun i t => WL i t ω) (fun i t => WR i t ω)
        (ζ' ω) ∧
      traceFn (fun t => W t ω) 0 = 0 ∧
      ContinuousOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω} ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ' ω →
        IsFilling (fwdHull (fun s : ℝ => W s.toNNReal ω) t)
          (traceFn (fun t => W t ω) '' Icc 0 t)) ∧
      InjOn (traceFn fun t => W t ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ' ω})
    (hloc : ∀ G : HField → Prop, (∀ᵐ g ∂(b.word k x θ).field k, G g) → ∀ O : Opens ℂ,
      O ≤ upperHalfPlaneOpens → IsCompact (closure (O : Set ℂ)) → ∀ᵐ p ∂μ, ∀ (q : ℚ) (t : ℝ≥0),
        (q : ℝ).toNNReal ≤ t → (t : ℝ≥0∞) < ζ' p →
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
    ∃ (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (u : ℕ → ℂ),
      (∀ i, exp (u i) ∈ points (around hWin z)) ∧ ∀ᵐ ω ∂μ,
      let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
      let h₀ := moveField (around hWin z) z 0
        (Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω))
      let a := fun i => offGraph moved (Seed.flow k α β) (u i) (θ * chi k) h₀
      (∀ i, (a i).continuation (Seed.flow k α β) (u i) (θ * chi k) h₀) ∧
      Gh (p := Seed.flow k α β) hk hG F (θ * chi k / (sd k).σ) 0 h₀ ∧
      ∀ Λ : ℝ → ℂ, ContinuousOn Λ {m : ℝ | (m.toNNReal : ℝ≥0∞) < ζ' ω} →
        (∀ m : ℝ, (m.toNNReal : ℝ≥0∞) < ζ' ω →
          exp (Λ m) = traceFn (fun r => W r ω) m.toNNReal - (z - x)) →
        Λ 0 = Complex.log (-(z - x)) →
        ∀ r : ℝ, 0 < r → (r.toNNReal : ℝ≥0∞) < ζ' ω →
          0 < (traceFn (fun r => W r ω) r.toNNReal).im →
          ∃ i, ∃ q' : ℝ, 0 < q' ∧ Germ (fun m => exp (Λ m)) (a i).pos r q' ∧ (a i).u q' = Λ r := by
  set p0 : ℂ := z - x with hp0def
  have hp0 : 0 < p0.im := by simp [hp0def, hz]
  obtain ⟨B, hB, hBsurj⟩ := exists_disks hp0
  obtain ⟨d, hd⟩ := N43_1Fin.exists_dense hWin ⟨p0, hp0⟩
  have hdH : ∀ m, 0 < (d m).im := fun m => hd.1 ⟨m, rfl⟩
  obtain ⟨u, hu, hulog⟩ := exists_logs hz hp0def d hdH
  have huV : ∀ i, exp (u i) ∈ points (around hWin z) := fun i => N25_1Fin.mem_around.2 (hu i)
  set h : Ω → HField := fun ω => Exist.flowField (-x) (-(θ * QuantumZipper.chiC k)) (h' ω)
    with hhdef
  have hh : Measurable h := (Exist.measurable_flowField _ _).comp hm
  have hlaw : HasLawOn μ h (gffLaw hWin (mirrorMean b α β z)) := law_of_word hk.1 hz hb hm hgff
  have lines := ae_offLines (θ := θ) hk hα hb hz u huV μ h hh hlaw
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 N29_12Fin.frozen27_5 N28_2Proof.n28_2 hk
  refine ⟨hG, F, u, huV, ?_⟩
  have hσ : (sd k).σ ≠ 0 := σ_ne (good hk) hk.2
  have good := ae_gh_moved hk hα hb hz hG hF (θ * chi k / (sd k).σ) μ h hh hlaw
  have hBr : ∀ j, 0 < (B j).r := fun j => by
    obtain ⟨q, ρ, e, hρ, -⟩ := hB j
    rw [e]; exact hρ
  have hBo : ∀ j, closure (points (B j).outer) ⊆ points hWin := fun j => by
    obtain ⟨q, ρ, e, hρ, hs⟩ := hB j
    rw [e]
    refine (closure_mono interior_subset).trans (closure_ball_subset_closedBall.trans ?_)
    exact fun w hw => (hs hw).1
  have boundary := ae_boundary (x := x) (θ := θ) hk hb hr d hd B hBr hBo
  -- the countably many unions of discs
  let Idx := {S : Finset ((ℚ × ℚ) × ℚ) // ∀ i ∈ S, closedBall (ratC i.1) (i.2 : ℝ) ⊆ QuantumZipper.H}
  let O : Idx → Opens ℂ := fun S => ⟨⋃ i ∈ S.1, ball (ratC i.1) (i.2 : ℝ),
    isOpen_biUnion fun _ _ => isOpen_ball⟩
  have hOsub : ∀ S : Idx, closure (O S : Set ℂ) ⊆ ⋃ i ∈ S.1, closedBall (ratC i.1) (i.2 : ℝ) :=
    fun S => closure_minimal (iUnion₂_mono fun _ _ => ball_subset_closedBall)
      (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)
  have hOH : ∀ S : Idx, O S ≤ upperHalfPlaneOpens := fun S w hw => by
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw
    exact S.2 i hi (ball_subset_closedBall hwi)
  have hOc : ∀ S : Idx, IsCompact (closure (O S : Set ℂ)) := fun S =>
    (S.1.isCompact_biUnion fun i _ => isCompact_closedBall (ratC i.1) (i.2 : ℝ)).of_isClosed_subset
      isClosed_closure (hOsub S)
  have samples := ae_all_iff.2 fun S : Idx => hloc _ boundary (O S) (hOH S) (hOc S)
  filter_upwards [hpath, lines, good, samples] with ω hω hl hg hS
  refine ⟨hl, hg, fun Λ₀ hΛ₀c hΛ₀e hΛ₀0 r hr hrζ hrim => ?_⟩
  obtain ⟨hsing, h0, hcont, hfill, hinj⟩ := hω
  set ξ : ℝ≥0 → ℂ := traceFn (fun r => W r ω) with hξ
  have hwc : ContinuousOn (fun r => W r ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ' ω} := hsing.2.2.2.1
  have hw0 : W 0 ω = 0 := hsing.1
  -- a short stretch around the time
  have hξr : ContinuousOn (fun m : ℝ => ξ m.toNNReal) {m : ℝ | (m.toNNReal : ℝ≥0∞) < ζ' ω} :=
    hcont.comp continuous_real_toNNReal.continuousOn fun m hm' => hm'
  have hIo : IsOpen {m : ℝ | (m.toNNReal : ℝ≥0∞) < ζ' ω} :=
    isOpen_Iio.preimage (ENNReal.continuous_coe.comp continuous_real_toNNReal)
  have hnear : ∀ᶠ m in 𝓝 r, 0 < m ∧ (m.toNNReal : ℝ≥0∞) < ζ' ω ∧ 0 < (ξ m.toNNReal).im := by
    have h1 : ∀ᶠ m in 𝓝 r, 0 < m := Ioi_mem_nhds hr
    have h2 : ∀ᶠ m in 𝓝 r, (m.toNNReal : ℝ≥0∞) < ζ' ω := hIo.mem_nhds hrζ
    have h3 : ∀ᶠ m in 𝓝 r, 0 < (ξ m.toNNReal).im :=
      (continuous_im.continuousAt.comp (hξr.continuousAt (hIo.mem_nhds hrζ))).preimage_mem_nhds
        (Ioi_mem_nhds hrim)
    exact h1.and (h2.and h3)
  obtain ⟨δ, hδ, hδn⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  rw [Real.closedBall_eq_Icc] at hδn
  obtain ⟨s, t, hs, hsr, hrt, hst, htζ, him⟩ : ∃ s t : ℝ, 0 < s ∧ s < r ∧ r < t ∧ s < t ∧
      (t.toNNReal : ℝ≥0∞) < ζ' ω ∧ ∀ q ∈ Icc s t, 0 < (ξ q.toNNReal).im :=
    ⟨r - δ, r + δ, (hδn ⟨le_rfl, by linarith⟩).1, by linarith, by linarith, by linarith,
      (hδn ⟨by linarith, le_rfl⟩).2.1, fun q hq => (hδn hq).2.2⟩
  -- room on both sides of the stretch
  obtain ⟨c, htc, hcζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htζ
  have htcR : t < c := by
    have h1 : t.toNNReal < c := ENNReal.coe_lt_coe.1 htc
    exact (Real.le_coe_toNNReal t).trans_lt (NNReal.coe_lt_coe.2 h1)
  have hlt : ∀ r : ℝ≥0, r ≤ c → (r : ℝ≥0∞) < ζ' ω := fun r hrc =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hrc) hcζ
  have hξc : ContinuousOn (fun m : ℝ => ξ m.toNNReal) (Iio (c : ℝ)) :=
    hcont.comp continuous_real_toNNReal.continuousOn fun m hm' =>
      hlt _ (Real.toNNReal_le_iff_le_coe.2 (le_of_lt hm'))
  obtain ⟨ε, hε, hεS⟩ := exists_room (f := fun m : ℝ => ξ m.toNNReal) hξc hs hst htcR
    (fun m hm' => him m hm')
  have hsε : 0 < s - ε := (hεS _ ⟨le_rfl, by linarith⟩).1.1
  have htεc : t + ε < c := (hεS _ ⟨by linarith, le_rfl⟩).1.2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - ε < s by linarith)
  set a₀ : ℝ := (q + s) / 2 with ha0
  set s₁ : ℝ := (a₀ + s) / 2 with hs1
  have hqa : (q : ℝ) < a₀ := by rw [ha0]; linarith
  have has : a₀ < s₁ := by rw [hs1, ha0]; linarith
  have hss : s₁ < s := by rw [hs1, ha0]; linarith
  have hq0 : (0 : ℝ) < q := hsε.trans hq1
  set bb : ℝ := t + ε / 4 with hbb
  set b1 : ℝ := t + ε / 2 with hb1
  set b2 : ℝ := t + ε with hb2
  set qn : ℝ≥0 := (q : ℝ).toNNReal with hqn
  set b2n : ℝ≥0 := b2.toNNReal with hb2n
  have hqnR : (qn : ℝ) = q := Real.coe_toNNReal _ hq0.le
  have hb2R : (b2n : ℝ) = b2 := Real.coe_toNNReal _ (by rw [hb2]; linarith)
  have hb2c : b2n < c := by
    rw [← NNReal.coe_lt_coe, hb2R, hb2]; exact htεc
  have hqb : qn ≤ b2n := Real.toNNReal_le_toNNReal (by rw [hb2]; linarith)
  have hpos : ∀ r : ℝ≥0, qn ≤ r → r ≤ b2n → 0 < (ξ r).im := fun r h1 h2 => by
    have h3 : (r : ℝ) ∈ Icc (s - ε) (t + ε) := by
      have e1 := NNReal.coe_le_coe.2 h1
      have e2 := NNReal.coe_le_coe.2 h2
      rw [hqnR] at e1
      rw [hb2R, hb2] at e2
      exact ⟨by linarith, e2⟩
    have h4 := (hεS _ h3).2
    simpa only [Real.toNNReal_coe] using h4
  -- the hull at the rational time, and the union of discs off it
  set hull : Set ℂ := fwdHull (fun s : ℝ => W s.toNNReal ω) (qn : ℝ) with hhull
  have hqζ : (qn : ℝ≥0∞) < ζ' ω := hlt _ (hqb.trans hb2c.le)
  have hUo : IsOpen (QuantumZipper.H \ hull) := by
    obtain ⟨v, hv1, -, -, e, -⟩ := exists_drive_eqOn (x := fun r => W r ω) hwc hw0 hqζ
    rw [hhull, ← e]
    exact QuantumZipper.FwdHolo.isOpen_compl_fwdHull hv1 qn.coe_nonneg
  have hoff : ∀ m ∈ Icc s₁ b1, ξ m.toNNReal ∈ QuantumZipper.H \ hull := fun m hm' => by
    have hm0 : 0 ≤ m := by linarith [hm'.1]
    have h1 : qn < m.toNNReal := by
      rw [← NNReal.coe_lt_coe, hqnR, Real.coe_toNNReal _ hm0]; linarith [hm'.1]
    have h2 : m.toNNReal ≤ b2n := Real.toNNReal_le_toNNReal (by rw [hb2]; linarith [hm'.2])
    have h3 := hpos _ h1.le h2
    refine ⟨h3, notMem_fwdHull_of_off hwc hw0 h0 hcont hfill h1 (hlt _ (h2.trans hb2c.le)) ?_ h3⟩
    rintro ⟨v, hv1, e⟩
    have h4 := hinj (hlt _ (hv1.2.trans (hqb.trans hb2c.le))) (hlt _ (h2.trans hb2c.le)) e
    exact absurd (h4 ▸ hv1.2) (not_le.2 h1)
  have hξI : ContinuousOn (fun m : ℝ => ξ m.toNNReal) (Icc s₁ b1) :=
    hξc.mono fun m hm' => show m < c by linarith [hm'.2]
  obtain ⟨S0, hS0U, hS0K⟩ := exists_ratUnion hUo (isCompact_Icc.image_of_continuousOn hξI)
    (image_subset_iff.2 hoff)
  set SI : Idx := ⟨S0, fun i hi => (hS0U i hi).trans sdiff_subset⟩ with hSI
  have hdisj : Disjoint (closure (O SI : Set ℂ)) hull := by
    refine Set.disjoint_left.2 fun w hw => ?_
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hOsub SI hw)
    exact (hS0U i hi hwi).2
  obtain ⟨lst, mm, K, g, hcut, hwinC, hGg, hres, hX⟩ :=
    hS SI q b2n hqb (hlt _ hb2c.le) hdisj (fun r h1 h2 =>
      no_collision_of_trace hsing h0 hcont hfill (hlt _ (h2.trans hb2c.le)) (hpos r h1 h2)) hpos
  obtain ⟨hreg, hlife, hagree⟩ := hX _ rfl
  set X := sampleStage (k, b.word k x θ, g) with hXdef
  obtain ⟨hηc, hpieces⟩ := hGg
  -- the sampled line is the line up to the horizon
  have hgen : InteractingSLE.IsGeneratingTrace X.W (b2n : ℝ≥0∞) X.η :=
    hreg.2.1.1.mono_horizon hlife.le
  have hXc : ContinuousOn X.W {r : ℝ≥0 | (r : ℝ≥0∞) < (b2n : ℝ≥0∞)} := by
    refine (hwc.mono fun r hr' => hlt _ ((ENNReal.coe_lt_coe.1 hr').le.trans hb2c.le)).congr
      fun r hr' => ?_
    exact ((hagree r (ENNReal.coe_lt_coe.1 hr').le).1).symm
  have htr : ∀ r : ℝ≥0, r < b2n → ξ r = X.η r := by
    intro r hr'
    by_cases hr0 : r = 0
    · rw [hξ, traceFn, if_pos hr0, hr0, hgen.1]
    rw [hξ, traceFn, if_neg hr0, InteractingSLE.LP.traceAt_congr (w' := X.W)
      fun v hv1 => (hagree v (hv1.trans hr'.le)).1]
    exact InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hgen hXc hreg.2.2.1
      (by exact_mod_cast hr')
  -- the branch of the logarithm
  set p : ℕ → ℂ := polyV p0 lst with hpdef
  set n : ℕ := lst.length with hndef
  have hpz : p 0 = p0 := hcut.start
  set Λ : ℝ → ℂ := fun m => (lineSheet p n).log (ξ m.toNNReal - p0) with hΛdef
  have hin : ∀ m ≤ b1, 0 < (ξ m.toNNReal).im → ξ m.toNNReal ∈ winC p0 lst mm :=
    fun m hm' h3 => by
      have hb1b2 : b1 ≤ b2 := by rw [hb1, hb2]; linarith
      have h2 : m.toNNReal ≤ b2n := Real.toNNReal_le_toNNReal (hm'.trans hb1b2)
      exact hwinC (mem_filling (hfill b2n (hlt _ hb2c.le)) ⟨m.toNNReal, ⟨zero_le, h2⟩, rfl⟩ h3)
  have hncut : ∀ m ≤ b1, ξ m.toNNReal ∉ cutSet p n := fun m hm' hc =>
    Set.disjoint_left.1 hcut.disj (hin m hm' (cutSet_im_pos hcut.pos hc)) hc
  have hb10 : (0 : ℝ) ≤ b1 := by rw [hb1]; linarith
  obtain ⟨hΛc, hexp, h00⟩ := lineSheet_branch (ξ := fun m : ℝ => ξ m.toNNReal) (b := b1) hpz
    hcut.pos (hξc.mono fun m hm' => show m < c by have := hm'.2; linarith)
    (by show ξ (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact h0)
    (fun m hm' => hncut m hm'.2)
  have hsame : EqOn Λ Λ₀ (Icc 0 b1) := by
    have hsub0 : Icc 0 b1 ⊆ {m : ℝ | (m.toNNReal : ℝ≥0∞) < ζ' ω} := fun m hm' =>
      hlt _ (Real.toNNReal_le_iff_le_coe.2 (by have := hm'.2; linarith))
    refine log_eqOn isPreconnected_Icc hΛc (hΛ₀c.mono hsub0) (fun m hm' => ?_)
      (a := 0) ⟨le_rfl, hb10⟩ (h00.trans hΛ₀0.symm)
    exact (hexp m hm').trans (hΛ₀e m (hsub0 hm')).symm
  have hr0 : 0 < r := hr
  have hrb1 : r < b1 := by rw [hb1]; linarith
  have hrs : s₁ ≤ r := by linarith
  have hrI : r ∈ Icc a₀ b1 := ⟨by linarith, hrb1.le⟩
  set T1 : ℝ≥0 := b1.toNNReal with hT1
  have hT1R : (T1 : ℝ) = b1 := Real.coe_toNNReal _ hb10
  have hrT1 : r.toNNReal < T1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0.le, hT1R]; exact hrb1
  have hT12 : T1 < b2n := by
    rw [← NNReal.coe_lt_coe, hT1R, hb2R, hb1, hb2]; linarith
  have hinjX : InjOn X.η (Icc 0 T1) := by
    intro a ha a' ha' e
    have h1 := ha.2.trans_lt hT12
    have h2 := ha'.2.trans_lt hT12
    refine hinj (hlt _ (h1.le.trans hb2c.le)) (hlt _ (h2.le.trans hb2c.le)) ?_
    rw [htr a h1, htr a' h2]
    exact e
  obtain ⟨i, q', hq', hgm, hlog⟩ := germ_step (b := b) (α := α) (β := β) (θ := θ) hk.1 hz hp0def
    hBsurj hulog (f := h' ω) (g := g) (X := X) hηc hpieces hl (p := p) (n := n) hpz hcut.smooth
    (hOH SI) hres hr0 hrT1 hT12 hlife htr hinjX hrim (hncut r hrb1.le)
    (hcut.eventuallyEq (hin r hrb1.le hrim)) (hS0K ⟨r, ⟨hrs, hrb1.le⟩, rfl⟩)
  have hrI0 : r ∈ Icc 0 b1 := ⟨hr0.le, hrb1.le⟩
  refine ⟨i, q', hq', germ_congr hgm ?_, hlog.trans (hsame hrI0)⟩
  filter_upwards [Ioo_mem_nhds hr0 hrb1] with m hm'
  show exp (Λ₀ m) = exp (Λ m)
  rw [hsame ⟨hm'.1.le, hm'.2.le⟩]

end IGBlueprint.PrintedIV.R4A
