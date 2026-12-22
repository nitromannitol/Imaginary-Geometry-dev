import IGBlueprint.Lib.N27_1_EarlyHeight
import IGBlueprint.Lib.N27_1_ExitRegStop
import IGBlueprint.Lib.N22_1GroundedHarmonic
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N21_3Sph

/-! # Node 27.1, piece 9.02: the final field reads the old banks

`readFinal_of_reg` is the piece with the regularity of the exit (7.01 and 7.02) as a hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

theorem ofReal_mem_closure_halfDisk {r x : ℝ} (hx : x ∈ Ioo (-r) r) :
    (x:ℂ) ∈ closure (halfDisk r) := by
  have hc : Continuous fun t : ℝ => (x:ℂ) + t * Complex.I := by fun_prop
  have ht : Tendsto (fun t : ℝ => (x:ℂ) + t * Complex.I) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    simpa using h
  have hb : ball (0:ℂ) r ∈ 𝓝 (x:ℂ) := isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 hx)
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [ht hb, self_mem_nhdsWithin] with t h1 h2
  refine ⟨?_, h1⟩
  show 0 < ((x:ℂ) + t * Complex.I).im
  simpa using h2

/-- The shore chart is holomorphic on the half-plane. -/
theorem differentiableOn_shore {b : PlaneRay} {t : ℝ} (h : b.atTip t) (c : ℚ) :
    DifferentiableOn ℂ (shore b t c) IGBlueprint.H := by
  have hd := (N21_3.isConformalBijection_chart h.1).1
  have he : DifferentiableOn ℂ (fun v : ℂ => Complex.exp (Complex.I * ((c:ℂ) + v)))
      IGBlueprint.H := by fun_prop
  have hm : MapsTo (fun v : ℂ => Complex.exp (Complex.I * ((c:ℂ) + v))) IGBlueprint.H
      (N21_3.puncDisc : Set ℂ) := by
    intro v hv
    have hv' : 0 < v.im := hv
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [mem_ball_zero_iff, Complex.norm_exp]
    have : (Complex.I * ((c:ℂ) + v)).re = -v.im := by simp
    rw [this]
    exact Real.exp_lt_one_iff.2 (by linarith)
  refine (hd.comp he hm).congr fun v hv => ?_
  show (if v ∈ IGBlueprint.H then _ else _) = _
  rw [if_pos hv]
  rfl

/-- The chart of the seventh interface is a bank chart of the earlier cut. -/
theorem shore_bankChart {U : Window} {b : PlaneRay} {T : ℝ} (h : ExitReg U b T) {q c : ℚ}
    (hq : (q:ℝ) < T) {k r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} {p : ℝ → ℝ} {L : ℂ → ℂ → ℝ}
    {F u : ℂ → ℝ} {e : Side} (he : EqOn g (shore b q c) (halfDisk r))
    (hm : MapsTo g (halfDisk r) (points U \ b.trace T))
    (hp : MapsTo p (Ioo (-r) r) (Iio (q:ℝ))) (ho : oldRead (oldLine b T) u F g p L k r e) :
    bankChart (points U \ b.trace q) r (shore b q c) := by
  have hsub : b.trace q ⊆ b.trace T := N21_3.trace_mono b hq.le
  refine ⟨hr, (differentiableOn_shore (h.1.1.2.2.2 q hq.le).2.1 c).mono inter_subset_left,
    (ho.2.1.mono subset_closure).congr he, fun z hz => ?_, fun x hx K hK hKc => ?_⟩
  · rw [← he hz]
    exact ⟨(hm hz).1, fun h' => (hm hz).2 (hsub h')⟩
  · have hpx : p x < q := hp hx
    have hgx : g x = b.η (p x) := by
      rw [(ho.2.2.2.2.2.2.1 x hx).2]
      show Complex.exp (b.tipLog (p x)) + 0 = _
      rw [add_zero, h.2.2.2.2.2.1 _ (hpx.le.trans hq.le)]
    have hnot : g x ∉ K := fun hx' => (hK hx').2 (by
      rw [hgx]
      exact Or.inr ⟨p x, hpx.le, rfl⟩)
    have hcont : ContinuousWithinAt g (closure (halfDisk r)) (x:ℂ) :=
      ho.1 _ (ofReal_mem_closure_halfDisk hx)
    have hev := (hcont.mono subset_closure).tendsto (hKc.isClosed.isOpen_compl.mem_nhds hnot)
    filter_upwards [hev, self_mem_nhdsWithin] with w hw hwD
    rw [← he hwD]
    exact hw

section
variable {k : ℝ} {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
  {τ : PlaneRay → ℝ}

theorem points_remWin {t : PlaneRay → ℝ} {x : ExitPair U} {T : ℝ} (ht : t x.1 = T)
    (hc : IsClosed (x.1.trace T)) : points (remWin t x) = points U \ x.1.trace T := by
  show interior (points U \ x.1.trace (t x.1)) = _
  rw [ht]
  exact (U.isOpen.sdiff hc).interior_eq

/-- The value of the field is harmonic off the trace and represents it. -/
theorem actual_rep (hu : U = ⊤ ∨ properData U m) {t : PlaneRay → ℝ} {x : ExitPair U} {T : ℝ}
    {M : Fld U} (ht : t x.1 = T) (h : ExitReg U x.1 T) (hm : actualMean k m t x M)
    (hb : x.1.hasBanks (Seed.flow k 0 0) T) :
    Harmonic (points U \ x.1.trace T) (hvalue M) ∧
    Represents M (points U \ x.1.trace T) (hvalue M) := by
  have hK : IsCompact (x.1.trace T) := h.2.1
  have hopen : IsOpen (points U \ x.1.trace T) := U.isOpen.sdiff hK.isClosed
  by_cases hT : U = ⊤
  · have hm' : Represents M (points (remWin t x)) (x.1.mean (Seed.flow k 0 0) (t x.1)) := by
      simpa only [actualMean, if_pos hT] using hm
    rw [points_remWin ht hK.isClosed, ht] at hm'
    obtain ⟨h1, h2, -⟩ := hvalue_of_rep hopen sdiff_subset (hb.1.mono fun z hz => hz.2) hm'
    exact ⟨h1, h2⟩
  · have hU : properData U m := hu.resolve_left hT
    have hm' : x.1.grounded (Seed.flow k 0 0) m (t x.1) M := by
      simpa only [actualMean, if_neg hT] using hm
    rw [ht] at hm'
    let A : Window := ⟨points U \ x.1.trace T, hopen⟩
    obtain ⟨g, hg, hR⟩ := N22_1.grounded_represents_harmonic (D := A) (Seed.flow k 0 0) T hU.1.2
      (fun z hz => hz.1) rfl hU.2.2.2.2 hK h.2.2.1 hm'
    obtain ⟨h1, h2, -⟩ := hvalue_of_rep (A := points A) hopen sdiff_subset hg hR
    exact ⟨h1, h2⟩

theorem points_cutResidual {b : PlaneRay} {T : ℝ} (hc : IsClosed (b.trace T)) :
    points (cutResidual U (T, b.absolute T)) = points U \ b.trace T := by
  show interior (points U \ (b.absolute T).trace T) = _
  rw [N22_1.trace_absolute, min_self]
  exact (U.isOpen.sdiff hc).interior_eq

theorem greenian_residual (hu : U = ⊤ ∨ properData U m) {b : PlaneRay} {T : ℝ}
    (h : ExitReg U b T) : Greenian (cutResidual U (T, b.absolute T)) := by
  have hK := h.2.1
  have hp := points_cutResidual (U := U) hK.isClosed
  constructor
  · rw [hp]
    by_contra hne
    have hsub : points U ⊆ b.trace T := sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 hne)
    have he : b.trace T = points U := h.2.2.1.antisymm hsub
    have hclopen : IsClopen (b.trace T) := ⟨hK.isClosed, he ▸ U.isOpen⟩
    have huniv := hclopen.eq_univ ⟨0, N21_3.zero_mem_trace b T⟩
    exact noncompact_univ ℂ (huniv ▸ hK)
  · rcases hu with hT | hU
    · refine InteractingSLE.GFF.zbAdmissible_mono (fun z hz => ?_)
        (N22_1.trace_zbAdmissible_to h.1.1)
      have hz' : z ∈ points (cutResidual U (T, b.absolute T)) := hz
      rw [hp] at hz'
      exact hz'.2
    · refine InteractingSLE.GFF.zbAdmissible_mono (fun z hz => ?_) hU.1.2
      have hz' : z ∈ points (cutResidual U (T, b.absolute T)) := hz
      rw [hp] at hz'
      exact hz'.1

theorem hvalue_sub {A : Set ℂ} (hA : IsOpen A) (hAU : A ⊆ points U) {M M₁ : Fld U}
    (h : Harmonic A (hvalue M)) (hR : Represents M A (hvalue M))
    (h₁ : Harmonic A (hvalue M₁)) (hR₁ : Represents M₁ A (hvalue M₁)) :
    EqOn (hvalue (M - M₁)) (fun z => hvalue M z - hvalue M₁ z) A := by
  have hI {g : ℂ → ℝ} (hg : Harmonic A g) {φ : Test U} (hφ : tsupport φ ⊆ A) :
      Integrable (fun z => g z * φ z) := by
    apply Continuous.integrable_of_hasCompactSupport
    · apply continuous_iff_continuousAt.2
      intro z
      by_cases hz : z ∈ A
      · exact (hg z hz).1.continuousAt.mul φ.continuous.continuousAt
      · have hn : ∀ᶠ w in 𝓝 z, w ∉ tsupport φ :=
          (isClosed_tsupport (φ : ℂ → ℝ)).isOpen_compl.mem_nhds fun h => hz (hφ h)
        exact (continuousAt_const (y := (0:ℝ))).congr
          (hn.mono fun w hw => by simp [image_eq_zero_of_notMem_tsupport hw])
    · exact φ.hasCompactSupport.mul_left
  refine (hvalue_of_rep hA hAU (g := fun z => hvalue M z - hvalue M₁ z)
    (fun z hz => (h z hz).sub (h₁ z hz)) fun φ hφ => ?_).2.2
  show M φ - M₁ φ = _
  rw [hR φ hφ, hR₁ φ hφ, ← integral_sub (hI h hφ) (hI h₁ hφ)]
  exact integral_congr_ae (ae_of_all _ fun z => (sub_mul _ _ _).symm)

/-- The final field reads the banks of the history, path by path. -/
theorem readsFinal_core (hk : flowing k) (hu : U = ⊤ ∨ properData U m) {x : ExitPair U}
    {M : Fld U} (h : ExitReg U x.1 (τ x.1)) (hm : actualMean k m τ x M)
    (hbT : x.1.hasBanks (Seed.flow k 0 0) (τ x.1))
    (hbq : ∀ q : ℚ, (q:ℝ) < τ x.1 → x.1.hasBanks (Seed.flow k 0 0) q)
    (h7 : ∀ s : ℝ, s < τ x.1 → (oldLine x.1 (τ x.1)).isolatedIn (Iic (τ x.1)) s →
      (oldLine x.1 (τ x.1)).pos s ≠ 0 →
      ∀ e : Side, ∃ (q c r : ℚ) (g : ℂ → ℂ) (p : ℝ → ℝ) (L : ℂ → ℂ → ℝ) (F : ℂ → ℝ),
        s < (q:ℝ) ∧ (q:ℝ) < τ x.1 ∧ 0 < r ∧ r < 1 ∧
        EqOn g (shore x.1 q c) (halfDisk r) ∧
        MapsTo g (closure (halfDisk r)) (points U) ∧
        MapsTo g (halfDisk r) (points (remWin τ x)) ∧
        s ∈ p '' Ioo (-(r:ℝ)) r ∧ MapsTo p (Ioo (-(r:ℝ)) r) (Iio (q:ℝ)) ∧
        oldRead (oldLine x.1 (τ x.1)) (x.1.mean (Seed.flow k 0 0) q) F g p L k r e)
    (h8 : ∀ q : ℚ, (q:ℝ) < τ x.1 → ∃ M₁ : Fld U, actualMean k m (fun _ => (q:ℝ)) x M₁ ∧
      ∀ c r : ℚ, 0 < r → r < 1 →
        bankChart (points (remWin (fun _ => (q:ℝ)) x)) r (shore x.1 q c) →
        closure (shore x.1 q c '' halfDisk r) ⊆ points U →
        IsCompact (closure (shore x.1 q c '' halfDisk r)) →
        MapsTo (shore x.1 q c) (halfDisk r) (points (remWin τ x)) →
        ∀ u ∈ Ioo (0:ℝ) r, oddAcross u (hvalue (M - M₁) ∘ shore x.1 q c)) :
    ReadsFinal k U (oldObs τ x) M := by
  have hcl := h.2.1.isClosed
  have hopen : IsOpen (points U \ x.1.trace (τ x.1)) := U.isOpen.sdiff hcl
  have hpts : points (cutResidual U (oldObs τ x)) = points U \ x.1.trace (τ x.1) :=
    points_cutResidual hcl
  have hrem : points (remWin τ x) = points U \ x.1.trace (τ x.1) := points_remWin rfl hcl
  obtain ⟨hH, hR⟩ := actual_rep hu rfl h hm hbT
  obtain ⟨hpos, harg⟩ := oldLine_absolute x.1 (τ x.1)
  refine ⟨exitReg_absolute h, greenian_residual hu h, hpts ▸ hH, hpts ▸ hR, ?_⟩
  intro s hs hiso h0 e
  have hs' : s ∈ Iic (τ x.1) := le_of_lt hs
  have hiso' : (oldLine x.1 (τ x.1)).isolatedIn (Iic (τ x.1)) s :=
    isolatedIn_congr (a := oldLine (x.1.absolute (τ x.1)) (τ x.1))
      (a' := oldLine x.1 (τ x.1)) rfl hpos.symm
      (fun s hs t ht => (harg s hs t ht).symm) subset_rfl hiso
  have h0' : (oldLine x.1 (τ x.1)).pos s ≠ 0 := by
    rw [hpos hs']
    exact h0
  obtain ⟨q, c, r, g, p, L, F, -, hqT, hr0, hr1, he, hcU, hcR, hsp, hpq, hread⟩ :=
    h7 s hs hiso' h0' e
  have hr : (0:ℝ) < r := by exact_mod_cast hr0
  rw [hrem] at hcR
  have hchart := shore_bankChart h hqT hr he hcR hpq hread
  have hregq : ExitReg U x.1 q := exitReg_mono h hqT.le
  have hclq := hregq.2.1.isClosed
  have himg : shore x.1 q c '' halfDisk r = g '' halfDisk r := (image_congr he).symm
  have hcomp : IsCompact (g '' closure (halfDisk (r:ℝ))) :=
    ((isBounded_ball.subset inter_subset_right).isCompact_closure).image_of_continuousOn hread.1
  have hcsub : closure (shore x.1 q c '' halfDisk r) ⊆ g '' closure (halfDisk (r:ℝ)) := by
    rw [himg]
    exact closure_minimal (image_mono subset_closure) hcomp.isClosed
  have hcU' : closure (shore x.1 q c '' halfDisk r) ⊆ points U :=
    hcsub.trans hcU.image_subset
  have hcK : IsCompact (closure (shore x.1 q c '' halfDisk r)) :=
    hcomp.of_isClosed_subset isClosed_closure hcsub
  obtain ⟨M₁, hm₁, hodd⟩ := h8 q hqT
  obtain ⟨hH₁, hR₁, hlim⟩ := earlyHeight hk hu hregq hm₁ (hbq q hqT) hchart hcK hcU'
  have hsubA : points U \ x.1.trace (τ x.1) ⊆ points U \ x.1.trace q :=
    sdiff_subset_sdiff_right (N21_3.trace_mono x.1 hqT.le)
  have hsub := hvalue_sub hopen sdiff_subset hH hR (hH₁.mono hsubA)
    fun φ hφ => hR₁ φ (hφ.trans hsubA)
  have hodd' := hodd c r hr0 hr1 (by rwa [points_remWin rfl hclq]) hcU' hcK (by
    rw [hrem]
    exact hcR.congr he)
  refine ⟨r, g, p, L, F, hr, ?_, hcU, ?_, hsp, fun y hy => (hpq hy).trans hqT, ?_⟩
  · exact hchart.2.1.congr he
  · rw [hpts]
    exact hcR
  · refine oldRead_transfer (a := oldLine x.1 (τ x.1))
      (a' := oldLine (x.1.absolute (τ x.1)) (τ x.1)) rfl hpos harg hread fun y hy => ?_
    obtain ⟨u, hyu, hur⟩ := exists_between (abs_lt.2 hy)
    have hu0 : 0 < u := (abs_nonneg y).trans_lt hyu
    have hfilter : 𝓝[halfDisk u] (y:ℂ) = 𝓝[halfDisk (r:ℝ)] (y:ℂ) := by
      refine nhdsWithin_eq_nhdsWithin (s := ball (0:ℂ) u) ?_ isOpen_ball ?_
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
        exact hyu
      · ext z
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, ball_subset_ball hur.le h2⟩, h3⟩
        · rintro ⟨⟨h1, -⟩, h3⟩
          exact ⟨⟨h1, h3⟩, h3⟩
    have hA := odd_tendsto_zero (hodd' u ⟨hu0, hur⟩) (abs_lt.1 hyu)
    rw [hfilter] at hA
    have hB := (hA.add (hlim y hy))
    rw [add_zero] at hB
    refine hB.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
    have hz' : shore x.1 q c z ∈ points U \ x.1.trace (τ x.1) := by
      rw [← he hz]
      exact hcR hz
    show hvalue (M - M₁) (shore x.1 q c z) +
      (hvalue M₁ (shore x.1 q c z) - x.1.mean (Seed.flow k 0 0) q (shore x.1 q c z)) =
      hvalue M (g z) - x.1.mean (Seed.flow k 0 0) q (g z)
    have hsz : hvalue (M - M₁) (shore x.1 q c z) =
        hvalue M (shore x.1 q c z) - hvalue M₁ (shore x.1 q c z) := hsub hz'
    rw [hsz, he hz]
    ring

theorem recordStop_min_const {P : Measure PlaneRay} {t : PlaneRay → ℝ}
    (h : RecordStop P PlaneRay.absolute t) (c : ℝ) :
    RecordStop P PlaneRay.absolute fun e => min c (t e) := by
  refine ⟨aemeasurable_const.min h.1, fun s => ?_⟩
  by_cases hc : c ≤ s
  · exact ⟨univ, MeasurableSet.univ, ae_of_all _ fun e => by simp [hc]⟩
  · obtain ⟨B, hB, he⟩ := h.2 s
    refine ⟨B, hB, he.mono fun e h => ?_⟩
    rw [← h]
    simp [hc]

/-- The early means at the rational times before the exit, at one sample. -/
theorem early_charts {M : ExitPair U → Fld U}
    (h8 : ∀ q : ℚ, let t := fun b => min (q : ℝ) (τ b)
      ∃ M₁ : ExitPair U → Fld U, Recorded J (readSigma J (oldObs t)) M₁ ∧
        ∀ᵐ x ∂J, actualMean k m t x (M₁ x) ∧
          ∀ c r : ℚ, 0 < r → r < 1 →
            let f := shore x.1 (t x.1) c
            bankChart (points (remWin t x)) r f →
            closure (f '' halfDisk r) ⊆ points U →
            IsCompact (closure (f '' halfDisk r)) →
            MapsTo f (halfDisk r) (points (remWin τ x)) →
            ∀ u ∈ Ioo (0 : ℝ) r, oddAcross u (hvalue (M x - M₁ x) ∘ f)) :
    ∀ᵐ x ∂J, ∀ q : ℚ, (q:ℝ) < τ x.1 → ∃ M₁ : Fld U,
      actualMean k m (fun _ => (q:ℝ)) x M₁ ∧ ∀ c r : ℚ, 0 < r → r < 1 →
        bankChart (points (remWin (fun _ => (q:ℝ)) x)) r (shore x.1 q c) →
        closure (shore x.1 q c '' halfDisk r) ⊆ points U →
        IsCompact (closure (shore x.1 q c '' halfDisk r)) →
        MapsTo (shore x.1 q c) (halfDisk r) (points (remWin τ x)) →
        ∀ u ∈ Ioo (0:ℝ) r, oddAcross u (hvalue (M x - M₁) ∘ shore x.1 q c) := by
  refine ae_all_iff.2 fun q => ?_
  obtain ⟨M₁, -, h₁⟩ := h8 q
  filter_upwards [h₁] with x hx hq
  have hmin : min (q:ℝ) (τ x.1) = q := min_eq_left hq.le
  refine ⟨M₁ x, ?_⟩
  simpa only [actualMean, remWin, hmin] using hx

theorem banks_of_proper (hu : properData U m) {t : PlaneRay → ℝ} {x : ExitPair U} {M : Fld U}
    (h : actualMean k m t x M) : x.1.hasBanks (Seed.flow k 0 0) (t x.1) := by
  have h' : x.1.grounded (Seed.flow k 0 0) m (t x.1) M := by
    simpa only [actualMean, if_neg hu.2.2.2.1] using h
  exact h'.1

theorem readFinal_proper (hk : flowing k) (hu : properData U m) (hv : exitWindow V U)
    (hj : ExitPrescription (Seed.flow k 0 0) m V J) (ht : exitStop V J τ)
    (hreg : ∀ᵐ x ∂J, ExitReg U x.1 (τ x.1)) (seven : I7 k) (eight : I8 k) :
    ∃ M : ExitPair U → Fld U, ∀ᵐ x ∂J,
      actualMean k m τ x (M x) ∧ ReadsFinal k U (oldObs τ x) (M x) := by
  obtain ⟨M, -, hM, h8⟩ := eight.1 U V m J τ hu hv hj ht
  have h7 := seven.1 U V m J τ hu hv hj ht
  refine ⟨M, ?_⟩
  filter_upwards [hM, early_charts h8, hreg, h7] with x hx h8x hr h7x
  have hb : x.1.hasBanks (Seed.flow k 0 0) (τ x.1) := banks_of_proper (t := τ) hu hx
  have hbq : ∀ q : ℚ, (q:ℝ) < τ x.1 → x.1.hasBanks (Seed.flow k 0 0) q := fun q hq => by
    obtain ⟨M₁, hM₁, -⟩ := h8x q hq
    have h := banks_of_proper (t := fun _ => (q:ℝ)) hu hM₁
    exact h
  exact ⟨hx, readsFinal_core hk (Or.inr hu) hr hx hb hbq h7x h8x⟩

theorem readFinal_plane {S : Measure (ExitPair (⊤ : Window))} (hk : flowing k)
    (hv : exitWindow V ⊤) (hs : AbsoluteExitLaw (Seed.flow k 0 0) V S) (hp : unpinned S)
    (ht : exitStop V S τ) (hreg : ∀ᵐ x ∂S, ExitReg ⊤ x.1 (τ x.1)) (seven : I7 k) (eight : I8 k) :
    ∃ M : ExitPair (⊤ : Window) → Fld (⊤ : Window), ∀ᵐ x ∂S,
      actualMean k (fun _ => 0) τ x (M x) ∧ ReadsFinal k ⊤ (oldObs τ x) (M x) := by
  obtain ⟨M, -, hM, h8⟩ := eight.2 V S τ hv hs hp ht
  have h7 := seven.2 V S τ hv hs hp ht
  have hbank : ∀ᵐ x ∂S, ∀ q : ℚ, x.1.hasBanks (Seed.flow k 0 0) (min (q:ℝ) (τ x.1)) := by
    refine ae_all_iff.2 fun q => ?_
    obtain ⟨-, K, -, M₀, -, -, -, hB⟩ := hs.2.2 (fun e => min (q:ℝ) (τ e))
      (recordStop_min_const ht.1 q) (ht.2.mono fun x hx => (min_le_right _ _).trans hx)
    exact hB.mono fun x hx => hx.1
  obtain ⟨-, K, -, M₀, -, -, -, hB⟩ := hs.2.2 τ ht.1 ht.2
  refine ⟨M, ?_⟩
  filter_upwards [hM, early_charts h8, hreg, h7, hbank, hB] with x hx h8x hr h7x hbx hBx
  refine ⟨hx, readsFinal_core hk (Or.inl rfl) hr hx hBx.1 (fun q hq => ?_) h7x h8x⟩
  have h := hbx q
  rwa [min_eq_left hq.le] at h

/-- Piece 9.02 with the regularity of the exits as a hypothesis. -/
theorem readFinal_of_reg (hk : flowing k)
    (hreg : onExits k fun U _ J τ => ∀ᵐ x ∂J, ExitReg U x.1 (τ x.1))
    (seven : I7 k) (eight : I8 k) :
    onExits k fun U m J τ =>
      ∃ M : ExitPair U → Fld U, ∀ᵐ x ∂J,
        actualMean k m τ x (M x) ∧ ReadsFinal k U (oldObs τ x) (M x) :=
  ⟨fun U V m J τ hu hv hj ht =>
      readFinal_proper hk hu hv hj ht (hreg.1 U V m J τ hu hv hj ht) seven eight,
    fun V S τ hv hs hp ht =>
      readFinal_plane hk hv hs hp ht (hreg.2 V S τ hv hs hp ht) seven eight⟩

end

end Items

end IGBlueprint.Lib.N27_1.Q025
