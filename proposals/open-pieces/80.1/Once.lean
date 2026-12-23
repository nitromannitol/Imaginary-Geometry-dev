import IGBlueprint.QScratch.Sep80Free
import IGBlueprint.QScratch.GaussProb
import IGBlueprint.QScratch.S3Facts
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N27_5TravelRuns
import IGBlueprint.Lib.N80_1Gap
import IGBlueprint.Lib.N20_0Kernel
import IGBlueprint.Lib.N28_1_NoLaunchReturn
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.N20_1T

/-! # 80.1, clause F3 (`Once`): no line of the second path visits the new tip twice

Root. Named parts: `Grow`, the nesting of the lines of one field, `RefCoupling` (all three in the words of the files
`Sep80Free`, `Root80_1`), and `TipOnce`, the one new fact, on the radial law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.QOnce
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.QRoot80 IGBlueprint.QSep80
local notation "𝕀" => unitInterval

attribute [local irreducible] IGBlueprint.Lib.N80Gap.gapAt

/-- At almost every capacity time `u` the radial one-force path never comes back to its tip of time `u`. The set `N`
carries the measurability: it holds every bad pair of a time and a run. -/
def TipOnce : Prop :=
  ∀ (q ρ μ w v : ℝ), flowing q → -2 < ρ → v + 2 * π - w ∈ Icc 0 (2 * π) →
    ∃ N : Set (ℝ × Radial), MeasurableSet N ∧
      (∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), ∀ᵐ u ∂(volume : Measure ℝ), (u, r) ∉ N) ∧
      ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), ∀ u u' : ℝ≥0, 0 < u → u < u' → ((u : ℝ), r) ∉ N →
        r.tip u' ≠ r.tip u

/-- A line that stays below the level on which the reference line ends is an initial part of it. -/
theorem line_prefix {A B : Curve} {x : ℝ} (hn : A.Prefix B ∨ B.Prefix A)
    (hlow : ∀ t ∈ Icc (0 : ℝ) 1, (value (A.run t)).re < x) (hB : ∃ z : ℂ, B.finish = pt z ∧ z.re = x) :
    A.Prefix B := by
  rcases hn with h | ⟨t, ht, e⟩
  · exact h
  obtain ⟨z, hz, hzx⟩ := hB
  have hf : B.finish = A.run t := by
    show B.run 1 = A.run t
    rw [← e, IGBlueprint.Lib.N14_1.run_prefix ht ⟨zero_le_one, le_rfl⟩, mul_one]
  have h := hlow t ⟨ht.1, ht.2⟩
  rw [← hf, hz] at h
  change z.re < x at h
  exact absurd (hzx ▸ h) (lt_irrefl _)

/-- An initial part of the reference line is the reference path up to a capacity time. -/
theorem cut_of_prefix {B X : Curve} {τ : ℝ≥0} {Pt : ℝ≥0 → ℂ} (hPt : ContinuousOn Pt (Icc 0 τ))
    (hBo : B = Curve.ofFun (fun s => pt (Pt (s.toNNReal * τ)))) (h : X.Prefix B) :
    ∃ u ≤ τ, X = Curve.ofFun (fun s => pt (Pt (s.toNNReal * u))) ∧ X.finish = pt (Pt u) ∧
      ContinuousOn (fun s : ℝ => pt (Pt (s.toNNReal * u))) 𝕀 := by
  set F : ℝ → Sph := fun s => pt (Pt (s.toNNReal * τ)) with hF
  have hmaps : MapsTo (fun s : ℝ => s.toNNReal * τ) 𝕀 (Icc 0 τ) := fun s hs =>
    ⟨bot_le, mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hs.2)⟩
  have hFc : ContinuousOn F 𝕀 :=
    OnePoint.continuous_coe.comp_continuousOn
      (hPt.comp (continuous_real_toNNReal.mul continuous_const).continuousOn hmaps)
  rw [hBo] at h
  obtain ⟨s0, hs0, hXs⟩ := (IGBlueprint.Lib.N11_1FinFin.prefix_iff (F := F) hFc).1 h
  set u : ℝ≥0 := s0.toNNReal * τ with hu
  have he : ∀ y : ℝ, F (s0 * y) = pt (Pt (y.toNNReal * u)) := fun y => by
    show pt (Pt ((s0 * y).toNNReal * τ)) = pt (Pt (y.toNNReal * u))
    rw [Real.toNNReal_mul hs0.1, hu, mul_comm s0.toNNReal y.toNNReal, mul_assoc]
  have hc : ContinuousOn (fun y => F (s0 * y)) 𝕀 :=
    hFc.comp (continuous_const.mul continuous_id).continuousOn fun y hy => unitInterval.mul_mem hs0 hy
  refine ⟨u, (hmaps hs0).2, ?_, ?_, ?_⟩
  · rw [hXs]
    exact IGBlueprint.Lib.N5_2.ofFun_congr fun y _ => he y
  · rw [hXs]
    unfold IGBlueprint.Lib.N11_1FinFin.upTo
    rw [IGBlueprint.Lib.N27_5.finish_ofFun' hc, he]
    simp
  · exact hc.congr fun y _ => (he y).symm

/-- The end of the image of a curve. -/
theorem map_finish_on {c : Curve} {f : Sph → Sph} (hf : ContinuousOn f c.trace) : (c.map f).finish = f c.finish := by
  have hK : IsCompact c.trace := isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)
  rw [IGBlueprint.Lib.N17_2Chart.map_eq hK Subset.rfl hf, IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  show f (c.rep 1) = f (c.run ((1 : unitInterval) : ℝ))
  rw [IGBlueprint.Lib.N17_2Chart.run_coe]

/-- If the path of `c` takes the value `p`, after `f`, at one parameter at most, the image of `c` visits `p` once. -/
theorem times_le_one {c : Curve} {F : ℝ → Sph} (hF : ContinuousOn F 𝕀) (hc : c = Curve.ofFun F) {f : Sph → Sph}
    (hf : ContinuousOn f c.trace) {p : Sph} (h : ∀ s ∈ 𝕀, ∀ s' ∈ 𝕀, f (F s) = p → f (F s') = p → s = s') :
    ((c.map f).times p).encard ≤ 1 := by
  have htr : c.trace = F '' 𝕀 := by rw [hc, IGBlueprint.Lib.N5_2.trace_ofFun hF]
  have hmap : c.map f = Curve.ofFun (f ∘ F) := by
    rw [hc]
    exact IGBlueprint.Lib.N27_5.map_ofFun_on hF (isCompact_Icc.image_of_continuousOn hF) (htr ▸ hf)
      (mapsTo_image F 𝕀)
  have hfF : ContinuousOn (f ∘ F) 𝕀 := hf.comp hF (htr ▸ mapsTo_image F 𝕀)
  obtain ⟨φ, -, hs, hφ⟩ := IGBlueprint.Lib.N5_2Fin.exists_clock hfF
  rw [Set.encard_le_one_iff]
  rintro a b ⟨ha, hap⟩ ⟨hb, hbp⟩
  obtain ⟨s, hsa⟩ := hs ⟨a, ha⟩
  obtain ⟨s', hsb⟩ := hs ⟨b, hb⟩
  have key : ∀ (t : ℝ) (ht : t ∈ 𝕀) (s : 𝕀), φ s = ⟨t, ht⟩ → (c.map f).run t = p → f (F s) = p := by
    intro t ht s e hp
    have h1 := hφ s
    rw [← hmap, e] at h1
    exact h1.symm.trans hp
  have e := h s s.2 s' s'.2 (key a ha s hsa hap) (key b hb s' hsb hbp)
  have : s = s' := Subtype.ext e
  rw [this, hsb] at hsa
  exact (congrArg Subtype.val hsa).symm

/-- A point of the base of the strip does not go into the region of the cut. -/
theorem base_not_region {I : AnnularCut} (hI : I.marked) {z : ℂ} (hz : z.re = 0) :
    I.logPoint z ∉ I.region := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' IGBlueprint.Lib.N79_2.ringSet I.modulus) I.region := hI.2.2.2.2.1
  have hpole : pole ∉ I.region := fun h => IGBlueprint.QGrow.pole_notin_outer I hI h.1
  have hn : ‖Complex.exp (z - (I.modulus : ℂ))‖ = Real.exp (-I.modulus) := by
    rw [Complex.norm_exp]
    simp [hz]
  refine IGBlueprint.Lib.N79_2.boundary_not_mem hext hpole ?_ ?_
  · refine IGBlueprint.Lib.N79_2.mem_closure_ringSet hm ?_
    rw [hn]
    exact ⟨le_rfl, Real.exp_le_one_iff.2 (by linarith)⟩
  · intro h
    exact lt_irrefl _ (hn ▸ h.1)

set_option maxHeartbeats 1000000 in
theorem once_of_tip (p : PairParameters) (hp : p.good) (M : OuterObservation) (hgp : GaussianProb p) (gr : Grow p M)
    (nest : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ᵐ h ∂I.gaussian p, ∀ A B,
      I.lineBefore p h false A → I.lineBefore p h false B → A.Prefix B ∨ B.Prefix A)
    (coup : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ x ∈ Ioo 0 I.modulus, RefCoupling p I x)
    (tip : TipOnce) : Once p M := by
  intro I hI hs hM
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
      ∀ A0 (T : ℝ), I.lineBefore p h false A0 → T ∈ Ioo (0 : ℝ) 1 →
      J.stub = I.stub.join ((A0.part 0 T).map (I.logPoint ∘ value)) → J.marked →
      (∀ t ∈ Icc 0 T, (value (A0.run t)).re < I.modulus - I.modulus / (n + 2)) →
      ∀ A, I.lineBefore p h false A →
      (∀ t ∈ Icc (0 : ℝ) 1, (value (A.run t)).re < I.modulus - I.modulus / (n + 2)) →
      ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1 := by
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
    obtain ⟨Y, hY, κ, hκ, run, w, v, μ, hrun, hwv, hac, hcp⟩ := coup I hI hs hM x hxm
    obtain ⟨N', hN'm, hN'ae, hN'⟩ := tip p.q p.ρ μ w v hq hρ hwv
    set N : Set (ℝ × (Fld I.window × Y)) :=
      {z | I.time < z.1 ∧ (IGBlueprint.Lib.N80Gap.gapAt (z.1 - I.time) (run z.2.2) ∉ Ioo 0 (2 * π) ∨
        (z.1 - I.time, run z.2.2) ∈ N')} with hNdef
    have hN : MeasurableSet N := by
      have hf : Measurable fun z : ℝ × (Fld I.window × Y) => (z.1 - I.time, run z.2.2) :=
        (measurable_fst.sub_const I.time).prodMk (hrun.comp (measurable_snd.comp measurable_snd))
      have hG : Measurable fun z : ℝ × (Fld I.window × Y) =>
          IGBlueprint.Lib.N80Gap.gapAt (z.1 - I.time) (run z.2.2) :=
        Measurable.comp (g := fun y : ℝ × Radial => IGBlueprint.Lib.N80Gap.gapAt y.1 y.2)
          IGBlueprint.Lib.N80Gap.measurable_gapAt hf
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((hG measurableSet_Ioo.compl).union (hf hN'm))
    have hlaw : ∀ {Q : Radial → Prop}, (∀ᵐ r ∂radial p.q μ (CircleWord.reciprocal w v p.ρ), Q r) →
        ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ), Q (run ω.2) := fun h =>
      ae_of_ae_map (hrun.comp measurable_snd).aemeasurable (hac.ae_le h)
    have hgap := hlaw (IGBlueprint.Lib.N80Gap.ae_gap_tip p.q p.ρ μ w v hq hρ hwv)
    have h0 : ∀ᵐ ω ∂(I.gaussian p ⊗ₘ κ), ∀ᵐ t ∂(volume : Measure ℝ), (t, ω) ∉ N := by
      filter_upwards [hgap, hlaw hN'ae] with ω hω hω'
      have h1 := (measurePreserving_sub_right volume I.time).quasiMeasurePreserving.ae hω.1
      have h2 := (measurePreserving_sub_right volume I.time).quasiMeasurePreserving.ae hω'
      filter_upwards [h1, h2] with t ht ht' hmem
      rcases hmem.2 with h | h
      · exact h (ht (sub_pos.2 hmem.1))
      · exact ht' h
    have hlev := ae_level_time p M hgp gr I hI hs hM (ordered_of_nested p M I hI hM (nest I hI hs hM)) κ N hN h0
    filter_upwards [hlev] with s hsl
    refine ae_fst_of_compProd (I.gaussian p) κ (Q := fun h => ∀ J, I.grownIn p h s J →
      ∀ A0 (T : ℝ), I.lineBefore p h false A0 → T ∈ Ioo (0 : ℝ) 1 →
      J.stub = I.stub.join ((A0.part 0 T).map (I.logPoint ∘ value)) → J.marked →
      (∀ t ∈ Icc 0 T, (value (A0.run t)).re < x) →
      ∀ A, I.lineBefore p h false A → (∀ t ∈ Icc (0 : ℝ) 1, (value (A.run t)).re < x) →
      ((A.map (I.logPoint ∘ value)).times J.stub.finish).encard ≤ 1) ?_
    filter_upwards [hsl, hcp, hgap, hlaw hN', ae_compProd_fst (I.gaussian p) κ (nest I hI hs hM)]
      with ω h1 h2 h3 h5 h4 J hJg A0 T hline0 hT hstub hJm hlow0 A hline hlow
    obtain ⟨e, B, τ, Pt, φ, hg, hB, hBx, hτ, hPt, hBo, hper, hφ, hin, hclock⟩ := h2
    have hTI : T ∈ 𝕀 := Ioo_subset_Icc_self hT
    have h1I : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
    have h0I : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
    set X := A0.part 0 T with hX
    have hrunA : ∀ c ∈ 𝕀, ∀ u ∈ 𝕀, (A0.part 0 c).run u = A0.run (c * u) := fun c hc u hu =>
      IGBlueprint.Lib.N14_1.run_prefix hc hu
    have XB : X.Prefix B := by
      rcases h4 A0 B hline0 hB with ⟨t, ht, e'⟩ | ⟨t, ht, e'⟩
      · exact ⟨t * T, unitInterval.mul_mem ht hTI, by rw [hX, ← e', IGBlueprint.Lib.N1_1.part_part B ht hTI]⟩
      · have hTt : T < t := by
          by_contra hle
          obtain ⟨zB, hzB, hzBx⟩ := hBx
          have hf : B.finish = A0.run t := by
            show B.run 1 = A0.run t
            rw [← e', hrunA t ht 1 h1I, mul_one]
          have := hlow0 t ⟨ht.1, not_lt.1 hle⟩
          rw [← hf, hzB] at this
          change zB.re < x at this
          exact lt_irrefl _ (hzBx ▸ this)
        have ht0 : 0 < t := hT.1.trans hTt
        have hq' : T / t ∈ 𝕀 := ⟨div_nonneg hTI.1 ht.1, (div_le_one ht0).2 hTt.le⟩
        refine ⟨T / t, hq', ?_⟩
        rw [← e', IGBlueprint.Lib.N1_1.part_part A0 ht hq', mul_div_cancel₀ _ ht0.ne', hX]
    obtain ⟨u, huτ', hXo, hXfin, -⟩ := cut_of_prefix hPt hBo XB
    have hXend : X.finish = A0.run T := by
      show X.run 1 = A0.run T
      rw [hX, hrunA T hTI 1 h1I, mul_one]
    have hXstart : X.start = A0.start := by
      show X.run 0 = A0.run 0
      rw [hX, hrunA T hTI 0 h0I, mul_zero]
    have hu0 : 0 < u := by
      refine pos_of_ne_zero fun h0u => ?_
      have hsing : ∀ c ∈ 𝕀, X.run c = pt (Pt 0) := by
        intro c hc
        have hcont : ContinuousOn (fun s : ℝ => pt (Pt (s.toNNReal * u))) 𝕀 := by
          simpa [h0u] using (continuousOn_const : ContinuousOn (fun _ : ℝ => pt (Pt 0)) 𝕀)
        have : X.run c ∈ X.trace := ⟨c, hc, rfl⟩
        rw [hXo, IGBlueprint.Lib.N5_2.trace_ofFun hcont] at this
        obtain ⟨y, -, hy⟩ := this
        rw [hXo, ← hy, h0u]
        simp only [mul_zero]
      have : A0.run T = A0.run 0 := by
        rw [← hXend]
        exact (hsing 1 h1I).trans ((hsing 0 h0I).symm.trans hXstart)
      exact hT.1.ne' (hline0.1 hTI h0I this)
    have huτ : u ∈ Ioc 0 τ := ⟨hu0, huτ'⟩
    have htime : J.time = I.time + u := by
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
    have hbad : ¬ (IGBlueprint.Lib.N80Gap.gapAt u (run ω.2) ∉ Ioo 0 (2 * π) ∨ ((u : ℝ), run ω.2) ∈ N') := by
      intro hc
      refine hnot ⟨?_, ?_⟩
      · show I.time < J.time
        rw [htime]
        exact lt_add_of_pos_right _ (NNReal.coe_pos.2 hu0)
      · show IGBlueprint.Lib.N80Gap.gapAt (J.time - I.time) (run ω.2) ∉ Ioo 0 (2 * π) ∨
          (J.time - I.time, run ω.2) ∈ N'
        rw [htime, add_sub_cancel_left]
        exact hc
    rw [not_or, not_not] at hbad
    obtain ⟨hgu, huN⟩ := hbad
    obtain ⟨hdisk, hnew⟩ := h3.2 u hu0 hgu
    have hre : 0 < (Pt u).re := hin u huτ hdisk
    have hTu : A0.run T = pt (Pt u) := hXend.symm.trans hXfin
    have hrex : (Pt u).re < x := by
      have := hlow0 T ⟨hT.1.le, le_rfl⟩
      rw [hTu] at this
      exact this
    have hstrip : Pt u ∈ {z : ℂ | z.re ∈ Ioo 0 I.modulus} := ⟨hre, hrex.trans hxm.2⟩
    have hAB : A.Prefix B := line_prefix (h4 A B hline hB) hlow hBx
    obtain ⟨uA, huAτ, hAo, -, hAc⟩ := cut_of_prefix hPt hBo hAB
    have hfA : ContinuousOn (I.logPoint ∘ value) A.trace := continuousOn_logValue I hI A hline.2.2.2.1
    have hfX : ContinuousOn (I.logPoint ∘ value) X.trace := by
      refine (continuousOn_logValue I hI A0 hline0.2.2.2.1).mono ?_
      rintro y ⟨c, hc, rfl⟩
      rw [hrunA T hTI c hc]
      exact ⟨T * c, unitInterval.mul_mem hTI hc, rfl⟩
    have hfinish : J.stub.finish = I.logPoint (Pt u) := by
      have hstart : (X.map (I.logPoint ∘ value)).start = I.stub.finish := by
        have hK : IsCompact X.trace := isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run X)
        rw [IGBlueprint.Lib.N27_4.start_map_eq hK Subset.rfl hfX, hXstart, hline0.2.1]
        exact hI.2.2.2.2.2.1
      rw [hstub, IGBlueprint.Lib.N31_6.finish_join hstart.symm, map_finish_on hfX, hXfin]
      rfl
    obtain ⟨φA, -, -, hφA⟩ := IGBlueprint.Lib.N5_2Fin.exists_clock hAc
    have huniq : ∀ s ∈ 𝕀, (I.logPoint ∘ value) (pt (Pt (s.toNNReal * uA))) = J.stub.finish →
        s.toNNReal * uA = u := by
      intro s hsI hs
      set u' : ℝ≥0 := s.toNNReal * uA with hu'
      have htr : pt (Pt u') ∈ A.trace := by
        refine ⟨φA ⟨s, hsI⟩, (φA ⟨s, hsI⟩).2, ?_⟩
        have h := hφA ⟨s, hsI⟩
        rw [← hAo] at h
        exact h
      have heq : I.logPoint (Pt u') = I.logPoint (Pt u) := hs.trans hfinish
      have hregion : I.logPoint (Pt u) ∈ I.region :=
        hI.2.2.2.2.1.1.2.2.1.mapsTo ⟨_, exp_mem_ring hstrip, rfl⟩
      have hstrip' : Pt u' ∈ {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
        rcases hline.2.2.2.1 htr with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
        · have : z = Pt u' := OnePoint.coe_injective he
          exact this ▸ hz
        · have : z = Pt u' := OnePoint.coe_injective he
          have h0 : (Pt u').re = 0 := this ▸ hz
          exact absurd (heq ▸ hregion) (base_not_region hI h0)
      have hexp : Complex.exp (Pt u' - I.modulus) = Complex.exp (Pt u - I.modulus) := by
        have hinj : InjOn I.map (pt '' ring I.modulus) := hI.2.2.2.2.1.1.2.2.1.injOn
        exact OnePoint.coe_injective
          (hinj ⟨_, exp_mem_ring hstrip', rfl⟩ ⟨_, exp_mem_ring hstrip, rfl⟩ heq)
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
      have hpt : Pt u' = Pt u + (fullTurn : ℂ) * k * Complex.I := by
        have e2 : (fullTurn : ℂ) = 2 * π := by unfold fullTurn; push_cast; ring
        rw [e2]
        linear_combination hk
      have hu'0 : 0 < u' := by
        refine pos_of_ne_zero fun h => ?_
        have hFc : ContinuousOn (fun s : ℝ => pt (Pt (s.toNNReal * τ))) 𝕀 := by
          refine OnePoint.continuous_coe.comp_continuousOn
            (hPt.comp (continuous_real_toNNReal.mul continuous_const).continuousOn fun y hy =>
              ⟨bot_le, mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hy.2)⟩)
        have hB0 : B.start = pt (Pt 0) := by
          have h0 := IGBlueprint.Lib.N4_3Rep.start_ofFun hFc
          rw [hBo, h0]
          simp
        have hbase : B.start = pt (I.driver * Complex.I) := hB.2.1
        have h00 : Pt 0 = I.driver * Complex.I := OnePoint.coe_injective (hB0.symm.trans hbase)
        have h01 := hstrip'.1
        rw [h, h00] at h01
        simp at h01
      have hu'τ : u' ∈ Ioc 0 τ := by
        refine ⟨hu'0, le_trans ?_ huAτ⟩
        exact mul_le_of_le_one_left bot_le (Real.toNNReal_le_one.2 hsI.2)
      have htip : (run ω.2).tip u' = (run ω.2).tip u := by
        rw [← hφ u huτ hre, ← hφ u' hu'τ hstrip'.1, hpt, hper]
      rcases lt_trichotomy u' u with h | h | h
      · exact absurd htip.symm (hnew u' h)
      · exact h
      · exact absurd htip (h5 u u' hu0 h huN)
    refine times_le_one hAc hAo hfA (p := J.stub.finish) fun s hsI s' hsI' hs hs' => ?_
    have e1 := huniq s hsI hs
    have e2 := huniq s' hsI' hs'
    have huA : uA ≠ 0 := by
      intro h
      rw [h, mul_zero] at e1
      exact hu0.ne e1
    have := mul_right_cancel₀ huA (e1.trans e2.symm)
    have h' := congrArg (fun r : ℝ≥0 => (r : ℝ)) this
    simpa [Real.coe_toNNReal _ hsI.1, Real.coe_toNNReal _ hsI'.1] using h'
  filter_upwards [ae_all_iff.2 key] with s hsk
  filter_upwards [ae_all_iff.2 hsk] with h hh J hJg A hline
  have hJg' := hJg
  obtain ⟨A0, hline0, -, hJm, -, -, -, T, hT, hstub, -⟩ := hJg'
  obtain ⟨n0, hn0⟩ := exists_level I hm A0 hline0.2.2.2.1 T (Ioo_subset_Icc_self hT)
  obtain ⟨n1, hn1⟩ := exists_level I hm A hline.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩
  have mono : ∀ a b : ℕ, a ≤ b → I.modulus - I.modulus / (a + 2) ≤ I.modulus - I.modulus / (b + 2) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact sub_le_sub_left (div_le_div_of_nonneg_left hm.le (by positivity) (by linarith)) _
  exact hh (max n0 n1) J hJg A0 T hline0 hT hstub hJm
    (fun t ht => (hn0 t ht).trans_le (mono _ _ (le_max_left _ _))) A hline
    (fun t ht => (hn1 t ht).trans_le (mono _ _ (le_max_right _ _)))


/-! ## The radial one-force path does not come back to its tip of a given capacity time -/

section Radial
open Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.RadSew IGBlueprint.Lib.N23_1Fin

/-- A function is bounded below on the rationals of each window `[1/(n+1), n+1]`. -/
def Apart (f : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ t : ℚ, (t : ℝ) ∈ Icc (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) → ((k : ℝ) + 1)⁻¹ ≤ f t

theorem apart_congr {f g : ℝ → ℝ} (h : ∀ t : ℚ, 0 < (t : ℝ) → f t = g t) : Apart f ↔ Apart g := by
  refine forall_congr' fun n => exists_congr fun k => forall₂_congr fun t ht => ?_
  rw [h t (lt_of_lt_of_le (by positivity) ht.1)]

theorem apart_iff {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) : Apart f ↔ ∀ t : ℝ, 0 < t → 0 < f t := by
  constructor
  · intro hS t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (max t t⁻¹)
    have h1 : t < (n : ℝ) + 1 := by linarith [le_max_left t t⁻¹]
    have h2 : ((n : ℝ) + 1)⁻¹ < t := inv_lt_of_inv_lt₀ ht (by linarith [le_max_right t t⁻¹])
    obtain ⟨k, hk⟩ := hS n
    have hcl : IsClosed {x : ℝ | ((k : ℝ) + 1)⁻¹ ≤ f x} := isClosed_le continuous_const hf
    have hsub : Ioo (((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1) ∩ range (Rat.cast : ℚ → ℝ) ⊆ {x | ((k : ℝ) + 1)⁻¹ ≤ f x} := by
      rintro _ ⟨hx, q, rfl⟩
      exact hk q (Ioo_subset_Icc_self hx)
    have h := closure_minimal hsub hcl
      (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo ⟨h2, h1⟩)
    exact lt_of_lt_of_le (by positivity) h
  · intro h n
    have hab : ((n : ℝ) + 1)⁻¹ ≤ (n : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact (inv_le_one_of_one_le₀ h1).trans h1
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hf.continuousOn
    have hx0 : 0 < f x := h x (lt_of_lt_of_le (by positivity) hx.1)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx0
    rw [one_div] at hk
    exact ⟨k, fun t ht => hk.le.trans (hmin ht)⟩

theorem measurableSet_apart {α : Type} [MeasurableSpace α] (F : α → ℝ → ℝ)
    (hF : ∀ t : ℚ, Measurable fun a => F a t) : MeasurableSet {a | Apart (F a)} := by
  simp only [Apart, setOf_forall, setOf_exists]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun t =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const (hF t)

theorem isPreconnected_exterior : IsPreconnected ((pt '' D)ᶜ) := by
  refine (IGBlueprint.Lib.N20_2.isPreconnected_exterior_diff (p := 1) norm_one).subset_closure sdiff_subset ?_
  intro x hx
  by_cases h : x = pt 1
  · have h1 : (1 : ℂ) ∈ closure (Dᶜ \ {1}) := by
      have hm : (1 : ℝ) ∈ closure (Ioi (1 : ℝ)) := by
        rw [closure_Ioi]
        exact self_mem_Ici
      have := map_mem_closure (f := fun t : ℝ => (t : ℂ)) (t := Dᶜ \ {1}) Complex.continuous_ofReal hm
        fun t (ht : 1 < t) => by
          have hn : ‖(t : ℂ)‖ = t := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_pos.trans ht)]
          refine ⟨fun hD => ?_, fun he => ?_⟩
          · rw [D, mem_ball_zero_iff, hn] at hD
            exact lt_irrefl _ (hD.trans ht)
          · rw [mem_singleton_iff] at he
            have he' : (t : ℂ) = 1 := he
            rw [he', norm_one] at hn
            exact ht.ne hn
      simpa using this
    have h2 : pt 1 ∈ closure (pt '' (Dᶜ \ {1})) :=
      image_closure_subset_closure_image OnePoint.continuous_coe ⟨1, h1, rfl⟩
    rw [h]
    refine closure_mono ?_ h2
    rintro _ ⟨z, ⟨hz, hz1⟩, rfl⟩
    refine ⟨?_, fun he => hz1 (SphereRiemann.pt_injective he)⟩
    rintro ⟨y, hy, he⟩
    exact hz (SphereRiemann.pt_injective he ▸ hy)
  · exact subset_closure ⟨hx, h⟩

/-- **One access at an inner point.** `N20_2.eq_of_radialInv_eq` with `p` inside the disk instead of on the circle. -/
theorem eq_of_inner {W : Angle} {τ : ℝ≥0} (hg : diskGenerated W τ) {K : Set ℂ} (hK : IsClosed K)
    (hU : radialDomain W τ = connectedComponentIn (D \ K) 0) {p : ℂ} (hpK : p ∈ K)
    (hp1 : ‖p‖ < 1) (hconn : IsPreconnected (K \ {p})) (hout : ∃ z ∈ K \ {p}, z ∉ D)
    {ζ₁ ζ₂ : ℂ} (h1 : ζ₁ ∈ closure D) (h2 : ζ₂ ∈ closure D) (hf1 : radialInv W τ ζ₁ = p)
    (hf2 : radialInv W τ ζ₂ = p) : ζ₁ = ζ₂ := by
  obtain ⟨hcont, hdiff, hbij, -, -, -⟩ := hg
  set f := radialInv W τ with hf
  set U := radialDomain W τ with hUdef
  have hUsub : U ⊆ D \ K := by rw [hU]; exact connectedComponentIn_subset _ _
  have hcirc : ∀ ζ ∈ closure D, f ζ = p → ζ ∈ circle := by
    intro ζ hζ hfζ
    rw [IGBlueprint.Lib.N20_2.closure_D_eq, mem_closedBall_zero_iff] at hζ
    rcases hζ.lt_or_eq with h | h
    · exfalso
      have hm := hUsub (hbij.mapsTo (show ζ ∈ D from mem_ball_zero_iff.2 h))
      rw [hfζ] at hm
      exact hm.2 hpK
    · exact mem_sphere_zero_iff_norm.2 h
  set F : Set Sph := (pt '' D)ᶜ ∪ pt '' K with hFdef
  have hFc : Fᶜ = pt '' (D \ K) := IGBlueprint.Lib.N20_2.compl_exterior_union
  have hDKo : IsOpen (D \ K) := isOpen_ball.sdiff hK
  have hFclosed : IsClosed F := by
    rw [← isOpen_compl_iff, hFc]; exact OnePoint.isOpenMap_coe _ hDKo
  have hpoleF : pole ∈ F := Or.inl fun ⟨z, _, hz⟩ => SphereRiemann.pt_ne_pole z hz
  have hUo : IsOpen U := by rw [hU]; exact hDKo.connectedComponentIn
  have hUc : IsConnected U := by
    rw [← hbij.image_eq]
    exact (isConnected_ball (by norm_num : (0 : ℝ) < 1)).image _ (hcont.mono subset_closure)
  have h0DK : (0 : ℂ) ∈ D \ K := connectedComponentIn_nonempty_iff.1 (hU ▸ hUc.nonempty)
  have hU0 : (0 : ℂ) ∈ U := by rw [hU]; exact mem_connectedComponentIn h0DK
  have hcomp : IsComp Fᶜ (pt '' U) := by
    refine ⟨pt 0, hFc ▸ ⟨0, hUsub hU0, rfl⟩, ?_⟩
    have hpole : pole ∉ connectedComponentIn Fᶜ (pt 0) := fun h =>
      connectedComponentIn_subset _ _ h hpoleF
    have hpre := SphereRiemann.preimage_pt_connectedComponentIn hpole
    have hpre' : pt ⁻¹' Fᶜ = D \ K := by
      rw [hFc]; exact SphereRiemann.pt_injective.preimage_image _
    rw [hpre', ← hU] at hpre
    rw [← hpre, image_preimage_eq_of_subset]
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe z => exact ⟨z, rfl⟩
  have hext : Extended (IGBlueprint.Lib.N76.lift f) disc (pt '' U) := by
    have hcl : ContinuousOn (IGBlueprint.Lib.N76.lift f) (closure disc) := by
      rw [IGBlueprint.Lib.N76.closure_disc, ← IGBlueprint.Lib.N20_2.closure_D_eq]
      exact IGBlueprint.Lib.N76.lift_contOn hcont
    refine ⟨⟨SphereRiemann.isRegion_disc, ⟨OnePoint.isOpenMap_coe _ hUo,
      hUc.image _ OnePoint.continuous_coe.continuousOn⟩, IGBlueprint.Lib.N20_2.bijOn_lift hbij,
      hcl.mono subset_closure, fun z hz _ => ?_⟩, hcl⟩
    rw [IGBlueprint.Lib.N76.localCoord_lift]
    have hzD : z ∈ D := by
      obtain ⟨y, hy, he⟩ := hz; rwa [← SphereRiemann.pt_injective he]
    exact hdiff.differentiableAt (isOpen_ball.mem_nhds hzD)
  have hFp : IsConnected (F \ {pt p}) := by
    have hpD : pt p ∈ pt '' D := ⟨p, mem_ball_zero_iff.2 hp1, rfl⟩
    refine ⟨⟨pole, hpoleF, fun h => SphereRiemann.pt_ne_pole p (mem_singleton_iff.1 h).symm⟩, ?_⟩
    obtain ⟨z, hzK, hzD⟩ := hout
    have heq : F \ {pt p} = (pt '' D)ᶜ ∪ pt '' (K \ {p}) := by
      rw [hFdef, union_sdiff_distrib, image_diff SphereRiemann.pt_injective, image_singleton,
        sdiff_singleton_eq_self (not_not_intro hpD)]
    rw [heq]
    refine isPreconnected_exterior.union (pt z) (fun ⟨y, hy, he⟩ => hzD ?_) ⟨z, hzK, rfl⟩
      (hconn.image _ OnePoint.continuous_coe.continuousOn)
    rwa [← SphereRiemann.pt_injective he]
  have hle := SectorSeparation.accesses_le hFclosed hcomp hext (pt p)
    (by rw [IGBlueprint.Lib.N20_2.componentsOf_eq_singleton hFp]; exact finite_singleton _)
  rw [IGBlueprint.Lib.N20_2.componentsOf_eq_singleton hFp, encard_singleton] at hle
  have hacc : ∀ ζ ∈ closure D, f ζ = p → pt ζ ∈ accesses (IGBlueprint.Lib.N76.lift f) (pt p) := fun ζ hζ hfζ =>
    ⟨⟨ζ, hcirc ζ hζ hfζ, rfl⟩, by rw [IGBlueprint.Lib.N76.lift_pt, hfζ]⟩
  exact SphereRiemann.pt_injective (encard_le_one_iff.1 hle _ _ (hacc ζ₁ h1 hf1) (hacc ζ₂ h2 hf2))

/-- At a time whose tip is inside the disk and new, only the driver point is sent to the tip. -/
theorem driver_of_tip {W : Angle} (hA : AllGen W) {u : ℝ≥0} (hu : 0 < u) (hD : ‖radialTip W u‖ < 1)
    (hnew : ∀ s < u, radialTip W u ≠ radialTip W s) {ζ : ℂ} (hζ : ζ ∈ closure D)
    (hf : radialInv W u ζ = radialTip W u) : ζ = cis (W u) := by
  have hg := hA.gen0 u
  have hK : IsClosed (radialTip W '' Icc 0 u) := (isCompact_Icc.image hA.tip0).isClosed
  have hKp : radialTip W '' Icc 0 u \ {radialTip W u} = radialTip W '' Ico 0 u := by
    ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hz⟩
      exact ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h => hz (h ▸ rfl)⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, Ico_subset_Icc_self hs, rfl⟩, fun h => hnew s hs.2 (mem_singleton_iff.1 h).symm⟩
  have h0 : radialTip W 0 = cis (W 0) := IGBlueprint.Lib.N20_2.radialTip_time_zero (hA.gen0 0)
  have h1 : cis (W u) ∈ closure D := by
    rw [IGBlueprint.Lib.N20_2.closure_D_eq, mem_closedBall_zero_iff]
    exact (IGBlueprint.Lib.N74_1Full.norm_cis' _).le
  refine eq_of_inner hg hK hg.2.2.2.2.2 ⟨u, ⟨zero_le, le_rfl⟩, rfl⟩ hD ?_ ?_ hζ h1 hf rfl
  · rw [hKp]
    exact isPreconnected_Ico.image _ hA.tip0.continuousOn
  · rw [hKp]
    refine ⟨cis (W 0), ⟨0, ⟨le_rfl, hu⟩, h0⟩, fun h => ?_⟩
    rw [D, mem_ball_zero_iff, IGBlueprint.Lib.N74_1Full.norm_cis'] at h
    exact lt_irrefl _ h

/-- A property which holds for the conditional laws holds for the output. -/
theorem ae_given {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (h : Given P F G K)
    {E : Set (X × Y)} (hE : MeasurableSet E) (he : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), (F ω, y) ∈ E) :
    ∀ᵐ ω ∂P, (F ω, G ω) ∈ E := by
  classical
  obtain ⟨hF, hG, hK, hprob, hrect⟩ := h
  set L := hK.mk K with hL
  have hLm : Measurable L := hK.measurable_mk
  have hLK : K =ᵐ[P.map F] L := hK.ae_eq_mk
  have hS : MeasurableSet {x | L x univ = 1} :=
    measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hLm) measurable_const
  let κ : Kernel X Y :=
    { toFun := fun x => if L x univ = 1 then L x else 0
      measurable' := Measurable.ite hS hLm measurable_const }
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun x => by
    show (if L x univ = 1 then L x else 0) univ ≤ 1
    split_ifs with h
    · exact h.le
    · simp⟩⟩
  have hκK : ∀ᵐ x ∂P.map F, κ x = K x := by
    filter_upwards [hLK, hprob] with x h1 h2
    show (if L x univ = 1 then L x else 0) = K x
    rw [← h1, if_pos h2.measure_univ]
  have hκF := ae_of_ae_map hF hκK
  have hmap : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ κ := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have hpre : (fun ω => (F ω, G ω)) ⁻¹' s ×ˢ t = {ω | F ω ∈ s ∧ G ω ∈ t} := rfl
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hs.prod ht), Measure.compProd_apply_prod hs ht,
      hpre, hrect s t hs ht, ← lintegral_indicator₀ (hF.nullMeasurableSet_preimage hs), ← lintegral_indicator hs,
      lintegral_map' ((κ.measurable_coe ht).indicator hs).aemeasurable hF]
    refine lintegral_congr_ae (hκF.mono fun ω hω => ?_)
    by_cases hm : F ω ∈ s <;> simp [hm, hω]
  have hm : MeasurableSet {x | ∀ᵐ y ∂κ x, (x, y) ∈ E} := by
    have e : {x | ∀ᵐ y ∂κ x, (x, y) ∈ E} = {x | κ x (Prod.mk x ⁻¹' Eᶜ) = 0} := by
      ext x
      exact ae_iff
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left hE.compl (measurableSet_singleton 0)
  have h2 : ∀ᵐ z ∂(P.map F) ⊗ₘ κ, z ∈ E := by
    rw [Measure.ae_compProd_iff (p := fun z => z ∈ E) hE, ae_map_iff hF hm]
    filter_upwards [he, hκF] with ω h1 h2
    rwa [h2]
  rw [← hmap] at h2
  exact ae_of_ae_map (hF.prodMk hG) h2

/-- After a fixed time the restarted path does not return to its launch. -/
theorem rest_no_launch {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2 * π)) (s : ℝ≥0) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∀ t > 0, (r.rest s).tip t ≠ cis ((r.rest s).W 0) := by
  let P := OneRadial q ρ μ w x
  let a := CircleWord.one w (w + x) ρ
  let R (r : Radial) := r.record a s
  let Y (r : Radial) := r.rest s
  let E : Set Radial := {v | Apart fun t => dist (IGBlueprint.Lib.N20_1T.tipM t.toNNReal v.W) (cis (v.W 0))}
  have hc : Measurable cis := by unfold cis; fun_prop
  have hE : MeasurableSet E := by
    refine measurableSet_apart (fun (v : Radial) t => dist (IGBlueprint.Lib.N20_1T.tipM t.toNNReal v.W) (cis (v.W 0)))
      fun t => ?_
    exact ((IGBlueprint.Lib.N20_1T.measurable_tipM _).comp IGBlueprint.Lib.N20_1R.measurable_W).dist
      (hc.comp ((measurable_pi_apply 0).comp IGBlueprint.Lib.N20_1R.measurable_W))
  have hEiff : ∀ v : Radial, AllGen v.W → (v ∈ E ↔ ∀ t : ℝ≥0, 0 < t → v.tip t ≠ cis (v.W 0)) := by
    intro v hv
    have e : (fun t : ℝ => dist (IGBlueprint.Lib.N20_1T.tipM t.toNNReal v.W) (cis (v.W 0)))
        = fun t : ℝ => dist (radialTip v.W t.toNNReal) (cis (v.W 0)) := by
      funext t
      rw [IGBlueprint.Lib.N20_1T.tipM_eq hv.cont (hv.gen0 _)]
    have hcont : Continuous fun t : ℝ => dist (radialTip v.W t.toNNReal) (cis (v.W 0)) :=
      (hv.tip0.comp continuous_real_toNNReal).dist continuous_const
    change (Apart fun t => dist (IGBlueprint.Lib.N20_1T.tipM t.toNNReal v.W) (cis (v.W 0))) ↔ _
    rw [e, apart_iff hcont fun _ => dist_nonneg]
    constructor
    · intro h t ht
      have := dist_pos.1 (h t (NNReal.coe_pos.2 ht))
      rwa [Real.toNNReal_coe] at this
    · intro h t ht
      exact dist_pos.2 (h _ (Real.toNNReal_pos.2 ht))
  letI : IsProbabilityMeasure P := IGBlueprint.Lib.N20_1G.prob hρ hx
  have hGood := IGBlueprint.Lib.N20_1G.good (w := w) (μ := μ) hq.1 hρ hx
  have hτ : RecordStop P Radial.past (fun _ => s) :=
    ⟨aemeasurable_const, fun t => ⟨{r | s ≤ t}, MeasurableSet.const _, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hMk := IGBlueprint.Lib.RMk.markov_given (μ := μ) (w := w) hq.1 hρ hx (fun _ => s) hτ
  have hfull : P.restrict {r | (s : ℝ≥0∞) < r.life} = P :=
    Measure.restrict_eq_self_of_ae_mem (hGood.mono fun r hr => show (s : ℝ≥0∞) < r.life by
      rw [hr.1]; exact ENNReal.coe_lt_top)
  change Given (P.restrict {r | (s : ℝ≥0∞) < r.life}) R Y (fun z => radial q μ z.2.2) at hMk
  rw [hfull] at hMk
  have hcond : ∀ᵐ r ∂P, ∀ᵐ v ∂radial q μ (R r).2.2, (R r, v) ∈ Prod.snd ⁻¹' E := by
    filter_upwards [hGood] with r hr
    have he : radial q μ (R r).2.2 = OneRadial q ρ μ (r.W s) (r.oneGap s) := by
      change radial q μ (r.atCut a s) = _
      rw [IGBlueprint.Lib.N20_1Z.atCut_one]; rfl
    rw [he]
    filter_upwards [IGBlueprint.Lib.N28_1NoLaunchReturn.ae_no_launch_return (w := r.W s) (μ := μ) hq hρ (hr.2.2.2 s),
      IGBlueprint.Lib.N28_1Fin.ae_radGood (w := r.W s) (μ := μ) hq hρ (hr.2.2.2 s)] with v h1 h2
    exact (hEiff v h2.all).2 fun t ht => h1 t ht
  have h := ae_given hMk (measurable_snd hE) hcond
  filter_upwards [h, IGBlueprint.Lib.N28_1Fin.ae_radGood (w := w) (μ := μ) hq hρ hx] with r hr hg
  exact (hEiff (r.rest s) (IGBlueprint.Lib.N28_1Fin.allGen_shift hg.all s)).1 hr

/-- The tip at a real time, read through dyadic times: measurable jointly in the time and the driver. -/
def tipAt (u : ℝ) (g : Angle) : ℂ :=
  limUnder atTop fun k : ℕ => IGBlueprint.Lib.N20_1T.tipM ((⌈u * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k) g

attribute [local irreducible] IGBlueprint.Lib.N20_1T.tipM in
theorem measurable_tipAt : Measurable fun z : ℝ × Angle => tipAt z.1 z.2 := by
  refine (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (k : ℕ) (z : ℝ × Angle) => IGBlueprint.Lib.N20_1T.tipM ((⌈z.1 * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k) z.2)
    fun k => Measurable.stronglyMeasurable ?_).measurable
  have h : Measurable fun y : Angle × ℕ => IGBlueprint.Lib.N20_1T.tipM ((y.2 : ℝ≥0) / 2 ^ k) y.1 :=
    measurable_from_prod_countable_left
      (f := fun y : Angle × ℕ => IGBlueprint.Lib.N20_1T.tipM ((y.2 : ℝ≥0) / 2 ^ k) y.1)
      fun m => IGBlueprint.Lib.N20_1T.measurable_tipM ((m : ℝ≥0) / 2 ^ k)
  exact h.comp (measurable_snd.prodMk (Nat.measurable_ceil.comp (measurable_fst.mul_const _)))

theorem tipAt_eq {g : Angle} (hg : AllGen g) {u : ℝ} (hu : 0 ≤ u) : tipAt u g = radialTip g u.toNNReal := by
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun k : ℕ => (⌈u * 2 ^ k⌉₊ : ℝ) / 2 ^ k) atTop (𝓝 u) :=
    (tendsto_nat_ceil_mul_div_atTop hu).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 : Tendsto (fun k : ℕ => (⌈u * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k) atTop (𝓝 u.toNNReal) := by
    rw [← NNReal.tendsto_coe, Real.coe_toNNReal u hu]
    exact h1.congr fun k => by push_cast; rfl
  exact ((hg.tip0.tendsto _).comp h2).congr fun k =>
    (IGBlueprint.Lib.N20_1T.tipM_eq hg.cont (hg.gen0 _)).symm

attribute [local irreducible] tipAt IGBlueprint.Lib.N20_1T.tipM in
theorem tip_once (q ρ μ w v : ℝ) (hq : flowing q) (hρ : -2 < ρ) (hx : v + 2 * π - w ∈ Icc 0 (2 * π)) :
    ∃ N : Set (ℝ × Radial), MeasurableSet N ∧
      (∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), ∀ᵐ u ∂(volume : Measure ℝ), (u, r) ∉ N) ∧
      ∀ᵐ r ∂radial q μ (CircleWord.reciprocal w v ρ), ∀ u u' : ℝ≥0, 0 < u → u < u' → ((u : ℝ), r) ∉ N →
        r.tip u' ≠ r.tip u := by
  set P := radial q μ (CircleWord.reciprocal w v ρ) with hPdef
  have hmap := IGBlueprint.Lib.N20_0.reciprocal_radial_eq_map q ρ μ w v hρ hx
  set x := v + 2 * π - w with hxdef
  let e : Radial ≃ᵐ Radial :=
    { toFun := IGBlueprint.Lib.N20_1R.Sh (-(2 * π))
      invFun := IGBlueprint.Lib.N20_1R.Sh (2 * π)
      left_inv := fun r => by
        have h := IGBlueprint.Lib.N20_1R.Sh_Sh (-(2 * π)) r
        rwa [neg_neg] at h
      right_inv := fun r => IGBlueprint.Lib.N20_1R.Sh_Sh (2 * π) r
      measurable_toFun := IGBlueprint.Lib.N20_1R.measurable_Sh _
      measurable_invFun := IGBlueprint.Lib.N20_1R.measurable_Sh _ }
  have hPe : P = (OneRadial q ρ μ w x).map e := hmap
  have : IsProbabilityMeasure (OneRadial q ρ μ w x) := IGBlueprint.Lib.N20_1G.prob hρ hx
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [hPe, Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  have hrest : ∀ s : ℝ≥0, ∀ᵐ r ∂P, AllGen r.W ∧ ∀ t > 0, (r.rest s).tip t ≠ cis ((r.rest s).W 0) := by
    intro s
    rw [hPe, e.measurableEmbedding.ae_map_iff]
    filter_upwards [IGBlueprint.Lib.N28_1Fin.ae_radGood (w := w) (μ := μ) hq hρ hx,
      rest_no_launch (w := w) (μ := μ) hq hρ hx s] with r hr h
    exact ⟨hr.all, h⟩
  let N : Set (ℝ × Radial) :=
    {z | 0 < z.1 ∧ ¬ Apart fun t => dist (tipAt (z.1 + t) z.2.W) (tipAt z.1 z.2.W)}
  have hT : ∀ c : ℝ, Measurable fun z : ℝ × Radial => tipAt (z.1 + c) z.2.W := fun c =>
    Measurable.comp (g := fun y : ℝ × Angle => tipAt y.1 y.2) measurable_tipAt
      ((measurable_fst.add_const c).prodMk (IGBlueprint.Lib.N20_1R.measurable_W.comp measurable_snd))
  have hN : MeasurableSet N := by
    refine (measurableSet_lt measurable_const measurable_fst).inter (MeasurableSet.compl ?_)
    refine measurableSet_apart (fun (z : ℝ × Radial) t => dist (tipAt (z.1 + t) z.2.W) (tipAt z.1 z.2.W))
      fun t => (hT t).dist ?_
    simpa only [add_zero] using hT 0
  -- for a good driver the set reads the returns to the tip
  have hread : ∀ r : Radial, AllGen r.W → ∀ u : ℝ, 0 < u →
      ((u, r) ∉ N ↔ ∀ t : ℝ, 0 < t → radialTip r.W (u + t).toNNReal ≠ radialTip r.W u.toNNReal) := by
    intro r hA u hu
    have hcont : Continuous fun t : ℝ => dist (radialTip r.W (u + t).toNNReal) (radialTip r.W u.toNNReal) :=
      (hA.tip0.comp (continuous_real_toNNReal.comp (continuous_const.add continuous_id))).dist continuous_const
    have hc : (Apart fun t => dist (tipAt (u + t) r.W) (tipAt u r.W)) ↔
        ∀ t : ℝ, 0 < t → 0 < dist (radialTip r.W (u + t).toNNReal) (radialTip r.W u.toNNReal) := by
      rw [← apart_iff hcont fun _ => dist_nonneg]
      refine apart_congr fun t ht => ?_
      rw [tipAt_eq hA (add_pos hu ht).le, tipAt_eq hA hu.le]
    constructor
    · intro h t ht
      refine dist_pos.1 (hc.1 ?_ t ht)
      by_contra hn
      exact h ⟨hu, hn⟩
    · rintro h ⟨-, hn⟩
      exact hn (hc.2 fun t ht => dist_pos.2 (h t ht))
  have hgap := IGBlueprint.Lib.N80Gap.ae_gap_tip q ρ μ w v hq hρ hx
  have core : ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ r ∂P, (u, r) ∉ N := by
    have hm : MeasurableSet
        {z : ℝ × Radial | 0 < z.1 → IGBlueprint.Lib.N80Gap.gapAt z.1 z.2 ∈ Ioo 0 (2 * π)} := by
      have h1 : MeasurableSet {z : ℝ × Radial | ¬ 0 < z.1} :=
        (measurableSet_lt measurable_const measurable_fst).compl
      have h2 := IGBlueprint.Lib.N80Gap.measurable_gapAt (measurableSet_Ioo (a := (0 : ℝ)) (b := 2 * π))
      convert h1.union h2 using 1
      ext z
      exact imp_iff_not_or
    have hsw : ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ r ∂P, 0 < u → IGBlueprint.Lib.N80Gap.gapAt u r ∈ Ioo 0 (2 * π) :=
      (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P)
        (p := fun u r => 0 < u → IGBlueprint.Lib.N80Gap.gapAt u r ∈ Ioo 0 (2 * π)) hm).2 (hgap.mono fun r h => h.1)
    filter_upwards [hsw] with u hu
    by_cases h0 : 0 < u
    swap
    · exact ae_of_all _ fun r h => h0 h.1
    filter_upwards [hrest u.toNNReal, hgap, hu] with r hr hg hgu
    obtain ⟨hA, hno⟩ := hr
    rw [hread r hA u h0]
    intro t ht heq
    have hs : 0 < u.toNNReal := Real.toNNReal_pos.2 h0
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.2 ht
    obtain ⟨hD, hnew⟩ := hg.2 u.toNNReal hs (by rw [Real.coe_toNNReal u h0.le]; exact hgu h0)
    rw [Real.toNNReal_add h0.le ht.le] at heq
    have hgr := hA.gen u.toNNReal t.toNNReal
    rw [radialTip_add hA.cont (hA.gen0 u.toNNReal).1 hgr.1] at heq
    have hcl : radialTip (shiftW r.W u.toNNReal) t.toNNReal ∈ closure D :=
      closure_mono (show radialDomain (shiftW r.W u.toNNReal) t.toNNReal ⊆ D from
        fun _ h => radialDomain_subset_D h) (IGBlueprint.Lib.N20_2.radialTip_mem_closure hgr)
    have hz := driver_of_tip hA hs hD hnew hcl heq
    refine hno t.toNNReal ht' ?_
    show radialTip (shiftW r.W u.toNNReal) t.toNNReal = cis (r.W (u.toNNReal + 0))
    rw [add_zero]
    exact hz
  refine ⟨N, hN, ?_, ?_⟩
  · exact (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P) (p := fun u r => (u, r) ∉ N) hN.compl).1 core
  · filter_upwards [hrest 0] with r hr u u' hu huu' hmem heq
    have h := (hread r hr.1 u (NNReal.coe_pos.2 hu)).1 hmem ((u' : ℝ) - u) (sub_pos.2 (NNReal.coe_lt_coe.2 huu'))
    rw [add_sub_cancel, Real.toNNReal_coe, Real.toNNReal_coe] at h
    exact h heq

end Radial

theorem tipOnce_holds : TipOnce := tip_once

/-- 80.1, clause F3, from `Grow`, the nesting of the lines and the reference form of the lines. -/
theorem once_of_parts (p : PairParameters) (hp : p.good) (M : OuterObservation) (gr : Grow p M)
    (nest : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ᵐ h ∂I.gaussian p, ∀ A B,
      I.lineBefore p h false A → I.lineBefore p h false B → A.Prefix B ∨ B.Prefix A)
    (coup : ∀ I : AnnularCut, I.marked → I.separated → I.outer = M → ∀ x ∈ Ioo 0 I.modulus, RefCoupling p I x) :
    Once p M :=
  once_of_tip p hp M (IGBlueprint.QLines.gaussian_prob p) gr nest coup tipOnce_holds

end IGBlueprint.QOnce

#print axioms IGBlueprint.QOnce.once_of_tip
#print axioms IGBlueprint.QOnce.tip_once
#print axioms IGBlueprint.QOnce.once_of_parts
