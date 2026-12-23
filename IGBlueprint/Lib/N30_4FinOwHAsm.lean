import IGBlueprint.Lib.N30_4FinOwHRead
import IGBlueprint.Lib.N30_4FinCurTop

/-!
# Node 30.4: `OwnReads` from its steps

`push_split`: a field in a conformal chart, tested against one test, is the residual in the chart and the integral of its mean.
`ownReads_of`: `RandBank` and `OwnMean` give `OwnReads`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint N22_1Fin N25_1Fin N30_2Fin N30_4FinSMe

theorem points_hCap (r : ℝ) : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r

theorem HD.cont {A : Set ℂ} {g : ℂ → ℝ} (hg : Harmonic A g) : ContinuousOn g A :=
  fun v hv => (hg v hv).1.continuousAt.continuousWithinAt

/-- **A field in a chart, split at its mean.** -/
theorem push_split {U V A : Window} (hAU : A ≤ U) {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points A)) {g : ℂ → ℝ} (hg : ContinuousOn g (points V))
    {h M : Fld U} (hM : HarmonicDist M (points A)) (φ : Test V) :
    pullAdd V f g h φ = pullAdd V f (fun _ => 0) (h - M) φ + ∫ w, (hvalue M (f w) + g w) * φ w := by
  have hAU' : points A ⊆ points U := fun w hw => hAU hw
  have hmU : MapsTo f (points V) (points U) := fun w hw => hAU' (hm hw)
  obtain ⟨ψ, hψ, hψs⟩ := N21_2Fin.exists_push hd hi hmU φ
  have hφV : tsupport (φ : ℂ → ℝ) ⊆ points V := φ.tsupport_subset
  have hval := HD.value A.isOpen hAU hM
  have hψA : tsupport (ψ : ℂ → ℝ) ⊆ points A := hψs.trans fun _ ⟨w, hw, e⟩ => e ▸ hm (hφV hw)
  have h1 : M ψ = ∫ w, hvalue M (f w) * φ w := by
    rw [hval.2 ψ hψA]
    exact hψ.integral hd hi hmU _
  have i1 : Integrable fun w => hvalue M (f w) * φ w := by
    refine N27_1Fin.integrable_harm (A := points V) (g := fun w => hvalue M (f w)) ?_ φ hφV
    exact (HD.cont hval.1).comp hd.continuousOn hm
  have i2 := N27_1Fin.integrable_harm hg φ hφV
  rw [hψ.apply hd hi hmU hg, hψ.apply hd hi hmU continuousOn_const]
  simp only [add_mul, zero_mul, integral_zero, add_zero]
  rw [integral_add i1 i2, ← h1]
  show h ψ + _ = (h ψ - M ψ) + _
  ring

/-- The bump of an anchoring interval. -/
theorem bump_unmarked {R x : ℝ}
    (hO : ∃ o : Opening, o.valid ∧ o.R = R ∧ o.interval = N29_2.unmarkedAnchorInterval R x) :
    smoothReal (bumpIn (N29_2.unmarkedAnchorInterval R x)) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 2 * R ∧ tsupport (bumpIn (N29_2.unmarkedAnchorInterval R x)) ⊆ Ioo (-ρ) ρ := by
  obtain ⟨o, hv, rfl, hI⟩ := hO
  obtain ⟨-, -, h1, h2, h3, -, -⟩ := BankTest.bump_spec hv
  rw [← hI]
  refine ⟨h1, ?_⟩
  have hR := hv.2.1
  have hK : IsCompact ((fun y : ℝ => |y|) '' tsupport (bumpIn o.interval)) := IsCompact.image h2 continuous_abs
  have hlt : ∀ a ∈ (fun y : ℝ => |y|) '' tsupport (bumpIn o.interval), a < 2 * o.R := by
    rintro _ ⟨y, hy, rfl⟩
    exact (N29_1.anchor_interval_sign hv (h3 hy)).1.2
  obtain ⟨M, hM0, hM, hMb⟩ : ∃ M, 0 ≤ M ∧ M < 2 * o.R ∧ ∀ y ∈ tsupport (bumpIn o.interval), |y| ≤ M := by
    rcases (tsupport (bumpIn o.interval)).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, by linarith, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
    · have h4 := hK.sSup_mem (hne.image _)
      obtain ⟨y₀, hy₀, e⟩ := id h4
      exact ⟨_, e ▸ abs_nonneg y₀, hlt _ h4, fun y hy => le_csSup hK.bddAbove (mem_image_of_mem _ hy)⟩
  refine ⟨(M + 2 * o.R) / 2, by linarith, by linarith, fun y hy => abs_lt.1 ?_⟩
  linarith [hMb y hy]

theorem bankChart_congr {A : Set ℂ} {r : ℝ} {f g : ℂ → ℂ} (h : EqOn g f (halfDisk r)) (hf : bankChart A r f) :
    bankChart A r g := by
  refine ⟨hf.1, hf.2.1.congr h, hf.2.2.1.congr h.symm, hf.2.2.2.1.congr h.symm, fun x hx L hL hLc => ?_⟩
  filter_upwards [hf.2.2.2.2 x hx L hL hLc, self_mem_nhdsWithin] with w h1 h2
  rwa [h h2]

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}

theorem offPast_points {U : Window} {z : ℂ} {e : PlaneRay} {s : ℝ} (hg : e.geometricTo s) :
    points (offPast U z e s) = points U \ (· + z) '' e.trace s := by
  have h1 : IsClosed ((· + z) '' e.trace s) :=
    (Homeomorph.addRight z).isClosedMap _ (N24_3Fin.hull_trace hg le_rfl).comp.isClosed
  exact N30_4FinCur.points_win (U.isOpen.sdiff h1)

theorem offPast_le {U : Window} {z : ℂ} {e : PlaneRay} {s : ℝ} : offPast U z e s ≤ U :=
  (interior_subset.trans sdiff_subset : interior (points U \ (· + z) '' e.trace s) ⊆ points U)

/-- Reading in terms of the parts of the chart. -/
theorem reads_past {a b : PlaneRay} {s : ℝ} (h : SamePast a b s) (p : Seed) (R : ℝ) {U : Window} (z : ℂ) (θ : ℝ) (k : Fld U)
    (hr : (a.tipChart p s R).reads p.q (a.capField p s R z θ k)) : (b.tipChart p s R).reads p.q (b.capField p s R z θ k) := by
  have e1 := tipChart_past h le_rfl p R
  have e2 := capMap_past h le_rfl p R
  have e3 : a.chartTerm p s = b.chartTerm p s := by
    funext w; unfold PlaneRay.chartTerm; rw [h.jCoord le_rfl, h.extLog le_rfl, h.extLog le_rfl]
  have e4 : a.capField p s R z θ k = b.capField p s R z θ k := by
    unfold PlaneRay.capField
    rw [e1, e2, e3]
  have h1 : Tendsto (fun n => a.capField p s R z θ k (bankTest (hCap (2 * R)) (bumpIn (a.tipChart p s R).interval) n)) atTop
    (𝓝 ((a.tipChart p s R).word.heights p.q (a.tipChart p s R).x)) := hr
  rw [e4, e1] at h1
  exact h1

/-- The conclusion at one sample, for the level `k`. -/
theorem reads_level (hA : RandBank) (hB : OwnMean d) (hp : d.p.good) (hs : d.samples P h γ) (i : Fin n) {T : Ω → ℝ}
    (hT : OwnStop d P γ i T) (k : ℕ) : ∀ᵐ x ∂P, T x ≤ Ray.endTime (around d.b.U (d.z i)) (γ x i) k → ∀ j : ℕ,
      let e := γ x i k
      let R := (1/2 : ℝ)^j
      let o := e.tipChart d.p (T x) R
      o.valid → o.unforced →
      (∀ w ∈ halfDisk (2*R), e.capMap d.p (T x) R w + d.z i ∈ points d.b.U ∧ e.capMap d.p (T x) R w ∉ e.trace (T x)) →
      o.reads d.p.q (e.capField d.p (T x) R (d.z i) (d.θ i) (h x)) := by
  have hprob : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨X, _, F, rd, M, hF, hrd, hM, hgood, hread, hadm, hG, hmean⟩ := hB P h γ hs i T hT k
  set z := d.z i with hz
  set s : Ω → ℝ := fun x => min (T x) (Ray.endTime (around d.b.U z) (γ x i) k) with hsd
  set A : Ω → Window := fun x => offPast d.b.U z (γ x i k) (s x) with hAd
  have hU : d.b.U = ⊤ ∨ LQGMetric.ZBAdmissible d.b.U := by
    rcases bg_cases hs.2.2.2.1 with ⟨-, U, m, h3, h4, -⟩ | ⟨hU, -⟩
    · right; rw [h3]; exact h4.2
    · left; exact hU
  have hD : AEMeasurable (fun x => h x - M x) P := by
    have hh : AEMeasurable h P := hs.2.2.2.2.2.1.1
    exact (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp_aemeasurable (hh.prodMk hM)
  -- the residual at the bank, for one radius and one anchor
  have key : ∀ (j : ℕ) (x₀ : ℝ), ∀ᵐ x ∂P, 8 * (1/2 : ℝ)^j < 1 →
      (∃ o : Opening, o.valid ∧ o.R = (1/2 : ℝ)^j ∧ o.interval = N29_2.unmarkedAnchorInterval ((1/2 : ℝ)^j) x₀) →
      bankChart (points (A x)) (2 * (1/2 : ℝ)^j) (fun w => (γ x i k).capMap d.p (s x) ((1/2 : ℝ)^j) w + z) →
      Tendsto (fun n => pullAdd (hCap (2 * (1/2 : ℝ)^j)) (fun w => (γ x i k).capMap d.p (s x) ((1/2 : ℝ)^j) w + z) (fun _ => 0)
        (h x - M x) (bankTest (hCap (2 * (1/2 : ℝ)^j)) (bumpIn (N29_2.unmarkedAnchorInterval ((1/2 : ℝ)^j) x₀)) n)) atTop (𝓝 0) := by
    intro j x₀
    set R := (1/2 : ℝ)^j with hRd
    have hR : 0 < R := by positivity
    by_cases hR' : 8 * R < 1
    swap
    · exact ae_of_all _ fun x h => absurd h hR'
    by_cases hO : ∃ o : Opening, o.valid ∧ o.R = R ∧ o.interval = N29_2.unmarkedAnchorInterval R x₀
    swap
    · exact ae_of_all _ fun x _ h => absurd h hO
    obtain ⟨hψ, ρ, hρ, hρR, hψs⟩ := bump_unmarked hO
    obtain ⟨f, hf, hfe⟩ := tipRead d.p R hR hR'
    have hch : Charts (P.map F) (hCap (2 * R)) fun y w => f (rd y) w + z := by
      refine ⟨fun w hw => ?_, ?_⟩
      · rw [points_hCap] at hw
        exact ((hf w hw).comp hrd).add_const z
      · filter_upwards [hgood] with y hy
        obtain ⟨h1, h2, -⟩ := capMap_conf (p := d.p) hy.2 hR hR'
        have he : EqOn (fun w => f (rd y) w + z) (fun w => (rd y).2.capMap d.p (rd y).1 R w + z) (halfDisk (2 * R)) :=
          fun w hw => congrArg (· + z) (hfe _ hy.1 hy.2 w hw)
        rw [points_hCap]
        exact ⟨(h1.add_const z).congr he, InjOn.congr (fun a ha b hb hab => h2 ha hb (add_right_cancel hab)) he.symm⟩
    have h1 := hA P d.b.U F (fun x => h x - M x) A hU hF hD (hadm.mono fun x hx => ⟨offPast_le, hx.1, hx.2.1⟩) hG _ _ hch _ ρ hψ hρ hρR hψs
    filter_upwards [h1, hread, hadm] with x h2 h3' h4 _ _ h5
    obtain ⟨N, h3⟩ := h3'
    have he : EqOn (fun w => f (rd (F x)) w + z) (fun w => (γ x i k).capMap d.p (s x) R w + z) (halfDisk (2 * R)) := by
      intro w hw
      have hsp : SamePast (γ x i k) ((γ x i k).absolute (s x)) (s x) := SamePast.absolute _ _
      have hg' : (((γ x i k).absolute (s x)).addIndex N).geometricTo (s x) :=
        N26_1Fin.geometricTo_addIndex _ _ (hsp.geometricTo h4.2.2.1)
      have hG' : ((γ x i k).absolute (s x)).addIndex N ∈ Good := N26_1Fin.good_addIndex (good_absolute h4.2.2.2 _) _
      show f (rd (F x)) w + z = _
      rw [h3, hfe (s x, ((γ x i k).absolute (s x)).addIndex N) hG' hg' w hw]
      show (((γ x i k).absolute (s x)).addIndex N).capMap d.p (s x) R w + z = _
      rw [capMap_addIndex, capMap_past hsp.symm le_rfl]
    refine (h2 (bankChart_congr he h5)).congr fun n => ?_
    rw [N21_2Fin.pullAdd_congr_window (h x - M x) (V := hCap (2 * R)) (by rw [points_hCap]; exact he) fun _ _ => rfl]
  have key' := ae_all_iff.2 fun j => (key j (-7 * (1/2 : ℝ)^j / 4)).and (key j (7 * (1/2 : ℝ)^j / 4))
  filter_upwards [key', hadm, hmean] with x h1 h2 h3 hle j e R o hv hu hoff
  have hs1 : s x = T x := min_eq_left hle
  rw [hs1] at h1 h2 h3
  have hR : 0 < R := hv.2.1
  have hR' : 8 * R < 1 := by
    have h : 8 * R < (tz e (T x)).im := hv.2.2.1
    rwa [tz_im] at h
  have hg : e.geometricTo (T x) := h2.2.2.1
  have hApt : points (A x) = points d.b.U \ (· + z) '' e.trace (T x) := by
    show points (offPast _ _ _ (s x)) = _
    rw [hs1]; exact offPast_points hg
  obtain ⟨c1, c2, c3⟩ := capMap_conf (p := d.p) hg hR hR'
  set f : ℂ → ℂ := fun w => e.capMap d.p (T x) R w + z with hf
  have hd : DifferentiableOn ℂ f (halfDisk (2 * R)) := c1.add_const z
  have hi : InjOn f (halfDisk (2 * R)) := fun a ha b hb hab => c2 ha hb (add_right_cancel hab)
  have hm : MapsTo f (halfDisk (2 * R)) (points (A x)) := fun w hw => by
    rw [hApt]
    refine ⟨(hoff w hw).1, fun ⟨v, hv, hvw⟩ => (hoff w hw).2 ?_⟩
    rwa [← add_right_cancel hvw]
  have hbk : ∀ y ∈ Ioo (-(2 * R)) (2 * R), ∃ v, v - z ∈ e.trace (T x) ∧ Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 v) := fun y hy => by
    obtain ⟨v, hv, hlim⟩ := capMap_bank (p := d.p) hg hR hR' hy
    exact ⟨v + z, by rwa [add_sub_cancel_right], hlim.add_const z⟩
  have hbank : bankChart (points (A x)) (2 * R) f := by
    refine ⟨by positivity, hd, hi, hm, fun y hy L hL hLc => ?_⟩
    obtain ⟨v, hv, hlim⟩ := hbk y hy
    refine (hlim.mono_left (nhdsWithin_mono _ inter_subset_left)).eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => ?_)
    have := hL h
    rw [hApt] at this
    exact this.2 ⟨_, hv, sub_add_cancel _ _⟩
  have hI : o.interval = N29_2.unmarkedAnchorInterval R (tx e d.p (T x) R) := tip_interval hv hu
  -- the residual
  have hres : Tendsto (fun n => pullAdd (hCap (2 * R)) f (fun _ => 0) (h x - M x)
      (bankTest (hCap (2 * R)) (bumpIn o.interval) n)) atTop (𝓝 0) := by
    have hO : ∀ x₀, tx e d.p (T x) R = x₀ → ∃ o : Opening, o.valid ∧ o.R = R ∧ o.interval = N29_2.unmarkedAnchorInterval R x₀ :=
      fun x₀ hx₀ => ⟨o, hv, rfl, hx₀ ▸ hI⟩
    rcases tx_cases e d.p (T x) R with hx | hx
    · rw [hI, hx]; exact (h1 j).1 hR' (hO _ hx) hbank
    · rw [hI, hx]; exact (h1 j).2 hR' (hO _ hx) hbank
  -- the mean
  obtain ⟨m1, m2, m3⟩ := h3
  have hVp : points (hCap (2 * R)) = halfDisk (2 * R) := N25_5Fin.coe_hCap _
  set g : ℂ → ℝ := fun w => d.θ i * d.p.σ + o.correction d.p.q d.p.b w - e.chartTerm d.p (T x) (e.capMap d.p (T x) R w) with hgd
  have hsub : halfDisk (2 * R) ⊆ ball (0 : ℂ) (3 * R) := fun w hw => ball_subset_ball (by linarith) hw.2
  have hcor : ContinuousOn (o.correction d.p.q d.p.b) (halfDisk (2 * R)) :=
    (PlaneTurn.continuousOn_correction (-e.U (T x)) (-e.V (T x)) d.p.ρ (tz e (T x)) R (tx e d.p (T x) R) hR
      (by rw [tz_im]; exact hR') d.p.q d.p.b).mono hsub
  have hct : ContinuousOn (fun w => e.chartTerm d.p (T x) (e.capMap d.p (T x) R w)) (halfDisk (2 * R)) :=
    (N21_2Fin.continuousOn_chartTerm (N24_3Fin.ray_spec hg le_rfl) d.p).comp c1.continuousOn c3
  have hgc : ContinuousOn g (halfDisk (2 * R)) := (continuousOn_const.add hcor).sub hct
  have hAU : A x ≤ d.b.U := offPast_le
  have hval := HD.value (A x).isOpen hAU m1
  have hmc : ContinuousOn (fun w => e.mean d.p (T x) (e.capMap d.p (T x) R w)) (halfDisk (2 * R)) := by
    exact (HD.cont m2.1).comp c1.continuousOn fun w hw => (hoff w hw).2
  have hhc : ContinuousOn (fun w => hvalue (M x) (f w)) (halfDisk (2 * R)) :=
    (HD.cont hval.1).comp hd.continuousOn hm
  set u₁ : ℂ → ℝ := fun w => hvalue (M x) (f w) - (e.mean d.p (T x) (f w - z) - d.θ i * d.p.σ) with hu₁
  have hu₁' : u₁ = fun w => hvalue (M x) (f w) - (e.mean d.p (T x) (e.capMap d.p (T x) R w) - d.θ i * d.p.σ) := by
    funext w; simp only [hu₁, hf, add_sub_cancel_right]
  set u₂ : ℂ → ℝ := fun w => e.mean d.p (T x) (e.capMap d.p (T x) R w) +
    (o.correction d.p.q d.p.b w - e.chartTerm d.p (T x) (e.capMap d.p (T x) R w)) - o.word.heights d.p.q o.x with hu₂
  have l1 : Tendsto (fun n => ∫ w, u₁ w * bankTest (hCap (2 * R)) (bumpIn o.interval) n w) atTop (𝓝 0) := by
    refine N29_1.bank_integral_tendsto_zero hv fun y hy => ?_
    have h4 := (BankTest.bump_spec hv).2.2.2.2.1 hy
    refine m3 f (2 * R) (by positivity) hd hi hm hbk y (abs_lt.1 ?_)
    exact (N29_1.anchor_interval_sign hv h4).1.2
  have l2 := tipMean d.p hp e (T x) R hg hv hu
  have l3 := BankTest.eventually_mass_bankTest hv
  show Tendsto (fun n => pullAdd (hCap (2 * R)) f g (h x) (bankTest (hCap (2 * R)) (bumpIn o.interval) n)) atTop _
  have l4 := ((hres.add l1).add l2).add_const (o.word.heights d.p.q o.x)
  simp only [add_zero, zero_add] at l4
  refine l4.congr' ?_
  filter_upwards [l3] with n hn
  set φ := bankTest (hCap (2 * R)) (bumpIn o.interval) n with hφ
  have hφV : tsupport (φ : ℂ → ℝ) ⊆ halfDisk (2 * R) := by
    have := φ.tsupport_subset
    rwa [N25_5Fin.coe_hCap] at this
  rw [push_split (h := h x) (g := g) hAU (by rw [hVp]; exact hd) (by rw [hVp]; exact hi) (by rw [hVp]; exact hm) (by rw [hVp]; exact hgc) m1 φ]
  have i1 : Integrable fun w => u₁ w * φ w := N27_1Fin.integrable_harm
    (by rw [hu₁']; exact hhc.sub (hmc.sub continuousOn_const)) φ hφV
  have i2 : Integrable fun w => u₂ w * φ w := N27_1Fin.integrable_harm
    ((hmc.add (hcor.sub hct)).sub continuousOn_const) φ hφV
  have i3 : Integrable fun w => o.word.heights d.p.q o.x * φ w :=
    N27_1Fin.integrable_harm (A := halfDisk (2 * R)) continuousOn_const φ hφV
  have e1 : ∫ w, o.word.heights d.p.q o.x * φ w = o.word.heights d.p.q o.x := by
    rw [integral_const_mul]
    have : ∫ w, φ w = 1 := hn
    rw [this, mul_one]
  have e2 : (fun w => (hvalue (M x) (f w) + g w) * φ w) = fun w => u₁ w * φ w + u₂ w * φ w + o.word.heights d.p.q o.x * φ w := by
    rw [hu₁']; funext w; simp only [hu₂, hgd]; ring
  have e3 : ∫ w, u₁ w * φ w + u₂ w * φ w + o.word.heights d.p.q o.x * φ w =
      (∫ w, u₁ w * φ w + u₂ w * φ w) + ∫ w, o.word.heights d.p.q o.x * φ w := integral_add (i1.add i2) i3
  have e4 : ∫ w, u₁ w * φ w + u₂ w * φ w = (∫ w, u₁ w * φ w) + ∫ w, u₂ w * φ w := integral_add i1 i2
  rw [e2, e3, e4, e1]
  show _ + _ + (∫ w, u₂ w * φ w) + _ = _
  ring

/-- **`OwnReads` from its two random steps.** -/
theorem ownReads_of (hA : RandBank) (hB : OwnMean d) : OwnReads d := by
  intro _ Ω _ P h γ hs i T hT
  have hp : d.p.good := hs.1
  filter_upwards [ae_all_iff.2 (reads_level hA hB hp hs i hT), N30_4FinCur.ae_rays' hs] with x h1 h2 hl j
  obtain ⟨k, hk⟩ := id hl
  have hat : Ray.atClock (around d.b.U (d.z i)) (γ x i) (T x) = (γ x i k).absolute (T x) := N30_4FinCur.clock_eq (h2 i) hk
  intro e R o hv hu hoff
  have hsp : SamePast (γ x i k) e (T x) := by
    show SamePast _ (Ray.atClock (around d.b.U (d.z i)) (γ x i) (T x)) _
    rw [hat]; exact SamePast.absolute _ _
  have e1 := tipChart_past hsp le_rfl d.p R
  have e2 := capMap_past hsp le_rfl d.p R
  exact reads_past hsp d.p R (d.z i) (d.θ i) (h x)
    (h1 k hk j (e1 ▸ hv) (e1 ▸ hu) (by rw [e2, hsp.trace le_rfl]; exact hoff))

end IGBlueprint.Lib.N30_4Fin
