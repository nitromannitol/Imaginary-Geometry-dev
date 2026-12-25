import IGBlueprint.S26Reflection
import IGBlueprint.Lib.N30_2FinReflect
import IGBlueprint.Lib.N25_5Fin
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N25_6FinLate
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_1ClosedCurveMap
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.IGBWallAB
import IGBlueprint.Lib.N27_3FinPiece
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N30_1SelectedCut
import IGBlueprint.RegularStarts
import IGBlueprint.Seeds

/-!
# Arcs of a line, and odd reflection across a whole interval

A harmonic function on a half disk with zero limits on the whole diameter is odd across every smaller radius. A simple
arc of a line from an interior point is, moved to the origin, the path of a canonical ray with bank values. Across
such an arc, oddness up to the bank values of the line at a new time gives oddness up to those of that ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Topology

namespace IGBlueprint.PrintedIV.AfterArc
open IGBlueprint

theorem oddAcross_of_zero {R ρ : ℝ} (hρ : ρ ∈ Ioo 0 R) {f : ℂ → ℝ} (hf : Harmonic (halfDisk R) f)
    (h0 : ∀ x ∈ Ioo (-R) R, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0)) : oddAcross ρ f := by
  obtain ⟨hρ0, hρR⟩ := hρ
  obtain ⟨r, h1, h2⟩ := exists_between hρR
  have hr : 0 < r := hρ0.trans h1
  have hsub : halfDisk r ⊆ halfDisk R := Lib.N30_2Fin.halfDisk_mono h2.le
  have hbound : chartBound f r := by
    intro u hu
    -- extend by zero on the diameter and use compactness
    have hb : ∀ x ∈ closedBall (0 : ℂ) u ∩ {z | 0 ≤ z.im},
        ∃ C : ℝ, ∀ᶠ z in 𝓝[halfDisk u] x, |f z| ≤ C := by
      rintro x ⟨hx, hx0⟩
      have hxn : ‖x‖ ≤ u := mem_closedBall_zero_iff.1 hx
      rcases (show 0 ≤ x.im from hx0).lt_or_eq with h | h
      · have hxR : x ∈ halfDisk R :=
          Lib.N30_2Fin.mem_halfDisk.2 ⟨h, hxn.trans_lt (hu.2.trans (h2))⟩
        refine ⟨|f x| + 1, nhdsWithin_le_nhds ?_⟩
        have hc : ContinuousAt (fun z => |f z|) x := (hf x hxR).1.continuousAt.abs
        filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one |f x|))] with z hz using hz.le
      · have hxre : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [← h])
        have hxI : x.re ∈ Ioo (-R) R := by
          have h3 : |x.re| < R := (Complex.abs_re_le_norm x).trans_lt (hxn.trans_lt (hu.2.trans h2))
          exact abs_lt.1 h3
        refine ⟨1, ?_⟩
        have h4 := (h0 _ hxI).eventually (Metric.ball_mem_nhds 0 one_pos)
        rw [← hxre] at h4
        have hle : 𝓝[halfDisk u] x ≤ 𝓝[H] x := nhdsWithin_mono _ inter_subset_left
        filter_upwards [hle h4] with z hz
        simp only [mem_preimage, mem_setOf_eq, mem_ball, Real.dist_eq, sub_zero] at hz
        exact hz.le
    have hK : IsCompact (closedBall (0 : ℂ) u ∩ {z | 0 ≤ z.im}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hall : ∃ C : ℝ, ∀ z ∈ halfDisk u ∩ (closedBall (0 : ℂ) u ∩ {z | 0 ≤ z.im}), |f z| ≤ C := by
      refine hK.induction_on (p := fun s => ∃ C : ℝ, ∀ z ∈ halfDisk u ∩ s, |f z| ≤ C)
        ⟨0, fun z hz => hz.2.elim⟩ ?_ ?_ ?_
      · rintro s t hst ⟨C, hC⟩
        exact ⟨C, fun z hz => hC z ⟨hz.1, hst hz.2⟩⟩
      · rintro s t ⟨C, hC⟩ ⟨D, hD⟩
        exact ⟨max C D, fun z hz => hz.2.elim (fun h => (hC z ⟨hz.1, h⟩).trans (le_max_left _ _))
          (fun h => (hD z ⟨hz.1, h⟩).trans (le_max_right _ _))⟩
      · intro x hx
        obtain ⟨C, hC⟩ := hb x hx
        obtain ⟨V, hVo, hxV, hV⟩ := mem_nhdsWithin.1 hC
        exact ⟨V, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hxV), C, fun z hz => hV ⟨hz.2, hz.1⟩⟩
    obtain ⟨C, hC⟩ := hall
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun z hz => ?_⟩
    obtain ⟨hz1, hz2⟩ := Lib.N30_2Fin.mem_halfDisk.1 hz
    have h5 : |f z| ≤ max C 1 := (hC z ⟨hz, mem_closedBall_zero_iff.2 hz2.le, hz1.le⟩).trans (le_max_left _ _)
    have h6 : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
    nlinarith [le_max_left (0 : ℝ) (-Real.log z.im)]
  exact Lib.N25_5Fin.oddAcross_mono h1.le
    (n26_2.2 r hr f (fun z hz => hf z (hsub hz)) hbound 0 ⟨by linarith, hr⟩
      (fun x hx _ => h0 x ⟨by linarith [hx.1], hx.2.trans h2⟩)).2

/-- The canonical ray of a simple arc of a line, given that every simple arc of a line has one. -/
theorem arc_ray {k θ α β : ℝ} {U : Window} {z : ℂ} {γ : Ray} (hF : Lib.N28_2Fin.Fine (around U z) γ)
    {s r T : ℝ} (hsr : s < r) (hrT : r ≤ T) (hT : Ray.live (around U z) γ T)
    (hinj : InjOn (Passage.fromRay U z γ (.flow k α β) θ 0).pos (Icc s r))
    (hA : ∀ (a : OffRay) (s r : ℝ), s < r → ContinuousOn a.pos (Icc s r) → InjOn a.pos (Icc s r) →
      ∃ (E : PlaneRay) (T : ℝ), E.canonicalTo T ∧ E.hasBanks (Seed.flow k 0 0) T ∧
        E.prefixTo T = (a.piece s r).map (translate (-a.pos s))) :
    let A := Passage.fromRay U z γ (.flow k α β) θ 0
    ∃ (E : PlaneRay) (T' : ℝ), E.canonicalTo T' ∧ E.hasBanks (Seed.flow k 0 0) T' ∧
      E.prefixTo T' = (A.piece s r).map (translate (-A.pos s)) := by
  intro A
  have w := hF.walks
  have halive : ∀ t ∈ Icc s r, t ∈ Lib.N25_6Fin.Alive (around U z) γ := by
    intro t ht
    obtain ⟨n, hn⟩ := hT
    exact ⟨n, (ht.2.trans hrT).trans hn⟩
  have hpos : ∀ t ∈ Icc s r, A.pos t = Lib.N25_6Fin.posAt (around U z) γ t + z := by
    intro t ht
    obtain ⟨n, hn⟩ := w.level (halive t ht)
    have hne : Lib.N25_6Fin.posAt (around U z) γ t ≠ 0 := by
      rw [(w.read hn.le).2]
      exact ((hF.ord n).2.2 t hn.le).1
    show Complex.exp (deck 0 (Ray.logPath (around U z) γ t)) + z = _
    rw [Lib.N29_1.exp_deck, w.exp_logPath (halive t ht) hne]
  set a : OffRay := ⟨fun t => Ray.logPath (around U z) γ (max s (min r t))⟩ with ha
  have hclamp : ∀ t ∈ Icc s r, max s (min r t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hap : ∀ t ∈ Icc s r, a.pos t = A.pos t - z := by
    intro t ht
    have h1 : A.pos t = Complex.exp (deck 0 (Ray.logPath (around U z) γ t)) + z := rfl
    rw [h1, Lib.N29_1.exp_deck, add_sub_cancel_right]
    show Complex.exp (Ray.logPath (around U z) γ (max s (min r t))) = _
    rw [hclamp t ht]
  have hAc : ContinuousOn A.pos (Icc s r) := by
    refine ContinuousOn.congr (f := fun t => Lib.N25_6Fin.posAt (around U z) γ t + z) ?_ hpos
    exact fun t ht => ((w.continuousAt_pos (halive t ht)).add continuousAt_const).continuousWithinAt
  have hac : ContinuousOn a.pos (Icc s r) := (hAc.sub continuousOn_const).congr hap
  have hai : InjOn a.pos (Icc s r) := by
    intro x hx y hy e
    rw [hap x hx, hap y hy] at e
    exact hinj hx hy (sub_left_injective e)
  obtain ⟨E, T', h1, h2, h3⟩ := hA a s r hsr hac hai
  refine ⟨E, T', h1, h2, h3.trans ?_⟩
  have hmem : ∀ u ∈ unitInterval, s + (r - s) * u ∈ Icc s r := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hcont : ∀ f : ℝ → ℂ, ContinuousOn f (Icc s r) →
      ContinuousOn (fun u => pt (f (s + (r - s) * u))) unitInterval := fun f hf =>
    (OnePoint.continuous_coe.comp_continuousOn (hf.comp (by fun_prop) hmem) :)
  have hmap : ∀ (v : ℂ) (f : ℝ → ℂ), ContinuousOn f (Icc s r) →
      (Curve.ofFun fun u => pt (f (s + (r - s) * u))).map (translate v)
        = Curve.ofFun (translate v ∘ fun u => pt (f (s + (r - s) * u))) := fun v f hf =>
    Lib.N4_1.map_ofFun_closed isCompact_univ (Lib.N30_2Trace.continuous_translate v).continuousOn (hcont f hf)
      (mapsTo_univ _ _)
  show (Curve.ofFun fun u => pt (a.pos (s + (r - s) * u))).map (translate (-a.pos s))
    = (Curve.ofFun fun u => pt (A.pos (s + (r - s) * u))).map (translate (-A.pos s))
  rw [hmap _ _ hac, hmap _ _ hAc]
  refine Lib.N1_2.ofFun_congr fun u hu => ?_
  show pt (a.pos (s + (r - s) * u) + -a.pos s) = pt (A.pos (s + (r - s) * u) + -A.pos s)
  rw [hap _ (hmem u hu), hap s (left_mem_Icc.2 hsr.le)]
  congr 1
  ring

theorem ofReal_mem_closure_halfDisk {R y : ℝ} (hy : |y| < R) : (y : ℂ) ∈ closure (halfDisk R) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set δ : ℝ := min (ε / 2) ((R - |y|) / 2) with hδ
  have h0 : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.2 hy))
  have h1 : δ ≤ ε / 2 := min_le_left _ _
  have h2 : δ ≤ (R - |y|) / 2 := min_le_right _ _
  have hn : ‖(δ : ℂ) * Complex.I‖ = δ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine ⟨(y : ℂ) + δ * Complex.I, Lib.N30_2Fin.mem_halfDisk.2 ⟨by simpa using h0, ?_⟩, ?_⟩
  · refine (norm_add_le _ _).trans_lt ?_
    rw [hn, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn]
    linarith

/-- The boundary values of a chart of one bank, on a smaller diameter, lie at times before a rational time of the
arc. -/
theorem rat_time {G : ℂ → ℂ} {L : ℝ → ℂ} {s r R ρ : ℝ} (hsr : s < r) (hρ : ρ ∈ Ioo 0 R)
    (hL : ContinuousOn L (Icc s r)) (hLi : InjOn L (Icc s r)) (hG : ContinuousOn G (closure (halfDisk R)))
    (hGL : ∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = L t) :
    ∃ q : ℚ, s < q ∧ (q : ℝ) < r ∧ ∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s (q : ℝ), G y = L t := by
  obtain ⟨hρ0, hρR⟩ := hρ
  have hsub : Icc (-ρ) ρ ⊆ Ioo (-R) R := fun y hy => ⟨by linarith [hy.1], hy.2.trans_lt hρR⟩
  have hmem : MapsTo (fun y : ℝ => (y : ℂ)) (Icc (-ρ) ρ) (closure (halfDisk R)) := fun y hy =>
    ofReal_mem_closure_halfDisk (abs_lt.2 (hsub hy))
  have hC : IsCompact ((fun y : ℝ => G y) '' Icc (-ρ) ρ) :=
    isCompact_Icc.image_of_continuousOn (hG.comp Complex.continuous_ofReal.continuousOn hmem)
  set K : Set ℝ := Icc s r ∩ L ⁻¹' ((fun y : ℝ => G y) '' Icc (-ρ) ρ) with hK
  have hKc : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (hL.preimage_isClosed_of_isClosed isClosed_Icc hC.isClosed)
      inter_subset_left
  have hin : ∀ y ∈ Icc (-ρ) ρ, ∀ t ∈ Ioo s r, G y = L t → t ∈ K := fun y hy t ht e =>
    ⟨Ioo_subset_Icc_self ht, y, hy, e⟩
  have hKne : K.Nonempty := by
    have h0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith, hρ0.le⟩
    obtain ⟨t, ht, e⟩ := hGL 0 (hsub h0)
    exact ⟨t, hin 0 h0 t ht e⟩
  obtain ⟨m, hm, hmax⟩ := hKc.exists_isGreatest hKne
  have hmI : m ∈ Ioo s r := by
    obtain ⟨hm1, y, hy, e⟩ := hm
    obtain ⟨t, ht, e'⟩ := hGL y (hsub hy)
    have : m = t := hLi hm1 (Ioo_subset_Icc_self ht) (e.symm.trans e')
    exact this ▸ ht
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmI.2
  refine ⟨q, hmI.1.trans hq1, hq2, fun y hy => ?_⟩
  have hy' := Ioo_subset_Icc_self hy
  obtain ⟨t, ht, e⟩ := hGL y (hsub hy')
  exact ⟨t, ⟨ht.1, (hmax (hin y hy' t ht e)).trans_lt hq1⟩, e⟩

/-- The line read at a time `q` is the line itself before `q`. -/
theorem atClock_eta {V : Window} {γ : Ray} (w : Lib.N25_6Fin.Walks V γ) {q : ℝ} (hq : Ray.live V γ q) {t : ℝ}
    (ht : t ≤ q) : (Ray.atClock V γ q).η t = Lib.N25_6Fin.posAt V γ t := by
  have hN := Lib.N30_1SelectedCut.selected_level_live hq
  show (γ (sInf {n | q ≤ Ray.endTime V γ n})).η (min q t) = _
  rw [min_eq_right ht]
  exact ((w.read (ht.trans hN)).2).symm

/-- Every part of a simple arc of the line has rational times at which the tip is new. -/
theorem fresh_time {V : Window} {γ : Ray} (hF : Lib.N28_2Fin.Fine V γ) {s r : ℝ} (hr : Ray.live V γ r)
    (hinj : InjOn (Lib.N25_6Fin.posAt V γ) (Icc s r)) {m : ℝ} (hm : m ∈ Ioo s r) :
    ∃ q : ℚ, m < q ∧ (q : ℝ) < r ∧ (Ray.atClock V γ q).freshTip q := by
  have w := hF.walks
  obtain ⟨n, hn⟩ := hr
  set e := γ n with he
  have hread : ∀ t ≤ r, Lib.N25_6Fin.posAt V γ t = e.η t := fun t ht => (w.read (ht.trans hn)).2
  have hc : Continuous e.η := w.continuous_η n
  have hb : Tendsto e.η atBot (𝓝 0) := (w.geo n).1
  set mid := (m + r) / 2 with hmid
  have h1 : m < mid := by linarith [hm.2]
  have h2 : mid < r := by linarith [hm.2]
  have hnc := ((hF.ord n).1 m mid h1 (h2.le.trans hn)).1
  have hex : ∃ u ∈ Icc m mid, e.η u ∉ e.trace m := by
    by_contra hcon
    push Not at hcon
    refine hnc fun z hz => ?_
    obtain ⟨x, hx, hxz⟩ := hz
    have hcont : ContinuousOn e.η (Icc m mid) := hc.continuousOn
    have hp : e.portion m mid = Curve.ofRaw (Lib.N27_3Fin.arcRaw e.η m mid h1.le hcont) :=
      Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl
    have h5 : pt z ∈ (e.portion m mid).trace := ⟨x, hx, hxz⟩
    rw [hp, Lib.N15_3G1Cut.trace_ofRaw] at h5
    obtain ⟨y, hy⟩ := h5
    have h6 : e.η (m + (mid - m) * y) = z := OnePoint.coe_injective hy
    exact h6 ▸ hcon _ (Lib.N27_3Fin.affine_mem' h1 y)
  obtain ⟨u, hu, hut⟩ := hex
  have hum : m < u := by
    refine hu.1.lt_of_ne fun h => hut ?_
    rw [← h]
    exact Or.inr ⟨m, mem_Iic.2 le_rfl, rfl⟩
  have hopen : IsOpen (e.η ⁻¹' (e.trace m)ᶜ ∩ Ioo m r) :=
    ((Lib.N25_1Fin.isCompact_trace' hc hb m).isClosed.isOpen_compl.preimage hc).inter isOpen_Ioo
  obtain ⟨_, ⟨hq1, hq2⟩, q, rfl⟩ := Rat.denseRange_cast.inter_open_nonempty _ hopen
    ⟨u, hut, hum, hu.2.trans_lt h2⟩
  have hlive : Ray.live V γ q := ⟨n, hq2.2.le.trans hn⟩
  have hη : ∀ t ≤ (q : ℝ), (Ray.atClock V γ q).η t = e.η t := fun t ht => by
    rw [atClock_eta w hlive ht, hread t (ht.trans hq2.2.le)]
  refine ⟨q, hq2.1, hq2.2, ?_, ?_⟩
  · rw [hη q le_rfl]
    exact fun h => hq1 (Or.inl h)
  · rintro ⟨t, ht, htq⟩
    rw [hη q le_rfl, hη t (le_of_lt ht)] at htq
    rcases le_or_gt t m with h | h
    · exact hq1 (Or.inr ⟨t, h, htq⟩)
    · have htr : t ∈ Icc s r := ⟨(hm.1.trans h).le, le_of_lt (lt_trans ht hq2.2)⟩
      have hqr : (q : ℝ) ∈ Icc s r := ⟨(hm.1.trans hq2.1).le, hq2.2.le⟩
      rw [← hread t htr.2, ← hread q hqr.2] at htq
      exact (ne_of_lt ht) (hinj htr hqr htq)

/-- **The two odd parts.** A function which is odd across the chart up to the bank values of the line at a new
time, and whose bank values differ from those wanted by a function with zero limits, is odd up to the wanted ones. -/
theorem bank_odd {V : Window} {γ : Ray} (hF : Lib.N28_2Fin.Fine V γ) {s r R : ℝ} (hsr : s < r)
    (hr : Ray.live V γ r) (hinj : InjOn (Lib.N25_6Fin.posAt V γ) (Icc s r))
    (hne : ∀ t ∈ Icc s r, Lib.N25_6Fin.posAt V γ t ≠ 0) {z : ℂ} {f G : ℂ → ℂ} (hR : 0 < R)
    (f1 : ContinuousOn f (closure (halfDisk R))) (f2 : InjOn f (closure (halfDisk R)))
    (f3 : DifferentiableOn ℂ f (halfDisk R)) {S : Set ℂ} (f4 : MapsTo f (halfDisk R) S)
    (g1 : ContinuousOn G (closure (halfDisk R))) (g2 : ∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z)
    (g3 : ∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = Ray.logPath V γ t)
    (H F : ℂ → ℝ) (Φ : ℚ → ℂ → ℝ)
    (hB : ∀ q : ℚ, (q : ℝ) ≤ r → Ray.live V γ q → (Ray.atClock V γ q).freshTip q →
      ∀ (f' : ℂ → ℂ) (R' : ℝ), 0 < R' → ContinuousOn f' (closure (halfDisk R')) → InjOn f' (closure (halfDisk R')) →
        DifferentiableOn ℂ f' (halfDisk R') → MapsTo f' (halfDisk R') S →
        (∀ y ∈ Ioo (-R') R', f' y - z ∈ (Ray.atClock V γ q).trace q) →
        ∀ u ∈ Ioo 0 R', oddAcross u (fun w => H (f' w) - Φ q (f' w)))
    (hΦ : ∀ q : ℚ, s < q → (q : ℝ) < r → (Ray.atClock V γ q).freshTip q → ∀ ρ ∈ Ioo 0 R,
      (∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s (q : ℝ), G y = Ray.logPath V γ t) →
      Harmonic (halfDisk ρ) (fun w => Φ q (f w) - F w) ∧
        ∀ x ∈ Ioo (-ρ) ρ, Tendsto (fun w => Φ q (f w) - F w) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0)) :
    ∀ ρ ∈ Ioo 0 R, oddAcross ρ (fun w => H (f w) - F w) := by
  intro ρ hρ
  have w := hF.walks
  have halive : ∀ t ∈ Icc s r, t ∈ Lib.N25_6Fin.Alive V γ := by
    intro t ht
    obtain ⟨n, hn⟩ := hr
    exact ⟨n, ht.2.trans hn⟩
  have hexp : ∀ t ∈ Icc s r, Complex.exp (Ray.logPath V γ t) = Lib.N25_6Fin.posAt V γ t := fun t ht =>
    w.exp_logPath (halive t ht) (hne t ht)
  have hLc : ContinuousOn (Ray.logPath V γ) (Icc s r) := fun t ht =>
    (w.continuousAt_logPath (halive t ht) (hne t ht)).continuousWithinAt
  have hLi : InjOn (Ray.logPath V γ) (Icc s r) := by
    intro a ha b hb e
    refine hinj ha hb ?_
    rw [← hexp a ha, ← hexp b hb, e]
  obtain ⟨ρ1, h1, h2⟩ := exists_between hρ.2
  have hρ1 : ρ1 ∈ Ioo 0 R := ⟨hρ.1.trans h1, h2⟩
  obtain ⟨m, hm1, hm2, hm3⟩ := rat_time hsr hρ1 hLc hLi g1 g3
  obtain ⟨q, hq1, hq2, hfr⟩ := fresh_time hF hr hinj (m := (m : ℝ)) ⟨hm1, hm2⟩
  have hsq : s < (q : ℝ) := hm1.trans hq1
  have hlive : Ray.live V γ q := by
    obtain ⟨n, hn⟩ := hr
    exact ⟨n, hq2.le.trans hn⟩
  have hG : ∀ y ∈ Ioo (-ρ1) ρ1, ∃ t ∈ Ioo s (q : ℝ), G y = Ray.logPath V γ t := by
    intro y hy
    obtain ⟨t, ht, e⟩ := hm3 y hy
    exact ⟨t, ⟨ht.1, ht.2.trans hq1⟩, e⟩
  have hsub : halfDisk ρ1 ⊆ halfDisk R := Lib.N30_2Fin.halfDisk_mono h2.le
  have htr : ∀ y ∈ Ioo (-ρ1) ρ1, f y - z ∈ (Ray.atClock V γ q).trace q := by
    intro y hy
    obtain ⟨t, ht, e⟩ := hG y hy
    have hyR : |y| < R := (abs_lt.2 hy).trans h2
    have htI : t ∈ Icc s r := ⟨ht.1.le, (ht.2.trans hq2).le⟩
    rw [← g2 y (ofReal_mem_closure_halfDisk hyR), e, hexp t htI]
    exact Or.inr ⟨t, mem_Iic.2 ht.2.le, atClock_eta w hlive ht.2.le⟩
  have k1 := hB q hq2.le hlive hfr f ρ1 hρ1.1 (f1.mono (closure_mono hsub)) (f2.mono (closure_mono hsub))
    (f3.mono hsub) (f4.mono_left hsub) htr ρ ⟨hρ.1, h1⟩
  obtain ⟨k2, k3⟩ := hΦ q hsq hq2 hfr ρ1 hρ1 hG
  have k4 := oddAcross_of_zero ⟨hρ.1, h1⟩ k2 k3
  refine Lib.N30_2Fin.oddAcross_congr (fun v _ => ?_) (PrintedIV.WallAB.oddAcross_add k1 k4)
  ring

end IGBlueprint.PrintedIV.AfterArc
