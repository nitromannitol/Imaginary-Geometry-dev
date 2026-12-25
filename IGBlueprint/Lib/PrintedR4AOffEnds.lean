import IGBlueprint.Lib.PrintedR4ACross

/-!
# Where one line from an interior point ends

The reduction of the statement on the end of the line to its analytic part: the line has a limit on
the Riemann sphere. Given a limit, the line cannot converge to a point of the domain other than the
singular point, since it goes on from every such point. So the limit is the singular point, a point
of the real line, or infinity.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.R4A

/-- **The end of the line, given a limit on the sphere.** -/
theorem off_line_ends_of_converges (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (hu : Complex.exp u ∈ points (around hWin z))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (hconv : ∀ᵐ g ∂(Background.proper (around hWin z)
        (fun w => mirrorMean b α β z (w + z))).law,
      ∃ l : OnePoint ℂ, Tendsto (fun t => ((offGraph (.proper (around hWin z)
        (fun w => mirrorMean b α β z (w + z))) (.flow k α β) u (θ * chi k) g).pos t :
          OnePoint ℂ)) atTop (𝓝 l)) :
    let p := Seed.flow k α β
    let V := around hWin z
    let moved : Background := .proper V (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ ω ∂P,
      let a := offGraph moved p u (θ * chi k) (moveField V z 0 (h ω))
      Tendsto a.pos (𝓝[>] 0) (𝓝 (Complex.exp u)) ∧
      (Tendsto a.pos atTop (𝓝 0) ∨
        (∃ y : ℝ, Tendsto (fun t => a.pos t + z) atTop (𝓝 (y : ℂ))) ∨
        Tendsto (fun t => ‖a.pos t‖) atTop atTop) := by
  intro p V moved
  set m := mirrorMean b α β z with hmdef
  have hm : Harmonic (points hWin) m := harmonic_mirrorMean hb α β hz
  have hz' : z ∈ points hWin := hz
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz'⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz' 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits p := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have hmaps : MapsTo (fun w : ℂ => w + z) (points V) (points hWin) := fun w hw =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 hw
  have h0 : (0 : ℂ) ∈ points V :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz')
  have hmeas : Measurable (moveField (U := hWin) V z 0) :=
    IGBlueprint.Lib.N25_1.measurable_moveField z 0 hmaps
  have hlaw' : HasLawOn P (fun x => moveField V z 0 (h x)) moved.law := by
    refine ⟨hmeas.comp_aemeasurable hlaw.1, ?_⟩
    have h1 : moved.law = gffLaw V (fun w => m (w + z)) := by
      unfold Background.law
      exact ite_eq_right hU.2.2.2.1
    have h2 : P.map (fun x => moveField V z 0 (h x))
        = (P.map h).map (moveField (U := hWin) V z 0) :=
      (AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hlaw.1).symm
    have h3 := IGBlueprint.Lib.N28_2Fin.moveField_law (U := hWin) (z := z) (c := 0)
      (m := m) IGBlueprint.Lib.N6_4Fin.greenian_hWin
      (fun x hx => (hm x hx).1.continuousAt.continuousWithinAt)
    refine (h2.trans ?_).trans h1.symm
    rw [hlaw.2]
    refine h3.trans ?_
    congr 1
    funext w
    exact add_zero _
  have hp : p.good := (n28_3 k α β hk hα).1
  have hgraph := (n29_12 moved p u (θ * chi k) hp hk.2 hfit h0 hu).1
  have hall := hgraph.2.and hconv
  rw [← hlaw'.2] at hall
  refine (ae_of_ae_map hlaw'.1 hall).mono fun ω hω => ?_
  intro a
  obtain ⟨⟨hcont, -⟩, l, hl⟩ := hω
  obtain ⟨hau, ha0, hran, -, hnolim⟩ := hcont.1
  have hpos : Continuous a.pos := Complex.continuous_exp.comp hau
  refine ⟨?_, ?_⟩
  · have h00 : a.pos 0 = Complex.exp u := congrArg Complex.exp (ha0 0 le_rfl)
    rw [← h00]
    exact hpos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun t => (a.pos t : OnePoint ℂ)) atTop (𝓝 l) at hl
  cases l with
  | infty =>
    refine .inr (.inr ?_)
    have h1 : Tendsto a.pos atTop (coclosedCompact ℂ) := by
      rw [← OnePoint.comap_coe_nhds_infty]
      exact tendsto_comap_iff.2 hl
    rw [coclosedCompact_eq_cocompact] at h1
    exact tendsto_norm_cocompact_atTop.comp h1
  | coe w =>
    have h1 : Tendsto a.pos atTop (𝓝 w) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 hl
    have h2 : Tendsto (fun t => a.pos t + z) atTop (𝓝 (w + z)) := h1.add_const z
    have h3 : 0 ≤ (w + z).im :=
      ge_of_tendsto' ((Complex.continuous_im.tendsto _).comp h2) fun t =>
        le_of_lt (IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 (hran (mem_range_self t)).1)
    rcases h3.lt_or_eq with h4 | h4
    · left
      have hw : w = 0 := by
        by_contra hw
        exact hnolim w ⟨IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 h4, hw⟩ h1
      rwa [hw] at h1
    · refine .inr (.inl ⟨(w + z).re, ?_⟩)
      have h5 : ((w + z).re : ℂ) = w + z := Complex.ext (by simp) (by simpa using h4)
      rw [h5]
      exact h2

/-- A path in a half plane which crosses no rational ring infinitely often has a limit on the sphere. -/
theorem tendsto_sphere_of_no_crossings (z : ℂ) (f : ℝ → ℂ) (hf : Continuous f)
    (him : ∀ t, 0 < (f t + z).im)
    (hF : ∀ (c : ℂ) (r : ℚ), ratPoint (c + z) → 0 ≤ (c + z).im → (0:ℝ) < r → (r:ℝ) < ‖c‖ →
      ¬∃ s t : ℕ → ℝ, (∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1)) ∧
        (∀ n, ‖f (s n) - c‖ ≤ r / 2) ∧ (∀ n, (r:ℝ) ≤ ‖f (t n) - c‖)) :
    ∃ l : OnePoint ℂ, Tendsto (fun t => (f t : OnePoint ℂ)) atTop (𝓝 l) := by
  set g : ℝ → OnePoint ℂ := fun t => (f t : OnePoint ℂ) with hg
  by_contra hno
  have hopen : ∀ s : Set ℂ, IsOpen s → IsOpen (((↑) : ℂ → OnePoint ℂ) '' s) :=
    fun s hs => OnePoint.isOpenEmbedding_coe.isOpenMap s hs
  have hmemc : ∀ (s : Set ℂ) (w : ℂ), (w : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' s ↔ w ∈ s :=
    fun s w => OnePoint.coe_injective.mem_set_image
  have near : ∀ w : ℂ, MapClusterPt (w : OnePoint ℂ) atTop g → ∀ ε > 0,
      ∃ᶠ t in atTop, ‖f t - w‖ < ε := by
    intro w hw ε hε
    have h1 := mapClusterPt_iff_frequently.1 hw _
      ((hopen _ Metric.isOpen_ball).mem_nhds ((hmemc _ _).2 (Metric.mem_ball_self (x := w) hε)))
    exact h1.mono fun t ht => mem_ball_iff_norm.1 ((hmemc _ _).1 ht)
  have far : MapClusterPt (OnePoint.infty : OnePoint ℂ) atTop g → ∀ R : ℝ,
      ∃ᶠ t in atTop, R < ‖f t‖ := by
    intro hw R
    have hU : (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 R)ᶜ ∈
        𝓝 (OnePoint.infty : OnePoint ℂ) := by
      refine (((isCompact_closedBall (0:ℂ) R).image
        OnePoint.continuous_coe).isClosed.isOpen_compl).mem_nhds ?_
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w hw
    refine (mapClusterPt_iff_frequently.1 hw _ hU).mono fun t ht => ?_
    by_contra hR
    exact ht ⟨f t, mem_closedBall_zero_iff.2 (not_lt.1 hR), rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, MapClusterPt x atTop g := exists_clusterPt_of_compactSpace _
  obtain ⟨x2, hne, hx2⟩ : ∃ x2, x2 ≠ x1 ∧ MapClusterPt x2 atTop g := by
    have h1 : ¬Tendsto g atTop (𝓝 x1) := fun h => hno ⟨x1, h⟩
    obtain ⟨U, hU, h2⟩ := not_tendsto_iff_exists_frequently_notMem.1 h1
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    obtain ⟨x2, hx2, h3⟩ := hVo.isClosed_compl.isCompact.exists_mapClusterPt_of_frequently
      (f := g) (l := atTop) (h2.mono fun t ht h => ht (hVU h))
    exact ⟨x2, fun h => hx2 (h ▸ hxV), h3⟩
  obtain ⟨y, x, hy0, hy, hxy, hx⟩ : ∃ (y : ℂ) (x : OnePoint ℂ), y ≠ 0 ∧
      MapClusterPt (y : OnePoint ℂ) atTop g ∧ x ≠ (y : OnePoint ℂ) ∧ MapClusterPt x atTop g := by
    by_cases h1 : ∃ y : ℂ, y ≠ 0 ∧ x1 = (y : OnePoint ℂ)
    · obtain ⟨y, hy, rfl⟩ := h1
      exact ⟨y, x2, hy, hx1, hne, hx2⟩
    by_cases h2 : ∃ y : ℂ, y ≠ 0 ∧ x2 = (y : OnePoint ℂ)
    · obtain ⟨y, hy, rfl⟩ := h2
      exact ⟨y, x1, hy, hx2, hne.symm, hx1⟩
    have only : ∀ a : OnePoint ℂ, (¬∃ y : ℂ, y ≠ 0 ∧ a = (y : OnePoint ℂ)) →
        a = OnePoint.infty ∨ a = ((0:ℂ) : OnePoint ℂ) := by
      intro a ha
      induction a using OnePoint.rec with
      | infty => exact .inl rfl
      | coe w =>
        refine .inr ?_
        by_contra h
        exact ha ⟨w, fun h0 => h (by rw [h0]), rfl⟩
    have both : MapClusterPt ((0:ℂ) : OnePoint ℂ) atTop g ∧
        MapClusterPt (OnePoint.infty : OnePoint ℂ) atTop g := by
      rcases only x1 h1 with a | a <;> rcases only x2 h2 with b | b
      · exact absurd (b.trans a.symm) hne
      · exact ⟨b ▸ hx2, a ▸ hx1⟩
      · exact ⟨a ▸ hx1, b ▸ hx2⟩
      · exact absurd (b.trans a.symm) hne
    have hc : Continuous fun t => ‖f t‖ := hf.norm
    have hsph : ∃ᶠ t in atTop, f t ∈ Metric.sphere (0:ℂ) 1 := by
      refine frequently_atTop.2 fun T => ?_
      obtain ⟨a, haT, ha⟩ := frequently_atTop.1 (near 0 both.1 1 one_pos) T
      obtain ⟨b, hab, hb⟩ := frequently_atTop.1 (far both.2 1) a
      rw [sub_zero] at ha
      obtain ⟨m, hm, h3⟩ := intermediate_value_Icc hab hc.continuousOn
        (show (1:ℝ) ∈ Icc ‖f a‖ ‖f b‖ from ⟨ha.le, hb.le⟩)
      exact ⟨m, haT.trans hm.1, mem_sphere_zero_iff_norm.2 h3⟩
    obtain ⟨y, hy, h3⟩ := (isCompact_sphere (0:ℂ) 1).exists_mapClusterPt_of_frequently hsph
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have h4 : MapClusterPt (y : OnePoint ℂ) atTop g :=
      h3.continuousAt_comp OnePoint.continuous_coe.continuousAt
    exact ⟨y, ((0:ℂ) : OnePoint ℂ), hy0, h4,
      fun h => hy0 (OnePoint.coe_injective h).symm, both.1⟩
  have hyim : 0 ≤ (y + z).im := by
    have hcl : IsClosed {w : ℂ | 0 ≤ (w + z).im} :=
      isClosed_le continuous_const (Complex.continuous_im.comp (continuous_id.add continuous_const))
    by_contra h
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl y h
    obtain ⟨t, ht⟩ := (near y hy ε hε).exists
    exact h1 (mem_ball_iff_norm.2 ht) (him t).le
  obtain ⟨δ, hδ, hδy, hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ‖y‖ ∧
      ∀ w : ℂ, x = (w : OnePoint ℂ) → δ ≤ ‖w - y‖ := by
    have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    induction x using OnePoint.rec with
    | infty => exact ⟨‖y‖, hyn, le_rfl, fun w h => absurd h.symm (OnePoint.coe_ne_infty w)⟩
    | coe w =>
      have hw : w ≠ y := fun h => hxy (by rw [h])
      refine ⟨min ‖y‖ ‖w - y‖, lt_min hyn (norm_pos_iff.2 (sub_ne_zero.2 hw)), min_le_left _ _,
        fun w' h => ?_⟩
      rw [← OnePoint.coe_injective h]
      exact min_le_right _ _
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0:ℝ) < δ / 4 by linarith)
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn
    (show (y + z).re - r / 16 < (y + z).re + r / 16 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show (y + z).im < (y + z).im + r / 16 by linarith)
  set c : ℂ := ((p:ℝ):ℂ) + ((q:ℝ):ℂ) * Complex.I - z with hcdef
  have hcz : c + z = ((p:ℝ):ℂ) + ((q:ℝ):ℂ) * Complex.I := by rw [hcdef]; ring
  have hcy : ‖c - y‖ < r / 4 := by
    have h1 : c - y = (c + z) - (y + z) := by ring
    rw [h1, hcz]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : (((p:ℝ):ℂ) + ((q:ℝ):ℂ) * Complex.I - (y + z)).re = p - (y + z).re := by simp
    have e2 : (((p:ℝ):ℂ) + ((q:ℝ):ℂ) * Complex.I - (y + z)).im = q - (y + z).im := by simp
    rw [e1, e2]
    have a1 : |(p:ℝ) - (y + z).re| < r / 16 + r / 100 :=
      abs_lt.2 ⟨by linarith, by linarith⟩
    have a2 : |(q:ℝ) - (y + z).im| < r / 16 + r / 100 :=
      abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  have hrc : (r:ℝ) < ‖c‖ := by
    have h1 : ‖y‖ ≤ ‖c‖ + ‖c - y‖ := by
      have := norm_sub_le c (c - y)
      rwa [sub_sub_cancel] at this
    linarith
  have hP : ∃ᶠ t in atTop, ‖f t - c‖ ≤ r / 2 := by
    refine (near y hy (r / 4) (by linarith)).mono fun t ht => ?_
    have h1 := norm_sub_le_norm_sub_add_norm_sub (f t) y c
    rw [norm_sub_rev y c] at h1
    linarith
  have hQ : ∃ᶠ t in atTop, (r:ℝ) ≤ ‖f t - c‖ := by
    induction x using OnePoint.rec with
    | infty =>
      refine (far hx (‖c‖ + r)).mono fun t ht => ?_
      have h1 := norm_sub_norm_le (f t) c
      linarith
    | coe w =>
      have h0 := hδx w rfl
      refine (near w hx r hr0).mono fun t ht => ?_
      have h1 := norm_sub_le_norm_sub_add_norm_sub w (f t) y
      have h2 := norm_sub_le_norm_sub_add_norm_sub (f t) c y
      rw [norm_sub_rev w (f t)] at h1
      linarith
  have step : ∀ T : ℝ, ∃ a b : ℝ, T ≤ a ∧ a < b ∧ ‖f a - c‖ ≤ r / 2 ∧ (r:ℝ) ≤ ‖f b - c‖ := by
    intro T
    obtain ⟨a, haT, ha⟩ := frequently_atTop.1 hP T
    obtain ⟨b, hab, hb⟩ := frequently_atTop.1 hQ (a + 1)
    exact ⟨a, b, haT, by linarith, ha, hb⟩
  choose A B hA hAB hfa hfb using step
  let T : ℕ → ℝ := Nat.rec 0 fun _ T => B T + 1
  have hT : ∀ n, T (n + 1) = B (T n) + 1 := fun n => rfl
  have hT0 : ∀ n, 0 ≤ T n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [hT]
      linarith [hA (T n), hAB (T n)]
  refine hF c r ⟨p, q, by rw [hcz]; norm_cast⟩ ?_ hr0 hrc
    ⟨fun n => A (T n), fun n => B (T n), fun n => ⟨?_, hAB _, ?_⟩, fun n => hfa _, fun n => hfb _⟩
  · rw [hcz]
    have : (((p:ℝ):ℂ) + ((q:ℝ):ℂ) * Complex.I).im = q := by simp
    rw [this]
    linarith
  · exact (hT0 n).trans (hA _)
  · have h1 := hA (T (n + 1))
    have h2 := hT n
    change B (T n) < A (T (n + 1))
    linarith

/-- **Finitely many strands.** The line crosses no ring off the singular point infinitely often, if its argument is bounded
while it is in the outer disc of the ring. -/
def FiniteStrands (k α β θ : ℝ) (z u : ℂ) (b : Steps) : Prop :=
  let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
  ∀ᵐ g ∂moved.law,
    let a := offGraph moved (.flow k α β) u (θ * chi k) g
    ∀ (c : ℂ) (r : ℚ), ratPoint (c + z) → 0 ≤ (c + z).im → (0:ℝ) < r → (r:ℝ) < ‖c‖ →
      ∀ M : ℝ, (∀ t : ℝ, 0 ≤ t → ‖a.pos t - c‖ ≤ r → |(a.u t).im| ≤ M) →
        ¬∃ s t : ℕ → ℝ, (∀ n, 0 ≤ s n ∧ s n < t n ∧ t n < s (n + 1)) ∧
          (∀ n, ‖a.pos (s n) - c‖ ≤ r / 2) ∧ (∀ n, (r:ℝ) ≤ ‖a.pos (t n) - c‖)

/-- **Bounded turns give a limit.** A line whose argument stays bounded has a limit on the sphere. It follows from `FiniteStrands`. -/
def BoundedTurnsConverge (k α β θ : ℝ) (z u : ℂ) (b : Steps) : Prop :=
  let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
  ∀ᵐ g ∂moved.law,
    let a := offGraph moved (.flow k α β) u (θ * chi k) g
    (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |(a.u t).im| ≤ M) →
      ∃ l : OnePoint ℂ, Tendsto (fun t => (a.pos t : OnePoint ℂ)) atTop (𝓝 l)

/-- `BoundedTurnsConverge` from `FiniteStrands`. -/
theorem boundedTurnsConverge_of_strands (k α β θ : ℝ) (z u : ℂ) (hk : flowing k)
    (hα : -chi k < α) (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (hu : Complex.exp u ∈ points (around hWin z))
    (hF : FiniteStrands k α β θ z u b) : BoundedTurnsConverge k α β θ z u b := by
  set m := mirrorMean b α β z with hmdef
  set V := around hWin z with hV
  set moved : Background := .proper V (fun w => m (w + z)) with hmoved
  have hm : Harmonic (points hWin) m := harmonic_mirrorMean hb α β hz
  have hz' : z ∈ points hWin := hz
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hz'⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hz' 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits (Seed.flow k α β) := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have h0 : (0 : ℂ) ∈ points V :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz')
  have hp : (Seed.flow k α β).good := (n28_3 k α β hk hα).1
  have hgraph := (n29_12 moved (Seed.flow k α β) u (θ * chi k) hp hk.2 hfit h0 hu).1
  unfold BoundedTurnsConverge
  unfold FiniteStrands at hF
  filter_upwards [hgraph.2, hF] with g hg hFg
  intro a ⟨M, hM⟩
  obtain ⟨hau, -, hran, -, -⟩ := hg.1.1
  have hpos : Continuous a.pos := Complex.continuous_exp.comp hau
  exact tendsto_sphere_of_no_crossings z a.pos hpos
    (fun t => IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 (hran (mem_range_self t)).1)
    (fun c r h1 h2 h3 h4 => hFg c r h1 h2 h3 h4 M fun t ht _ => hM t ht)

/-- **Finitely many turns.** The line turns only finitely often round the singular point, or tends to it. -/
def LineTurnsFinitely (k α β θ : ℝ) (z u : ℂ) (b : Steps) : Prop :=
  let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
  ∀ᵐ g ∂moved.law,
    let a := offGraph moved (.flow k α β) u (θ * chi k) g
    Tendsto a.pos atTop (𝓝 0) ∨ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |(a.u t).im| ≤ M

/-- The end of the line, from `BoundedTurnsConverge` and `LineTurnsFinitely`. -/
theorem off_line_ends_of_turns (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (hu : Complex.exp u ∈ points (around hWin z))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (h1 : BoundedTurnsConverge k α β θ z u b) (h2 : LineTurnsFinitely k α β θ z u b) :
    let p := Seed.flow k α β
    let V := around hWin z
    let moved : Background := .proper V (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ ω ∂P,
      let a := offGraph moved p u (θ * chi k) (moveField V z 0 (h ω))
      Tendsto a.pos (𝓝[>] 0) (𝓝 (Complex.exp u)) ∧
      (Tendsto a.pos atTop (𝓝 0) ∨
        (∃ y : ℝ, Tendsto (fun t => a.pos t + z) atTop (𝓝 (y : ℂ))) ∨
        Tendsto (fun t => ‖a.pos t‖) atTop atTop) := by
  refine off_line_ends_of_converges k α β θ z u hk hα hz b hb hu P h hlaw ?_
  filter_upwards [h1, h2] with g g1 g2
  rcases g2 with g2 | g2
  · exact ⟨((0 : ℂ) : OnePoint ℂ), (OnePoint.continuous_coe.tendsto 0).comp g2⟩
  · exact g1 g2

/-- The end of the line, from `FiniteStrands` and `LineTurnsFinitely`. -/
theorem off_line_ends_of_strands (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (hu : Complex.exp u ∈ points (around hWin z))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField)
    (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (h1 : FiniteStrands k α β θ z u b) (h2 : LineTurnsFinitely k α β θ z u b) :
    let p := Seed.flow k α β
    let V := around hWin z
    let moved : Background := .proper V (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ ω ∂P,
      let a := offGraph moved p u (θ * chi k) (moveField V z 0 (h ω))
      Tendsto a.pos (𝓝[>] 0) (𝓝 (Complex.exp u)) ∧
      (Tendsto a.pos atTop (𝓝 0) ∨
        (∃ y : ℝ, Tendsto (fun t => a.pos t + z) atTop (𝓝 (y : ℂ))) ∨
        Tendsto (fun t => ‖a.pos t‖) atTop atTop) :=
  off_line_ends_of_turns k α β θ z u hk hα hz b hb hu P h hlaw
    (boundedTurnsConverge_of_strands k α β θ z u hk hα hz b hb hu h1) h2

end IGBlueprint.PrintedIV.R4A
