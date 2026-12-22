import IGBlueprint.Lib.N27_1_ActualApproach
import IGBlueprint.Lib.N27_1_StoppedFlank
import IGBlueprint.Lib.N27_1_PlaceBank
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6ChartCapCoordinates

/-! Node 27.1, pieces 1.06 and 1.07: the calibrated launch and its placement. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6

theorem calibratedLaunch {c : PlaneRay} {s : ℝ} {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    {k : ℝ} {e : Side} {y : ℝ} {S : Set ℂ}
    (h : H253 c s q d U F k (c.exitTime tipBall) e y S)
    (ht : TipApproach c s (readChart F) y) :
    ∃ a, bankFlank (c.absolute s) s k (readChart F) a ∧
      LaunchData (c.absolute s) s k (readChart F) a := by
  obtain ⟨hfc, hfh, hu, hf, hflow, hg, hcη, hcU, hsT, hX, hside, hx, hy, hx', hy', hn, hq, hb,
    ha, hft, hS, hB, hSi, h0, h1⟩ := h
  set b : PlaneRay := c.absolute s with hbdef
  have htr : b.trace s = c.trace s := StopAgree.trace_absolute le_rfl
  have hinv : b.inv s = c.inv s := StopAgree.inv_absolute le_rfl
  have hbU : b.U s = c.U s := StopAgree.absolute_U_of_le le_rfl
  have hbX : b.X s = c.X s := StopAgree.absolute_X_of_le le_rfl
  have hext : b.exterior s = c.exterior s := by
    unfold PlaneRay.exterior PlaneRay.domain
    rw [htr]
  have hj : b.jCoord s = c.jCoord s := by
    unfold PlaneRay.jCoord PlaneRay.j
    rw [hinv]
  have hfront : frontAt b s = frontAt c s := by
    unfold frontAt
    rw [htr]
  obtain ⟨_, hcb⟩ := InitialGeometry hg hsT.le
  have hbb : reciprocalDisk (b.trace s) s (b.inv s) := by
    rw [htr, hinv]
    exact hcb
  have hinto : MapsTo (readChart F) IGBlueprint.H (b.exterior s) := by
    rw [hext]
    exact ht.into
  have hbx : b.X s ∈ Ioo 0 fullTurn := by
    rw [hbX]
    exact hX
  obtain ⟨o, ho, hov, hou, r₁, hr₁, hmk⟩ :=
    N25_6.separated_opening_choice (e := b) (s := s) (k := k) hflow hbx
  have how : o.a.w = -(b.U s) := by
    rw [ho]
    rfl
  obtain ⟨hgd, hgi, hgn, hgm⟩ := WallDisk hbb ht.diff ht.inj hinto
  have hcontact : ∀ᶠ t : ℝ in 𝓝 0, ∃ p ∈ b.trace s,
      Tendsto (readChart F) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p) := by
    rw [htr]
    exact ht.tip
  obtain ⟨r, hr, G, hG, hGe, hGn, l, hl, hder⟩ :=
    WallReflect hbb ht.diff ht.inj hinto hcontact
  obtain ⟨v, hv, hv'⟩ := ht.pre
  have hG0 : G 0 = cis (-(b.U s)) := by
    rw [hbU]
    refine DriverAccess (b := c) (s := s) (f := readChart F) hg hcU hsT ht.future hv hv' hr
      hG.continuousOn ?_
    rw [← hj]
    exact hGe
  obtain ⟨ε, hε, hεr, δ, θ, hδc, hδa, hθl, hδt, hθt, hlift, hM, htail⟩ :=
    calibratedFlankData (b := b) (s := s) (f := readChart F) hbb ht.diff ht.inj hinto hflow hr
      hl hder hG hGe hGn hG0 hbx
  obtain ⟨ρ, hρ, htip⟩ := Metric.eventually_nhds_iff.1 ht.tip
  set R : ℝ := min ε ρ with hRdef
  have hR : 0 < R := lt_min hε hρ
  have hRr : R ≤ r := (min_le_left _ _).trans hεr
  have hUh : U ⊆ half := by
    obtain ⟨z, _, rfl⟩ := hu
    exact (connectedComponentIn_subset _ _).trans diff_subset
  have hin : ∀ z ∈ IGBlueprint.H, ∃ v ∈ IGBlueprint.H, F (pt z) = pt v := by
    intro z hz
    have h : F (pt z) ∈ half := hUh (hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
    obtain ⟨v, hv, e⟩ := h
    exact ⟨v, hv, e.symm⟩
  have hfv : ∀ z v, F (pt z) = pt v → readChart F z = v - Complex.I := by
    intro z v h
    show value (F (pt z)) - Complex.I = _
    rw [h]
    rfl
  have hFc : ∀ t : ℝ, ContinuousWithinAt (F ∘ pt) (closure IGBlueprint.H) (t : ℂ) ∧
      (t : ℂ) ∈ closure IGBlueprint.H := by
    intro t
    have hcl : (t : ℂ) ∈ closure IGBlueprint.H := by
      show (t : ℂ) ∈ closure {z : ℂ | 0 < z.im}
      rw [Complex.closure_setOf_lt_im]
      simp
    have hmaps : MapsTo pt (closure IGBlueprint.H) (closure half) := by
      intro z hz
      exact map_mem_closure OnePoint.continuous_coe hz fun w hw => ⟨w, hw, rfl⟩
    exact ⟨(hf.2.comp OnePoint.continuous_coe.continuousOn hmaps) _ hcl, hcl⟩
  have hreal : ∀ t : ℝ, |t| < ρ → ∃ p ∈ c.trace s, F (realPt t) = pt (p + Complex.I) ∧
      Tendsto (readChart F) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p) := by
    intro t htρ
    obtain ⟨p, hp, hlim⟩ := htip (y := t) (by rwa [Real.dist_eq, sub_zero])
    refine ⟨p, hp, ?_, hlim⟩
    have hne : (𝓝[IGBlueprint.H] (t : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hFc t).2
    have h1 : Tendsto (F ∘ pt) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (F (pt t))) :=
      (hFc t).1.mono subset_closure
    have h2 : Tendsto (F ∘ pt) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (pt (p + Complex.I))) := by
      have h3 := (OnePoint.continuous_coe.tendsto (p + Complex.I)).comp
        (hlim.add_const Complex.I)
      refine h3.congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
      obtain ⟨v, _, ev⟩ := hin z hz
      show pt (readChart F z + Complex.I) = F (pt z)
      rw [hfv z v ev, ev, sub_add_cancel]
    exact tendsto_nhds_unique h1 h2
  have hrealf : ∀ t : ℝ, |t| < ρ → readChart F t ∈ c.trace s ∧
      Tendsto (readChart F) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (readChart F t)) := by
    intro t htρ
    obtain ⟨p, hp, e1, hlim⟩ := hreal t htρ
    have e2 : readChart F t = p := by
      rw [hfv t _ e1, add_sub_cancel_right]
    rw [e2]
    exact ⟨hp, hlim⟩
  set D : Set ℂ := IGBlueprint.H ∪ Complex.ofReal '' Ioo (-R) R with hDdef
  have hD : ∀ t ∈ Ioo (-R) R, |t| < ρ := by
    intro t htR
    exact (abs_lt.2 htR).trans_le (min_le_right _ _)
  have hfD : ContinuousOn (readChart F) D := by
    intro z hz
    have hpt : MapsTo pt D (closure half) := by
      rintro w (hw | ⟨t, _, rfl⟩)
      · exact subset_closure ⟨w, hw, rfl⟩
      · exact map_mem_closure OnePoint.continuous_coe (hFc t).2 fun w hw => ⟨w, hw, rfl⟩
    have hFp : ContinuousOn (F ∘ pt) D :=
      hf.2.comp OnePoint.continuous_coe.continuousOn hpt
    have hfin : ∃ v : ℂ, F (pt z) = pt v := by
      rcases hz with hz | ⟨t, htR, rfl⟩
      · obtain ⟨v, _, e⟩ := hin z hz
        exact ⟨v, e⟩
      · obtain ⟨p, _, e, _⟩ := hreal t (hD t htR)
        exact ⟨_, e⟩
    obtain ⟨w, ew⟩ := hfin
    have hval : ContinuousAt value ((F ∘ pt) z) := by
      rw [Function.comp_apply, ew]
      exact N1_1.continuousAt_value w
    exact (hval.comp_continuousWithinAt (hFp z hz)).sub continuousWithinAt_const
  have hWall : ∀ z, z + Complex.I ∈ IGBlueprint.H → z ∈ points WallU := by
    intro z hz
    rw [points_aroundI]
    exact hz
  have hfm : MapsTo (readChart F) D (points WallU) := by
    rintro z (hz | ⟨t, htR, rfl⟩)
    · obtain ⟨v, hv, ev⟩ := hin z hz
      refine hWall _ ?_
      rw [hfv z v ev, sub_add_cancel]
      exact hv
    · have hp := (hrealf t (hD t htR)).1
      have h2 := (BankWindow (b := c) (s := s) hfc hfh).2.1
      exact h2 hp
  set g : ℂ → ℂ := fun z => if z ∈ IGBlueprint.H then b.jCoord s (readChart F z) else G z
    with hgdef
  have hgH : EqOn g (b.jCoord s ∘ readChart F) IGBlueprint.H := by
    intro z hz
    simp only [hgdef, if_pos hz, Function.comp_apply]
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hballr : ball (0 : ℂ) R ⊆ ball 0 r := ball_subset_ball hRr
  have hGg : EqOn G g (ball 0 R ∩ IGBlueprint.H) := by
    intro z hz
    rw [hgH hz.2]
    exact hGe ⟨hballr hz.1, hz.2⟩
  have hgG : ∀ z ∈ ball (0 : ℂ) R, g z = G z := by
    intro z hz
    by_cases hzH : z ∈ IGBlueprint.H
    · exact (hGg ⟨hz, hzH⟩).symm
    · simp only [hgdef, if_neg hzH]
  have hnorm : ∀ t ∈ Ioo (-R) R, (t : ℂ) ∈ ball (0 : ℂ) R := by
    intro t htR
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.2 htR
  have hgc : ContinuousOn g D := by
    rintro z (hz | ⟨t, htR, rfl⟩)
    · have h1 : ContinuousAt g z := by
        have h2 := (hgd.continuousOn.continuousAt (hHo.mem_nhds hz))
        refine h2.congr ?_
        filter_upwards [hHo.mem_nhds hz] with w hw
        exact (hgH hw).symm
      exact h1.continuousWithinAt
    · have h1 : ContinuousAt g t := by
        have h2 := hG.continuousOn.continuousAt (isOpen_ball.mem_nhds (hballr (hnorm t htR)))
        refine h2.congr ?_
        filter_upwards [isOpen_ball.mem_nhds (hnorm t htR)] with w hw
        exact (hgG w hw).symm
      exact h1.continuousWithinAt
  have hgd' : DifferentiableOn ℂ g IGBlueprint.H := hgd.congr hgH
  have hgi' : InjOn g IGBlueprint.H := hgi.congr hgH.symm
  have hgm' : MapsTo g IGBlueprint.H N21_3.puncDisc := by
    intro z hz
    rw [hgH hz]
    exact ⟨hgm hz, hgn z hz⟩
  have hfg : ∀ z ∈ D, readChart F z = localCoord (b.inv s) (g z) := by
    intro z hz
    rcases hz with hz | ⟨t, htR, rfl⟩
    · have h := N21_3.chart_jCoord hbb (hinto hz)
      rw [hgH hz]
      exact h.symm
    · have htρ := hD t htR
      have hlim := (hrealf t htρ).2
      have hgt : g t = G t := hgG _ (hnorm t htR)
      have hjlim : Tendsto g (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (G t)) := by
        have h1 := RoundLimit (G := G) (g := b.jCoord s ∘ readChart F) (r := r) hr
          hG.continuousOn hGe (t := t) ((abs_lt.2 htR).trans_le hRr)
        exact h1.congr' (eventually_nhdsWithin_of_forall fun w hw => (hgH hw).symm)
      have hne : (𝓝[IGBlueprint.H] (t : ℂ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (hFc t).2
      have hdisc : ∀ᶠ w in 𝓝[IGBlueprint.H] (t : ℂ), pt (g w) ∈ disc :=
        eventually_nhdsWithin_of_forall fun w hw => ⟨g w, (hgm' hw).1, rfl⟩
      have hptlim : Tendsto (fun w => pt (g w)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (pt (G t))) :=
        (OnePoint.continuous_coe.tendsto (G t)).comp hjlim
      have hmem : pt (G t) ∈ closure disc := mem_closure_of_tendsto hptlim hdisc
      have h1 : Tendsto (fun w => b.inv s (pt (g w))) (𝓝[IGBlueprint.H] (t : ℂ))
          (𝓝 (b.inv s (pt (G t)))) :=
        (hbb.1.2 _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hptlim, hdisc.mono fun w hw => subset_closure hw⟩)
      have h2 : Tendsto (fun w => b.inv s (pt (g w))) (𝓝[IGBlueprint.H] (t : ℂ))
          (𝓝 (pt (readChart F t))) := by
        have h3 := (OnePoint.continuous_coe.tendsto (readChart F t)).comp hlim
        refine h3.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
        have hdom : pt (readChart F w) ∈ b.domain s := hinto hw
        obtain ⟨x, hx1, hx2⟩ := hbb.1.1.2.2.1.surjOn hdom
        have hspec : b.j s (pt (readChart F w)) ∈ disc ∧
            b.inv s (b.j s (pt (readChart F w))) = pt (readChart F w) :=
          Classical.epsilon_spec (p := fun x => x ∈ disc ∧ b.inv s x = pt (readChart F w))
            ⟨x, hx1, hx2⟩
        obtain ⟨⟨v, _, ev⟩, hv2⟩ := hspec
        have eg : g w = v := by
          rw [hgH hw, Function.comp_apply]
          show value (b.j s (pt (readChart F w))) = v
          rw [← ev]
          rfl
        show pt (readChart F w) = b.inv s (pt (g w))
        rw [eg, ev, hv2]
      have heq : b.inv s (pt (G t)) = pt (readChart F t) := tendsto_nhds_unique h1 h2
      show readChart F t = value (b.inv s (pt (g t)))
      rw [hgt, heq]
      rfl
  have hθg : Lift IGBlueprint.H g θ := by
    refine ⟨hθl.1, fun z hz => ?_⟩
    have e1 : deriv g z = deriv (b.jCoord s ∘ readChart F) z :=
      (hgH.eventuallyEq_of_mem (hHo.mem_nhds hz)).deriv_eq
    rw [e1]
    exact hθl.2 z hz
  refine ⟨fun z => exteriorPhase b s (readChart F z) - 2 * δ z + θ z, ⟨hlift, hM, htail⟩,
    hinto, hbx, hbb, o, r₁, g, G, R, δ, θ, ho, hov, hou, hr₁, hmk, hR, hgd', hgi', hgm', hgc,
    hG.mono hballr, hGg, fun z hz hzi => hGn z (hballr hz) hzi, by rw [how]; exact hG0, hfg, hfD,
    hfm, hδc, fun z hz => by rw [hgH hz]; exact hδa z hz, hθg, by rw [how]; exact hδt,
    by rw [how]; exact hθt, fun z _ => rfl, hgH, l, hl, hder⟩

theorem placement {c : PlaneRay} {s : ℝ} {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    {k : ℝ} {e : Side} {y : ℝ} {S : Set ℂ}
    (h : H253 c s q d U F k (c.exitTime tipBall) e y S)
    (ht : TipApproach c s (readChart F) y) {a : ℂ → ℝ}
    (hf : bankFlank (c.absolute s) s k (readChart F) a) :
    ∃ n, placedBank (c.absolute s) s k e n y (readChart F) a := by
  obtain ⟨hfc, hfh, hu, hF, hflow, hg, hcη, hcU, hsT, hX, hside, hx, hy, hx', hy', hn, hq, hb,
    ha, hft, hS, hB, hSi, h0, h1⟩ := h
  exact placeBank_of_flank hfc hfh hu hF hside hx hy hx' hy' hn hq hb ha hS hB hSi h0 h1 hf

end IGBlueprint.Lib.N27_1.Q025
