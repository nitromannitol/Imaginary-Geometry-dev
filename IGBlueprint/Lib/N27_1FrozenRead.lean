import IGBlueprint.Lib.N27_1ReadOnAE
import IGBlueprint.Lib.N27_1CodedAE
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1PrefixPath
import IGBlueprint.Lib.N27_1RadCap

/-! Node 27.1 (board draft, igc-c2): **the cap-reading conditions at a frozen exit ray.**

The exit-law ray is `e.absolute T`: a generated ray `e` frozen after its exit time `T`. The frozen
ray is not generated after `T`, but a cap reading at a stop `s ≤ T` uses only the ray up to
`s + exitClock ≤ T`. Here every field of `ReadOnAE.CapGood` at the frozen ray is obtained from the
corresponding fact for `e`:

* `prefixRead_absolute`: the prefix curves of `e.absolute T` and `e` at `s ≤ T` agree;
* `atTip_absolute`, `chart_absolute`: the chart of the frozen ray at `s` is a reciprocal disc map,
  read by a prefix chart read from the frozen prefix curve;
* `edge_conditions_absolute`: the edge conditions of `EdgeRead.measurable_toEdge` for the frozen
  inward path, from `e`'s (`MapBack.inward_good_at`, `EdgeRead.edge_conditions_of_valid`). They
  use `StopAgree.exitClock_absolute` and the agreement of drivers and tips up to `T`;
* `capGood_absolute`: `CapGood` at data `((s, a'), (e.absolute T, h))`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace FrozenRead

theorem tendsto_eta_absolute {e : PlaneRay} (h : Tendsto e.η atBot (𝓝 0)) (T : ℝ) :
    Tendsto (e.absolute T).η atBot (𝓝 0) := by
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot T] with u hu
  exact (StopAgree.absolute_eta_of_le hu).symm

theorem prefixRegular_absolute {e : PlaneRay} (hg : e.generated) (hc : e ∈ N20_0.planeCont)
    (T : ℝ) : e.absolute T ∈ N22_1.PrefixRegular :=
  N22_1.prefixRegular_of_cont (CodedAE.cont_absolute hc T) (tendsto_eta_absolute (hg 0).1 T)

/-- **The frozen prefix curve is the prefix curve.** -/
theorem prefixRead_absolute {e : PlaneRay} {T s : ℝ} (he : e ∈ N22_1.PrefixRegular)
    (ha : e.absolute T ∈ N22_1.PrefixRegular) (hs : s ≤ T) :
    N22_1.prefixRead (s, e.absolute T) = N22_1.prefixRead (s, e) := by
  unfold N22_1.prefixRead
  congr 1
  ext t
  rw [PrefixPath.rawPrefix_apply ha, PrefixPath.rawPrefix_apply he]
  unfold N22_1.prefixFun
  split_ifs with ht
  · rfl
  · have hlog : Real.log t ≤ 0 := Real.log_nonpos t.2.1 t.2.2
    exact congrArg pt (StopAgree.absolute_eta_of_le (by linarith))

theorem atTip_absolute {e : PlaneRay} (hg : e.generated) {T s : ℝ} (hs : s ≤ T) :
    reciprocalDisk ((e.absolute T).trace s) s ((e.absolute T).inv s) := by
  rw [StopAgree.trace_absolute hs, StopAgree.inv_absolute hs]
  exact (N24_5Ray.atTip_of_generated hg s).1

/-- **The frozen chart is read from the frozen prefix curve.** -/
theorem chart_absolute {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) {e : PlaneRay}
    (hg : e.generated) (hc : e ∈ N20_0.planeCont) {T s : ℝ} (hs : s ≤ T) :
    ∀ w ∈ closure D, Gc (N22_1.prefixRead (s, e.absolute T), w) = (e.absolute T).inv s (pt w) := by
  have he := FieldRead.prefixRegular_of_generated hg hc
  rw [prefixRead_absolute he (prefixRegular_absolute hg hc T) hs, StopAgree.inv_absolute hs]
  exact FieldRead.prefixChart_eq hGc hg he s

/-- **The edge conditions at the frozen inward path.** -/
theorem edge_conditions_absolute {e : PlaneRay} (hg : e.generated) {o : Opening} {N : Nest}
    (hN : N.inner.valid) (hz : 0 < o.z.im) {s T : ℝ} (h0 : (e.inward s).tip 0 = cis o.a.w)
    (hmem : pt (o.inv ((e.inward s).tip (o.exitClock N (e.inward s)))) ∈ N.inner.edge.trace)
    (hc : s + (o.exitClock N (e.inward s) : ℝ) ≤ T) :
    Continuous ((e.absolute T).inward s).W ∧
      (∀ u ≤ o.exitClock N ((e.absolute T).inward s),
        diskGenerated ((e.absolute T).inward s).W u) ∧
      ContinuousOn ((e.absolute T).inward s).tip
        (Iic (o.exitClock N ((e.absolute T).inward s))) ∧
      ∀ u ≤ o.exitClock N ((e.absolute T).inward s),
        ((e.absolute T).inward s).tip u ≠ o.poleImage := by
  rw [StopAgree.exitClock_absolute o N hmem hc]
  obtain ⟨hW, hv, hl⟩ := MapBack.inward_good_at hg s
  obtain ⟨_, hgen, htc, havoid⟩ := EdgeRead.edge_conditions_of_valid hN hz hv hl hW h0
  have hle : ∀ u : ℝ≥0, u ≤ o.exitClock N (e.inward s) → s + (u : ℝ) ≤ T := fun u hu => by
    have : (u : ℝ) ≤ o.exitClock N (e.inward s) := NNReal.coe_le_coe.2 hu
    linarith
  refine ⟨RadStop.continuous_inward_W (a := e.absolute T)
    ((RadCap.continuous_U hg).comp (continuous_const.min continuous_id)) s, fun u hu => ?_, ?_,
    fun u hu => ?_⟩
  · refine DiskCongr.diskGenerated_congr (W := (e.inward s).W) (fun u' hu' => ?_) (hgen u hu)
    have : (u' : ℝ) ≤ u := NNReal.coe_le_coe.2 hu'
    have h2 := hle u hu
    exact (StopAgree.inward_W_absolute (by linarith)).symm
  · exact htc.congr fun u hu => StopAgree.inward_tip_absolute (hle u hu)
  · rw [StopAgree.inward_tip_absolute (hle u hu)]
    exact havoid u hu

variable {U : Window}

/-- **`CapGood` at a frozen exit ray**, from the facts for the generated ray. -/
theorem capGood_absolute {Gc : Curve × ℂ → Sph} (hGc : FieldRead.PrefixChartRead Gc) {N : Nest}
    (hN : N.inner.valid) {p : Seed} {o : ℝ × PlaneRay → Opening}
    {κ : (ℝ × PlaneRay) × ExitPair U → ℝ≥0} {z : (ℝ × PlaneRay) × ExitPair U} {e : PlaneRay}
    {T : ℝ} (hg : e.generated) (hcont : e ∈ N20_0.planeCont) (he : z.2.1 = e.absolute T)
    (hsT : z.1.1 ≤ T) (hclock : κ z = (o z.1).exitClock N (z.2.1.inward z.1.1))
    (hz : 0 < (o z.1).z.im) (h0 : (e.inward z.1.1).tip 0 = cis (o z.1).a.w)
    (hmem : pt ((o z.1).inv ((e.inward z.1.1).tip ((o z.1).exitClock N (e.inward z.1.1)))) ∈
      N.inner.edge.trace)
    (hc : z.1.1 + ((o z.1).exitClock N (e.inward z.1.1) : ℝ) ≤ T)
    (haway : ∀ w ∈ points N.middle.inside, 0 < w.im ∧ w ≠ (o z.1).z)
    (hdiff : DifferentiableOn ℂ (localCoord (e.inv z.1.1) ∘ (o z.1).f) (points N.middle.inside))
    (hinj : InjOn (localCoord (e.inv z.1.1) ∘ (o z.1).f) (points N.middle.inside))
    (hmaps : MapsTo (localCoord (e.inv z.1.1) ∘ (o z.1).f) (points N.middle.inside) (points U))
    (hterm : ContinuousOn (fun w => (o z.1).windowTerm N p.q p.b w -
      e.chartTerm p z.1.1 ((localCoord (e.inv z.1.1) ∘ (o z.1).f) w)) (points N.middle.inside)) :
    ReadOnAE.CapGood Gc N p o κ z := by
  rcases z with ⟨⟨s, a'⟩, a, h⟩
  dsimp only at he hsT hclock hz h0 hmem hc haway hdiff hinj hmaps hterm ⊢
  subst he
  obtain ⟨hW, hgen, htc, havoid⟩ := edge_conditions_absolute hg hN hz h0 hmem hc
  have hinv := StopAgree.inv_absolute (e := e) hsT
  have hct := StopAgree.chartTerm_absolute (e := e) p hsT
  exact
    { cont := CodedAE.cont_absolute hcont T
      atTip := atTip_absolute hg hsT
      chart := chart_absolute hGc hg hcont hsT
      clock := hclock
      im := hz
      contW := hW
      genTo := hgen
      tipCont := htc
      avoid := havoid
      away := haway
      diff := by
        show DifferentiableOn ℂ (localCoord ((e.absolute T).inv s) ∘ (o (s, a')).f)
          (points N.middle.inside)
        rw [hinv]
        exact hdiff
      inj := by
        show InjOn (localCoord ((e.absolute T).inv s) ∘ (o (s, a')).f) (points N.middle.inside)
        rw [hinv]
        exact hinj
      maps := by
        show MapsTo (localCoord ((e.absolute T).inv s) ∘ (o (s, a')).f) (points N.middle.inside)
          (points U)
        rw [hinv]
        exact hmaps
      term := by
        show ContinuousOn (fun w => (o (s, a')).windowTerm N p.q p.b w -
          (e.absolute T).chartTerm p s ((localCoord ((e.absolute T).inv s) ∘ (o (s, a')).f) w))
          (points N.middle.inside)
        rw [hinv, hct]
        exact hterm }

end FrozenRead

end IGBlueprint.Lib.N27_1
