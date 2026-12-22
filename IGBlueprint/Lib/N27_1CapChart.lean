import IGBlueprint.Windows
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N21_2PullRestrict

/-! Node 27.1, cap charts inside the corridor (board draft).

A cap whose chart factors through the corridor map reads a pull-add of the corridor coordinate
field (`N4_6FieldCompose.pullAdd_comp`). A countable family of caps, chosen measurably from the
previous decoded curve, each read through its own chart and decoded by its own measurable decoder,
is a measurable step decoder `Fld C.obs × Curve → Curve`, the form `positive_of_corridor` takes. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- **Cap field through the corridor.** If the cap chart `F` equals `C.f ∘ g` on the cap window,
with `g` a holomorphic injection of the cap into the observation window, then the cap field is
a pull-add of the corridor coordinate field. -/
theorem cap_field_factor {U W : Window} {C : Corridor} (hfits : C.fits U) (σ : ℝ)
    {F g : ℂ → ℂ} {c : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points C.obs)) (hc : ContinuousOn c (points W))
    (hF : EqOn F (C.f ∘ g) (points W)) (h : Fld U) :
    pullAdd W F c h =
      pullAdd W g (fun z => c z + σ * C.a (g z)) (coordField C.obs C.f C.a σ h) := by
  obtain ⟨-, -, -, -, -, -, hobs, -, -, -, hd, hi, hm, hl, -⟩ := hfits
  have ha : ContinuousOn (fun z => -σ * C.a z) (points C.obs) :=
    continuousOn_const.mul (hl.1.mono hobs)
  have hb : ContinuousOn (fun z => c z + σ * C.a (g z)) (points W) :=
    hc.add (continuousOn_const.mul ((hl.1.mono hobs).comp hg.continuousOn hgm))
  rw [coordField, N4_6FieldCompose.pullAdd_comp (hd.mono hobs) (hi.mono hobs) (hm.mono_left hobs)
    ha hg hgi hgm hb]
  exact N29_1.pullAdd_eqOn hF
    (fun z _ => show c z = -σ * C.a (g z) + (c z + σ * C.a (g z)) by ring) h

/-- A fixed chart reads measurably. -/
theorem measurable_pullAdd_fixed {V W : Window} {g : ℂ → ℂ} {b : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points V)) (hb : ContinuousOn b (points W)) :
    Measurable (pullAdd W g b : Fld V → Fld W) :=
  (N29_2.measurable_pullAdd_chartFamily (Ω := Unit) (fun _ => g) (fun _ => b)
    (fun _ => hg) (fun _ => hgi) (fun _ => hgm) (fun _ _ => measurable_const)
    (fun _ => hb) (fun _ _ => measurable_const)).comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Fld V => ()))

/-- **A countable cap step decoder is measurable.** The cap index is a measurable function of the
previous decoded curve; cap `i` reads the field through its chart `g i` with correction `b i` and
decodes with the measurable `D i`. -/
theorem measurable_capStep {V W : Window} {ι : Curve → ℕ} (hι : Measurable ι)
    (g : ℕ → ℂ → ℂ) (b : ℕ → ℂ → ℝ) (D : ℕ → Fld W → Curve) (hD : ∀ i, Measurable (D i))
    (hg : ∀ i, DifferentiableOn ℂ (g i) (points W)) (hgi : ∀ i, InjOn (g i) (points W))
    (hgm : ∀ i, MapsTo (g i) (points W) (points V)) (hb : ∀ i, ContinuousOn (b i) (points W)) :
    Measurable fun p : Fld V × Curve => D (ι p.2) (pullAdd W (g (ι p.2)) (b (ι p.2)) p.1) := by
  have hH : Measurable fun q : Fld V × ℕ => D q.2 (pullAdd W (g q.2) (b q.2) q.1) :=
    measurable_from_prod_countable_left fun i =>
      (hD i).comp (measurable_pullAdd_fixed (hg i) (hgi i) (hgm i) (hb i))
  exact hH.comp (measurable_fst.prodMk (hι.comp measurable_snd))

/-- A chart into a subwindow reads only the restricted field. -/
theorem pullAdd_restrict_input {U O W : Window} (hOU : O ≤ U) {F : ℂ → ℂ} {c : ℂ → ℝ}
    (hF : DifferentiableOn ℂ F (points W)) (hFi : InjOn F (points W))
    (hFm : MapsTo F (points W) (points O)) (hc : ContinuousOn c (points W)) (h : Fld U) :
    pullAdd W F c (restrictField O h) = pullAdd W F c h := by
  rw [← N21_2.pullAdd_id_restrict hOU h, N4_6FieldCompose.pullAdd_comp differentiableOn_id
    (injOn_id _) hOU continuousOn_const hF hFi hFm hc]
  exact N29_1.pullAdd_eqOn (fun z _ => rfl) (fun z _ => show 0 + c z = c z from zero_add _) h

/-- **Chordal cap step.** A launch whose chart maps the middle cap into the observation window
`O` is decoded from the field restricted to `O`: its graph `G` (from `Launch.agreement`)
recovers its segment from `pullAdd` of `restrictField O`. -/
theorem chordal_step {N : Nest} {k : ℝ} {B : Launch} {G : Fld N.middle.inside → Curve}
    (hB : B.agreement N k G) {O : Window} (hO : O ≤ hWin)
    (hd : DifferentiableOn ℂ (localCoord B.embed) (points N.middle.inside))
    (hi : InjOn (localCoord B.embed) (points N.middle.inside))
    (hm : MapsTo (localCoord B.embed) (points N.middle.inside) (points O))
    (ha : ContinuousOn B.arg (points N.middle.inside)) :
    ∀ᵐ x ∂paired k B.word, G (pullAdd N.middle.inside (localCoord B.embed)
      (fun z => -chi k * B.arg z) (restrictField O x.2)) = B.segment N x.1 := by
  filter_upwards [hB.1] with x hx
  rw [pullAdd_restrict_input hO hd hi hm
    (show ContinuousOn (fun z => -chi k * B.arg z) (points N.middle.inside) from
      continuousOn_const.mul ha)]
  exact hx

end IGBlueprint.Lib.N27_1
