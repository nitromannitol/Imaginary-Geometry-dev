import IGBlueprint.Lib.N27_5FinLRImg
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N22_1Fin

/-!
# Node 27.1, piece Q9: the conditional law of the exit ray in a chart

`rayCond_img`: under a conformal chart `f : U → V` with `f 0 = 0` the conditional law of the exit ray from the
image of `B`, with its integer turn, given the field `u` in the image of `Q`, is the image of the conditional law
of the exit ray from `B` given the field `u` read in the chart. The exit law of the image is the image of the
exit law (`law_img`), and the fields in `Q` and in its image are functions of each other (`back_there`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q9

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (RayPath rayCode rayDecode Adm rayCond Good StdAe)
open IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N21_2Fin (GivenL)

/-- The pullback by a chart is measurable. -/
theorem meas_pull {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) :
    Measurable (pullAdd V f b : Fld U → Fld V) := by
  obtain ⟨P, -, hP, -⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

/-- The pullback by the identity. -/
theorem pull_id {U : Window} (h : Fld U) : pullAdd U (fun z => z) (fun _ => 0) h = h := by
  refine N25_2.fld_ext fun φ => ?_
  have hp : N21_2Fin.IsPush (fun z => z) U φ φ := by
    refine ⟨fun y hy => φ.zero_on_compl fun h => hy ⟨y, h, rfl⟩, fun z _ => ?_⟩
    simp
  refine (hp.apply (g := fun _ => 0) differentiableOn_id (fun _ _ _ _ h => h) (fun _ h => h) continuousOn_const h).trans ?_
  simp

/-- `rayCond` in the form with tests. -/
theorem rayCond_given {U : Window} (J : Measure (ExitPair U)) [IsFiniteMeasure J] {O : Window} (hO : O ≤ U) :
    GivenL J (fun x => restrictField O x.2) (fun x => rayCode x.1) (rayCond J O) := by
  have h1 : Measurable fun x : ExitPair U => restrictField O x.2 :=
    (N2_3R.measurable_restrictField hO).comp measurable_snd
  have h2 : Measurable fun x : ExitPair U => rayCode x.1 := N22_1Fin.measurable_rayCode.comp measurable_fst
  exact N21_2Fin.givenL_of_map_eq h1.aemeasurable h2.aemeasurable
    (compProd_map_condDistrib h1.aemeasurable h2.aemeasurable).symm

theorem std_code (μ : Measure RayPath) : StdAe μ :=
  ⟨RayPath, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

/-- The conditional laws charge admissible rays only. -/
theorem rayCond_adm {U : Window} {J : Measure (ExitPair U)} [IsFiniteMeasure J] {O B : Window} (hO : O ≤ U)
    {p : Seed} (hJ : ∀ᵐ x ∂J, Adm p B x.1) :
    ∀ᵐ y ∂J.map fun x => restrictField O x.2, ∀ᵐ s ∂rayCond J O y, Adm p B (rayDecode s) := by
  have h1 : Measurable fun x : ExitPair U => restrictField O x.2 :=
    (N2_3R.measurable_restrictField hO).comp measurable_snd
  have h2 : Measurable fun x : ExitPair U => rayCode x.1 := N22_1Fin.measurable_rayCode.comp measurable_fst
  have h3 : ∀ᵐ s ∂J.map fun x => rayCode x.1, Adm p B (rayDecode s) := by
    refine N22_1Fin.ae_map_of_ae' h2 (N22_1Fin.stdAe_pair (hJ.mono fun _ h => h.good)) (std_code _) ?_
    filter_upwards [hJ] with x hx
    rwa [N22_1Fin.rayDecode_rayCode hx.good]
  have h4 := compProd_map_condDistrib (μ := J) h1.aemeasurable h2.aemeasurable
  have h5 : ∀ᵐ q ∂(J.map fun x => restrictField O x.2) ⊗ₘ rayCond J O, Adm p B (rayDecode q.2) := by
    rw [show (J.map fun x => restrictField O x.2) ⊗ₘ rayCond J O = _ from h4]
    refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (p := fun s => Adm p B (rayDecode s)) ?_
    rw [Measure.map_map measurable_snd (h1.prodMk h2)]
    exact h3
  exact Measure.ae_ae_of_ae_compProd h5

section Chart

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch (points U) (points V) f g a) {Q : Window} (hQ : Q ≤ U)
  (σ : ℝ)
include c hQ

/-- The field of the image window, read in the chart. -/
theorem meas_back : Measurable (pullAdd Q f (fun z => σ * a (f z)) : Fld (win (f '' points Q)) → Fld Q) := by
  refine meas_pull (c.fd.mono hQ) (c.bij.injOn.mono hQ) ?_ (continuousOn_const.mul
    (c.acont.comp (c.fd.continuousOn.mono hQ) fun z hz => c.fmem (hQ hz)))
  rw [img_points c hQ]; exact mapsTo_image _ _

theorem meas_there : Measurable (pullAdd (win (f '' points Q)) g (fun z => -σ * a z) : Fld Q → _) :=
  meas_pull (c.gd.mono (img_le c hQ)) (img_bij c hQ).injOn (img_bij c hQ).mapsTo
    (continuousOn_const.mul (c.acont.mono (img_le c hQ)))

/-- The two readings are inverse to each other. -/
theorem back_there (y : Fld Q) : pullAdd Q f (fun z => σ * a (f z))
    (pullAdd (win (f '' points Q)) g (fun z => -σ * a z) y) = y := by
  have hm : MapsTo f (points Q) (points (win (f '' points Q))) := by
    rw [img_points c hQ]; exact mapsTo_image _ _
  have h1 : ContinuousOn (fun z => -σ * a z) (points (win (f '' points Q))) :=
    continuousOn_const.mul (c.acont.mono (img_le c hQ))
  have h2 : ContinuousOn (fun z => σ * a (f z)) (points Q) :=
    continuousOn_const.mul (c.acont.comp (c.fd.continuousOn.mono hQ) fun z hz => c.fmem (hQ hz))
  refine (N4_6FieldCompose.pullAdd_comp (c.gd.mono (img_le c hQ)) (img_bij c hQ).injOn (img_bij c hQ).mapsTo
    h1 (c.fd.mono hQ) (c.bij.injOn.mono hQ) hm h2 y).trans (Eq.trans ?_ (pull_id y))
  exact N14_1.pullAdd_congrOn (fun z hz => c.gf (hQ hz)) (fun z _ => by ring) y

end Chart

/-- **The conditional law of the exit ray in a chart.** -/
theorem rayCond_img {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
    {B : Window} (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} (hp : p.good) (hF : Flat p) {m₀ : ℂ → ℝ}
    (hm : properData U m₀) {Q : Window} (hQ : exitWindow Q U) (hBQ : insideCompactly B Q)
    [IsFiniteMeasure (exitJoint p m₀ B U)] [IsFiniteMeasure (exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V)] :
    ∀ᵐ u ∂(gffLaw V (meanI g a p.σ m₀)).map (restrictField (win (f '' points Q))),
      rayCond (exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V) (win (f '' points Q)) u =
        (rayCond (exitJoint p m₀ B U) Q (pullAdd Q f (fun z => p.σ * a (f z)) u)).map
          fun s => rayCode (imgE f a h B (rayDecode s)) := by
  have hO := N27_5FinLR.oneExit hp
  have hV := img_data X.S.c hm p.σ
  have hB := img_exit X.S.c X.exB
  have hQU := le_of_inside hQ.2.2
  have hQV := img_le X.S.c hQU
  have hlaw := law_img X hF hO hm
  have hE := (joint_spec hO hm X.exB).1
  have hE' := (joint_spec hO hV hB).1
  have h5 : (exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V).map Prod.snd = gffLaw V (meanI g a p.σ m₀) :=
    N22_1Fin.gff_map_eq hV hE'.1
  set J := exitJoint p m₀ B U
  set L := exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V
  have : IsProbabilityMeasure J := hE.1.1
  have : IsProbabilityMeasure L := hE'.1.1
  have hA : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hT := meas_back X.S.c hQU p.σ
  have hS := meas_there X.S.c hQU p.σ
  have hmM : Measurable fun s : RayPath => rayCode (imgM X (rayDecode s)) :=
    N22_1Fin.measurable_rayCode.comp ((imgM_meas X).comp N22_1Fin.measurable_rayDecode)
  have hR : Measurable (restrictField Q : Fld U → Fld Q) := N2_3R.measurable_restrictField hQU
  have hR' : Measurable (restrictField (win (f '' points Q)) : Fld V → _) := N2_3R.measurable_restrictField hQV
  let K' : Kernel (Fld (win (f '' points Q))) RayPath :=
    ((rayCond J Q).comap _ hT).map fun s => rayCode (imgM X (rayDecode s))
  have : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ hmM
  have h1 := (rayCond_given J hQU).coarsen hS (K' := (rayCond J Q).comap _ hT)
    (ae_of_all _ fun x => by rw [Kernel.comap_apply, back_there X.S.c hQU])
  have h2 := h1.output (T := fun y => rayCode (imgM X (rayDecode y.2))) (hmM.comp measurable_snd) (K' := K')
    (ae_of_all _ fun x => (Kernel.map_apply _ hmM _).symm)
  have hread : ∀ M : Fld U, pullAdd (win (f '' points Q)) g (fun z => -p.σ * a z) (restrictField Q M) =
      restrictField (win (f '' points Q)) (fldI V g a p.σ M) := fun M =>
    fldI_restrict X.S.c hQU hQV (img_bij X.S.c hQU) p.σ M
  have h3 : GivenL L (fun x => restrictField (win (f '' points Q)) x.2) (fun x => rayCode x.1) K' := by
    rw [show L = J.map (push X p.σ) from hlaw]
    refine N27_5FinLR.givenL_map (push_meas X p.σ) (hR'.comp measurable_snd)
      (N22_1Fin.measurable_rayCode.comp measurable_fst) (h2.congr (ae_of_all _ fun x => hread x.2) ?_)
    filter_upwards [hA] with x hx
    show rayCode (imgM X (rayDecode (rayCode x.1))) = rayCode (imgM X x.1)
    rw [N22_1Fin.rayDecode_rayCode hx.good]
  have h4 := N27_5FinLR.givenL_unique (rayCond_given L hQV) h3
  -- the field read in the chart
  have hback : (L.map fun x => restrictField (win (f '' points Q)) x.2).map
      (pullAdd Q f (fun z => p.σ * a (f z))) = J.map fun x => restrictField Q x.2 := by
    have hr : Measurable fun x : ExitPair V => restrictField (win (f '' points Q)) x.2 := hR'.comp measurable_snd
    rw [show L = J.map (push X p.σ) from hlaw, Measure.map_map hT hr, Measure.map_map (hT.comp hr) (push_meas X p.σ)]
    congr 1
    funext x
    show pullAdd Q f _ (restrictField _ (fldI V g a p.σ x.2)) = _
    rw [← hread, back_there X.S.c hQU]
  have h6 : ∀ᵐ u ∂L.map fun x => restrictField (win (f '' points Q)) x.2,
      ∀ᵐ s ∂rayCond J Q (pullAdd Q f (fun z => p.σ * a (f z)) u), Adm p B (rayDecode s) := by
    refine ae_of_ae_map hT.aemeasurable (p := fun y => ∀ᵐ s ∂rayCond J Q y, Adm p B (rayDecode s)) ?_
    rw [hback]
    exact rayCond_adm hQU hA
  have e : (gffLaw V (meanI g a p.σ m₀)).map (restrictField (win (f '' points Q))) =
      L.map fun x => restrictField (win (f '' points Q)) x.2 := by
    rw [← h5, Measure.map_map hR' measurable_snd]; rfl
  rw [e]
  filter_upwards [h4, h6] with u hu hu'
  rw [hu]
  refine (Kernel.map_apply _ hmM _).trans ?_
  rw [Kernel.comap_apply]
  refine Measure.map_congr ?_
  filter_upwards [hu'] with s hs
  rw [imgM_eq X hs]

end IGBlueprint.Lib.N27_1Q9
