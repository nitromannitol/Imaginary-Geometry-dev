import IGBlueprint.Lib.N27_5FinLRKer
import IGBlueprint.Lib.N27_5FinLRInd
import IGBlueprint.Lib.N24_3Fin
import IGBlueprint.Lib.N22_1Kern

/-!
# Node 27.5: the conditional law of the exit path in a chart

`ker_img`: under a conformal chart `f : U → V` with `f 0 = 0` the conditional law of the exit path from the
image of `B`, read at a field `M` of `V`, is the image of the conditional law from `B` at the field `M` read
in the chart, for almost every `M`.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5FinLR

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N24_3Fin
open N21_2Fin (GivenL)

/-! ### Traces and maps of curves -/

/-- The exit path from `B` stays in the closed window. -/
theorem trace_exitCurve {p : Seed} {B : Window} {e : PlaneRay} (hA : Adm p B e) (h0 : (0 : ℂ) ∈ points B) :
    (exitCurve B e).trace ⊆ pt '' closure (points B) := by
  rw [exitCurve_eq B (starts_adm hA)]
  let q : RawCurve := ⟨fun u => exitFun B e u, (continuous_exitFun B (starts_adm hA)).comp continuous_subtype_val⟩
  have hq : e.exitPath B = Curve.ofRaw q := N17_2Chart.ofFun_eq (F := exitFun B e) fun _ => rfl
  rw [hq, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  show exitFun B e u ∈ _
  have hsub := hA.trace_subset h0 le_rfl
  unfold exitFun
  split_ifs with hu
  · exact ⟨0, hsub (mem_insert _ _), rfl⟩
  · refine ⟨_, hsub (mem_insert_of_mem _ ⟨_, ?_, rfl⟩), rfl⟩
    show e.exitTime B + Real.log u ≤ e.exitTime B
    linarith [Real.log_nonpos (not_le.1 hu).le u.2.2]

theorem isCompact_pt {K : Set ℂ} (hK : IsCompact K) : IsCompact (pt '' K) :=
  hK.image OnePoint.continuous_coe

theorem continuousOn_atInfinity {f : ℂ → ℂ} {K : Set ℂ} (hK : ∀ z ∈ K, ContinuousAt f z) :
    ContinuousOn (atInfinity f) (pt '' K) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (atInfinity f) ((z : ℂ) : OnePoint ℂ)
  rw [OnePoint.continuousAt_coe]
  exact (OnePoint.continuous_coe.continuousAt).comp (hK z hz)

open scoped Classical in
/-- A measurable version of the action of a map on the curves of a compact set. -/
def mapOn (g : Sph → Sph) (K : Set Sph) (c : Curve) : Curve :=
  if c.trace ⊆ K then c.map g else c

theorem measurable_mapOn {g : Sph → Sph} {K : Set Sph} (hK : IsCompact K) (hg : ContinuousOn g K) :
    Measurable (mapOn g K) := by
  classical
  have hS : MeasurableSet {c : Curve | c.trace ⊆ K} := (N17_2Chart.isClosed_traceIn hK.isClosed).measurableSet
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · have h1 := (continuousOn_iff_continuous_domRestrict.1 (N17_2Chart.continuousOn_map hK hg)).measurable
    convert h1 using 1
    funext c
    exact ite_eq_left c.2
  · have : ({c : Curve | c.trace ⊆ K}ᶜ).domRestrict (mapOn g K) = Subtype.val := by
      funext c
      exact ite_eq_right c.2
    rw [this]
    exact measurable_subtype_coe

theorem mapOn_eq {g : Sph → Sph} {K : Set Sph} {c : Curve} (h : c.trace ⊆ K) : mapOn g K c = c.map g :=
  ite_eq_left h

/-! ### The chart -/

variable {U V Q B : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} {m₀ : ℂ → ℝ}

theorem oneExit (hp : p.good) : OneExit p := fun U m hU V hV => ((n22_1_of p U m hp hU).1 V hV).1

include X in
/-- **The conditional law of the exit path in a chart.** -/
theorem ker_img (hp : p.good) (hF : Flat p) (hU : properData U m₀) (hQ : exitWindow Q U)
    (hBQ : insideCompactly B Q) :
    ∀ᵐ M ∂gffLaw V (meanI g a p.σ m₀),
      ker hp (win (f '' points B)) (win (f '' points Q)) (rd p.r (win (f '' points Q)) M) =
        (ker hp B Q (rd p.r Q (fldI U f (fun z => -a (f z)) p.σ M))).map
          (mapOn (atInfinity f) (pt '' closure (points B))) := by
  have hV := img_data X.S.c hU p.σ
  have hB := img_exit X.S.c X.exB
  have hQ' := img_exit X.S.c hQ
  have hQU := le_of_inside hQ.2.2
  have hBQ' : insideCompactly (win (f '' points B)) (win (f '' points Q)) := by
    refine ⟨hB.2.2.1, ?_⟩
    rw [img_points X.S.c hQU, img_points X.S.c X.le, img_closure X.S.c X.exB.2.2]
    exact image_mono hBQ.2
  have hlaw := law_img X hF (oneExit hp) hU
  have hE := (joint_spec (oneExit hp) hU X.exB).1
  have hE' := (joint_spec (oneExit hp) hV hB).1
  have hL := exit_given hp hV hB hQ'.2.2 hBQ'
  have hJ := exit_given hp hU X.exB hQ.2.2 hBQ
  set J := exitJoint p m₀ B U
  set L := exitJoint p (meanI g a p.σ m₀) (win (f '' points B)) V
  have : IsProbabilityMeasure J := hE.1.1
  have : IsProbabilityMeasure L := hE'.1.1
  have hA : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hfc : ContinuousOn (atInfinity f) (pt '' closure (points B)) := continuousOn_atInfinity fun z hz =>
    X.S.c.fd.continuousOn.continuousAt (X.S.c.oU.mem_nhds (X.exB.2.2.2 hz))
  have hM := measurable_mapOn (isCompact_pt X.exB.2.2.1) hfc
  have hback : Measurable (fldI U f (fun z => -a (f z)) p.σ : Fld V → Fld U) := fldI_meas X.S.c.symm p.σ
  let K' : Kernel (Fld V) Curve := ((ker hp B Q).comap
    (fun M => rd p.r Q (fldI U f (fun z => -a (f z)) p.σ M)) ((measurable_rd hQU).comp hback)).map
      (mapOn (atInfinity f) (pt '' closure (points B)))
  have : IsMarkovKernel K' := Kernel.IsMarkovKernel.map _ hM
  have h1 := hJ.coarsen (g := fldI V g a p.σ) (fldI_meas X.S.c p.σ)
    (K' := (ker hp B Q).comap (fun M => rd p.r Q (fldI U f (fun z => -a (f z)) p.σ M))
      ((measurable_rd hQU).comp hback))
    (ae_of_all _ fun x => by rw [Kernel.comap_apply, Kernel.comap_apply, fldI_inv X.S.c])
  have h2 := h1.output (T := fun y => mapOn (atInfinity f) (pt '' closure (points B)) y.2)
    (hM.comp measurable_snd) (K' := K') (ae_of_all _ fun x => (Kernel.map_apply _ hM _).symm)
  have h3 : GivenL L Prod.snd (fun x => exitCurve (win (f '' points B)) x.1) K' := by
    rw [show L = J.map (push X p.σ) from hlaw]
    refine givenL_map (push_meas X p.σ) measurable_snd ((measurable_exitCurve _).comp measurable_fst)
      (h2.congr (ae_of_all _ fun x => rfl) ?_)
    filter_upwards [hA] with x hx
    show mapOn _ _ (exitCurve B x.1) = exitCurve _ (imgM X x.1)
    rw [mapOn_eq (trace_exitCurve hx X.exB.1), imgM_eq X hx, exitCurve_eq _ (starts_adm (adm_ray X hx)),
      path_img X hx, exitCurve_eq B (starts_adm hx)]
  have h4 := givenL_unique hL h3
  have h5 : L.map Prod.snd = gffLaw V (meanI g a p.σ m₀) := gff_map_eq hV hE'.1
  rw [h5] at h4
  filter_upwards [h4] with M hM'
  rw [Kernel.comap_apply] at hM'
  rw [hM']
  exact Kernel.map_apply _ hM _

end IGBlueprint.Lib.N27_5FinLR
