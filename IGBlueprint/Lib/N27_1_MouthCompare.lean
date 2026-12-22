import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_BankChartAC
import IGBlueprint.Lib.N27_1CorridorPlace
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N27_1RefLaw
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N25_6TerminalLocalField
import IGBlueprint.Lib.N29_1PullScale
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N5_4SubwindowField
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N22_1CutoffPatch
import IGBlueprint.Lib.N30_1SelectedCut

/-! Pieces 9.18 to 9.20 of node 27.1: the collar extension of the mouth chart, the change
of coordinates on the observation window and the comparison of the near laws. -/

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

variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω} {j : ℕ} {p : d.Plan}
variable {r : Rc} {y : ℝ × PlaneRay} {M : Fld (ctr d)}
  {c : Frame d.b} {t : ℝ → ℝ} {f : Flattening}

theorem mouth_points (s : ℝ) : points (win (halfDisk s)) = halfDisk s :=
  IsOpen.interior_eq
    ((isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball)

theorem mouth_disk_mono {s s' : ℝ} (h : s ≤ s') : halfDisk s ⊆ halfDisk s' :=
  inter_subset_inter_right _ (Metric.ball_subset_ball h)

theorem mouth_win_mono {s s' : ℝ} (h : s ≤ s') : win (halfDisk s) ≤ win (halfDisk s') := by
  intro z hz
  change z ∈ points (win (halfDisk s'))
  change z ∈ points (win (halfDisk s)) at hz
  rw [mouth_points] at hz ⊢
  exact mouth_disk_mono h hz

theorem mouth_win_hWin (s : ℝ) : win (halfDisk s) ≤ hWin := by
  intro z hz
  change z ∈ points (win (halfDisk s)) at hz
  rw [mouth_points] at hz
  exact hz.1

theorem mouth_asTest {U V : Window} (h : V ≤ U) (φ : Test V) (z : ℂ) :
    asTest U φ z = φ z := by
  rw [N2_3R.asTest_eq h]
  simp [N2_3R.incl, TestFunction.monoCLM_apply, h]

/-- The facts on a mouth chart that the field identities use. -/
theorem mouth_chart {u : ℂ → ℝ} (h : Mouth d k r y u c t f) :
    DifferentiableOn ℂ c.F (halfDisk (3*c.ρ)) ∧ InjOn c.F (halfDisk (3*c.ρ)) ∧
      MapsTo c.F (halfDisk (3*c.ρ)) (points d.b.U) ∧
      ContinuousOn c.a (halfDisk (3*c.ρ)) := by
  obtain ⟨_, hgd, hmap, _, hread, _⟩ := h
  obtain ⟨_, hinj, _, hlift, _⟩ := hread
  have hF : c.F = fun w => chartOf d c w + d.z 0 := by
    funext w
    simp [chartOf]
  refine ⟨?_, ?_, ?_, hlift.1⟩
  · rw [hF]
    exact hgd.add_const _
  · intro x hx w hw he
    exact hinj (subset_closure hx) (subset_closure hw) (by simp [chartOf, he])
  · intro w hw
    have h1 := hmap (subset_closure hw)
    rw [ctr, N30_1SelectedCut.mem_around_iff] at h1
    simpa [chartOf] using h1

theorem extendCollar (h : Mouth d k r y (hvalue M) c t f) :
    ∃ G, literalField d k c G := by
  have hρ : 0 < c.ρ := h.1
  obtain ⟨hFd, hFi, hFm, hac⟩ := mouth_chart h
  set θσ : ℝ := d.θ * (Seed.flow k 0 0).σ with hθσ
  let bump : ContDiffBump (0 : ℂ) := ⟨2*c.ρ, 5*c.ρ/2, by positivity, by linarith⟩
  have hg : smooth (bump : ℂ → ℝ) := bump.contDiff
  have hA : points hWin ∩ tsupport (bump : ℂ → ℝ) ⊆ points (win (halfDisk (3*c.ρ))) := by
    rintro z ⟨hz, hzs⟩
    rw [bump.tsupport_eq] at hzs
    rw [mouth_points]
    refine ⟨hz, ?_⟩
    have h1 : dist z 0 ≤ 5*c.ρ/2 := hzs
    exact Metric.mem_ball.2 (lt_of_le_of_lt h1 (by linarith))
  rw [← mouth_points (3*c.ρ)] at hFd hFi hFm hac
  let G : Fld d.b.U → Fld hWin := fun H =>
    (coordField (U := d.b.U) (win (halfDisk (3*c.ρ))) c.F c.a (chi k) (shift H θσ)).comp
      (cutoff_test_to_window hg hA)
  have hco := CorridorPlace.measurable_coordField (U := d.b.U) (V := win (halfDisk (3*c.ρ)))
    (chi k) hFd hFi hFm hac
  have hsh : Measurable (fun H : Fld d.b.U => shift H θσ) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    exact (measurable_distOn_apply φ).add measurable_const
  refine ⟨G, ?_, fun H => ?_⟩
  · refine measurable_distOn_iff.2 fun φ => ?_
    exact (measurable_distOn_apply (cutoff_test_to_window hg hA φ)).comp (hco.comp hsh)
  · have h23 : win (halfDisk (2*c.ρ)) ≤ win (halfDisk (3*c.ρ)) := mouth_win_mono (by linarith)
    have h2H := mouth_win_hWin (2*c.ρ)
    refine DFunLike.ext _ _ fun φ => ?_
    have hcut : cutoff_test_to_window hg hA (asTest hWin φ)
        = asTest (win (halfDisk (3*c.ρ))) φ := by
      refine DFunLike.ext _ _ fun z => ?_
      change asTest hWin φ z * bump z = asTest (win (halfDisk (3*c.ρ))) φ z
      rw [mouth_asTest h2H, mouth_asTest h23]
      by_cases hz : φ z = 0
      · rw [hz, zero_mul]
      · have h1 : z ∈ points (win (halfDisk (2*c.ρ))) :=
          φ.tsupport_subset (subset_tsupport _ hz)
        rw [mouth_points] at h1
        have h2 : z ∈ closedBall (0 : ℂ) (2*c.ρ) := Metric.ball_subset_closedBall h1.2
        rw [bump.one_of_mem_closedBall h2, mul_one]
    rw [N2_3R.restrictField_apply h2H]
    change coordField (U := d.b.U) (win (halfDisk (3*c.ρ))) c.F c.a (chi k) (shift H θσ)
      (cutoff_test_to_window hg hA (asTest hWin φ)) = _
    rw [hcut, ← N2_3R.restrictField_apply h23]
    exact DFunLike.congr_fun (N21_2.restrictField_pullAdd (U := d.b.U) h23 hFd hFi hFm
      (continuousOn_const.mul hac) (shift H θσ)) φ

theorem collarChange (h : Mouth d k r y (hvalue M) c t f)
    {G : Fld d.b.U → Fld hWin} (hg : literalField d k c G) (H : Fld d.b.U) :
    let C := chartCorridor d c
    restrictField C.obs (G H) = coordField C.obs C.f C.a (chi k)
      (restrictField (cutResidual (ctr d) y) (centred d k H)) := by
  intro C
  have hρ : 0 < c.ρ := h.1
  obtain ⟨hFd, hFi, hFm, hac⟩ := mouth_chart h
  obtain ⟨_, hgd, _, hcut, _⟩ := h
  set θσ : ℝ := d.θ * (Seed.flow k 0 0).σ with hθσ
  have hOb : points (win (halfDisk (3*c.ρ/2))) = halfDisk (3*c.ρ/2) := mouth_points _
  have hW2 : points (win (halfDisk (2*c.ρ))) = halfDisk (2*c.ρ) := mouth_points _
  have h32 : halfDisk (3*c.ρ/2) ⊆ halfDisk (3*c.ρ) := mouth_disk_mono (by linarith)
  have h23 : halfDisk (2*c.ρ) ⊆ halfDisk (3*c.ρ) := mouth_disk_mono (by linarith)
  have hO2 : win (halfDisk (3*c.ρ/2)) ≤ win (halfDisk (2*c.ρ)) := mouth_win_mono (by linarith)
  have h2H := mouth_win_hWin (2*c.ρ)
  have e1 : restrictField (win (halfDisk (3*c.ρ/2))) (G H)
      = pullAdd (U := d.b.U) (win (halfDisk (3*c.ρ/2))) c.F
          (fun z => -chi k * c.a z) (shift H θσ) := by
    rw [← N5_4.restrict_restrict hO2 h2H, hg.2 H]
    exact N21_2.restrictField_pullAdd hO2
      (by rw [hW2]; exact hFd.mono h23) (by rw [hW2]; exact hFi.mono h23)
      (by rw [hW2]; exact hFm.mono_left h23)
      (by rw [hW2]; exact continuousOn_const.mul (hac.mono h23)) _
  have hFdO : DifferentiableOn ℂ c.F (points (win (halfDisk (3*c.ρ/2)))) := by
    rw [hOb]; exact hFd.mono h32
  have hFiO : InjOn c.F (points (win (halfDisk (3*c.ρ/2)))) := by
    rw [hOb]; exact hFi.mono h32
  have hFmO : MapsTo c.F (points (win (halfDisk (3*c.ρ/2)))) (points d.b.U) := by
    rw [hOb]; exact hFm.mono_left h32
  have hbO : ContinuousOn (fun z => -chi k * c.a z) (points (win (halfDisk (3*c.ρ/2)))) := by
    rw [hOb]; exact continuousOn_const.mul (hac.mono h32)
  have hgdO : DifferentiableOn ℂ (chartOf d c) (points (win (halfDisk (3*c.ρ/2)))) := by
    rw [hOb]; exact hgd.mono h32
  have hgiO : InjOn (chartOf d c) (points (win (halfDisk (3*c.ρ/2)))) := by
    intro x hx w hw he
    have he' : c.F x = c.F w := by
      simpa [chartOf, sub_left_inj] using he
    exact hFiO hx hw he'
  have hAU : cutResidual (ctr d) y ≤ ctr d := fun _ hz => (interior_subset hz).1
  have hgmA : MapsTo (chartOf d c) (points (win (halfDisk (3*c.ρ/2))))
      (points (cutResidual (ctr d) y)) := by
    rw [hOb]; exact hcut.mono_left h32
  have hgmO : MapsTo (chartOf d c) (points (win (halfDisk (3*c.ρ/2)))) (points (ctr d)) :=
    fun z hz => hAU (hgmA hz)
  have htd : DifferentiableOn ℂ (fun w : ℂ => w + d.z 0) (points (ctr d)) :=
    (differentiable_id.add_const _).differentiableOn
  have hti : InjOn (fun w : ℂ => w + d.z 0) (points (ctr d)) :=
    fun _ _ _ _ he => add_right_cancel he
  have htm : MapsTo (fun w : ℂ => w + d.z 0) (points (ctr d)) (points d.b.U) :=
    fun w hw => N30_1SelectedCut.mem_around_iff.1 hw
  change restrictField (win (halfDisk (3*c.ρ/2))) (G H)
    = pullAdd (win (halfDisk (3*c.ρ/2))) (chartOf d c) (fun z => -chi k * c.a z)
        (restrictField (cutResidual (ctr d) y) (centred d k H))
  rw [e1, N25_6.pullAdd_restrict_domain hAU hgdO hgiO hgmA hbO]
  unfold centred moveField
  rw [N4_6FieldCompose.pullAdd_comp (U := d.b.U) htd hti htm continuousOn_const
    hgdO hgiO hgmO hbO]
  have e2 := PlaneTurn.pullAdd_shift (U := d.b.U) (V := win (halfDisk (3*c.ρ/2))) (f := c.F)
    hFdO hFiO hFmO (g := fun z => θσ + -chi k * c.a z)
    (g' := fun z => -chi k * c.a z) (continuousOn_const.add hbO) θσ θσ
    (fun z _ => by ring) H
  rw [e2, sub_self, N25_2Pin.shift_zero]
  refine N29_1.pullAdd_eqOn (fun z _ => ?_) (fun z _ => rfl) H
  simp [chartOf]

theorem nearComparison (hm : ReadsFinal k (ctr d) y M)
    (h : Mouth d k r y (hvalue M) c t f)
    (hc : FlatCorridor d k y (hvalue M) c)
    {G : Fld d.b.U → Fld hWin} (hg : literalField d k c G)
    {Q : Measure (Fld (ctr d))}
    (he : Q.map (restrictField (cutResidual (ctr d) y)) =
      gffLaw (cutResidual (ctr d) y) (hvalue M))
    (hdom : (p.R r).map (centred d k ∘ Prod.fst) ≪ Q) :
    let hR := nearFld_le (halfDisk c.ρ)
    ((p.R r).map (G ∘ Prod.fst)).trim hR ≪
      (gffLaw hWin (fun _ => d.e.sign * lam k)).trim hR := by
  intro hR
  have hρ : 0 < c.ρ := h.1
  have hA := BankChartAC (V := cutResidual (ctr d) y) (C := chartCorridor d c)
    (m := hvalue M) (σ := chi k) (mb := d.e.sign * lam k) hc.1 hm.2.2.1 hc.2
  have hAU : cutResidual (ctr d) y ≤ ctr d := fun _ hz => (interior_subset hz).1
  have hrA : Measurable (restrictField (U := ctr d) (cutResidual (ctr d) y)) :=
    N2_3R.measurable_restrictField hAU
  have hce : Measurable (centred d k) :=
    N25_1.measurable_moveField (d.z 0) _ (fun w hw => N30_1SelectedCut.mem_around_iff.1 hw)
  have hG : Measurable G := hg.1
  have hObH : (chartCorridor d c).obs ≤ hWin := mouth_win_hWin _
  have hro : Measurable (restrictField (U := hWin) (chartCorridor d c).obs) :=
    N2_3R.measurable_restrictField hObH
  have hlaw : ((p.R r).map (G ∘ Prod.fst)).map (restrictField (chartCorridor d c).obs) ≪
      (gffLaw hWin (fun _ => d.e.sign * lam k)).map
        (restrictField (chartCorridor d c).obs) := by
    have hfun : restrictField (chartCorridor d c).obs ∘ (G ∘ (Prod.fst : Input d.b → Fld d.b.U))
        = coordField (chartCorridor d c).obs (chartCorridor d c).f (chartCorridor d c).a (chi k)
          ∘ restrictField (cutResidual (ctr d) y)
          ∘ (centred d k ∘ (Prod.fst : Input d.b → Fld d.b.U)) := by
      funext x
      exact collarChange h hg x.1
    have h1 : ((p.R r).map (G ∘ Prod.fst)).map (restrictField (chartCorridor d c).obs)
        = (((p.R r).map (centred d k ∘ Prod.fst)).map
            (restrictField (cutResidual (ctr d) y))).map
            (coordField (chartCorridor d c).obs (chartCorridor d c).f (chartCorridor d c).a
              (chi k)) := by
      rw [Measure.map_map hro (show Measurable (G ∘ Prod.fst) from hG.comp measurable_fst), hfun,
        Measure.map_map hrA (show Measurable (centred d k ∘ Prod.fst) from
          hce.comp measurable_fst),
        Measure.map_map hA.1 (show Measurable
          (restrictField (cutResidual (ctr d) y) ∘ (centred d k ∘ Prod.fst)) from
          hrA.comp (hce.comp measurable_fst))]
    rw [h1]
    refine Measure.AbsolutelyContinuous.trans ((hdom.map hrA).map hA.1) ?_
    rw [he]
    exact hA.2
  have hRsub : ∀ z ∈ closure (halfDisk c.ρ), z ∈ (hWin : Set ℂ) →
      z ∈ points (chartCorridor d c).obs := by
    intro z hz hzH
    change z ∈ points (win (halfDisk (3*c.ρ/2)))
    rw [mouth_points]
    refine ⟨hzH, ?_⟩
    have h1 : z ∈ closedBall (0 : ℂ) c.ρ :=
      closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall hz
    exact Metric.mem_ball.2 (lt_of_le_of_lt h1 (by linarith))
  refine Measure.AbsolutelyContinuous.mk fun B hB hν => ?_
  rw [trim_measurableSet_eq hR hB] at hν ⊢
  exact RefNear.null_near_of_ac_restrict hObH hRsub hlaw B hB hν

end Items
end IGBlueprint.Lib.N27_1.Q025
