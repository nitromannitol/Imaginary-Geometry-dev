import IGBlueprint.Lib.N78_MocMea
import IGBlueprint.Lib.N78_MomTxt
import IGBlueprint.Lib.N79_1PosInsCvp
import IGBlueprint.Lib.N79_1CloDsc
import IGBlueprint.Lib.N79_1ImageAe
import IGBlueprint.Lib.N79_1RulEdmInn
import IGBlueprint.Lib.N1_2Chart

/-!
# Node 78.1, `InnerStep`: the continuation in one fibre of the seed line

The chart `Fy L y` is a uniformization of the unbounded component `ext L` of the complement of the seed line. In a fibre the continuation is the image of the
boundary line of one word, and `ae_cover` applies in the window `ext L`; the field which the chart makes there is the restriction of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N42_1Fin (fib)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N79_1Pos (discRay Cov ae_cover conf_window)

attribute [-instance] curveTopology

variable {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ}

/-- The argument of the slit chart is a lift. -/
theorem lift_hy (S : Slit L z x e p) : Lift H (hf L) L.hydroArg := by
  have ha := S.hy
  have hbij : BijOn (hf L) H (H \ N29_4Fin.Kf L.halfCut 1) := (N59_2Fin.conf_at ha).2
  have hd : DifferentiableOn ℂ (hf L) H := (N59_2Fin.conf_at ha).1
  have hθ : ∀ w ∈ H, L.hydroArg w = -(N29_4Fin.Lf L.halfCut 1 (hf L w)).im := fun w hw => by
    show -L.halfCut.argDeriv 1 (hf L w) = _
    rw [N59_2Fin.argDeriv_eq_at ha (hbij.mapsTo hw)]
  have hLc : ContinuousOn (fun w => (N29_4Fin.Lf L.halfCut 1 w).im) (H \ N29_4Fin.Kf L.halfCut 1) :=
    Complex.continuous_im.comp_continuousOn (N59_2Fin.canon_at ha).1.1.continuousOn
  refine ⟨((hLc.comp hd.continuousOn hbij.mapsTo).neg).congr hθ, fun w hw => ?_⟩
  rw [hθ w hw]
  have h1 := N59_2Fin.argOf_canon ha (hbij.mapsTo hw)
  have h2 := ((N59_2Fin.mapOut_at ha).1.1.differentiableAt (ha.hull.isOpen.mem_nhds (hbij.mapsTo hw))).hasDerivAt
  have h3 := (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)).hasDerivAt
  have h4 : HasDerivAt (fun w => w) (deriv (N29_4Fin.Gf L.halfCut 1) (hf L w) * deriv (hf L) w) w := by
    refine (h2.comp w h3).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with v hv using (N59_2Fin.Gf_f ha hv).symm
  have h6 : deriv (hf L) w = (deriv (N29_4Fin.Gf L.halfCut 1) (hf L w))⁻¹ := eq_inv_of_mul_eq_one_right (h4.unique (hasDerivAt_id' w))
  rw [h6]
  exact N25_6Fin.argOf_inv h1

/-- The window of the continuation. -/
def eW (S : Slit L z x e p) : Window := ⟨ext L, by rw [← N59_2Fin.ext_eq S.trace_sub]; exact S.hy.hull.isOpen⟩

variable (S : Slit L z x e p) (y : ℝ)
include S

theorem eW_le : eW S ≤ hWin := fun _ hv => (S.ext_sub_H hv).1

theorem ext_chart : Extended (Fy L y) half (onSphere (eW S)) := by
  have him : Fy L y '' half = onSphere (eW S) := Fy_half S y
  have hr : IsRegion half := N1_2.isRegion_half
  have hc := Fy_cont S y
  have hc' := hc.mono subset_closure
  refine ⟨⟨hr, ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (eW S).2, him ▸ hr.2.image _ hc'⟩,
    ⟨fun v hv => him.subset ⟨v, hv, rfl⟩, Fy_inj S y, him.symm.subset⟩, hc', fun v hv _ => ?_⟩, hc⟩
  obtain ⟨v', hv', h⟩ := hv
  have h' : v' = v := OnePoint.coe_injective h
  exact ((Uy_conf S y).hol v (h' ▸ hv')).differentiableAt (QuantumZipper.isOpen_H.mem_nhds (h' ▸ hv'))

theorem lift_chart : Lift H (localCoord (Fy L y)) fun v => L.hydroArg (v + (y : ℂ)) := by
  obtain ⟨h1, h2⟩ := lift_hy S
  refine ⟨h1.comp (by fun_prop) fun v hv => add_mem y hv, fun v hv => ?_⟩
  have e : localCoord (Fy L y) = fun w => hf L (w + (y : ℂ)) := rfl
  rw [e, deriv_comp_add_const]
  exact h2 _ (add_mem y hv)

/-- The chart takes the field to the window and back. -/
theorem back (q : ℝ) (hc : ContinuousOn (my q L y) H) (h : HField) :
    pullAdd (eW S) (localCoord (InverseOn (Fy L y) half)) (fun v => chi q * L.hydroArg (localCoord (InverseOn (Fy L y) half) v + (y : ℂ)))
      (pullAdd hWin (Uy L y) (my q L y) h) = restrictField (eW S) h := by
  obtain ⟨-, C⟩ := conf_window (ext_chart S y).1 (lift_chart S y)
  have hU := Uy_conf S y
  have hb : ContinuousOn (fun v => chi q * L.hydroArg (localCoord (InverseOn (Fy L y) half) v + (y : ℂ))) (points (eW S)) :=
    continuousOn_const.mul ((lift_chart S y).1.comp C.gd.continuousOn C.gmaps)
  refine (N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := eW S) hU.hol hU.inj hU.maps hc C.gd C.gi C.gmaps hb h).trans ?_
  refine (N14_1.pullAdd_congrOn (fun v hv => C.inv.2 hv) (fun v _ => ?_) h).trans (N27_3Fin.pullAdd_self (eW_le S) h)
  show my q L y _ + _ = 0
  unfold my; ring

omit S in
/-- A disc ray reads the field in its disc only. -/
theorem disc_restrict {q : ℝ} {W : Window} (hW : W ≤ hWin) {c u : ℂ} {δ η ε : ℝ} (hη : ball c η ⊆ points W) (h : HField) :
    discRay q c u δ η ε (restrictField W h) = discRay q c u δ η ε h := by
  unfold discRay
  rw [N21_2Fin.restrict_restrict (by change points _ ⊆ points _; rw [N79_1.points_disc]; exact hη) hW]

omit S in
/-- **The continuation runs along disc rays**, in one fibre of the seed line. -/
theorem inner_fib {q : ℝ} {w : Word} {z : ℂ} (hq : flowing q) (hw : w.legal) {h₀ : HField} (F : Fibre q w z h₀) (hG : Goes (arr q w z h₀)) :
    ∀ᵐ h ∂fib (w.field q) (cod q w z) h₀, (contLine q w z h).Simple → ∀ s ∈ Ioo (0:ℝ) 1, (contLine q w z h).run s ∈ half →
      (contLine q w z h).run s ∉ (arr q w z h).stem.trace → N78_Mom.OnRay q h (contLine q w z h) s := by
  obtain ⟨S, hc, hl, hs⟩ := F.goes hG
  obtain ⟨r1, r2⟩ := corner_word hq hw S hG
  set y := cor q w z h₀
  set L := (arr q w z h₀).stem
  set v := contWord q w z h₀
  have hne : (points (eW S)).Nonempty := by
    show (ext L).Nonempty
    rw [← Uy_image S y]; exact N43_1Fin.half_greenian.1.1.image _
  obtain ⟨u, hu, hur⟩ := N79_1Clo.exists_rat_dense (eW S) hne
  have h1 := ae_cover hq r1 (ext_chart S y) (lift_chart S y) (LQGMetric.zbAdmissible_of_subset_H (eW_le S))
    (fun e => N43_1Fin.half_greenian.2.1 (top_le_iff.1 (e ▸ eW_le S))) hu
  have h2 : ∀ᵐ x ∂paired q v, ((graphPath q v x.2).map (Fy L y)).Simple → Cov q (eW S) u
      (pullAdd (eW S) (localCoord (InverseOn (Fy L y) half)) (fun v => chi q * L.hydroArg (localCoord (InverseOn (Fy L y) half) v + (y : ℂ))) x.2)
      ((graphPath q v x.2).map (Fy L y)) := by
    filter_upwards [h1, (N15_6.fieldGraph_graphPath hq.1 r1.1).2] with x a b
    rw [b]; exact a
  have hP := N18_1Fin.isProb_paired hq.1 r1.1
  have h3 := N79_1Image.ae_map_of_standard (f := Prod.snd) measurable_snd.aemeasurable (P := fun g : HField =>
    ((graphPath q v g).map (Fy L y)).Simple → Cov q (eW S) u
      (pullAdd (eW S) (localCoord (InverseOn (Fy L y) half)) (fun v => chi q * L.hydroArg (localCoord (InverseOn (Fy L y) half) v + (y : ℂ))) g)
      ((graphPath q v g).map (Fy L y))) h2
  rw [N4_1.paired_snd' hq.1 r1.1, ← hl] at h3
  filter_upwards [ae_of_ae_map ((Uy_conf S y).meas_pull hc).aemeasurable h3, F.same, hs, chord_fib hq hw F hG] with h a1 ⟨_, a2, a3⟩ ⟨a4, _, _⟩ ⟨a5, a6⟩
  rw [back S y q hc, ← a5] at a1
  have e : contLine q w z h = (chd q w z h).map (Fy L y) := by
    rw [contLine_eq (a3.2 hG), a4, a2]; exact Fy_map S y a6.sub
  rw [e, a2]
  intro hsi s hs hsH hsL
  -- the point is in the window
  have hmem : (((chd q w z h).map (Fy L y)).run s) ∈ Fy L y '' (chd q w z h).trace := by
    rw [← N19_2.trace_map_eq a6.sub (Fy_cont S y)]; exact mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩
  obtain ⟨t, ht, et⟩ := hmem
  obtain ⟨v₀, hv₀, ev₀⟩ := hsH
  have hv₁ : v₀ ∈ ext L := by
    by_cases h5 : t ∈ half
    · have h6 : pt v₀ ∈ pt '' ext L := by rw [← Fy_half S y, ev₀, ← et]; exact mem_image_of_mem _ h5
      obtain ⟨v', h7, h8⟩ := h6
      exact OnePoint.coe_injective h8 ▸ h7
    · exfalso
      rcases Fy_bdry S y (a6.sub ht) h5 with h6 | ⟨w', h6, -, h7⟩
      · exact OnePoint.coe_ne_infty _ (ev₀.trans (et.symm.trans h6))
      · have h8 : v₀ = w' := OnePoint.coe_injective (ev₀.trans (et.symm.trans h6))
        exact h7 ⟨h8 ▸ hv₀, fun h9 => hsL (by rw [← ev₀, h8]; exact h9)⟩
  obtain ⟨i, c, δ, η, ε, k1, k2, k3, k4, k5, a, b, l1, l2, l3, l4, l5⟩ := a1 hsi s hs (ext L) (eW S).2 subset_rfl v₀ hv₁ ev₀.symm
  rw [disc_restrict (eW_le S) ((ball_subset_ball k4.le).trans (ball_subset_closedBall.trans k5))] at l5
  exact ⟨(c, u i, δ, η, ε), ⟨k1, hur i, k2, k3, k4, k5.trans (eW_le S)⟩, a, b, l1, l2, l3, l4, l5⟩

end IGBlueprint.Lib.N78_Mir
