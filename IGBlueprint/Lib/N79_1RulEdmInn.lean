import IGBlueprint.Lib.N79_1RulEdmDet
import IGBlueprint.Lib.N79_1PosInsCvp
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.N9_3_OpenImage

/-!
# `EdgeMeanStep`: a flow line of a half-plane field is locally a disc ray

`ae_inner`: near each time at which it is in the open half-plane, a line is a piece of a disc ray of the field with the angle of the line.
`ae_rays`: two such disc rays do not branch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Edm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Pos (discRay Cov ae_cover conf_window reads_epsilon)
open IGBlueprint.Lib.N79_1Nest (NoBranch part_one)

attribute [-instance] curveTopology

variable {k : ℝ} {b : Steps} {x θ : ℝ}

theorem real_shift (x : ℝ) : BijOn (fun z : ℂ => z + (x:ℂ)) H H := by
  refine ⟨fun z hz => ?_, fun a _ b _ h => add_right_cancel h, fun z hz => ⟨z - x, ?_, sub_add_cancel z _⟩⟩
  · have h : 0 < z.im := hz
    show 0 < (z + x).im; simpa using h
  · have h : 0 < z.im := hz
    show 0 < (z - x).im; simpa using h

theorem extended_translate (x : ℝ) : Extended (translate (x:ℂ)) half (onSphere hWin) := by
  have hr : IsRegion half := N9_3.isRegion_half
  refine ⟨⟨hr, hr, ⟨?_, ?_, ?_⟩, (N30_2Trace.continuous_translate _).continuousOn, fun z _ _ => ?_⟩, (N30_2Trace.continuous_translate _).continuousOn⟩
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z + x, (real_shift x).mapsTo hz, rfl⟩
  · exact (HalfDiscLine.translate_injective _).injOn
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := (real_shift x).surjOn hz
    exact ⟨pt w, ⟨w, hw, rfl⟩, congrArg pt e⟩
  · exact (differentiable_id.add_const (x:ℂ)) z

theorem lift_translate (x : ℝ) : Lift H (localCoord (translate (x:ℂ))) fun _ => 0 := by
  refine ⟨continuousOn_const, fun z _ => ?_⟩
  have e : localCoord (translate (x:ℂ)) = fun w => w + (x:ℂ) := rfl
  rw [e, deriv_add_const, deriv_id'']
  simp [ArgOf, cis]

/-- **The inner cover.** -/
theorem ae_inner (hk : flowing k) (hb : b.valid) (hr : (b.word k x θ).ready) {z : ℕ → ℂ} (hz : denseList hWin z) :
    ∀ᵐ g ∂b.law, (b.line k x θ g).Simple → Cov k hWin z (shift g (θ * chi k)) (b.line k x θ g) := by
  have h1 := ae_cover hk hr (extended_translate x) (lift_translate x) N4_1.hWin_adm' N43_1Fin.half_greenian.2.1 hz
  set w := b.word k x θ with hw
  set G := localCoord (InverseOn (translate (x:ℂ)) half) with hG
  have hP := N18_1Fin.isProb_paired hk.1 hr.1
  have h2 : ∀ᵐ q ∂paired k w, ((graphPath k w q.2).map (translate (x:ℂ))).Simple →
      Cov k hWin z (pullAdd hWin G (fun v => chi k * 0) q.2) ((graphPath k w q.2).map (translate (x:ℂ))) := by
    filter_upwards [h1, (N15_6.fieldGraph_graphPath hk.1 hr.1).2] with q h3 h4
    rw [h4]; exact h3
  have h3 := N79_1Image.ae_map_of_standard (f := Prod.snd) measurable_snd.aemeasurable (P := fun q : HField =>
    ((graphPath k w q).map (translate (x:ℂ))).Simple → Cov k hWin z (pullAdd hWin G (fun v => chi k * 0) q)
      ((graphPath k w q).map (translate (x:ℂ)))) h2
  have hl := N79_1Clo.moved_law hk hb hr
  rw [N4_1.paired_snd' hk.1 hr.1, ← hl.2] at h3
  obtain ⟨-, C⟩ := conf_window (W := hWin) (extended_translate x).1 (lift_translate x)
  filter_upwards [ae_of_ae_map hl.1 h3] with g h4 h5
  have h6 := h4 h5
  have e : pullAdd hWin G (fun _ => chi k * 0) (pullAdd hWin (fun z => z + (x:ℂ)) (fun _ => θ * chi k) g) = shift g (θ * chi k) := by
    refine (N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := fun z => z + (x:ℂ)) (g := G) (a := fun _ => θ * chi k)
      (b := fun _ => chi k * 0) (by fun_prop) (real_shift x).injOn (real_shift x).mapsTo continuousOn_const C.gd C.gi C.gmaps continuousOn_const g).trans ?_
    refine (N14_1.pullAdd_congrOn (fun v hv => C.inv.2 hv) (fun v _ => ?_) g).trans (N27_1.Q025.Items.Transfer.pullAdd_shift g _)
    simp
  rw [e] at h6
  exact h6

/-- **Two disc rays do not branch.** -/
theorem ae_rays (hk : flowing k) (hb : b.valid) (t : ℝ) {c z c' z' : ℂ} {δ η ε δ' η' ε' : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η) (h2 : η < ε)
    (hs : ball c ε ⊆ H) (hz' : z' ∈ ball c' δ') (h1' : δ' < η') (h2' : η' < ε') (hs' : ball c' ε' ⊆ H) :
    ∀ᵐ g ∂b.law, ∀ u v u' v' : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 ≤ u' → u' < v' → v' ≤ 1 →
      ((discRay k c z δ η ε (shift g t)).part u v).Simple → ((discRay k c' z' δ' η' ε' (shift g t)).part u' v').Simple →
        NoBranch ((discRay k c z δ η ε (shift g t)).part u v) ((discRay k c' z' δ' η' ε' (shift g t)).part u' v') := by
  have key : ∀ {c z : ℂ} {δ η ε : ℝ}, η < ε → ball c ε ⊆ H → ∀ g : HField, discRay k c z δ η ε (shift g t) =
      (Classical.epsilon (N79_1Angle.Reads k (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z)
        (moveField (around (win (ball c η)) z) z t (pullAdd (win (ball c η)) (fun w => w) (fun _ => 0) g))).map (translate z) := fun {c z δ η ε} h hs g => by
    have hV : win (ball c η) ≤ hWin := by
      change points _ ⊆ points _
      rw [N79_1.points_disc]; exact (ball_subset_ball h.le).trans hs
    unfold discRay
    rw [N27_3Fin.pullAdd_self hV, N29_12Fin.restrict_shift hV, N43_1Fin.move_const (fun v hv => N25_1Fin.mem_around.1 hv) _ t]
  have h3 := N79_1Angle.ae_noBranch_annulus hk t (N := hWin) N4_1.hWin_adm' (m := b.mean) (β := fun _ => 0) (φ := fun w => w) (N25_6Fin.mean_spec hb).1
    hz h1 h2 hz' h1' h2' differentiableOn_id differentiableOn_id (injOn_id _) (injOn_id _) (fun _ => injOn_id _) hs hs'
    (fun _ _ => InnerProductSpace.harmonicAt_const 0) (fun _ _ => InnerProductSpace.harmonicAt_const 0) (reads_epsilon hk hz h1 h2) (reads_epsilon hk hz' h1' h2')
  filter_upwards [h3] with g h4
  rw [key h2 hs, key h2' hs']
  exact h4

/-- A disc ray of the restricted field. -/
theorem rayAt_restrict {p : PairParameters} {j : Bool} {c ε : ℝ} {a z : ℂ} {δ η e : ℝ} (h : ball a η ⊆ points (AnnularCut.halfDisc c ε)) (g : HField) :
    rayAt p j a z δ η e (restrictField (AnnularCut.halfDisc c ε) g) = discRay p.q a z δ η e (shift g (AnnularCut.pathAngle p j * chi p.q)) := by
  have hV : win (ball a η) ≤ AnnularCut.halfDisc c ε := by
    change points _ ⊆ points _
    rw [N79_1.points_disc]; exact h
  have hW := N79_1Clo.halfDisc_le c ε
  unfold rayAt discRay
  rw [N29_12Fin.restrict_shift hV, N29_12Fin.restrict_shift (hV.trans hW), N43_1Fin.restrict_restrict hV hW]

end IGBlueprint.Lib.N79_1Edm
