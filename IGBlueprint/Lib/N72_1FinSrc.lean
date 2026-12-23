import IGBlueprint.Lib.N72_1FinTrn
import IGBlueprint.Lib.N72_0FinStp
import IGBlueprint.Lib.N72_8FinKnw
import IGBlueprint.Lib.N29_8PropCoup
import IGBlueprint.Lib.N29_2AngleNormalize

/-!
# Node 72.1: the two source rays at the critical weight

`known_ae`: a maximal ray is a function of the field (from the proof of `maximal_known`). `source_turn`: for `p.r = p.a₀` the angles of the two sides differ by a period
of the seed, so the two source rays are the same path, one sheet apart. `line_turn`: the same for the two lines of the logarithm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N25_1Fin (ExitLaws exitLaws_of)
open IGBlueprint.Lib.N28_2Fin (measurable_moveField around_maps)
open IGBlueprint.Lib.N72_0FinSrc (sourceSeed sourceMean sourceRay sourceVersion_of_a₀ exit_known Cps)
open IGBlueprint.Lib.N72_2Fin (markedLaw)

/-- **A maximal ray is a function of the field** (ADAPTED COPY of the first part of `N72_0FinSrc.maximal_known`). -/
theorem known_ae {p : Seed} (hp : p.good) (hF : ∃ F, PlaneVersion p F) {W : Window} {m : ℂ → ℝ} (hW : properData W m) (hcap : Cps W) :
    ∃ G : Fld W → Ray, ∀ᵐ y ∂maximal p W m, y.1 = G y.2 := by
  have hE : ExitLaws p W m := exitLaws_of N22_1Fin.n22_1_of hp hW
  have h1 : ∀ n, ∃ g : Fld W → RayPath, Measurable g ∧
      ∀ᵐ x ∂exitJoint p m (exhauster W n) W, g x.2 = rayCode x.1 := fun n =>
    exit_known hp hF hW hcap (hE.ex.1 n).1
  choose g hg hge using h1
  have h2 : ∀ n, ∀ᵐ y ∂maximal p W m, rayDecode (g n y.2) = y.1 n := fun n => by
    have a1 := hge n
    have a2 := ae_good (hE.pres _ (hE.ex.1 n).1)
    rw [← (hE.max.2.2 n).2] at a1 a2
    filter_upwards [ae_of_ae_map (hE.max.2.2 n).1 a1, ae_of_ae_map (hE.max.2.2 n).1 a2] with y b1 b2
    rw [b1]; exact rayDecode_rayCode b2
  refine ⟨fun y n => rayDecode (g n y), ?_⟩
  filter_upwards [ae_all_iff.2 h2] with y hy
  exact funext fun n => (hy n).symm

variable {p : ConeProfile}

/-- A turn of the plane by `π` raises the field at the source by a period of the seed. -/
theorem pi_sigma (hp : p.good) (hr : p.r = p.a₀) : π * (sourceSeed p).σ = (sourceSeed p).r := by
  rw [N72_0Fin.seed_r hp, hr]
  show π * chi (dual p.K) = period (dual p.K) / 2
  unfold period
  ring

/-- **At the critical weight the source ray of the opposite side is the same ray, one sheet up.** -/
theorem source_turn (hp : p.good) (hr : p.r = p.a₀) (θ : ℝ) :
    ∀ᵐ h ∂gffLaw dWin (sourceMean p), sourceRay p (θ+π) h = (sourceRay p θ h).addIndex 1 := by
  have hs := N72_0Fin.seed_sector hp hr.ge
  have hd := N26_4Fin.disk_data
  have ht : (dWin : Window) ≠ ⊤ := hd.2.2.2.1
  have hW := N30_2Around.properData_around (θ * (sourceSeed p).σ) N40_2Rep.greenian_dWin ht hd.2.1 (N72_0FinSrc.source_harmonic p) hd.2.2.1
  have hcap : Cps (around dWin 0) := N72_0FinSrc.cps_disk (z := 0) (by rw [N25_6Fin.points_around ht, N40_2Rep.points_dWin])
  have hg := hs.2.2.1
  have hσ := pi_sigma hp hr
  have a1 := N29_8Prop.maximal_of ht (sourceVersion_of_a₀ hp hr.ge θ).2
  have a2 := N29_8Prop.maximal_of ht (sourceVersion_of_a₀ hp hr.ge (θ+π)).2
  have e : (fun w => sourceMean p (w + 0) + (θ+π) * (sourceSeed p).σ) = fun w => (sourceMean p (w + 0) + θ * (sourceSeed p).σ) + (sourceSeed p).r := by
    funext w; rw [← hσ]; ring
  rw [e] at a2
  have hF : ∃ F, PlaneVersion (sourceSeed p) F := N72_0FinSrc.plane_version (N72_0FinSrc.dual_pos hp.1) hg.2
  obtain ⟨G, hG⟩ := known_ae hg hF (N29_8Prop.properData_add hW (sourceSeed p).r) hcap
  have b2 := hG
  rw [← a2.2] at b2
  rw [maximal_turn hg hW, ← a1.2] at hG
  have hT : Measurable fun x : MaxPair (around dWin 0) => ((x.1.addIndex 1, shift x.2 (sourceSeed p).r) : MaxPair (around dWin 0)) :=
    ((PlaneTurn.measurable_ray_addIndex 1).comp measurable_fst).prodMk ((N25_2.measurable_add_fld _).comp measurable_snd)
  filter_upwards [ae_of_ae_map a1.1 (ae_of_ae_map hT.aemeasurable hG), ae_of_ae_map a2.1 b2] with h h1 h2
  dsimp only [id] at h1 h2
  rw [h1, h2]
  refine congrArg G ?_
  rw [← N29_12Fin.move_shift around_maps, N29_8Prop.moveField_shift around_maps]
  congr 1
  rw [← hσ]; ring

/-- **The two lines of the logarithm, one sheet apart.** -/
theorem line_turn (hp : p.good) (hr : p.r = p.a₀) (θ : ℝ) :
    ∀ᵐ x ∂markedLaw p, ∀ t, (N72_0Fin.sourceLine p (θ+π) x).pos t = (N72_0Fin.sourceLine p θ x).pos t + fullTurn * Complex.I := by
  have h := source_turn hp hr θ
  have hmn : AEMeasurable (fun x : DiskPair => -x.2) (markedLaw p) := (N72_0Fin.Ltc.meas_neg.comp measurable_snd).aemeasurable
  rw [← N72_0Fin.neg_field hp (N72_8Fin.low hp hr.ge)] at h
  filter_upwards [ae_of_ae_map hmn h] with x hx t
  have hs := N72_0Fin.seed_sector hp hr.ge
  have hσ : (sourceSeed p).σ ≠ 0 := fun h0 => by
    have h1 := pi_sigma hp hr
    rw [h0, mul_zero, N72_0Fin.seed_r hp] at h1
    exact (N72_0FinSrc.r_pos_of_a₀ hp.1 hr.ge).ne h1
  have h2 := N29_2.logLine_reindex hσ (around dWin 0) (sourceRay p θ (-x.2)) θ 0 1
  have h3 : θ + ((1 : ℤ) : ℝ) * ((sourceSeed p).r / (sourceSeed p).σ) = θ + π := by
    rw [← pi_sigma hp hr]; push_cast; field_simp
  rw [h3, ← hx] at h2
  unfold N72_0Fin.sourceLine
  rw [h2]
  show deck (1+0) (Ray.logPath _ _ t) = deck 0 (Ray.logPath _ _ t) + _
  unfold deck; push_cast; ring

end IGBlueprint.Lib.N72_1Fin
