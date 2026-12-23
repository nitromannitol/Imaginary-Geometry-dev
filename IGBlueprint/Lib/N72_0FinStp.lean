import IGBlueprint.Lib.N72_0FinDefs
import IGBlueprint.Lib.N72_0FinGrm
import IGBlueprint.Lib.N72_0FinCtc
import IGBlueprint.Lib.N72_0FinNcc
import IGBlueprint.Lib.N72_0FinSrc
import IGBlueprint.Lib.N72_0FinSrv
import IGBlueprint.Lib.N72_2FinFoX

/-!
# Node 72.0: the proofs of the steps

`seed_sector`, `kap_eq`: the seed of the source rays satisfies the hypotheses of `germ_ae` for the marked word. `mean_marked`, `neg_field`: minus the field of the
marked law has the law of the field of the source rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (liftC Is)
open IGBlueprint.Lib.N72_2Fin (Before Stm72_2 marked_legal marked_total first last)
open IGBlueprint.Lib.N72_2Fin.Fo (marked_turn)
open IGBlueprint.Lib.N72_0FinSrc (dual_pos seed_good_iff r_pos_of_a₀ sourceVersion_of_a₀ lam_dual_pos)
open IGBlueprint.Lib.N72_0Fin.Bas (Base avoid_low)
open IGBlueprint.Lib.N72_0Fin.Loj (kap)
open IGBlueprint.Lib.N72_0Fin.Ltc (kp)
open IGBlueprint.Lib.N72_0Fin.Vis (OneMark sB sO s_ob sO_disk sO_top sB_ball)

variable {p : ConeProfile}

theorem seed_r (hp : p.good) : (sourceSeed p).r = p.r := by
  have := lam_dual_pos hp.1
  show (p.r / lam (dual p.K) - 2 + 2) * lam (dual p.K) = p.r
  field_simp; ring

theorem seed_sector (hp : p.good) (hr : p.a₀ ≤ p.r) : (sourceSeed p).sector p.K :=
  ⟨hp.1, rfl, (seed_good_iff hp.1).2 (r_pos_of_a₀ hp.1 hr), by rw [seed_r hp]; exact hr⟩

theorem seed_ρ (hp : p.good) : ((sourceSeed p).exteriorSeed p.K).ρ = p.c := by
  show (sourceSeed p).r / lam p.K - 2 = _
  rw [seed_r hp]; rfl

theorem chi_dual {K : ℝ} (hK : 0 < K) : chi (dual K) = -chi K := by
  have h := Real.sqrt_pos.2 hK
  have e : √(dual K) = 4 / √K := by
    unfold dual
    rw [Real.sqrt_div (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  show 2 / √(dual K) - √(dual K) / 2 = -(2 / √K - √K / 2)
  rw [e]; field_simp; ring

theorem kap_eq (hp : p.good) : kap p.K p.C (markedWord p) = kp p.K (sourceSeed p) := by
  have hK : 0 < p.K := by linarith [hp.1]
  have h := Real.sqrt_pos.2 hK
  unfold kap kp
  rw [seed_ρ hp]
  have e : ∑ i, (markedWord p).ρ i * (markedWord p).offset i = 0 := Finset.sum_eq_zero fun i _ => by rw [marked_turn, mul_zero]
  rw [e]
  show 3 * period (dual p.K) / 4 + p.c * (π / √p.K) / 2 + 0 / _ = π * chi p.K / 2 - ((sourceSeed p).exteriorSeed p.K).ρ * π / (2 * √p.K) + period (dual p.K) + _
  rw [seed_ρ hp]
  unfold period
  rw [chi_dual hK]
  field_simp; ring

/-- The two marks of weight zero do not change the mean. -/
theorem mean_marked (p : ConeProfile) (K C : ℝ) (z : ℂ) : (markedWord p).harmonic K C z = p.circular.harmonic K C z := by
  have key : ∀ G : ℝ → ℝ → ℝ, (∀ x, G x 0 = 0) → ∑ i, G ((markedWord p).v i) ((markedWord p).ρ i) = ∑ i, G (p.circular.v i) (p.circular.ρ i) := fun G hG => by
    have h1 : ∀ a : CircleWord, ∑ i, G (a.v i) (a.ρ i) = (a.data.map fun d => G d.1 d.2.1).sum := fun a =>
      Fin.sum_univ_fun_getElem a.data (fun d => G d.1 d.2.1)
    rw [h1, h1]
    simp [markedWord, hG]
  have h1 := key (fun x ρ => ρ * x) fun x => zero_mul _
  have h2 := key (fun x ρ => ρ / √K * (1 - z * cis (-x)).arg) fun x => by simp
  unfold CircleWord.harmonic
  rw [h1, h2]; rfl

/-- **Minus the field of the marked law is the field of the source rays.** -/
theorem neg_field (hp : p.good) (hc : -2 < p.c) : (markedLaw p).map (fun x => -x.2) = gffLaw dWin (sourceMean p) := by
  have hL := (N35_2Fin.diskK_spec p.K (-p.b) p.C (by linarith [hp.1])).2 (markedWord p) (marked_legal hp hc).1
  have h1 : (markedLaw p).map Prod.snd = gffLaw dWin ((markedWord p).harmonic p.K p.C) := hL.1.2
  have hcont : ContinuousOn ((markedWord p).harmonic p.K p.C) (points dWin) := by
    rw [N40_2Rep.points_dWin]; exact (N21_1.harmonic_harmonic _ p.K p.C).continuousOn
  have h2 : (markedLaw p).map (fun x => -x.2) = ((markedLaw p).map Prod.snd).map fun T => -T :=
    (Measure.map_map Ltc.meas_neg measurable_snd).symm
  rw [h2, h1, N34_5FinDsk.neg_law N31_1Fin.dwin_adm hcont]
  exact congrArg _ (funext fun z => by rw [mean_marked]; rfl)

/-- **`BaseStep`.** -/
theorem baseStep (h72 : Stm72_2) : BaseStep := fun _ hp hc => Bas.base h72 hp hc

/-- **`GermStep`.** -/
theorem germStep (h72 : Stm72_2) (H : ∀ (K : ℝ) (q : Seed), q.sector K → OneMark K q) : GermStep := by
  intro p hp hr hc
  have hs := seed_sector hp hr
  have hc' := avoid_low hp hc
  have hd := N26_4Fin.disk_data
  obtain ⟨c, h1, h2, h3⟩ := Ltc.germ_ae hs (H _ _ hs) h72 (by rw [seed_ρ hp]; exact hc)
  have h4 := h3 (markedWord p) p.C (marked_legal hp hc') (by rw [marked_total, seed_ρ hp]) (kap_eq hp)
  have hm : properData dWin (sourceMean p) := ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, N72_0FinSrc.source_harmonic p⟩
  have hP : IsProbabilityMeasure (gffLaw dWin (sourceMean p)) := N25_2.isProbabilityMeasure_gffLaw hm.1.2 (N24_3Fin.harm_loc hm.2.2.2.2)
  have hO : ∀ n (m : ℂ → ℝ), N27_3K8.Ob (.proper dWin m) 0 (sB n) (sO n) := fun n m => s_ob n (b := .proper dWin m) (sO_disk n)
  have hfit : (Background.proper dWin (sourceMean p)).fits (sourceSeed p) := ⟨.inl ⟨hm.1, hm.2.2.2.1, hm.2.2.2.2, rfl⟩, hm.2.1, fun h => absurd h hm.2.2.2.1⟩
  have hlaw : (Background.proper dWin (sourceMean p)).law = gffLaw dWin (sourceMean p) := ite_eq_right hm.2.2.2.1
  have h5 : ∀ᵐ φ ∂gffLaw dWin (sourceMean p), ∀ n (s : Side), ∀ t ≤ (N22_1Fin.rayDecode (c n s (restrictField (sO n) φ))).exitTime (sB n),
      Ray.live (around dWin 0) (sourceRay p (s.θ+π) φ) t ∧
      Ray.logPath (around dWin 0) (sourceRay p (s.θ+π) φ) t = (N22_1Fin.rayDecode (c n s (restrictField (sO n) φ))).tipLog t :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun s => Loc.read_line hs.2.2.1 (h1 n s) (Ω := DiskField) (P := gffLaw dWin (sourceMean p)) (b := .proper dWin (sourceMean p)) hfit
      (h := id) ⟨aemeasurable_id, Measure.map_id.trans hlaw.symm⟩ (sourceVersion_of_a₀ hp hr _).2 (hO n _)
  have h6 : p.K < 8 → ∀ᵐ φ ∂gffLaw dWin (sourceMean p), ∀ n, Vis.Meets (c n) (sB n) (restrictField (sO n) φ) := fun hK =>
    ae_all_iff.2 fun n => Vis.lines_meet hs hK (hO n) (s_ob n (b := .plane _) (sO_top n)) (sO_disk n) (sB_ball n) (h1 n) (h2 n) hm
  have h7 : ∀ᵐ φ ∂gffLaw dWin (sourceMean p), p.K < 8 → ∀ n, Vis.Meets (c n) (sB n) (restrictField (sO n) φ) := by
    by_cases hK : p.K < 8
    · filter_upwards [h6 hK] with φ h _ using h
    · exact ae_of_all _ fun _ h => absurd h hK
  have hmn : AEMeasurable (fun x : DiskPair => -x.2) (markedLaw p) := (Ltc.meas_neg.comp measurable_snd).aemeasurable
  rw [← neg_field hp hc'] at h5 h7
  filter_upwards [h4, ae_of_ae_map hmn h5, ae_of_ae_map hmn h7] with x x4 x5 x7 hB Z hZ
  obtain ⟨n, hn⟩ := x4 hB.whole hB.gen hB.late ⟨first p, last p, hB.span⟩
  exact ⟨Grm.germs_of hB.whole hB.gen hB.start hZ (h2 n) hn (x5 n), fun hK => Ban.near_of hB.whole hB.gen hZ hn (x7 hK n)⟩

/-- **`CutStep`.** -/
theorem cutStep (h44 : N44_3Fin.Statement) : CutStep := by
  intro p hp hc hK
  filter_upwards [Ncu.late_meet h44 hK (marked_legal hp (avoid_low hp hc)) (-p.b) p.C] with x hx hB
  obtain ⟨T, hT⟩ := hB.late
  exact ⟨T, hx T hT⟩

/-- **`ShapeStep`.** -/
theorem shapeStep : ShapeStep := fun p _ _ x _ hx hB hZ hN => (Ban.shape_of p x.2 hB.whole hB.gen hB.start (Lat.dns_of hx hB) hZ hN).1

/-- **`LateStep`.** -/
theorem lateStep : LateStep := fun _ _ _ _ _ hx hB hZ hN => Lat.late_of hx hB hZ hN

end IGBlueprint.Lib.N72_0Fin
