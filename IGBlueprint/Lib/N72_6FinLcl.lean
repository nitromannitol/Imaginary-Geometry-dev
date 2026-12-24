import IGBlueprint.Lib.N72_6FinLclCod
import IGBlueprint.Lib.N72_6FinLclRim
import IGBlueprint.Lib.N72_6FinLclGro
import IGBlueprint.Lib.N72_0FinStp
import IGBlueprint.Lib.N27_3K1Ker
import IGBlueprint.Lib.N21_1DiskCovLinear

/-!
# Node 72.6: the field in the disc given the banks (`LocalStep`)

`around_of`: for every good `p` with `-2 < p.c`, no condition `p.c < avoid p.K`: if the chosen pair of banks has its shape and is measurable, and its exits
are local (the fourth clause of 72.8, `N72_8Fin.ExitClause p`), then the field given the banks and its mean is a free field around the mean on what the
projected banks leave open. The proof is that of `N66_1Fin.localStep` with a rim at the circle in place of the strip at the real line.

`localStep`: the part `LocalStep` of 72.6, from the inputs of the first half and `Exits72_8`, the fourth clause of 72.8.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (Reg fdProper)
open IGBlueprint.Lib.N66_1Fin (Star)
open IGBlueprint.Lib.N72_3Fin (Fit)

variable {p : ConeProfile}

namespace Lcl

/-- The mean of the field of the pair. -/
def mn (p : ConeProfile) : ℂ → ℝ := (markedWord p).harmonic p.K p.C

theorem mn_harm (p : ConeProfile) : Harmonic (points dWin) (mn p) := by
  rw [pts_disc]; exact N21_1.harmonic_harmonic _ _ _

theorem mn_bdd (p : ConeProfile) : ∃ B, ∀ z ∈ points dWin, |mn p z| ≤ B := by
  have h1 : ∀ (c : ℝ) (v : ℂ), |c * v.arg| ≤ |c| * π := fun c v => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi v) (abs_nonneg c)
  let a := markedWord p
  refine ⟨|p.C - (a.w + (∑ i, a.ρ i * a.v i)/2)/√p.K| + |2/√p.K| * π + ∑ i, |a.ρ i/√p.K| * π, fun z _ => ?_⟩
  show |p.C - (a.w + (∑ i, a.ρ i * a.v i)/2)/√p.K - 2/√p.K * (1-z*cis (-a.w)).arg - ∑ i, a.ρ i/√p.K * (1-z*cis (-a.v i)).arg| ≤ _
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (h1 _ _))) ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 _ _)

/-- The field of the pair is a free field in the disc. -/
theorem fld_gff (hp : p.good) (hc : -2 < p.c) : GFF (markedLaw p) (fun x : DiskPair => x.2) (mn p) := by
  have hL := (N35_2Fin.diskK_spec p.K (-p.b) p.C (by linarith [hp.1])).2 (markedWord p) (N72_2Fin.marked_legal hp hc).1
  have h1 : (markedLaw p).map (fun x : DiskPair => x.2) = gffLaw dWin (mn p) := hL.1.2
  have hl := N24_3Fin.harm_loc (mn_harm p)
  have h2 := N25_2.gff_gffLaw N31_1Fin.dwin_adm hl
  have hP : IsProbabilityMeasure (markedLaw p) := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).1 (by rw [h1]; exact h2.1)
  exact N22_1Fin.gff_map hl h2 hP measurable_snd (by rw [h1]; exact Measure.map_id.symm)

/-- The mean of `GreenGiven` in the disc is the conditional mean. -/
theorem cond_mean {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h M : Ω → DiskField}
    {A : Ω → Set ℂ} (hG : GreenGiven P G h M A) (hA : ∀ᵐ ω ∂P, IsOpen (A ω) ∧ A ω ⊆ D) (Φ : DiskTest) (hint : Integrable (fun ω => h ω Φ) P) :
    P[fun ω => h ω Φ | G] =ᵐ[P] fun ω => M ω Φ := by
  refine InteractingSLE.Coupling.MartMeans.condExp_ae_eq_of_condCharFun (𝒢 := G) (v := fun ω => greenCov (A ω) Φ Φ) hint fun c => ?_
  have e : (fun ω => Complex.exp (Complex.I * ((c * h ω Φ : ℝ) : ℂ))) = fun ω => cis (h ω (c • Φ)) := by
    funext ω
    rw [map_smul, smul_eq_mul]; unfold cis; rw [mul_comm]
  rw [e]
  filter_upwards [hG.2.2 (c • Φ), hA] with ω h1 h2
  rw [h1]
  unfold charGaussian
  have hv : greenCov (A ω) ⇑(c • Φ) ⇑(c • Φ) = c ^ 2 * greenCov (A ω) Φ Φ := by
    rw [N21_1Pair.disk_greenCov_smul_left h2.1 h2.2, N21_1Pair.disk_greenCov_smul_right h2.1 h2.2]; ring
  rw [map_smul, smul_eq_mul, hv]
  congr 1
  push_cast
  ring

/-- **The field given the banks**, for every `p`. -/
theorem around_of (hp : p.good) (hc : -2 < p.c) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hZ : AEMeasurable (banks p) (markedLaw p))
    (hE : N72_8Fin.ExitClause p) : ∃ T, Around p T := by
  set P := markedLaw p with hP
  set Z := banks p with hZd
  set h : DiskPair → DiskField := fun x => x.2 with hh
  have hG : GFF P h (mn p) := fld_gff hp hc
  have hPp : IsProbabilityMeasure P := hG.1
  have hm := mn_harm p
  have hT : ∀ᵐ x ∂P, ∀ s, N66_1Fin.Arm Complex.I (Z x s) := hS.mono fun x hx => arm_of hx
  obtain ⟨q, hq, hq'⟩ := exists_pr
  let A : DiskPair → Window := fun x => offW dWin fun s => q (Z x s)
  have hA : ∀ᵐ x ∂P, points (A x) = D \ ctr (Z x) := by
    filter_upwards [hT] with x hx
    show points dWin \ N66_1Fin.sh (fun s => q (Z x s)) = _
    rw [pts_disc, ctr_sh hx]; congr 2; funext s; exact hq' _ (hx s)
  have rd : Recovers P Z A := by
    refine ⟨hZ, fun Y => offW dWin fun s => q (Y s), (meas_offW dWin).comp ?_, ae_of_all _ fun _ => rfl⟩
    exact Measurable.of_eval fun s => hq.comp (measurable_pi_apply s)
  let F := fdProper (P := P) (h := h) N40_2Rep.greenian_dWin hm hG
  have hst : Star F Z A := by
    refine star_of_rim F rd fun Q O hQ hQD hO hs B hB => ?_
    refine N25_1Fin.known_congr ?_ (known_banks hE hT hQ hQD hO hs hB)
    filter_upwards [hA] with x hx
    show (points dWin \ points (A x) ⊆ points O ∧ _) ↔ _
    rw [hx, pts_disc, Set.sdiff_sdiff_right_self]
  have hr : Reg (.proper dWin (mn p)) P A := ⟨ae_of_all _ fun x z hz => hz.1, ae_of_all _ fun x =>
    InteractingSLE.GFF.zbAdmissible_mono (fun z hz => hz.1) N31_1Fin.dwin_adm⟩
  obtain ⟨M, hM⟩ := N66_1Fin.exists_germMean' F (Or.inl ⟨rfl, rfl⟩) rd hst hr
  have hSM : SplitMean (.proper dWin (mn p)) P (readSigma P fun x => (Z x, M x)) h A M := hM.2
  have hle := N30_2Ker.readSigma_le (P := P) (fun x => (Z x, M x))
  obtain ⟨-, -, -, hg⟩ := N27_3K1.green_of_split hle hG.2.1.aemeasurable hSM
  have hg' : GreenGiven P (readSigma P fun x => (Z x, M x)) h M fun x => D \ ctr (Z x) := by
    refine ⟨hg.1, hg.2.1, fun φ => (hg.2.2 φ).trans ?_⟩
    filter_upwards [hA] with x hx
    show charGaussian _ (greenCov (points (A x)) φ φ) = _
    rw [hx]
  have hharm : ∀ᵐ x ∂P, HarmonicDist (M x) (D \ ctr (Z x)) := by
    filter_upwards [hA, hSM.2.2.2.1] with x h1 h2; rw [← h1]; exact h2
  refine ⟨M, hg', hharm, ?_⟩
  have hC : N26_2.ConditionalField (readSigma P fun x => (Z x, M x)) P h M := ⟨hle, ⟨hg'.1, hg'.2.1⟩, fun φ =>
    cond_mean hg' (hS.mono fun x hx => ⟨ctr_open hx, sdiff_subset⟩) φ (N26_1Fin.gff_integrable hG φ)⟩
  have h1 := grow_closed (readSigma P fun x => (Z x, M x)) (K := fun x => ctr (Z x)) N40_2Rep.greenian_dWin hm hG hC (by
    filter_upwards [hS, hharm] with x h1 h2
    exact ⟨ctr_closed h1, by rw [pts_disc]; exact h2⟩)
  filter_upwards [h1] with x hx
  have h2 := hx (by rw [pts_disc]; exact Metric.isBounded_ball) (mn_bdd p)
  have e : frontier D = circle := frontier_ball (0 : ℂ) one_ne_zero
  rw [pts_disc, e] at h2
  exact h2

end Lcl

/-- **The input from 72.8**: its fourth clause, the locality of the exits (with a measurable map for each window). -/
def Exits72_8 : Prop := ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → N72_8Fin.ExitClause p

/-- **`LocalStep`**, from the inputs of the first half and the locality of the exits. -/
theorem localStep (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4)
    (h25 : N43_2Fin.R25.Repaired25_6) (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
    (h8 : Exits72_8) : LocalStep := by
  have h72 := N72_2Fin.n72_2_of h42
  have hu := N72_3Fin.used_of h72
  have hO := N72_3Fin.oldStep_of (N72_3Fin.soundStep_of hu) (N72_3Fin.denseStep_of h72 hu) (N72_3Fin.bandStep_of hu N72_3Fin.lapStep) N72_3Fin.nullStep
  have hRo := N72_3Fin.Roo.rootStep_of hs h2 h3 h4 h25 h35 h42 h46 N72_3Fin.Cfg.cfgStep
  intro p hp hZ
  exact Lcl.around_of hp.1 (N72_3Fin.low hp) ((seamed (N72_2Fin.legal_of_42 h42) N72_3Fin.used72 hO hRo p hp).mono fun x hx => hx.1) hZ (h8 p hp.1 hp.2.1)

end IGBlueprint.Lib.N72_6Fin
