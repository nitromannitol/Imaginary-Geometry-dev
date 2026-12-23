import IGBlueprint.Lib.N57_2FinInA

/-!
# Node 57.2, `InRootStep`: the kernel at a full fusion is a turned copy of the kernel of the root

`kernel_ae`: the image of a disk kernel (`N36_2Fin.Rad.kernel_image`), where the rules of the map hold for almost every path only. `ker_col`:
the kernel at the word of a full fusion. `fuse_root`: under this kernel the path is the turned branch of the root word to `i`, which is read
from the unsigned field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N21_1Parts (termRead termCov radSum)
open IGBlueprint.Lib.N36_2Fin.Rad (rt rot meas_rot rot_apply against_rt against_congr bij_turn cis_add green_rt)

section Ker

variable {q β θ C C' d : ℝ} {a b : CircleWord} {ψ : Radial → Radial}

/-- The rules of the map at one path. -/
structure TurnAt (q β θ : ℝ) (a b : CircleWord) (ψ : Radial → Radial) (r : Radial) : Prop where
  inn : ∀ t, (ψ r).innovation b q β t = r.innovation a q β t
  poi : ∀ t w, (ψ r).poisson t w = r.poisson t (cis (-θ) * w)
  life : (ψ r).life = r.life

/-- The rules of the map at almost every path. -/
structure TurnsAe (q β θ : ℝ) (a b : CircleWord) (ψ : Radial → Radial) : Prop where
  meas : Measurable ψ
  law : radial q (β / Real.sqrt q) b = (radial q (β / Real.sqrt q) a).map ψ
  pt : ∀ᵐ r ∂radial q (β / Real.sqrt q) a, TurnAt q β θ a b ψ r

theorem TurnAt.against {r : Radial} (T : TurnAt q β θ a b ψ r) (t : ℝ≥0) (φ : DiskTest) :
    against ((ψ r).poisson t) φ = IGBlueprint.against (r.poisson t) (rt (-θ) φ) := by
  rw [against_rt]
  congr 1; funext w; exact T.poi t w

theorem TurnAt.cov {r : Radial} (T : TurnAt q β θ a b ψ r) (φ : DiskTest) : termCov (ψ r) φ = termCov r (rt (-θ) φ) := by
  unfold termCov
  simp only [T.against, T.life, green_rt]

theorem TurnAt.sum {r : Radial} (T : TurnAt q β θ a b ψ r) (φ : DiskTest) (n : ℕ) :
    radSum q β b Radial.life φ n (ψ r) = radSum q β a Radial.life (rt (-θ) φ) n r := by
  unfold radSum predictableSum
  simp only [T.against, T.life, T.inn]

/-- **The image of the disk kernel** (`N36_2Fin.Rad.kernel_image` with exceptional paths). -/
theorem kernel_ae (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) (hb : b.ordered) (hk' : ¬b.killed) (T : TurnsAe q β θ a b ψ)
    (hh : ∀ w ∈ D, b.harmonic q C' w = a.harmonic q C (cis (-θ) * w) + d) :
    diskK q β C' b = (diskK q β C a).map fun x => (ψ x.1, rot (-θ) d x.2) := by
  obtain ⟨P, hP⟩ := N21_1Parts.exists_diskTerminal (b := β) (C := C) hq ha hk
  obtain ⟨Q, hQ⟩ := N21_1Parts.exists_diskTerminal (b := β) (C := C') hq hb hk'
  rw [RepDisk.diskK_eq_terminal hq ha hk hP]
  have hΦ : Measurable fun x : DiskPair => (ψ x.1, rot (-θ) d x.2) :=
    (T.meas.comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  refine RepDisk.diskK_eq_terminal hq hb hk' ⟨?_, fun φ => ?_⟩
  · rw [Measure.map_map measurable_fst hΦ, T.law, ← hP.1, Measure.map_map T.meas measurable_fst]; rfl
  obtain ⟨J, hJ, hJc⟩ := hP.2 (rt (-θ) φ)
  obtain ⟨J', hJ', -⟩ := hQ.2 φ
  have hc : ∀ᵐ r ∂radial q (β / Real.sqrt q) a, r ∈ N21_3.Cset ∧ TurnAt q β θ a b ψ r := (RepDisk.ae_cont hq ha).and T.pt
  have hJJ : ∀ᵐ r ∂radial q (β / Real.sqrt q) a, J' (ψ r) = J r := by
    have h3 : TendstoInMeasure (radial q (β / Real.sqrt q) a) (radSum q β a Radial.life (rt (-θ) φ)) atTop fun r => J' (ψ r) := by
      intro e he
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hJ'.2 e he) (fun _ => zero_le) fun n => ?_
      rw [T.law]
      refine (measure_mono_ae ?_).trans (Measure.le_map_apply T.meas.aemeasurable _)
      filter_upwards [hc] with r hrc hr
      show _ ≤ edist (radSum q β b Radial.life φ n (ψ r)) _
      rw [hrc.2.sum]; exact hr
    exact tendstoInMeasure_ae_unique h3 hJ.2
  have hm : against (b.harmonic q C') φ = against (a.harmonic q C) (rt (-θ) φ) + d * ∫ z, φ z := by
    rw [against_rt, against_congr hh]
    have h1 : Integrable fun z => a.harmonic q C (cis (-θ) * z) * φ z := by
      refine N21_2Fin.integrable_mul_test ?_ φ
      exact (N40_2Rep.contOn_harmonic a q C).comp (by fun_prop) fun w hw => (bij_turn (-θ)).2.mapsTo hw
    unfold against
    simp only [add_mul]
    rw [integral_add h1 ((N21_2Fin.integrable_test φ).const_mul _), integral_const_mul]
  refine ⟨J', hJ', fun A hA => ?_⟩
  rw [setIntegral_map (f := fun x : DiskPair => cis (x.2 φ)) (measurable_fst hA)
    ((N21_2Fin.measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable hΦ.aemeasurable]
  have e1 : ∀ x : DiskPair, cis ((rot (-θ) d x.2) φ) = cis (x.2 (rt (-θ) φ)) * cis (d * ∫ z, φ z) := fun x => by
    rw [rot_apply, cis_add]
  simp only [e1]
  rw [integral_mul_const]
  have h1 := hJc (ψ ⁻¹' A) (T.meas hA)
  rw [show (fun x : DiskPair => (ψ x.1, rot (-θ) d x.2)) ⁻¹' (Prod.fst ⁻¹' A) = Prod.fst ⁻¹' (ψ ⁻¹' A) from rfl, h1,
    ← integral_mul_const]
  have h2 := N21_1Parts.ae_termRead (μ := β / Real.sqrt q) hq hb φ
  have hmr : Measurable fun r => charGaussian (against (b.harmonic q C') φ - J' r) (termRead φ r) := by
    have h4 := hJ'.1
    have h5 := N21_1Parts.measurable_termRead φ
    unfold charGaussian
    fun_prop
  rw [setIntegral_congr_ae (g := fun r => charGaussian (against (b.harmonic q C') φ - J' r) (termRead φ r)) hA
    (h2.mono fun r hr _ => by rw [hr.1])]
  rw [T.law, setIntegral_map hA hmr.aestronglyMeasurable T.meas.aemeasurable]
  refine setIntegral_congr_ae (T.meas hA) ?_
  rw [T.law] at h2
  filter_upwards [hJJ, ae_of_ae_map T.meas.aemeasurable h2, hc] with r hr hr2 hr3 _
  rw [hr2.1, hr, hr3.2.cov, hm]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end Ker

section Root

open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N49_1Fin (ow sum_ow ordered_ow harm_ow)
open IGBlueprint.Lib.N49_2Fin (km km' km'_eq measurable_km' poisson_km os oK rK RR JR rc Rdn rdp rd_norm nd nd_ph nd_eq bk legalR law_root rk_const)
open IGBlueprint.Lib.N36_2Fin.Rad (chi_eq live_one)
open _root_.IGBlueprint.Lib.N21_3 (Cset)
open IGBlueprint.Lib.N51_1Fin (unsg rootF rootA rootF_conf rootA_cont rootF_eq I_mem lc_round)

variable {K q c β : ℝ} {s : Side} {d : CircleWord}

theorem turns_col (hq : 0 < q) (hK : narrow K) (h : Col K s d) (k : d.Idx) : TurnsAe q β c d (od s d c K) (km' k c) := by
  refine ⟨measurable_km' _ c, radial_kmd k hq hK h, (same_ae hq hK h).mono fun r ⟨hr, _, hs⟩ => ⟨fun t => ?_, fun t w => ?_, ?_⟩⟩
  · rw [km'_eq hr]
    unfold Radial.innovation
    rw [force_kmd k h fun i => by rw [show r.gap d i = r.gap d k from funext (hs i k)]]
    show (r.W t + c - (d.w + c) + _) / _ - _ = (r.W t - d.w + _) / _ - _
    ring
  · rw [km'_eq hr, poisson_km]
  · rw [km'_eq hr]; rfl

theorem harm_col (h : Col K s d) (C : ℝ) (z : ℂ) : d.harmonic K C z = C - (d.w + (K - 6) * (d.w + s.select (2 * π) 0) / 2) / Real.sqrt K -
    2 / Real.sqrt K * (1 - z * cis (-d.w)).arg - (K - 6) / Real.sqrt K * (1 - z * cis (-(d.w + s.select (2 * π) 0))).arg := by
  unfold CircleWord.harmonic
  simp only [h.v]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, show ∑ i, d.ρ i = K - 6 from h.tot]

theorem harm_od (hK : narrow K) (h : Col K s d) (z : ℂ) :
    (od s d c K).harmonic K (oK K) z = d.harmonic K (rK K) (cis (-c) * z) + chi K * c := by
  have hK0 : 0 < K := by linarith [hK.1]
  rw [harm_ow, harm_col h]
  have e1 : cis (-c) * z * cis (-d.w) = z * cis (-(d.w + c)) := by
    rw [show -(d.w + c) = -c + -d.w by ring, cis_add]; ring
  have e2 : cis (-c) * z * cis (-(d.w + s.select (2 * π) 0)) = z * cis (-(d.w + s.select (2 * π) 0 + (c - 2 * π))) := by
    rw [show -(d.w + s.select (2 * π) 0 + (c - 2 * π)) = -c + -(d.w + s.select (2 * π) 0) + 2 * π by ring, cis_add, cis_add,
      N49_1Fin.cis_two_pi']; ring
  rw [e1, e2, chi_eq hK0]
  unfold oK
  have h4 := (Real.sqrt_pos.2 hK0).ne'
  field_simp
  ring

/-- **The kernel at the word of a full fusion.** -/
theorem ker_col (hK : narrow K) (h : Col K s d) (k : d.Idx) : diskK K 0 (oK K) (os s 0 0 K) =
    (diskK K 0 (rK K) d).map fun x => (km' k (-d.w) x.1, rot (- -d.w) (chi K * -d.w) x.2) := by
  have hK0 : 0 < K := by linarith [hK.1]
  rw [← od_norm s d K]
  exact kernel_ae hK0 h.ord (h.live hK) (ordered_ow (od_gap s d.w)) (live_one hK.1 _ _) (turns_col hK0 hK h k) fun z _ => harm_od hK h z

/-! ### The field -/

theorem bk_I : bk 0 Complex.I = Complex.I := by unfold bk; simp

theorem arg_I : (bk 0 Complex.I).arg = π / 2 := by rw [bk_I]; exact Complex.arg_I

/-- The turned field at `i` of the unsigned field is the turned field in the disc. -/
theorem nd_unsg (hK : 0 < K) (W : ℝ) (h : DiskField) : nd K 0 Complex.I (unsg K W h) = rot (- -W) (chi K * -W) h := by
  have hc : chi (dual K) = -chi K := by linarith [N72_10Fin.chi_neg_dual hK]
  have hI := I_mem
  have pD := N33_1Fin.points_dWin
  have d1 : DifferentiableOn ℂ (N33_1Fin.dh Complex.I) (points dWin) := pD ▸ N49_1Fin.dh_diff
  have d2 : InjOn (N33_1Fin.dh Complex.I) (points dWin) := pD ▸ N33_1Fin.injOn_dh hI
  have d3 : MapsTo (N33_1Fin.dh Complex.I) (points dWin) (points hWin) := pD ▸ fun z hz => N33_1Fin.dh_mem hI hz
  have l0 : ContinuousOn (fun z : ℂ => (1 - z).arg) (points dWin) := pD ▸ fun z hz => by
    have hs : 1 - z ∈ Complex.slitPlane := Or.inl (by
      have h1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
      show 0 < 1 - z.re
      linarith [(abs_lt.1 h1).2])
    exact ((Complex.continuousAt_arg hs).comp (f := fun z : ℂ => 1 - z) (by fun_prop)).continuousWithinAt
  have l1 : ContinuousOn (fun z : ℂ => -(2 * chi K * (1 - z).arg) - period (dual K) + chi K * (π / 2)) (points dWin) :=
    (((continuousOn_const.mul l0).neg).sub continuousOn_const).add continuousOn_const
  have l2 : ContinuousOn (fun z : ℂ => -(-(2 * chi K * (1 - z).arg) - period (dual K) + chi K * (π / 2))) (points dWin) := l1.neg
  have lA : ContinuousOn (fun z : ℂ => -chi K * rootA W z) (points hWin) := continuousOn_const.mul (rootA_cont W)
  rw [nd_eq hK 0 hI]
  unfold unsg coordField
  rw [N34_5FinDsk.pull_neg d1 d2 d3 l1, neg_neg, N4_6FieldCompose.pullAdd_comp (rootF_conf W).1 (rootF_conf W).2.injOn (rootF_conf W).2.mapsTo
    lA d1 d2 d3 l2]
  unfold rot
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h
  · have hz : z ∈ D := pD ▸ hz
    show rootF W (N33_1Fin.dh Complex.I z) = _
    rw [rootF_eq W (N33_1Fin.dh_mem hI hz), N33_1Fin.hd_dh hI (N33_1Fin.one_sub_ne hz), neg_neg]
  · have hz : z ∈ D := pD ▸ hz
    show -chi K * rootA W (N33_1Fin.dh Complex.I z) + -(-(2 * chi K * (1 - z).arg) - period (dual K) + chi K * (π / 2)) = _
    unfold rootA period fullTurn
    rw [lc_round hI (N33_1Fin.dh_mem hI hz), N33_1Fin.hd_dh hI (N33_1Fin.one_sub_ne hz), hc]
    ring

/-- **The rooted branch at a full fusion.** Under the kernel at the word of the fusion the path is the turned branch of the root word to `i`. -/
theorem fuse_root (h35 : Open35_3) (hK : narrow K) (h : Col K s d) (k : d.Idx) : ∀ᵐ x ∂diskK K 0 (rK K) d,
    let r' := RR K s Complex.I (rootSigned K 0 (unsg K d.w x.2))
    r' ∈ Cset → ∀ t, x.1.W t - d.w = r'.W t - π := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hI := I_mem
  have hb : bk 0 Complex.I ∈ H := by rw [bk_I]; exact hI
  have h1 := rd_norm (α := (bk 0 Complex.I).arg) hK (legalR h35 hK s hb)
  rw [ker_col hK h k] at h1
  have hm : Measurable fun x : DiskPair => (km' k (-d.w) x.1, rot (- -d.w) (chi K * -d.w) x.2) :=
    ((measurable_km' _ _).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)
  have h2 : ∀ᵐ x ∂diskK K 0 (rK K) d, x.1 ∈ Cset := by
    have h3 := ((N35_2Fin.diskK_spec K 0 (rK K) hK0).2 _ h.ord).1.1
    have h4 := RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 h.ord
    rw [← h3] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  filter_upwards [ae_of_ae_map hm.aemeasurable h1, h2] with x hx hc r0 hr t
  have e : rdp K s (bk 0 Complex.I).arg (rot (- -d.w) (chi K * -d.w) x.2) =
      km (N49_2Fin.ix s) (-(2 * (bk 0 Complex.I).arg)) (RR K s Complex.I (rootSigned K 0 (unsg K d.w x.2))) := by
    rw [← nd_unsg hK0, ← nd_ph, ← km'_eq hr]
    unfold rdp
    have e1 := N49_2Fin.RR_eq hK s Complex.I (rootSigned K 0 (unsg K d.w x.2))
    rw [rk_const hK s hI] at e1
    rw [N36_2Fin.Rad.rot_rot, bk_I]
    exact congrArg (km' _ _) e1.symm
  have key := (hx.all t).1
  change (km' k (-d.w) x.1).W t = (rdp K s (bk 0 Complex.I).arg (rot (- -d.w) (chi K * -d.w) x.2)).W t at key
  rw [e, km'_eq hc, arg_I] at key
  have key : x.1.W t + -d.w = (RR K s Complex.I (rootSigned K 0 (unsg K d.w x.2))).W t + -(2 * (π / 2)) := key
  linarith

end Root

end IGBlueprint.Lib.N57_2Fin
