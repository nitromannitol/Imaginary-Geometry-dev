import IGBlueprint.Lib.N24_1TargetDiff
import IGBlueprint.Lib.N24_1ChordalMap
import IGBlueprint.Lib.N24_1HarmonicDiff
import IGBlueprint.Lib.N23_1ChartForceRead
import IGBlueprint.Lib.N21_1PairChartGap
import IGBlueprint.Lib.N21_1DiskLogFlow
import InteractingSLE.Foundations.Complex.DerivLog
import InteractingSLE.Spec.Ito.Loewner
import InteractingSLE.Spec.Coupling.MartMeans2Lemma71

import IGBlueprint.Lib.N25_6TubeWindow
import IGBlueprint.Lib.N25_6DiffBranch
import IGBlueprint.Lib.N24_1SurvivorMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 SW WinDet ChartPath GapPath ChartAC InteractingSLE InteractingSLE.MartChar.RealFlow QuantumZipper

private theorem eq_of_exp_eq_of_isPreconnected {U : Set ℂ} (hU : IsPreconnected U)
    {f g : ℂ→ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z∈U,Complex.exp (f z)=Complex.exp (g z)) {z₁ z₂ : ℂ}
    (hz₁ : z₁∈U) (hz₂ : z₂∈U) : f z₁-g z₁=f z₂-g z₂ := by
  exact log_sub_constant hU hf hg he hz₁ hz₂

private theorem cis_eq_iff_local {x y : ℝ} : cis x=cis y ↔ ∃ m : ℤ,x=y+m*(2*π) := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    have h := congrArg Complex.im hm
    simp [Complex.mul_im] at h
    linarith
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [hm];push_cast;ring

theorem tube_survivorMean_eq_couplingMean {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W) (hW0 : r.W 0 = o.a.w)
    (hV0 : ∀ i : o.a.Idx, r.V i.val 0 = o.a.v i)
    {K : Set ℂ} {R δ M : ℝ} (hRad : 0<R) (hδ : 0<δ) (hM : 0<M)
    (hKball : K⊆Metric.closedBall (0:ℂ) R) (hKconn : IsPreconnected (QuantumZipper.H\K))
    (hTarget : o.z∉K)
    (hBounds : ∀ (W : ℝ→ℝ) (s : ℝ),Continuous W→W 0=0→0≤s→
      QuantumZipper.fwdHull W s⊆K∩QuantumZipper.H→
      δ≤(QuantumZipper.fwdMap W s o.z).im ∧ ‖QuantumZipper.fwdMap W s o.z‖≤M)
    {T₀ : ℝ≥0} (hTrace : ∀ s≤T₀,o.inv (r.tip s)∈K)
    {O : Set ℂ} (hO : IsOpen O) (hOc : IsPreconnected O) {z₀ : ℂ} (hz₀ : z₀∈O)
    (hOloc : ∀ z∈O,0<z.im ∧ z.im<δ ∧ z.im<o.z.im ∧ R<‖z‖)
    (hGap : ∀ i : o.a.Idx, GapOn (fun s => r.W s.toNNReal) (fun s => r.gap o.a i s.toNNReal) (T₀ : ℝ))
    {t : ℝ≥0} (ht : t ≤ T₀)
    {u_t : ℂ → ℝ}
    (hu_t :
      let ε := tubeEps o ((M+12*R)/δ+1)
      let w : ℝ → ℝ := fun s => r.W s.toNNReal
      let θ := θp (o.a.w + o.pivot) ε o.pivot w
      let A := Ap o.z.im ε o.pivot w
      let C' := Cp o.z.im ε o.pivot w
      let u := up o.z.im ε o.pivot w
      let Wc := chordDriver A C' θ r.W u (T₀ : ℝ)
      let VL : Fin o.word.left.length → ℝ := fun j => limg Wc (o.word.xL j) (u t) - Wc (u t)
      let VR : Fin o.word.right.length → ℝ := fun j => rightImg Wc (o.word.xR j) (u t) - Wc (u t)
      IsBoundedHarmonicExtension (forceBoundaryData q o.word.ρL o.word.ρR VL VR) (forceJumpSet VL VR) u_t)
    {diffExt : ℂ → ℝ}
    (hHarm :
      let ε := tubeEps o ((M+12*R)/δ+1)
      let w : ℝ → ℝ := fun s => r.W s.toNNReal
      let θ := θp (o.a.w + o.pivot) ε o.pivot w
      let A := Ap o.z.im ε o.pivot w
      let C' := Cp o.z.im ε o.pivot w
      let u := up o.z.im ε o.pivot w
      let Wc := chordDriver A C' θ r.W u (T₀ : ℝ)
      Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) diffExt)
    (hDiffEq :
      let ε := tubeEps o ((M+12*R)/δ+1)
      let w : ℝ → ℝ := fun s => r.W s.toNNReal
      let θ := θp (o.a.w + o.pivot) ε o.pivot w
      let A := Ap o.z.im ε o.pivot w
      let C' := Cp o.z.im ε o.pivot w
      let u := up o.z.im ε o.pivot w
      let Wc := chordDriver A C' θ r.W u (T₀ : ℝ)
      EqOn diffExt (fun z => targetDiff (o.a.strength q) b (QuantumZipper.fwdMap Wc (u t) o.z + Wc (u t))
          (QuantumZipper.fwdMap Wc (u t) z + Wc (u t)) - targetDiff (o.a.strength q) b o.z z)
        O) :
    let ε := tubeEps o ((M+12*R)/δ+1)
    let w : ℝ → ℝ := fun s => r.W s.toNNReal
    let θ := θp (o.a.w + o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C' := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    let Wc := chordDriver A C' θ r.W u (T₀ : ℝ)
    ∀ z ∈ QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t),
      r.survivorMean o.a q b C t (o.f z) - o.a.harmonic q C (o.f z) - diffExt z + o.word.mean q z =
        couplingMean q Wc (u t) u_t z := by
  intro ε w θ A C' u Wc
  have hR : 0 < o.R := hv.2.1
  have hz : 8 * o.R < o.z.im := hv.2.2.1
  have hz_pos : 0 < o.z.im := by linarith
  have hz0 : o.z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_pos; exact lt_irrefl _ hz_pos
  have hε : 0 < ε := tubeEps_pos (B:=(M+12*R)/δ+1) hz_pos
  have hεπ : ε < π := tubeEps_lt_pi (B:=(M+12*R)/δ+1) hz_pos
  have hwc : Continuous w := hWc.comp continuous_real_toNNReal
  have hT0 : (0 : ℝ) ≤ (T₀ : ℝ) := (T₀).2
  have htIcc : (t : ℝ) ∈ Icc 0 (T₀ : ℝ) := ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  obtain ⟨hYp_in, hWin, hWc0, hStep⟩ := tube_chordal_window hRad hδ hM hz_pos hKball hKconn hTarget hBounds hval hlife hWc hW0 hTrace
  obtain ⟨hHull_t, -, hA_gt, -, -⟩ := hStep t ht
  have hA_pos : ∀ s : ℝ≥0, s ≤ T₀ → 0 < A s := fun s hs => by linarith [(hStep s hs).2.2.1]
  have hWc_cont : Continuous Wc := hWin.continuous_chordDriver
  have hu_nonneg : ∀ s : ℝ≥0, s ≤ T₀ → 0 ≤ u s := fun s hs =>
    (hWin.u_mem ⟨s.2, NNReal.coe_le_coe.2 hs⟩).1
  have hu_t_nonneg : 0 ≤ u t := hu_nonneg t ht
  have hKH : IsHPHull (QuantumZipper.fwdHull Wc (u t)) := isHPHull_fwdHull hWc_cont hu_t_nonneg
  have hDt_open : IsOpen (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) := hKH.isOpen
  have hbij := opening_full_disk o hz_pos
  obtain ⟨hiff_t, hchart_t⟩ := tube_fwdMap_chart hz_pos hval hlife hWc hW0 ht hWin
  -- Define `k_s z := fwdMap Wc (u s) z + Wc (u s)` and `a_s := C' s + A s * I`
  let k : ℝ≥0 → ℂ → ℂ := fun s z => QuantumZipper.fwdMap Wc (u s) z + Wc (u s)
  let a_pt : ℝ≥0 → ℂ := fun s => (C' s : ℂ) + (A s : ℂ) * I
  have ha_eq_k : ∀ (s : ℝ≥0) (hs : s ≤ T₀), k s o.z = a_pt s := fun s hs => by
    have hoz_D : o.z ∈ QuantumZipper.H \ QuantumZipper.fwdHull Wc (u s) :=
      ⟨hz_pos,fun hm=>hTarget ((hStep s hs).1 hm).1⟩
    have hch := (tube_fwdMap_chart hz_pos hval hlife hWc hW0 hs hWin).2 o.z hoz_D
    have hfoz : o.f o.z = 0 := by unfold Opening.f; simp
    have hrg0 : r.g s 0 = 0 := RadGen.radialMap_zero (hWc.comp continuous_real_toNNReal).continuousOn
    rw [hfoz, hrg0] at hch
    dsimp only [k, a_pt]; rw [hch]; unfold SW.mob
    have hne : cis (θ s) ≠ 0 := Complex.exp_ne_zero _
    simp only [add_zero, sub_zero]
    field_simp [hne]; ring
  have hrg_eq_mobInv : ∀ (s : ℝ≥0) (hs : s ≤ T₀) (z : ℂ),
      z ∈ QuantumZipper.H \ QuantumZipper.fwdHull Wc (u s) →
      r.g s (o.f z) = SW.mobInv (A s) (C' s) (cis (θ s)) (k s z) := fun s hs z hzD => by
    have hch := (tube_fwdMap_chart hz_pos hval hlife hWc hW0 hs hWin).2 z hzD
    have hfzD : o.f z ∈ D := by simpa [points, dWin, isOpen_ball.interior_eq] using hbij.2.mapsTo hzD.1
    have hrg_D : r.g s (o.f z) ∈ D := by
      have hdom : o.f z ∈ r.dom s := (tube_fwdMap_chart hz_pos hval hlife hWc hW0 hs hWin).1 z hzD.1 |>.2 hzD.2
      exact radialMap_mem hdom
    have hne_p : cis (θ s) - r.g s (o.f z) ≠ 0 := fun h => by
      have h1 : ‖r.g s (o.f z)‖ < 1 := by simpa [D, Metric.mem_ball] using hrg_D
      have h2 : r.g s (o.f z) = cis (θ s) := by linear_combination -h
      rw [h2, norm_cis] at h1; exact lt_irrefl 1 h1
    dsimp only [k]; rw [hch]
    exact (SW.mobInv_mob (hA_pos s hs).ne' (Complex.exp_ne_zero _) hne_p).symm
  have hmobInv_formula : ∀ (s : ℝ≥0) (w : ℂ), w ≠ star (a_pt s) →
      SW.mobInv (A s) (C' s) (cis (θ s)) w = cis (θ s) * (w - a_pt s) / (w - star (a_pt s)) := fun s w hw => by
    have ha1 : a_pt s = (C' s : ℂ) + (A s : ℂ) * I := rfl
    have ha2 : star (a_pt s) = (C' s : ℂ) - (A s : ℂ) * I := by
      dsimp only [a_pt]; apply Complex.ext <;> simp
    have hd1 : w - star (a_pt s) ≠ 0 := sub_ne_zero.2 hw
    have hd2 : w - (C' s : ℂ) + I * (A s : ℂ) ≠ 0 := by convert hd1 using 1; rw [ha2]; ring
    unfold SW.mobInv; rw [ha1, ha2]; field_simp [hd1, hd2]; ring
  let U_ann := QuantumZipper.H∩O
  have hUeq : U_ann=O := inter_eq_right.2 (fun z hz=>(hOloc z hz).1)
  have hU_open : IsOpen U_ann := QuantumZipper.isOpen_H.inter hO
  have hU_conn : IsPreconnected U_ann := hUeq.symm ▸ hOc
  have hU_sub_D : ∀ (s : ℝ≥0),s≤T₀→U_ann⊆QuantumZipper.H\QuantumZipper.fwdHull Wc (u s) := by
    intro s hs z hzU
    refine ⟨hzU.1,fun hm=>?_⟩
    have hle := mem_closedBall_zero_iff.1 (hKball ((hStep s hs).1 hm).1)
    exact (hOloc z hzU.2).2.2.2.not_ge hle
  have hz₀_U : z₀∈U_ann := ⟨(hOloc z₀ hz₀).1,hz₀⟩
  have hk_im_lt : ∀ (s : ℝ≥0) (hs : s≤T₀) (z : ℂ),z∈U_ann→(k s z).im<(a_pt s).im := by
    intro s hs z hzU
    have h1 : (k s z).im=(QuantumZipper.fwdMap Wc (u s) z).im := by simp [k]
    have h2 : (QuantumZipper.fwdMap Wc (u s) z).im≤z.im := by
      have hzD := hU_sub_D s hs z hzU
      have hsol := QuantumZipper.FwdClock.isForwardSol_fwdMap hWc_cont (hu_nonneg s hs) hzD
      exact (QuantumZipper.im_isForwardSol_le hWc_cont hzU.1 hsol).1 (u s) ⟨hu_nonneg s hs,le_rfl⟩
    have hA : δ≤A s := (hStep s hs).2.2.1
    have h4 : (a_pt s).im=A s := by simp [a_pt]
    linarith [(hOloc z hzU.2).2.1]
  let liftExt : ℂ→ℂ := fun v=>(o.a.w:ℂ)*I+
    (Complex.log (I*(v-o.z))-Complex.log (-I*(v-star o.z)))-
    (Complex.log (I*(0-o.z))-Complex.log (-I*(0-star o.z)))
  let dliftExt : ℂ→ℂ := fun v=>(Real.log ‖deriv o.f 0‖:ℂ)+((o.a.w:ℂ)+(π:ℂ)/2)*I+
    (-2*Complex.log (-I*(v-star o.z)))-(-2*Complex.log (-I*(0-star o.z)))
  let correctionExt : ℂ→ℝ := fun v=>o.a.strength q*(liftExt v).im+b*(liftExt v).re-chi q*(dliftExt v).im
  have hlift_eq (v : ℂ) : liftExt v=(o.a.w:ℂ)*I+
    (Complex.log (I*(v-o.z))-Complex.log (-I*(v-star o.z)))-
    (Complex.log (I*(0-o.z))-Complex.log (-I*(0-star o.z))) := rfl
  have hdlift_eq (v : ℂ) : dliftExt v=(Real.log ‖deriv o.f 0‖:ℂ)+((o.a.w:ℂ)+(π:ℂ)/2)*I+
    (-2*Complex.log (-I*(v-star o.z)))-(-2*Complex.log (-I*(0-star o.z))) := rfl
  have hk_im_pos : ∀ (s : ℝ≥0) (hs : s ≤ T₀) (z : ℂ), z ∈ U_ann → 0 < (k s z).im := by
    intro s hs z hzU
    have h1 : (k s z).im = (QuantumZipper.fwdMap Wc (u s) z).im := by simp [k]
    rw [h1]
    exact (isMapOut_fwdMap hWc_cont hWc0 (hu_nonneg s hs)).1.2.mapsTo (hU_sub_D s hs z hzU)
  -- Define the holomorphic comparison logs `L_l` and `L_d` on `U_ann`!
  let L_l : ℝ≥0 → ℂ → ℂ := fun s z =>
    I * (θ s : ℂ) + I * (π : ℂ) +
      Complex.log (I * (k s z - a_pt s)) - Complex.log (-I * (k s z - star (a_pt s)))
  let L_d : ℝ≥0 → ℂ → ℂ := fun s z =>
    I * (θ s : ℂ) + (Real.log (2 * A s) : ℂ) - I * (π / 2 : ℂ) -
      2 * Complex.log (-I * (k s z - star (a_pt s)))
  -- Match exponentials on `U_ann` for EVERY `s ≤ T₀`!
  have hexp_l : ∀ (s : ℝ≥0) (hs : s ≤ T₀) (z : ℂ), z ∈ U_ann →
      Complex.exp (logRatio (r.dom s) (r.g s) s (o.f z) + liftExt z) = Complex.exp (L_l s z) := by
    intro s hs z hzU
    have hzD := hU_sub_D s hs z hzU
    have hfz_dom : o.f z ∈ r.dom s := ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 hs hWin).1 z hzU.1).2 hzD.2
    have hfz_ne0 : o.f z ≠ 0 := by
      intro h0
      have h1 : z = o.z := by
        have hfoz : o.f o.z = 0 := by unfold Opening.f; simp
        exact hbij.2.injOn hzU.1 hz_pos (h0.trans hfoz.symm)
      have him := congrArg Complex.im h1
      linarith [(hOloc z hzU.2).2.2.1]
    have hlr_spec := N21_1Pair.radialMap_logRatio_spec (W := r.W) (T := s)
      (hWc.comp continuous_real_toNNReal).continuousOn
    have hlr_exp : Complex.exp (logRatio (r.dom s) (r.g s) s (o.f z)) = r.g s (o.f z) / o.f z := by
      have h := hlr_spec.2.2 (o.f z) hfz_dom
      rwa [if_neg hfz_ne0] at h
    have hlift_exp : Complex.exp (liftExt z) = o.f z := by

      -- Or directly from `opening_lift_dlift_formula`:
      have hne1 : I * (z - o.z) ≠ 0 := mul_ne_zero I_ne_zero (sub_ne_zero.2 fun h => by
        have := congrArg Complex.im h; simp at this
        linarith [(hOloc z hzU.2).2.2.1])
      have hne2 : -I * (z - star o.z) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (sub_ne_zero.2 fun h => by
        have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hzU.1])
      have h0ne1 : I * (0 - o.z) ≠ 0 := mul_ne_zero I_ne_zero (by simp [hz0])
      have h0ne2 : -I * (0 - star o.z) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (by simp [star_ne_zero.2 hz0])
      rw [hlift_eq z, Complex.exp_add, Complex.exp_sub, Complex.exp_sub, Complex.exp_sub,
        Complex.exp_log hne1, Complex.exp_log hne2, Complex.exp_log h0ne1, Complex.exp_log h0ne2]
      unfold Opening.f Opening.poleImage cis
      field_simp [I_ne_zero, hz0, star_ne_zero.2 hz0, sub_ne_zero.2 fun h => by
        have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hzU.1]]
      ring
    rw [Complex.exp_add, hlr_exp, hlift_exp, div_mul_cancel₀ _ hfz_ne0, hrg_eq_mobInv s hs z hzD]
    have hkne_star : k s z ≠ star (a_pt s) := fun h => by
      have := congrArg Complex.im h; simp [a_pt] at this
      linarith [hk_im_pos s hs z hzU, hA_pos s hs]
    rw [hmobInv_formula s (k s z) hkne_star]
    have h1 : I * (k s z - a_pt s) ≠ 0 := mul_ne_zero I_ne_zero (sub_ne_zero.2 fun h => by
      have := congrArg Complex.im h; linarith [hk_im_lt s hs z hzU])
    have h2 : -I * (k s z - star (a_pt s)) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (sub_ne_zero.2 hkne_star)
    dsimp only [L_l]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log h1, Complex.exp_log h2]
    have hpi : Complex.exp (I * (π : ℂ)) = -1 := by rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hpi]; unfold cis; rw [mul_comm I (θ s : ℂ)]
    field_simp [I_ne_zero, sub_ne_zero.2 hkne_star]; ring
  have hexp_d : ∀ (s : ℝ≥0) (hs : s ≤ T₀) (z : ℂ), z ∈ U_ann →
      Complex.exp (logDeriv (r.dom s) (r.g s) s (o.f z) + dliftExt z - QuantumZipper.logDerivFwd Wc (u s) z) =
      Complex.exp (L_d s z) := by
    intro s hs z hzU
    have hzD := hU_sub_D s hs z hzU
    have hfz_dom : o.f z ∈ r.dom s := ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 hs hWin).1 z hzU.1).2 hzD.2
    have hld_spec := N21_1Pair.radialMap_logDeriv_spec (W := r.W) (T := s)
      (hWc.comp continuous_real_toNNReal).continuousOn
    have hld_exp : Complex.exp (logDeriv (r.dom s) (r.g s) s (o.f z)) = deriv (r.g s) (o.f z) :=
      hld_spec.2.2 (o.f z) hfz_dom
    have hdlift_exp : Complex.exp (dliftExt z) = deriv o.f z := by

      have hne2 : -I * (z - star o.z) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (sub_ne_zero.2 fun h => by
        have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hzU.1])
      have h0ne2 : -I * (0 - star o.z) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (by simp [star_ne_zero.2 hz0])
      -- Directly compute `deriv o.f z`:
      have hden_z : z - star o.z ≠ 0 := sub_ne_zero.2 fun h => by
        have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hzU.1]
      have hdf : ∀ w : ℂ, w - star o.z ≠ 0 →
          HasDerivAt o.f (o.poleImage * (o.z - star o.z) / (w - star o.z) ^ 2) w := fun w hw => by
        have h1 : HasDerivAt (fun v : ℂ => o.poleImage * (v - o.z)) o.poleImage w := by
          simpa using ((hasDerivAt_id w).sub_const o.z).const_mul o.poleImage
        have h2 : HasDerivAt (fun v : ℂ => v - star o.z) 1 w := by
          simpa using (hasDerivAt_id w).sub_const (star o.z)
        refine (h1.div h2 hw).congr_deriv ?_; ring
      have hdf_z : deriv o.f z = o.poleImage * (o.z - star o.z) / (z - star o.z) ^ 2 :=
        (hdf z hden_z).deriv
      have hdf_0 : deriv o.f 0 = o.poleImage * (o.z - star o.z) / (-star o.z) ^ 2 := by
        have := (hdf 0 (by simp [star_ne_zero.2 hz0])).deriv; simpa using this
      have hnorm_p : ‖o.poleImage‖ = 1 := by
        unfold Opening.poleImage; rw [norm_div, norm_mul, norm_cis, one_mul, norm_star, div_self (norm_ne_zero_iff.2 hz0)]
      have hnorm_df0 : ‖deriv o.f 0‖ = 2 * o.z.im / ‖o.z‖ ^ 2 := by
        rw [hdf_0, norm_div, norm_mul, hnorm_p, one_mul, norm_pow, norm_neg, norm_star]
        have hsub : o.z - star o.z = ((2 * o.z.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp <;> ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Complex.norm_I, mul_one]
      have hnorm_pos : 0 < ‖deriv o.f 0‖ := by rw [hnorm_df0]; positivity
      rw [hdlift_eq z]
      have hExp : Complex.exp ((Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w : ℂ) + (π : ℂ) / 2) * I +
          (-2 : ℂ) * Complex.log (-I * (z - star o.z)) - (-2 : ℂ) * Complex.log (-I * (0 - star o.z))) =
          (‖deriv o.f 0‖ : ℂ) * (cis o.a.w * I) * (((-I * (0 - star o.z)) ^ 2) / ((-I * (z - star o.z)) ^ 2)) := by
        rw [add_sub_assoc, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hnorm_pos]
        have hcis_pi2 : Complex.exp (((o.a.w : ℂ)+(π : ℂ)/2) * I) = cis o.a.w * I := by
          rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; rfl
        rw [hcis_pi2, Complex.exp_sub,
          show (-2 : ℂ) * Complex.log (-I * (z - star o.z)) = -((2 : ℕ) * Complex.log (-I * (z - star o.z))) by push_cast; ring,
          show (-2 : ℂ) * Complex.log (-I * (0 - star o.z)) = -((2 : ℕ) * Complex.log (-I * (0 - star o.z))) by push_cast; ring,
          Complex.exp_neg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_nat_mul,
          Complex.exp_log hne2, Complex.exp_log h0ne2]
        field_simp [hne2, h0ne2]
      rw [hExp, hdf_z, hnorm_df0]
      unfold Opening.poleImage
      have hsub : o.z - star o.z = ((2 * o.z.im : ℝ) : ℂ) * I := by apply Complex.ext <;> simp <;> ring
      have hnsq : ((‖o.z‖ ^ 2 : ℝ) : ℂ) = o.z * star o.z := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      rw [hsub]; push_cast; rw [hnsq]
      field_simp [I_ne_zero, hz0, star_ne_zero.2 hz0, hden_z]; ring
    have hfwd_deriv : HasDerivAt (k s) (Complex.exp (QuantumZipper.logDerivFwd Wc (u s) z)) z := by
      dsimp only [k]
      simpa using (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hWc_cont (hu_nonneg s hs) hzD).add_const (Wc (u s) : ℂ)
    have hkne_star : k s z ≠ star (a_pt s) := fun h => by
      have := congrArg Complex.im h; simp [a_pt] at this
      linarith [hk_im_pos s hs z hzU, hA_pos s hs]
    have hmob_deriv : HasDerivAt (SW.mobInv (A s) (C' s) (cis (θ s)))
        (cis (θ s) * (2 * I * (A s : ℂ)) / (k s z - star (a_pt s)) ^ 2) (k s z) := by
      have hev : SW.mobInv (A s) (C' s) (cis (θ s)) =ᶠ[𝓝 (k s z)]
          fun w => cis (θ s) * (w - a_pt s) / (w - star (a_pt s)) :=
        Eventually.mono (isOpen_ne.mem_nhds hkne_star) fun w hw => hmobInv_formula s w hw
      have h1 : HasDerivAt (fun w => cis (θ s) * (w - a_pt s)) (cis (θ s)) (k s z) := by
        simpa using ((hasDerivAt_id (k s z)).sub_const (a_pt s)).const_mul (cis (θ s))
      have h2 : HasDerivAt (fun w => w - star (a_pt s)) 1 (k s z) := by
        simpa using (hasDerivAt_id (k s z)).sub_const (star (a_pt s))
      refine (h1.div h2 (sub_ne_zero.2 hkne_star)).congr_of_eventuallyEq hev |>.congr_deriv ?_
      have hsub : a_pt s - star (a_pt s) = 2 * I * (A s : ℂ) := by
        dsimp only [a_pt]; apply Complex.ext <;> simp <;> ring
      rw [← hsub]; ring
    -- Chain rule on `r.g s ∘ o.f = mobInv ... ∘ k s` on `U_ann`!
    have hchain_eq : (fun w => r.g s (o.f w)) =ᶠ[𝓝 z] fun w => SW.mobInv (A s) (C' s) (cis (θ s)) (k s w) :=
      Eventually.mono (hU_open.mem_nhds hzU) fun w hw => hrg_eq_mobInv s hs w (hU_sub_D s hs w hw)
    have hrg_diff : DifferentiableAt ℂ (r.g s) (o.f z) :=
      (N21_1Pair.radialMap_deriv_inverse (hWc.comp continuous_real_toNNReal).continuousOn hfz_dom).differentiableAt
    have hof_diff : DifferentiableAt ℂ o.f z :=
      hbij.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hzU.1)
    have hLHS_d := (hrg_diff.hasDerivAt.comp z hof_diff.hasDerivAt).congr_of_eventuallyEq hchain_eq.symm
    have hRHS_d := hmob_deriv.comp z hfwd_deriv
    have hderiv_eq := hLHS_d.unique hRHS_d
    rw [Complex.exp_sub, Complex.exp_add, hld_exp, hdlift_exp, hderiv_eq,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    have h2 : -I * (k s z - star (a_pt s)) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (sub_ne_zero.2 hkne_star)
    dsimp only [L_d]
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (by positivity : 0 < 2 * A s),
      show (2 : ℂ) * Complex.log (-I * (k s z - star (a_pt s))) =
        ((2 : ℕ) : ℂ) * Complex.log (-I * (k s z - star (a_pt s))) by norm_num,
      Complex.exp_nat_mul, Complex.exp_log h2]
    have hpi2 : Complex.exp (I * (π / 2 : ℂ)) = I := by
      have e : I * (π / 2 : ℂ) = (π / 2 : ℂ) * I := mul_comm _ _
      rw [e]; exact Complex.exp_pi_div_two_mul_I
    rw [hpi2]; unfold cis; rw [mul_comm I (θ s : ℂ)]
    push_cast
    field_simp [I_ne_zero, sub_ne_zero.2 hkne_star]; ring
  -- Spatial constancy on `U_ann` + time constancy at `z₀` on `[0, T₀]`!
  have hlog_const :
      ∀ z ∈ U_ann,
        logRatio (r.dom t) (r.g t) t (o.f z) + liftExt z - L_l t z = liftExt z₀ - L_l 0 z₀ ∧
        logDeriv (r.dom t) (r.g t) t (o.f z) + dliftExt z - QuantumZipper.logDerivFwd Wc (u t) z - L_d t z =
          dliftExt z₀ - L_d 0 z₀ := by
    -- First spatial constancy at `s = t` between `z` and `z₀`:
    have hL_cont_z : ∀ (s : ℝ≥0) (hs : s ≤ T₀),
        ContinuousOn (L_l s) U_ann ∧ ContinuousOn (L_d s) U_ann := fun s hs => by
      have hk_c : ContinuousOn (k s) U_ann :=
        ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hWc_cont (hu_nonneg s hs)).continuousOn.mono
          (hU_sub_D s hs)).add continuousOn_const
      have h1_c : ContinuousOn (fun z => Complex.log (I * (k s z - a_pt s))) U_ann := fun z hzU =>
        (continuousAt_clog (Or.inl (re_I_mul_sub_pos (hk_im_lt s hs z hzU)))).comp_continuousWithinAt
          (continuousWithinAt_const.mul ((hk_c z hzU).sub continuousWithinAt_const))
      have h2_c : ContinuousOn (fun z => Complex.log (-I * (k s z - star (a_pt s)))) U_ann := fun z hzU =>
        (continuousAt_clog (Or.inl (re_neg_I_mul_sub_star_pos (by
          have : (a_pt s).im = A s := by simp [a_pt]
          linarith [hk_im_pos s hs z hzU, hA_pos s hs])))).comp_continuousWithinAt
          (continuousWithinAt_const.mul ((hk_c z hzU).sub continuousWithinAt_const))
      exact ⟨((continuousOn_const.add continuousOn_const).add h1_c).sub h2_c,
        ((continuousOn_const.add continuousOn_const).sub continuousOn_const).sub (continuousOn_const.mul h2_c)⟩
    have hspatial : ∀ z ∈ U_ann,
        logRatio (r.dom t) (r.g t) t (o.f z) + liftExt z - L_l t z =
          logRatio (r.dom t) (r.g t) t (o.f z₀) + liftExt z₀ - L_l t z₀ ∧
        logDeriv (r.dom t) (r.g t) t (o.f z) + dliftExt z - QuantumZipper.logDerivFwd Wc (u t) z - L_d t z =
          logDeriv (r.dom t) (r.g t) t (o.f z₀) + dliftExt z₀ - QuantumZipper.logDerivFwd Wc (u t) z₀ - L_d t z₀ := by
      intro z hzU
      have hlr_c : ContinuousOn (fun v => logRatio (r.dom t) (r.g t) t (o.f v) + liftExt v) U_ann := by
        have h1 := (N21_1Pair.radialMap_logRatio_spec (W := r.W) (T := t)
          (hWc.comp continuous_real_toNNReal).continuousOn).1.continuousOn
        have h2 : MapsTo o.f U_ann (r.dom t) := fun v hv =>
          ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 ht hWin).1 v hv.1).2 (hU_sub_D t ht v hv).2
        have h3 : ContinuousOn liftExt U_ann := by

          refine ContinuousOn.congr (f := fun v => (o.a.w : ℂ) * I +
              ((Complex.log (I * (v - o.z)) - Complex.log (-I * (v - star o.z))) -
               (Complex.log (I * (0 - o.z)) - Complex.log (-I * (0 - star o.z))))) ?_ (fun v hv => by rw [hlift_eq];ring)
          refine continuousOn_const.add (((?_.sub ?_).sub continuousOn_const))
          · exact fun v hv => (continuousAt_clog (Or.inl (re_I_mul_sub_pos (by
              exact (hOloc v hv.2).2.2.1)))).comp_continuousWithinAt (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
          · exact fun v hv => (continuousAt_clog (Or.inl (re_neg_I_mul_sub_star_pos (by
              linarith [show 0 < v.im from hv.1])))).comp_continuousWithinAt
                (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
        exact (h1.comp (hbij.1.continuousOn.mono fun _ hv => hv.1) h2).add h3
      have hld_c : ContinuousOn (fun v => logDeriv (r.dom t) (r.g t) t (o.f v) + dliftExt v -
          QuantumZipper.logDerivFwd Wc (u t) v) U_ann := by
        have h1 := (N21_1Pair.radialMap_logDeriv_spec (W := r.W) (T := t)
          (hWc.comp continuous_real_toNNReal).continuousOn).1.continuousOn
        have h2 : MapsTo o.f U_ann (r.dom t) := fun v hv =>
          ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 ht hWin).1 v hv.1).2 (hU_sub_D t ht v hv).2
        have h3 : ContinuousOn dliftExt U_ann := by

          refine ContinuousOn.congr (f := fun v => (Real.log ‖deriv o.f 0‖ : ℂ) + ((o.a.w + π / 2 : ℝ) : ℂ) * I +
              ((-2 : ℂ) * Complex.log (-I * (v - star o.z)) - (-2 : ℂ) * Complex.log (-I * (0 - star o.z))))
            ?_ (fun v hv => by rw [hdlift_eq];push_cast;ring)
          refine continuousOn_const.add ((continuousOn_const.mul ?_).sub continuousOn_const)
          exact fun v hv => (continuousAt_clog (Or.inl (re_neg_I_mul_sub_star_pos (by
            linarith [show 0 < v.im from hv.1])))).comp_continuousWithinAt
              (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))
        have h4 : ContinuousOn (fun v => QuantumZipper.logDerivFwd Wc (u t) v) U_ann := fun v hv =>
          (InteractingSLE.continuousAt_logDerivFwd hWc_cont hu_t_nonneg (hU_sub_D t ht v hv)).continuousWithinAt
        exact ((h1.comp (hbij.1.continuousOn.mono fun _ hv => hv.1) h2).add h3).sub h4
      exact ⟨eq_of_exp_eq_of_isPreconnected hU_conn hlr_c (hL_cont_z t ht).1 (hexp_l t ht) hzU hz₀_U,
        eq_of_exp_eq_of_isPreconnected hU_conn hld_c (hL_cont_z t ht).2 (hexp_d t ht) hzU hz₀_U⟩
    -- Now time constancy at `z₀` on `Icc (0 : ℝ) (T₀ : ℝ)`!
    let I_T : Set ℝ := Icc 0 (T₀ : ℝ)
    have hIT_conn : IsPreconnected I_T := isPreconnected_Icc
    have htime_const : ∀ (f g : ℝ → ℂ), ContinuousOn f I_T → ContinuousOn g I_T →
        (∀ s ∈ I_T, Complex.exp (f s) = Complex.exp (g s)) →
        f (t : ℝ) - g (t : ℝ) = f 0 - g 0 := fun f g hf hg he => by
      have hre_cont : ContinuousOn (fun s => ((f s - g s) / (2 * π * I)).re) I_T :=
        Complex.continuous_re.comp_continuousOn ((hf.sub hg).div_const _)
      have him : ∀ s ∈ I_T, ∃ n : ℤ, (f s - g s) / (2 * π * I) = (n : ℂ) := fun s hs => by
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (he s hs)
        have h2 : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
        exact ⟨n, (div_eq_iff h2).2 (by linear_combination hn)⟩
      let kfn : ℝ → ℤ := fun s => Int.floor (((f s - g s) / (2 * π * I)).re + 1 / 2)
      have hk_eq : ∀ s ∈ I_T, ((f s - g s) / (2 * π * I)).re = (kfn s : ℝ) := fun s hs => by
        obtain ⟨n, hn⟩ := him s hs
        have hr : ((f s - g s) / (2 * π * I)).re = (n : ℝ) := by rw [hn]; simp
        rw [hr]; congr 1; dsimp only [kfn]; rw [hr]; symm; rw [Int.floor_eq_iff]; constructor <;> linarith
      have hk_cont : ContinuousOn kfn I_T := fun s hs => by
        obtain ⟨n, hn⟩ := him s hs
        have hr : ((f s - g s) / (2 * π * I)).re = (n : ℝ) := by rw [hn]; simp
        have hev : ∀ᶠ r' in 𝓝[I_T] s, |((f r' - g r') / (2 * π * I)).re - (n : ℝ)| < 1 / 2 :=
          ((hre_cont s hs).sub continuousWithinAt_const).norm.eventually
            (gt_mem_nhds (by rw [hr, sub_self, Real.norm_eq_abs, abs_zero]; norm_num))
        have hev_eq : kfn =ᶠ[𝓝[I_T] s] fun _ => kfn s := by
          filter_upwards [hev, self_mem_nhdsWithin] with r' hr' hr'I
          obtain ⟨m, hm⟩ := him r' hr'I
          have hrm : ((f r' - g r') / (2 * π * I)).re = (m : ℝ) := by rw [hm]; simp
          rw [hrm] at hr'
          have hmn : m = n := by
            by_contra hne
            have hge : (1 : ℝ) ≤ |(m - n : ℤ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
            push_cast at hge; linarith [abs_lt.1 hr']
          have h1 : kfn s = n := by have := hk_eq s hs; rw [hr] at this; exact_mod_cast this.symm
          have h2 : kfn r' = m := by have := hk_eq r' hr'I; rw [hrm] at this; exact_mod_cast this.symm
          rw [h1, h2, hmn]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev_eq rfl
      have heq_k : kfn (t : ℝ) = kfn 0 :=
        (hIT_conn.image kfn hk_cont).subsingleton ⟨(t : ℝ), htIcc, rfl⟩ ⟨0, ⟨le_rfl, hT0⟩, rfl⟩
      obtain ⟨nt, hnt⟩ := him (t : ℝ) htIcc
      obtain ⟨n0, hn0⟩ := him 0 ⟨le_rfl, hT0⟩
      have hre_t := hk_eq (t : ℝ) htIcc
      have hre_0 := hk_eq 0 ⟨le_rfl, hT0⟩
      rw [hnt] at hre_t; rw [hn0] at hre_0; simp only [Complex.intCast_re] at hre_t hre_0
      have hdiv_eq : (f (t : ℝ) - g (t : ℝ)) / (2 * π * I) = (f 0 - g 0) / (2 * π * I) := by
        rw [hnt, hn0]; exact_mod_cast (by linarith [congrArg (Int.cast (R := ℝ)) heq_k] : (nt : ℝ) = (n0 : ℝ))
      have h2 : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
      exact (div_left_inj' h2).1 hdiv_eq
    have hθ_cont : ContinuousOn θ I_T :=
      (hwc.continuousOn.add (continuousOn_Yp (y0 := o.pivot) hwc hε hεπ hT0)).add continuousOn_const
    have hA_cont : ContinuousOn A I_T := continuousOn_Ap hwc hε hεπ hT0
    have hC_cont : ContinuousOn C' I_T := fun s hs =>
      (hasDerivWithinAt_Cp (A0 := o.z.im) (y0 := o.pivot) hwc hε hεπ hT0 hs).continuousWithinAt
    have hu_cont : ContinuousOn u I_T := fun s hs =>
      (hasDerivWithinAt_up hwc hε hεπ hT0 (A0 := o.z.im) (y0 := o.pivot) hs).continuousWithinAt
    have hmaps_u : MapsTo u I_T (Icc 0 (u (T₀ : ℝ))) := fun s hs => hWin.u_mem hs
    have hz0_D_T : z₀ ∈ QuantumZipper.H \ QuantumZipper.fwdHull Wc (u (T₀ : ℝ)) :=
      hU_sub_D (T₀) le_rfl z₀ hz₀_U
    have hk_t_cont : ContinuousOn (fun s : ℝ => k s.toNNReal z₀) I_T := by
      have h1 : ContinuousOn (fun s : ℝ => QuantumZipper.fwdMap Wc (u s) z₀ + (Wc (u s) : ℂ)) I_T :=
        ((QuantumZipper.FwdHolo.continuousOn_fwdMap_time hWc_cont (hu_nonneg (T₀) le_rfl) hz0_D_T).comp
          hu_cont hmaps_u).add (Complex.continuous_ofReal.comp_continuousOn (hWc_cont.continuousOn.comp hu_cont (mapsTo_univ _ _)))
      refine h1.congr fun s hs => ?_
      dsimp only [k]; rw [Real.coe_toNNReal s hs.1]
    have ha_t_cont : ContinuousOn (fun s : ℝ => a_pt s.toNNReal) I_T := by
      have h1 : ContinuousOn (fun s : ℝ => (C' s : ℂ) + (A s : ℂ) * I) I_T :=
        (Complex.continuous_ofReal.comp_continuousOn hC_cont).add
          ((Complex.continuous_ofReal.comp_continuousOn hA_cont).mul continuousOn_const)
      exact h1.congr fun s hs => by dsimp only [a_pt]; rw [Real.coe_toNNReal s hs.1]
    have hLl_t_cont : ContinuousOn (fun s : ℝ => L_l s.toNNReal z₀) I_T := by
      have hθ' : ContinuousOn (fun s : ℝ => (θ s.toNNReal : ℂ)) I_T :=
        (Complex.continuous_ofReal.comp_continuousOn hθ_cont).congr fun s hs => by rw [Real.coe_toNNReal s hs.1]
      have hlog1 : ContinuousOn (fun s : ℝ => Complex.log (I * (k s.toNNReal z₀ - a_pt s.toNNReal))) I_T := fun s hs =>
        (continuousAt_clog (Or.inl (re_I_mul_sub_pos
          (hk_im_lt s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) z₀ hz₀_U)))).comp_continuousWithinAt
          (continuousWithinAt_const.mul ((hk_t_cont s hs).sub (ha_t_cont s hs)))
      have hlog2 : ContinuousOn (fun s : ℝ => Complex.log (-I * (k s.toNNReal z₀ - star (a_pt s.toNNReal)))) I_T := fun s hs =>
        (continuousAt_clog (Or.inl (re_neg_I_mul_sub_star_pos (by
          have : (a_pt s.toNNReal).im = A s.toNNReal := by simp [a_pt]
          linarith [hk_im_pos s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) z₀ hz₀_U,
            hA_pos s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)])))).comp_continuousWithinAt
          (continuousWithinAt_const.mul ((hk_t_cont s hs).sub (Complex.continuous_conj.comp_continuousOn ha_t_cont s hs)))
      exact (((continuousOn_const.mul hθ').add continuousOn_const).add hlog1).sub hlog2
    have hLd_t_cont : ContinuousOn (fun s : ℝ => L_d s.toNNReal z₀) I_T := by
      have hθ' : ContinuousOn (fun s : ℝ => (θ s.toNNReal : ℂ)) I_T :=
        (Complex.continuous_ofReal.comp_continuousOn hθ_cont).congr fun s hs => by rw [Real.coe_toNNReal s hs.1]
      have hlogA : ContinuousOn (fun s : ℝ => (Real.log (2 * A s.toNNReal) : ℂ)) I_T := by
        have h1 : ContinuousOn (fun s : ℝ => (Real.log (2 * A s) : ℂ)) I_T :=
          Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_const.mul hA_cont).log fun s hs => by
              have hpos := hA_pos s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
              rw [Real.coe_toNNReal s hs.1] at hpos; positivity)
        exact h1.congr fun s hs => by rw [Real.coe_toNNReal s hs.1]
      have hlog2 : ContinuousOn (fun s : ℝ => Complex.log (-I * (k s.toNNReal z₀ - star (a_pt s.toNNReal)))) I_T := fun s hs =>
        (continuousAt_clog (Or.inl (re_neg_I_mul_sub_star_pos (by
          have : (a_pt s.toNNReal).im = A s.toNNReal := by simp [a_pt]
          linarith [hk_im_pos s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) z₀ hz₀_U,
            hA_pos s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)])))).comp_continuousWithinAt
          (continuousWithinAt_const.mul ((hk_t_cont s hs).sub (Complex.continuous_conj.comp_continuousOn ha_t_cont s hs)))
      exact (((continuousOn_const.mul hθ').add hlogA).sub continuousOn_const).sub (continuousOn_const.mul hlog2)
    have hlr_t_cont : ContinuousOn (fun s : ℝ => logRatio (r.dom s.toNNReal) (r.g s.toNNReal) s.toNNReal (o.f z₀) + liftExt z₀) I_T := by
      have hfz_dom_T : o.f z₀ ∈ r.dom (T₀) :=
        ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 le_rfl hWin).1 z₀ hz₀_U.1).2 hz0_D_T.2
      have hrad_c : ContinuousOn (fun s : ℝ => N21_1Pair.radialImageFactor r.W s (o.f z₀)) I_T := by
        have hWct := (hWc.comp continuous_real_toNNReal).continuousOn
        have h1 := (N21_3.continuousOn_radialMap2 (RadGen.isOpen_radialDomain hWct) (RadGen.continuousOn_radialMap hWct)).comp
          (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hfz_dom_T⟩)
        exact h1.mul (IGBlueprint.Lib.cis_continuousOn hWct)
      have hrad_D : MapsTo (fun s : ℝ => N21_1Pair.radialImageFactor r.W s (o.f z₀)) I_T D := fun s hs =>
        N21_1Pair.radialImageFactor_mem hs hfz_dom_T
      have hq_c : ContinuousOn (fun s : ℝ => radQ (N21_1Pair.radialImageFactor r.W s (o.f z₀))) I_T :=
        N21_1Pair.continuousOn_radialQ.comp hrad_c hrad_D
      have hint_c : ContinuousOn (fun s : ℝ => ∫ v in (0 : ℝ)..s, radQ (N21_1Pair.radialImageFactor r.W v (o.f z₀))) I_T :=
        fun s hs => (intervalIntegral.continuousOn_primitive_interval (hq_c.intervalIntegrable_of_Icc hT0)).continuousWithinAt
          (by rwa [uIcc_of_le hT0])
      refine (hint_c.add continuousOn_const).congr fun s hs => ?_
      have hs_le : s.toNNReal ≤ T₀ := Real.toNNReal_le_iff_le_coe.2 hs.2
      have hfz_s : o.f z₀ ∈ r.dom s.toNNReal :=
        ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 hs_le hWin).1 z₀ hz₀_U.1).2 (hU_sub_D s.toNNReal hs_le z₀ hz₀_U).2
      have heq := N21_1Pair.radialMap_logRatio_integral (W := r.W) (T := s.toNNReal)
        (hWc.comp continuous_real_toNNReal).continuousOn hfz_s
      rw [heq, Real.coe_toNNReal s hs.1]
    have hld_t_cont : ContinuousOn (fun s : ℝ => logDeriv (r.dom s.toNNReal) (r.g s.toNNReal) s.toNNReal (o.f z₀) +
        dliftExt z₀ - QuantumZipper.logDerivFwd Wc (u s.toNNReal) z₀) I_T := by
      have hfz_dom_T : o.f z₀ ∈ r.dom (T₀) :=
        ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 le_rfl hWin).1 z₀ hz₀_U.1).2 hz0_D_T.2
      have hrad_c : ContinuousOn (fun s : ℝ => N21_1Pair.radialImageFactor r.W s (o.f z₀)) I_T := by
        have hWct := (hWc.comp continuous_real_toNNReal).continuousOn
        have h1 := (N21_3.continuousOn_radialMap2 (RadGen.isOpen_radialDomain hWct) (RadGen.continuousOn_radialMap hWct)).comp
          (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hfz_dom_T⟩)
        exact h1.mul (IGBlueprint.Lib.cis_continuousOn hWct)
      have hrad_D : MapsTo (fun s : ℝ => N21_1Pair.radialImageFactor r.W s (o.f z₀)) I_T D := fun s hs =>
        N21_1Pair.radialImageFactor_mem hs hfz_dom_T
      have hq_c : ContinuousOn (fun s : ℝ => N21_1Pair.radialDerivFactor (N21_1Pair.radialImageFactor r.W s (o.f z₀))) I_T :=
        N21_1Pair.continuousOn_radialDerivFactor.comp hrad_c hrad_D
      have hint_c : ContinuousOn (fun s : ℝ => ∫ v in (0 : ℝ)..s,
          N21_1Pair.radialDerivFactor (N21_1Pair.radialImageFactor r.W v (o.f z₀))) I_T :=
        fun s hs => (intervalIntegral.continuousOn_primitive_interval (hq_c.intervalIntegrable_of_Icc hT0)).continuousWithinAt
          (by rwa [uIcc_of_le hT0])
      have hldf_c : ContinuousOn (fun s : ℝ => QuantumZipper.logDerivFwd Wc (u s) z₀) I_T :=
        (InteractingSLE.Ito.continuousOn_logDerivFwd hWc_cont (hu_nonneg (T₀) le_rfl) hz0_D_T).comp
          hu_cont hmaps_u
      refine ((hint_c.add continuousOn_const).sub hldf_c).congr fun s hs => ?_
      have hs_le : s.toNNReal ≤ T₀ := Real.toNNReal_le_iff_le_coe.2 hs.2
      have hfz_s : o.f z₀ ∈ r.dom s.toNNReal :=
        ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 hs_le hWin).1 z₀ hz₀_U.1).2 (hU_sub_D s.toNNReal hs_le z₀ hz₀_U).2
      have heq := N21_1Pair.radialMap_logDeriv_integral (W := r.W) (T := s.toNNReal)
        (hWc.comp continuous_real_toNNReal).continuousOn hfz_s
      rw [heq, Real.coe_toNNReal s hs.1]
    have ht_l := htime_const _ _ hlr_t_cont hLl_t_cont fun s hs =>
      hexp_l s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) z₀ hz₀_U
    have ht_d := htime_const _ _ hld_t_cont hLd_t_cont fun s hs =>
      hexp_d s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) z₀ hz₀_U
    have h0_lr : logRatio (r.dom 0) (r.g 0) 0 (o.f z₀) = 0 := by
      have hfz0 : o.f z₀ ∈ r.dom 0 :=
        ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 (bot_le) hWin).1 z₀ hz₀_U.1).2 (hU_sub_D 0 (bot_le) z₀ hz₀_U).2
      rw [N21_1Pair.radialMap_logRatio_integral (hWc.comp continuous_real_toNNReal).continuousOn hfz0]
      simp
    have h0_ld : logDeriv (r.dom 0) (r.g 0) 0 (o.f z₀) = 0 := by
      have hfz0 : o.f z₀ ∈ r.dom 0 :=
        ((tube_fwdMap_chart hz_pos hval hlife hWc hW0 (bot_le) hWin).1 z₀ hz₀_U.1).2 (hU_sub_D 0 (bot_le) z₀ hz₀_U).2
      rw [N21_1Pair.radialMap_logDeriv_integral (hWc.comp continuous_real_toNNReal).continuousOn hfz0]
      simp
    have h0_ldf : QuantumZipper.logDerivFwd Wc (u 0) z₀ = 0 := by
      rw [show u 0 = 0 from up_zero, InteractingSLE.Coupling.MartMeans2.logDerivFwd_zero]
    simp only [Real.toNNReal_coe, Real.toNNReal_zero, h0_lr, h0_ld, h0_ldf, zero_add, sub_zero] at ht_l ht_d
    intro z hzU
    exact ⟨(hspatial z hzU).1.trans ht_l, (hspatial z hzU).2.trans ht_d⟩
  -- Compute the `t`-independent constant `K_diff` from `z₀` at `t = 0`:
  have hθ0_val : θ 0 = o.a.w + o.pivot := by
    dsimp only [θ]; rw [θp_zero hwc hε hεπ]
  have ha0_val : a_pt 0 = o.z := by
    dsimp only [a_pt]
    have hA0 : A 0 = o.z.im := Ap_zero
    have hC0 : C' 0 = o.z.re := by
      have hZ0 : Zp ε o.pivot w 0 = Real.cot (o.pivot / 2) := by
        rw [Zp, Yp_zero hwc hε hεπ, GapPath.gDrift_of_mem ⟨by linarith [(hYp_in 0 ⟨le_rfl, hT0⟩).1],
          by linarith [(hYp_in 0 ⟨le_rfl, hT0⟩).2]⟩]; ring
      dsimp only [C']; rw [Cp_zero, hZ0]; linarith [location_zero_val o hz_pos]
    rw [hA0, hC0]; apply Complex.ext <;> simp
  have hk0_z0 : k 0 z₀ = z₀ := by
    have hz0_ne : z₀ ≠ (Wc 0 : ℂ) := by
      rw [hWc0, Complex.ofReal_zero]
      intro h
      have him := congrArg Complex.im h
      simp at him
      linarith [(hOloc z₀ hz₀).1]
    dsimp only [k]; rw [show u 0 = 0 from up_zero, QuantumZipper.B5.fwdMap_zero_time Wc hz0_ne,
      hWc0, Complex.ofReal_zero, sub_zero, add_zero]
  -- Express `r.survivorMean + o.correction - o.calibration - targetDiff(a_t, k_t z) + chi q * Im(logDerivFwd)` on `U_ann` as `H_t (k t z)`!
  let g₁ := fun v : ℂ => Complex.log (I * (v - o.z)) - Complex.log (-I * (v - star o.z))
  let g₂ := fun v : ℂ => -2 * Complex.log (-I * (v - star o.z))
  let K₀ : ℝ := o.a.strength q * (o.a.w - (g₁ 0).im) - chi q * (o.a.w + π / 2 - (g₂ 0).im)
  let H_t : ℂ → ℝ := fun v =>
    (r.atCut o.a t).harmonic q C (SW.mobInv (A t) (C' t) (cis (θ t)) v) -
      ((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (v - star (a_pt t))) +
      (o.a.strength q - chi q) * (θ t - θ 0) + K₀ - o.calibration q b C
  have hU_eq_Ht : ∀ z ∈ U_ann,
      r.survivorMean o.a q b C t (o.f z) + correctionExt z - o.calibration q b C -
        targetDiff (o.a.strength q) b (a_pt t) (k t z) + chi q * (QuantumZipper.logDerivFwd Wc (u t) z).im =
      H_t (k t z) := by
    intro z hzU
    obtain ⟨hl_eq, hd_eq⟩ := hlog_const z hzU
    have hl_re : (logRatio (r.dom t) (r.g t) t (o.f z) + liftExt z).re =
        Real.log (‖k t z - a_pt t‖ / ‖k t z - star (a_pt t)‖) := by
      have hre := congrArg Complex.re hl_eq
      have hg1_0_re : (g₁ 0).re = 0 := by
        simp [g₁, Complex.log_re, norm_mul, Complex.norm_I, norm_neg, norm_star]
      have hre0 : (liftExt z₀ - L_l 0 z₀).re = 0 := by
        rw [hlift_eq z₀]; dsimp only [L_l]; rw [hk0_z0, ha0_val]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add, hg1_0_re, g₁]
        ring
      rw [hre0, Complex.sub_re] at hre
      have hre' : (logRatio (r.dom t) (r.g t) t (o.f z) + liftExt z).re = (L_l t z).re := by linarith
      rw [hre']
      dsimp only [L_l]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_add,
        Complex.log_re, norm_mul, Complex.norm_I, norm_neg, one_mul]
      have hn1 : ‖k t z - a_pt t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
        have := congrArg Complex.im h; linarith [hk_im_lt t ht z hzU]
      have hn2 : ‖k t z - star (a_pt t)‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
        have := congrArg Complex.im h; simp [a_pt] at this
        linarith [hk_im_pos t ht z hzU, hA_pos t ht]
      rw [Real.log_div hn1 hn2]
    have hl_im : (logRatio (r.dom t) (r.g t) t (o.f z) + liftExt z).im =
        (θ t - θ 0) + o.a.w - (g₁ 0).im +
        Complex.arg (I * (k t z - a_pt t)) - Complex.arg (-I * (k t z - star (a_pt t))) := by
      have him := congrArg Complex.im hl_eq
      rw [hlift_eq z₀] at him
      dsimp only [L_l] at him
      rw [hk0_z0, ha0_val] at him
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add,
        Complex.log_im, g₁] at him
      linarith
    have hd_im : (logDeriv (r.dom t) (r.g t) t (o.f z) + dliftExt z - QuantumZipper.logDerivFwd Wc (u t) z).im =
        (θ t - θ 0) + (o.a.w + π / 2) - (g₂ 0).im - 2 * Complex.arg (-I * (k t z - star (a_pt t))) := by
      have him := congrArg Complex.im hd_eq
      rw [hdlift_eq z₀] at him
      dsimp only [L_d] at him
      rw [hk0_z0, ha0_val] at him
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add,
        Complex.log_im, g₂, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofNat_im,
        Complex.div_ofNat_re, Complex.neg_re, Complex.neg_im] at him
      linarith
    have hstr : 2 * (o.a.strength q - chi q) = (2 + o.a.total) / Real.sqrt q := by
      unfold CircleWord.strength
      rw [add_sub_cancel_left, div_mul_eq_div_div]
      ring
    unfold Radial.survivorMean correctionExt targetDiff
    dsimp only [H_t, K₀]
    rw [hrg_eq_mobInv t ht z (hU_sub_D t ht z hzU)]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_im] at hl_re hl_im hd_im
    linear_combination b * hl_re + o.a.strength q * hl_im - chi q * hd_im -
      Complex.arg (-I * (k t z - star (a_pt t))) * hstr
  obtain ⟨hlift_eq_round,hdlift_eq_round⟩ := opening_lift_dlift_formula hR hz
  -- Now identify `H_t (v + Wc (u t)) = u_t v` on ALL of `H` via `IsBoundedHarmonicExtension` uniqueness!
  let VL : Fin o.word.left.length → ℝ := fun j => limg Wc (o.word.xL j) (u t) - Wc (u t)
  let VR : Fin o.word.right.length → ℝ := fun j => rightImg Wc (o.word.xR j) (u t) - Wc (u t)
  let H_shift : ℂ → ℝ := fun v => H_t (v + (Wc (u t) : ℂ))
  have hH_harm : Harmonic QuantumZipper.H H_shift := by
    have hmob_diff : DifferentiableOn ℂ (fun v => SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)))
        QuantumZipper.H := fun v hvH => by
      have hne : v + (Wc (u t) : ℂ) ≠ star (a_pt t) := fun h => by
        have := congrArg Complex.im h; simp [a_pt] at this
        linarith [show 0 < v.im from hvH, hA_pos t ht]
      have hev : (fun w => SW.mobInv (A t) (C' t) (cis (θ t)) (w + (Wc (u t) : ℂ))) =ᶠ[𝓝 v]
          fun w => cis (θ t) * (w + (Wc (u t) : ℂ) - a_pt t) / (w + (Wc (u t) : ℂ) - star (a_pt t)) :=
        Eventually.mono (QuantumZipper.isOpen_H.mem_nhds hvH) fun w hwH =>
          hmobInv_formula t (w + (Wc (u t) : ℂ)) fun h => by
            have := congrArg Complex.im h; simp [a_pt] at this
            linarith [show 0 < w.im from hwH, hA_pos t ht]
      have hd : DifferentiableAt ℂ (fun w => cis (θ t) * (w + (Wc (u t) : ℂ) - a_pt t) /
          (w + (Wc (u t) : ℂ) - star (a_pt t))) v :=
        (differentiableAt_const _ |>.mul ((differentiableAt_id.add (differentiableAt_const _)).sub
          (differentiableAt_const _))).div
          ((differentiableAt_id.add (differentiableAt_const _)).sub (differentiableAt_const _))
          (sub_ne_zero.2 hne)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    have hmob_maps : MapsTo (fun v => SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)))
        QuantumZipper.H D := fun v hvH => by
      simpa [D, Metric.mem_ball, dist_zero_right] using
        SW.norm_mobInv_lt (C := C' t) (hA_pos t ht) (norm_cis (θ t)) (by simpa using hvH)
    have h1 : Harmonic QuantumZipper.H (fun v => (r.atCut o.a t).harmonic q C
        (SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)))) :=
      LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D QuantumZipper.isOpen_H
        (N21_1.harmonic_harmonic (r.atCut o.a t) q C) hmob_diff hmob_maps
    have hlog_d : DifferentiableOn ℂ (fun v => Complex.log (-I * (v + (Wc (u t) : ℂ) - star (a_pt t))))
        QuantumZipper.H := fun v hvH =>
      ((Complex.differentiableAt_log (Or.inl (re_neg_I_mul_sub_star_pos (by
        have : (a_pt t).im = A t := by simp [a_pt]
        simp only [Complex.add_im, Complex.ofReal_im, add_zero]
        linarith [show 0 < v.im from hvH, hA_pos t ht])))).comp v
        (((differentiableAt_id.add (differentiableAt_const _)).sub (differentiableAt_const _)).const_mul (-I))).differentiableWithinAt
    intro v hvH
    have h2 : InnerProductSpace.HarmonicAt (fun w => Complex.arg (-I * (w + (Wc (u t) : ℂ) - star (a_pt t)))) v :=
      (InnerProductSpace.harmonicAt_congr_nhds
        (Eventually.of_forall fun w => (Complex.log_im _).symm)).2
        (hlog_d.analyticOnNhd QuantumZipper.isOpen_H v hvH).harmonicAt_im
    exact ((((h1 v hvH).sub (h2.const_smul _)).add (InnerProductSpace.harmonicAt_const _)).add (InnerProductSpace.harmonicAt_const _)).sub (InnerProductSpace.harmonicAt_const _)
  have hH_bdd : ∃ M : ℝ, ∀ v ∈ QuantumZipper.H, |H_shift v| ≤ M := by
    let a' := r.atCut o.a t
    refine ⟨|C| + |(a'.w + (∑ i, a'.ρ i * a'.v i) / 2) / Real.sqrt q| +
      |2 / Real.sqrt q| * π + (∑ i : a'.Idx, |a'.ρ i / Real.sqrt q| * π) +
      |(2 + o.a.total) / Real.sqrt q| * π + |(o.a.strength q - chi q) * (θ t - θ 0)| +
      |K₀| + |o.calibration q b C|, fun v _ => ?_⟩
    have hha : |a'.harmonic q C (SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)))| ≤
        |C| + |(a'.w + (∑ i, a'.ρ i * a'.v i) / 2) / Real.sqrt q| +
        |2 / Real.sqrt q| * π + ∑ i : a'.Idx, |a'.ρ i / Real.sqrt q| * π := by
      unfold CircleWord.harmonic
      have hsum : |∑ i : a'.Idx, a'.ρ i / Real.sqrt q *
          Complex.arg (1 - SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)) * cis (-a'.v i))| ≤
          ∑ i : a'.Idx, |a'.ρ i / Real.sqrt q| * π :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _))
      have h1 := abs_sub (C - (a'.w + (∑ i, a'.ρ i * a'.v i) / 2) / Real.sqrt q -
        2 / Real.sqrt q * Complex.arg (1 - SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)) * cis (-a'.w)))
        (∑ i : a'.Idx, a'.ρ i / Real.sqrt q *
          Complex.arg (1 - SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)) * cis (-a'.v i)))
      have h2 := abs_sub (C - (a'.w + (∑ i, a'.ρ i * a'.v i) / 2) / Real.sqrt q)
        (2 / Real.sqrt q * Complex.arg (1 - SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)) * cis (-a'.w)))
      have h3 := abs_sub C ((a'.w + (∑ i, a'.ρ i * a'.v i) / 2) / Real.sqrt q)
      have h4 : |2 / Real.sqrt q * Complex.arg (1 - SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ)) * cis (-a'.w))| ≤
          |2 / Real.sqrt q| * π := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
      linarith
    have harg : |((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (v + (Wc (u t) : ℂ) - star (a_pt t)))| ≤
        |(2 + o.a.total) / Real.sqrt q| * π := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    dsimp only [H_shift, H_t]
    have h1 := abs_sub (a'.harmonic q C (SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ))) -
      ((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (v + (Wc (u t) : ℂ) - star (a_pt t))) +
      (o.a.strength q - chi q) * (θ t - θ 0) + K₀) (o.calibration q b C)
    have h2 := abs_add_le (a'.harmonic q C (SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ))) -
      ((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (v + (Wc (u t) : ℂ) - star (a_pt t))) +
      (o.a.strength q - chi q) * (θ t - θ 0)) K₀
    have h3 := abs_add_le (a'.harmonic q C (SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ))) -
      ((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (v + (Wc (u t) : ℂ) - star (a_pt t))))
      ((o.a.strength q - chi q) * (θ t - θ 0))
    have h4 := abs_sub (a'.harmonic q C (SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ))))
      (((2 + o.a.total) / Real.sqrt q) * Complex.arg (-I * (v + (Wc (u t) : ℂ) - star (a_pt t))))
    linarith
  -- Boundary values on `ℝ \ forceJumpSet VL VR`!
  obtain ⟨hForceL, hForceR⟩ := opening_bb_sign_and_force_coords hv hval hlife hWc hW0 hV0 hGap
  have hH_bdry : ∀ x ∉ forceJumpSet VL VR,
      Tendsto H_shift (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (forceBoundaryData q o.word.ρL o.word.ρR VL VR x)) := by
    -- Real-line angle parametrization `φ_t y := θ t + π - 2 * arg(-I * (y - star (a_pt t)))`
    let ψ_t : ℝ → ℝ := fun y => Complex.arg (-I * ((y : ℂ) - star (a_pt t)))
    let φ_t : ℝ → ℝ := fun y => θ t + π - 2 * ψ_t y
    have hmob_real : ∀ y : ℝ, SW.mobInv (A t) (C' t) (cis (θ t)) (y : ℂ) = cis (φ_t y) := fun y => by
      have hne : (y : ℂ) ≠ star (a_pt t) := fun h => by
        have := congrArg Complex.im h; simp [a_pt] at this; linarith [hA_pos t ht]
      rw [hmobInv_formula t (y : ℂ) hne]
      have hst : (y : ℂ) - a_pt t = star ((y : ℂ) - star (a_pt t)) := by simp
      have hnorm : ‖-I * ((y : ℂ) - star (a_pt t))‖ ≠ 0 :=
        norm_ne_zero_iff.2 (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (sub_ne_zero.2 hne))
      have h1 : -I * ((y : ℂ) - star (a_pt t)) = (‖-I * ((y : ℂ) - star (a_pt t))‖ : ℂ) * cis (ψ_t y) := by
        dsimp only [ψ_t, cis]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
      have h2 : I * ((y : ℂ) - a_pt t) = (‖-I * ((y : ℂ) - star (a_pt t))‖ : ℂ) * cis (-ψ_t y) := by
        have hc : I * ((y : ℂ) - a_pt t) = star (-I * ((y : ℂ) - star (a_pt t))) := by
          rw [hst]; simp
        rw [hc, h1, map_mul, Complex.star_def, Complex.conj_ofReal]
        congr 1; unfold cis; rw [← Complex.exp_conj]; simp
      have hdiv : cis (-ψ_t y) / cis (ψ_t y) = cis (-2 * ψ_t y) := by
        unfold cis; rw [← Complex.exp_sub]; congr 1; push_cast; ring
      have hcis_eq : ((y : ℂ) - a_pt t) / ((y : ℂ) - star (a_pt t)) = -cis (-2 * ψ_t y) := by
        have ha : (y : ℂ) - a_pt t = (I * ((y : ℂ) - a_pt t)) / I := by field_simp [I_ne_zero]
        have hb : (y : ℂ) - star (a_pt t) = (-I * ((y : ℂ) - star (a_pt t))) / (-I) := by field_simp [I_ne_zero]
        rw [ha, hb, h1, h2]
        field_simp [I_ne_zero, hnorm, Complex.exp_ne_zero]
        rw [← hdiv]; field_simp [Complex.exp_ne_zero]; ring
      rw [mul_div_assoc, hcis_eq]
      dsimp only [φ_t]
      unfold cis
      rw [show ((θ t + π - 2 * ψ_t y : ℝ) : ℂ) * I = (θ t : ℂ) * I + (π : ℂ) * I + ((-2 * ψ_t y : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hψ_mem : ∀ y : ℝ, ψ_t y ∈ Ioo (-(π / 2)) (π / 2) := fun y => by
      have hre : 0 < (-I * ((y : ℂ) - star (a_pt t))).re := re_neg_I_mul_sub_star_pos (by
        have : (a_pt t).im = A t := by simp [a_pt]
        simp; linarith [hA_pos t ht])
      exact abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    have hφ_mem : ∀ y : ℝ, φ_t y ∈ Ioo (θ t) (θ t + 2 * π) := fun y => by
      dsimp only [φ_t]; constructor <;> linarith [(hψ_mem y).1, (hψ_mem y).2]
    have hcot_φ : ∀ y : ℝ, A t * Real.cot ((θ t - φ_t y) / 2) + C' t = y := fun y => by
      have hne : Real.sin ((θ t - φ_t y) / 2) ≠ 0 := by
        have h1 := hφ_mem y
        have h2 : Real.sin ((φ_t y - θ t) / 2) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith [h1.1]) (by linarith [h1.2])
        have e : (θ t - φ_t y) / 2 = -((φ_t y - θ t) / 2) := by ring
        rw [e, Real.sin_neg]; linarith
      have h1 : SW.mob (A t) (C' t) (cis (θ t)) (cis (φ_t y)) = (A t * Real.cot ((θ t - φ_t y) / 2) + C' t : ℝ) := by
        rw [SW.mob_eq, SW.cay_cis hne]; push_cast; ring
      have h2 : SW.mob (A t) (C' t) (cis (θ t)) (cis (φ_t y)) = (y : ℂ) := by
        rw [← hmob_real y]
        exact SW.mob_mobInv (hA_pos t ht).ne' (Complex.exp_ne_zero _) (by
          intro h; have := congrArg Complex.im h; simp at this; linarith [hA_pos t ht])
      exact Complex.ofReal_injective (h1.symm.trans h2)
    have hφ_cmp : ∀ {α y : ℝ}, α ∈ Ioo (θ t) (θ t + 2 * π) →
        (φ_t y < α ↔ y < A t * Real.cot ((θ t - α) / 2) + C' t) ∧
        (α < φ_t y ↔ A t * Real.cot ((θ t - α) / 2) + C' t < y) ∧
        (φ_t y = α ↔ y = A t * Real.cot ((θ t - α) / 2) + C' t) := by
      intro α y hα
      have hcot_strict : StrictAntiOn Real.cot (Ioo 0 π) := fun a ha b hb hab => by
        rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
        have hsa := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
        have hsb := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
        rw [div_lt_div_iff₀ hsb hsa]
        have hsin := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith [ha.1, hb.2])
        rw [Real.sin_sub] at hsin; linarith
      have h_eq : ∀ u : ℝ, A t * Real.cot ((θ t - u) / 2) + C' t = -A t * Real.cot ((u - θ t) / 2) + C' t := fun u => by
        rw [show (θ t - u) / 2 = -((u - θ t) / 2) by ring, cot_neg_local]; ring
      have ha_m : (α - θ t) / 2 ∈ Ioo 0 π := ⟨by linarith [hα.1], by linarith [hα.2]⟩
      have hy_m : (φ_t y - θ t) / 2 ∈ Ioo 0 π := ⟨by linarith [(hφ_mem y).1], by linarith [(hφ_mem y).2]⟩
      have hy_val : y = -A t * Real.cot ((φ_t y - θ t) / 2) + C' t := by
        rw [← hcot_φ y, h_eq]
      have hAt : 0 < A t := hA_pos t ht
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [hy_val, h_eq]; have := hcot_strict hy_m ha_m (by linarith); nlinarith
      · by_contra hge; push_neg at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hy_val, h_eq] at h; exact lt_irrefl _ h
        · rw [hy_val, h_eq] at h; have := hcot_strict ha_m hy_m (by linarith); nlinarith
      · rw [hy_val, h_eq]; have := hcot_strict ha_m hy_m (by linarith); nlinarith
      · by_contra hle; push_neg at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [hy_val, h_eq] at h; exact lt_irrefl _ h
        · rw [hy_val, h_eq] at h; have := hcot_strict hy_m ha_m (by linarith); nlinarith
      · rw [← hcot_φ y, h]
      · by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hcot_strict hy_m ha_m (by linarith); rw [hy_val, h_eq] at h; nlinarith
        · have := hcot_strict ha_m hy_m (by linarith); rw [hy_val, h_eq] at h; nlinarith
    -- Compute the `t`-independent constant `c_const` in `H_t y - forceBoundaryData ... (y - Wc (u t))`!
    let c_const : ℝ :=
      C + (lam q * 1 + ∑ i : o.a.Idx, lam q * o.a.ρ i * (1 / 2 + (o.a.turns i : ℝ))) +
      K₀ - o.calibration q b C - (o.a.strength q - chi q) * (θ 0 + π) + lam q
    -- Helper: at ANY `s ≤ T₀` (in particular `s = 0` and `s = t`), compute `H_s` on `ℝ` off marks!
    have hH_t_real_formula : ∀ y : ℝ, y - Wc (u t) ∉ forceJumpSet VL VR →
        H_t (y : ℂ) = forceBoundaryData q o.word.ρL o.word.ρR VL VR (y - Wc (u t)) + c_const := by
      intro y hy
      have hyW : y ≠ Wc (u t) := fun h => hy (Or.inl (sub_eq_zero.2 h))
      have hyL : ∀ j : Fin o.word.left.length, y ≠ limg Wc (o.word.xL j) (u t) := fun j h =>
        hy (Or.inr (Or.inl ⟨j, by dsimp only [VL]; linarith⟩))
      have hyR : ∀ j : Fin o.word.right.length, y ≠ rightImg Wc (o.word.xR j) (u t) := fun j h =>
        hy (Or.inr (Or.inr ⟨j, by dsimp only [VR]; linarith⟩))
      -- Compute `Wc (u t)` and `limg`/`rightImg` as `A t * cot((θ t - α)/2) + C' t`:
      have hYp_t : Yp ε o.pivot w t ∈ Ioo 0 (2 * π) :=
        ⟨by linarith [(hYp_in t htIcc).1], by linarith [(hYp_in t htIcc).2]⟩
      have hθ_sub_W : θ t - r.W t = Yp ε o.pivot w t := by
        have := WinDet.θp_sub (ε := ε) (y0 := o.pivot) (w := w) (o.a.w + o.pivot) (t : ℝ)
        simpa [θ, w, hW0] using this
      have hαw_mem : r.W t + 2 * π ∈ Ioo (θ t) (θ t + 2 * π) := ⟨by linarith [hYp_t.2], by linarith [hYp_t.1]⟩
      have hWc_cot : A t * Real.cot ((θ t - (r.W t + 2 * π)) / 2) + C' t = Wc (u t) := by
        rw [hWin.chordDriver_clock htIcc]; unfold wch
        have h1 : (θ t - (r.W t + 2 * π)) / 2 = Yp ε o.pivot w t / 2 - π := by linarith
        rw [h1, cot_sub_pi_local]
        have hin_t : Yp ε o.pivot w t ∈ Icc ε (2 * π - ε) :=
          ⟨by linarith [(hYp_in t htIcc).1], by linarith [(hYp_in t htIcc).2]⟩
        have hzc := zc_eq_of_inside (k := 0) (fun _ _ => rfl) (by simp [w, hW0]) t.2 hin_t
        rw [hzc, Zp, GapPath.gDrift_of_mem hin_t]; ring
      have hfl_W : (⌊(φ_t y - r.W t) / (2 * π)⌋ : ℝ) = if Wc (u t) ≤ y then 1 else 0 := by
        rcases lt_or_gt_of_ne hyW with hlt | hgt
        · rw [if_neg (not_le.2 hlt)]
          have hφlt := (hφ_cmp hαw_mem).1.2 (by rwa [hWc_cot])
          have h0 : 0 ≤ (φ_t y - r.W t) / (2 * π) := div_nonneg (by linarith [(hφ_mem y).1, hYp_t.1]) (by positivity)
          have h1 : (φ_t y - r.W t) / (2 * π) < 1 := (div_lt_one (by positivity)).2 (by linarith)
          exact_mod_cast Int.floor_eq_iff.2 ⟨by simpa using h0, by simpa using h1⟩
        · rw [if_pos hgt.le]
          have hφgt := (hφ_cmp hαw_mem).2.1.2 (by rwa [hWc_cot])
          have h1 : 1 ≤ (φ_t y - r.W t) / (2 * π) := (one_le_div (by positivity)).2 (by linarith)
          have h2 : (φ_t y - r.W t) / (2 * π) < 2 := (div_lt_iff₀ (by positivity)).2 (by linarith [(hφ_mem y).2, hYp_t.2])
          exact_mod_cast Int.floor_eq_iff.2 ⟨by simpa using h1, by norm_num; exact h2⟩
      have hcis_w_ne : cis (φ_t y) ≠ cis (r.W t) := by
        intro heq
        obtain ⟨m, hm⟩ := cis_eq_iff_local.1 heq
        have hφ_in := hφ_mem y
        have hm1 : m = 1 := by
          have : (m : ℝ) * (2 * π) = φ_t y - r.W t := by linarith
          have hpos : 0 < (m : ℝ) := by nlinarith [hφ_in.1, hYp_t.1, Real.pi_pos]
          have hlt2 : (m : ℝ) < 2 := by nlinarith [hφ_in.2, hYp_t.2, Real.pi_pos]
          have h1 : 0 < m := by exact_mod_cast hpos
          have h2 : m < 2 := by exact_mod_cast hlt2
          omega
        subst hm1
        exact hyW ((hφ_cmp hαw_mem).2.2.1 (by linarith) |>.trans hWc_cot)
      have hfl_L : ∀ j : Fin o.word.left.length,
          let i := openingIdxL o j
          cis (φ_t y) ≠ cis (r.V i.val t) ∧
          (⌊(φ_t y - r.V i.val t) / (2 * π)⌋ : ℝ) - (o.a.turns i : ℝ) =
            -(if y < limg Wc (o.word.xL j) (u t) then 1 else 0) := by
        intro j; dsimp only
        let i := openingIdxL o j
        obtain ⟨hbb_m, hforce_eq⟩ := hForceL j t ht
        have hθ_sub_V : θ t - r.V i.val t - 2 * π * (o.a.turns i : ℝ) =
            2 * bb ε o.pivot w (fun s => r.gap o.a i s.toNNReal) t := by
          unfold bb; simp only [Real.toNNReal_coe, Radial.gap, CircleWord.offset]; linarith
        let α_i : ℝ := r.V i.val t + 2 * π * (o.a.turns i : ℝ)
        have hαi_mem : α_i ∈ Ioo (θ t) (θ t + 2 * π) := ⟨by linarith [hbb_m.2], by linarith [hbb_m.1]⟩
        have hVL_cot : A t * Real.cot ((θ t - α_i) / 2) + C' t = limg Wc (o.word.xL j) (u t) := by
          rw [hforce_eq]; unfold Vh
          have e : (θ t - α_i) / 2 = bb ε o.pivot w (fun s => r.gap o.a i s.toNNReal) t := by dsimp only [α_i]; linarith
          rw [e]
        have hcis_ne : cis (φ_t y) ≠ cis (r.V i.val t) := by
          intro heq
          obtain ⟨m, hm⟩ := cis_eq_iff_local.1 heq
          have hmt : m = o.a.turns i := by
            have h1 : ((m - o.a.turns i : ℤ) : ℝ) * (2 * π) = φ_t y - α_i := by
              push_cast; dsimp only [α_i]; linarith
            have hlt1 : ((m - o.a.turns i : ℤ) : ℝ) < 1 := by
              nlinarith [(hφ_mem y).2, hαi_mem.1, Real.pi_pos]
            have hgt1 : (-1 : ℝ) < ((m - o.a.turns i : ℤ) : ℝ) := by
              nlinarith [(hφ_mem y).1, hαi_mem.2, Real.pi_pos]
            have h2 : m - o.a.turns i < 1 := by exact_mod_cast hlt1
            have h3 : -1 < m - o.a.turns i := by exact_mod_cast hgt1
            omega
          subst hmt
          exact hyL j ((hφ_cmp hαi_mem).2.2.1 (by dsimp only [α_i]; linarith) |>.trans hVL_cot)
        refine ⟨hcis_ne, ?_⟩
        rcases lt_or_gt_of_ne (hyL j) with hlt | hgt
        · rw [if_pos hlt]
          have hφlt := (hφ_cmp hαi_mem).1.2 (by rwa [hVL_cot])
          have h1 : ((o.a.turns i - 1 : ℤ) : ℝ) ≤ (φ_t y - r.V i.val t) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]; push_cast; dsimp only [α_i] at hαi_mem; linarith [(hφ_mem y).1, hαi_mem.2]
          have h2 : (φ_t y - r.V i.val t) / (2 * π) < ((o.a.turns i - 1 : ℤ) : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]; push_cast; dsimp only [α_i] at hφlt; linarith
          have hfl : ⌊(φ_t y - r.V i.val t) / (2 * π)⌋ = o.a.turns i - 1 := Int.floor_eq_iff.2 ⟨h1, h2⟩
          rw [hfl]; push_cast; ring
        · rw [if_neg (not_lt.2 hgt.le)]
          have hφgt := (hφ_cmp hαi_mem).2.1.2 (by rwa [hVL_cot])
          have h1 : (o.a.turns i : ℝ) ≤ (φ_t y - r.V i.val t) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]; dsimp only [α_i] at hφgt; linarith
          have h2 : (φ_t y - r.V i.val t) / (2 * π) < (o.a.turns i : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]; dsimp only [α_i] at hαi_mem; linarith [(hφ_mem y).2, hαi_mem.1]
          have hfl : ⌊(φ_t y - r.V i.val t) / (2 * π)⌋ = o.a.turns i := Int.floor_eq_iff.2 ⟨h1, h2⟩
          rw [hfl]; ring
      have hfl_R : ∀ j : Fin o.word.right.length,
          let i := openingIdxR o j
          cis (φ_t y) ≠ cis (r.V i.val t) ∧
          (⌊(φ_t y - r.V i.val t) / (2 * π)⌋ : ℝ) - (o.a.turns i : ℝ) =
            if rightImg Wc (o.word.xR j) (u t) ≤ y then 1 else 0 := by
        intro j; dsimp only
        let i := openingIdxR o j
        obtain ⟨hbb_m, hforce_eq⟩ := hForceR j t ht
        have hθ_sub_V : θ t - r.V i.val t - 2 * π * (o.a.turns i : ℝ) =
            2 * bb ε o.pivot w (fun s => r.gap o.a i s.toNNReal) t := by
          unfold bb; simp only [Real.toNNReal_coe, Radial.gap, CircleWord.offset]; linarith
        let α_i : ℝ := r.V i.val t + 2 * π * ((o.a.turns i : ℝ) + 1)
        have hαi_mem : α_i ∈ Ioo (θ t) (θ t + 2 * π) := ⟨by linarith [hbb_m.2], by linarith [hbb_m.1]⟩
        have hVR_cot : A t * Real.cot ((θ t - α_i) / 2) + C' t = rightImg Wc (o.word.xR j) (u t) := by
          rw [hforce_eq]; unfold Vh
          have e : (θ t - α_i) / 2 = bb ε o.pivot w (fun s => r.gap o.a i s.toNNReal) t - π := by
            dsimp only [α_i]; linarith
          rw [e, cot_sub_pi_local]
        have hcis_ne : cis (φ_t y) ≠ cis (r.V i.val t) := by
          intro heq
          obtain ⟨m, hm⟩ := cis_eq_iff_local.1 heq
          have hmt : m = o.a.turns i + 1 := by
            have h1 : ((m - (o.a.turns i + 1) : ℤ) : ℝ) * (2 * π) = φ_t y - α_i := by
              push_cast; dsimp only [α_i]; linarith
            have hlt1 : ((m - (o.a.turns i + 1) : ℤ) : ℝ) < 1 := by
              nlinarith [(hφ_mem y).2, hαi_mem.1, Real.pi_pos]
            have hgt1 : (-1 : ℝ) < ((m - (o.a.turns i + 1) : ℤ) : ℝ) := by
              nlinarith [(hφ_mem y).1, hαi_mem.2, Real.pi_pos]
            have h2 : m - (o.a.turns i + 1) < 1 := by exact_mod_cast hlt1
            have h3 : -1 < m - (o.a.turns i + 1) := by exact_mod_cast hgt1
            omega
          subst hmt
          exact hyR j ((hφ_cmp hαi_mem).2.2.1 (by dsimp only [α_i]; push_cast; linarith) |>.trans hVR_cot)
        refine ⟨hcis_ne, ?_⟩
        rcases lt_or_gt_of_ne (hyR j) with hlt | hgt
        · rw [if_neg (not_le.2 hlt)]
          have hφlt := (hφ_cmp hαi_mem).1.2 (by rwa [hVR_cot])
          have h1 : (o.a.turns i : ℝ) ≤ (φ_t y - r.V i.val t) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]; dsimp only [α_i] at hαi_mem; linarith [(hφ_mem y).1, hαi_mem.2]
          have h2 : (φ_t y - r.V i.val t) / (2 * π) < (o.a.turns i : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]; dsimp only [α_i] at hφlt; linarith
          have hfl : ⌊(φ_t y - r.V i.val t) / (2 * π)⌋ = o.a.turns i := Int.floor_eq_iff.2 ⟨h1, h2⟩
          rw [hfl]; ring
        · rw [if_pos hgt.le]
          have hφgt := (hφ_cmp hαi_mem).2.1.2 (by rwa [hVR_cot])
          have h1 : ((o.a.turns i + 1 : ℤ) : ℝ) ≤ (φ_t y - r.V i.val t) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]; push_cast; dsimp only [α_i] at hφgt; linarith
          have h2 : (φ_t y - r.V i.val t) / (2 * π) < ((o.a.turns i + 1 : ℤ) : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]; push_cast; dsimp only [α_i] at hαi_mem; linarith [(hφ_mem y).2, hαi_mem.1]
          have hfl : ⌊(φ_t y - r.V i.val t) / (2 * π)⌋ = o.a.turns i + 1 := Int.floor_eq_iff.2 ⟨h1, h2⟩
          rw [hfl]; push_cast; ring
      -- Assemble `H_t y` from `circleWord_harmonic_cis_eq` + `opening_sum_idx_split`!
      have ha'_cis_v : ∀ i' : (r.atCut o.a t).Idx, cis (φ_t y) ≠ cis ((r.atCut o.a t).v i') := by
        intro i'
        have hi'_lt : i'.val < o.a.data.length := by simpa [Radial.atCut] using i'.isLt
        let i : o.a.Idx := ⟨i'.val, hi'_lt⟩
        have hv_eq : (r.atCut o.a t).v i' = r.V i.val t := by
          unfold Radial.atCut CircleWord.v; simp [List.get_eq_getElem, i]
        rw [hv_eq]
        have hne_p := gap_ne_pivot_of_valid hv i
        have hi_mem : i ∈ List.ofFn (fun k : o.a.Idx => k) := List.mem_ofFn.2 ⟨i, rfl⟩
        rcases lt_or_gt_of_ne hne_p with hl | hr
        · have hm : i ∈ (List.ofFn (fun k : o.a.Idx => k)).filter (fun k => decide (o.a.gap k < o.pivot)) :=
            List.mem_filter.2 ⟨hi_mem, decide_eq_true hl⟩
          obtain ⟨j0, hj0⟩ := List.mem_iff_get.1 hm
          let j : Fin o.word.right.length := ⟨j0.val, by simpa [Opening.word] using j0.isLt⟩
          have hj_eq : openingIdxR o j = i := hj0
          rw [← hj_eq]; exact (hfl_R j).1
        · have hm : i ∈ (List.ofFn (fun k : o.a.Idx => k)).reverse.filter (fun k => decide (o.pivot < o.a.gap k)) :=
            List.mem_filter.2 ⟨List.mem_reverse.2 hi_mem, decide_eq_true hr⟩
          obtain ⟨j0, hj0⟩ := List.mem_iff_get.1 hm
          let j : Fin o.word.left.length := ⟨j0.val, by simpa [Opening.word] using j0.isLt⟩
          have hj_eq : openingIdxL o j = i := hj0
          rw [← hj_eq]; exact (hfl_L j).1
      have hcw := circleWord_harmonic_cis_eq (r.atCut o.a t) hq C (φ_t y) hcis_w_ne ha'_cis_v
      have ha'_tot : (r.atCut o.a t).total = o.a.total := by
        unfold CircleWord.total Radial.atCut CircleWord.ρ
        refine Finset.sum_bij (fun i' _ => ⟨i'.val, by simpa using i'.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by simp⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i' _ => by simp [List.get_eq_getElem])
      have ha'_str : (r.atCut o.a t).strength q = o.a.strength q := by
        unfold CircleWord.strength; rw [ha'_tot]
      have ha'_sum : ∑ i' : (r.atCut o.a t).Idx,
          lam q * (r.atCut o.a t).ρ i' * (1 / 2 + (⌊(φ_t y - (r.atCut o.a t).v i') / (2 * π)⌋ : ℝ)) =
          ∑ i : o.a.Idx, lam q * o.a.ρ i * (1 / 2 + (⌊(φ_t y - r.V i.val t) / (2 * π)⌋ : ℝ)) := by
        refine Finset.sum_bij (fun i' _ => ⟨i'.val, by simpa [Radial.atCut] using i'.isLt⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by simp [Radial.atCut]⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i' _ => by unfold Radial.atCut CircleWord.ρ CircleWord.v; simp [List.get_eq_getElem])
      have hH_rew : H_t (y : ℂ) =
          (r.atCut o.a t).harmonic q C (cis (φ_t y)) + (o.a.strength q - chi q) * φ_t y +
          (K₀ - o.calibration q b C - (o.a.strength q - chi q) * (θ 0 + π)) := by
        dsimp only [H_t]; rw [hmob_real y]
        have hstr : 2 * (o.a.strength q - chi q) = (2 + o.a.total) / Real.sqrt q := by
          unfold CircleWord.strength
          rw [add_sub_cancel_left, div_mul_eq_div_div]
          ring
        dsimp only [φ_t, ψ_t]
        linear_combination (Complex.arg (-I * ((y : ℂ) - star (a_pt t)))) * hstr
      rw [hH_rew, ← ha'_str, hcw, ha'_sum, show (r.atCut o.a t).w = r.W t from rfl, hfl_W]
      have hsplit1 : ∑ i : o.a.Idx, lam q * o.a.ρ i * (1 / 2 + (⌊(φ_t y - r.V i.val t) / (2 * π)⌋ : ℝ)) =
          (∑ i : o.a.Idx, lam q * o.a.ρ i * (1 / 2 + (o.a.turns i : ℝ))) +
          ∑ i : o.a.Idx, lam q * o.a.ρ i * ((⌊(φ_t y - r.V i.val t) / (2 * π)⌋ : ℝ) - (o.a.turns i : ℝ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit1, opening_sum_idx_split hv]
      have hL_sum : ∑ j : Fin o.word.left.length, lam q * o.a.ρ (openingIdxL o j) *
          ((⌊(φ_t y - r.V (openingIdxL o j).val t) / (2 * π)⌋ : ℝ) - (o.a.turns (openingIdxL o j) : ℝ)) =
          -(lam q * ∑ j : Fin o.word.left.length, if y - Wc (u t) < VL j then o.word.ρL j else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hfl_L j).2, opening_word_ρL_eq o j]
        have hiff : y < limg Wc (o.word.xL j) (u t) ↔ y - Wc (u t) < VL j := by dsimp only [VL]; constructor <;> intro h <;> linarith
        by_cases hc : y < limg Wc (o.word.xL j) (u t)
        · rw [if_pos hc, if_pos (hiff.1 hc)]; ring
        · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]; ring
      have hR_sum : ∑ j : Fin o.word.right.length, lam q * o.a.ρ (openingIdxR o j) *
          ((⌊(φ_t y - r.V (openingIdxR o j).val t) / (2 * π)⌋ : ℝ) - (o.a.turns (openingIdxR o j) : ℝ)) =
          lam q * ∑ j : Fin o.word.right.length, if VR j ≤ y - Wc (u t) then o.word.ρR j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(hfl_R j).2, opening_word_ρR_eq o j]
        have hiff : rightImg Wc (o.word.xR j) (u t) ≤ y ↔ VR j ≤ y - Wc (u t) := by dsimp only [VR]; constructor <;> intro h <;> linarith
        by_cases hc : rightImg Wc (o.word.xR j) (u t) ≤ y
        · rw [if_pos hc, if_pos (hiff.1 hc)]; ring
        · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]; ring
      rw [hL_sum, hR_sum]
      -- Match with `forceBoundaryData q o.word.ρL o.word.ρR VL VR (y - Wc (u t))`!
      have hVL_le0 : ∀ j, VL j ≤ 0 := fun j => by
        dsimp only [VL, limg]
        have h1 := le_rightImg hWc_cont.neg (-o.word.xL j) hu_t_nonneg
        linarith
      have hVR_ge0 : ∀ j, 0 ≤ VR j := fun j => by
        dsimp only [VR]
        have h1 := le_rightImg hWc_cont (o.word.xR j) hu_t_nonneg
        linarith
      have hFBD : forceBoundaryData q o.word.ρL o.word.ρR VL VR (y - Wc (u t)) =
          lam q * (-1 + 2 * (if Wc (u t) ≤ y then (1 : ℝ) else 0) -
            (∑ j : Fin o.word.left.length, if y - Wc (u t) < VL j then o.word.ρL j else 0) +
            (∑ j : Fin o.word.right.length, if VR j ≤ y - Wc (u t) then o.word.ρR j else 0)) := by
        unfold forceBoundaryData
        have hlam : InteractingSLE.sleLambda q = lam q := rfl
        rw [hlam]
        by_cases hsign : y - Wc (u t) < 0
        · rw [if_pos hsign, if_neg (by linarith)]
          have hR0 : (∑ j : Fin o.word.right.length, if VR j ≤ y - Wc (u t) then o.word.ρR j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by linarith [hVR_ge0 j])
          rw [hR0]; ring
        · push_neg at hsign
          rw [if_neg (not_lt.2 hsign), if_pos (by linarith)]
          have hL0 : (∑ j : Fin o.word.left.length, if y - Wc (u t) < VL j then o.word.ρL j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by linarith [hVL_le0 j])
          have hReq : (∑ j : Fin o.word.right.length, if VR j ≤ y - Wc (u t) then o.word.ρR j else 0) =
              ∑ j : Fin o.word.right.length, if VR j < y - Wc (u t) then o.word.ρR j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hne : VR j ≠ y - Wc (u t) := fun h => hy (Or.inr (Or.inr ⟨j, h.symm⟩))
            by_cases hlt : VR j < y - Wc (u t)
            · rw [if_pos hlt.le, if_pos hlt]
            · rw [if_neg (fun h => hlt (lt_of_le_of_ne h hne)), if_neg hlt]
          rw [hL0, hReq]; ring
      rw [hFBD]; dsimp only [c_const]; ring
    -- Prove `c_const = 0` by evaluating at `t = 0, y = o.x` using `initial_diff_eq_targetDiff`!
    have hc_zero : c_const = 0 := by
      -- At `t = 0`, `o.x ∉ o.word.marks` so `cis (φ_0 o.x) ≠ cis o.a.w` and `≠ cis (o.a.v i)`!
      let ψ_0 : ℝ → ℝ := fun y => Complex.arg (-I * ((y : ℂ) - star o.z))
      let φ_0 : ℝ → ℝ := fun y => θ 0 + π - 2 * ψ_0 y
      have hox_ball : (o.x : ℂ) ∈ Metric.ball (0 : ℂ) (3 * o.R) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [hv.2.2.2.2.1.2]
      have hox_not_mark : o.x ∉ o.word.marks := hv.2.2.2.2.2
      have hox_ne0 : o.x ≠ 0 := fun h => hox_not_mark (h ▸ Or.inl rfl)
      have hox_neL : ∀ j, o.x ≠ o.word.xL j := fun j h => hox_not_mark (Or.inr (Or.inl ⟨j, h⟩))
      have hox_neR : ∀ j, o.x ≠ o.word.xR j := fun j h => hox_not_mark (Or.inr (Or.inr ⟨j, h⟩))
      -- `o.f o.x = cis (φ_0 o.x)`
      have hf_ox : o.f (o.x : ℂ) = cis (φ_0 o.x) := by
        have hne : (o.x : ℂ) ≠ star o.z := fun h => by
          have := congrArg Complex.im h; simp at this; linarith
        rw [← mobInv_eq_opening_f o hne]
        have h1 : SW.mobInv o.z.im o.z.re o.poleImage (o.x : ℂ) =
            o.poleImage * ((o.x : ℂ) - o.z) / ((o.x : ℂ) - star o.z) := by
          rw [mobInv_eq_opening_f o hne]; rfl
        rw [h1]
        have hst : (o.x : ℂ) - o.z = star ((o.x : ℂ) - star o.z) := by simp
        have hnorm : ‖-I * ((o.x : ℂ) - star o.z)‖ ≠ 0 :=
          norm_ne_zero_iff.2 (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (sub_ne_zero.2 hne))
        have h1' : -I * ((o.x : ℂ) - star o.z) = (‖-I * ((o.x : ℂ) - star o.z)‖ : ℂ) * cis (ψ_0 o.x) := by
          dsimp only [ψ_0, cis]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
        have h2' : I * ((o.x : ℂ) - o.z) = (‖-I * ((o.x : ℂ) - star o.z)‖ : ℂ) * cis (-ψ_0 o.x) := by
          have hc : I * ((o.x : ℂ) - o.z) = star (-I * ((o.x : ℂ) - star o.z)) := by rw [hst]; simp
          rw [hc, h1', map_mul, Complex.star_def, Complex.conj_ofReal]
          congr 1; unfold cis; rw [← Complex.exp_conj]; simp
        have hdiv : cis (-ψ_0 o.x) / cis (ψ_0 o.x) = cis (-2 * ψ_0 o.x) := by
          unfold cis; rw [← Complex.exp_sub]; congr 1; push_cast; ring
        have hcis_eq : ((o.x : ℂ) - o.z) / ((o.x : ℂ) - star o.z) = -cis (-2 * ψ_0 o.x) := by
          have ha : (o.x : ℂ) - o.z = (I * ((o.x : ℂ) - o.z)) / I := by field_simp [I_ne_zero]
          have hb : (o.x : ℂ) - star o.z = (-I * ((o.x : ℂ) - star o.z)) / (-I) := by field_simp [I_ne_zero]
          rw [ha, hb, h1', h2']
          field_simp [I_ne_zero, hnorm, Complex.exp_ne_zero]
          rw [← hdiv]; field_simp [Complex.exp_ne_zero]; ring
        rw [mul_div_assoc, hcis_eq, ← (opening_pivot_spec o hz_pos).2, ← hθ0_val]
        dsimp only [φ_0]; unfold cis
        rw [show ((θ 0 + π - 2 * ψ_0 o.x : ℝ) : ℂ) * I = (θ 0 : ℂ) * I + (π : ℂ) * I + ((-2 * ψ_0 o.x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      -- Repeat the exact floor evaluation at `t = 0, y = o.x`!
      have hψ0_mem : ψ_0 o.x ∈ Ioo (-(π / 2)) (π / 2) :=
        abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
          (Or.inl (re_neg_I_mul_sub_star_pos (by simp; linarith))))
      have hφ0_mem : φ_0 o.x ∈ Ioo (θ 0) (θ 0 + 2 * π) := ⟨by linarith [hψ0_mem.2], by linarith [hψ0_mem.1]⟩
      have hcot_φ0 : o.z.im * Real.cot ((θ 0 - φ_0 o.x) / 2) + o.z.re = o.x := by
        have hne : Real.sin ((θ 0 - φ_0 o.x) / 2) ≠ 0 := by
          have h2 := Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ0_mem.1]) (by linarith [hφ0_mem.2])
          rw [show (θ 0 - φ_0 o.x) / 2 = -((φ_0 o.x - θ 0) / 2) by ring, Real.sin_neg]; linarith
        have h1 : SW.mob o.z.im o.z.re (cis (θ 0)) (cis (φ_0 o.x)) = (o.z.im * Real.cot ((θ 0 - φ_0 o.x) / 2) + o.z.re : ℝ) := by
          rw [SW.mob_eq, SW.cay_cis hne]; push_cast; ring
        have h2 : SW.mob o.z.im o.z.re (cis (θ 0)) (cis (φ_0 o.x)) = (o.x : ℂ) := by
          rw [← hf_ox, hθ0_val, (opening_pivot_spec o hz_pos).2, ← mobInv_eq_opening_f o (fun h => by
            have := congrArg Complex.im h; simp at this; linarith)]
          exact SW.mob_mobInv hz_pos.ne' (by rw [← (opening_pivot_spec o hz_pos).2]; exact Complex.exp_ne_zero _) (by
            intro h; have := congrArg Complex.im h; simp at this; linarith)
        exact Complex.ofReal_injective (h1.symm.trans h2)
      have hφ0_cmp : ∀ {α : ℝ}, α ∈ Ioo (θ 0) (θ 0 + 2 * π) →
          (φ_0 o.x < α ↔ o.x < o.z.im * Real.cot ((θ 0 - α) / 2) + o.z.re) ∧
          (α < φ_0 o.x ↔ o.z.im * Real.cot ((θ 0 - α) / 2) + o.z.re < o.x) ∧
          (φ_0 o.x = α ↔ o.x = o.z.im * Real.cot ((θ 0 - α) / 2) + o.z.re) := by
        intro α hα
        have hcot_strict : StrictAntiOn Real.cot (Ioo 0 π) := fun a ha b hb hab => by
          rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
          have hsa := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
          have hsb := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
          rw [div_lt_div_iff₀ hsb hsa]
          have hsin := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith [ha.1, hb.2])
          rw [Real.sin_sub] at hsin; linarith
        have h_eq : ∀ u : ℝ, o.z.im * Real.cot ((θ 0 - u) / 2) + o.z.re = -o.z.im * Real.cot ((u - θ 0) / 2) + o.z.re := fun u => by
          rw [show (θ 0 - u) / 2 = -((u - θ 0) / 2) by ring, cot_neg_local]; ring
        have ha_m : (α - θ 0) / 2 ∈ Ioo 0 π := ⟨by linarith [hα.1], by linarith [hα.2]⟩
        have hy_m : (φ_0 o.x - θ 0) / 2 ∈ Ioo 0 π := ⟨by linarith [hφ0_mem.1], by linarith [hφ0_mem.2]⟩
        have hy_val : o.x = -o.z.im * Real.cot ((φ_0 o.x - θ 0) / 2) + o.z.re := by rw [← hcot_φ0, h_eq]
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
        · rw [hy_val, h_eq]; have := hcot_strict hy_m ha_m (by linarith); nlinarith
        · by_contra hge; push_neg at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · rw [hy_val, h_eq] at h; exact lt_irrefl _ h
          · rw [hy_val, h_eq] at h; have := hcot_strict ha_m hy_m (by linarith); nlinarith
        · rw [hy_val, h_eq]; have := hcot_strict ha_m hy_m (by linarith); nlinarith
        · by_contra hle; push_neg at hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rw [hy_val, h_eq] at h; exact lt_irrefl _ h
          · rw [hy_val, h_eq] at h; have := hcot_strict hy_m ha_m (by linarith); nlinarith
        · rw [← hcot_φ0, h]
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := hcot_strict hy_m ha_m (by linarith); rw [hy_val, h_eq] at h; nlinarith
          · have := hcot_strict ha_m hy_m (by linarith); rw [hy_val, h_eq] at h; nlinarith
      have hpiv := opening_pivot_spec o hz_pos
      have hα0_mem : o.a.w + 2 * π ∈ Ioo (θ 0) (θ 0 + 2 * π) := ⟨by rw [hθ0_val]; linarith [hpiv.1.2], by rw [hθ0_val]; linarith [hpiv.1.1]⟩
      have h0_cot : o.z.im * Real.cot ((θ 0 - (o.a.w + 2 * π)) / 2) + o.z.re = 0 := by
        rw [hθ0_val, show (o.a.w + o.pivot - (o.a.w + 2 * π)) / 2 = o.pivot / 2 - π by ring, cot_sub_pi_local]
        linarith [location_zero_val o hz_pos]
      have hfl0_W : (⌊(φ_0 o.x - o.a.w) / (2 * π)⌋ : ℝ) = if 0 ≤ o.x then 1 else 0 := by
        rcases lt_or_gt_of_ne hox_ne0 with hlt | hgt
        · rw [if_neg (not_le.2 hlt)]
          have hφlt := (hφ0_cmp hα0_mem).1.2 (by rwa [h0_cot])
          have h0 : 0 ≤ (φ_0 o.x - o.a.w) / (2 * π) := div_nonneg (by rw [hθ0_val] at hφ0_mem; linarith [hφ0_mem.1, hpiv.1.1]) (by positivity)
          have h1 : (φ_0 o.x - o.a.w) / (2 * π) < 1 := (div_lt_one (by positivity)).2 (by linarith)
          exact_mod_cast Int.floor_eq_iff.2 ⟨by simpa using h0, by simpa using h1⟩
        · rw [if_pos hgt.le]
          have hφgt := (hφ0_cmp hα0_mem).2.1.2 (by rwa [h0_cot])
          have h1 : 1 ≤ (φ_0 o.x - o.a.w) / (2 * π) := (one_le_div (by positivity)).2 (by linarith)
          have h2 : (φ_0 o.x - o.a.w) / (2 * π) < 2 := (div_lt_iff₀ (by positivity)).2 (by rw [hθ0_val] at hφ0_mem; linarith [hφ0_mem.2, hpiv.1.2])
          exact_mod_cast Int.floor_eq_iff.2 ⟨by simpa using h1, by norm_num; exact h2⟩
      have hcis0_w : cis (φ_0 o.x) ≠ cis o.a.w := by
        intro h; rw [← hf_ox] at h
        have hf0 : o.f 0 = cis o.a.w := by unfold Opening.f Opening.poleImage; field_simp [hz0, star_ne_zero.2 hz0]; ring
        have h1 := (opening_inv_f_real o hz_pos o.x).2
        have h2 := (opening_inv_f_real o hz_pos 0).2
        rw [h, ← hf0] at h1
        exact hox_ne0 (Complex.ofReal_injective (h1.symm.trans (by simpa using h2)))
      have hfl0_L : ∀ j : Fin o.word.left.length,
          let i := openingIdxL o j
          cis (φ_0 o.x) ≠ cis (o.a.v i) ∧
          (⌊(φ_0 o.x - o.a.v i) / (2 * π)⌋ : ℝ) - (o.a.turns i : ℝ) =
            -(if o.x < o.word.xL j then 1 else 0) := by
        intro j; dsimp only
        let i := openingIdxL o j
        have hgi := openingIdxL_gap_gt o j
        have hgi_le := (hv.1.1.2 i).2
        let α_i := o.a.v i + 2 * π * (o.a.turns i : ℝ)
        have hαi_mem : α_i ∈ Ioo (θ 0) (θ 0 + 2 * π) := by
          rw [hθ0_val]; dsimp only [α_i]; unfold CircleWord.gap CircleWord.offset at hgi hgi_le
          constructor <;> linarith [hpiv.1.1, hpiv.1.2]
        have hcot_i : o.z.im * Real.cot ((θ 0 - α_i) / 2) + o.z.re = o.word.xL j := by
          rw [opening_word_xL_eq o j, location_eq_cot o hz_pos i (hv.1.1.2 i) (gap_ne_pivot_of_valid hv i)]
          have e : (θ 0 - α_i) / 2 = (o.pivot - o.a.gap i) / 2 := by
            rw [hθ0_val]; dsimp only [α_i]; unfold CircleWord.gap CircleWord.offset; ring
          rw [e]; linarith [location_zero_val o hz_pos]
        have hcis_ne : cis (φ_0 o.x) ≠ cis (o.a.v i) := by
          intro heq
          obtain ⟨m, hm⟩ := cis_eq_iff_local.1 heq
          have hmt : m = o.a.turns i := by
            have h1 : ((m - o.a.turns i : ℤ) : ℝ) * (2 * π) = φ_0 o.x - α_i := by push_cast; dsimp only [α_i]; linarith
            have h2 : m - o.a.turns i < 1 := by exact_mod_cast (by nlinarith [hφ0_mem.2, hαi_mem.1, Real.pi_pos] : ((m - o.a.turns i : ℤ) : ℝ) < 1)
            have h3 : -1 < m - o.a.turns i := by exact_mod_cast (by nlinarith [hφ0_mem.1, hαi_mem.2, Real.pi_pos] : (-1 : ℝ) < ((m - o.a.turns i : ℤ) : ℝ))
            omega
          subst hmt
          exact hox_neL j ((hφ0_cmp hαi_mem).2.2.1 (by dsimp only [α_i]; linarith) |>.trans hcot_i)
        refine ⟨hcis_ne, ?_⟩
        rcases lt_or_gt_of_ne (hox_neL j) with hlt | hgt
        · rw [if_pos hlt]
          have hφlt := (hφ0_cmp hαi_mem).1.2 (by rwa [hcot_i])
          have h1 : ((o.a.turns i - 1 : ℤ) : ℝ) ≤ (φ_0 o.x - o.a.v i) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]; push_cast; dsimp only [α_i] at hαi_mem; linarith [hφ0_mem.1, hαi_mem.2]
          have h2 : (φ_0 o.x - o.a.v i) / (2 * π) < ((o.a.turns i - 1 : ℤ) : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]; push_cast; dsimp only [α_i] at hφlt; linarith
          rw [Int.floor_eq_iff.2 ⟨h1, h2⟩]; push_cast; ring
        · rw [if_neg (not_lt.2 hgt.le)]
          have hφgt := (hφ0_cmp hαi_mem).2.1.2 (by rwa [hcot_i])
          have h1 : (o.a.turns i : ℝ) ≤ (φ_0 o.x - o.a.v i) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]; dsimp only [α_i] at hφgt; linarith
          have h2 : (φ_0 o.x - o.a.v i) / (2 * π) < (o.a.turns i : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]; dsimp only [α_i] at hαi_mem; linarith [hφ0_mem.2, hαi_mem.1]
          rw [Int.floor_eq_iff.2 ⟨h1, h2⟩]; ring
      have hfl0_R : ∀ j : Fin o.word.right.length,
          let i := openingIdxR o j
          cis (φ_0 o.x) ≠ cis (o.a.v i) ∧
          (⌊(φ_0 o.x - o.a.v i) / (2 * π)⌋ : ℝ) - (o.a.turns i : ℝ) =
            if o.word.xR j ≤ o.x then 1 else 0 := by
        intro j; dsimp only
        let i := openingIdxR o j
        have hgi := openingIdxR_gap_lt o j
        have hgi_ge := (hv.1.1.2 i).1
        let α_i := o.a.v i + 2 * π * ((o.a.turns i : ℝ) + 1)
        have hαi_mem : α_i ∈ Ioo (θ 0) (θ 0 + 2 * π) := by
          rw [hθ0_val]; dsimp only [α_i]; unfold CircleWord.gap CircleWord.offset at hgi hgi_ge
          constructor <;> linarith [hpiv.1.1, hpiv.1.2]
        have hcot_i : o.z.im * Real.cot ((θ 0 - α_i) / 2) + o.z.re = o.word.xR j := by
          rw [opening_word_xR_eq o j, location_eq_cot o hz_pos i (hv.1.1.2 i) (gap_ne_pivot_of_valid hv i)]
          have e : (θ 0 - α_i) / 2 = (o.pivot - o.a.gap i) / 2 - π := by
            rw [hθ0_val]; dsimp only [α_i]; unfold CircleWord.gap CircleWord.offset; ring
          rw [e, cot_sub_pi_local]; linarith [location_zero_val o hz_pos]
        have hcis_ne : cis (φ_0 o.x) ≠ cis (o.a.v i) := by
          intro heq
          obtain ⟨m, hm⟩ := cis_eq_iff_local.1 heq
          have hmt : m = o.a.turns i + 1 := by
            have h1 : ((m - (o.a.turns i + 1) : ℤ) : ℝ) * (2 * π) = φ_0 o.x - α_i := by push_cast; dsimp only [α_i]; linarith
            have h2 : m - (o.a.turns i + 1) < 1 := by exact_mod_cast (by nlinarith [hφ0_mem.2, hαi_mem.1, Real.pi_pos] : ((m - (o.a.turns i + 1) : ℤ) : ℝ) < 1)
            have h3 : -1 < m - (o.a.turns i + 1) := by exact_mod_cast (by nlinarith [hφ0_mem.1, hαi_mem.2, Real.pi_pos] : (-1 : ℝ) < ((m - (o.a.turns i + 1) : ℤ) : ℝ))
            omega
          subst hmt
          exact hox_neR j ((hφ0_cmp hαi_mem).2.2.1 (by dsimp only [α_i]; push_cast; linarith) |>.trans hcot_i)
        refine ⟨hcis_ne, ?_⟩
        rcases lt_or_gt_of_ne (hox_neR j) with hlt | hgt
        · rw [if_neg (not_le.2 hlt)]
          have hφlt := (hφ0_cmp hαi_mem).1.2 (by rwa [hcot_i])
          have h1 : (o.a.turns i : ℝ) ≤ (φ_0 o.x - o.a.v i) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]; dsimp only [α_i] at hαi_mem; linarith [hφ0_mem.1, hαi_mem.2]
          have h2 : (φ_0 o.x - o.a.v i) / (2 * π) < (o.a.turns i : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]; dsimp only [α_i] at hφlt; linarith
          rw [Int.floor_eq_iff.2 ⟨h1, h2⟩]; ring
        · rw [if_pos hgt.le]
          have hφgt := (hφ0_cmp hαi_mem).2.1.2 (by rwa [hcot_i])
          have h1 : ((o.a.turns i + 1 : ℤ) : ℝ) ≤ (φ_0 o.x - o.a.v i) / (2 * π) := by
            rw [le_div_iff₀ (by positivity)]; push_cast; dsimp only [α_i] at hφgt; linarith
          have h2 : (φ_0 o.x - o.a.v i) / (2 * π) < ((o.a.turns i + 1 : ℤ) : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]; push_cast; dsimp only [α_i] at hαi_mem; linarith [hφ0_mem.2, hαi_mem.1]
          rw [Int.floor_eq_iff.2 ⟨h1, h2⟩]; push_cast; ring
      have hcis0_v : ∀ i : o.a.Idx, cis (φ_0 o.x) ≠ cis (o.a.v i) := fun i => by
        have hne_p := gap_ne_pivot_of_valid hv i
        have hi_mem : i ∈ List.ofFn (fun k : o.a.Idx => k) := List.mem_ofFn.2 ⟨i, rfl⟩
        rcases lt_or_gt_of_ne hne_p with hl | hr
        · obtain ⟨j0, hj0⟩ := List.mem_iff_get.1 (List.mem_filter.2 ⟨hi_mem, decide_eq_true hl⟩)
          let j : Fin o.word.right.length := ⟨j0.val, by simpa [Opening.word] using j0.isLt⟩
          rw [← show openingIdxR o j = i from hj0]; exact (hfl0_R j).1
        · obtain ⟨j0, hj0⟩ := List.mem_iff_get.1 (List.mem_filter.2 ⟨List.mem_reverse.2 hi_mem, decide_eq_true hr⟩)
          let j : Fin o.word.left.length := ⟨j0.val, by simpa [Opening.word] using j0.isLt⟩
          rw [← show openingIdxL o j = i from hj0]; exact (hfl0_L j).1
      -- Combine `Opening.calibration` + `targetDiff_real` + `circleWord_harmonic_cis_eq` at `o.x`!
      have hcorr_ox : o.correction q b (o.x : ℂ) =
          -((2 + o.a.total) / Real.sqrt q) * ψ_0 o.x + K₀ := by
        have hre0 : (o.lift (o.x : ℂ)).re = 0 := by
          rw [hlift_eq_round hox_ball]
          have hg1_0_re : (g₁ 0).re = 0 := by
            simp [g₁, Complex.log_re, norm_mul, Complex.norm_I, norm_neg, norm_star]
          have hnorm_eq : ‖(o.x : ℂ) - star o.z‖ = ‖(o.x : ℂ) - o.z‖ := by
            have : (o.x : ℂ) - star o.z = star ((o.x : ℂ) - o.z) := by simp
            rw [this, norm_star]
          simp [g₁, hg1_0_re, Complex.log_re, norm_mul, Complex.norm_I, norm_neg, hnorm_eq]
        have him1 : (o.lift (o.x : ℂ)).im = o.a.w - 2 * ψ_0 o.x - (g₁ 0).im := by
          rw [hlift_eq_round hox_ball]
          have hst : I * ((o.x : ℂ) - o.z) = star (-I * ((o.x : ℂ) - star o.z)) := by
            apply Complex.ext <;> simp
          have hre_pos : 0 < (-I * ((o.x : ℂ) - star o.z)).re :=
            re_neg_I_mul_sub_star_pos (by simp; linarith)
          have harg_st : Complex.arg (I * ((o.x : ℂ) - o.z)) = -ψ_0 o.x := by
            rw [hst, Complex.star_def, Complex.arg_conj, if_neg]
            intro h; linarith [(Complex.arg_eq_pi_iff.1 h).1]
          simp [g₁, Complex.log_im, harg_st]; ring
        have him2 : (o.dlift (o.x : ℂ)).im = o.a.w + π / 2 - 2 * ψ_0 o.x - (g₂ 0).im := by
          rw [hdlift_eq_round hox_ball]; simp [g₂, Complex.log_im, ψ_0]; ring
        unfold Opening.correction; rw [hre0, him1, him2]
        have hstr : 2 * (o.a.strength q - chi q) = (2 + o.a.total) / Real.sqrt q := by
          unfold CircleWord.strength
          rw [add_sub_cancel_left, div_mul_eq_div_div]
          ring
        dsimp only [K₀]; linear_combination (-ψ_0 o.x) * hstr
      have hcal0 : o.a.harmonic q C (cis (φ_0 o.x)) + (o.a.strength q - chi q) * φ_0 o.x +
          (K₀ - o.calibration q b C - (o.a.strength q - chi q) * (θ 0 + π)) = o.word.heights q o.x := by
        rw [← hf_ox]; unfold Opening.calibration
        have hstr : 2 * (o.a.strength q - chi q) = (2 + o.a.total) / Real.sqrt q := by
          unfold CircleWord.strength
          rw [add_sub_cancel_left, div_mul_eq_div_div]
          ring
        dsimp only [φ_0]; rw [hcorr_ox]
        linear_combination (-ψ_0 o.x) * hstr
      have hcw0 := circleWord_harmonic_cis_eq o.a hq C (φ_0 o.x) hcis0_w hcis0_v
      rw [hcw0, hfl0_W] at hcal0
      have hsplit0 : ∑ i : o.a.Idx, lam q * o.a.ρ i * (1 / 2 + (⌊(φ_0 o.x - o.a.v i) / (2 * π)⌋ : ℝ)) =
          (∑ i : o.a.Idx, lam q * o.a.ρ i * (1 / 2 + (o.a.turns i : ℝ))) +
          ∑ i : o.a.Idx, lam q * o.a.ρ i * ((⌊(φ_0 o.x - o.a.v i) / (2 * π)⌋ : ℝ) - (o.a.turns i : ℝ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit0, opening_sum_idx_split hv] at hcal0
      have hL0_s : ∑ j : Fin o.word.left.length, lam q * o.a.ρ (openingIdxL o j) *
          ((⌊(φ_0 o.x - o.a.v (openingIdxL o j)) / (2 * π)⌋ : ℝ) - (o.a.turns (openingIdxL o j) : ℝ)) =
          -(lam q * ∑ j : Fin o.word.left.length, if o.x < o.word.xL j then o.word.ρL j else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          rw [(hfl0_L j).2, opening_word_ρL_eq o j]
          by_cases hc : o.x < o.word.xL j <;> simp [hc]
      have hR0_s : ∑ j : Fin o.word.right.length, lam q * o.a.ρ (openingIdxR o j) *
          ((⌊(φ_0 o.x - o.a.v (openingIdxR o j)) / (2 * π)⌋ : ℝ) - (o.a.turns (openingIdxR o j) : ℝ)) =
          lam q * ∑ j : Fin o.word.right.length, if o.word.xR j ≤ o.x then o.word.ρR j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [(hfl0_R j).2, opening_word_ρR_eq o j]
          by_cases hc : o.word.xR j ≤ o.x <;> simp [hc]
      rw [hL0_s, hR0_s] at hcal0
      have hword_ord := (opening_word_legal hv).1
      have hH0_eq : o.word.heights q o.x =
          lam q * (-1 + 2 * (if 0 ≤ o.x then (1 : ℝ) else 0) -
            (∑ j : Fin o.word.left.length, if o.x < o.word.xL j then o.word.ρL j else 0) +
            (∑ j : Fin o.word.right.length, if o.word.xR j ≤ o.x then o.word.ρR j else 0)) := by
        unfold Word.heights forceBoundaryData
        have hlam : InteractingSLE.sleLambda q = lam q := rfl
        rw [hlam]
        by_cases hsign : o.x < 0
        · rw [if_pos hsign, if_neg (not_le.2 hsign)]
          have hR0 : (∑ j : Fin o.word.right.length, if o.word.xR j ≤ o.x then o.word.ρR j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by linarith [hword_ord.2.2.2 j])
          rw [hR0]; ring
        · push_neg at hsign
          rw [if_neg (not_lt.2 hsign), if_pos hsign]
          have hL0 : (∑ j : Fin o.word.left.length, if o.x < o.word.xL j then o.word.ρL j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by linarith [hword_ord.2.1 j])
          have hReq : (∑ j : Fin o.word.right.length, if o.word.xR j ≤ o.x then o.word.ρR j else 0) =
              ∑ j : Fin o.word.right.length, if o.word.xR j < o.x then o.word.ρR j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hlt : o.word.xR j < o.x
            · rw [if_pos hlt.le, if_pos hlt]
            · rw [if_neg (fun h => hlt (lt_of_le_of_ne h (hox_neR j).symm)), if_neg hlt]
          rw [hL0, hReq]; ring
      rw [hH0_eq] at hcal0
      dsimp only [c_const]; linarith
    -- Now prove continuity of `H_shift` at `(x : ℂ)` for `x ∉ forceJumpSet VL VR`!
    intro x hx
    let y : ℝ := x + Wc (u t)
    have hy : y - Wc (u t) ∉ forceJumpSet VL VR := by simpa [y] using hx
    have hval : H_t (y : ℂ) = forceBoundaryData q o.word.ρL o.word.ρR VL VR x := by
      have := hH_t_real_formula y hy
      rw [hc_zero, add_zero] at this
      simpa [y] using this
    rw [← hval]
    have hmob_cont : ContinuousAt (fun v => SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ))) (x : ℂ) := by
      have hne : (y : ℂ) ≠ star (a_pt t) := fun h => by
        have := congrArg Complex.im h; simp [a_pt] at this; linarith [hA_pos t ht]
      have hev : (fun v => SW.mobInv (A t) (C' t) (cis (θ t)) (v + (Wc (u t) : ℂ))) =ᶠ[𝓝 (x : ℂ)]
          fun v => cis (θ t) * (v + (Wc (u t) : ℂ) - a_pt t) / (v + (Wc (u t) : ℂ) - star (a_pt t)) :=
        Eventually.mono (isOpen_ne.preimage (continuous_id.add continuous_const) |>.mem_nhds
          (by simpa [y] using hne)) fun v hv => hmobInv_formula t (v + (Wc (u t) : ℂ)) hv
      exact ((continuousAt_const.mul ((continuousAt_id.add continuousAt_const).sub continuousAt_const)).div
        ((continuousAt_id.add continuousAt_const).sub continuousAt_const)
        (sub_ne_zero.2 (by simpa [y] using hne))).congr hev.symm
    have harg_cont : ∀ c : ℝ, cis (φ_t y) ≠ cis c →
        ContinuousAt (fun z : ℂ => Complex.arg (1 - z * cis (-c))) (cis (φ_t y)) := fun c hc => by
      have hslit : 1 - cis (φ_t y) * cis (-c) ∈ slitPlane := by
        left
        have hprod : cis (φ_t y) * cis (-c) ≠ 1 := fun h => hc (by
          calc cis (φ_t y) = cis (φ_t y) * cis (-c) * cis c := by
                rw [mul_assoc, ← N21_2.cis_add, neg_add_cancel]; simp [cis]
            _ = cis c := by rw [h, one_mul])
        have hnorm : ‖cis (φ_t y) * cis (-c)‖ = 1 := by rw [norm_mul, norm_cis, norm_cis, mul_one]
        have hre_ne : (cis (φ_t y) * cis (-c)).re ≠ 1 := fun hre1 => by
          have hnsq : (cis (φ_t y) * cis (-c)).re ^ 2 + (cis (φ_t y) * cis (-c)).im ^ 2 = 1 := by
            have := Complex.normSq_apply (cis (φ_t y) * cis (-c))
            rw [Complex.normSq_eq_norm_sq, hnorm, one_pow] at this
            linarith [sq (cis (φ_t y) * cis (-c)).re, sq (cis (φ_t y) * cis (-c)).im]
          rw [hre1, one_pow] at hnsq
          exact hprod (Complex.ext hre1 (by nlinarith))
        simp only [Complex.sub_re, Complex.one_re]
        exact sub_pos.2 (lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq hnorm) hre_ne)
      exact (Complex.continuousAt_arg hslit).comp (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
    -- Check `cis (φ_t y)` avoids `(r.atCut o.a t).w` and all `(r.atCut o.a t).v i'`
    have hYp_t : Yp ε o.pivot w t ∈ Ioo 0 (2 * π) :=
      ⟨by linarith [(hYp_in t htIcc).1], by linarith [(hYp_in t htIcc).2]⟩
    have hθ_sub_W : θ t - r.W t = Yp ε o.pivot w t := by
      simpa [θ, w, hW0] using WinDet.θp_sub (ε := ε) (y0 := o.pivot) (w := w) (o.a.w + o.pivot) (t : ℝ)
    have hαw_mem : r.W t + 2 * π ∈ Ioo (θ t) (θ t + 2 * π) := ⟨by linarith [hYp_t.2], by linarith [hYp_t.1]⟩
    have hWc_cot : A t * Real.cot ((θ t - (r.W t + 2 * π)) / 2) + C' t = Wc (u t) := by
      rw [hWin.chordDriver_clock htIcc]; unfold wch
      have hin_t : Yp ε o.pivot w t ∈ Icc ε (2 * π - ε) :=
        ⟨by linarith [(hYp_in t htIcc).1], by linarith [(hYp_in t htIcc).2]⟩
      rw [show (θ t - (r.W t + 2 * π)) / 2 = Yp ε o.pivot w t / 2 - π by linarith, cot_sub_pi_local,
        zc_eq_of_inside (k := 0) (fun _ _ => rfl) (by simp [w, hW0]) t.2 hin_t,
        Zp, GapPath.gDrift_of_mem hin_t]; ring
    have hcw_ne : cis (φ_t y) ≠ cis (r.W t) := by
      intro heq; obtain ⟨m, hm⟩ := cis_eq_iff_local.1 heq
      have hm1 : m = 1 := by
        have h1 : 0 < m := by exact_mod_cast (by nlinarith [(hφ_mem y).1, hYp_t.1, Real.pi_pos] : (0 : ℝ) < m)
        have h2 : m < 2 := by exact_mod_cast (by nlinarith [(hφ_mem y).2, hYp_t.2, Real.pi_pos] : (m : ℝ) < 2)
        omega
      subst hm1
      have := (hφ_cmp hαw_mem).2.2.1 (by linarith) |>.trans hWc_cot
      exact hx (Or.inl (by dsimp only [y] at this; linarith))
    have hcv_ne : ∀ i' : (r.atCut o.a t).Idx, cis (φ_t y) ≠ cis ((r.atCut o.a t).v i') := fun i' => by
      let i : o.a.Idx := ⟨i'.val, by simpa [Radial.atCut] using i'.isLt⟩
      have hv_eq : (r.atCut o.a t).v i' = r.V i.val t := by unfold Radial.atCut CircleWord.v; simp [List.get_eq_getElem, i]
      rw [hv_eq]
      have hne_p := gap_ne_pivot_of_valid hv i
      have hi_mem : i ∈ List.ofFn (fun k : o.a.Idx => k) := List.mem_ofFn.2 ⟨i, rfl⟩
      rcases lt_or_gt_of_ne hne_p with hl | hr
      · obtain ⟨j0, hj0⟩ := List.mem_iff_get.1 (List.mem_filter.2 ⟨hi_mem, decide_eq_true hl⟩)
        let j : Fin o.word.right.length := ⟨j0.val, by simpa [Opening.word] using j0.isLt⟩
        have hj_eq : openingIdxR o j = i := hj0
        obtain ⟨hbb_m, hforce_eq⟩ := hForceR j t ht
        rw [hj_eq] at hbb_m hforce_eq
        have hθ_sub_V : θ t - r.V i.val t - 2 * π * (o.a.turns i : ℝ) =
            2 * bb ε o.pivot w (fun s => r.gap o.a i s.toNNReal) t := by
          unfold bb; simp only [Real.toNNReal_coe, Radial.gap, CircleWord.offset]; linarith
        let α_i := r.V i.val t + 2 * π * ((o.a.turns i : ℝ) + 1)
        have hαi_mem : α_i ∈ Ioo (θ t) (θ t + 2 * π) := ⟨by linarith [hbb_m.2], by linarith [hbb_m.1]⟩
        intro heq; obtain ⟨m, hm⟩ := cis_eq_iff_local.1 heq
        have hmt : m = o.a.turns i + 1 := by
          have h1 : ((m - (o.a.turns i + 1) : ℤ) : ℝ) * (2 * π) = φ_t y - α_i := by push_cast; dsimp only [α_i]; linarith
          have h2 : m - (o.a.turns i + 1) < 1 := by exact_mod_cast (by nlinarith [(hφ_mem y).2, hαi_mem.1, Real.pi_pos] : ((m - (o.a.turns i + 1) : ℤ) : ℝ) < 1)
          have h3 : -1 < m - (o.a.turns i + 1) := by exact_mod_cast (by nlinarith [(hφ_mem y).1, hαi_mem.2, Real.pi_pos] : (-1 : ℝ) < ((m - (o.a.turns i + 1) : ℤ) : ℝ))
          omega
        subst hmt
        have hVR_cot : A t * Real.cot ((θ t - α_i) / 2) + C' t = rightImg Wc (o.word.xR j) (u t) := by
          rw [hforce_eq]; unfold Vh
          rw [show (θ t - α_i) / 2 = bb ε o.pivot w (fun s => r.gap o.a i s.toNNReal) t - π by dsimp only [α_i]; linarith,
            cot_sub_pi_local]
        have := (hφ_cmp hαi_mem).2.2.1 (by dsimp only [α_i]; push_cast; linarith) |>.trans hVR_cot
        exact hx (Or.inr (Or.inr ⟨j, by dsimp only [VR, y] at this ⊢; linarith⟩))
      · obtain ⟨j0, hj0⟩ := List.mem_iff_get.1 (List.mem_filter.2 ⟨List.mem_reverse.2 hi_mem, decide_eq_true hr⟩)
        let j : Fin o.word.left.length := ⟨j0.val, by simpa [Opening.word] using j0.isLt⟩
        have hj_eq : openingIdxL o j = i := hj0
        obtain ⟨hbb_m, hforce_eq⟩ := hForceL j t ht
        rw [hj_eq] at hbb_m hforce_eq
        have hθ_sub_V : θ t - r.V i.val t - 2 * π * (o.a.turns i : ℝ) =
            2 * bb ε o.pivot w (fun s => r.gap o.a i s.toNNReal) t := by
          unfold bb; simp only [Real.toNNReal_coe, Radial.gap, CircleWord.offset]; linarith
        let α_i := r.V i.val t + 2 * π * (o.a.turns i : ℝ)
        have hαi_mem : α_i ∈ Ioo (θ t) (θ t + 2 * π) := ⟨by linarith [hbb_m.2], by linarith [hbb_m.1]⟩
        intro heq; obtain ⟨m, hm⟩ := cis_eq_iff_local.1 heq
        have hmt : m = o.a.turns i := by
          have h1 : ((m - o.a.turns i : ℤ) : ℝ) * (2 * π) = φ_t y - α_i := by push_cast; dsimp only [α_i]; linarith
          have h2 : m - o.a.turns i < 1 := by exact_mod_cast (by nlinarith [(hφ_mem y).2, hαi_mem.1, Real.pi_pos] : ((m - o.a.turns i : ℤ) : ℝ) < 1)
          have h3 : -1 < m - o.a.turns i := by exact_mod_cast (by nlinarith [(hφ_mem y).1, hαi_mem.2, Real.pi_pos] : (-1 : ℝ) < ((m - o.a.turns i : ℤ) : ℝ))
          omega
        subst hmt
        have hVL_cot : A t * Real.cot ((θ t - α_i) / 2) + C' t = limg Wc (o.word.xL j) (u t) := by
          rw [hforce_eq]; unfold Vh
          rw [show (θ t - α_i) / 2 = bb ε o.pivot w (fun s => r.gap o.a i s.toNNReal) t by dsimp only [α_i]; linarith]
        have := (hφ_cmp hαi_mem).2.2.1 (by dsimp only [α_i]; linarith) |>.trans hVL_cot
        exact hx (Or.inr (Or.inl ⟨j, by dsimp only [VL, y] at this ⊢; linarith⟩))
    have hha_cont : ContinuousAt ((r.atCut o.a t).harmonic q C) (SW.mobInv (A t) (C' t) (cis (θ t)) ((x : ℂ) + (Wc (u t) : ℂ))) := by
      rw [show (x : ℂ) + (Wc (u t) : ℂ) = (y : ℂ) by dsimp only [y]; push_cast; ring, hmob_real y]
      unfold CircleWord.harmonic
      refine (continuousAt_const.sub (continuousAt_const.mul (harg_cont _ hcw_ne))).sub ?_
      exact continuousAt_finset_sum _ fun i' _ => continuousAt_const.mul (harg_cont _ (hcv_ne i'))
    have harg2_cont : ContinuousAt (fun v : ℂ => Complex.arg (-I * (v + (Wc (u t) : ℂ) - star (a_pt t)))) (x : ℂ) :=
      (Complex.continuousAt_arg (Or.inl (re_neg_I_mul_sub_star_pos (by
        have : (a_pt t).im = A t := by simp [a_pt]
        simp; linarith [hA_pos t ht])))).comp
        (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).sub continuousAt_const))
    have hH_cont : ContinuousAt H_shift (x : ℂ) :=
      ((((hha_cont.comp hmob_cont).sub (continuousAt_const.mul harg2_cont)).add continuousAt_const).add
        continuousAt_const).sub continuousAt_const
    have hval' : H_shift (x : ℂ) = H_t (y : ℂ) := by
      dsimp only [H_shift, y]; push_cast; rfl
    rw [← hval']
    exact hH_cont.tendsto.mono_left nhdsWithin_le_nhds
  -- Apply `existsUnique_isBoundedHarmonicExtension_forceBoundaryData` to identify `H_shift = u_t` on `H`!
  obtain ⟨u₀, -, huniq⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
    q o.word.ρL o.word.ρR VL VR
  have hHt_eq_ut : ∀ v ∈ QuantumZipper.H, H_t (v + (Wc (u t) : ℂ)) = u_t v := fun v hvH =>
    (huniq H_shift ⟨hH_harm, hH_bdd, hH_bdry⟩ hvH).trans (huniq u_t hu_t hvH).symm
  -- Combine on `U_ann`!
  have hEq_U : EqOn (fun z => r.survivorMean o.a q b C t (o.f z) - o.a.harmonic q C (o.f z) -
        diffExt z + o.word.mean q z) (couplingMean q Wc (u t) u_t) U_ann := by
    intro z hzU
    have hzD := hU_sub_D t ht z hzU
    have h1 := hU_eq_Ht z hzU
    have h2 : H_t (k t z) = u_t (QuantumZipper.fwdMap Wc (u t) z) :=
      hHt_eq_ut (QuantumZipper.fwdMap Wc (u t) z)
        ((isMapOut_fwdMap hWc_cont hWc0 hu_t_nonneg).1.2.mapsTo hzD)
    have h3 : o.a.harmonic q C (o.f z)+correctionExt z-o.calibration q b C-o.word.mean q z=
        targetDiff (o.a.strength q) b o.z z := by
      have hMean := opening_global_mean_eq (b:=b) (C:=C) hq hv z hzU.1
      change o.a.harmonic q C (o.f z)-((2+o.a.total)/Real.sqrt q)*Complex.arg (-I*(z-star o.z))+
        K₀-o.calibration q b C=o.word.mean q z at hMean
      have hzn : ‖z-o.z‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
        have he:=congrArg Complex.im h;linarith [(hOloc z hzU.2).2.2.1])
      have hzs : ‖z-star o.z‖≠0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h=>by
        have he:=congrArg Complex.im h;simp at he;linarith [show 0<z.im from hzU.1])
      have hg1_0_re : (g₁ 0).re=0 := by
        simp [g₁,Complex.log_re,norm_mul,Complex.norm_I,norm_neg,norm_star]
      have hstr : o.a.strength q-chi q=(2+o.a.total)/(2*Real.sqrt q) := by
        unfold CircleWord.strength
        rw [add_sub_cancel_left]
      have hLre : (liftExt z).re=Real.log (‖z-o.z‖/‖z-star o.z‖) := by
        rw [hlift_eq]
        simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
          mul_zero,Complex.ofReal_im,Complex.I_im,mul_one,sub_self,zero_add,Complex.log_re,
          norm_mul,Complex.norm_I,norm_neg,one_mul]
        rw [Real.log_div hzn hzs]
        simp [norm_star]
      have hLim : (liftExt z).im=o.a.w+Complex.arg (I*(z-o.z))-
          Complex.arg (-I*(z-star o.z))-(g₁ 0).im := by
        rw [hlift_eq]
        simp [g₁,Complex.log_im]
        ring
      have hDim : (dliftExt z).im=o.a.w+π/2-2*Complex.arg (-I*(z-star o.z))-(g₂ 0).im := by
        rw [hdlift_eq]
        simp [g₂,Complex.log_im]
        ring
      have hshift : correctionExt z-targetDiff (o.a.strength q) b o.z z=
          -2*(o.a.strength q-chi q)*Complex.arg (-I*(z-star o.z))+K₀ := by
        unfold correctionExt targetDiff
        rw [hLre,hLim,hDim]
        dsimp only [K₀]
        ring
      rw [hstr] at hshift
      linarith
    have h4 := hDiffEq hzU.2
    rw [ha_eq_k t ht] at h4
    unfold couplingMean
    have hchi : QuantumZipper.chiC q = chi q := rfl
    rw [hchi, ← h2]
    linarith
  -- Extend from `U_ann` to ALL of `D_t = H \ fwdHull Wc (u t)` by harmonic identity principle!
  have hD_conn : IsPreconnected (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) := by
    have hbi := (isMapOut_fwdMap hWc_cont hWc0 hu_t_nonneg).1.2
    have hinv_c : ContinuousOn (fun w => QuantumZipper.fwdMapInv Wc (u t) (w - Wc (u t))) QuantumZipper.H :=
      ((QuantumZipper.RS.differentiableOn_fwdMapInv hWc_cont hWc0 hu_t_nonneg).continuousOn).comp
        (continuousOn_id.sub continuousOn_const) (fun w hw => by simpa [QuantumZipper.H] using hw)
    have himg : (fun w => QuantumZipper.fwdMapInv Wc (u t) (w - Wc (u t))) '' QuantumZipper.H =
        QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t) := by
      ext z; constructor
      · rintro ⟨w, hwH, rfl⟩
        exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hWc_cont hWc0 hu_t_nonneg (by simpa [QuantumZipper.H] using hwH)
      · intro hzD
        refine ⟨k t z, hbi.mapsTo hzD, ?_⟩
        dsimp only [k]; rw [add_sub_cancel_right]
        exact QuantumZipper.RS.fwdMapInv_fwdMap hWc_cont hWc0 hu_t_nonneg hzD
    rw [← himg]
    exact (convex_halfSpace_im_gt 0).isPreconnected.image _ hinv_c
  have hLHS_harm : Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t))
      (fun z => r.survivorMean o.a q b C t (o.f z) - o.a.harmonic q C (o.f z) - diffExt z + o.word.mean q z) := by
    -- `survivorMean` is harmonic on `r.dom t`, pulled back by `o.f`!
    have hsurv_dom : Harmonic (r.dom t) (r.survivorMean o.a q b C t) := by
      have hWct := (hWc.comp continuous_real_toNNReal).continuousOn
      have hdom_open : IsOpen (r.dom t) := RadGen.isOpen_radialDomain hWct
      have hrg_d : DifferentiableOn ℂ (r.g t) (r.dom t) := fun z hz =>
        (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt
      have hrg_maps : MapsTo (r.g t) (r.dom t) D :=
        fun _ hz => radialMap_mem hz
      have h1 : Harmonic (r.dom t) (fun v => (r.atCut o.a t).harmonic q C (r.g t v)) :=
        LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D hdom_open
          (N21_1.harmonic_harmonic (r.atCut o.a t) q C) hrg_d hrg_maps
      have hlr_d := (N21_1Pair.radialMap_logRatio_spec (W := r.W) (T := t) hWct).1
      have hld_d := (N21_1Pair.radialMap_logDeriv_spec (W := r.W) (T := t) hWct).1
      intro v hv
      have h2 := (hlr_d.analyticOnNhd hdom_open v hv).harmonicAt_im
      have h3 := (hld_d.analyticOnNhd hdom_open v hv).harmonicAt_im
      have h4 := (hlr_d.analyticOnNhd hdom_open v hv).harmonicAt_re
      exact (((h1 v hv).add (h2.const_smul _)).sub (h3.const_smul _)).add (h4.const_smul _)
    have hmaps_dom : MapsTo o.f (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) (r.dom t) :=
      fun z hzD => (hiff_t z hzD.1).2 hzD.2
    have h1 : Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) (fun z => r.survivorMean o.a q b C t (o.f z)) :=
      LQGMetric.harmonicOnNhd_comp_holo (RadGen.isOpen_radialDomain (hWc.comp continuous_real_toNNReal).continuousOn)
        hDt_open hsurv_dom (hbij.1.mono diff_subset) hmaps_dom
    have h2 : Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) (fun z => o.a.harmonic q C (o.f z)) :=
      LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D hDt_open (N21_1.harmonic_harmonic o.a q C)
        (hbij.1.mono diff_subset) (fun z hzD => by simpa [points, dWin, isOpen_ball.interior_eq] using hbij.2.mapsTo hzD.1)
    have h3 : Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) (o.word.mean q) := by
      obtain ⟨u₀, hu₀, -⟩ := InteractingSLE.existsUnique_isBoundedHarmonicExtension_forceBoundaryData
        q o.word.ρL o.word.ρR o.word.xL o.word.xR
      have hm := Classical.epsilon_spec (p := InteractingSLE.IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
      exact fun z hzD => hm.1 z hzD.1
    intro z hzD
    exact (((h1 z hzD).sub (h2 z hzD)).sub (hHarm z hzD)).add (h3 z hzD)
  have hRHS_harm : Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) (couplingMean q Wc (u t) u_t) := by
    have h1 : Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) (fun z => u_t (QuantumZipper.fwdMap Wc (u t) z)) :=
      LQGMetric.harmonicOnNhd_comp_holo QuantumZipper.isOpen_H hDt_open hu_t.1
        (QuantumZipper.FwdHolo.differentiableOn_fwdMap hWc_cont hu_t_nonneg)
        (isMapOut_fwdMap hWc_cont hWc0 hu_t_nonneg).1.2.mapsTo
    have hldf_d : DifferentiableOn ℂ (QuantumZipper.logDerivFwd Wc (u t))
        (QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t)) := by
      -- Holomorphic since `exp ∘ logDerivFwd = deriv (fwdMap)` and `logDerivFwd` is continuous!
      intro z hzD
      have hfd : DifferentiableAt ℂ (deriv (QuantumZipper.fwdMap Wc (u t))) z :=
        ((QuantumZipper.FwdHolo.differentiableOn_fwdMap hWc_cont hu_t_nonneg).deriv hDt_open).differentiableAt
          (hDt_open.mem_nhds hzD)
      have hne : deriv (QuantumZipper.fwdMap Wc (u t)) z ≠ 0 := by
        rw [(QuantumZipper.FwdHolo.hasDerivAt_fwdMap hWc_cont hu_t_nonneg hzD).deriv]
        exact Complex.exp_ne_zero _
      have hev_exp : ∀ᶠ w in 𝓝 z, Complex.exp (QuantumZipper.logDerivFwd Wc (u t) w) =
          deriv (QuantumZipper.fwdMap Wc (u t)) w :=
        Eventually.mono (hDt_open.mem_nhds hzD) fun w hw =>
          (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hWc_cont hu_t_nonneg hw).deriv.symm
      have hcont_z : ContinuousAt (QuantumZipper.logDerivFwd Wc (u t)) z :=
        InteractingSLE.continuousAt_logDerivFwd hWc_cont hu_t_nonneg hzD
      let c := deriv (QuantumZipper.fwdMap Wc (u t)) z
      let L0 := QuantumZipper.logDerivFwd Wc (u t) z
      have hlog_eq : (fun w => QuantumZipper.logDerivFwd Wc (u t) w) =ᶠ[𝓝 z]
          fun w => Complex.log (deriv (QuantumZipper.fwdMap Wc (u t)) w / c) + L0 := by
        have hsmall : ∀ᶠ w in 𝓝 z, ‖QuantumZipper.logDerivFwd Wc (u t) w - L0‖ < π :=
          ((hcont_z.sub continuousAt_const).norm).eventually (gt_mem_nhds (by simp [Real.pi_pos]))
        filter_upwards [hev_exp, hsmall] with w hw hsm
        have hratio : Complex.exp (QuantumZipper.logDerivFwd Wc (u t) w - L0) =
            deriv (QuantumZipper.fwdMap Wc (u t)) w / c := by
          rw [Complex.exp_sub, hw, (QuantumZipper.FwdHolo.hasDerivAt_fwdMap hWc_cont hu_t_nonneg hzD).deriv.symm]
        have him : |((QuantumZipper.logDerivFwd Wc (u t) w - L0).im)| < π :=
          (Complex.abs_im_le_norm _).trans_lt hsm
        have hlog := Complex.log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le
        rw [hratio] at hlog
        linear_combination hlog
      have hd_log : DifferentiableAt ℂ (fun w => Complex.log (deriv (QuantumZipper.fwdMap Wc (u t)) w / c) + L0) z := by
        have h1 : deriv (QuantumZipper.fwdMap Wc (u t)) z / c ∈ Complex.slitPlane := by
          rw [div_self hne]; exact Or.inl zero_lt_one
        exact ((Complex.differentiableAt_log h1).comp z (hfd.div_const c)).add (differentiableAt_const L0)
      exact (hd_log.congr_of_eventuallyEq hlog_eq).differentiableWithinAt
    intro z hzD
    exact (h1 z hzD).sub ((hldf_d.analyticOnNhd hDt_open z hzD).harmonicAt_im.const_smul _)
  exact harmonic_eqOn_of_eqOn_open hDt_open hD_conn hLHS_harm hRHS_harm hU_open ⟨z₀, hz₀_U⟩ (hU_sub_D t ht) hEq_U

end IGBlueprint.Lib.N25_6
