import IGBlueprint.Lib.N29_1OpeningBase
import IGBlueprint.Lib.N25_6UniformTubeTarget
import IGBlueprint.Lib.N24_1ChordalMap

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 SW WinDet

def tubeEps (o : Opening) (B : ℝ) : ℝ :=
  min (min (o.pivot / 8) ((2 * π - o.pivot) / 8))
    (1 / (4 * Real.sqrt (B ^ 2 + 1)))

theorem tubeEps_pos {o : Opening} {B : ℝ} (hz : 0 < o.z.im) : 0 < tubeEps o B := by
  have hp := (opening_pivot_spec o hz).1
  unfold tubeEps
  have h1 : 0 < o.pivot / 8 := by linarith [hp.1]
  have h2 : 0 < (2 * π - o.pivot) / 8 := by unfold fullTurn at hp; linarith [hp.2]
  have h3 : 0 < 1 / (4 * Real.sqrt (B ^ 2 + 1)) := by positivity
  exact lt_min (lt_min h1 h2) h3

theorem four_mul_tubeEps_le_pi {o : Opening} {B : ℝ} (hz : 0 < o.z.im) :
    4 * tubeEps o B ≤ π := by
  have hp := (opening_pivot_spec o hz).1
  have h1 : tubeEps o B ≤ o.pivot / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : tubeEps o B ≤ (2 * π - o.pivot) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  linarith [Real.pi_pos]

theorem tubeEps_lt_pi {o : Opening} {B : ℝ} (hz : 0 < o.z.im) : tubeEps o B < π := by
  linarith [four_mul_tubeEps_le_pi (B := B) hz, tubeEps_pos (B := B) hz]

theorem pivot_mem_Icc_four_tubeEps {o : Opening} {B : ℝ} (hz : 0 < o.z.im) :
    o.pivot ∈ Icc (4 * tubeEps o B) (2 * π - 4 * tubeEps o B) := by
  have h1 : tubeEps o B ≤ o.pivot / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : tubeEps o B ≤ (2 * π - o.pivot) / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hp := (opening_pivot_spec o hz).1
  have hp0 := hp.1
  have hp1 : o.pivot<2*π := by
    have h := hp.2; unfold fullTurn at h; exact h
  exact ⟨by linarith, by linarith⟩

theorem mem_Ioo_four_tubeEps_of_abs_cot_le {o : Opening} {B : ℝ} (hB : 0 ≤ B - 1)
    {y : ℝ} (hy : y ∈ Ioo 0 (2 * π)) (hcot : |Real.cot (y / 2)| ≤ B - 1) :
    y ∈ Ioo (4 * tubeEps o B) (2 * π - 4 * tubeEps o B) := by
  have hsin_pos : 0 < Real.sin (y / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
  have hcot_sq : Real.cot (y / 2) ^ 2 + 1 = (Real.sin (y / 2) ^ 2)⁻¹ := by
    rw [Real.cot_eq_cos_div_sin, div_pow]
    have hs : Real.sin (y / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_pos.ne'
    field_simp [hs]
    linarith [Real.sin_sq_add_cos_sq (y / 2)]
  have hsq_le : Real.cot (y / 2) ^ 2 + 1 < B ^ 2 + 1 := by
    have h1 : Real.cot (y / 2) ^ 2 ≤ (B - 1) ^ 2 := by
      rw [← sq_abs (Real.cot (y / 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) hcot 2
    nlinarith
  have hsin_sq : (B ^ 2 + 1)⁻¹ < Real.sin (y / 2) ^ 2 := by
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < Real.cot (y / 2) ^ 2 + 1) hsq_le
    rw [hcot_sq, inv_inv] at hinv
    exact hinv
  have hsin_gt : 1 / Real.sqrt (B ^ 2 + 1) < Real.sin (y / 2) := by
    rw [one_div, ← Real.sqrt_inv]
    exact (Real.sqrt_lt' hsin_pos).2 hsin_sq
  have heps : 4 * tubeEps o B ≤ 1 / Real.sqrt (B ^ 2 + 1) := by
    have h := (min_le_right _ _ : tubeEps o B ≤ 1 / (4 * Real.sqrt (B ^ 2 + 1)))
    have hs : 0 < Real.sqrt (B ^ 2 + 1) := by positivity
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ hs]
    have h' : tubeEps o B*(4*Real.sqrt (B^2+1)) ≤ 1 := h
    linarith
  have hle1 : Real.sin (y / 2) ≤ y / 2 := Real.sin_le (by linarith [hy.1])
  have hle2 : Real.sin (y / 2) ≤ π - y / 2 := by
    rw [← Real.sin_pi_sub]
    exact Real.sin_le (by linarith [hy.2])
  exact ⟨by linarith, by linarith⟩


/-- Deterministic Schramm-Wilson window through an arbitrary buffered compact cap. -/
theorem tube_chordal_window {o : Opening} {K : Set ℂ} {R δ M : ℝ}
    (hR : 0<R) (hδ : 0<δ) (hM : 0<M) (hz_pos : 0<o.z.im)
    (hKball : K⊆Metric.closedBall (0:ℂ) R) (hKconn : IsPreconnected (QuantumZipper.H\K))
    (hTarget : o.z∉K)
    (hBounds : ∀ (W : ℝ→ℝ) (t : ℝ),Continuous W→W 0=0→0≤t→
      QuantumZipper.fwdHull W t⊆K∩QuantumZipper.H→
      δ≤(QuantumZipper.fwdMap W t o.z).im ∧ ‖QuantumZipper.fwdMap W t o.z‖≤M)
    {r : Radial} (hval : r.valid) (hlife : r.life=⊤) (hWc : Continuous r.W)
    (hW0 : r.W 0=o.a.w) {T₀ : ℝ≥0} (hTrace : ∀ t≤T₀,o.inv (r.tip t)∈K) :
    let ε := tubeEps o ((M+12*R)/δ+1)
    let w : ℝ→ℝ := fun s=>r.W s.toNNReal
    let θ := θp (o.a.w+o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    let T := (T₀:ℝ)
    (∀ s∈Icc 0 T,Yp ε o.pivot w s∈Icc (4*ε) (2*π-4*ε)) ∧
    IsWindow r.W T θ A C u ∧ chordDriver A C θ r.W u T 0=0 ∧
    (∀ t : ℝ≥0,t≤T₀→
      QuantumZipper.fwdHull (chordDriver A C θ r.W u T) (u t)⊆K∩QuantumZipper.H ∧
      2*u t≤R^2 ∧ δ≤A t ∧ |C t|≤M+6*R ∧ |wch A C θ r.W t|≤6*R) := by
  intro ε w θ A C u T
  have hε : 0 < ε := tubeEps_pos (B := (M+12*R)/δ+1) hz_pos
  have hεπ : ε < π := tubeEps_lt_pi (B := (M+12*R)/δ+1) hz_pos
  have hwc : Continuous w := hWc.comp continuous_real_toNNReal
  have hT0 : 0 ≤ T := (T₀).coe_nonneg
  have hYp_cont : ContinuousOn (Yp ε o.pivot w) (Icc 0 T) := continuousOn_Yp hwc hε hεπ hT0
  have hhk : (o.a.w + o.pivot) - w 0 - o.pivot = 2 * π * ((0 : ℤ) : ℝ) := by
    simp [w, hW0]
  have hpiv4 := pivot_mem_Icc_four_tubeEps (B := (M+12*R)/δ+1) hz_pos
  have hC0 : C 0 = o.z.re := by
    have hZ0 : Zp ε o.pivot w 0 = Real.cot (o.pivot / 2) := by
      rw [Zp, Yp_zero hwc hε hεπ, GapPath.gDrift_of_mem ⟨by linarith [hpiv4.1], by linarith [hpiv4.2]⟩]
      ring
    have hloc0 := location_zero_val o hz_pos
    dsimp only [C]
    rw [Cp_zero, hZ0]
    linarith
  have hA0 : A 0 = o.z.im := Ap_zero
  have hθ0 : cis (θ 0) = o.poleImage := by
    dsimp only [θ]
    rw [θp_zero hwc hε hεπ]
    exact (opening_pivot_spec o hz_pos).2
  have hmob0 : ∀ z ∈ D, mob (A 0) (C 0) (cis (θ 0)) z = o.inv z := by
    intro z hzD
    rw [hA0, hC0, hθ0]
    refine mob_eq_opening_inv o fun h => ?_
    have hn : ‖z‖ < 1 := by simpa [D, Metric.mem_ball] using hzD
    have hp : ‖o.poleImage‖ = 1 := by
      rw [← hθ0]; unfold cis; exact Complex.norm_exp_ofReal_mul_I _
    rw [h, hp] at hn
    exact lt_irrefl 1 hn
  -- Key step: on any `[0, t₁]` (`t₁ ≤ T`) where `Yp ∈ [ε, 2π - ε]`, we get ALL the tight bounds,
  -- including `Yp s ∈ (4ε, 2π - 4ε)`!
  have hStep : ∀ t₁ ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t₁, Yp ε o.pivot w s ∈ Icc ε (2 * π - ε)) →
      IsWindow r.W t₁ θ A C u ∧
      chordDriver A C θ r.W u t₁ 0 = 0 ∧
      (∀ s ∈ Icc 0 t₁,
        QuantumZipper.fwdHull (chordDriver A C θ r.W u t₁) (u s)⊆K∩QuantumZipper.H ∧
        2*u s≤R^2 ∧ δ≤A s ∧ |C s|≤M+6*R ∧ |wch A C θ r.W s|≤6*R ∧
        Yp ε o.pivot w s∈Ioo (4*ε) (2*π-4*ε)) := by
    intro t₁ ht₁ hin
    have hWin : IsWindow r.W t₁ θ A C u :=
      isWindow_of_inside hWc hwc (fun _ _ => rfl) hhk hε hεπ hz_pos ht₁.1 hin
    have hWch0 : wch A C θ r.W 0 = 0 := by
      rw [wch, zc_eq_of_inside (fun _ _ => rfl) hhk le_rfl (hin 0 ⟨le_rfl, ht₁.1⟩)]
      have hZ0 : Zp ε o.pivot w 0 = Real.cot (o.pivot / 2) := by
        rw [Zp, Yp_zero hwc hε hεπ, GapPath.gDrift_of_mem ⟨by linarith [hpiv4.1], by linarith [hpiv4.2]⟩]
        ring
      rw [hA0, hC0, hZ0]
      linarith [location_zero_val o hz_pos]
    have hcd0 : chordDriver A C θ r.W u t₁ 0 = 0 := by
      rw [hWin.chordDriver_zero, hWch0]
    have hcd_cont : Continuous (chordDriver A C θ r.W u t₁) := hWin.continuous_chordDriver
    -- First show `fwdHull ⊆ closedBall 0 o.R` and `2 * u s ≤ o.R^2` and `6 * o.R < A s` for all `s ∈ [0, t₁]`
    have hHull_u_A : ∀ s ∈ Icc 0 t₁,
        QuantumZipper.fwdHull (chordDriver A C θ r.W u t₁) (u s) ⊆ K∩QuantumZipper.H ∧
        2 * u s ≤ R ^ 2 ∧ δ ≤ A s ∧ |C s| ≤ M+6*R := by
      intro s hs
      set sn : ℝ≥0 := s.toNNReal with hsn_def
      have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s hs.1
      have hsn_le_t₁ : (sn : ℝ) ≤ t₁ := hsn_coe ▸ hs.2
      have hsn_le_T : sn ≤ T₀ := NNReal.coe_le_coe.1 (hsn_coe.symm ▸ hs.2.trans ht₁.2)
      -- Show `H \ closedBall 0 o.R ⊆ H \ fwdHull (u s)` using `diskGenerated`
      have hHull_sub : QuantumZipper.fwdHull (chordDriver A C θ r.W u t₁) (u s) ⊆
          K∩QuantumZipper.H := by
        intro z hzK
        have hzH : z ∈ QuantumZipper.H :=
          (InteractingSLE.isHPHull_fwdHull hcd_cont (hWin.u_mem hs).1).1 hzK
        refine ⟨?_,hzH⟩
        by_contra hzNot
        have hzOut : z ∈ QuantumZipper.H \ K := ⟨hzH,hzNot⟩
        -- Map `H \ closedBall 0 o.R` into `D \ r.tip '' Icc 0 sn` via `o.f`
        have hbij := opening_full_disk o hz_pos
        have hf_cont : ContinuousOn o.f (QuantumZipper.H \ K) :=
          hbij.1.continuousOn.mono diff_subset
        have hpre : IsPreconnected (o.f '' (QuantumZipper.H \ K)) :=
          hKconn.image o.f hf_cont
        have hz0_mem : o.z ∈ QuantumZipper.H \ K := ⟨hz_pos,hTarget⟩
        have h0_mem : (0 : ℂ) ∈ o.f '' (QuantumZipper.H \ K) := by
          refine ⟨o.z, hz0_mem, ?_⟩
          unfold Opening.f; simp
        have hsub_D : o.f '' (QuantumZipper.H \ K) ⊆
            D \ r.tip '' Icc 0 sn := by
          rintro _ ⟨w', ⟨hw'H, hw'B⟩, rfl⟩
          refine ⟨(show points dWin=D from Metric.isOpen_ball.interior_eq) ▸ hbij.2.mapsTo hw'H, ?_⟩
          rintro ⟨v, hv, hv_eq⟩
          have hinv_eq : o.inv (r.tip v) = w' := by
            rw [hv_eq]
            exact (N28_3.opening_inv_f_inside o hz_pos hw'H).2
          exact hw'B (hinv_eq ▸ hTrace v (hv.2.trans hsn_le_T))
        have hgen := hval.2 sn (by simp [hlife])
        have hcc : o.f '' (QuantumZipper.H \ K) ⊆ r.dom sn := by
          have hgc : radialDomain r.W sn=connectedComponentIn (D \ radialTip r.W '' Icc 0 sn) 0 :=
            hgen.2.2.2.2.2
          show _ ⊆ radialDomain r.W sn
          rw [hgc]
          exact hpre.subset_connectedComponentIn h0_mem hsub_D
        have hfz_dom : o.f z ∈ r.dom sn := hcc ⟨z, hzOut, rfl⟩
        have hfz_D : o.f z ∈ D := by
          exact (show points dWin=D from Metric.isOpen_ball.interior_eq) ▸ hbij.2.mapsTo hzH
        have hnotK := (hWin.mem_radialDomain_iff hsn_le_t₁ hfz_D).1 hfz_dom
        rw [hmob0 (o.f z) hfz_D, (N28_3.opening_inv_f_inside o hz_pos hzH).2, hsn_coe] at hnotK
        exact hnotK hzK
      have hu_nonneg : 0 ≤ u s := (hWin.u_mem hs).1
      have hHull_ball := (hHull_sub.trans inter_subset_left).trans hKball
      have hcap : 2*u s≤R^2 := by
        have hle := InteractingSLE.HPHull.hcap_le_rad_sq
          ⟨QuantumZipper.fwdHull (chordDriver A C θ r.W u t₁) (u s),
            InteractingSLE.isHPHull_fwdHull hcd_cont hu_nonneg⟩ hHull_ball
        rwa [InteractingSLE.hcap_fwdHull hcd_cont hcd0 hu_nonneg] at hle
      let Wc := chordDriver A C θ r.W u t₁
      have hoz : o.z∈QuantumZipper.H\QuantumZipper.fwdHull Wc (u s) :=
        ⟨hz_pos,fun hz=>hTarget (hHull_sub hz).1⟩
      have hfzD : o.f o.z∈D := by unfold Opening.f; simp [D]
      have hfoz : o.f o.z=0 := by unfold Opening.f;simp
      have hdom := (hWin.mem_radialDomain_iff hsn_le_t₁ hfzD).2 (by
        rw [hmob0 _ hfzD,(N28_3.opening_inv_f_inside o hz_pos hz_pos).2,hsn_coe];exact hoz.2)
      have hchart := hWin.fwdMap_chart hsn_le_t₁ hdom
      rw [hmob0 _ hfzD,(N28_3.opening_inv_f_inside o hz_pos hz_pos).2,hsn_coe,hfoz] at hchart
      have hrg0 : radialMap r.W sn 0=0 := RadGen.radialMap_zero hwc.continuousOn
      rw [hrg0] at hchart
      have hclk := hWin.chordDriver_clock hs
      have haEq : QuantumZipper.fwdMap Wc (u s) o.z+Wc (u s)=(C s:ℂ)+(A s:ℂ)*I := by
        change _= _
        have hclk' : Wc (u s)=wch A C θ r.W s := hclk
        rw [hchart,hclk']
        unfold SW.mob
        have hne : cis (θ s)≠0 := Complex.exp_ne_zero _
        simp only [add_zero,sub_zero]
        field_simp [hne];ring
      have hB := hBounds Wc (u s) hcd_cont hcd0 hu_nonneg hHull_sub
      have hdriver := InteractingSLE.Theorem14.SB.Vr.abs_le_of_fwdHull_subset hcd_cont hcd0 hR hu_nonneg hHull_ball
      have hA : δ≤A s := by have he := congrArg Complex.im haEq; simp at he; linarith [hB.1]
      have hC : |C s|≤M+6*R := by
        have he := congrArg Complex.re haEq
        simp at he
        rw [←he]
        exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _ |>.trans hB.2) hdriver)
      exact ⟨hHull_sub,hcap,hA,hC⟩
    refine ⟨hWin,hcd0,fun s hs=>?_⟩
    obtain ⟨hHull_sub,hcap,hA_gt,hC_le⟩ := hHull_u_A s hs
    have hwch_le : |wch A C θ r.W s| ≤ 6 * R := by
      have h1 := InteractingSLE.Theorem14.SB.Vr.abs_le_of_fwdHull_subset hcd_cont hcd0 hR
        (hWin.u_mem hs).1 ((hHull_sub.trans inter_subset_left).trans hKball)
      rwa [hWin.chordDriver_clock hs] at h1
    have hYp_in : Yp ε o.pivot w s ∈ Ioo (4 * ε) (2 * π - 4 * ε) := by
      have hYs := hin s hs
      have hcot_eq : Real.cot (Yp ε o.pivot w s / 2) = (wch A C θ r.W s - C s) / A s := by
        have hzc := zc_eq_of_inside (fun _ _ => rfl) hhk hs.1 hYs
        have hZ : Zp ε o.pivot w s = Real.cot (Yp ε o.pivot w s / 2) := by
          rw [Zp, GapPath.gDrift_of_mem hYs]; ring
        have hwch_def : wch A C θ r.W s = A s * zc θ r.W s + C s := rfl
        rw [hwch_def, hzc, hZ]
        have hA_ne : A s ≠ 0 := (by linarith : 0 < A s).ne'
        field_simp [hA_ne]; ring
      have hcot_le : |Real.cot (Yp ε o.pivot w s / 2)| ≤ ((M+12*R)/δ+1)-1 := by
        rw [hcot_eq, abs_div, abs_of_pos (by linarith : 0 < A s)]
        have hnum : |wch A C θ r.W s-C s|≤M+12*R := by
          linarith [abs_sub (wch A C θ r.W s) (C s)]
        rw [add_sub_cancel_right]
        exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
          (div_le_div_of_nonneg_left (by positivity) hδ hA_gt)
      exact mem_Ioo_four_tubeEps_of_abs_cot_le (by rw [add_sub_cancel_right];positivity)
        ⟨by linarith [hYs.1],by linarith [hYs.2]⟩ hcot_le
    exact ⟨hHull_sub, hcap, hA_gt, hC_le, hwch_le, hYp_in⟩
  -- Continuity bootstrap: `Yp` cannot ever exit `[ε, 2π - ε]` on `[0, T]`!
  have hall_in : ∀ s ∈ Icc 0 T, Yp ε o.pivot w s ∈ Icc ε (2 * π - ε) := by
    by_contra hnot
    push_neg at hnot
    let Bad : Set ℝ := {s ∈ Icc 0 T | Yp ε o.pivot w s ∉ Ioo (2 * ε) (2 * π - 2 * ε)}
    have hBad_ne : Bad.Nonempty := by
      obtain ⟨s, hs, hns⟩ := hnot
      refine ⟨s, hs, fun h => ?_⟩
      exact hns ⟨by linarith [h.1], by linarith [h.2]⟩
    have hBad_closed : IsClosed Bad := by
      have heq : Bad = Icc 0 T ∩ (Yp ε o.pivot w) ⁻¹' (Ioo (2 * ε) (2 * π - 2 * ε))ᶜ := rfl
      rw [heq]
      exact hYp_cont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl
    have hBad_bdd : BddBelow Bad := ⟨0, fun s hs => hs.1.1⟩
    let t₁ := sInf Bad
    have ht₁_mem : t₁ ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have ht₁_Icc : t₁ ∈ Icc 0 T := ht₁_mem.1
    have hprior : ∀ s ∈ Icc 0 t₁, Yp ε o.pivot w s ∈ Icc ε (2 * π - ε) := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · -- At `t₁`, by continuity from the left (or `t₁ = 0`), `Yp t₁ ∈ [2ε, 2π - 2ε] ⊆ [ε, 2π - ε]`
        rcases eq_or_lt_of_le ht₁_Icc.1 with h0 | hpos
        · rw [← h0, Yp_zero hwc hε hεπ]
          exact ⟨by linarith [hpiv4.1], by linarith [hpiv4.2]⟩
        · have hle_nhds : 𝓝[<] t₁ ≤ 𝓝[Icc 0 T] t₁ :=
            le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hpos)
              fun x hx => ⟨hx.1.le, hx.2.le.trans ht₁_Icc.2⟩))
          have hlim : Tendsto (Yp ε o.pivot w) (𝓝[<] t₁) (𝓝 (Yp ε o.pivot w t₁)) :=
            (hYp_cont t₁ ht₁_Icc).tendsto.mono_left hle_nhds
          have hev : ∀ᶠ x in 𝓝[<] t₁, Yp ε o.pivot w x ∈ Icc (2 * ε) (2 * π - 2 * ε) := by
            filter_upwards [Ioo_mem_nhdsLT hpos] with x hx
            have hx_not_bad : x ∉ Bad := fun hb => not_lt_of_ge (csInf_le hBad_bdd hb) hx.2
            have hx_in : Yp ε o.pivot w x ∈ Ioo (2 * ε) (2 * π - 2 * ε) := by
              by_contra hno
              exact hx_not_bad ⟨⟨hx.1.le, hx.2.le.trans ht₁_Icc.2⟩, hno⟩
            exact ⟨hx_in.1.le, hx_in.2.le⟩
          have hmem := isClosed_Icc.mem_of_tendsto hlim hev
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      · have hs_not_bad : s ∉ Bad := fun hb => not_lt_of_ge (csInf_le hBad_bdd hb) hlt
        have hs_in : Yp ε o.pivot w s ∈ Ioo (2 * ε) (2 * π - 2 * ε) := by
          by_contra hno
          exact hs_not_bad ⟨⟨hs.1, hs.2.trans ht₁_Icc.2⟩, hno⟩
        exact ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
    have htight := (hStep t₁ ht₁_Icc hprior).2.2 t₁ ⟨ht₁_Icc.1, le_rfl⟩
    have h4 := htight.2.2.2.2.2
    exact ht₁_mem.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  obtain ⟨hWin, hcd0, hall⟩ := hStep T ⟨hT0, le_rfl⟩ hall_in
  refine ⟨fun s hs => let h := (hall s hs).2.2.2.2.2; ⟨h.1.le, h.2.le⟩, hWin, hcd0, fun t ht => ?_⟩
  have htIcc : (t : ℝ) ∈ Icc 0 T := ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hall (t : ℝ) htIcc
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact map conjugation through the actual arbitrary-cap window. -/
theorem tube_fwdMap_chart {o : Opening} {Bnd : ℝ} (hz_pos : 0<o.z.im)
    {r : Radial} (hval : r.valid) (hlife : r.life = ⊤) (hWc : Continuous r.W)
    (hW0 : r.W 0 = o.a.w) {T₀ : ℝ≥0} {t : ℝ≥0} (ht : t ≤ T₀)
    (hWindow :
      let ε := tubeEps o Bnd
      let w : ℝ→ℝ := fun s=>r.W s.toNNReal
      IsWindow r.W (T₀:ℝ) (θp (o.a.w+o.pivot) ε o.pivot w)
        (Ap o.z.im ε o.pivot w) (Cp o.z.im ε o.pivot w) (up o.z.im ε o.pivot w)) :
    let ε := tubeEps o Bnd
    let w : ℝ → ℝ := fun s => r.W s.toNNReal
    let θ := θp (o.a.w + o.pivot) ε o.pivot w
    let A := Ap o.z.im ε o.pivot w
    let C := Cp o.z.im ε o.pivot w
    let u := up o.z.im ε o.pivot w
    let Wc := chordDriver A C θ r.W u (T₀ : ℝ)
    (∀ z ∈ QuantumZipper.H, o.f z ∈ r.dom t ↔ z ∉ QuantumZipper.fwdHull Wc (u t)) ∧
    (∀ z ∈ QuantumZipper.H \ QuantumZipper.fwdHull Wc (u t),
      QuantumZipper.fwdMap Wc (u t) z + Wc (u t) =
        mob (A t) (C t) (cis (θ t)) (r.g t (o.f z))) := by
  intro ε w θ A C u Wc
  have hε : 0 < ε := tubeEps_pos (B:=Bnd) hz_pos
  have hεπ : ε < π := tubeEps_lt_pi (B:=Bnd) hz_pos
  have hwc : Continuous w := hWc.comp continuous_real_toNNReal
  have hpiv4 := pivot_mem_Icc_four_tubeEps (B:=Bnd) hz_pos
  have hWin : IsWindow r.W (T₀:ℝ) θ A C u := hWindow
  have hbij := opening_full_disk o hz_pos
  have hA0 : A 0 = o.z.im := Ap_zero
  have hC0 : C 0 = o.z.re := by
    have hZ0 : Zp ε o.pivot w 0 = Real.cot (o.pivot / 2) := by
      rw [Zp, Yp_zero hwc hε hεπ, GapPath.gDrift_of_mem ⟨by linarith [hpiv4.1], by linarith [hpiv4.2]⟩]
      ring
    dsimp only [C]; rw [Cp_zero, hZ0]; linarith [location_zero_val o hz_pos]
  have hθ0 : cis (θ 0) = o.poleImage := by
    dsimp only [θ]; rw [θp_zero hwc hε hεπ]; exact (opening_pivot_spec o hz_pos).2
  have hmob0 : ∀ z ∈ D, mob (A 0) (C 0) (cis (θ 0)) z = o.inv z := by
    intro z hzD
    rw [hA0, hC0, hθ0]
    refine mob_eq_opening_inv o fun h => ?_
    have hn : ‖z‖ < 1 := by simpa [D, Metric.mem_ball] using hzD
    rw [h, ← hθ0, cis, Complex.norm_exp_ofReal_mul_I] at hn
    exact lt_irrefl 1 hn
  have hiff : ∀ z ∈ QuantumZipper.H, o.f z ∈ r.dom t ↔ z ∉ QuantumZipper.fwdHull Wc (u t) := by
    intro z hzH
    have hfzD : o.f z ∈ D := by
      exact (show points dWin=D from Metric.isOpen_ball.interior_eq) ▸ hbij.2.mapsTo hzH
    have h1 := hWin.mem_radialDomain_iff (NNReal.coe_le_coe.2 ht) hfzD
    rw [hmob0 (o.f z) hfzD, (N28_3.opening_inv_f_inside o hz_pos hzH).2] at h1
    exact h1
  refine ⟨hiff, fun z hz => ?_⟩
  have hfz_dom : o.f z ∈ r.dom t := (hiff z hz.1).2 hz.2
  have hfzD : o.f z ∈ D := by
    exact (show points dWin=D from Metric.isOpen_ball.interior_eq) ▸ hbij.2.mapsTo hz.1
  have hchart := hWin.fwdMap_chart (NNReal.coe_le_coe.2 ht) hfz_dom
  rw [hmob0 (o.f z) hfzD, (N28_3.opening_inv_f_inside o hz_pos hz.1).2] at hchart
  have hclk : Wc (u t) = wch A C θ r.W t := hWin.chordDriver_clock ⟨t.2, NNReal.coe_le_coe.2 ht⟩
  rw [hchart, hclk]
  simp only [Radial.g]
  try ring

end IGBlueprint.Lib.N25_6
