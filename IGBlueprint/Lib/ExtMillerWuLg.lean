import IGBlueprint.Lib.ExtMillerWuSe
import IGBlueprint.Lib.ExtMillerWuPc
import IGBlueprint.Lib.ExtMillerWuOcc

/-!
# Miller–Wu, intersection dimension: the lower bound for one curve given the other
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open QuantumZipper QuantumZipper.RS InteractingSLE InteractingSLE.Dimension
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3Fin

theorem dimH_image_open {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {A : Set ℂ} (hA : A ⊆ U) :
    dimH (f '' A) ≤ dimH A := by
  refine dimH_image_le_of_locally_lipschitzOn fun z hz => ?_
  have h1 : ContDiffAt ℂ 1 f z := ((hf.analyticOnNhd hU) z (hA hz)).contDiffAt
  obtain ⟨C, t, ht, hC⟩ := h1.exists_lipschitzOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩

/-- The two maps of the composition after time `q`. -/
theorem Smp.comp_maps {W : ℝ → ℝ} {η : ℝ → ℂ} (S : Smp W η) {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) :
    ContinuousOn (Fb (shiftDrive W q) u) Hbar ∧ ∀ x' : ℝ, Fb W (q + u) x' = Fb W q (Fb (shiftDrive W q) u x') := by
  have hc := QuantumZipper.RS.continuous_shiftDrive S.c q
  have h0 := QuantumZipper.RS.shiftDrive_zero W q
  exact ⟨((S.tp_tr hq).hasBdryLimits hc h0 hu).continuousOn, fun x' =>
    (CfNoReturn.extendFrom_add_eq S.tr S.c S.z hq hu (of_mem_Hbar x')).1⟩

/-- The scaled map close to its boundary values. -/
theorem close_bdry {Φ : ℂ → ℂ} (hΦ : ContinuousOn Φ Hbar) {s : ℝ} (hs : 0 < s) : ∀ ε > 0, ∃ δ > 0,
    ∀ x ∈ Icc (4 : ℝ) 5, ∀ x' ∈ Icc (4 : ℝ) 5, ∀ y : ℝ, 0 < y → y < δ → |x - x'| < δ →
      dist (Φ (s * zp x y) / s) (Φ (s * x') / s) < ε := by
  intro ε hε
  set f : ℝ × ℝ → ℂ := fun p => Φ (s * zp p.1 p.2) / s with hf
  have hzc : Continuous fun p : ℝ × ℝ => (s : ℂ) * zp p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => ((p.1 : ℂ) + p.2 * Complex.I) := by fun_prop
    refine continuous_const.mul (this.congr fun p => ?_)
    apply Complex.ext <;> simp [zp]
  have hc : ContinuousOn f (Icc (4 : ℝ) 5 ×ˢ Icc (0 : ℝ) 1) := by
    refine (hΦ.comp hzc.continuousOn fun p hp => ?_).div_const _
    show (0 : ℝ) ≤ ((s : ℂ) * zp p.1 p.2).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg hs.le hp.2.1
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun x hx x' hx' y hy hy' hxx => ?_⟩
  have h1 := h (x, y) ⟨hx, hy.le, hy'.le.trans (min_le_right _ _)⟩ (x', 0) ⟨hx', le_rfl, zero_le_one⟩ (by
    rw [Prod.dist_eq]
    refine max_lt (hxx.trans_le (min_le_left _ _)) ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hy]; exact hy'.trans_le (min_le_left _ _))
  have e : zp x' 0 = (x' : ℂ) := by apply Complex.ext <;> simp [zp]
  simpa [hf, e] using h1

variable {c : Curve} {k ρ a : ℝ}

/-- **The lower bound for one curve given the other.** -/
theorem lower_given (hk : 0 < k) (hk4 : k ≤ 4) (hρ : -2 < ρ) (hρ₂ : k / 2 - 4 < ρ)
    (hρ₃ : ρ < k / 2 - 2) (ha : 0 < a) (hg : Good c) {w : ℝ≥0 → ℝ} {η : ℝ → ℂ} (hD : Drv c w η)
    {T s : ℝ≥0} {c₀ L₀ b R η' : ℝ} (hη : 0 < η') (hη1 : η' < al k ρ) (hs : 0 < s) (hc₀ : 0 < c₀) (hL₀ : 0 < L₀) (hb : 0 < b)
    (hWin : ∃ᶠ n : ℕ in atTop, Win (fun z => fwdMapInv (drA w 1) (s ^ 2 * T) (s * z) / s) (al k ρ) η' a 4 5 c₀ L₀ b R (1 / ((n : ℝ) + 1)))
    {wt : Word} (hwt : wt.legal) {P : Measure Curve} (hP : HolderLaw k wt .right ρ c P) :
    ¬ ∀ᵐ y ∂P, dimH (c.finiteTrace ∩ y.finiteTrace ∩ QuantumZipper.H) < ENNReal.ofReal a := by
  intro hcon
  obtain ⟨hP1, hP2, hP3, -⟩ := hP
  have S := hD.smp
  set W : ℝ → ℝ := fun s => w s.toNNReal with hW
  set u : ℝ := (s : ℝ) ^ 2 * T with hu
  have hu0 : 0 ≤ u := by positivity
  have hs0 : (0 : ℝ) < s := hs
  have hα : 0 < al k ρ := hη.trans hη1
  set Φ := Fb (shiftDrive W 1) u with hΦd
  obtain ⟨hΦc, hΦe⟩ := S.comp_maps (q := 1) (u := u) zero_le_one hu0
  have hcs := QuantumZipper.RS.continuous_shiftDrive S.c 1
  have h0s := QuantumZipper.RS.shiftDrive_zero W 1
  set φ : ℝ → ℂ := fun x => Φ ((s : ℝ) * x) / (s : ℝ) with hφd
  set h : ℂ → ℂ := fun z => Φ ((s : ℝ) * z) / (s : ℝ) with hhd
  have hsH : ∀ z ∈ QuantumZipper.H, ((s : ℝ) : ℂ) * z ∈ QuantumZipper.H := fun z hz => by
    show 0 < (((s : ℝ) : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hs0 hz
  have hdr : EqOn (shiftDrive W 1) (drA w 1) (Icc 0 u) := fun t ht => by
    show w ((1 + t).toNNReal) - w ((1 : ℝ).toNNReal) = w (1 + t.toNNReal) - w 1
    rw [Real.toNNReal_add zero_le_one ht.1, Real.toNNReal_one]
  have hh : ∀ z ∈ QuantumZipper.H, fwdMapInv (drA w 1) (s ^ 2 * T) (s * z) / s = h z := fun z hz => by
    show _ = Φ _ / _
    rw [hΦd, Fb_H hcs h0s hu0 (hsH z hz)]
    congr 1
    exact (ExtBeffara.fwdMapInv_congr hcs h0s (drA_cont hD.wc _) (drA_zero _ _) hu0 hdr (hsH z hz)).symm
  have hφc : ContinuousOn φ (Icc 4 5) := by
    refine ((hΦc.comp (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ => ((s : ℝ) : ℂ) * (x : ℂ)))
      fun x _ => ?_)).div_const _
    rw [← Complex.ofReal_mul]; exact of_mem_Hbar _
  have hinj : InjOn h QuantumZipper.H := fun z₁ h₁ z₂ h₂ he => by
    have hne : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
    have e1 : Φ ((s : ℝ) * z₁) = Φ ((s : ℝ) * z₂) := (div_left_inj' hne).1 he
    rw [hΦd, Fb_H hcs h0s hu0 (hsH z₁ h₁), Fb_H hcs h0s hu0 (hsH z₂ h₂)] at e1
    exact mul_left_cancel₀ hne (QuantumZipper.RS.injOn_fwdMapInv hcs h0s hu0 (hsH z₁ h₁) (hsH z₂ h₂) e1)
  have hclose := close_bdry hΦc hs0
  set F₁ : ℝ → ℂ := fun x => Fb W (1 + u) ((s : ℝ) * x : ℝ) with hF₁
  have hF₁e : ∀ x, F₁ x = Fb W 1 (Φ ((s : ℝ) * x)) := fun x => by
    show Fb W (1 + u) _ = _
    rw [hΦe]; push_cast; rfl
  have hτ : 0 ≤ 1 + u := by linarith
  -- the pocket which carries the windows
  obtain ⟨i, x₀, δ, c₀', hδ, ⟨g, c₁, C₁, hc₁, hC₁, hgb, hgQ⟩, hc₀', hfr⟩ := select (ι := Disks .right c) hφc hb hc₀ hclose
    (hWin.mono fun n hn => hn.congr hh)
    (fun i x δ => ∃ (g : ℝ → ℝ) (c₁ C₁ : ℝ), 0 < c₁ ∧ 0 < C₁ ∧ BiL c₁ C₁ g ∧
      ∀ t ∈ Icc (x - δ) (x + δ), g t < 0 ∧ localCoord (representative i).chart (g t) = F₁ t ∧ 0 < (F₁ t).im)
    (fun x hx hbx => by
      have h1 : 0 < (Φ ((s : ℝ) * x)).im := by
        have h2 : 0 < (φ x).im := by linarith
        have h3 : (φ x).im = (Φ ((s : ℝ) * x)).im / s := Complex.div_ofReal_im _ _
        rw [h3] at h2
        exact (div_pos_iff_of_pos_right hs0).1 h2
      have h2 : 0 < (F₁ x).im := by
        rw [hF₁e, Fb_H S.c S.z zero_le_one h1]
        exact QuantumZipper.RS.fwdMapInv_mem_H S.c S.z zero_le_one h1
      obtain ⟨i, δ, hδ, g, c₁, C₁, h3, h4, h5, h6⟩ := exists_right_chart hg hD.tr S hτ (mul_pos hs0 (by linarith [hx.1] : 0 < x)) h2
      refine ⟨i, δ / s, by positivity, fun t => g (s * t), c₁ * s, C₁ * s, by positivity, by positivity, fun p q hpq => ?_,
        fun t ht => h6 _ ?_⟩
      · have := h5 (s * p) (s * q) (mul_le_mul_of_nonneg_left hpq hs0.le)
        constructor <;> [convert this.1 using 1; convert this.2 using 1] <;> ring
      · have e : (s : ℝ) * (δ / s) = δ := by field_simp
        have h7 := mul_le_mul_of_nonneg_left ht.1 hs0.le
        have h8 := mul_le_mul_of_nonneg_left ht.2 hs0.le
        constructor <;> nlinarith)
  obtain ⟨hp, hps, -⟩ := rep_info i
  set p := representative i with hpd
  -- the law in the pocket
  obtain ⟨v, hv, hlaw⟩ := hP3 p hp hps
  obtain ⟨hvl, hvr⟩ := armWord_spec hwt hρ i
  have hlaw' : P.map p.branch = chordal k (armWord wt ρ i) := by
    rw [hlaw.2]; exact N6_5Fin.reads_chordal hk hv hvr
  have hcum : ∀ r, 0 ≤ r → (armWord wt ρ i).cum .left r = ρ := fun r hr => by
    have := hvr.2.1 r hr
    rwa [show p.side.opp = .left by rw [hps]; rfl] at this
  obtain ⟨m, hm, hmlaw⟩ := wl_swap hk hvl hcum
  -- the reflected families
  have hgs := hgb.strictMono hc₁
  set δ₀ := -g (x₀ + δ) with hδ₀
  have hδ₀0 : 0 < δ₀ := neg_pos.2 (hgQ (x₀ + δ) ⟨by linarith, le_rfl⟩).1
  set M := -g (x₀ - δ) with hM
  set K₁ : ℝ := max (max (c₁ ^ (-al k ρ)) C₁) 1 with hK₁
  have hK₁0 : 0 < K₁ := lt_max_of_lt_right one_pos
  have hev : ∀ᶠ n : ℕ in atTop, C₁ * (1 / ((n : ℝ) + 1)) < δ₀ / 8 := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C₁
    rw [mul_zero] at this
    exact this.eventually_lt_const (by positivity)
  obtain ⟨ν, hν, hνP⟩ := extraction_of_frequently_atTop (hfr.and_eventually hev)
  have hn0 : ∀ j : ℕ, (0 : ℝ) < 1 / ((ν j : ℝ) + 1) := fun j => by positivity
  choose hνP hνev using hνP
  choose y S₀ S' l r wW hy hyn hF hSS hmass heq hlast using hνP
  have hflip : ∀ j, Fam (al k ρ) η' δ₀ M c₀' (c₁ ^ (-(al k ρ + η')) * L₀) (K₁ * (1 / ((ν j : ℝ) + 1))) (S' j)
      (fun i => -g (r j i)) (fun i => -g (l j i)) (wW j) (fun i i' => ek a (h (zp (l j i) (y j))) (h (zp (l j i') (y j)))) := fun j => by
    have h1 := (hF j).flip (hSS j) hgb hc₁ hα hη (heq j) (hmass j) (M := M) (δ₀ := δ₀)
      (fun i hi => by
        rw [hM, neg_neg]
        exact hgs.monotone ((hlast j i hi).2.1 ⟨le_rfl, ((hF j).lr i (hSS j hi)).le⟩).1)
      (fun i hi => by
        rw [hδ₀, neg_neg]
        exact hgs.monotone ((hlast j i hi).2.1 ⟨((hF j).lr i (hSS j hi)).le, le_rfl⟩).2)
      (fun i hi => (mul_le_mul_of_nonneg_left (hlast j i hi).1 hC₁.le).trans (hνev j).le)
    exact { h1 with dg := h1.dg.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (hn0 j).le) }
  have hεt : Tendsto (fun j => K₁ * (1 / ((ν j : ℝ) + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hν.tendsto_atTop).const_mul K₁
    rwa [mul_zero] at this
  obtain ⟨c', L', hc', hL', hrich⟩ := chordal_rich hk hk4 hρ hρ₂ hρ₃ hm hη hη1 hδ₀0 hc₀' (by positivity)
    (fun j => mul_pos hK₁0 (hn0 j)) hεt hflip (fun j i hi => by
      have h1 := (hgb _ _ ((hF j).lr i (hSS j hi)).le).2
      have h2 := mul_le_mul_of_nonneg_left (hlast j i hi).1 hC₁.le
      have h3 : C₁ * (1 / ((ν j : ℝ) + 1)) ≤ K₁ * (1 / ((ν j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (hn0 j).le
      linarith)
  refine hrich ?_
  rw [hmlaw, ← hlaw']
  refine ae_map_of_ae ExtYu.mcEquiv.measurable ?_
  rw [Measure.map_congr hlaw.1.ae_eq_mk]
  refine ae_map_of_ae hlaw.1.measurable_mk ?_
  filter_upwards [hP2, hcon, hlaw.1.ae_eq_mk] with Y hY1 hY2 hY3 hR
  rw [← hY3] at hR
  refine absurd hY2 (not_lt.2 ?_)
  -- the compact set
  have hF₁c : ContinuousOn F₁ (Icc 4 5) :=
    (S.Fb_cont hτ).comp (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ => (((s : ℝ) * x : ℝ) : ℂ)))
      fun x _ => of_mem_Hbar _
  set X : Set ℝ := {x ∈ Icc (4 : ℝ) 5 | b / 2 ≤ (φ x).im ∧ F₁ x ∈ c.finiteTrace ∩ Y.finiteTrace} with hX
  have hXc : IsCompact X := by
    have h1 := (Complex.continuous_im.comp_continuousOn hφc).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := b / 2))
    have h2 := hF₁c.preimage_isClosed_of_isClosed isClosed_Icc
      ((N4_7Meas.isClosed_finiteTrace c).inter (N4_7Meas.isClosed_finiteTrace Y))
    have e : X = Icc 4 5 ∩ (Complex.im ∘ φ) ⁻¹' Ici (b / 2) ∩ (Icc 4 5 ∩ F₁ ⁻¹' (c.finiteTrace ∩ Y.finiteTrace)) := by
      ext x; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
    exact isCompact_Icc.of_isClosed_subset (e ▸ h1.inter h2) fun x hx => hx.1
  have hK : IsCompact (φ '' X) := hXc.image_of_continuousOn (hφc.mono fun x hx => hx.1)
  have hXim : ∀ x ∈ X, Φ ((s : ℝ) * x) ∈ QuantumZipper.H := fun x hx => by
    have h2 : 0 < (φ x).im := by linarith [hx.2.1]
    have h3 : (φ x).im = (Φ ((s : ℝ) * x)).im / s := Complex.div_ofReal_im _ _
    rw [h3] at h2
    exact (div_pos_iff_of_pos_right hs0).1 h2
  have hdim : dimH (φ '' X) ≤ dimH (c.finiteTrace ∩ Y.finiteTrace ∩ QuantumZipper.H) := by
    have hsub : F₁ '' X ⊆ c.finiteTrace ∩ Y.finiteTrace ∩ QuantumZipper.H := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨hx.2.2, ?_⟩
      rw [hF₁e, Fb_H S.c S.z zero_le_one (hXim x hx)]
      exact QuantumZipper.RS.fwdMapInv_mem_H S.c S.z zero_le_one (hXim x hx)
    refine le_trans ?_ (dimH_mono hsub)
    have e : φ '' X = (fun z => fwdMap W 1 z / (s : ℝ)) '' (F₁ '' X) := by
      rw [image_image]
      refine image_congr fun x hx => ?_
      show _ = fwdMap W 1 (F₁ x) / _
      rw [hF₁e, Fb_H S.c S.z zero_le_one (hXim x hx), QuantumZipper.RS.fwdMap_fwdMapInv S.c S.z zero_le_one (hXim x hx)]
    rw [e]
    refine dimH_image_open (QuantumZipper.FwdHolo.isOpen_compl_fwdHull S.c zero_le_one)
      ((FwdHolo.differentiableOn_fwdMap S.c zero_le_one).div_const _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hF₁e, Fb_H S.c S.z zero_le_one (hXim x hx)]
    exact QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull S.c S.z zero_le_one (hXim x hx)
  refine le_trans ?_ hdim
  refine dim_of_rich (α := al k ρ) ha hc' hL'.le hK hinj hclose hεt (hR.mono fun j hj => ?_)
  refine ⟨y j, S' j, l j, r j, _, _, wW j, _, hy j, (hyn j).trans ?_, fun i hi => ⟨(hF j).lo i (hSS j hi), (hF j).hi i (hSS j hi),
    (hlast j i hi).1.trans ?_⟩, fun i hi i' hi' he => ?_, fun i hi => ⟨(hF j).w0 i (hSS j hi), (hflip j).lr i hi⟩, hj, ?_⟩
  · have : (j : ℝ) ≤ ν j := by exact_mod_cast hν.id_le j
    gcongr
  · have : (j : ℝ) ≤ ν j := by exact_mod_cast hν.id_le j
    gcongr
  · by_contra hne
    have h1 := (hF j).lr i (hSS j hi)
    have h2 := (hF j).lr i' (hSS j hi')
    rcases (hF j).dis i (hSS j hi) i' (hSS j hi') hne with h3 | h3 <;> linarith
  · rintro i hi ⟨z, hz1, hz2⟩
    have hz3 : -z ∈ (p.branch Y).realTrace := mem_mc_real.1 hz1
    have hle := ((hF j).lr i (hSS j hi)).le
    obtain ⟨x, hx, hxz⟩ := intermediate_value_Icc hle (hgb.continuous hc₁).continuousOn
      (show -z ∈ Icc (g (l j i)) (g (r j i)) from ⟨by linarith [hz2.2], by linarith [hz2.1]⟩)
    have h1 := hgQ x ((hlast j i hi).2.1 hx)
    refine ⟨x, hx, mem_image_of_mem _ ⟨⟨((hF j).lo i (hSS j hi)).trans hx.1, hx.2.trans ((hF j).hi i (hSS j hi))⟩,
      (hlast j i hi).2.2 x hx, ?_⟩⟩
    refine (meet_iff hg hY1 h1.2.2).2 ⟨p, hp, hps, g x, h1.1, h1.2.1, ?_⟩
    rw [hxz]; exact hz3

end IGBlueprint.Lib.ExtMillerWu
