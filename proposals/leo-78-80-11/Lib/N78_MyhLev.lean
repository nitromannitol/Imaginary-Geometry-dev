import IGBlueprint.Lib.N78_MyhHlf

/-!
# Node 78.1, `MoveSideStep`: the two heights of a run in the half plane, with the right whole turn

`half_level`: see `N78_MyhHlf`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Myh

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N78_Myg IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N78_Mva (bar)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_eq zip_plate zip_lift)
open IGBlueprint.Lib.N78_Kmv (drv)
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq)
open QuantumZipper (fwdHull fwdMap fwdMapInv logDerivFwd)

variable {k : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {r : ℝ} {ψ : ℂ → ℂ} {θ : ℝ → ℝ≥0} {e : Side}

/-- The path of a stage before a time of its life. -/
theorem pth_of (h : Reg w a) {t' : ℝ≥0} (ht : (t' : ℝ≥0∞) ≤ a.life) : Pth a.η t' where
  cont := h.cont
  zero := h.gen.1.1
  im s := by
    rcases le_total (s : ℝ≥0∞) a.life with h1 | h1
    · exact h.gen.2.1 s h1
    · rw [h.gen.2.2.1 s h1]
      refine h.gen.2.1 _ ?_
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h1)]
  inj := h.inj.mono fun s hs => (ENNReal.coe_le_coe.2 (le_of_lt hs)).trans ht

theorem real_of_cl {ρ : ℝ} {z : ℂ} (hz : z ∈ closure (halfDisk ρ)) (h : z.im = 0) : z = (z.re : ℂ) ∧ z.re ∈ Icc (-ρ) ρ :=
  ⟨Complex.ext rfl (by rw [h, Complex.ofReal_im]), abs_le.1 ((Complex.abs_re_le_norm z).trans (N27_6Fin.clHalf_sub hz).2)⟩

/-- **The two heights of a run**, with the argument which fits the secants of the path. -/
theorem half_level (X : Shr a r ψ θ e) (E : Env k w a G) {t' : ℝ≥0} (ht' : (t' : ℝ≥0∞) ≤ a.life) (hθt : ∀ x ∈ Ioo (-r) r, θ x < t')
    {S : ℝ≥0 → ℝ≥0 → ℝ} (hS : PSec a.η t' S) {T₀ : ℂ → ℂ → ℝ} (hT₀ : PairLift (closure (halfDisk r)) ψ T₀) {b : ℂ → ℝ}
    (hb : ∀ z ∈ halfDisk r, Tendsto (T₀ z) (𝓝[≠] z) (𝓝 (b z)))
    (hfit : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, θ x < θ y → S (θ x) (θ y) = T₀ (x : ℝ) (y : ℝ) + e.select 0 π) :
    Tendsto (fun z => G (ψ z) - chi k * b z) (𝓝[H] (0 : ℂ)) (𝓝 (e.select (-lam k) (lam k))) := by
  have hr := X.pos
  obtain ⟨A, C⟩ := X.chart
  obtain ⟨T, m, n, u, v, hTl, hT0, hout, F, hu, hv, hle, ⟨x₁, hx₁, hTx⟩, hval⟩ := X.view E C
  have hTt : T < t' := hTx ▸ hθt x₁ hx₁
  have hN := zip_nearId E.reg hT0 hTl.le
  obtain ⟨Λ, hΛ⟩ := hN.exists_secArg
  set ρ := r * (1 / 20) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by rw [hρ]; linarith
  have hsub : halfDisk ρ ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball hρr.le hz.2⟩
  have hcl : closure (halfDisk ρ) ⊆ closure (halfDisk r) := closure_mono hsub
  have hIcc : ∀ x ∈ Icc (-ρ) ρ, x ∈ Ioo (-r) r := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdiv : ∀ x ∈ Icc (-ρ) ρ, |x / r| ≤ 1 / 20 := fun x hx => by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; have := abs_le.2 hx; linarith
  have hup : ∀ z ∈ closure (halfDisk ρ), 0 < z.im → z ∈ halfDisk r := fun z hz h =>
    ⟨h, mem_ball_zero_iff.2 ((N27_6Fin.clHalf_sub hz).2.trans_lt hρr)⟩
  have hho : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball
  -- the map at the time `T` on the half disc
  set g : ℂ → ℂ := fun z => fwdMap (drv a) T (ψ z) with hg
  have hin : ∀ z ∈ halfDisk r, ψ z ∈ QuantumZipper.H \ fwdHull (drv a) T := fun z hz => ⟨(X.off z hz).1, hout z hz⟩
  have gH : MapsTo g (halfDisk r) H := fun z hz => QuantumZipper.FwdHolo.mapsTo_fwdMap (drv_c E.reg) T.coe_nonneg (hin z hz)
  have gd : DifferentiableOn ℂ g (halfDisk r) := (QuantumZipper.FwdHolo.differentiableOn_fwdMap (drv_c E.reg) T.coe_nonneg).comp X.diff hin
  have gi : InjOn g (halfDisk r) := fun z hz z' hz' h => X.inj (subset_closure hz) (subset_closure hz')
    (QuantumZipper.FwdHolo.injOn_fwdMap (drv_c E.reg) T.coe_nonneg (hin z hz) (hin z' hz') h)
  have gc : ∀ z ∈ halfDisk r, ContinuousAt g z := fun z hz => (gd.differentiableAt (hho.mem_nhds hz)).continuousAt
  -- its limits on the real line
  have hgR : ∀ x ∈ Icc (-ρ) ρ, gR (x / r) ∈ Ioo u v := fun x hx => by
    obtain ⟨c1, -⟩ := gR_facts (hdiv x hx); exact ⟨by linarith [c1.1], by linarith [c1.2]⟩
  have glim : ∀ x ∈ Icc (-ρ) ρ, Tendsto g (𝓝[halfDisk ρ] (x : ℂ)) (𝓝 ((m (gR (x / r)) : ℝ) : ℂ)) := fun x hx => by
    have h1 := (F.lim _ (hgR x hx)).mono_right nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℂ => gm (z / r)) (𝓝[halfDisk ρ] (x : ℂ)) (𝓝[H] ((gR (x / r) : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : ContinuousAt gm ((x : ℂ) / r) := gm_cont (by
          rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]; linarith [hdiv x hx])
        have h4 : ContinuousAt (fun z : ℂ => gm (z / r)) (x : ℂ) :=
          ContinuousAt.comp (g := gm) (f := fun z : ℂ => z / r) h3 (continuousAt_id.div_const _)
        have h5 : gm ((x : ℂ) / r) = ((gR (x / r) : ℝ) : ℂ) := by rw [← Complex.ofReal_div, gm_real]
        rw [← h5]; exact h4.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz using (kap_inv hr hz.1 (mem_ball_zero_iff.1 hz.2)).1
    refine (h1.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    show fwdMap (drv a) T (ψ (kap r (gm (z / r)))) = _
    rw [(kap_inv hr hz.1 (mem_ball_zero_iff.1 hz.2)).2]
  set σ : ℂ → ℂ := extendFrom (halfDisk ρ) g with hσ
  have rcl : ∀ x ∈ Icc (-ρ) ρ, (x : ℂ) ∈ closure (halfDisk ρ) := fun x hx => by
    have h1 : Icc (-ρ) ρ = closure (Ioo (-ρ) ρ) := (closure_Ioo (by linarith : -ρ ≠ ρ)).symm
    rw [h1] at hx
    have h2 : MapsTo (fun t : ℝ => (t : ℂ)) (Ioo (-ρ) ρ) (closure (halfDisk ρ)) := fun t ht =>
      N27_6Fin.mem_clHalf (by simp) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht)
    have h3 := map_mem_closure Complex.continuous_ofReal hx h2
    rwa [closure_closure] at h3
  have hupl : ∀ z ∈ closure (halfDisk ρ), 0 < z.im → Tendsto g (𝓝[halfDisk ρ] z) (𝓝 (g z)) := fun z hz h =>
    (gc z (hup z hz h)).tendsto.mono_left nhdsWithin_le_nhds
  have σu : ∀ z ∈ closure (halfDisk ρ), 0 < z.im → σ z = g z := fun z hz h => extendFrom_eq hz (hupl z hz h)
  have σr : ∀ x ∈ Icc (-ρ) ρ, σ (x : ℝ) = ((m (gR (x / r)) : ℝ) : ℂ) := fun x hx => extendFrom_eq (rcl x hx) (glim x hx)
  have cases : ∀ z ∈ closure (halfDisk ρ), 0 < z.im ∨ ∃ x ∈ Icc (-ρ) ρ, z = (x : ℂ) := fun z hz => by
    rcases (N27_6Fin.clHalf_sub hz).1.eq_or_lt with h | h
    · obtain ⟨h1, h2⟩ := real_of_cl hz h.symm; exact Or.inr ⟨_, h2, h1⟩
    · exact Or.inl h
  have σc : ContinuousOn σ (closure (halfDisk ρ)) := continuousOn_extendFrom subset_rfl fun z hz => by
    rcases cases z hz with h | ⟨x, hx, rfl⟩
    exacts [⟨_, hupl z hz h⟩, ⟨_, glim x hx⟩]
  have σi : ∀ z ∈ closure (halfDisk ρ), 0 ≤ (σ z).im := fun z hz => by
    rcases cases z hz with h | ⟨x, hx, rfl⟩
    · rw [σu z hz h]; exact le_of_lt (gH (hup z hz h))
    · rw [σr x hx, Complex.ofReal_im]
  have hal : ∀ u ∈ H, (ψ ∘ kap r) u ∉ fwdHull (drv a) T := fun u hu => hout _ (kap_maps hr hu)
  have σF : ∀ z ∈ closure (halfDisk ρ), zipMap a T (σ z) = ψ z := fun z hz => by
    rcases cases z hz with h | ⟨x, hx, rfl⟩
    · rw [σu z hz h]; exact zip_fwd E.reg hTl.le (hin z (hup z hz h))
    · obtain ⟨c1, c2⟩ := gR_facts (hdiv x hx)
      rw [σr x hx, zip_bdry E C hT0 hTl hal F (hgR x hx) ⟨by linarith [c1.1], by linarith [c1.2]⟩]
      show ψ (kap r _) = _
      rw [kap_real (by linarith [c1.1]), c2]
      congr 2; field_simp
  have σne : ∀ z ∈ closure (halfDisk ρ), ∀ z' ∈ closure (halfDisk ρ), z ≠ z' → (σ z, σ z') ∈ Tq (zipMap a T) := fun z hz z' hz' h =>
    Or.inr ⟨σi z hz, σi z' hz', by simp only [σF z hz, σF z' hz']; exact fun h1 => h (X.inj (hcl hz) (hcl hz') h1)⟩
  have σeq : EqOn σ g (halfDisk ρ) := fun z hz => σu z (subset_closure hz) hz.1
  -- the argument of the divided differences of `σ`
  set U : ℂ → ℂ → ℝ := fun z z' => T₀ z z' - Λ (σ z, σ z') with hU
  have hUl : PairLift (closure (halfDisk ρ)) σ U := by
    refine ⟨?_, fun z hz z' hz' hne => ⟨?_, ?_⟩⟩
    · refine (hT₀.1.mono fun q hq => ⟨hcl hq.1, hcl hq.2.1, hq.2.2⟩).sub ?_
      exact hΛ.cont.comp ((σc.comp continuousOn_fst fun q hq => hq.1).prodMk (σc.comp continuousOn_snd fun q hq => hq.2.1))
        fun q hq => σne _ hq.1 _ hq.2.1 hq.2.2
    · have h1 := (hT₀.2 z (hcl hz) z' (hcl hz') hne).1
      have h2 := hΛ.arg _ (σne z hz z' hz' hne)
      have h3 : σ z' ≠ σ z := fun h => hne (X.inj (hcl hz) (hcl hz') (by rw [← σF z hz, ← σF z' hz', h]))
      rw [dslope_of_ne _ h3, slope_def_field] at h2
      simp only [σF z hz, σF z' hz'] at h2
      have h4 := N78_Mue.argOf_div h1 h2
      have h5 : ψ z' - ψ z ≠ 0 := sub_ne_zero.2 fun h => hne (X.inj (hcl hz) (hcl hz') h.symm)
      have h6 : σ z' - σ z ≠ 0 := sub_ne_zero.2 h3
      have h7 : z' - z ≠ 0 := sub_ne_zero.2 hne.symm
      convert h4 using 1
      field_simp
    · show T₀ z z' - Λ (σ z, σ z') = T₀ z' z - Λ (σ z', σ z)
      rw [(hT₀.2 z (hcl hz) z' (hcl hz') hne).2, N79_1RulPstVal.sec_symm hΛ (σne z hz z' hz' hne)]; rfl
  have hUd : ∀ z ∈ halfDisk ρ, Tendsto (U z) (𝓝[≠] z) (𝓝 (b z - Λ (σ z, σ z))) := fun z hz => by
    refine (hb z (hsub hz)).sub ?_
    have h1 : σ z ∈ H := by rw [σeq hz]; exact gH (hsub hz)
    have h2 : ContinuousAt σ z := σc.continuousAt (mem_of_superset ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds hz) subset_closure)
    have h3 : ContinuousAt Λ (σ z, σ z) := (hΛ.cont _ (Or.inl ⟨h1, h1⟩)).continuousAt
      (mem_of_superset ((QuantumZipper.isOpen_H.prod QuantumZipper.isOpen_H).mem_nhds ⟨h1, h1⟩) fun _ => Or.inl)
    exact (ContinuousAt.comp (g := Λ) (f := fun z' => (σ z, σ z')) h3 (continuousAt_const.prodMk h2)).tendsto.mono_left nhdsWithin_le_nhds
  -- it is 0 on the real line
  have σm : StrictMonoOn (fun x => m (gR (x / r))) (Icc (-ρ) ρ) := fun x hx y hy h =>
    F.mono (hgR x hx) (hgR y hy) (gR_mono (hdiv x hx) (hdiv y hy) (div_lt_div_of_pos_right h hr))
  have hav : ∀ s ≤ T, ∀ z ∈ H, zipMap a T z ≠ a.η s := fun s hs z hz => N65_1Fin.zip_not E.reg hT0 hTl.le hz hs
  have P := pth_of E.reg ht'
  have hle' : ∀ x ∈ Icc (-ρ) ρ, θ x ≤ T := fun x hx => hle x (abs_le.2 hx)
  have atx : ∀ x ∈ Icc (-ρ) ρ, zipMap a T ((m (gR (x / r)) : ℝ) : ℂ) = a.η (θ x) := fun x hx => by
    rw [← σr x hx, σF _ (rcl x hx)]; exact X.time.val x (hIcc x hx)
  have hU0 : ∀ x ∈ Icc (-ρ) ρ, ∀ y ∈ Icc (-ρ) ρ, x < y → U (x : ℝ) (y : ℝ) = 0 := fun x hx y hy hxy => by
    have h0 := σm hx hy hxy
    have hneq : (x : ℂ) ≠ y := fun h => hxy.ne (by exact_mod_cast h)
    have hm := X.mono
    show T₀ x y - Λ (σ x, σ y) = 0
    cases e
    · have h1 : θ x < θ y := hm (hIcc x hx) (hIcc y hy) hxy
      have h2 := hfit x (hIcc x hx) y (hIcc y hy) h1
      have h3 := tip_turn P hN (fun z hz => (zip_plate E.reg hT0 hTl.le).up hz) hav hTt hS hΛ h1 (hle' y hy) (atx x hx) (atx y hy)
      have h4 : (((m (gR (y / r)) : ℝ) : ℂ) - ((m (gR (x / r)) : ℝ) : ℂ)).arg = 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (sub_nonneg.2 h0.le)
      rw [σr x hx, σr y hy, h3, h4, h2]; simp [Side.select]
    · have h1 : θ y < θ x := hm (hIcc x hx) (hIcc y hy) hxy
      have h2 := hfit y (hIcc y hy) x (hIcc x hx) h1
      have h3 := tip_turn P hN (fun z hz => (zip_plate E.reg hT0 hTl.le).up hz) hav hTt hS hΛ h1 (hle' x hx) (atx y hy) (atx x hx)
      have h4 : (((m (gR (x / r)) : ℝ) : ℂ) - ((m (gR (y / r)) : ℝ) : ℂ)).arg = π := by
        rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_neg (sub_neg.2 h0)
      rw [(hT₀.2 _ (hcl (rcl x hx)) _ (hcl (rcl y hy)) hneq).2, N79_1RulPstVal.sec_symm hΛ (σne _ (rcl x hx) _ (rcl y hy) hneq)]
      show T₀ y x - Λ (σ y, σ x) = 0
      rw [σr x hx, σr y hy, h3, h4, h2]; simp [Side.select]
  have key : Tendsto (fun z => b z - Λ (σ z, σ z)) (𝓝[H] (0 : ℂ)) (𝓝 0) :=
    turn_zero hρ0 σc ((gd.mono hsub).congr σeq) (fun z hz z' hz' h => gi (hsub hz) (hsub hz') (by rwa [σeq hz, σeq hz'] at h))
      (fun z hz => by rw [σeq hz]; exact gH (hsub hz)) σr σm hUl hUd hU0
  -- the value
  have near : ∀ᶠ z : ℂ in 𝓝[H] (0 : ℂ), z ∈ halfDisk ρ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hρ0)] with z h1 h2 using ⟨h1, h2⟩
  have back : Tendsto (fun z : ℂ => gm (z / r)) (𝓝[H] (0 : ℂ)) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun z : ℂ => z / r) (𝓝[H] (0 : ℂ)) (𝓝 0) := by
        have : Tendsto (fun z : ℂ => z / r) (𝓝 (0 : ℂ)) (𝓝 (0 / r)) := (continuous_id.div_const _).tendsto _
        rw [zero_div] at this; exact this.mono_left nhdsWithin_le_nhds
      rw [Complex.ofReal_zero]; exact gm_tendsto.comp h1
    · filter_upwards [near] with z hz using (kap_inv hr hz.1 (mem_ball_zero_iff.1 hz.2)).1
  have h1 := hval.comp back
  have h2 := (F.arg 0 ⟨by linarith, by linarith⟩).comp back
  have h3 := (h1.add (h2.const_mul (chi k))).sub (key.const_mul (chi k))
  have e1 : e.select (-lam k) (lam k) - 2 * π * chi k * (n : ℝ) + chi k * (2 * π * n) - chi k * 0 = e.select (-lam k) (lam k) := by ring
  rw [e1] at h3
  refine h3.congr' ?_
  filter_upwards [near] with z hz
  have hk := (kap_inv hr hz.1 (mem_ball_zero_iff.1 hz.2)).2
  have h4 : Λ (σ z, σ z) = -(logDerivFwd (drv a) T (ψ z)).im := by
    have h5 : σ z ∈ H := by rw [σeq hz]; exact gH (hsub hz)
    rw [zip_diag E.reg hT0 hTl.le hΛ h5]
    unfold zipArg
    rw [← zip_eq E.reg hTl.le h5, σF z (subset_closure hz)]; rfl
  simp only [Function.comp_apply, Am, hk]
  rw [h4]; ring

end IGBlueprint.Lib.N78_Myh
