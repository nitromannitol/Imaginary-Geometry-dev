import IGBlueprint.Lib.N29_7FinChar
import MoT.SrfBase

/-!
# 13.K, part C: the field in converging charts

`chg_converge`: if conformal maps `ψ n` of `ℍ` into `ℍ` and their inverses converge locally uniformly, then for **every** field `h` the fields
`h ∘ ψ n + Q log |(ψ n)'|` converge on every test function.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Function MeasureTheory IGBlueprint
open SupercriticalConformalCovariance.GM24
open scoped ContDiff Distributions Classical

namespace MoT.S13K

/-- Tests on `U` which vanish off one compact subset of `U` and converge with all derivatives, converge as tests. -/
theorem tendsto_test {U : Window} {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) {G : ℕ → Test U} {G₀ : Test U}
    (hs : ∀ᶠ n in atTop, ∀ x ∉ K, G n x = 0) (hs₀ : ∀ x ∉ K, G₀ x = 0)
    (hc : ∀ k : ℕ, TendstoUniformly (fun n => iteratedFDeriv ℝ k (G n)) (iteratedFDeriv ℝ k G₀) atTop) : Tendsto G atTop (𝓝 G₀) := by
  let K' : TopologicalSpace.Compacts ℂ := ⟨K, hK⟩
  let toK : (g : Test U) → (∀ x ∉ K, g x = 0) → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun g hg => { toFun := g, contDiff' := g.contDiff, zero_on_compl' := fun x hx => hg x hx }
  let G' : ℕ → 𝓓^{⊤}_{K'}(ℂ, ℝ) := fun n => if h : ∀ x ∉ K, G n x = 0 then toK (G n) h else 0
  have hG' : ∀ᶠ n in atTop, ⇑(G' n) = ⇑(G n) := by
    filter_upwards [hs] with n hn
    simp only [G', dite_eq_left hn]
    rfl
  have hT : Tendsto G' atTop (𝓝 (toK G₀ hs₀)) := by
    refine tendsto_supportedIn_of_uniform fun i => ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 (hc i) ε hε, hG'] with n hn hn' x
    rw [hn']
    exact hn x
  have hKU' : (K' : Set ℂ) ⊆ (U : Set ℂ) := hKU
  have h1 := ((TestFunction.continuous_ofSupportedIn hKU').tendsto _).comp hT
  have e₀ : TestFunction.ofSupportedIn hKU' (toK G₀ hs₀) = G₀ := by ext x; rfl
  rw [e₀] at h1
  refine h1.congr' ?_
  filter_upwards [hG'] with n hn
  ext x
  exact congrFun hn x

/-- All derivatives of locally uniformly converging holomorphic maps converge. -/
theorem iteratedDeriv_converge {s : Set ℂ} (hs : IsOpen s) {f : ℕ → ℂ → ℂ} {f₀ : ℂ → ℂ} (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) s)
    (hc : TendstoLocallyUniformlyOn f f₀ atTop s) (k : ℕ) :
    (∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv k (f n)) s) ∧
      TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (f n)) (iteratedDeriv k f₀) atTop s := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using ⟨hf, hc⟩
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    refine ⟨?_, ih.2.deriv ih.1 hs⟩
    filter_upwards [ih.1] with n hn
    exact hn.deriv hs

theorem uconv_of_locally {s : Set ℂ} (hs : IsOpen s) {f : ℕ → ℂ → ℂ} {f₀ : ℂ → ℂ} (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) s)
    (hc : TendstoLocallyUniformlyOn f f₀ atTop s) (k : ℕ) : UConv f f₀ s k ∧ UConv (fun n => deriv (f n)) (deriv f₀) s k := by
  have hf₀ : DifferentiableOn ℂ f₀ s := hc.differentiableOn hf hs
  have hd := hc.deriv hf hs
  have hfd : ∀ᶠ n in atTop, DifferentiableOn ℂ (deriv (f n)) s := by
    filter_upwards [hf] with n hn
    exact hn.deriv hs
  exact ⟨uconv_of_holo hs hf hf₀ k fun K hK hKs =>
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).1 (iteratedDeriv_converge hs hf hc k).2 K hKs hK,
    uconv_of_holo hs hfd (hf₀.deriv hs) k fun K hK hKs =>
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).1 (iteratedDeriv_converge hs hfd hd k).2 K hKs hK⟩

/-- The transported tests `|g_n'|² (φ ∘ g_n)` converge with all derivatives on the open set `s`. -/
theorem uconv_push {s : Set ℂ} (hs : IsOpen s) {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} (hg : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) s)
    (hc : TendstoLocallyUniformlyOn g g₀ atTop s) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    UConv (fun n y => ‖deriv (g n) y‖ ^ 2 * φ (g n y)) (fun y => ‖deriv g₀ y‖ ^ 2 * φ (g₀ y)) s k := by
  have hg₀ : DifferentiableOn ℂ g₀ s := hc.differentiableOn hg hs
  have hreal : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g s → ContDiffOn ℝ ∞ g s := fun hg => (hg.contDiffOn hs).restrict_scalars ℝ
  have hnsq : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  have hJ := uconv_comp hs (by filter_upwards [hg] with n hn; exact hreal (hn.deriv hs)) (hreal (hg₀.deriv hs))
    fun k => (uconv_of_locally hs hg hc k).2
  have hF := uconv_comp hs (by filter_upwards [hg] with n hn; exact hreal hn) (hreal hg₀) fun k => (uconv_of_locally hs hg hc k).1
  refine uconv_bilin (ContinuousLinearMap.mul ℝ ℝ) hs ?_ ?_ ?_ ?_ k (hJ k _ hnsq) (hF k _ hφ)
  · filter_upwards [hg] with n hn
    exact hnsq.comp_contDiffOn (hreal (hn.deriv hs))
  · exact hnsq.comp_contDiffOn (hreal (hg₀.deriv hs))
  · filter_upwards [hg] with n hn
    exact hφ.comp_contDiffOn (hreal hn)
  · exact hφ.comp_contDiffOn (hreal hg₀)

/-- `log |ψ_n'|` converges locally uniformly. -/
theorem corr_converge (γ : ℝ) {ψ : ℕ → ℂ → ℂ} {ψ₀ : ℂ → ℂ} (h : ∀ n, Conf (ψ n) hWin hWin) (h₀ : Conf ψ₀ hWin hWin)
    (hc : TendstoLocallyUniformlyOn ψ ψ₀ atTop (points hWin)) :
    TendstoLocallyUniformlyOn (fun n => corr γ (ψ n)) (corr γ ψ₀) atTop (points hWin) := by
  have hd := hc.deriv (Eventually.of_forall fun n => (h n).diff) hWin.isOpen
  have hcd : ContinuousOn (deriv ψ₀) (points hWin) := (h₀.diff.deriv hWin.isOpen).continuousOn
  have hO : IsOpen (points hWin) := hWin.isOpen
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hO] at hd ⊢
  intro K hK hKc
  have hL : IsCompact (deriv ψ₀ '' K) := hKc.image_of_continuousOn (hcd.mono hK)
  have h0 : deriv ψ₀ '' K ⊆ {0}ᶜ := by rintro _ ⟨z, hz, rfl⟩; exact h₀.deriv_ne (hK hz)
  obtain ⟨δ, hδ, hδ'⟩ := hL.exists_cthickening_subset_open isOpen_compl_singleton h0
  have hu : UniformContinuousOn (fun w : ℂ => Q γ * Real.log ‖w‖) (cthickening δ (deriv ψ₀ '' K)) :=
    hL.cthickening.uniformContinuousOn_of_continuous (continuousOn_const.mul (continuous_norm.continuousOn.log fun w hw => norm_ne_zero_iff.2 (hδ' hw)))
  refine hu.comp_tendstoUniformlyOn_eventually ?_ (fun x hx => self_subset_cthickening _ (mem_image_of_mem _ hx)) (hd K hK hKc)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hd K hK hKc) δ hδ] with n hn x hx
  exact mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx) (by rw [dist_comm]; exact (hn x hx).le)

/-- **The field in converging charts.** -/
theorem chg_converge (γ : ℝ) {ψ : ℕ → ℂ → ℂ} {ψ₀ : ℂ → ℂ} (hψ : ∀ n, Conf (ψ n) hWin hWin) (hψ₀ : Conf ψ₀ hWin hWin)
    (hc : TendstoLocallyUniformlyOn ψ ψ₀ atTop (points hWin)) (hsub : ∀ n, ψ₀ '' points hWin ⊆ ψ n '' points hWin)
    (hi : ∀ K : Set ℂ, IsCompact K → K ⊆ ψ₀ '' points hWin → TendstoUniformlyOn (fun n => invFunOn (ψ n) (points hWin)) (invFunOn ψ₀ (points hWin)) atTop K)
    (h : HField) (φ : HTest) : Tendsto (fun n => chg γ hWin (ψ n) h φ) atTop (𝓝 (chg γ hWin ψ₀ h φ)) := by
  choose P hP _ hPf using fun n => Lib.PlaneTurn.pullAdd_formula_with_testValues (hψ n).diff (hψ n).inj (hψ n).maps
  obtain ⟨P₀, hP₀, -, hPf₀⟩ := Lib.PlaneTurn.pullAdd_formula_with_testValues hψ₀.diff hψ₀.inj hψ₀.maps
  have e : ∀ n, chg γ hWin (ψ n) h φ = h (P n φ) + ∫ z, corr γ (ψ n) z * φ z := fun n => hPf n _ ((hψ n).corr_cont γ) h φ
  have e₀ : chg γ hWin ψ₀ h φ = h (P₀ φ) + ∫ z, corr γ ψ₀ z * φ z := hPf₀ _ (hψ₀.corr_cont γ) h φ
  rw [e₀, funext e]
  have hpair : Tendsto (fun n => ∫ z, corr γ (ψ n) z * φ z) atTop (𝓝 (∫ z, corr γ ψ₀ z * φ z)) := by
    have := Lib.N29_7Fin.pair_tendsto hWin.isOpen (fun n => (hψ n).corr_cont γ) (corr_converge γ hψ hψ₀ hc) (φ := asTest ⊤ φ)
      (by have e : ⇑(asTest ⊤ φ) = ⇑φ := funext fun z => Lib.N4_7.asTest_apply le_top φ z
          rw [e]; exact φ.tsupport_subset)
    simpa only [Lib.N4_7.asTest_apply le_top] using this
  refine Tendsto.add (((map_continuous h).tendsto _).comp ?_) hpair
  -- the supports
  have hφc : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hφU : tsupport φ ⊆ points hWin := φ.tsupport_subset
  have hO : IsOpen (ψ₀ '' points hWin) := SmallGammaGeodesics.CC.isOpen_image_conf hWin.isOpen hψ₀.diff hψ₀.inj
  have hL : IsCompact (ψ₀ '' tsupport φ) := hφc.image_of_continuousOn (hψ₀.diff.continuousOn.mono hφU)
  obtain ⟨δ, hδ, hδ'⟩ := hL.exists_cthickening_subset_open hO (image_mono hφU)
  set K := cthickening (δ / 2) (ψ₀ '' tsupport φ) with hKdef
  set s := thickening δ (ψ₀ '' tsupport φ) with hsdef
  have hKc : IsCompact K := hL.cthickening
  have hKs : K ⊆ s := cthickening_subset_thickening' hδ (by linarith) _
  have hsO : s ⊆ ψ₀ '' points hWin := (thickening_subset_cthickening _ _).trans hδ'
  have hs : IsOpen s := isOpen_thickening
  have inv0 : ∀ {f : ℂ → ℂ}, Conf f hWin hWin → DifferentiableOn ℂ (invFunOn f (points hWin)) (f '' points hWin) := by
    rintro f hf _ ⟨z, hz, rfl⟩
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hWin.isOpen hf.diff hf.inj hz).differentiableAt.differentiableWithinAt
  have hsupp : ∀ᶠ n in atTop, ∀ x ∉ K, P n φ x = 0 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact hWin.isOpen).1 hc _ hφU hφc) (δ / 2) (by linarith)] with n hn x hx
    rw [hP]
    by_cases hx' : x ∈ ψ n '' points hWin
    · rw [indicator_of_mem hx']
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [(hψ n).inj.leftInvOn_invFunOn hz]
      have : z ∉ tsupport φ := fun hz' => hx (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hz') (by rw [dist_comm]; exact (hn z hz').le))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · exact indicator_of_notMem hx' _
  have hsupp₀ : ∀ x ∉ K, P₀ φ x = 0 := by
    intro x hx
    rw [hP₀]
    by_cases hx' : x ∈ ψ₀ '' points hWin
    · rw [indicator_of_mem hx']
      obtain ⟨z, hz, rfl⟩ := hx'
      rw [hψ₀.inj.leftInvOn_invFunOn hz]
      have : z ∉ tsupport φ := fun hz' => hx (self_subset_cthickening _ (mem_image_of_mem _ hz'))
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    · exact indicator_of_notMem hx' _
  have hgd : ∀ᶠ n in atTop, DifferentiableOn ℂ (invFunOn (ψ n) (points hWin)) s := Eventually.of_forall fun n => (inv0 (hψ n)).mono (hsO.trans (hsub n))
  have hgc : TendstoLocallyUniformlyOn (fun n => invFunOn (ψ n) (points hWin)) (invFunOn ψ₀ (points hWin)) atTop s :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hs).2 fun L hLs hLc => hi L hLc (hLs.trans hsO)
  have hu : ∀ k, UConv (fun n => ⇑(P n φ)) (⇑(P₀ φ)) s k := fun k =>
    uconv_congr hs (uconv_push hs hgd hgc φ.contDiff k)
      (Eventually.of_forall fun n y hy => by simp only [hP]; rw [indicator_of_mem (hsub n (hsO hy))])
      fun y hy => by rw [hP₀, indicator_of_mem (hsO hy)]
  have hz : ∀ {g : ℂ → ℝ}, (∀ x ∉ K, g x = 0) → ∀ k : ℕ, ∀ x ∉ K, iteratedFDeriv ℝ k g x = 0 := by
    intro g hg k x hx
    have he : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := Filter.eventuallyEq_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hg y hy
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    rfl
  refine tendsto_test hKc (hKs.trans (hsO.trans hψ₀.maps.image_subset)) hsupp hsupp₀ fun k => ?_
  have hk := hu k K hKc hKs
  rw [Metric.tendstoUniformly_iff]
  rw [Metric.tendstoUniformlyOn_iff] at hk
  intro ε hε
  filter_upwards [hk ε hε, hsupp] with n hn hn' x
  by_cases hx : x ∈ K
  · exact hn x hx
  · rw [hz hsupp₀ k x hx, hz hn' k x hx, dist_self]
    exact hε

end MoT.S13K
