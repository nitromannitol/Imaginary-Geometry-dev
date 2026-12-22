import IGBlueprint.Lib.N30_1ArcSphereChart
import InteractingSLE.Foundations.Complex.RiemannMap

/-!
# A symmetric disk chart around a simple arc

For a compact connected symmetric piece of an open simple arc, lying in an
open set, there is a conjugation-symmetric conformal chart of the unit disk
onto a neighbourhood of the piece inside the open set.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N27_5

/-- Every point off `S` lies on an unbounded preconnected set off `S`. -/
def Escapes (S : Set ℂ) : Prop :=
  ∀ a ∉ S, ∃ R : Set ℂ, a ∈ R ∧ R ⊆ Sᶜ ∧ IsPreconnected R ∧ ¬ Bornology.IsBounded R

theorem escapes_homeo_image (F : ℂ ≃ₜ ℂ) {E : Set ℂ} (hEo : IsOpen E)
    (hEc : Convex ℝ E) (hne : E.Nonempty) : Escapes (F '' E) := by
  intro a ha
  have ha' : F.symm a ∉ E := fun h => ha ⟨_, h, F.apply_symm_apply a⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hEc hEo ha'
  obtain ⟨e, he⟩ := hne
  set v := F.symm a - e with hv
  have hfv : 0 < f v := by
    rw [hv, map_sub]
    exact sub_pos.2 (hf e he)
  have hv0 : v ≠ 0 := fun h => by rw [h, map_zero] at hfv; exact lt_irrefl _ hfv
  set R := (fun t : ℝ => F.symm a + t • v) '' Ici 0 with hR
  have hRp : IsPreconnected R :=
    isPreconnected_Ici.image _ (by fun_prop : Continuous _).continuousOn
  have hRE : ∀ x ∈ R, x ∉ E := by
    rintro _ ⟨t, ht, rfl⟩ hx
    have h := hf _ hx
    rw [map_add, map_smul, smul_eq_mul] at h
    have : 0 ≤ t * f v := mul_nonneg ht hfv.le
    linarith
  have haR : F.symm a ∈ R := ⟨0, self_mem_Ici, by simp⟩
  refine ⟨F '' R, ⟨_, haR, F.apply_symm_apply a⟩, ?_,
    hRp.image _ F.continuous.continuousOn, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hRE x hx (F.injective hxy ▸ hy)
  · intro hb
    have hc : IsCompact (F.symm '' closure (F '' R)) :=
      hb.isCompact_closure.image F.symm.continuous
    have hRb : Bornology.IsBounded R := hc.isBounded.subset fun x hx =>
      ⟨F x, subset_closure (mem_image_of_mem F hx), F.symm_apply_apply x⟩
    obtain ⟨M, hM⟩ := hRb.exists_norm_le
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv0
    set t := (|M| + ‖F.symm a‖ + 1) / ‖v‖ with ht
    have ht0 : 0 ≤ t := by positivity
    have h1 := hM _ (mem_image_of_mem (fun t : ℝ => F.symm a + t • v) (mem_Ici.2 ht0))
    have h2 : ‖t • v‖ ≤ ‖F.symm a + t • v‖ + ‖F.symm a‖ := by
      have := norm_sub_le (F.symm a + t • v) (F.symm a)
      rwa [add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ht, div_mul_cancel₀ _ hv'.ne'] at h2
    have h3 := le_abs_self M
    linarith

/-- A symmetric simply connected neighbourhood of a symmetric piece of an arc. -/
theorem exists_symm_sc_nbhd {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K)
    (hK0 : (0:ℂ) ∈ K) (hKw : K ⊆ arcInt w) (hKs : ∀ z ∈ K, conj z ∈ K)
    {O : Set ℂ} (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ IsConnected Ω ∧ IsSimplyConnected Ω ∧ K ⊆ Ω ∧ Ω ⊆ O ∧
      Bornology.IsBounded Ω ∧ (∀ z ∈ Ω, conj z ∈ Ω) ∧ Escapes Ω := by
  obtain ⟨F, hF0, hFarc⟩ :=
    IGBlueprint.Lib.N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi (hKw hK0)
  set K' := F.symm '' K with hK'
  have hK'c : IsCompact K' := hK.image F.symm.continuous
  have hK'p : IsPreconnected K' := hKc.image _ F.symm.continuous.continuousOn
  have hK'ne : K'.Nonempty := ⟨_, mem_image_of_mem _ hK0⟩
  have hK'r : ∀ z ∈ K', z = (z.re : ℂ) ∧ z.re ∈ Ioo (-1:ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hKw hx
    rw [← hFarc] at h
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := h
    have : F.symm x = (t:ℂ) := by rw [← he, F.symm_apply_apply]
    rw [this]
    exact ⟨by simp, by simpa using ht⟩
  set S := Complex.re '' K' with hS
  have hSK : K' = Complex.ofReal '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨z.re, mem_image_of_mem _ hz, (hK'r z hz).1.symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [← (hK'r y hy).1]
  have hSc : IsCompact S := hK'c.image continuous_re
  have hSp : IsPreconnected S := hK'p.image _ continuous_re.continuousOn
  have hSIcc : S = Icc (sInf S) (sSup S) :=
    eq_Icc_of_connected_compact ⟨hK'ne.image _, hSp⟩ hSc
  have hK'conv : Convex ℝ K' := by
    rw [hSK, hSIcc]
    exact (convex_Icc _ _).linear_image Complex.ofRealCLM.toLinearMap
  have hK'O : K' ⊆ F ⁻¹' O := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hKO hx
  obtain ⟨δ, hδ, hδO⟩ := hK'c.exists_thickening_subset_open (hO.preimage F.continuous) hK'O
  set E := thickening δ K' with hE
  have hEo : IsOpen E := isOpen_thickening
  have hEc : Convex ℝ E := hK'conv.thickening δ
  have hK'E : K' ⊆ E := self_subset_thickening hδ _
  have hEb : Bornology.IsBounded E := hK'c.isBounded.thickening
  set Ω₀ := F '' E with hΩ₀
  have hΩ₀o : IsOpen Ω₀ := F.isOpenMap _ hEo
  have hΩ₀b : Bornology.IsBounded Ω₀ :=
    (hEb.isCompact_closure.image F.continuous).isBounded.subset (image_mono subset_closure)
  have hesc : Escapes Ω₀ := escapes_homeo_image F hEo hEc (hK'ne.mono hK'E)
  have hKΩ₀ : K ⊆ Ω₀ := fun x hx =>
    ⟨F.symm x, hK'E (mem_image_of_mem _ hx), F.apply_symm_apply x⟩
  set I := Ω₀ ∩ conj ⁻¹' Ω₀ with hI
  have hIo : IsOpen I := hΩ₀o.inter (hΩ₀o.preimage continuous_conj)
  have hKI : K ⊆ I := fun x hx => ⟨hKΩ₀ hx, hKΩ₀ (hKs x hx)⟩
  set Ω := connectedComponentIn I 0 with hΩ
  have hΩo : IsOpen Ω := hIo.connectedComponentIn
  have h0I : (0:ℂ) ∈ I := hKI hK0
  have hΩI : Ω ⊆ I := connectedComponentIn_subset _ _
  have hΩc : IsConnected Ω := isConnected_connectedComponentIn_iff.2 h0I
  have hKΩ : K ⊆ Ω := hKc.subset_connectedComponentIn hK0 hKI
  have hsymm : ∀ z ∈ Ω, conj z ∈ Ω := by
    have h1 : conj '' Ω ⊆ Ω := by
      refine (hΩc.isPreconnected.image _ continuous_conj.continuousOn).subset_connectedComponentIn
        ⟨0, mem_connectedComponentIn h0I, map_zero _⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have h := hΩI hz
      exact ⟨h.2, by simpa [hI] using h.1⟩
    exact fun z hz => h1 (mem_image_of_mem _ hz)
  have hconjesc : Escapes (conj ⁻¹' Ω₀) := by
    intro a ha
    obtain ⟨R, haR, hRc, hRp, hRb⟩ := hesc (conj a) ha
    refine ⟨conj '' R, ⟨_, haR, Complex.conj_conj a⟩, ?_,
      hRp.image _ continuous_conj.continuousOn, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ h
      exact hRc hx (by simpa using h)
    · intro hb
      apply hRb
      obtain ⟨M, hM⟩ := hb.exists_norm_le
      refine isBounded_iff_forall_norm_le.2 ⟨M, fun x hx => ?_⟩
      simpa using hM _ (mem_image_of_mem conj hx)
  have hescI : ∀ b ∉ I, ∃ R : Set ℂ, b ∈ R ∧ R ⊆ Ωᶜ ∧ IsPreconnected R ∧
      ¬ Bornology.IsBounded R := by
    intro b hb
    by_cases h1 : b ∈ Ω₀
    · have h2 : b ∉ conj ⁻¹' Ω₀ := fun h => hb ⟨h1, h⟩
      obtain ⟨R, hbR, hRc, hRp, hRb⟩ := hconjesc b h2
      exact ⟨R, hbR, fun x hx h => hRc hx (hΩI h).2, hRp, hRb⟩
    · obtain ⟨R, hbR, hRc, hRp, hRb⟩ := hesc b h1
      exact ⟨R, hbR, fun x hx h => hRc hx (hΩI h).1, hRp, hRb⟩
  have hescΩ : ∀ a ∉ Ω, ∃ R : Set ℂ, a ∈ R ∧ R ⊆ Ωᶜ ∧ IsPreconnected R ∧
      ¬ Bornology.IsBounded R := by
    intro a ha
    by_cases haI : a ∈ I
    swap
    · exact hescI a haI
    set C := connectedComponentIn I a with hC
    have hCo : IsOpen C := hIo.connectedComponentIn
    have haC : a ∈ C := mem_connectedComponentIn haI
    have hCΩ : Disjoint C Ω := by
      rw [Set.disjoint_left]
      intro x hxC hxΩ
      have h1 : C = connectedComponentIn I x := connectedComponentIn_eq hxC
      have h2 : Ω = connectedComponentIn I x := connectedComponentIn_eq hxΩ
      exact ha (by rw [h2, ← h1]; exact haC)
    have hclC : closure C ⊆ Ωᶜ := by
      have := (hCΩ.symm.closure_right hΩo).symm
      exact fun x hx h => Set.disjoint_left.1 this hx h
    obtain ⟨b, hbcl, hbC⟩ : ∃ b ∈ closure C, b ∉ C := by
      by_contra! h
      have hcl : IsClosed C := closure_subset_iff_isClosed.1 h
      rcases isClopen_iff.1 ⟨hcl, hCo⟩ with h' | h'
      · rw [h'] at haC
        exact haC
      · have hCb : Bornology.IsBounded C :=
          hΩ₀b.subset fun x hx => (connectedComponentIn_subset _ _ hx).1
        rw [h'] at hCb
        exact NormedSpace.unbounded_univ ℝ ℂ hCb
    have hbI : b ∉ I := by
      intro hbI
      have hbo : IsOpen (connectedComponentIn I b) := hIo.connectedComponentIn
      obtain ⟨x, hxb, hxC⟩ := mem_closure_iff.1 hbcl _ hbo (mem_connectedComponentIn hbI)
      have h1 : C = connectedComponentIn I x := connectedComponentIn_eq hxC
      have h2 : connectedComponentIn I b = connectedComponentIn I x :=
        connectedComponentIn_eq hxb
      exact hbC (by rw [h1, ← h2]; exact mem_connectedComponentIn hbI)
    obtain ⟨R, hbR, hRΩ, hRp, hRb⟩ := hescI b hbI
    refine ⟨closure C ∪ R, Or.inl (subset_closure haC), union_subset hclC hRΩ,
      IsPreconnected.union b hbcl hbR isPreconnected_connectedComponentIn.closure hRp,
      fun h => hRb (h.subset subset_union_right)⟩
  have hsc : IsSimplyConnected Ω := by
    refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded hΩo hΩc fun a ha hb => ?_
    obtain ⟨R, haR, hRΩ, hRp, hRb⟩ := hescΩ a ha
    exact hRb (hb.subset (hRp.subset_connectedComponentIn haR hRΩ))
  refine ⟨Ω, hΩo, hΩc, hsc, hKΩ, ?_, hΩ₀b.subset fun x hx => (hΩI hx).1, hsymm, hescΩ⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (hΩI hx).1
  exact hδO hy

/-- The normalized symmetric disk chart of a symmetric simply connected set. -/
theorem exists_symm_chart {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hsc : IsSimplyConnected Ω) (hb : Bornology.IsBounded Ω) (h0 : (0:ℂ) ∈ Ω)
    (hsymm : ∀ z ∈ Ω, conj z ∈ Ω) :
    ∃ ψ φ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ BijOn ψ (ball 0 1) Ω ∧
      ContinuousOn φ Ω ∧ MapsTo φ Ω (ball 0 1) ∧ (∀ z ∈ Ω, ψ (φ z) = z) ∧
      (∀ z ∈ ball (0:ℂ) 1, φ (ψ z) = z) ∧ ψ 0 = 0 ∧
      0 < (deriv ψ 0).re ∧ (deriv ψ 0).im = 0 ∧
      ∀ z ∈ ball (0:ℂ) 1, ψ (conj z) = conj (ψ z) := by
  have hne : Ω ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)
  obtain ⟨φ, hφ, hφ0, hre, him⟩ :=
    InteractingSLE.exists_isConformalBijection_ball hΩo hΩc hsc hne h0
  have hball : ∀ z ∈ ball (0:ℂ) 1, conj z ∈ ball (0:ℂ) 1 := fun z hz => by
    simpa using hz
  have hφ' : IsConformalBijection (conj ∘ φ ∘ conj) Ω (ball 0 1) := by
    refine ⟨fun z hz => ?_, fun z hz => hball _ (hφ.2.mapsTo (hsymm z hz)),
      fun x hx y hy h => ?_, fun y hy => ?_⟩
    · exact (differentiableAt_conj_conj_iff.2
        (hφ.1.differentiableAt (hΩo.mem_nhds (hsymm z hz)))).differentiableWithinAt
    · have h1 : φ (conj x) = φ (conj y) := star_injective h
      exact star_injective (hφ.2.injOn (hsymm x hx) (hsymm y hy) h1)
    · obtain ⟨x, hx, hxy⟩ := hφ.2.surjOn (hball y hy)
      refine ⟨conj x, hsymm x hx, ?_⟩
      simp only [Function.comp_apply, Complex.conj_conj, hxy]
  have hφd : HasDerivAt φ (deriv φ 0) 0 :=
    (hφ.1.differentiableAt (hΩo.mem_nhds h0)).hasDerivAt
  have hd' : deriv (conj ∘ φ ∘ conj) 0 = conj (deriv φ 0) := by
    have h := hφd.conj_conj
    rw [map_zero] at h
    exact h.deriv
  have heq : EqOn (conj ∘ φ ∘ conj) φ Ω := by
    refine InteractingSLE.isConformalBijection_unique_of_deriv_pos hΩo h0 hφ' hφ ?_ hφ0
      ?_ ?_ hre him
    · simp [hφ0]
    · rw [hd']; simpa using hre
    · rw [hd']; simp [him]
  set ψ := Function.invFunOn φ Ω with hψdef
  have hψm : ∀ z ∈ ball (0:ℂ) 1, ψ z ∈ Ω := fun z hz =>
    Function.invFunOn_mem (hφ.2.surjOn hz)
  have hψr : ∀ z ∈ ball (0:ℂ) 1, φ (ψ z) = z := fun z hz =>
    Function.invFunOn_eq (hφ.2.surjOn hz)
  have hψl : ∀ z ∈ Ω, ψ (φ z) = z := fun z hz =>
    hφ.2.injOn (hψm _ (hφ.2.mapsTo hz)) hz (hψr _ (hφ.2.mapsTo hz))
  set e := QuantumZipper.CA.univalentOPH hΩo hφ.1 hφ.2.injOn with he
  have himg : φ '' Ω = ball 0 1 := hφ.2.image_eq
  have hed : DifferentiableOn ℂ e.symm (ball 0 1) := by
    have := QuantumZipper.CA.differentiableOn_univalentOPH_symm hΩo hφ.1 hφ.2.injOn
    rwa [himg] at this
  have hψe : EqOn ψ e.symm (ball 0 1) := by
    intro z hz
    have h := QuantumZipper.CA.univalentOPH_symm_apply_apply hΩo hφ.1 hφ.2.injOn (hψm z hz)
    rw [hψr z hz] at h
    exact h.symm
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := hed.congr hψe
  have hψbij : BijOn ψ (ball 0 1) Ω := by
    refine ⟨hψm, fun x hx y hy h => ?_, fun z hz => ⟨φ z, hφ.2.mapsTo hz, hψl z hz⟩⟩
    rw [← hψr x hx, ← hψr y hy, h]
  have hψ0 : ψ 0 = 0 := by
    have h := hψl 0 h0
    rwa [hφ0] at h
  have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hψd0 : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hψd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have hmul : deriv φ 0 * deriv ψ 0 = 1 := by
    have hφd' : HasDerivAt φ (deriv φ 0) (ψ 0) := by rw [hψ0]; exact hφd
    have h1 : HasDerivAt (φ ∘ ψ) (deriv φ 0 * deriv ψ 0) 0 := hφd'.comp 0 hψd0
    have h2 : φ ∘ ψ =ᶠ[𝓝 0] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h00) fun z hz => hψr z hz
    exact h1.unique ((hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq h2)
  have hdr : deriv φ 0 = ((deriv φ 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hψ' : deriv ψ 0 = (((deriv φ 0).re)⁻¹ : ℝ) := by
    rw [ofReal_inv, ← hdr]
    exact eq_inv_of_mul_eq_one_right hmul
  refine ⟨ψ, φ, hψd, hψbij, hφ.1.continuousOn, hφ.2.mapsTo, hψl, hψr, hψ0, ?_, ?_, ?_⟩
  · rw [hψ', ofReal_re]; exact inv_pos.2 hre
  · rw [hψ', ofReal_im]
  · intro z hz
    have h1 : φ (ψ (conj z)) = conj z := hψr _ (hball z hz)
    have h2 : φ (conj (ψ z)) = conj z := by
      have h := heq (hψm z hz)
      simp only [Function.comp_apply] at h
      have h' := congrArg conj h
      rw [Complex.conj_conj, hψr z hz] at h'
      exact h'
    exact hφ.2.injOn (hψm _ (hball z hz)) (hsymm _ (hψm z hz)) (h1.trans h2.symm)

/-- Real-axis behaviour of a symmetric normalized chart, and its derivative lift. -/
theorem symm_chart_real {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 1))
    (hi : InjOn ψ (ball 0 1)) (h0 : ψ 0 = 0) (hre : 0 < (deriv ψ 0).re)
    (him : (deriv ψ 0).im = 0) (hsymm : ∀ z ∈ ball (0:ℂ) 1, ψ (conj z) = conj (ψ z)) :
    (∀ t ∈ Ioo (-1:ℝ) 1, (ψ t).im = 0 ∧ (deriv ψ t).im = 0 ∧ 0 < (deriv ψ t).re) ∧
    StrictMonoOn (fun t : ℝ => (ψ t).re) (Ioo (-1) 1) ∧
    (∀ z ∈ ball (0:ℂ) 1, 0 < z.im → 0 < (ψ z).im) ∧
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, exp (L z) = deriv ψ z) ∧ ∀ t ∈ Ioo (-1:ℝ) 1, (L t).im = 0 := by
  have hmem : ∀ t ∈ Ioo (-1:ℝ) 1, (t:ℂ) ∈ ball (0:ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ht
  have hnz : ∀ z ∈ ball (0:ℂ) 1, deriv ψ z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hz
  have hreal : ∀ t ∈ Ioo (-1:ℝ) 1, (ψ t).im = 0 := by
    intro t ht
    have h := hsymm t (hmem t ht)
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  have hdreal : ∀ t ∈ Ioo (-1:ℝ) 1, (deriv ψ t).im = 0 := by
    intro t ht
    have h1 : HasDerivAt ψ (deriv ψ t) t :=
      (hd.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
    have h2 := h1.conj_conj
    rw [Complex.conj_ofReal] at h2
    have h3 : conj ∘ ψ ∘ conj =ᶠ[𝓝 (t:ℂ)] ψ := by
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (hmem t ht)) fun z hz => ?_
      simp only [Function.comp_apply, hsymm z hz, Complex.conj_conj]
    exact Complex.conj_eq_iff_im.1 ((h2.congr_of_eventuallyEq h3.symm).unique h1)
  have hdc : ContinuousOn (deriv ψ) (ball 0 1) :=
    ((hd.analyticOnNhd isOpen_ball).deriv).continuousOn
  have hofc : ContinuousOn (fun t : ℝ => deriv ψ t) (Ioo (-1) 1) :=
    hdc.comp continuous_ofReal.continuousOn hmem
  have hpos : ∀ t ∈ Ioo (-1:ℝ) 1, 0 < (deriv ψ t).re := by
    intro t ht
    by_contra! hle
    have h00 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
    have hc : ContinuousOn (fun t : ℝ => (deriv ψ t).re) (Ioo (-1) 1) :=
      continuous_re.comp_continuousOn hofc
    obtain ⟨s, hs, hs0⟩ := isPreconnected_Ioo.intermediate_value ht h00 hc
      (show (0:ℝ) ∈ Icc (deriv ψ t).re (deriv ψ (0:ℝ)).re from
        ⟨hle, by simpa using hre.le⟩)
    exact hnz s (hmem s hs) (Complex.ext (by simpa using hs0) (by simpa using hdreal s hs))
  have hder : ∀ t ∈ Ioo (-1:ℝ) 1,
      HasDerivAt (fun t : ℝ => (ψ t).re) (deriv ψ t).re t := fun t ht =>
    ((hd.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt).real_of_complex
  have hmono : StrictMonoOn (fun t : ℝ => (ψ t).re) (Ioo (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht
    rw [(hder t ht).deriv]
    exact hpos t ht
  refine ⟨fun t ht => ⟨hreal t ht, hdreal t ht, hpos t ht⟩, hmono, ?_, ?_⟩
  · intro z hz hzim
    set S := ball (0:ℂ) 1 ∩ {z | 0 < z.im} with hS
    have hSc : IsPreconnected S :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hne : ∀ x ∈ S, (ψ x).im ≠ 0 := by
      intro x hx h
      have h1 : conj (ψ x) = ψ x := Complex.conj_eq_iff_im.2 h
      have hcx : conj x ∈ ball (0:ℂ) 1 := by simpa using hx.1
      have h2 : ψ (conj x) = ψ x := (hsymm x hx.1).trans h1
      have h3 := Complex.conj_eq_iff_im.1 (hi hcx hx.1 h2)
      exact hx.2.ne' h3
    have hex : ∃ x ∈ S, 0 < (ψ x).im := by
      have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
      have hψ0 : HasDerivAt ψ (deriv ψ 0) ((0:ℝ) * I) := by
        simpa using (hd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h1 : HasDerivAt (fun s : ℝ => (ψ (s * I)).im) (deriv ψ 0).re 0 := by
        have h2 : HasDerivAt (fun s : ℂ => ψ (s * I)) (deriv ψ 0 * I) ((0:ℝ):ℂ) := by
          have := hψ0.comp ((0:ℝ):ℂ) ((hasDerivAt_id (((0:ℝ)):ℂ)).mul_const I)
          rwa [one_mul] at this
        have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h2.comp_ofReal
        simpa [Function.comp_def, Complex.mul_im] using h3
      have h4 := h1.tendsto_slope_zero_right
      have h5 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s⁻¹ • ((ψ (((0 + s : ℝ)) * I)).im -
          (ψ (((0:ℝ)) * I)).im) := h4.eventually (eventually_gt_nhds hre)
      have h6 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 :=
        nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
      obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := (h5.and h6 |>.and self_mem_nhdsWithin).exists
      have hs0' : (0:ℝ) < s := hs0
      refine ⟨s * I, ⟨?_, by simpa using hs0'⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs0']
        exact hs2
      · rw [zero_add, smul_eq_mul] at hs1
        have h0' : (ψ (((0:ℝ)) * I)).im = 0 := by rw [ofReal_zero, zero_mul, h0, zero_im]
        rw [h0', sub_zero] at hs1
        exact (mul_pos_iff_of_pos_left (inv_pos.2 hs0')).1 hs1
    obtain ⟨x, hxS, hx⟩ := hex
    by_contra! hle
    have hc : ContinuousOn (fun z => (ψ z).im) S :=
      continuous_im.comp_continuousOn (hd.continuousOn.mono inter_subset_left)
    obtain ⟨s, hs, hs0⟩ := hSc.intermediate_value (⟨hz, hzim⟩ : z ∈ S) hxS hc
      (show (0:ℝ) ∈ Icc (ψ z).im (ψ x).im from ⟨hle, hx.le⟩)
    exact hne s hs hs0
  · have h00 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
    have hdd : DifferentiableOn ℂ (deriv ψ) (ball 0 1) := hd.deriv isOpen_ball
    obtain ⟨L, hLd, hL⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected
      isOpen_ball (InteractingSLE.isSimplyConnected_ball 0 one_pos) hdd hnz
    set d := (deriv ψ 0).re with hd'
    have hd0 : deriv ψ 0 = (d:ℂ) := Complex.ext (by simp [hd']) (by simp [him])
    set c : ℂ := (Real.log d : ℂ) - L 0 with hc
    have hexpc : exp c = 1 := by
      rw [hc, exp_sub, hL 0 h00, hd0, ← ofReal_exp, Real.exp_log hre, div_self]
      exact_mod_cast hre.ne'
    have hL' : ∀ z ∈ ball (0:ℂ) 1, exp (L z + c) = deriv ψ z := fun z hz => by
      rw [exp_add, hL z hz, hexpc, mul_one]
    refine ⟨fun z => L z + c, hLd.add_const c, hL', ?_⟩
    have hcont : ContinuousOn (fun t : ℝ => (L t + c).im) (Ioo (-1) 1) :=
      continuous_im.comp_continuousOn
        ((hLd.continuousOn.comp continuous_ofReal.continuousOn hmem).add continuousOn_const)
    have hsin : ∀ t ∈ Ioo (-1:ℝ) 1, Real.sin (L t + c).im = 0 := by
      intro t ht
      have h := congrArg Complex.im (hL' t (hmem t ht))
      rw [exp_im, hdreal t ht] at h
      exact (mul_eq_zero.1 h).resolve_left (Real.exp_pos _).ne'
    have hcos : ∀ t ∈ Ioo (-1:ℝ) 1, 0 < Real.cos (L t + c).im := by
      intro t ht
      have h := congrArg Complex.re (hL' t (hmem t ht))
      rw [exp_re] at h
      exact pos_of_mul_pos_right (h ▸ hpos t ht) (Real.exp_pos _).le
    have h00' : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by constructor <;> norm_num
    have h0L : (L ((0:ℝ):ℂ) + c).im = 0 := by
      rw [ofReal_zero, hc, add_sub_cancel, ofReal_im]
    intro t ht
    by_contra hne
    have hbig : ∀ s ∈ Ioo (-1:ℝ) 1, |(L s + c).im| ≠ Real.pi / 2 := by
      intro s hs h
      have h1 : Real.cos (L s + c).im = 0 := by rw [← Real.cos_abs, h, Real.cos_pi_div_two]
      exact (hcos s hs).ne' h1
    have hsmall : |(L t + c).im| < Real.pi / 2 := by
      by_contra! hge
      obtain ⟨s, hs, hsv⟩ := isPreconnected_Ioo.intermediate_value h00' ht hcont.abs
        (show Real.pi / 2 ∈ Icc |(L ((0:ℝ):ℂ) + c).im| |(L t + c).im| from
          ⟨by rw [h0L, abs_zero]; positivity, hge⟩)
      exact hbig s hs hsv
    have hpi := Real.pi_pos
    have h1 := (abs_lt.1 hsmall)
    exact hne ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 (hsin t ht))

end IGBlueprint.Lib.N27_5
