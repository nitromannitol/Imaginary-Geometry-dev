import IGBlueprint.Lib.N34_4LateDefs
import IGBlueprint.Lib.N34_4HullCompare
import IGBlueprint.Lib.N34_4BdryExt

/-! Node 34.4: the cap chart at a late contact, from the geometry chosen at the contact and the
comparison of the hulls. The chart is `C.map⁻¹` after the boundary extension of the late hull,
rescaled about the image of the late contact point. The two arms are read off monotone
real-valued inverses; the exit point is the first time the second line leaves the unit disk. -/

set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4
open IGBlueprint.Lib.SphereRiemann
open Set Filter Topology Metric Complex Function
open QuantumZipper (H Hbar)

/-- A continuous function on the closed half-plane with bounded displacement and no double
points has a continuous inverse on its image. -/
theorem continuousOn_inv44 {h : ℂ → ℂ} {M : ℝ} (hc : ContinuousOn h Hbar)
    (hM : ∀ ζ ∈ Hbar, ‖h ζ - ζ‖ ≤ M) (hinj : InjOn h Hbar) :
    ContinuousOn (invFunOn h Hbar) (h '' Hbar) := by
  rw [Metric.continuousOn_iff]
  rintro _ ⟨ω₀, hω₀, rfl⟩ ε hε
  obtain ⟨ρ, hρ, hn⟩ := near_unique44 (x := ω₀) hc hM (y := h ω₀)
    (fun ω hω he => hinj hω hω₀ he) (half_pos hε)
  refine ⟨ρ, hρ, ?_⟩
  rintro _ ⟨ω, hω, rfl⟩ hd
  rw [hinj.leftInvOn_invFunOn hω, hinj.leftInvOn_invFunOn hω₀, dist_eq_norm]
  rw [dist_eq_norm] at hd
  exact (hn ω hω hd.le).trans_lt (half_lt_self hε)

/-- The inverse of an injective continuous map on a compact set is continuous. -/
theorem continuousOn_invFunOn_compact44 {φ : ℂ → ℂ} {M : Set ℂ} (hM : IsCompact M)
    (hc : ContinuousOn φ M) (hinj : InjOn φ M) : ContinuousOn (invFunOn φ M) (φ '' M) := by
  rw [continuousOn_iff_isClosed]
  intro T hT
  refine ⟨φ '' (M ∩ T), ?_, ?_⟩
  · exact ((hM.inter_right hT).image_of_continuousOn (hc.mono inter_subset_left)).isClosed
  · ext z
    constructor
    · rintro ⟨hzT, m, hm, rfl⟩
      have h1 : invFunOn φ M (φ m) = m := hinj.leftInvOn_invFunOn hm
      rw [mem_preimage, h1] at hzT
      exact ⟨⟨m, ⟨hm, hzT⟩, rfl⟩, m, hm, rfl⟩
    · rintro ⟨⟨m, hm, rfl⟩, hz⟩
      refine ⟨?_, hz⟩
      have h1 : invFunOn φ M (φ m) = m := hinj.leftInvOn_invFunOn hm.1
      rw [mem_preimage, h1]
      exact hm.2

/-- The inverse of an injective holomorphic map is holomorphic at the images of the interior
points of a set on which it is taken. -/
theorem differentiableAt_invFunOn44 {φ : ℂ → ℂ} {V M : Set ℂ} (hV : IsOpen V)
    (hφ : DifferentiableOn ℂ φ V) (hi : InjOn φ V) (hMV : M ⊆ V) {z : ℂ} (hz : z ∈ interior M) :
    DifferentiableAt ℂ (invFunOn φ M) (φ z) := by
  have hzV : z ∈ V := hMV (interior_subset hz)
  have han : AnalyticAt ℂ φ z := hφ.analyticAt (hV.mem_nhds hzV)
  have hs : HasStrictDerivAt φ (deriv φ z) z := han.hasStrictDerivAt
  have hne : deriv φ z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hV hφ hi hzV
  set loc := hs.localInverse φ (deriv φ z) z hne with hloc
  have h1 : ∀ᶠ y in 𝓝 (φ z), φ (loc y) = y :=
    (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have h2 : Tendsto loc (𝓝 (φ z)) (𝓝 z) :=
    (hs.hasStrictFDerivAt_equiv hne).localInverse_tendsto
  have h3 : invFunOn φ M =ᶠ[𝓝 (φ z)] loc := by
    filter_upwards [h1, h2.eventually (isOpen_interior.mem_nhds hz)] with y hy hm
    have hex : ∃ a ∈ M, φ a = y := ⟨_, interior_subset hm, hy⟩
    exact hi (hMV (invFunOn_mem hex)) (hMV (interior_subset hm)) ((invFunOn_eq hex).trans hy.symm)
  exact (hs.to_localInverse hne).hasDerivAt.differentiableAt.congr_of_eventuallyEq h3

/-- One arm read along the real line: `z` is injective and continuous between the base point
`b0` and the far point `b1`, and the far value is more than `4 q` away on the side `σ`. -/
theorem arm44 {z : ℝ → ℝ} {b0 b1 : ℝ} (hc : ContinuousOn z (uIcc b0 b1))
    (hi : InjOn z (uIcc b0 b1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ} (hq : 0 < q)
    (hfar : 4 * q < σ * (z b1 - z b0)) :
    (∀ τ : ℝ, 0 < σ * τ → |τ| ≤ 4 → ∃ r ∈ uIcc b0 b1, r ≠ b0 ∧ z r = z b0 + q * τ) ∧
    (∀ r ∈ uIcc b0 b1, r ≠ b0 → 0 < σ * (z r - z b0)) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set F : ℝ → ℝ := fun r => σ * (z r - z b0) with hF
  have hFc : ContinuousOn F (uIcc b0 b1) := continuousOn_const.mul (hc.sub continuousOn_const)
  have hF0 : F b0 = 0 := by simp [hF]
  have hF1 : 4 * q < F b1 := hfar
  have hzero : ∀ c ∈ uIcc b0 b1, F c = 0 → c = b0 := by
    intro c hcm h0
    have h1 : z c - z b0 = 0 := (mul_eq_zero.1 h0).resolve_left hσ0
    exact hi hcm left_mem_uIcc (by linarith)
  have hpos : ∀ r ∈ uIcc b0 b1, r ≠ b0 → 0 < F r := by
    intro r hr hrb
    rcases lt_trichotomy (F r) 0 with h | h | h
    · have hsub : uIcc r b1 ⊆ uIcc b0 b1 := uIcc_subset_uIcc hr right_mem_uIcc
      have h0 : (0 : ℝ) ∈ uIcc (F r) (F b1) := by
        rw [mem_uIcc]
        exact Or.inl ⟨h.le, by linarith⟩
      obtain ⟨c, hcm, hc0⟩ := intermediate_value_uIcc (hFc.mono hsub) h0
      have hcb : c = b0 := hzero c (hsub hcm) hc0
      rw [hcb] at hcm
      refine absurd ?_ hrb
      rw [mem_uIcc] at hr hcm
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcm with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        linarith
    · exact absurd (hzero r hr h) hrb
    · exact h
  refine ⟨fun τ hτ hτ4 => ?_, hpos⟩
  have habs : σ * τ = |τ| := by
    have h1 : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    rw [← abs_of_pos hτ, abs_mul, h1, one_mul]
  have h0 : q * (σ * τ) ∈ uIcc (F b0) (F b1) := by
    rw [mem_uIcc, hF0]
    refine Or.inl ⟨(mul_pos hq hτ).le, ?_⟩
    rw [habs]
    have := mul_le_mul_of_nonneg_left hτ4 hq.le
    linarith
  obtain ⟨r, hr, hr0⟩ := intermediate_value_uIcc hFc h0
  refine ⟨r, hr, fun h => ?_, ?_⟩
  · rw [h, hF0] at hr0
    exact (mul_pos hq hτ).ne hr0
  · have h1 : σ * (z r - z b0) = σ * (q * τ) := by
      have h2 : σ * (z r - z b0) = q * (σ * τ) := hr0
      rw [h2]; ring
    have h3 := mul_left_cancel₀ hσ0 h1
    linarith

theorem tube_ball44 {c : Code44} {P : Set ℂ} {z : ℂ} (hz : z ∈ tube44 c P) :
    z + (c.n : ℂ) * I ∈ c.D.1.ball := by
  have h1 : z + (c.n : ℂ) * I ∈ interior (rotCompactBase c.D.1 (pythUnit c.u)) := hz.2
  have h2 := interior_mono (show rotCompactBase c.D.1 (pythUnit c.u) ⊆
    closedBall c.D.1.center c.D.1.rad from diff_subset) h1
  rwa [interior_closedBall _ (ne_of_gt c.D.2.1)] at h2

theorem isOpen_tube44 (c : Code44) (P : Set ℂ) : IsOpen (tube44 c P) :=
  isOpen_interior.inter (isOpen_interior.preimage (continuous_id.add continuous_const))

theorem pole_notMem_ball44 (c : Code44) : rotPole c.D.1 (pythUnit c.u) ∉ c.D.1.ball := by
  intro h
  have hr : ((c.D.1.rad : ℚ) : ℂ) = (((c.D.1.rad : ℚ) : ℝ) : ℂ) := by norm_cast
  rw [SepDisk.ball, Metric.mem_ball, dist_eq_norm, rotPole, add_sub_cancel_left, norm_mul,
    norm_pythUnit, mul_one, hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c.D.2.1] at h
  exact lt_irrefl _ h

theorem back_tip44 {c : Code44} {z : ℂ} (hz : z + (c.n : ℂ) * I ∈ c.D.1.ball) :
    back44 c (tipH44 c z) = z := by
  have hne : z + (c.n : ℂ) * I ≠ rotPole c.D.1 (pythUnit c.u) := by
    intro h
    rw [h] at hz
    exact pole_notMem_ball44 c hz
  rw [back44, tipH44, rotMobiusHToDisk_rotMobiusDiskToH c.D.2 (norm_pythUnit c.u) hne]
  ring

theorem tip_back44 {c : Code44} {ζ : ℂ} (hζ : ζ ∈ H) : tipH44 c (back44 c ζ) = ζ := by
  have hne : ζ ≠ -Complex.I := fun h => by
    have h1 : (0 : ℝ) < ζ.im := hζ
    rw [h] at h1
    norm_num at h1
  rw [back44, tipH44, sub_add_cancel,
    rotMobiusDiskToH_rotMobiusHToDisk c.D.2 (norm_pythUnit c.u) hne]

theorem differentiableOn_back44 (c : Code44) : DifferentiableOn ℂ (back44 c) H :=
  (rotMobiusHToDisk_conformal c).1.sub_const _

theorem continuousOn_tip44 (c : Code44) (P : Set ℂ) : ContinuousOn (tipH44 c) (tube44 c P) := by
  have h1 := pole_notMem_ball44 c
  exact (continuousOn_rotMobiusDiskToH c.D.2 (norm_pythUnit c.u) h1).comp
    (continuous_id.add continuous_const).continuousOn fun z hz => tube_ball44 hz

/-- A line point of the clipped obstacle, read in the half-plane, lies in its filling. -/
theorem mem_fill44 {c : Code44} {C : GateChart} {M P : Set ℂ} {a b : Passage} {u τ : ℝ} {p : ℂ}
    (hp : p ∈ M) (harm : p ∈ a.pos '' Icc 0 u ∪ b.pos '' Icc 0 τ) (ht : C.map p ∈ tube44 c P) :
    tipH44 c (C.map p) ∈ InteractingSLE.fillH (obs44 c C M P a b u τ) := by
  have h1 : tipH44 c (C.map p) ∈ H :=
    rotMobiusDiskToH_im_pos c.D.2 (norm_pythUnit c.u) (tube_ball44 ht)
  have h2 : tipH44 c (C.map p) ∈ obs44 c C M P a b u τ :=
    ⟨C.map p + (c.n : ℂ) * I,
      ⟨⟨C.map p, ⟨⟨p, ⟨hp, harm⟩, rfl⟩, interior_subset ht.1⟩, rfl⟩, interior_subset ht.2⟩, rfl⟩
  exact ⟨h1, Or.inl (subset_closure h2)⟩

theorem cap_of_geom44 (hcmp : HullCompare44) {k d : ℝ} {e : Side} {a b : Passage}
    (hS : Site44 k e a b d) (C : GateChart) (O : Window) (hC : C.good O) {s t : ℝ}
    (hq : (s,t) ∈ a.gateContacts b) (hs : a.pos s ∈ points C.cap) {u v r : ℝ} (hu : s < u)
    (hv : t < v) (hau : a.gateArc u) (hbv : b.gateArc v) (hr : 0 < r) {g : LateData44}
    (hg : LateGeom44 C e a b s t u v r g) :
    ∃ δ > (0 : ℝ), ∀ s₀ t₁ : ℝ, (s₀, t₁) ∈ a.gateContacts b → t₁ ∈ Ioc (t - δ) t → s₀ ≤ s →
      Isolated44 a b u t₁ → ∃ f : ℂ → ℂ, Cap44 C e a b s t u v r s₀ t₁ f := by
  obtain ⟨hsa, htb, hst⟩ := hq
  have hs0 : 0 < s := hsa.1
  have ht0 : 0 < t := htb.1
  have hu1 : u < 1 := hau.2.1
  have hv1 : v < 1 := hbv.2.1
  set c := g.c with hcdef
  set Φ : ℂ → ℂ := fun p => tipH44 c (C.map p) with hΦ
  set y := Φ (a.pos s) with hydef
  set x := g.x with hxdef
  set q := g.q with hqdef
  have hq0 : 0 < q := by
    show (0 : ℝ) < ((g.c.q.1 : ℚ) : ℝ)
    exact_mod_cast g.c.q.2
  have hsm := hg.sm_mem
  have hxa := hg.xa_mem
  have hxb := hg.xb_mem
  have hw := hg.w_mem
  -- the cap chart
  have hVo : IsOpen (points C.cap) := C.cap.isOpen
  have hCd : DifferentiableOn ℂ C.map (points C.cap) := hC.2.2.1
  have hCi : InjOn C.map (points C.cap) := hC.2.2.2.1
  have hMc : IsCompact g.M := by
    obtain ⟨p, q', r', _, h⟩ := hg.boxM
    rw [h]; exact isCompact_closedBall _ _
  have hMi : InjOn C.map g.M := hCi.mono hg.Mcap
  set Ci := invFunOn C.map g.M with hCidef
  have hCiC : ∀ p ∈ g.M, Ci (C.map p) = p := fun p hp => hMi.leftInvOn_invFunOn hp
  have htubeM : ∀ z ∈ tube44 c g.P, Ci z ∈ interior g.M ∧ C.map (Ci z) = z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hg.PM (interior_subset hz.1)
    rw [hCiC p (interior_subset hp)]
    exact ⟨hp, rfl⟩
  have hCic : ContinuousOn Ci (tube44 c g.P) :=
    (continuousOn_invFunOn_compact44 hMc (hCd.continuousOn.mono hg.Mcap) hMi).mono fun z hz => by
      obtain ⟨p, hp, rfl⟩ := hg.PM (interior_subset hz.1)
      exact ⟨p, interior_subset hp, rfl⟩
  have hCid : ∀ z ∈ tube44 c g.P, DifferentiableAt ℂ Ci z := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := hg.PM (interior_subset hz.1)
    exact differentiableAt_invFunOn44 hVo hCd hCi hg.Mcap hp
  -- the two arms
  have haI : ∀ r ∈ Icc g.sm g.xa, r ∈ Ico (0 : ℝ) 1 := fun r hr =>
    ⟨hsm.1.le.trans hr.1, hr.2.trans_lt (hxa.2.trans hu1)⟩
  have hbI : ∀ r ∈ Icc g.xb g.w, r ∈ Ico (0 : ℝ) 1 := fun r hr =>
    ⟨hxb.1.le.trans hr.1, hr.2.trans_lt (hw.2.trans hv1)⟩
  have haM : ∀ r ∈ Icc g.sm g.xa, a.pos r ∈ g.M := fun r hr =>
    interior_subset (hg.aM ⟨r, hr, rfl⟩)
  have hbM : ∀ r ∈ Icc g.xb g.w, b.pos r ∈ g.M := fun r hr =>
    interior_subset (hg.bM ⟨r, hr, rfl⟩)
  have haT : ∀ r ∈ Icc g.sm g.xa, C.map (a.pos r) ∈ tube44 c g.P := fun r hr =>
    hg.aP ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  have hbT : ∀ r ∈ Icc g.xb g.w, C.map (b.pos r) ∈ tube44 c g.P := fun r hr =>
    hg.bP ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  have hΦa : ContinuousOn (fun r => Φ (a.pos r)) (Icc g.sm g.xa) := by
    have h1 : ContinuousOn (fun r => C.map (a.pos r)) (Icc g.sm g.xa) :=
      hCd.continuousOn.comp (hS.conta.mono haI) fun r hr => hg.Mcap (haM r hr)
    exact (continuousOn_tip44 c g.P).comp h1 haT
  have hΦb : ContinuousOn (fun r => Φ (b.pos r)) (Icc g.xb g.w) := by
    have h1 : ContinuousOn (fun r => C.map (b.pos r)) (Icc g.xb g.w) :=
      hCd.continuousOn.comp (hS.contb.mono hbI) fun r hr => hg.Mcap (hbM r hr)
    exact (continuousOn_tip44 c g.P).comp h1 hbT
  have hsI : s ∈ Icc g.sm g.xa := ⟨hsm.2.le, hxa.1.le⟩
  have htI : t ∈ Icc g.xb g.w := ⟨hxb.2.le, hw.1.le⟩
  have hy : y ∈ H := hg.tip
  have hbt : Φ (b.pos t) = y := by rw [hydef, hst]
  -- the set of good values and a margin for the chart
  set N : Set ℂ := H ∩ back44 c ⁻¹' tube44 c g.P with hN
  have hNo : IsOpen N := (differentiableOn_back44 c).continuousOn.isOpen_inter_preimage
    QuantumZipper.isOpen_H (isOpen_tube44 _ _)
  have hback : ∀ p, C.map p ∈ tube44 c g.P → back44 c (Φ p) = C.map p := fun p hp =>
    back_tip44 (tube_ball44 hp)
  have hΦH : ∀ p, C.map p ∈ tube44 c g.P → Φ p ∈ H := fun p hp =>
    rotMobiusDiskToH_im_pos c.D.2 (norm_pythUnit c.u) (tube_ball44 hp)
  have hyN : y ∈ N := ⟨hy, by
    show back44 c (Φ (a.pos s)) ∈ tube44 c g.P
    rw [hback _ (haT s hsI)]; exact haT s hsI⟩
  obtain ⟨εy, hεy, hεyN⟩ := Metric.isOpen_iff.1 hNo y hyN
  have hHcl : closure (halfDisk 4) ⊆ Hbar := by
    rw [← closure_H_eq44]; exact closure_mono inter_subset_left
  set S : Set ℂ := (fun z => (x : ℂ) + (q : ℂ) * z) '' closure (halfDisk 4) with hSdef
  have hSc : IsCompact S := by
    refine (Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_).image
      (continuous_const.add (continuous_const.mul continuous_id))
    exact (isBounded_ball.subset inter_subset_right).closure
  obtain ⟨U, hUo, hU⟩ := continuousOn_iff'.1 hg.ext.cont N hNo
  have hSU : S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : (x : ℂ) + (q : ℂ) * z ∈ Hbar := by
      have h2 : 0 ≤ z.im := hHcl hz
      show 0 ≤ ((x : ℂ) + (q : ℂ) * z).im
      simpa using mul_nonneg hq0.le h2
    have h3 : (x : ℂ) + (q : ℂ) * z ∈ g.h ⁻¹' N ∩ Hbar := ⟨hg.chart z hz, h1⟩
    rw [hU] at h3
    exact h3.1
  obtain ⟨η, hη, hηU⟩ := hSc.exists_cthickening_subset_open hUo hSU
  set ε := min (q / 4) (min (η / 3) (εy / 2)) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεq : ε ≤ q / 4 := min_le_left _ _
  have hεη : ε ≤ η / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hεy' : ε ≤ εy / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ, hcmp'⟩ := hcmp _ g.h y x hg.obs hg.ext hg.inj hy hg.hx ε hε
  -- the choice of `δ`
  obtain ⟨δ₁, hδ₁, hlate⟩ := hg.late
  obtain ⟨δ₂, hδ₂, hnear⟩ := hg.near ρ hρ
  obtain ⟨δ₃, hδ₃, hb3⟩ := Metric.continuousOn_iff.1 hΦb t htI ρ hρ
  obtain ⟨ηa, hηa, ha3⟩ := Metric.continuousOn_iff.1 hΦa s hsI ρ hρ
  set η' := min ηa (s - g.sm) with hη'
  have hη'0 : 0 < η' := lt_min hηa (by linarith [hsm.2])
  have hη's : g.sm ≤ s - η' := by
    have : η' ≤ s - g.sm := min_le_right _ _
    linarith
  obtain ⟨δ₄, hδ₄, hs4⟩ : ∃ δ > (0 : ℝ), ∀ s₀ t₁ : ℝ, 0 ≤ s₀ → s₀ ≤ s → t₁ ∈ Ico (0 : ℝ) 1 →
      dist t₁ t < δ → a.pos s₀ = b.pos t₁ → s - η' < s₀ := by
    have hsub : Icc 0 (s - η') ⊆ Ico (0 : ℝ) 1 := fun r hr =>
      ⟨hr.1, by have h1 := hr.2; have h2 := hsa.2.1; linarith⟩
    have hK : IsClosed (a.pos '' Icc 0 (s - η')) :=
      (isCompact_Icc.image_of_continuousOn (hS.conta.mono hsub)).isClosed
    have hns : a.pos s ∉ a.pos '' Icc 0 (s - η') := by
      rintro ⟨r, hr, he⟩
      have := hS.inja (hsub hr) ⟨hs0.le, hsa.2.1⟩ he
      linarith [hr.2]
    obtain ⟨μ, hμ, hμK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hns
    obtain ⟨δ, hδ, hbδ⟩ := Metric.continuousOn_iff.1 hS.contb t ⟨ht0.le, htb.2.1⟩ μ hμ
    refine ⟨δ, hδ, fun s₀ t₁ h0 _ ht₁ hd he => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    refine hμK (show a.pos s₀ ∈ ball (a.pos s) μ from ?_) ⟨s₀, ⟨h0, hcon⟩, rfl⟩
    rw [mem_ball, he, hst]
    exact hbδ t₁ ht₁ hd
  refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ (t - g.xb)))),
    lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ (by linarith [hxb.2])))),
    fun s₀ t₁ hq₁ ht₁ hs₀ hiso => ?_⟩
  set δ := min δ₁ (min δ₂ (min δ₃ (min δ₄ (t - g.xb)))) with hδdef
  have hd1 : δ ≤ δ₁ := min_le_left _ _
  have hd2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd4 : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hd5 : δ ≤ t - g.xb := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hq₁' := hq₁
  obtain ⟨hsa₀, htb₁, hst₁⟩ := hq₁
  dsimp only at hsa₀ htb₁ hst₁
  have hs₀0 : 0 < s₀ := hsa₀.1
  have ht₁t : t₁ ≤ t := ht₁.2
  have hxbt₁ : g.xb < t₁ := by linarith [ht₁.1]
  have hdt : ∀ r ∈ Icc t₁ t, dist r t < δ := by
    intro r hr
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
    linarith [hr.1, ht₁.1]
  have hsη : s - η' < s₀ := hs4 s₀ t₁ hs₀0.le hs₀ ⟨htb₁.1.le, htb₁.2.1⟩
    ((hdt t₁ ⟨le_rfl, ht₁t⟩).trans_le hd4) hst₁
  have hsms₀ : g.sm < s₀ := by linarith
  have hs₀I : s₀ ∈ Icc g.sm g.xa := ⟨hsms₀.le, hs₀.trans hxa.1.le⟩
  have ht₁I : t₁ ∈ Icc g.xb g.w := ⟨hxbt₁.le, ht₁t.trans hw.1.le⟩
  -- the late hull and its boundary extension
  have hlate' := hlate s₀ t₁ hq₁' ⟨by linarith [ht₁.1], ht₁t⟩ hs₀ hiso
  obtain ⟨hB₁, hlate''⟩ := hlate'
  set B₁ := obs44 c C g.M g.P a b u t₁ with hB₁def
  obtain ⟨h₁, hh₁⟩ : ∃ h₁, Ext44 B₁ h₁ := by
    obtain ⟨A, hA, hAc, hAl, hAim, ⟨p, hpA, hp⟩, hfill⟩ := hB₁.2.2
    obtain ⟨h₁, h1, h2, h3, h4, h5, h6, h7⟩ := exists_bdry_ext hB₁.hull hA hAc hAl hAim hpA hp
      hfill (ConformalImage.isMapOut_mapOut hB₁.hull)
    exact ⟨h₁, ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
  obtain ⟨hinj₁, himg⟩ := hlate'' h₁ hh₁
  have hsub : B₁ ⊆ obs44 c C g.M g.P a b u t := by
    refine image_mono (inter_subset_inter_left _ (image_mono (inter_subset_inter_left _
      (image_mono (inter_subset_inter_right _ (union_subset_union_right _
        (image_mono (Icc_subset_Icc_right ht₁t))))))))
  have hcov := hnear s₀ t₁ hq₁' ⟨by linarith [ht₁.1], ht₁t⟩ hs₀ hiso
  obtain ⟨cmp1, cmp2, cmp3⟩ := hcmp' B₁ h₁ hB₁ hh₁ hinj₁ hsub hcov
  obtain ⟨M₁, hM₁⟩ := hh₁.disp hB₁
  set ζ : ℂ → ℂ := invFunOn h₁ Hbar with hζdef
  have hζi : ∀ ω ∈ Hbar, ζ (h₁ ω) = ω := fun ω hω => hinj₁.leftInvOn_invFunOn hω
  have hζ : ∀ w ∈ h₁ '' Hbar, ζ w ∈ Hbar ∧ h₁ (ζ w) = w := fun w hw =>
    ⟨invFunOn_mem hw, invFunOn_eq hw⟩
  have hζc : ContinuousOn ζ (h₁ '' Hbar) := continuousOn_inv44 hh₁.cont hM₁ hinj₁
  have hia : ∀ r ∈ Icc s₀ g.xa, Φ (a.pos r) ∈ h₁ '' Hbar := fun r hr =>
    himg ⟨a.pos r, Or.inl ⟨r, hr, rfl⟩, rfl⟩
  have hib : ∀ r ∈ Icc g.xb g.w, Φ (b.pos r) ∈ h₁ '' Hbar := fun r hr =>
    himg ⟨b.pos r, Or.inr ⟨r, hr, rfl⟩, rfl⟩
  have haI' : Icc s₀ g.xa ⊆ Icc g.sm g.xa := Icc_subset_Icc_left hsms₀.le
  -- boundary points over the obstacle are real
  have hreal : ∀ ω ∈ Hbar, h₁ ω ∈ InteractingSLE.fillH B₁ → ω = (ω.re : ℂ) := by
    intro ω hω hf
    have h1 : ω.im = 0 := by
      refine le_antisymm (le_of_not_gt fun hpos => ?_) hω
      have h2 : h₁ ω ∈ H \ InteractingSLE.fillH B₁ := by
        rw [← hh₁.image]; exact mem_image_of_mem _ hpos
      exact h2.2 hf
    apply Complex.ext
    · simp
    · simpa using h1
  have hfa : ∀ r ∈ Icc s₀ g.xa, Φ (a.pos r) ∈ InteractingSLE.fillH B₁ := by
    intro r hr
    refine mem_fill44 (haM r (haI' hr)) (Or.inl ⟨r, ⟨hs₀0.le.trans hr.1, ?_⟩, rfl⟩)
      (haT r (haI' hr))
    exact hr.2.trans hxa.2.le
  have hfb : ∀ r ∈ Icc g.xb t₁, Φ (b.pos r) ∈ InteractingSLE.fillH B₁ := by
    intro r hr
    have hr' : r ∈ Icc g.xb g.w := ⟨hr.1, hr.2.trans ht₁I.2⟩
    exact mem_fill44 (hbM r hr') (Or.inr ⟨r, ⟨hxb.1.le.trans hr.1, hr.2⟩, rfl⟩) (hbT r hr')
  set za : ℝ → ℝ := fun r => (ζ (Φ (a.pos r))).re with hza
  set zb : ℝ → ℝ := fun r => (ζ (Φ (b.pos r))).re with hzb
  have hzaζ : ∀ r ∈ Icc s₀ g.xa, ζ (Φ (a.pos r)) = (za r : ℂ) ∧
      h₁ (za r : ℂ) = Φ (a.pos r) := by
    intro r hr
    have h1 := hζ _ (hia r hr)
    have h2 := hreal _ h1.1 (by rw [h1.2]; exact hfa r hr)
    exact ⟨h2, by show h₁ ((ζ (Φ (a.pos r))).re : ℂ) = _; rw [← h2]; exact h1.2⟩
  have hbI' : Icc g.xb t₁ ⊆ Icc g.xb g.w := Icc_subset_Icc_right ht₁I.2
  have hzbζ : ∀ r ∈ Icc g.xb t₁, ζ (Φ (b.pos r)) = (zb r : ℂ) ∧
      h₁ (zb r : ℂ) = Φ (b.pos r) := by
    intro r hr
    have h1 := hζ _ (hib r (hbI' hr))
    have h2 := hreal _ h1.1 (by rw [h1.2]; exact hfb r hr)
    exact ⟨h2, by show h₁ ((ζ (Φ (b.pos r))).re : ℂ) = _; rw [← h2]; exact h1.2⟩
  set x1 := za s₀ with hx1def
  have hs₀a : s₀ ∈ Icc s₀ g.xa := ⟨le_rfl, hs₀.trans hxa.1.le⟩
  have ht₁b : t₁ ∈ Icc g.xb t₁ := ⟨hxbt₁.le, le_rfl⟩
  have hx1 : h₁ (x1 : ℂ) = Φ (a.pos s₀) := (hzaζ s₀ hs₀a).2
  have hzbt : zb t₁ = x1 := by
    show (ζ (Φ (b.pos t₁))).re = (ζ (Φ (a.pos s₀))).re
    rw [hst₁]
  have hR : ∀ w : ℝ, (w : ℂ) ∈ Hbar := fun w => show (0 : ℝ) ≤ (w : ℂ).im by simp
  have hΦs₀ : ‖Φ (a.pos s₀) - y‖ ≤ ρ := by
    have h1 : dist s₀ s < ηa := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have : η' ≤ ηa := min_le_left _ _
      linarith
    have h2 := ha3 s₀ hs₀I h1
    rw [dist_eq_norm] at h2
    exact h2.le
  have hΦbr : ∀ r ∈ Icc t₁ t, ‖Φ (b.pos r) - y‖ ≤ ρ := by
    intro r hr
    have h1 := hb3 r ⟨hxbt₁.le.trans hr.1, hr.2.trans hw.1.le⟩ ((hdt r hr).trans_le hd3)
    rw [dist_eq_norm, hbt] at h1
    exact h1.le
  have hrn : ∀ w₁ w₂ : ℝ, ‖(w₁ : ℂ) - (w₂ : ℂ)‖ = |w₁ - w₂| := fun w₁ w₂ => by
    rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hx1x : |x1 - x| ≤ ε := by
    rw [← hrn]
    exact cmp1 _ (hR _) (by rw [hx1]; exact hΦs₀)
  -- the chart
  set f : ℂ → ℂ := fun w => Ci (back44 c (h₁ ((q : ℂ) * w + (x1 : ℂ)))) with hfdef
  have hfval : ∀ (w : ℂ) (p : ℂ), p ∈ g.M → C.map p ∈ tube44 c g.P →
      h₁ ((q : ℂ) * w + (x1 : ℂ)) = Φ p → f w = p := by
    intro w p hp hpT he
    show Ci (back44 c (h₁ ((q : ℂ) * w + (x1 : ℂ)))) = p
    rw [he, hback p hpT, hCiC p hp]
  have hfval' : ∀ (ω p : ℂ), p ∈ g.M → C.map p ∈ tube44 c g.P → h₁ ω = Φ p →
      f ((ω - x1) / q) = p := by
    intro ω p hp hpT he
    refine hfval _ p hp hpT ?_
    have h1 : (q : ℂ) * ((ω - x1) / q) + (x1 : ℂ) = ω := by
      have h2 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      rw [mul_div_cancel₀ _ h2, sub_add_cancel]
    rw [h1, he]
  have hHb : ∀ w ∈ closure (halfDisk 4), (q : ℂ) * w + (x1 : ℂ) ∈ Hbar := by
    intro w hw
    have h1 : 0 ≤ w.im := hHcl hw
    show 0 ≤ ((q : ℂ) * w + (x1 : ℂ)).im
    simpa using mul_nonneg hq0.le h1
  have hmain : ∀ w ∈ closure (halfDisk 4), h₁ ((q : ℂ) * w + (x1 : ℂ)) ∈ N := by
    intro w hw
    rcases cmp2 _ (hHb w hw) with h | ⟨ω, hω, hωd, he⟩
    · refine hεyN ?_
      rw [mem_ball, dist_eq_norm]
      exact (h.trans hεy').trans_lt (by linarith)
    · rw [← he]
      have hp : (x : ℂ) + (q : ℂ) * w ∈ S := ⟨w, hw, rfl⟩
      have hd : dist ω ((x : ℂ) + (q : ℂ) * w) ≤ η := by
        rw [dist_eq_norm]
        have h1 := norm_sub_le_norm_sub_add_norm_sub ω ((q : ℂ) * w + (x1 : ℂ))
          ((x : ℂ) + (q : ℂ) * w)
        have h2 : (q : ℂ) * w + (x1 : ℂ) - ((x : ℂ) + (q : ℂ) * w) = (x1 : ℂ) - x := by ring
        rw [h2, hrn] at h1
        linarith
      have hωU : ω ∈ U ∩ Hbar := ⟨hηU (mem_cthickening_of_dist_le _ _ _ _ hp hd), hω⟩
      rw [← hU] at hωU
      exact hωU.1
  have hHsub : halfDisk 4 ⊆ closure (halfDisk 4) := subset_closure
  have hmainH : ∀ w ∈ halfDisk 4, (q : ℂ) * w + (x1 : ℂ) ∈ H := by
    intro w hw
    have h1 : 0 < w.im := hw.1
    show 0 < ((q : ℂ) * w + (x1 : ℂ)).im
    simpa using mul_pos hq0 h1
  have hCf : ∀ w ∈ closure (halfDisk 4),
      C.map (f w) = back44 c (h₁ ((q : ℂ) * w + (x1 : ℂ))) ∧ f w ∈ interior g.M := fun w hw =>
    ⟨(htubeM _ (hmain w hw).2).2, (htubeM _ (hmain w hw).2).1⟩
  -- the arms
  have hσ : ∀ e' : Side, e'.sign = 1 ∨ e'.sign = -1 := fun e' => by
    cases e' <;> simp [Side.sign]
  have hfarfrom : ∀ (σ : ℝ), σ = 1 ∨ σ = -1 → ∀ (z ω : ℝ), 0 < σ * (ω - x) →
      5 * q < |ω - x| → |z - ω| ≤ ε → 4 * q < σ * (z - x1) := by
    intro σ hσ z ω h1 h2 h3
    have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have h4 : σ * (ω - x) = |ω - x| := by
      rw [← abs_of_pos h1, abs_mul, hσa, one_mul]
    have h5 : |σ * (z - ω)| ≤ ε := by rw [abs_mul, hσa, one_mul]; exact h3
    have h6 : |σ * (x1 - x)| ≤ ε := by rw [abs_mul, hσa, one_mul]; exact hx1x
    have h7 := neg_le_of_abs_le h5
    have h8 := le_of_abs_le h6
    have h9 : σ * (z - x1) = σ * (ω - x) + σ * (z - ω) - σ * (x1 - x) := by ring
    linarith
  have hxaI : g.xa ∈ Icc s₀ g.xa := ⟨hs₀.trans hxa.1.le, le_rfl⟩
  have hxbI : g.xb ∈ Icc g.xb t₁ := ⟨le_rfl, hxbt₁.le⟩
  have hfar_a : 4 * q < e.opp.sign * (za g.xa - za s₀) := by
    refine hfarfrom _ (hσ _) _ g.ωa hg.side_a.1 hg.side_a.2 ?_
    obtain ⟨ζ', hζ', hd, he⟩ := cmp3 (g.ωa : ℂ) (hR _)
    have h1 : ζ' = (za g.xa : ℂ) := hinj₁ hζ' (hR _) (by
      rw [he, hg.ha, (hzaζ _ hxaI).2])
    rwa [h1, hrn] at hd
  have hfar_b : 4 * q < e.sign * (zb g.xb - zb t₁) := by
    rw [hzbt]
    refine hfarfrom _ (hσ _) _ g.ωb hg.side_b.1 hg.side_b.2 ?_
    obtain ⟨ζ', hζ', hd, he⟩ := cmp3 (g.ωb : ℂ) (hR _)
    have h1 : ζ' = (zb g.xb : ℂ) := hinj₁ hζ' (hR _) (by
      rw [he, hg.hb, (hzbζ _ hxbI).2])
    rwa [h1, hrn] at hd
  have hΦinj : ∀ p p' : ℂ, p ∈ g.M → p' ∈ g.M → C.map p ∈ tube44 c g.P →
      C.map p' ∈ tube44 c g.P → Φ p = Φ p' → p = p' := by
    intro p p' hp hp' hT hT' he
    refine hMi hp hp' ?_
    rw [← hback p hT, ← hback p' hT', he]
  have hzac : ContinuousOn za (Icc s₀ g.xa) :=
    Complex.continuous_re.comp_continuousOn (hζc.comp (hΦa.mono haI') hia)
  have hzbc : ContinuousOn zb (Icc g.xb t₁) :=
    Complex.continuous_re.comp_continuousOn
      (hζc.comp (hΦb.mono hbI') fun r hr => hib r (hbI' hr))
  have hzai : InjOn za (Icc s₀ g.xa) := by
    intro r hr r' hr' he
    have h1 : Φ (a.pos r) = Φ (a.pos r') := by
      rw [← (hzaζ r hr).2, ← (hzaζ r' hr').2, he]
    exact hS.inja (haI r (haI' hr)) (haI r' (haI' hr'))
      (hΦinj _ _ (haM r (haI' hr)) (haM r' (haI' hr')) (haT r (haI' hr)) (haT r' (haI' hr')) h1)
  have hzbi : InjOn zb (Icc g.xb t₁) := by
    intro r hr r' hr' he
    have h1 : Φ (b.pos r) = Φ (b.pos r') := by
      rw [← (hzbζ r hr).2, ← (hzbζ r' hr').2, he]
    exact hS.injb (hbI r (hbI' hr)) (hbI r' (hbI' hr'))
      (hΦinj _ _ (hbM r (hbI' hr)) (hbM r' (hbI' hr')) (hbT r (hbI' hr)) (hbT r' (hbI' hr')) h1)
  have hs₀xa : s₀ ≤ g.xa := hs₀.trans hxa.1.le
  have hua : uIcc s₀ g.xa = Icc s₀ g.xa := uIcc_of_le hs₀xa
  have hub : uIcc t₁ g.xb = Icc g.xb t₁ := uIcc_of_ge hxbt₁.le
  obtain ⟨arma1, arma2⟩ := arm44 (b0 := s₀) (b1 := g.xa) (hua ▸ hzac) (hua ▸ hzai)
    (hσ e.opp) hq0 hfar_a
  obtain ⟨armb1, armb2⟩ := arm44 (b0 := t₁) (b1 := g.xb) (hub ▸ hzbc) (hub ▸ hzbi)
    (hσ e) hq0 hfar_b
  rw [hua] at arma1 arma2
  rw [hub, hzbt] at armb1 armb2
  have hfa' : ∀ (τ : ℝ) (r : ℝ), r ∈ Icc s₀ g.xa → za r = x1 + q * τ →
      f (τ : ℂ) = a.pos r := by
    intro τ r hr he
    refine hfval _ _ (haM r (haI' hr)) (haT r (haI' hr)) ?_
    have h1 : (q : ℂ) * (τ : ℂ) + (x1 : ℂ) = (za r : ℂ) := by rw [he]; push_cast; ring
    rw [h1, (hzaζ r hr).2]
  have hfb' : ∀ (τ : ℝ) (r : ℝ), r ∈ Icc g.xb t₁ → zb r = x1 + q * τ →
      f (τ : ℂ) = b.pos r := by
    intro τ r hr he
    refine hfval _ _ (hbM r (hbI' hr)) (hbT r (hbI' hr)) ?_
    have h1 : (q : ℂ) * (τ : ℂ) + (x1 : ℂ) = (zb r : ℂ) := by rw [he]; push_cast; ring
    rw [h1, (hzbζ r hr).2]
  -- the exit point
  set Z : ℝ → ℂ := fun r => ζ (Φ (b.pos r)) with hZ
  set n : ℝ → ℝ := fun r => ‖Z r - x1‖ with hn
  have hIw : Icc t₁ g.w ⊆ Icc g.xb g.w := Icc_subset_Icc_left hxbt₁.le
  have hnc : ContinuousOn n (Icc t₁ g.w) :=
    ((hζc.comp (hΦb.mono hIw) fun r hr => hib r (hIw hr)).sub continuousOn_const).norm
  have hsmall : ∀ r ∈ Icc t₁ t, n r < q := by
    intro r hr
    have hr' : r ∈ Icc g.xb g.w := ⟨hxbt₁.le.trans hr.1, hr.2.trans hw.1.le⟩
    have h1 := hζ _ (hib r hr')
    have h2 : ‖Z r - x‖ ≤ ε := cmp1 _ h1.1 (by rw [h1.2]; exact hΦbr r hr)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Z r) (x : ℂ) (x1 : ℂ)
    rw [hrn x x1, abs_sub_comm] at h3
    show ‖Z r - x1‖ < q
    linarith
  have hbig : q < n g.w := by
    obtain ⟨ζ', hζ', hd, he⟩ := cmp3 g.ω hg.hω.1
    have hwI : g.w ∈ Icc g.xb g.w := ⟨by linarith [hxb.2, hw.1], le_rfl⟩
    have h1 : ζ' = Z g.w := by
      show ζ' = ζ (Φ (b.pos g.w))
      rw [show Φ (b.pos g.w) = h₁ ζ' from (hg.hω.2.symm.trans he.symm), hζi _ hζ']
    have h2 : 2 * q < ‖g.ω - x‖ := hg.far
    have h3 := norm_sub_le_norm_sub_add_norm_sub g.ω ζ' (x : ℂ)
    have h4 := norm_sub_le_norm_sub_add_norm_sub ζ' (x1 : ℂ) (x : ℂ)
    rw [norm_sub_rev g.ω ζ'] at h3
    rw [hrn x1 x] at h4
    show q < ‖Z g.w - x1‖
    rw [← h1]
    linarith
  have htw : t₁ ≤ g.w := ht₁t.trans hw.1.le
  set T : Set ℝ := {r ∈ Icc t₁ g.w | q ≤ n r} with hT
  have hTc : IsClosed T := isClosed_Icc.isClosed_le continuousOn_const hnc
  have hTne : T.Nonempty := ⟨g.w, ⟨htw, le_rfl⟩, hbig.le⟩
  have hTbd : BddBelow T := ⟨t₁, fun r hr => hr.1.1⟩
  set w' := sInf T with hw'
  have hw'T : w' ∈ T := hTc.csInf_mem hTne hTbd
  have hnw' : n w' = q := by
    have h0 : n t₁ < q := hsmall t₁ ⟨le_rfl, ht₁t⟩
    obtain ⟨c', hc', he⟩ := intermediate_value_Icc hw'T.1.1
      (hnc.mono (Icc_subset_Icc_right hw'T.1.2)) ⟨h0.le, hw'T.2⟩
    have h1 : w' ≤ c' := csInf_le hTbd ⟨⟨hc'.1, hc'.2.trans hw'T.1.2⟩, he.ge⟩
    rwa [le_antisymm hc'.2 h1] at he
  have htw' : t < w' := by
    by_contra hcon
    rw [not_lt] at hcon
    exact (hsmall w' ⟨hw'T.1.1, hcon⟩).ne hnw'
  have hZf : ∀ r ∈ Icc t₁ w', (Z r - x1) / q ∈ closure H ∧ f ((Z r - x1) / q) = b.pos r ∧
      ‖(Z r - x1) / q‖ = n r / q := by
    intro r hr
    have hr' : r ∈ Icc g.xb g.w := ⟨hxbt₁.le.trans hr.1, hr.2.trans hw'T.1.2⟩
    have h1 := hζ _ (hib r hr')
    refine ⟨?_, hfval' _ _ (hbM r hr') (hbT r hr') h1.2, ?_⟩
    · rw [closure_H_eq44]
      have h2 : 0 ≤ (Z r).im := h1.1
      show 0 ≤ ((Z r - x1) / q).im
      rw [Complex.div_ofReal_im]
      exact div_nonneg (by simpa using h2) hq0.le
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  refine ⟨f, ⟨⟨hs₀0, hs₀⟩, ⟨htb₁.1, ht₁t⟩, hst₁, ?_, hiso, ⟨g.M, g.P, g.i, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · -- the value at the origin
    refine hfval 0 _ (haM s₀ hs₀I) (haT s₀ hs₀I) ?_
    rw [mul_zero, zero_add, hx1]
  · dsimp only
    refine ⟨hg.boxM, hg.Mcap, hg.Mball, hg.boxP, hg.PM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      show C.map (f w) ∈ interior g.P
      rw [(hCf w hw).1]
      exact (hmain w hw).2.1
    · have h1 : ContinuousOn (fun w : ℂ => h₁ ((q : ℂ) * w + (x1 : ℂ)))
          (closure (halfDisk 4)) :=
        hh₁.cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn hHb
      have h2 : ContinuousOn (fun w : ℂ => back44 c (h₁ ((q : ℂ) * w + (x1 : ℂ))))
          (closure (halfDisk 4)) :=
        (differentiableOn_back44 c).continuousOn.comp h1 fun w hw => (hmain w hw).1
      exact hCic.comp h2 fun w hw => (hmain w hw).2
    · intro w hw w₂ hw₂ he
      have h1 : back44 c (h₁ ((q : ℂ) * w + (x1 : ℂ))) =
          back44 c (h₁ ((q : ℂ) * w₂ + (x1 : ℂ))) := by
        rw [← (hCf w hw).1, ← (hCf w₂ hw₂).1, he]
      have h2 := congrArg (tipH44 c) h1
      rw [tip_back44 (hmain w hw).1, tip_back44 (hmain w₂ hw₂).1] at h2
      have h3 := hinj₁ (hHb w hw) (hHb w₂ hw₂) h2
      have h4 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
      exact mul_left_cancel₀ h4 (add_right_cancel h3)
    · intro w hw
      have hA : DifferentiableAt ℂ (fun w : ℂ => (q : ℂ) * w + (x1 : ℂ)) w :=
        (differentiableAt_id.const_mul _).add_const _
      have hh : DifferentiableAt ℂ h₁ ((q : ℂ) * w + (x1 : ℂ)) :=
        hh₁.holo.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hmainH w hw))
      have hbk : DifferentiableAt ℂ (back44 c) (h₁ ((q : ℂ) * w + (x1 : ℂ))) :=
        (differentiableOn_back44 c).differentiableAt
          (QuantumZipper.isOpen_H.mem_nhds (hmain w (hHsub hw)).1)
      have hci := hCid _ (hmain w (hHsub hw)).2
      have h1 : DifferentiableAt ℂ (fun w : ℂ => h₁ ((q : ℂ) * w + (x1 : ℂ))) w := hh.comp w hA
      have h2 : DifferentiableAt ℂ (fun w : ℂ => back44 c (h₁ ((q : ℂ) * w + (x1 : ℂ)))) w :=
        DifferentiableAt.comp (f := fun w : ℂ => h₁ ((q : ℂ) * w + (x1 : ℂ))) w hbk h1
      exact (DifferentiableAt.comp
        (f := fun w : ℂ => back44 c (h₁ ((q : ℂ) * w + (x1 : ℂ)))) w hci h2).differentiableWithinAt
    · exact fun w hw => (hCf w hw).2
    · rintro _ ⟨_, ⟨τ, ⟨hτ, hτ4⟩, rfl⟩, rfl⟩
      obtain ⟨r, hr, hrs, he⟩ := arma1 τ hτ (abs_le.2 hτ4)
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 (Ne.symm hrs), hr.2.trans hxa.2.le⟩,
        (hfa' τ r hr he).symm⟩
    · rintro _ ⟨_, ⟨τ, ⟨hτ, hτ4⟩, rfl⟩, rfl⟩
      obtain ⟨r, hr, hrt, he⟩ := armb1 τ hτ (abs_le.2 hτ4)
      exact ⟨r, ⟨hxb.1.le.trans hr.1, lt_of_le_of_ne hr.2 hrt⟩, (hfb' τ r hr he).symm⟩
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ harm
      have h1 := hCf w (hHsub hw)
      have h2 : C.map (f w) ∈ tube44 c g.P := by rw [h1.1]; exact (hmain w (hHsub hw)).2
      have h3 := mem_fill44 (c := c) (C := C) (P := g.P) (interior_subset h1.2) harm h2
      rw [h1.1, tip_back44 (hmain w (hHsub hw)).1] at h3
      have h4 : h₁ ((q : ℂ) * w + (x1 : ℂ)) ∈ H \ InteractingSLE.fillH B₁ := by
        rw [← hh₁.image]; exact mem_image_of_mem _ (hmainH w hw)
      exact h4.2 h3
    · intro w hw
      show C.map (f w) = policy44 g.i (C.map '' (g.M ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t₁))
        ∩ g.P) (C.map (b.pos t₁)) w
      set K := C.map '' (g.M ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 t₁)) ∩ g.P with hK
      have hBK : B₁ = pre44 c K := rfl
      have hbdd : Bornology.IsBounded (pre44 c K) := hB₁.1
      have hpc : IsPreconnected (pre44 c K ∪ Restart.lowerHalf) := hB₁.2.1
      have htip : tip44 c K (C.map (b.pos t₁)) = x1 := by
        have he : tipH44 c (C.map (b.pos t₁)) = h₁ (x1 : ℂ) := by
          rw [hx1]; show Φ (b.pos t₁) = Φ (a.pos s₀); rw [hst₁]
        have hH1 : h₁ (x1 : ℂ) ∈ H := by
          rw [hx1]; exact hΦH _ (haT s₀ hs₀I)
        refine tip44_eq hbdd hpc (by rw [he]; exact hH1) ?_ ?_
        · rw [he]
          exact hh₁.mem_closure (hR _)
        · rw [he, ← hBK, Metric.tendsto_nhdsWithin_nhds]
          intro ε' hε'
          obtain ⟨ρ', hρ', hn'⟩ := near_unique44 (x := (x1 : ℂ)) hh₁.cont hM₁ (y := h₁ (x1 : ℂ))
            (fun ω hω he' => hinj₁ hω (hR _) he') (half_pos hε')
          refine ⟨ρ', hρ', fun z hz hd => ?_⟩
          have hz' : z ∈ H \ InteractingSLE.fillH B₁ := hz
          have h1 := hh₁.left_inv hB₁ hz'
          rw [dist_eq_norm] at hd ⊢
          have h2 := hn' _ (H_subset_Hbar44 h1.2) (by rw [h1.1]; exact hd.le)
          exact h2.trans_lt (half_lt_self hε')
      have hwH : w ∈ H := hw.1
      have hζH := hmainH w hw
      have hinv : inv44 c K (C.map (b.pos t₁)) w = h₁ ((q : ℂ) * w + (x1 : ℂ)) := by
        rw [inv44_eq hbdd hpc _ hwH, htip, hh₁.eqOn hζH, ← hBK]
        have h1 : ((c.q.1 : ℚ) : ℂ) = (q : ℂ) := by
          show ((g.c.q.1 : ℚ) : ℂ) = (((g.c.q.1 : ℚ) : ℝ) : ℂ)
          norm_cast
        rw [h1]
        rfl
      rw [policy44_of (c := c) (show code44 g.i = c from rfl), hinv,
        (hCf w (hHsub hw)).1, back44]
  · -- the first arm near its base
    have h1 : ContinuousWithinAt za (Icc s₀ g.xa) s₀ := hzac s₀ hs₀a
    have h2 : ∀ᶠ r in 𝓝[Icc s₀ g.xa] s₀, dist (za r) (za s₀) < q :=
      Metric.tendsto_nhds.1 h1 q hq0
    have hlt : s₀ < g.xa := hs₀.trans_lt hxa.1
    rw [nhdsWithin_Icc_eq_nhdsGE hlt] at h2
    have h3 := h2.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    filter_upwards [h3, Ioo_mem_nhdsGT hlt] with r hr hrI
    have hr' : r ∈ Icc s₀ g.xa := ⟨hrI.1.le, hrI.2.le⟩
    have h4 := arma2 r hr' hrI.1.ne'
    rw [Real.dist_eq] at hr
    have h5 : |(za r - x1) / q| ≤ 2 := by
      rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
      have : |za r - x1| < q := hr
      linarith
    refine ⟨(za r - x1) / q, ⟨?_, abs_le.1 h5⟩, ?_⟩
    · show 0 < e.opp.sign * ((za r - x1) / q)
      rw [← mul_div_assoc]
      exact div_pos h4 hq0
    · refine hfa' _ r hr' ?_
      rw [mul_div_cancel₀ _ hq0.ne']; ring
  · have h1 : ContinuousWithinAt zb (Icc g.xb t₁) t₁ := hzbc t₁ ht₁b
    have h2 : ∀ᶠ r in 𝓝[Icc g.xb t₁] t₁, dist (zb r) (zb t₁) < q :=
      Metric.tendsto_nhds.1 h1 q hq0
    rw [nhdsWithin_Icc_eq_nhdsLE hxbt₁] at h2
    have h3 := h2.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self)
    filter_upwards [h3, Ioo_mem_nhdsLT hxbt₁] with r hr hrI
    have hr' : r ∈ Icc g.xb t₁ := ⟨hrI.1.le, hrI.2.le⟩
    have h4 := armb2 r hr' hrI.2.ne
    rw [Real.dist_eq, hzbt] at hr
    have h5 : |(zb r - x1) / q| ≤ 2 := by
      rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
      linarith
    refine ⟨(zb r - x1) / q, ⟨?_, abs_le.1 h5⟩, ?_⟩
    · show 0 < e.sign * ((zb r - x1) / q)
      rw [← mul_div_assoc]
      exact div_pos h4 hq0
    · refine hfb' _ r hr' ?_
      rw [mul_div_cancel₀ _ hq0.ne']; ring
  · -- the contact `(s, t)`
    have hsa' : s ∈ Icc s₀ g.xa := ⟨hs₀, hxa.1.le⟩
    have h1 : |za s - x| ≤ ε := by
      rw [← hrn]
      refine cmp1 _ (hR _) ?_
      rw [(hzaζ s hsa').2, hydef, sub_self, norm_zero]
      exact hρ.le
    have h2 : |za s - x1| < q := by
      have h3 := abs_sub_le (za s) x x1
      rw [abs_sub_comm x x1] at h3
      linarith
    have h4 : |(za s - x1) / q| < 1 := by
      rwa [abs_div, abs_of_pos hq0, div_lt_one hq0]
    refine ⟨(((za s - x1) / q : ℝ) : ℂ), ⟨_, abs_lt.1 h4, rfl⟩, ?_⟩
    refine hfa' _ s hsa' ?_
    rw [mul_div_cancel₀ _ hq0.ne']; ring
  · -- the exit point
    refine ⟨w', ⟨htw', hw'T.1.2.trans_lt hw.2⟩, ?_, ?_⟩
    · have h1 := hZf w' ⟨hw'T.1.1, le_rfl⟩
      refine ⟨_, ⟨h1.1, ?_⟩, h1.2.1⟩
      show (Z w' - x1) / q ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, h1.2.2, hnw', div_self hq0.ne']
    · rintro _ ⟨r, hr, rfl⟩
      have h1 := hZf r ⟨hr.1, hr.2.le⟩
      refine ⟨_, ⟨h1.1, ?_⟩, h1.2.1⟩
      rw [mem_ball_zero_iff, h1.2.2, div_lt_one hq0]
      by_contra hcon
      rw [not_lt] at hcon
      have h2 : w' ≤ r := csInf_le hTbd ⟨⟨hr.1, hr.2.le.trans hw'T.1.2⟩, hcon⟩
      exact absurd hr.2 (not_lt.2 h2)

end IGBlueprint.Lib.N34_4
