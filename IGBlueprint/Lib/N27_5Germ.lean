import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev

/-!
# Two readings of one physical passage near a visit

`Germ k a u s r` is the two sided, invertible form of `SameRead k a u s r`. Shared curve pieces
that start at a visit are carried across it after cutting them short.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

local notation "I" => unitInterval

/-! ### Initial pieces of equal curves -/

theorem rawOf_apply {F : ℝ → Sph} (hF : ContinuousOn F I) (u : I) :
    IGBlueprint.Lib.N5_2.rawOf F u = F u :=
  Classical.epsilon_spec (p := fun p : RawCurve => ∀ u : I, p u = F u)
    ⟨⟨fun u => F u, hF.restrict⟩, fun _ => rfl⟩ u

/-- The initial part of `ofFun F` up to the clock time of `τ` is `F` on `[0, τ]`. -/
theorem part_zero_Phi {F : ℝ → Sph} (hF : ContinuousOn F I)
    (hL : 0 < Curve.clock (IGBlueprint.Lib.N5_2.rawOf F) 1) (τ : I)
    (hτ : 0 < (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) τ : ℝ)) :
    (Curve.ofFun F).part 0 (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) τ) =
      Curve.ofFun (fun x => F (τ * x)) := by
  set p := IGBlueprint.Lib.N5_2.rawOf F with hp
  set ρ : ℝ := (IGBlueprint.Lib.N4_3Rep.Phi p τ : ℝ) with hρ
  let w : ℝ → I := fun x => projIcc 0 1 zero_le_one ((τ : ℝ) * x)
  have hw : ∀ x ∈ I, ((w x : I) : ℝ) = τ * x := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem]
    exact ⟨mul_nonneg τ.2.1 hx.1, mul_le_one₀ τ.2.2 hx.1 hx.2⟩
  let φ : ℝ → ℝ := fun x => (IGBlueprint.Lib.N4_3Rep.Phi p (w x) : ℝ) / ρ
  have hwc : Continuous w := continuous_projIcc.comp (continuous_const.mul continuous_id)
  have hφc : Continuous φ := (continuous_subtype_val.comp
    ((IGBlueprint.Lib.N4_3Rep.Phi_continuous p).comp hwc)).div_const _
  have hwm : Monotone w := fun x y hxy =>
    monotone_projIcc zero_le_one (mul_le_mul_of_nonneg_left hxy τ.2.1)
  have hmono : MonotoneOn φ I := fun x _ y _ hxy => by
    have := IGBlueprint.Lib.N4_3Rep.Phi_mono p (hwm hxy)
    exact div_le_div_of_nonneg_right this hτ.le
  have h0 : φ 0 = 0 := by
    have : w 0 = 0 := by
      show projIcc (0 : ℝ) 1 zero_le_one ((τ : ℝ) * 0) = 0
      rw [mul_zero, projIcc_left]
      rfl
    simp only [φ, this, IGBlueprint.Lib.N4_3Rep.Phi_zero p hL]
    simp
  have h1 : φ 1 = 1 := by
    have : w 1 = τ := by
      show projIcc (0 : ℝ) 1 zero_le_one ((τ : ℝ) * 1) = τ
      rw [mul_one, projIcc_val]
    simp only [φ, this]
    exact div_self hτ.ne'
  have hmap : ∀ x ∈ I, φ x ∈ I := fun x hx =>
    ⟨h0 ▸ hmono ⟨le_rfl, zero_le_one⟩ hx hx.1, h1 ▸ hmono hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
  have e1 : Curve.ofFun (fun x => F (τ * x)) =
      Curve.ofFun ((fun y => (Curve.ofFun F).run (0 + (ρ - 0) * y)) ∘ φ) := by
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun x hx => ?_
    show F _ = (Curve.ofFun F).run (0 + (ρ - 0) * φ x)
    have : 0 + (ρ - 0) * φ x = IGBlueprint.Lib.N4_3Rep.Phi p (w x) := by
      show 0 + (ρ - 0) * ((IGBlueprint.Lib.N4_3Rep.Phi p (w x) : ℝ) / ρ) = _
      rw [zero_add, sub_zero, mul_div_cancel₀ _ hτ.ne']
    rw [this, IGBlueprint.Lib.N5_2.run_Phi hF hL, hw x hx]
  have hGc : ContinuousOn (fun y => (Curve.ofFun F).run (0 + (ρ - 0) * y)) I :=
    ((IGBlueprint.Lib.N17_2Window.continuous_run _).comp (continuous_const.add
      (continuous_const.mul continuous_id))).continuousOn
  rw [e1, IGBlueprint.Lib.N5_2.ofFun_comp hGc hmap hφc.continuousOn hmono h0 h1]
  rfl

/-- A path injective near time zero has a positive clock immediately. -/
theorem clock_pos {F : ℝ → Sph} (hF : ContinuousOn F I) {c : ℝ} (hFi : InjOn F (Icc 0 c))
    (τ : I) (h0 : 0 < (τ : ℝ)) (hc : (τ : ℝ) ≤ c) :
    0 < Curve.clock (IGBlueprint.Lib.N5_2.rawOf F) τ := by
  set p := IGBlueprint.Lib.N5_2.rawOf F with hp
  have h00 : Curve.clock p 0 = 0 := IGBlueprint.Lib.N4_3Rep.clock_zero p
  have hle : (0 : I) ≤ τ := τ.2.1
  refine lt_of_le_of_ne (h00 ▸ IGBlueprint.Lib.N4_3Rep.clock_mono p hle) fun he => h0.ne ?_
  have := IGBlueprint.Lib.N4_3Rep.eq_of_clock_eq p hle (h00.trans he)
  rw [rawOf_apply hF, rawOf_apply hF] at this
  exact hFi ⟨le_rfl, h0.le.trans hc⟩ ⟨h0.le, hc⟩ this

/-- Two equal curves of paths injective near zero have equal initial pieces below any bound. -/
theorem exists_initial_match {F G : ℝ → Sph} (hF : ContinuousOn F I) (hG : ContinuousOn G I)
    (h : Curve.ofFun F = Curve.ofFun G) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hFi : InjOn F (Icc 0 c)) (hGi : InjOn G (Icc 0 c)) :
    ∃ τ ∈ Ioc 0 c, ∃ σ ∈ Ioc 0 c,
      Curve.ofFun (fun x => F (τ * x)) = Curve.ofFun (fun x => G (σ * x)) := by
  have key : ∀ H : ℝ → Sph, ContinuousOn H I → InjOn H (Icc 0 c) →
      0 < Curve.clock (IGBlueprint.Lib.N5_2.rawOf H) 1 ∧
      0 < (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf H) ⟨c, hc.le, hc1⟩ : ℝ) ∧
      ∀ ρ, 0 < ρ →
        ρ ≤ (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf H) ⟨c, hc.le, hc1⟩ : ℝ) →
        ∃ τ : I, (τ : ℝ) ∈ Ioc 0 c ∧
          (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf H) τ : ℝ) = ρ := by
    intro H hH hHi
    set p := IGBlueprint.Lib.N5_2.rawOf H with hp
    have hcc : 0 < Curve.clock p ⟨c, hc.le, hc1⟩ := clock_pos hH hHi ⟨c, hc.le, hc1⟩ hc le_rfl
    have hL : 0 < Curve.clock p 1 :=
      hcc.trans_le (IGBlueprint.Lib.N4_3Rep.clock_mono p (show (⟨c, hc.le, hc1⟩ : I) ≤ 1 from hc1))
    have hPc : 0 < (IGBlueprint.Lib.N4_3Rep.Phi p ⟨c, hc.le, hc1⟩ : ℝ) := by
      rw [IGBlueprint.Lib.N4_3Rep.Phi_coe p hL]
      exact div_pos hcc hL
    refine ⟨hL, hPc, fun ρ hρ hρc => ?_⟩
    let f : ℝ → ℝ := fun t => (IGBlueprint.Lib.N4_3Rep.Phi p (projIcc 0 1 zero_le_one t) : ℝ)
    have hf : Continuous f := continuous_subtype_val.comp
      ((IGBlueprint.Lib.N4_3Rep.Phi_continuous p).comp continuous_projIcc)
    have f0 : f 0 = 0 := by
      have : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := by
        rw [projIcc_left]
        rfl
      simp only [f, this, IGBlueprint.Lib.N4_3Rep.Phi_zero p hL]
      simp
    have fc : f c = (IGBlueprint.Lib.N4_3Rep.Phi p ⟨c, hc.le, hc1⟩ : ℝ) := by
      simp only [f, projIcc_of_mem zero_le_one (show c ∈ Icc (0 : ℝ) 1 from ⟨hc.le, hc1⟩)]
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hc.le hf.continuousOn
      (show ρ ∈ Icc (f 0) (f c) from ⟨by rw [f0]; exact hρ.le, by rw [fc]; exact hρc⟩)
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hc1⟩
    have htv : ((projIcc 0 1 zero_le_one t : I) : ℝ) = t := by rw [projIcc_of_mem _ ht1]
    refine ⟨projIcc 0 1 zero_le_one t, ?_, hft⟩
    rw [htv]
    refine ⟨lt_of_le_of_ne ht.1 fun e => ?_, ht.2⟩
    rw [← e, f0] at hft
    exact hρ.ne hft
  obtain ⟨hLF, hPF, hF'⟩ := key F hF hFi
  obtain ⟨hLG, hPG, hG'⟩ := key G hG hGi
  set ρ := min (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf F) ⟨c, hc.le, hc1⟩ : ℝ)
    (IGBlueprint.Lib.N4_3Rep.Phi (IGBlueprint.Lib.N5_2.rawOf G) ⟨c, hc.le, hc1⟩ : ℝ) with hρ
  have hρ0 : 0 < ρ := lt_min hPF hPG
  obtain ⟨τ, hτ, eτ⟩ := hF' ρ hρ0 (min_le_left _ _)
  obtain ⟨σ, hσ, eσ⟩ := hG' ρ hρ0 (min_le_right _ _)
  refine ⟨τ, hτ, σ, hσ, ?_⟩
  rw [← part_zero_Phi hF hLF τ (eτ ▸ hρ0), ← part_zero_Phi hG hLG σ (eσ ▸ hρ0), eτ, eσ, h]

/-- Reversal of equal curves of continuous paths. -/
theorem ofFun_reverse {F : ℝ → Sph} (hF : ContinuousOn F I) :
    (Curve.ofFun F).rev = Curve.ofFun (fun x => F (1 - x)) := by
  have h1 : Curve.ofFun F = Curve.ofRaw (IGBlueprint.Lib.N5_2.rawOf F) :=
    IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => rawOf_apply hF u
  rw [h1, IGBlueprint.Lib.N17_2Rev.rev_ofRaw]
  refine (IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => ?_).symm
  rw [IGBlueprint.Lib.N17_2Rev.revRaw_apply, rawOf_apply hF, unitInterval.coe_symm_eq]

/-! ### The germ of a reparametrization -/

/-- Two passages reading the same physical arc near `s` and `r`. -/
structure Germ (k : ℝ) (a u : Passage) (s r : ℝ) where
  φ : ℝ → ℝ
  ψ : ℝ → ℝ
  J : Set ℝ
  K : Set ℝ
  hJ : J ∈ 𝓝 s
  hK : K ∈ 𝓝 r
  oJ : OrdConnected J
  oK : OrdConnected K
  aI : OrdConnected a.I
  ac : ContinuousOn a.pos a.I
  uI : OrdConnected u.I
  uc : ContinuousOn u.pos u.I
  JI : J ⊆ a.I
  KI : K ⊆ u.I
  mφ : MapsTo φ J K
  mψ : MapsTo ψ K J
  φψ : ∀ y ∈ K, φ (ψ y) = y
  ψφ : ∀ x ∈ J, ψ (φ x) = x
  sφ : StrictMonoOn φ J
  sψ : StrictMonoOn ψ K
  cφ : ContinuousOn φ J
  cψ : ContinuousOn ψ K
  φs : φ s = r
  pos : ∀ x ∈ J, u.pos (φ x) = a.pos x
  inj : InjOn a.pos J
  arg : ∃ j : ℤ, a.offset = u.offset + j * period k ∧
    ∀ x ∈ J, ∀ y ∈ J, x < y → u.arg (φ x) (φ y) = a.arg x y + j * fullTurn

theorem chi_pos' {k : ℝ} (hk : flowing k) : 0 < chi k := by
  have h0 : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 : Real.sqrt k < 2 := by
    rw [Real.sqrt_lt' two_pos]
    linarith [hk.2]
  show 0 < 2 / Real.sqrt k - Real.sqrt k / 2
  have : 1 < 2 / Real.sqrt k := (one_lt_div h0).2 h2
  linarith

theorem argOf_sub {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ n : ℤ, x = y + n * fullTurn := by
  have hz : (‖z‖ : ℂ) ≠ 0 := by simpa using hx.1
  have h : cis x = cis y := mul_left_cancel₀ hz (hx.2.symm.trans hy.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [fullTurn] using this

theorem Germ.nonempty {k s r : ℝ} {a u : Passage} (hk : flowing k) (h : SameRead k a u s r)
    (ha : a.localArc s) (hu : u.localArc r) : Nonempty (Germ k a u s r) := by
  obtain ⟨haI, hac, huI, huc, N, hN, hNI, f, hfs, hfm, hmono, hfc, hpos, hoff⟩ := h
  obtain ⟨d, hd, -, -, hainj, hals⟩ := ha
  obtain ⟨d', hd', -, -, -, huls⟩ := hu
  have hfat : ContinuousAt f s := hfc.continuousAt hN
  have hM : N ∩ Icc (s - d) (s + d) ∩ f ⁻¹' Ioo (r - d') (r + d') ∈ 𝓝 s :=
    inter_mem (inter_mem hN (Icc_mem_nhds (by linarith) (by linarith)))
      (hfat.preimage_mem_nhds (by rw [hfs]; exact Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hM
  rw [Real.closedBall_eq_Icc] at hsub
  set J := Icc (s - ε) (s + ε) with hJdef
  have hJN : J ⊆ N := fun x hx => (hsub hx).1.1
  have hfcJ : ContinuousOn f J := hfc.mono hJN
  have hfmJ : StrictMonoOn f J := hmono.mono hJN
  have hle : s - ε ≤ s + ε := by linarith
  have himg : f '' J = Icc (f (s - ε)) (f (s + ε)) :=
    hfcJ.image_Icc_of_monotoneOn hle hfmJ.monotoneOn
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have hmψ : MapsTo (Function.invFunOn f J) (f '' J) J := fun y hy => Function.invFunOn_mem hy
  have hφψ : ∀ y ∈ f '' J, f (Function.invFunOn f J y) = y := fun y hy => Function.invFunOn_eq hy
  have hψφ : ∀ x ∈ J, Function.invFunOn f J (f x) = x := fun x hx => hfmJ.injOn.leftInvOn_invFunOn hx
  have hsψ : StrictMonoOn (Function.invFunOn f J) (f '' J) := fun y hy z hz hyz => by
    by_contra hle'
    have := hfmJ.monotoneOn (hmψ hz) (hmψ hy) (not_lt.1 hle')
    rw [hφψ y hy, hφψ z hz] at this
    exact absurd hyz (not_lt.2 this)
  have hcψ : ContinuousOn (Function.invFunOn f J) (f '' J) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (J ∩ C),
      ((isCompact_Icc.inter_right hC).image_of_continuousOn
        (hfcJ.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, ⟨hmψ h2, h1⟩, hφψ y h2⟩, h2⟩
    · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, h2⟩
      exact ⟨by rwa [mem_preimage, hψφ x hx], h2⟩
  have hK : f '' J ∈ 𝓝 r := by
    rw [himg, ← hfs]
    exact Icc_mem_nhds (hfmJ ⟨le_rfl, hle⟩ hsJ (by linarith))
      (hfmJ hsJ ⟨hle, le_rfl⟩ (by linarith))
  have hfa : ∀ x ∈ J, f x ∈ Icc (r - d') (r + d') := fun x hx => Ioo_subset_Icc_self (hsub hx).2
  have hχ := chi_pos' hk
  have hdiff : ∀ x ∈ J, ∀ y ∈ J, x < y →
      u.arg (f x) (f y) = a.arg x y + (a.offset - u.offset) / chi k := by
    intro x hx y hy hxy
    have := hoff x (hJN hx) y (hJN hy) hxy
    field_simp
    linarith
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (a.offset - u.offset) / chi k = j * fullTurn := by
    have h1 : s - ε ∈ J := ⟨le_rfl, hle⟩
    have h2 : s + ε ∈ J := ⟨hle, le_rfl⟩
    have h12 : s - ε < s + ε := by linarith
    have A := hals.2 (s - ε, s + ε) ⟨(hsub h1).1.2, (hsub h2).1.2, h12⟩
    have B := huls.2 (f (s - ε), f (s + ε)) ⟨hfa _ h1, hfa _ h2, hfmJ h1 h2 h12⟩
    dsimp only at A B
    rw [hpos _ (hJN h1), hpos _ (hJN h2)] at B
    obtain ⟨n, hn⟩ := argOf_sub B A
    refine ⟨n, ?_⟩
    have := hdiff _ h1 _ h2 h12
    linarith
  refine ⟨{
    φ := f
    ψ := Function.invFunOn f J
    J := J
    K := f '' J
    hJ := Icc_mem_nhds (by linarith) (by linarith)
    hK := hK
    oJ := ordConnected_Icc
    oK := himg ▸ ordConnected_Icc
    aI := haI
    ac := hac
    uI := huI
    uc := huc
    JI := hJN.trans hNI
    KI := fun y ⟨x, hx, he⟩ => he ▸ hfm (hJN hx)
    mφ := mapsTo_image f J
    mψ := hmψ
    φψ := hφψ
    ψφ := hψφ
    sφ := hfmJ
    sψ := hsψ
    cφ := hfcJ
    cψ := hcψ
    φs := hfs
    pos := fun x hx => hpos x (hJN hx)
    inj := hainj.mono fun x hx => (hsub hx).1.2
    arg := ⟨j, ?_, fun x hx y hy hxy => by rw [hdiff x hx y hy hxy, hj]⟩ }⟩
  have := (div_eq_iff hχ.ne').1 hj
  have hP : period k = fullTurn * chi k := rfl
  rw [hP]
  linarith

variable {k s r t w : ℝ} {a u b v : Passage}

namespace Germ

theorem sJ (g : Germ k a u s r) : s ∈ g.J := mem_of_mem_nhds g.hJ

theorem ψr (g : Germ k a u s r) : g.ψ r = s := by
  have h := g.ψφ s g.sJ
  rwa [g.φs] at h

/-- The inverse germ. -/
def symm (g : Germ k a u s r) : Germ k u a r s where
  φ := g.ψ
  ψ := g.φ
  J := g.K
  K := g.J
  hJ := g.hK
  hK := g.hJ
  oJ := g.oK
  oK := g.oJ
  aI := g.uI
  ac := g.uc
  uI := g.aI
  uc := g.ac
  JI := g.KI
  KI := g.JI
  mφ := g.mψ
  mψ := g.mφ
  φψ := g.ψφ
  ψφ := g.φψ
  sφ := g.sψ
  sψ := g.sφ
  cφ := g.cψ
  cψ := g.cφ
  φs := g.ψr
  pos y hy := by rw [← g.pos _ (g.mψ hy), g.φψ y hy]
  inj y hy z hz h := by
    have e : ∀ y ∈ g.K, u.pos y = a.pos (g.ψ y) := fun y hy => by
      rw [← g.pos _ (g.mψ hy), g.φψ y hy]
    rw [e y hy, e z hz] at h
    rw [← g.φψ y hy, ← g.φψ z hz, g.inj (g.mψ hy) (g.mψ hz) h]
  arg := by
    obtain ⟨j, ho, ha⟩ := g.arg
    refine ⟨-j, by push_cast; linarith, fun x hx y hy hxy => ?_⟩
    have := ha _ (g.mψ hx) _ (g.mψ hy) (g.sψ hx hy hxy)
    rw [g.φψ x hx, g.φψ y hy] at this
    push_cast
    linarith

theorem off (g : Germ k a u s r) {x y : ℝ} (hx : x ∈ g.J) (hy : y ∈ g.J) (hxy : x < y) :
    a.offset + chi k * a.arg x y = u.offset + chi k * u.arg (g.φ x) (g.φ y) := by
  obtain ⟨j, ho, ha⟩ := g.arg
  have hP : period k = fullTurn * chi k := rfl
  rw [ha x hx y hy hxy, ho, hP]
  ring

/-- Interior points go to interior points. -/
theorem image_mem_nhds (g : Germ k a u s r) {x : ℝ} (hx : g.J ∈ 𝓝 x) : g.K ∈ 𝓝 (g.φ x) := by
  obtain ⟨l, h, ⟨hl, hh⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hx
  obtain ⟨p, hp1, hp2⟩ := exists_between hl
  obtain ⟨q, hq1, hq2⟩ := exists_between hh
  have hxJ : x ∈ g.J := mem_of_mem_nhds hx
  have hpJ : p ∈ g.J := hsub ⟨hp1, hp2.trans hh⟩
  have hqJ : q ∈ g.J := hsub ⟨hl.trans hq1, hq2⟩
  exact mem_of_superset (Icc_mem_nhds (g.sφ hpJ hxJ hp2) (g.sφ hxJ hqJ hq1))
    (g.oK.out (g.mφ hpJ) (g.mφ hqJ))

theorem continuousAt_φ (g : Germ k a u s r) {x : ℝ} (hx : g.J ∈ 𝓝 x) : ContinuousAt g.φ x :=
  g.cφ.continuousAt hx

theorem continuousAt_ψ (g : Germ k a u s r) {y : ℝ} (hy : g.K ∈ 𝓝 y) : ContinuousAt g.ψ y :=
  g.cψ.continuousAt hy

theorem mem_uIcc_I (g : Germ k a u s r) {p x : ℝ} (hp : p ∈ a.I) (hx : x ∈ a.I) {l : ℝ}
    (hl : l ∈ I) : p + (x - p) * l ∈ a.I := by
  refine g.aI.uIcc_subset hp hx ?_
  rw [mem_uIcc]
  rcases le_total p x with h | h
  · exact Or.inl ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
  · exact Or.inr ⟨by nlinarith [hl.2], by nlinarith [hl.1]⟩

theorem continuousOn_line (g : Germ k a u s r) {p x : ℝ} (hp : p ∈ a.I) (hx : x ∈ a.I) :
    ContinuousOn (fun l => pt (a.pos (p + (x - p) * l))) I :=
  OnePoint.continuous_coe.comp_continuousOn (g.ac.comp
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    fun _ hl => g.mem_uIcc_I hp hx hl)

/-- Pieces inside the germ are the same curves. -/
theorem piece_eq (g : Germ k a u s r) {x y : ℝ} (hx : x ∈ g.J) (hy : y ∈ g.J) (hne : x ≠ y) :
    a.piece x y = u.piece (g.φ x) (g.φ y) := by
  have hmem : ∀ l ∈ I, x + (y - x) * l ∈ g.J := fun l hl => by
    refine g.oJ.uIcc_subset hx hy ?_
    rw [mem_uIcc]
    rcases le_total x y with h | h
    · exact Or.inl ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
    · exact Or.inr ⟨by nlinarith [hl.2], by nlinarith [hl.1]⟩
  have hφne : g.φ y - g.φ x ≠ 0 := sub_ne_zero.2 fun e => hne (g.sφ.injOn hy hx e).symm
  set θ : ℝ → ℝ := fun l => (g.φ (x + (y - x) * l) - g.φ x) / (g.φ y - g.φ x) with hθ
  have h0 : θ 0 = 0 := by simp [hθ]
  have h1 : θ 1 = 1 := by
    have : x + (y - x) * 1 = y := by ring
    simp only [hθ, this]
    exact div_self hφne
  have hθm : MonotoneOn θ I := by
    intro l hl m hm hlm
    rcases lt_or_gt_of_ne hne with h | h
    · have hd : 0 < g.φ y - g.φ x := sub_pos.2 (g.sφ hx hy h)
      have : g.φ (x + (y - x) * l) ≤ g.φ (x + (y - x) * m) :=
        g.sφ.monotoneOn (hmem l hl) (hmem m hm) (by nlinarith)
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    · have hd : g.φ y - g.φ x < 0 := sub_neg.2 (g.sφ hy hx h)
      have : g.φ (x + (y - x) * m) ≤ g.φ (x + (y - x) * l) :=
        g.sφ.monotoneOn (hmem m hm) (hmem l hl) (by nlinarith)
      exact div_le_div_of_nonpos_of_le hd.le (by linarith)
  have hθc : ContinuousOn θ I :=
    ((g.cφ.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      hmem).sub continuousOn_const).div_const _
  have hmap : ∀ l ∈ I, θ l ∈ I := fun l hl =>
    ⟨h0 ▸ hθm ⟨le_rfl, zero_le_one⟩ hl hl.1, h1 ▸ hθm hl ⟨zero_le_one, le_rfl⟩ hl.2⟩
  have hG := g.symm.continuousOn_line (p := g.φ x) (x := g.φ y) (g.KI (g.mφ hx))
    (g.KI (g.mφ hy))
  change ContinuousOn (fun l => pt (u.pos (g.φ x + (g.φ y - g.φ x) * l))) I at hG
  unfold Passage.piece
  rw [← IGBlueprint.Lib.N5_2.ofFun_comp hG hmap hθc hθm h0 h1]
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun l hl => ?_
  have e : g.φ x + (g.φ y - g.φ x) * θ l = g.φ (x + (y - x) * l) := by
    simp only [hθ]
    rw [mul_div_cancel₀ _ hφne]
    ring
  show pt _ = pt (u.pos (g.φ x + (g.φ y - g.φ x) * θ l))
  rw [e, g.pos _ (hmem l hl)]

theorem piece_rev (g : Germ k a u s r) {p x : ℝ} (hp : p ∈ a.I) (hx : x ∈ a.I) :
    (a.piece p x).rev = a.piece x p := by
  unfold Passage.piece
  rw [ofFun_reverse (g.continuousOn_line hp hx)]
  refine IGBlueprint.Lib.N5_2.ofFun_congr fun l _ => ?_
  show pt (a.pos (p + (x - p) * (1 - l))) = pt (a.pos (x + (p - x) * l))
  congr 2
  ring

/-- A shared piece starting at interior points may be cut to lie inside both germs. -/
theorem trim (g : Germ k a u s r) (h : Germ k b v t w) {p q x y σ τ : ℝ} (hp : g.J ∈ 𝓝 p)
    (hq : h.J ∈ 𝓝 q) (hx : x ∈ a.I) (hy : y ∈ b.I) (hσ : 0 < σ * (x - p))
    (hτ : 0 < τ * (y - q)) (he : a.piece p x = b.piece q y) :
    ∃ x1 y1 : ℝ, 0 < σ * (x1 - p) ∧ σ * (x1 - p) ≤ σ * (x - p) ∧ 0 < τ * (y1 - q) ∧
      τ * (y1 - q) ≤ τ * (y - q) ∧ (∀ z ∈ uIcc p x1, g.J ∈ 𝓝 z) ∧
      (∀ z ∈ uIcc q y1, h.J ∈ 𝓝 z) ∧ a.piece p x1 = b.piece q y1 := by
  have hxp : x - p ≠ 0 := fun e => by simp [e] at hσ
  have hyq : y - q ≠ 0 := fun e => by simp [e] at hτ
  obtain ⟨ρ, hρ, hρJ⟩ := Metric.eventually_nhds_iff.1 (eventually_mem_nhds_iff.2 hp)
  obtain ⟨ρ', hρ', hρJ'⟩ := Metric.eventually_nhds_iff.1 (eventually_mem_nhds_iff.2 hq)
  set c := min 1 (min (ρ / (2 * |x - p|)) (ρ' / (2 * |y - q|))) with hc
  have hxa : 0 < |x - p| := abs_pos.2 hxp
  have hya : 0 < |y - q| := abs_pos.2 hyq
  have hc0 : 0 < c := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  have near : ∀ {p x ρ : ℝ}, x - p ≠ 0 → 0 < ρ → c ≤ ρ / (2 * |x - p|) →
      ∀ l ∈ Icc (0 : ℝ) c, ∀ z ∈ uIcc p (p + (x - p) * l), dist z p < ρ := by
    intro p x ρ hxp hρ hcρ l hl z hz
    have hxa : 0 < |x - p| := abs_pos.2 hxp
    have h1 : |z - p| ≤ |(p + (x - p) * l) - p| := abs_sub_left_of_mem_uIcc hz
    have h2 : |(p + (x - p) * l) - p| = |x - p| * l := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hl.1]
    have h3 : |x - p| * l ≤ |x - p| * (ρ / (2 * |x - p|)) :=
      mul_le_mul_of_nonneg_left (hl.2.trans hcρ) hxa.le
    have h4 : |x - p| * (ρ / (2 * |x - p|)) = ρ / 2 := by field_simp
    rw [Real.dist_eq]
    linarith
  have hcx : c ≤ ρ / (2 * |x - p|) := (min_le_right _ _).trans (min_le_left _ _)
  have hcy : c ≤ ρ' / (2 * |y - q|) := (min_le_right _ _).trans (min_le_right _ _)
  have inj : ∀ {a u : Passage} {k s r : ℝ} (g : Germ k a u s r) {p x ρ : ℝ}, x - p ≠ 0 →
      0 < ρ → c ≤ ρ / (2 * |x - p|) → (∀ ⦃z : ℝ⦄, dist z p < ρ → g.J ∈ 𝓝 z) →
      InjOn (fun l => pt (a.pos (p + (x - p) * l))) (Icc 0 c) := by
    intro a u k s r g p x ρ hxp hρ hcρ hρJ l hl m hm e
    have mem : ∀ l ∈ Icc (0 : ℝ) c, p + (x - p) * l ∈ g.J := fun l hl =>
      mem_of_mem_nhds (hρJ (near hxp hρ hcρ l hl _ right_mem_uIcc))
    have := g.inj (mem l hl) (mem m hm) (OnePoint.coe_injective e)
    exact mul_left_cancel₀ hxp (add_left_cancel this)
  have hpa : p ∈ a.I := g.JI (mem_of_mem_nhds hp)
  have hqb : q ∈ b.I := h.JI (mem_of_mem_nhds hq)
  obtain ⟨l, hl, m, hm, e⟩ := exists_initial_match (g.continuousOn_line hpa hx)
    (h.continuousOn_line hqb hy) he hc0 hc1 (inj g hxp hρ hcx hρJ) (inj h hyq hρ' hcy hρJ')
  have cut : ∀ (a : Passage) (p x l : ℝ),
      Curve.ofFun (fun z => pt (a.pos (p + (x - p) * (l * z)))) = a.piece p (p + (x - p) * l) := by
    intro a p x l
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun z _ => ?_
    show pt (a.pos (p + (x - p) * (l * z))) = pt (a.pos (p + (p + (x - p) * l - p) * z))
    congr 2
    ring
  have sg : ∀ {σ p x l : ℝ}, 0 < σ * (x - p) → l ∈ Ioc 0 c →
      0 < σ * (p + (x - p) * l - p) ∧ σ * (p + (x - p) * l - p) ≤ σ * (x - p) := by
    intro σ p x l hσ hl
    have e : σ * (p + (x - p) * l - p) = σ * (x - p) * l := by ring
    rw [e]
    exact ⟨mul_pos hσ hl.1, mul_le_of_le_one_right hσ.le (hl.2.trans hc1)⟩
  refine ⟨p + (x - p) * l, q + (y - q) * m, (sg hσ hl).1, (sg hσ hl).2, (sg hτ hm).1,
    (sg hτ hm).2, fun z hz => hρJ (near hxp hρ hcx l ⟨hl.1.le, hl.2⟩ z hz),
    fun z hz => hρJ' (near hyq hρ' hcy m ⟨hm.1.le, hm.2⟩ z hz), ?_⟩
  rw [← cut, ← cut]
  exact e

end Germ

end IGBlueprint.Lib.N27_5
