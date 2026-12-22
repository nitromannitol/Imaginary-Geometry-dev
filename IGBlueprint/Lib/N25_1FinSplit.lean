import IGBlueprint.Lib.N25_1FinSp

/-!
# Node 25.1: splitting a pairing at a closed set

Let `T` be closed and let `S` contain a uniform neighbourhood of `T`. The part of a pairing that
is orthogonal to `rg (U \ T)` is a limit of pairings with tests supported in `U ∩ S`. This is the
Markov property in Hilbert-space form, for the plane (`split_plane`, mean-zero tests) and for an
admissible window (`split_proper`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped Real RealInnerProductSpace

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovGermVer LQGMetric.MarkovGauss LQGMetric.MarkovZB
  LQGMetric.MarkovHarm LQGMetric.MarkovExt LQGMetric.MarkovNorm LQGMetric.MarkovGerm
  LQGMetric.Blueprint QuantumZipper QuantumZipper.K3
  N30_2CompletedMultiplier N30_2LocalEnergySpace N30_2PlanarSquare

/-- The complement of a closed set inside a window. -/
def off (U : Opens ℂ) (T : Set ℂ) (hT : IsClosed T) : Opens ℂ :=
  U ⊓ ⟨Tᶜ, hT.isOpen_compl⟩

theorem coe_off (U : Opens ℂ) {T : Set ℂ} (hT : IsClosed T) :
    (off U T hT : Set ℂ) = (U : Set ℂ) \ T := rfl

theorem off_le (U : Opens ℂ) {T : Set ℂ} (hT : IsClosed T) : off U T hT ≤ U := inf_le_left

theorem mem_span_or {S : Submodule ℝ HH} {y : HH} {W : Opens ℂ}
    (hS : IsClosed (S : Set HH)) (hy : ∀ b ∈ rg W, ⟪b, y⟫ = 0)
    (h : ∀ w : HH, w = y - S.starProjection y → (∀ u ∈ S, ⟪u, w⟫ = 0) → w ∈ rg W) : y ∈ S := by
  have : CompleteSpace S := hS.completeSpace_coe
  set w := y - S.starProjection y with hw
  have hwS := S.sub_starProjection_mem_orthogonal y
  have hwS' : ∀ u ∈ S, ⟪u, w⟫ = 0 := (Submodule.mem_orthogonal S w).1 hwS
  have hwR := h w hw hwS'
  have h0 : ⟪w, w⟫ = 0 := by
    have e : ⟪w, w⟫ = ⟪w, y⟫ - ⟪w, S.starProjection y⟫ := by rw [← inner_sub_right]
    rw [e, hy w hwR, real_inner_comm, hwS' _ (S.starProjection_apply_mem y), sub_zero]
  have h0' : w = 0 := inner_self_eq_zero.1 h0
  rw [sub_eq_zero.1 h0']
  exact S.starProjection_apply_mem y

/-- **Splitting in the plane.** -/
theorem split_plane {T : Set ℂ} (hT : IsClosed T) {ε : ℝ} (hε : 0 < ε) {S : Set ℂ}
    (hTS : thickening ε T ⊆ S) (hne : (interior T).Nonempty) (hW : ZBAdmissible (off ⊤ T hT))
    (φ : TestC0) : pr φ - rv (off ⊤ T hT) φ.1 ∈
      closure (pr '' {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ S}) := by
  set V := off ⊤ T hT with hV
  have hVc : (V : Set ℂ)ᶜ = T := by
    show (((⊤ : Opens ℂ) : Set ℂ) ∩ Tᶜ)ᶜ = T
    simp
  obtain ⟨z, hz⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  let β : ContDiffBump z := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hρK : tsupport (β.normed volume) ⊆ T := by
    rw [β.tsupport_normed_eq]
    exact ((Metric.closedBall_subset_ball (by simp [β]; linarith)).trans hball).trans
      interior_subset
  obtain ⟨lam, M, h1, h2, h3, h4, h5⟩ := N22_1Fin.exists_trunc hgm β.contDiff_normed
    β.hasCompactSupport_normed β.integral_normed
  set y := pr φ - rv V φ.1 with hy
  have hyR : ∀ b ∈ rg V, ⟪b, y⟫ = 0 := fun b hb => by
    rw [hy, real_inner_comm, inner_sub_left, inner_pr_of_mem hW φ hb, sub_self]
  have hyT : y ∈ rg ⊤ := sub_mem (pr_mem φ) (rg_mono le_top (rv_mem V φ.1))
  have hyS : y ∈ germSpan hgm.1 (nbhdO ε (V : Set ℂ)ᶜ) := by
    have hcl : IsClosed (germSpan hgm.1 (nbhdO ε (V : Set ℂ)ᶜ) : Set HH) :=
      Submodule.isClosed_topologicalClosure _
    refine mem_span_or hcl hyR fun w hw hwS => ?_
    have hle : germSpan hgm.1 (nbhdO ε (V : Set ℂ)ᶜ) ≤ rg ⊤ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (isClosed_rg ⊤)
      rintro _ ⟨χ, -, rfl⟩
      exact pr_mem χ
    have : CompleteSpace (germSpan hgm.1 (nbhdO ε (V : Set ℂ)ᶜ)) := hcl.completeSpace_coe
    have hwT : w ∈ rg ⊤ := by
      rw [hw]; exact sub_mem hyT (hle (Submodule.starProjection_apply_mem _ y))
    obtain ⟨v, hv⟩ := hwT
    have hv' : cmIso hgm.1 ⊤ v = w := hv
    show w ∈ Set.range (cmIso hgm.1 V)
    rw [← hv']
    refine mem_range_cmIso_of_orth_trunc hgm hε v (fun u hu => ?_) β.contDiff_normed
      β.hasCompactSupport_normed ?_ β.integral_normed h1 h2 h3 h4 h5
    · rw [hv']; exact hwS u hu
    · rw [hVc]; exact hρK.trans (Metric.self_subset_thickening hε T)
  have hyS' : y ∈ closure ((Submodule.span ℝ ((fun χ : TestC0 =>
      (memLp_pair hgm.1 χ).toLp (pairProc gm χ)) ''
      {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ (nbhdO ε (V : Set ℂ)ᶜ : Set ℂ)}) :
      Submodule ℝ HH) : Set HH) := by
    rw [← Submodule.topologicalClosure_coe]; exact hyS
  refine closure_mono (fun v hv => ?_) hyS'
  obtain ⟨χ, hχ, hχe⟩ := N22_1Fin.exists_of_mem_span hgm.1 hv
  refine ⟨χ, hχ.trans ?_, hχe⟩
  rw [hVc]; exact hTS

/-! ### Cut-offs -/

/-- A smooth function equal to one near `T`, supported in `S`, with compactly supported
gradient. -/
theorem exists_cut {T : Set ℂ} {ε : ℝ} (hε : 0 < ε) {S : Set ℂ} (hTS : thickening ε T ⊆ S)
    (hb : Bornology.IsBounded T ∨ Bornology.IsBounded Tᶜ) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ z, |ψ z| ≤ 1) ∧
      tsupport ψ ⊆ S ∧ (∀ z ∈ thickening (ε / 3) T, ψ z = 1) ∧ HasCompactSupport (fderiv ℝ ψ) := by
  obtain ⟨ψ, hs, hr, hsupp, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (s := thickening (ε / 2) T) (t := cthickening (ε / 3) T) isOpen_thickening
    isClosed_cthickening (cthickening_subset_thickening' (by linarith) (by linarith) T)
  have hr' : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z => hr ⟨z, rfl⟩
  have ht : tsupport ψ ⊆ cthickening (ε / 2) T := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening _ _
  have h1' : ∀ z ∈ thickening (ε / 3) T, ψ z = 1 := fun z hz =>
    (h1 z).1 (thickening_subset_cthickening _ _ hz)
  refine ⟨ψ, hs, fun z => abs_le.2 ⟨by linarith [(hr' z).1], (hr' z).2⟩,
    (ht.trans (cthickening_subset_thickening' (by linarith) (by linarith) T)).trans hTS, h1', ?_⟩
  rcases hb with hb | hb
  · have hc : HasCompactSupport ψ :=
      (hb.cthickening (δ := ε / 2)).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
        (ht.trans subset_closure)
    exact hc.fderiv (𝕜 := ℝ)
  · refine hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro z hz hzT
    refine hz ?_
    have h : ψ =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_thickening.mem_nhds
        (self_subset_thickening (δ := ε / 3) (by positivity) T hzT)] with x hx using h1' x hx
    rw [h.fderiv_eq]; simp

theorem exists_meshSquare {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∃ l : ℝ, 0 < l ∧ K ⊆ meshSquare (-l / 2) (-l / 2) l := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℂ)
  refine ⟨2 * |R| + 2, by positivity, fun z hz => ?_⟩
  have h := mem_closedBall_zero_iff.1 (hR hz)
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans (h.trans (le_abs_self R)))
  have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans (h.trans (le_abs_self R)))
  show (z.re, z.im) ∈ (Ioc (-(2 * |R| + 2) / 2) (-(2 * |R| + 2) / 2 + (2 * |R| + 2))) ×ˢ
    (Ioc (-(2 * |R| + 2) / 2) (-(2 * |R| + 2) / 2 + (2 * |R| + 2)))
  simp only [mem_prod, mem_Ioc]
  constructor <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem exists_of_mem_span_rv {U : Opens ℂ} (hU : ZBAdmissible U) {O : Set ℂ} {v : HH}
    (hv : v ∈ Submodule.span ℝ (rv U '' {χ : TestC | tsupport (χ : ℂ → ℝ) ⊆ O})) :
    v ∈ rv U '' {χ : TestC | tsupport (χ : ℂ → ℝ) ⊆ O} := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · show tsupport (fun _ : ℂ => (0 : ℝ)) ⊆ O
      simp
    · have := rv_smul hU 0 0
      rwa [zero_smul, zero_smul] at this
  | add x y _ _ hx hy =>
    obtain ⟨χ, hχ, rfl⟩ := hx
    obtain ⟨ψ, hψ, rfl⟩ := hy
    exact ⟨χ + ψ, (tsupport_add (χ : ℂ → ℝ) (ψ : ℂ → ℝ)).trans (union_subset hχ hψ),
      rv_add hU _ _⟩
  | smul c x _ hx =>
    obtain ⟨χ, hχ, rfl⟩ := hx
    exact ⟨c • χ, (closure_mono (Function.support_const_smul_subset c (χ : ℂ → ℝ))).trans hχ,
      rv_smul hU _ _⟩

/-- A vector of `rg U` whose pairings with all tests in `U ∩ S` vanish lies in `rg (U \ T)`. -/
theorem mem_rg_off {U : Opens ℂ} (hU : ZBAdmissible U) (hne : (U : Set ℂ).Nonempty) {T : Set ℂ}
    (hT : IsClosed T) {ε : ℝ} (hε : 0 < ε) {S : Set ℂ} (hTS : thickening ε T ⊆ S)
    (hb : Bornology.IsBounded T ∨ Bornology.IsBounded Tᶜ) {w : HH} (hw : w ∈ rg U)
    (h : ∀ χ : TestC, tsupport (χ : ℂ → ℝ) ⊆ (U : Set ℂ) ∩ S → ⟪rv U χ, w⟫ = 0) :
    w ∈ rg (off U T hT) := by
  obtain ⟨ψ, hψ, hψ1, hψS, hψT, hψc⟩ := exists_cut hε hTS hb
  obtain ⟨β, hβ, hβ1⟩ := LQGMetric.HarmLoc.exists_unit_test U.isOpen hne
  let βU : TestOn U := ⟨β, β.contDiff, β.hasCompactSupport, hβ⟩
  obtain ⟨l, hl, hKl⟩ := exists_meshSquare (hψc.isCompact.isBounded.union
    β.hasCompactSupport.isCompact.isBounded)
  obtain ⟨L, hL⟩ := hψc.exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hsupp : ∀ z ∉ meshSquare (-l / 2) (-l / 2) l, fderiv ℝ ψ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun hz' => hz (hKl (Or.inl hz'))
  have hmul := mulGrad_gradLin hU hl βU (subset_union_right.trans hKl) hβ1 hψ zero_le_one hL0
    hψ1 hL hsupp
  obtain ⟨u, rfl⟩ := hw
  obtain ⟨g, hg, hgu⟩ := mem_closure_iff_seq_limit.1 (denseRange_gradLin (U := U) u)
  choose f hf using hg
  set I := cmIso hgm.1 U with hI
  have hIg : ∀ k : zsSub (U : Set ℂ), I (gradLin U k) = gd (up k) := fun k => cmIso_gradLin _ _ k
  -- the multiplier kills the vector
  have hzero : I (mulGrad U ψ hψ u) = 0 := by
    refine eq_of_inner_gd (W := U) ⟨_, rfl⟩ (zero_mem _) fun k => ?_
    rw [inner_zero_left, ← rv_lap hU k, real_inner_comm]
    set φ := cmTest (zsTest k.2) with hφ
    have hφU : tsupport (φ : ℂ → ℝ) ⊆ U := (tsupport_cmTest_subset k.2).trans k.2.2.2
    let φψ : TestC := ⟨fun x => φ x * ψ x, φ.contDiff.mul hψ, φ.hasCompactSupport.mul_right,
      subset_univ _⟩
    have h0 : ⟪rv U φψ, I u⟫ = 0 := h φψ (subset_inter
      (tsupport_mul_subset_left.trans hφU) (tsupport_mul_subset_right.trans hψS))
    have h1 : Tendsto (fun n => ⟪rv U φψ, I (gradLin U (f n))⟫) atTop (𝓝 ⟪rv U φψ, I u⟫) := by
      refine tendsto_const_nhds.inner (((I.continuous.tendsto u).comp hgu).congr fun n => ?_)
      rw [Function.comp_apply, hf]
    have h2 : Tendsto (fun n => ⟪rv U φ, I (mulGrad U ψ hψ (gradLin U (f n)))⟫) atTop
        (𝓝 ⟪rv U φ, I (mulGrad U ψ hψ u)⟫) := by
      refine tendsto_const_nhds.inner ((((I.continuous.comp
        (mulGrad U ψ hψ).continuous).tendsto u).comp hgu).congr fun n => ?_)
      simp only [Function.comp_apply, hf]
    rw [← h0]
    refine tendsto_nhds_unique h2 (h1.congr fun n => ?_)
    rw [hmul, hIg, hIg, inner_rv_gd hU, inner_rv_gd hU]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show φ x * ψ x * (f n).1 x = φ x * (ψ x * (f n).1 x)
    ring
  have hlim : Tendsto (fun n => I (gradLin U (f n)) - I (mulGrad U ψ hψ (gradLin U (f n)))) atTop
      (𝓝 (I u)) := by
    have h1 : Tendsto (fun n => I (g n) - I (mulGrad U ψ hψ (g n))) atTop
        (𝓝 (I u - I (mulGrad U ψ hψ u))) :=
      ((I.continuous.tendsto u).comp hgu).sub
        (((I.continuous.comp (mulGrad U ψ hψ).continuous).tendsto u).comp hgu)
    rw [hzero, sub_zero] at h1
    exact h1.congr fun n => by rw [hf]
  refine (isClosed_rg _).mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have hmem : (f n - testMul U ψ hψ (f n)).1 ∈ zeroSpace (off U T hT : Set ℂ) := by
    refine ⟨(f n - testMul U ψ hψ (f n)).2.1, (f n - testMul U ψ hψ (f n)).2.2.1, ?_⟩
    rw [coe_off]
    refine subset_sdiff.2 ⟨(f n - testMul U ψ hψ (f n)).2.2.2, ?_⟩
    refine disjoint_left.2 fun x hx hxT => ?_
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [isOpen_thickening.mem_nhds
      (self_subset_thickening (δ := ε / 3) (by positivity) T hxT)] with x hx
    show (f n).1 x - ψ x * (f n).1 x = 0
    rw [hψT x hx]; ring
  have e : I (gradLin U (f n)) - I (mulGrad U ψ hψ (gradLin U (f n))) =
      gd (up (W := (off U T hT : Set ℂ)) ⟨_, hmem⟩) := by
    rw [hmul, ← map_sub, ← map_sub, hIg]; rfl
  rw [e]
  exact gd_mem _

/-- **Splitting in an admissible window.** -/
theorem split_proper {U : Opens ℂ} (hU : ZBAdmissible U) {T : Set ℂ}
    (hT : IsClosed T) {ε : ℝ} (hε : 0 < ε) {S : Set ℂ} (hTS : thickening ε T ⊆ S)
    (hb : Bornology.IsBounded T ∨ Bornology.IsBounded Tᶜ) (φ : TestC) :
    rv U φ - rv (off U T hT) φ ∈
      closure (rv U '' {χ : TestC | tsupport (χ : ℂ → ℝ) ⊆ (U : Set ℂ) ∩ S}) := by
  set A := {χ : TestC | tsupport (χ : ℂ → ℝ) ⊆ (U : Set ℂ) ∩ S} with hA
  set y := rv U φ - rv (off U T hT) φ with hy
  have hyU : y ∈ rg U := sub_mem (rv_mem _ _) (rg_mono (off_le U hT) (rv_mem _ _))
  set N := (Submodule.span ℝ (rv U '' A)).topologicalClosure with hN
  have hsub : y ∈ N := by
    by_cases hne : (U : Set ℂ).Nonempty
    · refine mem_span_or (W := off U T hT) (Submodule.isClosed_topologicalClosure _)
        (fun b hb => ?_) fun w hw hwS => ?_
      · rw [hy, real_inner_comm, inner_sub_left, inner_rv_of_le (off_le U hT) hU φ hb, sub_self]
      · have hle : N ≤ rg U := by
          refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (isClosed_rg U)
          rintro _ ⟨χ, -, rfl⟩
          exact rv_mem _ _
        have : CompleteSpace N := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
        refine mem_rg_off hU hne hT hε hTS hb
          (by rw [hw]; exact sub_mem hyU (hle (Submodule.starProjection_apply_mem _ y)))
          fun χ hχ => hwS _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ, hχ, rfl⟩))
    · have : y = 0 := eq_of_inner_gd hyU (zero_mem _) fun f => by
        have h1 : up f = 0 := Subtype.ext (funext fun x => image_eq_zero_of_notMem_tsupport
          fun hx => hne ⟨x, f.2.2.2 hx⟩)
        rw [h1, map_zero, inner_zero_right, inner_zero_right]
      rw [this]; exact zero_mem _
  rw [hN, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hsub
  exact closure_mono (fun v hv => exists_of_mem_span_rv hU hv) hsub

end IGBlueprint.Lib.N25_1Fin
