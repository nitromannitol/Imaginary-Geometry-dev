import IGBlueprint.Lib.N61_4FinDefs
import IGBlueprint.Lib.N43_4FinClk
import IGBlueprint.Lib.N43_1FinTrk

/-!
# Node 61.4, step 1: from an equal piece of two curves to a first visit

`germ_core`: `M` is the image of the code of a ray up to a stage, `B` is a simple curve, and a piece of `M` is a piece of `B`. If the
ray has not met this piece before, then it runs through all points of `B` near an inner point of the piece, at the time of its first
visit of the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint
open IGBlueprint.Lib.N43_4Fin (Clock mem0 mem1)
open IGBlueprint.Lib.N43_1Fin (Trk)
open IGBlueprint.Lib.N30_1PrefixParts (prefixParam continuousOn_prefixParam)

local notation "𝕀" => unitInterval

/-- **Every curve given by a function has a clock.** -/
theorem clock_all {γ : ℝ → Sph} (hγ : ContinuousOn γ 𝕀) : ∃ φ, Clock (Curve.ofFun γ) γ φ := by
  obtain ⟨φ, h1, h2, h3⟩ := N5_2Fin.exists_clock hγ
  have hs : ∀ x : 𝕀, projIcc (0 : ℝ) 1 zero_le_one x = x := fun x => projIcc_val _ x
  refine ⟨fun x => φ (projIcc 0 1 zero_le_one x), ?_, fun x y hxy => h1 (monotone_projIcc _ hxy), ?_, ?_, fun x hx => ?_⟩
  · exact continuous_subtype_val.comp ((h1.continuous_of_surjective h2).comp continuous_projIcc)
  · obtain ⟨u, hu⟩ := h2 0
    have h4 := h1 (show (0 : 𝕀) ≤ u from u.2.1)
    rw [hu] at h4
    show ((φ (projIcc 0 1 zero_le_one 0) : 𝕀) : ℝ) = 0
    rw [projIcc_left, show φ ⟨0, _⟩ = φ 0 from rfl, le_antisymm h4 (φ 0).2.1]; rfl
  · obtain ⟨u, hu⟩ := h2 1
    have h4 := h1 (show u ≤ (1 : 𝕀) from u.2.2)
    rw [hu] at h4
    show ((φ (projIcc 0 1 zero_le_one 1) : 𝕀) : ℝ) = 1
    rw [projIcc_right, show φ ⟨1, _⟩ = φ 1 from rfl, le_antisymm (φ 1).2.2 h4]
  · show (Curve.ofFun γ).run (φ (projIcc 0 1 zero_le_one x)) = γ x
    rw [projIcc_of_mem _ hx, h3]

theorem lin_mem {r t u : ℝ} (hrt : r ≤ t) (hu : u ∈ 𝕀) : r + (t - r) * u ∈ Icc r t :=
  ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩

theorem lin_surj {r t y : ℝ} (hrt : r < t) (hy : y ∈ Icc r t) : ∃ u ∈ 𝕀, r + (t - r) * u = y :=
  ⟨(y - r) / (t - r), ⟨div_nonneg (by linarith [hy.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hy.2])⟩, by
    have : t - r ≠ 0 := by linarith
    field_simp; ring⟩

/-- The clock of a part. -/
theorem part_clock (c : Curve) {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ 1) :
    ∃ φ, Clock (c.part r t) (fun u => c.run (r + (t - r) * u)) φ := by
  refine clock_all ((N5_2Fin.continuousOn_run c).comp (by fun_prop) fun u hu => ?_)
  have := lin_mem hrt hu
  exact ⟨hr.trans this.1, this.2.trans ht⟩

/-- **From an equal piece to the first visit.** -/
theorem germ_core {β : ℝ → ℂ} {z e : ℂ} {T : ℝ} (hβ : Trk β z T) {f : SphereMap} (hf : ContinuousOn f (closure half))
    (hi : InjOn f (closure half)) (hG : ∀ τ ≤ T, pt (β τ) ∈ closure half) (hz : pt z ∈ closure half)
    {B : Curve} (hB : B.Simple) {F : Set Sph} (hF : F ⊆ closure half) (hBF : B.trace = f '' F) {p q r t x₀ : ℝ} (hp : 0 ≤ p)
    (hq : q ≤ 1) (hr : 0 ≤ r) (hrt : r < t) (ht : t ≤ 1) (heq : (hβ.crv.map f).part r t = B.part p q)
    (hfr : ∀ y ∈ Ico 0 r, (hβ.crv.map f).run y ∉ (B.part p q).trace) (hx₀ : x₀ ∈ Ioo p q) (hex : B.run x₀ = f (pt e))
    (he : pt e ∈ closure half) (hloc : ∀ τ < T, ∀ᶠ τ' in 𝓝[>] τ, β τ' ≠ β τ) :
    e ≠ z ∧ ∃ τ < T, β τ = e ∧ (∀ τ' < τ, β τ' ≠ e) ∧ (∃ N ∈ 𝓝 τ, β '' N ⊆ {w | pt w ∈ F}) ∧
      ∀ N ∈ 𝓝 τ, ∃ O ∈ 𝓝 e, {w | pt w ∈ F} ∩ O ⊆ β '' N := by
  have hpq : p < q := hx₀.1.trans hx₀.2
  set M := hβ.crv.map f with hM
  set P : ℝ → ℂ := prefixParam β z T with hP
  have hPc : ContinuousOn P 𝕀 := continuousOn_prefixParam hβ.cont hβ.bot
  have hP0 : P 0 = z := by simp [hP, prefixParam]
  have hPp : ∀ x, 0 < x → P x = β (T + Real.log x) := fun x hx => by simp only [hP, prefixParam]; rw [ite_eq_right (not_le.2 hx)]
  have hlog : ∀ x ∈ 𝕀, 0 < x → T + Real.log x ≤ T := fun x hx _ => by linarith [Real.log_nonpos hx.1 hx.2]
  have hPcl : ∀ x ∈ 𝕀, pt (P x) ∈ closure half := fun x hx => by
    rcases hx.1.eq_or_lt with h | h
    · rw [← h, hP0]; exact hz
    · rw [hPp x h]; exact hG _ (hlog x hx h)
  -- the clock of the image of the code
  obtain ⟨χ, hχ⟩ : ∃ χ, Clock M (fun x => f (pt (P x))) χ := by
    have h1 : hβ.crv = Curve.ofFun (fun x => pt (P x)) := by
      rw [N1_2.ofFun_eq_ofRaw (q := hβ.raw) fun _ => rfl]; rfl
    obtain ⟨φ, h2⟩ := clock_all (γ := fun x => pt (P x)) (OnePoint.continuous_coe.comp_continuousOn hPc)
    have h3 : ContinuousOn (f ∘ hβ.crv.run) 𝕀 := hf.comp (N5_2Fin.continuousOn_run _) fun u hu => by
      rw [h1]
      obtain ⟨x, hx, rfl⟩ := h2.surj hu
      rw [h2.run x hx]; exact hPcl x hx
    obtain ⟨ψ, h4⟩ := clock_all h3
    refine ⟨ψ ∘ φ, h4.cont.comp h2.cont, h4.mono.comp h2.mono, by simp [h2.zero, h4.zero], by simp [h2.one, h4.one], fun x hx => ?_⟩
    show (Curve.ofFun (f ∘ hβ.crv.run)).run (ψ (φ x)) = _
    rw [h4.run _ (h2.mem hx)]
    show f (hβ.crv.run (φ x)) = _
    rw [h1, h2.run x hx]
  have hMf : ∀ x ∈ 𝕀, ∀ w, pt w ∈ closure half → M.run (χ x) = f (pt w) → P x = w := fun x hx w hw h => by
    rw [hχ.run x hx] at h
    exact OnePoint.coe_injective (hi (hPcl x hx) hw h)
  -- the common piece
  obtain ⟨φM, cM⟩ := part_clock M hr hrt.le ht
  obtain ⟨φB, cB⟩ := part_clock B hp hpq.le hq
  rw [heq] at cM
  have hsub : ∀ y ∈ Icc r t, y ∈ 𝕀 := fun y hy => ⟨hr.trans hy.1, hy.2.trans ht⟩
  have hsubB : ∀ y ∈ Icc p q, y ∈ 𝕀 := fun y hy => ⟨hp.trans hy.1, hy.2.trans hq⟩
  have hQi : (B.part p q).Simple := cB.simple fun u hu v hv h => by
    have h1 := hB (hsubB _ (lin_mem hpq.le hu)) (hsubB _ (lin_mem hpq.le hv)) h
    have h2 : q - p ≠ 0 := by linarith
    exact mul_left_cancel₀ h2 (by linarith)
  have tB : (B.part p q).trace = B.run '' Icc p q := N15_1.trace_part B hp hpq.le hq
  have tM : (B.part p q).trace = M.run '' Icc r t := by rw [← heq]; exact N15_1.trace_part M hr hrt.le ht
  have hstart : M.run r = B.run p := by
    have h1 := cM.run 0 mem0
    have h2 := cB.run 0 mem0
    rw [cM.zero] at h1
    rw [cB.zero, h1] at h2
    simpa using h2
  have hend : M.run t = B.run q := by
    have h1 := cM.run 1 mem1
    have h2 := cB.run 1 mem1
    rw [cM.one] at h1
    rw [cB.one, h1] at h2
    simpa using h2
  have hconst : ∀ y ∈ Icc r t, ∀ y' ∈ Icc r t, M.run y = M.run y' → ∀ y'' ∈ Icc y y', M.run y'' = M.run y := by
    intro y hy y' hy' h y'' hy''
    obtain ⟨u, hu, rfl⟩ := lin_surj hrt hy
    obtain ⟨u', hu', rfl⟩ := lin_surj hrt hy'
    obtain ⟨u'', hu'', rfl⟩ := lin_surj hrt ⟨hy.1.trans hy''.1, hy''.2.trans hy'.2⟩
    have h0 : 0 < t - r := by linarith
    have h1 : u ≤ u'' := le_of_mul_le_mul_left (by linarith [hy''.1]) h0
    have h2 : u'' ≤ u' := le_of_mul_le_mul_left (by linarith [hy''.2]) h0
    rw [← cM.run u hu, ← cM.run u' hu'] at h
    have h3 := hQi (cM.mem hu) (cM.mem hu') h
    have h4 : φM u'' = φM u := le_antisymm ((cM.mono h2).trans h3.ge) (cM.mono h1)
    rw [← cM.run u'' hu'', ← cM.run u hu, h4]
  have hx₀I := hsubB x₀ (Ioo_subset_Icc_self hx₀)
  have hQe : f (pt e) ∈ (B.part p q).trace := by rw [tB, ← hex]; exact ⟨x₀, Ioo_subset_Icc_self hx₀, rfl⟩
  have hpne : f (pt e) ≠ B.run p := fun h => hx₀.1.ne' (hB hx₀I (hsubB p ⟨le_rfl, hpq.le⟩) (hex.trans h))
  have hqne : f (pt e) ≠ B.run q := fun h => hx₀.2.ne (hB hx₀I (hsubB q ⟨hpq.le, le_rfl⟩) (hex.trans h))
  -- the first visit
  obtain ⟨x₂, hx₂, hPx₂, hχ₂⟩ : ∃ x ∈ 𝕀, P x = e ∧ χ x ∈ Icc r t := by
    rw [tM] at hQe
    obtain ⟨y, hy, h1⟩ := hQe
    obtain ⟨x, hx, rfl⟩ := hχ.surj (hsub y hy)
    exact ⟨x, hx, hMf x hx e he h1, hy⟩
  have hSc : IsCompact {x ∈ 𝕀 | P x = e} :=
    isCompact_Icc.of_isClosed_subset (hPc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := e))) fun x hx => hx.1
  obtain ⟨x₁, ⟨hx₁, hPx₁⟩, hmin⟩ := hSc.exists_isLeast ⟨x₂, hx₂, hPx₂⟩
  have hM₁ : M.run (χ x₁) = f (pt e) := by rw [hχ.run x₁ hx₁, hPx₁]
  have hge : r ≤ χ x₁ := by
    by_contra h
    exact hfr _ ⟨(hχ.mem hx₁).1, not_le.1 h⟩ (hM₁ ▸ hQe)
  have hle : χ x₁ ≤ t := (hχ.mono (hmin ⟨hx₂, hPx₂⟩)).trans hχ₂.2
  have hgt : r < χ x₁ := hge.lt_of_ne fun h => hpne (by rw [← hM₁, ← h, hstart])
  have hlt : χ x₁ < t := hle.lt_of_ne fun h => hqne (by rw [← hM₁, h, hend])
  have hx0 : 0 < x₁ := hx₁.1.lt_of_ne fun h => by
    rw [← h, hχ.zero] at hgt; linarith
  have hx1 : x₁ < 1 := hx₁.2.lt_of_ne fun h => by
    rw [h, hχ.one] at hlt; linarith
  have hez : e ≠ z := fun h => by
    have := hmin ⟨mem0, hP0.trans h.symm⟩
    linarith
  set τ := T + Real.log x₁ with hτ
  have hτT : τ < T := by have := Real.log_neg hx0 hx1; linarith
  have hexp : ∀ τ', Real.exp (τ' - T) = x₁ ↔ τ' = τ := fun τ' => by
    constructor
    · intro h; rw [hτ, ← h, Real.log_exp]; ring
    · rintro rfl; rw [hτ, add_sub_cancel_left, Real.exp_log hx0]
  have hPe : ∀ τ', P (Real.exp (τ' - T)) = β τ' := fun τ' => by
    rw [hPp _ (Real.exp_pos _), Real.log_exp]; congr 1; ring
  have hmem : ∀ τ' ≤ T, Real.exp (τ' - T) ∈ 𝕀 := fun τ' h => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hβτ : β τ = e := by rw [← hPe, (hexp τ).2 rfl]; exact hPx₁
  refine ⟨hez, τ, hτT, hβτ, fun τ' h1 h2 => ?_, ?_, fun N hN => ?_⟩
  · have h3 := hmin ⟨hmem τ' (h1.trans hτT).le, (hPe τ').trans h2⟩
    rw [← (hexp τ).2 rfl, Real.exp_le_exp] at h3
    linarith
  · -- the ray runs in the set
    have hc : ContinuousAt (fun τ' => χ (Real.exp (τ' - T))) τ :=
      (hχ.cont.comp (Real.continuous_exp.comp (continuous_id.sub continuous_const))).continuousAt
    have h1 : ∀ᶠ τ' in 𝓝 τ, χ (Real.exp (τ' - T)) ∈ Ioo r t := hc.eventually_mem (by
      show Ioo r t ∈ 𝓝 (χ (Real.exp (τ - T)))
      rw [(hexp τ).2 rfl]; exact Ioo_mem_nhds hgt hlt)
    refine ⟨_, inter_mem h1 (Iio_mem_nhds hτT), ?_⟩
    rintro _ ⟨τ', ⟨h2, h3⟩, rfl⟩
    have h4 := hmem τ' (le_of_lt h3)
    have h5 : M.run (χ (Real.exp (τ' - T))) ∈ B.trace := by
      have h6 : M.run (χ (Real.exp (τ' - T))) ∈ (B.part p q).trace := by rw [tM]; exact ⟨_, Ioo_subset_Icc_self h2, rfl⟩
      rw [tB] at h6
      obtain ⟨y, hy, h7⟩ := h6
      exact ⟨y, hsubB y hy, h7⟩
    rw [hBF] at h5
    obtain ⟨v, hv, h6⟩ := h5
    rw [hχ.run _ h4] at h6
    have h7 : v = pt (P (Real.exp (τ' - T))) := hi (hF hv) (hPcl _ h4) h6
    rw [hPe] at h7
    show pt (β τ') ∈ F
    exact h7 ▸ hv
  · -- all points of the set near the point are on the ray
    have hlogc : ContinuousAt (fun x => T + Real.log x) x₁ := continuousAt_const.add (Real.continuousAt_log hx0.ne')
    have hU : {x | 0 < x ∧ T + Real.log x ∈ N} ∈ 𝓝 x₁ := inter_mem (Ioi_mem_nhds hx0) (hlogc.preimage_mem_nhds hN)
    set U := interior {x | 0 < x ∧ T + Real.log x ∈ N} with hUd
    have hx₁U : x₁ ∈ U := mem_interior_iff_mem_nhds.2 hU
    set K : Set ℝ := {x ∈ 𝕀 | χ x ∈ Icc r t} \ U with hK
    have hKc : IsCompact K := by
      have h1 : IsClosed ({x ∈ 𝕀 | χ x ∈ Icc r t} : Set ℝ) := isClosed_Icc.inter (isClosed_Icc.preimage hχ.cont)
      exact isCompact_Icc.of_isClosed_subset (h1.sdiff isOpen_interior) fun x hx => hx.1.1
    have hKe : e ∉ P '' K := by
      rintro ⟨x, ⟨⟨hx, hχx⟩, hxU⟩, h1⟩
      have h2 : x₁ < x := (hmin ⟨hx, h1⟩).lt_of_ne fun h => hxU (h ▸ hx₁U)
      have h3 : M.run (χ x₁) = M.run (χ x) := by rw [hχ.run x hx, hχ.run x₁ hx₁, h1, hPx₁]
      -- the ray would stop at the point
      have h4 : ∀ᶠ τ' in 𝓝[>] τ, τ' < T + Real.log x := by
        have : τ < T + Real.log x := by have := Real.log_lt_log hx0 h2; linarith
        exact nhdsWithin_le_nhds (Iio_mem_nhds this)
      obtain ⟨τ', h5, h6, h7⟩ := ((hloc τ hτT).and (h4.and self_mem_nhdsWithin)).exists
      have h7 : τ < τ' := h7
      have hxp : 0 < x := hx0.trans h2
      have h8 : x₁ ≤ Real.exp (τ' - T) := by rw [← (hexp τ).2 rfl, Real.exp_le_exp]; linarith
      have h9 : Real.exp (τ' - T) ≤ x := by rw [← Real.exp_log hxp, Real.exp_le_exp]; linarith
      have h10 := hconst _ ⟨hge, hle⟩ _ hχx h3 _ ⟨hχ.mono h8, hχ.mono h9⟩
      have h11 := hMf _ ⟨hx₁.1.trans h8, h9.trans hx.2⟩ e he (h10.trans hM₁)
      rw [hPe] at h11
      exact h5 (h11.trans hβτ.symm)
    have hO₁ : (P '' K)ᶜ ∈ 𝓝 e := ((hKc.image_of_continuousOn (hPc.mono fun x hx => hx.1.1)).isClosed.isOpen_compl).mem_nhds hKe
    -- the curve is near the point only on the piece
    have hLc : IsCompact (B.run '' (𝕀 \ Ioo p q)) :=
      (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn ((N5_2Fin.continuousOn_run B).mono fun x hx => hx.1)
    have hLe : f (pt e) ∉ B.run '' (𝕀 \ Ioo p q) := by
      rintro ⟨x, hx, h1⟩
      exact hx.2 (hB hx.1 hx₀I (h1.trans hex.symm) ▸ hx₀)
    have hO₂ : ∀ᶠ w in 𝓝 e, pt w ∈ closure half → f (pt w) ∉ B.run '' (𝕀 \ Ioo p q) := by
      have h1 := (hf _ he).eventually (hLc.isClosed.isOpen_compl.mem_nhds hLe)
      rw [eventually_nhdsWithin_iff] at h1
      exact (OnePoint.continuous_coe.tendsto e).eventually h1
    refine ⟨_, inter_mem hO₁ hO₂, ?_⟩
    rintro w ⟨hwF, hw₁, hw₂⟩
    have hwc := hF hwF
    have h1 : f (pt w) ∈ B.trace := by rw [hBF]; exact ⟨_, hwF, rfl⟩
    obtain ⟨x', hx', h2⟩ := h1
    have h3 : x' ∈ Ioo p q := by
      by_contra h
      exact hw₂ hwc ⟨x', ⟨hx', h⟩, h2⟩
    have h4 : f (pt w) ∈ (B.part p q).trace := by rw [tB]; exact ⟨x', Ioo_subset_Icc_self h3, h2⟩
    rw [tM] at h4
    obtain ⟨y, hy, h5⟩ := h4
    obtain ⟨x, hx, rfl⟩ := hχ.surj (hsub y hy)
    have h6 := hMf x hx w hwc h5
    have h7 : x ∈ U := by
      by_contra h
      exact hw₁ ⟨x, ⟨⟨hx, hy⟩, h⟩, h6⟩
    obtain ⟨h8, h9⟩ := interior_subset h7
    exact ⟨_, h9, by rw [← hPp x h8]; exact h6⟩

end IGBlueprint.Lib.N61_4Fin
