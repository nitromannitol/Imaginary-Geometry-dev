import IGBlueprint.Lib.N78_MzvLnk

/-!
# Node 78.1, `RayFarStep`: one seed line alone, seen from an inner wall

`far_of`: `N78_Mzo.FarOff` for one landed ray with banks. `cor_of`: the corners. `rayFarStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mzv

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin.Rsm
open IGBlueprint.Lib.N59_2Fin (hf ext)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N78_Mvr
open IGBlueprint.Lib.N78_Mva (Rec)

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r k θ : ℝ} {m : ℂ → ℝ}

/-- **The value at one point of a run**, with the integer `N` which comes from the order of the points. -/
theorem val_of (h : Cor z γ c x l r) (hx : x ≠ 0) (hS : Sit k θ z γ (H \ c.finiteTrace) m)
    (hj : (Passage.ray hWin z γ k θ).terminalIndex x (if 0 < x then 0 else 1)) {φ : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H)
    (hm : MapsTo φ H (H \ c.finiteTrace)) (ha : Lift H φ a) {s' t' : ℝ} {n : ℤ} (hst' : s' < t')
    (hc' : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s' t')) (hw : OnWall φ a s' t' n)
    (hO : ∀ y ∈ Ioo s' t', (0 < x → (φ y).re < x) ∧ (x < 0 → x < (φ y).re)) {s t : ℝ} (hc : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t))
    {d : Side} {ρ : ℝ → ℝ} (hT : Tm z γ φ d s t ρ) {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo s t) : ∃ N : ℤ, (t' ≤ s → N = n) ∧ (t ≤ s' → N = n - 1) ∧
      Tendsto (fun u => m (φ u) - chi k * a u) (𝓝[H] (x₁ : ℂ)) (𝓝 (vl k θ d (N + d.select 0 1))) := by
  have hHy := h.toHyd
  have hmH : MapsTo φ H H := fun u hu => (hm hu).1
  -- one point of the wall
  obtain ⟨x₂, hx₂⟩ := exists_between hst'
  have hx₂ : x₂ ∈ Ioo s' t' := hx₂
  have lim : ∀ {s t : ℝ}, ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t) → ∀ y ∈ Ioo s t, Tendsto φ (𝓝[H] (y : ℂ)) (𝓝 (φ y)) := fun hc y hy =>
    (hc y (.inr ⟨y, hy, rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
  set y₂ := (φ x₂).re with hy₂
  have e₂ : φ x₂ = (y₂ : ℂ) := Complex.ext (by simp [hy₂]) (by simp [(hw x₂ hx₂).1])
  have hyx : (0 < x → y₂ < x) ∧ (x < 0 → x < y₂) := hO x₂ hx₂
  have hyne : y₂ ≠ x := by
    rcases lt_or_gt_of_ne hx with h1 | h1
    · exact (hyx.2 h1).ne'
    · exact (hyx.1 h1).ne
  -- the image lies in the exterior
  have hext : MapsTo φ H (ext c) := by
    have := real_ne x₂
    have h1 : Tendsto φ (𝓝[H] (x₂ : ℂ)) (𝓝[H] (y₂ : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨e₂ ▸ lim hc' x₂ hx₂, by filter_upwards [self_mem_nhdsWithin] with u hu using hmH hu⟩
    obtain ⟨u, h2, h3⟩ := ((h1.eventually (h.cover hyne)).and self_mem_nhdsWithin).exists
    exact maps_ext hHy hd hm h3 h2
  obtain ⟨μ, μd, μi, μm, hμ⟩ := exists_mu hHy hd hi hext
  obtain ⟨C, hC⟩ := N27_1.exists_lift_H μd μi
  -- the two intervals under `μ`
  have o₂ : ∀ y ∈ Ioo s' t', φ y ∉ ext c := fun y hy h1 => by
    have h2 : 0 < (φ y).im := h1.1
    exact h2.ne' (hw y hy).1
  have o₁ : ∀ y ∈ Ioo s t, φ y ∉ ext c := fun y hy h1 =>
    (N59_2Fin.ext_sub hHy.sub h1).2 ((hHy.wlk.mem_finite _).2 (.inr (.inr ⟨_, hT.mem y hy, hT.val y hy⟩)))
  have i₂ : ∀ y ∈ Ioo s' t', Tendsto (fun u => (μ u).im) (𝓝[H] (y : ℂ)) (𝓝 0) := fun y hy => im_lim hHy μm hμ (lim hc' y hy) (o₂ y hy)
  have i₁ : ∀ y ∈ Ioo s t, Tendsto (fun u => (μ u).im) (𝓝[H] (y : ℂ)) (𝓝 0) := fun y hy => im_lim hHy μm hμ (lim hc y hy) (o₁ y hy)
  obtain ⟨n₂, -, -, -, -, a₂, -⟩ := N78_Mvq.wall_lift μd μm μi hC hst' i₂
  obtain ⟨n₁, -, -, -, -, a₁, -⟩ := N78_Mvq.wall_lift μd μm μi hC (hx₁.1.trans hx₁.2) i₁
  obtain ⟨M₂, -, -, b₂⟩ := N78_Mva.real_map μd μm μi i₂
  obtain ⟨M₁, -, -, b₁⟩ := N78_Mva.real_map μd μm μi i₁
  obtain ⟨l₂, G₂, r₂, g₂, g₂'⟩ := b₂ x₂ hx₂
  obtain ⟨l₁, G₁, r₁, g₁, g₁'⟩ := b₁ x₁ hx₁
  -- where they are
  have v₂ : hf c (M₂ x₂) = y₂ := e₂ ▸ val_lim hHy μm hμ (lim hc' x₂ hx₂) (l₂.mono_right nhdsWithin_le_nhds)
  have v₁ : hf c (M₁ x₁) = φ x₁ := val_lim hHy μm hμ (lim hc x₁ hx₁) (l₁.mono_right nhdsWithin_le_nhds)
  have hup : 0 < (φ x₁).im := by
    rw [hT.val x₁ hx₁]; exact (path_of_fine hHy.wlk.fine).maps (hT.mem x₁ hx₁)
  have p₁ : M₁ x₁ ∈ Ioo l r := by
    have h3 : ¬ (M₁ x₁ < l ∨ r < M₁ x₁) := fun h4 => by
      have h5 := N62_1Fin.out_im hHy h4
      rw [v₁] at h5; exact hup.ne' h5
    push Not at h3
    have h6 : M₁ x₁ ≠ l ∧ M₁ x₁ ≠ r := by
      constructor <;> intro h7
      · have h8 := (hHy.tip_iff _).2 (.inl h7)
        rw [v₁] at h8; rw [h8] at hup; simp at hup
      · have h8 := (hHy.tip_iff _).2 (.inr h7)
        rw [v₁] at h8; rw [h8] at hup; simp at hup
    exact ⟨lt_of_le_of_ne h3.1 h6.1.symm, lt_of_le_of_ne h3.2 h6.2⟩
  have p₂ := h.side v₂
  have out₂ : M₂ x₂ < l ∨ r < M₂ x₂ := by
    rcases lt_or_gt_of_ne hx with h1 | h1
    · exact .inr (p₂.2 (hyx.2 h1))
    · exact .inl (p₂.1 (hyx.1 h1))
  -- the arguments
  have hA := N78_Mvq.lift_comp (f := φ) μd μm hHy.near.diff (fun u hu => (hμ u hu).symm) hHy.lift.1 hC
  obtain ⟨i, hia⟩ := N29_7Fin.arg_const (S := H) (convex_halfSpace_im_gt 0).isPreconnected ha.1 hA.1 ha.2 hA.2
  have hn : n = n₂ + i := by
    have := real_ne x₂
    have h1 := (((N62_1Fin.out_arg hHy out₂).comp l₂).add (a₂ x₂ hx₂)).add_const ((i : ℝ) * (2 * π))
    have h2 := tendsto_nhds_unique ((hw x₂ hx₂).2.congr' (by filter_upwards [self_mem_nhdsWithin] with u hu using hia u hu)) h1
    have h3 : ((n : ℝ) - ((n₂ + i : ℤ) : ℝ)) * (2 * π) = 0 := by push_cast; linarith
    exact key_int h3
  have t₁₂ := fun hlt : x₁ < x₂ => N78_Mvp.turn μd μm μi hC hlt ⟨⟨G₁, r₁, g₁, g₁'⟩, a₁ x₁ hx₁⟩ ⟨⟨G₂, r₂, g₂, g₂'⟩, a₂ x₂ hx₂⟩
  have t₂₁ := fun hlt : x₂ < x₁ => N78_Mvp.turn μd μm μi hC hlt ⟨⟨G₂, r₂, g₂, g₂'⟩, a₂ x₂ hx₂⟩ ⟨⟨G₁, r₁, g₁, g₁'⟩, a₁ x₁ hx₁⟩
  -- the value
  have hcht : Cht z γ φ s t := by
    refine ⟨hHy.wlk.fine, hd, hi, fun y hy => ⟨fun h1 => (hm hy).2 ?_, fun u hu h1 => (hm hy).2 ?_⟩, hc⟩
    · exact (hHy.wlk.mem_finite _).2 (.inr (.inl h1))
    · exact (hHy.wlk.mem_finite _).2 (.inr (.inr ⟨u, hu, h1⟩))
  have hv := link hHy hS hj μm μd.continuousOn hμ hcht hT hx₁ p₁ l₁
  refine ⟨-(if 0 < x then 0 else 1) + n₁ + i, fun hts => ?_, fun hts => ?_, ?_⟩
  · have hlt : x₂ < x₁ := (hx₂.2.trans_le hts).trans hx₁.1
    split_ifs with h1
    · have h2 := (t₂₁ hlt).1 ((p₂.1 (hyx.1 h1)).trans p₁.1)
      omega
    · have h2 := (t₂₁ hlt).2 (p₁.2.trans (p₂.2 (hyx.2 (lt_of_le_of_ne (not_lt.1 h1) hx))))
      omega
  · have hlt : x₁ < x₂ := (hx₁.2.trans_le hts).trans hx₂.1
    split_ifs with h1
    · have h2 := (t₁₂ hlt).2 ((p₂.1 (hyx.1 h1)).trans p₁.1)
      omega
    · have h2 := (t₁₂ hlt).1 (p₁.2.trans (p₂.2 (hyx.2 (lt_of_le_of_ne (not_lt.1 h1) hx))))
      omega
  · have h1 := hv.sub (((a₁ x₁ hx₁).add_const ((i : ℝ) * (2 * π))).const_mul (chi k))
    have e : vl k θ d (-(if 0 < x then 0 else 1) + d.select 0 1) - chi k * (2 * π * n₁ + i * (2 * π)) =
        vl k θ d (-(if 0 < x then 0 else 1) + n₁ + i + d.select 0 1) := by
      unfold vl; push_cast; ring
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hia u hu]; ring

/-- **One landed ray, seen from an inner wall.** -/
theorem far_of (h : Cor z γ c x l r) (hx : x ≠ 0) (hS : Sit k θ z γ (H \ c.finiteTrace) m)
    (hj : (Passage.ray hWin z γ k θ).terminalIndex x (if 0 < x then 0 else 1)) :
    N78_Mzo.FarOff k m c θ fun y => (0 < x → y < x) ∧ (x < 0 → x < y) := by
  intro φ a hd hi hm ha s' t' n hst' hc' hw hO s t hst hc τ hτ
  have hop : ∀ {d : Side}, (∀ y ∈ Ioo s t, ∀ y' ∈ Ioo s t, d.select (y < y') (y' < y) → τ y < τ y') → ∃ ρ, Tm z γ φ d s t ρ := fun {d} hdir => by
    refine exists_time h.wlk (frontier_off h.wlk.front) (f := φ) ⟨hτ.1, fun y hy => ?_⟩ hdir
    obtain ⟨h1, h2⟩ := hτ.2 y hy
    refine ⟨?_, h1, h2⟩
    obtain ⟨u, u1, u2⟩ := exists_between hy.1
    obtain ⟨v, v1, v2⟩ := exists_between hy.2
    have hu : u ∈ Ioo s t := ⟨u1, u2.trans hy.2⟩
    have hv : v ∈ Ioo s t := ⟨hy.1.trans v1, v2⟩
    have h3 : τ y ∈ Ioo (0 : ℝ) 1 := by
      cases d
      · exact ⟨(hτ.2 u hu).1.1.trans_lt (hdir u hu y hy u2), (hdir y hy v hv v1).trans_le (hτ.2 v hv).1.2⟩
      · exact ⟨(hτ.2 v hv).1.1.trans_lt (hdir v hv y hy v1), (hdir y hy u hu u2).trans_le (hτ.2 u hu).1.2⟩
    obtain ⟨w, hw, e⟩ := h.wlk.open_sub ⟨τ y, h3, rfl⟩
    exact OnePoint.coe_injective (e.trans h2.symm) ▸ hw
  refine ⟨fun hmo => ?_, fun hmo => ?_⟩
  · obtain ⟨ρ, hρ⟩ := hop (d := .left) fun y hy y' hy' hlt => hmo hy hy' hlt
    refine ⟨fun hts y hy => ?_, fun hts y hy => ?_⟩ <;> obtain ⟨N, h1, h2, h3⟩ := val_of h hx hS hj hd hi hm ha hst' hc' hw hO hc hρ hy
    · rw [h1 hts] at h3
      refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
      show -lam k - θ * chi k - ((n + 0 : ℤ) : ℝ) * (2 * π * chi k) = _
      push_cast; ring
    · rw [h2 hts] at h3
      refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
      show -lam k - θ * chi k - ((n - 1 + 0 : ℤ) : ℝ) * (2 * π * chi k) = _
      push_cast; ring
  · obtain ⟨ρ, hρ⟩ := hop (d := .right) fun y hy y' hy' hlt => hmo hy' hy hlt
    refine ⟨fun hts y hy => ?_, fun hts y hy => ?_⟩ <;> obtain ⟨N, h1, h2, h3⟩ := val_of h hx hS hj hd hi hm ha hst' hc' hw hO hc hρ hy
    · rw [h1 hts] at h3
      refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
      show lam k - θ * chi k - ((n + 1 : ℤ) : ℝ) * (2 * π * chi k) = _
      push_cast; ring
    · rw [h2 hts] at h3
      refine h3.trans (le_of_eq (congrArg 𝓝 ?_))
      show lam k - θ * chi k - ((n - 1 + 1 : ℤ) : ℝ) * (2 * π * chi k) = _
      push_cast; ring

/-- **The corners of a landed ray.** -/
theorem cor_of (hz : z ∈ H) (h : Wlk z γ c (realPt x)) : ∃ l r, Cor z γ c x l r := by
  obtain ⟨l, r, h1, h2, h3, h4⟩ := (N62_1Fin.pre_of_wlk h hz).corner_facts
  exact ⟨l, r, ⟨hz, h, N62_1Fin.exists_hydro h hz, h1, h2⟩, h3, h4⟩

/-- **`RayFarStep`.** -/
theorem rayFarStep : N78_Mzo.RayFarStep := by
  intro q w z θ hq _ hz g R
  set b := N7_1H.stepsOf q w with hbd
  have hb : b.valid := N7_1H.stepsOf_valid q w
  have hlaw : b.law = w.field q := N43_2Fin.law_stepsOf w
  have hsl : seedLine q w z θ = halfRay q θ b z := by
    unfold seedLine halfRay
    exact congrArg Classical.epsilon (funext fun F => propext (N78_Mpk.seedLine_iff hz F))
  obtain ⟨M, hM, hMh, -, hC⟩ := exists_mean (θ := θ) hq hb hz
  have hW := ae_wlk (θ := θ) hq hb hz
  have hB := ae_bnk (θ := θ) hq hb hz hMh hC
  rw [hlaw] at hM hMh hW hB
  rw [← hsl] at hM
  have hEq := mean_eq R hM fun h => ⟨((run q θ b z).complement h).isOpen, complement_le h⟩
  filter_upwards [hW, hB, hEq, R.harm, R.int, N78_Mco.seedCurve_eq (w := w) (θ := θ) hq hz] with h ⟨p, h1⟩ h2 h5 h6 h7 h8
  rintro y ⟨hy0, hyl, hyj⟩
  have hc : N62_2Fin.curveOf z (seedLine q w z θ h) = halfPath q θ b z h := by rw [h8, N78_Mpk.seedCurve_eq hz]
  rw [hc] at h6 ⊢
  have hr : seedLine q w z θ h = halfRay q θ b z h := congrFun hsl h
  have hm : ∀ y ∈ H \ (halfPath q θ b z h).finiteTrace, hvalue (M h) y = g (seedLine q w z θ h) y := fun y hy => by
    rw [← h5]
    exact N26_2.hvalue_eq (hc ▸ R.opens (seedLine q w z θ h)) sdiff_subset h6 (fun φ _ => N25_2.regular_apply h7 φ) hy
  rw [hr] at hm hyl hyj ⊢
  have hP := path_of_fine h1.fine
  have hp : p = realPt y := by
    have : (late (Alive (around hWin z) (halfRay q θ b z h))).NeBot := neBot_late hP.ne hP.op
    exact tendsto_nhds_unique h1.lim (lands_iff.1 hyl)
  subst hp
  obtain ⟨l, r, hcor⟩ := cor_of hz h1
  refine far_of hcor hy0 ⟨hq, fun u hu => ?_⟩ hyj
  obtain ⟨e, he, hR, hbk⟩ := h2 u hu
  exact ⟨e, he, hR, bnk_congr hm hbk⟩

end IGBlueprint.Lib.N78_Mzv
