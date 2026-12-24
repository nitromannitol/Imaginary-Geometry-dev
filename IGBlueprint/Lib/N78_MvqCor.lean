import IGBlueprint.Lib.N78_MvqRdt
import IGBlueprint.Lib.N78_MvqWnd
import IGBlueprint.Lib.N78_MvqCnt

/-!
# Node 78.1, `CornerStep`: the first cusp

`cusp_near`: the values on both sides of the merge point, near it. `first_cusp`: the cusp between the stopped line `Y` (forward) and `L` (backward).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm

local notation "I" => unitInterval

variable {q : ℝ} {Y L : Curve} {u t σ : ℝ} {gY gL : ℂ → ℝ} {ψ : ℂ → ℂ} {b : ℂ → ℝ} {yl yr : ℝ → ℝ}

/-- **The values near the merge point.** `hS`: in the window the means `gY` and `gL` have the same boundary values. -/
theorem cusp_near (M : Merge Y L u t) (h0 : 0 ≤ σ) (hin : ∀ v ∈ Icc σ 1, Y.run v ∈ half) (hT : Tip q gY Y σ ψ b yl yr) (hu : u ∈ Ioo σ 1)
    (hL : SideValues q L.finiteTrace gL L 0) {φ : ℂ → ℂ} {a : ℂ → ℝ} (la : Lift H φ a) {s e x₀ : ℝ} (hx : x₀ ∈ Ioo s e) (hφ : Mp φ s e)
    (hφT : MapsTo φ H (H \ (Y.finiteTrace ∪ L.finiteTrace))) (hp : pt (φ x₀) = Y.run u) {τ τ' : ℝ → ℝ} (hτm : StrictMonoOn τ (Ioo s x₀))
    (hτ : ∀ x ∈ Ioo s x₀, τ x ∈ I ∧ τ x < u ∧ pt (φ x) = Y.run (τ x)) (hτH : ∀ x ∈ Ioo s x₀, φ x ∈ H) (hτ'c : ContinuousOn τ' (Ioo x₀ e))
    (hτ'm : StrictAntiOn τ' (Ioo x₀ e)) (hτ' : ∀ x ∈ Ioo x₀ e, τ' x ∈ I ∧ pt (φ x) = L.run (τ' x))
    (hS : ∀ ψ₂ : ℂ → ℂ, DifferentiableOn ℂ ψ₂ H → InjOn ψ₂ H → MapsTo ψ₂ H (H \ (Y.finiteTrace ∪ L.finiteTrace)) →
      ContinuousOn ψ₂ (H ∪ bar 0 1) → (∀ x ∈ Ioo (0 : ℝ) 1, pt (ψ₂ x) ∈ Y.trace ∧ pt (ψ₂ x) ∈ L.trace) →
        ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun w => gY (ψ₂ w) - gL (ψ₂ w)) (𝓝[H] (x : ℂ)) (𝓝 0)) :
    ∃ k : ℤ, ∃ δ > 0, (∀ x ∈ Ioo (x₀ - δ) x₀, Tendsto (fun w => gY (φ w) - chi q * a w) (𝓝[H] (x : ℂ)) (𝓝 (-lam q - 2 * π * chi q * (k : ℝ)))) ∧
      ∀ x ∈ Ioo x₀ (x₀ + δ), Tendsto (fun w => gL (φ w) - chi q * a w) (𝓝[H] (x : ℂ)) (𝓝 (lam q - 2 * π * chi q * ((k : ℝ) + 1))) := by
  have h1 := hu.1.trans hu.2
  have hF := tip_folded M.simple h0 h1 hT
  have uI : u ∈ I := M.mem
  have tI : t ∈ I := ⟨M.ht.1.le, M.ht.2.le⟩
  have hpL : pt (φ x₀) = L.run t := hp.trans M.hit
  have hpH : φ x₀ ∈ H := merge_half M hp
  have onL : ∀ {w : ℂ} {v : ℝ}, v ∈ I → pt w = L.run v → w ∈ L.finiteTrace := fun hv e => show pt _ ∈ L.trace from e ▸ ⟨_, hv, rfl⟩
  -- the left side
  obtain ⟨hφV, hν⟩ := nu_left M.simple M.start h0 hin hT hu hx hφ (fun w hw => ⟨(hφT hw).1, fun h => (hφT hw).2 (.inl h)⟩) hp hτm
    fun x hxx => ⟨(hτ x hxx).1, (hτ x hxx).2.2⟩
  obtain ⟨ε, m, W⟩ := exists_wd (L := L) hT hu (off_near M h0 hT hu hx hφ hφV hν hpL hτ'm hτ'c hτ')
  obtain ⟨δ₁, hδ₁, Tν, n1, S1⟩ := see_tip M.simple h0 hT hF hu hx hφ hφV hν hτ
  have hψ := W.mp hT hF
  have hψT := W.maps' hT
  have hre := fun η (h3 : 0 < η) (h4 : η ≤ 1) => rematch M.simple h0 hT hu hx hφ hp hτ W.mcont W.mono W.one h3 h4
  -- the component on the right side
  have hI : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hφL : MapsTo φ H (H \ L.finiteTrace) := fun w hw => ⟨(hφT hw).1, fun h => (hφT hw).2 (.inr h)⟩
  have hψL : MapsTo (fun w => ψ (ε w)) H (H \ L.finiteTrace) := fun w hw => ⟨(hψT hw).1, fun h => (hψT hw).2 (.inr h)⟩
  set V := connectedComponentIn (H \ L.finiteTrace) (φ Complex.I) with hV
  have hVo : IsOpen V := (open_off L).connectedComponentIn
  have hIV : φ Complex.I ∈ V := mem_connectedComponentIn (hφL hI)
  have offL : ∀ {w : ℂ}, w ∈ L.finiteTrace → w ∉ V := fun h h' => (connectedComponentIn_subset _ _ h').2 h
  have hφ1 : ∀ x ∈ Ioo s x₀, φ x ∈ V := fun x hxx => (in_comp hφ ⟨hxx.1, hxx.2.trans hx.2⟩ hφL hI
    ⟨hτH x hxx, fun h => M.off _ ⟨(hτ x hxx).1.1, (hτ x hxx).2.1⟩ (by rw [← (hτ x hxx).2.2]; exact h)⟩).2 hIV
  have hφM : MapsTo φ H V := fun w hw => (in_comp hφ ⟨hx.1.trans_le' (le_refl s) |> fun h => by linarith [hx.1], by linarith [hx.1, hx.2]⟩ hφL hw
    (connectedComponentIn_subset _ _ (hφ1 ((s + x₀) / 2) ⟨by linarith [hx.1], by linarith [hx.1]⟩))).1 (hφ1 _ ⟨by linarith [hx.1], by linarith [hx.1]⟩)
  obtain ⟨x₂, ⟨h3, -, w₂, h5, h6, h7⟩⟩ := (hre 1 one_pos le_rfl).exists
  have w2 : w₂ ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [h5.1], by linarith [h5.2]⟩
  have e7 : ψ (ε w₂) = φ x₂ := by rw [W.real w₂ w2, h6, h7]
  have hψM : MapsTo (fun w => ψ (ε w)) H V := fun w hw => (in_comp hψ w2 hψL hw (by
    show ψ (ε w₂) ∈ _; rw [e7]; exact connectedComponentIn_subset _ _ (hφ1 x₂ h3))).1 (by show ψ (ε w₂) ∈ V; rw [e7]; exact hφ1 x₂ h3)
  have hψH : ∀ x ∈ Ioo (0 : ℝ) 2, ψ (ε x) ∈ H := fun x hxx => by
    obtain ⟨v, hv, -, -, -, e⟩ := W.run hT hxx
    exact N6_6.mem_of_pt_mem_half (e ▸ hin v (Ioo_subset_Icc_self hv))
  have hψ1 : ∀ x ∈ Ioo (1 : ℝ) 2, ψ (ε x) ∈ V := fun x hxx => by
    have hx2 : x ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hxx.1], hxx.2⟩
    obtain ⟨v, hv, -, -, e2, e⟩ := W.run hT hx2
    exact (in_comp hψ hx2 hψL hI ⟨hψH x hx2, fun h => M.off v ⟨h0.trans hv.1.le, e2 hxx.1⟩ (by rw [← e]; exact h)⟩).2 (hψM hI)
  have hψ3 : ∀ x ∈ Ioo (0 : ℝ) 1, pt (ψ (ε x)) ∈ L.run '' Icc t 1 ∧ pt (ψ (ε x)) ∈ Y.trace := fun x hxx => by
    obtain ⟨v, hv, -, e2, -, e⟩ := W.run hT (x := x) ⟨hxx.1, by linarith [hxx.2]⟩
    rw [e]
    exact ⟨M.after ⟨v, ⟨(e2 hxx.2).le, hv.2.le⟩, rfl⟩, ⟨v, ⟨h0.trans hv.1.le, hv.2.le⟩, rfl⟩⟩
  have hψ3' : ∀ x ∈ Ioo (0 : ℝ) 1, pt (ψ (ε x)) ∈ L.trace := fun x hxx => by
    obtain ⟨v, hv, e⟩ := (hψ3 x hxx).1
    exact ⟨v, ⟨tI.1.trans hv.1, hv.2⟩, e⟩
  have hψi : InjOn (fun x : ℝ => ψ (ε x)) (Ioc 0 1) := fun x hxx z hz h => by
    have i1 : x ∈ Ioo (0 : ℝ) 2 := ⟨hxx.1, by linarith [hxx.2]⟩
    have i2 : z ∈ Ioo (0 : ℝ) 2 := ⟨hz.1, by linarith [hz.2]⟩
    obtain ⟨v, hv, a1, -, -, a2⟩ := W.run hT i1
    obtain ⟨v', hv', a1', -, -, a2'⟩ := W.run hT i2
    have : v = v' := M.simple ⟨h0.trans hv.1.le, hv.2.le⟩ ⟨h0.trans hv'.1.le, hv'.2.le⟩ (by rw [← a2, ← a2']; exact congrArg pt h)
    exact W.mono.injOn i1 i2 (by rw [a1, a1', this])
  have hψ0 : ψ (ε (1 : ℝ)) = φ x₀ := by
    rw [W.real 1 ⟨by norm_num, by norm_num⟩, W.one]; exact pt_inj ((hT.right u (Ioo_subset_Icc_self hu)).trans hp.symm)
  obtain ⟨F, R⟩ := exists_rs (V := V) (.inr M.finish) tI hpL.symm hpH M.once ⟨_, hφL hI, hV⟩
  obtain ⟨y, r, r₂, δ₂, Tμ, Tκ, hr₂, hδ₂, ⟨τF, f1, f2, f3⟩, hFc, m1, k1, m2, k2, S2⟩ := R.right_data hVo hφ hφM hx rfl hψ hψM (w₀ := 1) ⟨by norm_num, by norm_num⟩ hψ0 hpL tI
    M.inj hφ1 (fun x hxx => offL (onL (hτ' x hxx).1 (hτ' x hxx).2)) hψ1 (fun x hxx => offL (hψ3' x hxx)) (fun x hxx => (hψ3 x hxx).1) hψi hτ'c hτ'm hτ'
    (time_right M.once hx hφ hpL hτ'm hτ').1 fun η h3 h4 => (hre η h3 h4).mono fun x ⟨_, _, w, h8, h9, h10⟩ =>
      ⟨w, h8, by rw [W.real w ⟨by linarith [h8.1], by linarith [h8.2]⟩, h9, h10]⟩
  -- the value along the line on the right side
  obtain ⟨B, lB⟩ := lift_H R.diff R.bij.injOn
  obtain ⟨k₀, hk₀⟩ := (hL _ (hφL hI) F R.diff R.bij.injOn R.bij.image_eq B lB (y - r₂) (y + r₂) (by linarith) hFc τF f3 f1).2 f2
  -- the count
  set δ := min (min δ₁ δ₂) 1 with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₂) one_pos
  have d1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ 1 := min_le_right _ _
  obtain ⟨x₁, ⟨h3, h4, w₁, h5, h6, h7⟩, h8⟩ := ((hre δ hδ0 d3).and
    (show ∀ᶠ x in 𝓝[<] x₀, x ∈ Ioo (x₀ - δ) x₀ from Ioo_mem_nhdsLT (by linarith))).exists
  have w1 : w₁ ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [h5.1], by linarith [h5.2]⟩
  obtain ⟨-, T1⟩ := S1 δ hδ0 d1
  obtain ⟨T2, T4⟩ := S2 δ hδ0 d2
  have T3 := W.see hT hF hu hδ0 d3
  have lb : Lift H ψ b := by obtain ⟨_, -, -, -, -, h⟩ := hT.chart; exact h
  obtain ⟨b₂, l2⟩ := lift_H hψ.diff hψ.inj
  obtain ⟨n₁, n₂, n₃, n₄, p1, p2, p3, p4, hn⟩ := count hF h4.1 h4.2 hu.2.le T1 T2 T3 T4 la lb l2 lB (x₁ := x₁) (w₁ := w₁) (ξ := invFunOn F H (φ x₁))
    ⟨h8.1, by linarith [h8.2]⟩ h8.2 ⟨by linarith [h5.1], h5.2⟩ h5.1 (n1 x₁ ⟨by linarith [h8.1], h8.2⟩).2 (m2 x₁ ⟨by linarith [h8.1], h8.2⟩)
    (R.inv.2.mapsTo (hφ1 x₁ h3)) (by rw [h6]) (by rw [k2 w₁ ⟨h5.1, by linarith [h5.2]⟩, W.real w₁ w1, h6, h7])
  -- the values
  have m1' : (1 : ℝ) ∈ Icc σ 1 := ⟨h1.le, le_rfl⟩
  have mσ : σ ∈ Icc σ 1 := ⟨le_rfl, h1.le⟩
  have hhalf : (1 - δ / 2 : ℝ) ∈ Ioo (1 - δ) 1 := ⟨by linarith, by linarith⟩
  have hh2 : (1 - δ / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, e1, -, -, -⟩ := W.run hT hh2
  obtain ⟨v', hv', e1'⟩ := k1 (1 - δ / 2) ⟨by linarith, by linarith⟩
  have v1 := T3.val (g := gY) (χ := chi q) (v := lam q) (x := 1 - δ / 2) ⟨hhalf.1, by linarith⟩ (p3 _ hhalf) (by
    simp only [e1]; exact hT.valR (yr v) ⟨hT.anti (Ioo_subset_Icc_self hv) m1' hv.2, hT.anti mσ (Ioo_subset_Icc_self hv) hv.1⟩)
  have v2 := T4.val (g := gL) (χ := chi q) (x := 1 - δ / 2) ⟨hhalf.1, by linarith⟩ (p4 _ hhalf) (by rw [e1']; exact hk₀ v' hv')
  have v3 := hS _ hψ.diff hψ.inj hψT (hψ.cont.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo le_rfl (by norm_num)))))
    (fun x hxx => ⟨(hψ3 x hxx).2, hψ3' x hxx⟩) (1 - δ / 2) ⟨hh2.1, by linarith⟩
  have hnb := bot_real' (1 - δ / 2)
  have hv0 := tendsto_nhds_unique ((v1.sub v2).congr fun w => by ring) v3
  have hc : chi q * ((n₂ : ℝ) - (n₁ + n₄ - n₃ + 1)) = 0 := by rw [hn]; ring
  refine ⟨n₁, δ, hδ0, fun x hxx => ?_, fun x hxx => ?_⟩
  · obtain ⟨g1, g2⟩ := n1 x ⟨by linarith [hxx.1], hxx.2⟩
    have := T1.val (g := gY) (χ := chi q) (v := -lam q) (x := x) ⟨hxx.1, by linarith [hxx.2]⟩ (p1 x hxx) (by
      rw [g2]
      have g3 : τ x ∈ Icc σ 1 := ⟨g1.1.le, (g1.2.trans hu.2).le⟩
      exact hT.valL (yl (τ x)) ⟨hT.mono mσ g3 g1.1, hT.mono g3 m1' (g1.2.trans hu.2)⟩)
    rw [show -lam q - 2 * π * chi q * (n₁ : ℝ) = -lam q - chi q * (2 * π * n₁) by ring]; exact this
  · obtain ⟨v, hv, g2⟩ := m1 x ⟨hxx.1, by linarith [hxx.2]⟩
    have := T2.val (g := gL) (χ := chi q) (x := x) ⟨by linarith [hxx.1], hxx.2⟩ (p2 x hxx) (by rw [g2]; exact hk₀ v hv)
    rw [show lam q - 2 * π * chi q * ((n₁ : ℝ) + 1) = lam q - 0 * chi q + 2 * π * chi q * (k₀ : ℝ) - chi q * (2 * π * n₂) by
      linear_combination hv0 + (2 * π) * hc]
    exact this

end IGBlueprint.Lib.N78_Mvq
