import IGBlueprint.Lib.N78_MvqNu
import IGBlueprint.Lib.N78_MvqWin

/-!
# Node 78.1, `CornerStep`: the window at the right bank of `Y` is free of `L`

`time_right`: the times of `L` seen to the right of the cusp. `off_near`: near the right bank of `Y` there is no point of `L`. `rematch`: the points of `Y` before
the merge are seen in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm

local notation "I" => unitInterval

variable {q : ℝ} {gY : ℂ → ℝ} {Y L : Curve} {u t σ : ℝ} {ψ : ℂ → ℂ} {b : ℂ → ℝ} {yl yr : ℝ → ℝ}

theorem Mp.creal {φ : ℂ → ℂ} {s e : ℝ} (h : Mp φ s e) : ContinuousOn (fun x : ℝ => φ x) (Ioo s e) :=
  h.cont.comp Complex.continuous_ofReal.continuousOn fun x hx => .inr ⟨x, hx, rfl⟩

theorem time_right (honce : ∀ v ∈ I, L.run v = L.run t → v = t) {φ : ℂ → ℂ} {s e x₀ : ℝ} (hx : x₀ ∈ Ioo s e) (hφ : Mp φ s e) (hp : pt (φ x₀) = L.run t)
    {τ' : ℝ → ℝ} (hτ : StrictAntiOn τ' (Ioo x₀ e)) (hr : ∀ x ∈ Ioo x₀ e, τ' x ∈ I ∧ pt (φ x) = L.run (τ' x)) :
    Tendsto τ' (𝓝[>] x₀) (𝓝 t) ∧ ∀ x ∈ Ioo x₀ e, τ' x < t := by
  have h1 : Tendsto τ' (𝓝[>] x₀) (𝓝 t) := by
    refine time_lim honce (f := fun x : ℝ => pt (φ x)) ?_ ?_
    · rw [← hp]
      exact (OnePoint.continuous_coe.tendsto _).comp ((hφ.creal.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsGT hx.2] with x hx using hr x hx
  refine ⟨h1, fun x hxx => ?_⟩
  obtain ⟨x', h2, h3⟩ := exists_between hxx.1
  have hx' : x' ∈ Ioo x₀ e := ⟨h2, h3.trans hxx.2⟩
  refine (hτ hx' hxx h3).trans_le (ge_of_tendsto h1 ?_)
  filter_upwards [Ioo_mem_nhdsGT h2] with z hz using (hτ ⟨hz.1, hz.2.trans hx'.2⟩ hx' hz.2).le

theorem bank_lt (hT : Tip q gY Y σ ψ b yl yr) (hu : u ∈ Ioo σ 1) : yl u < yr u := by
  have m1 : (1 : ℝ) ∈ Icc σ 1 := ⟨(hu.1.trans hu.2).le, le_rfl⟩
  have o1 := hT.mono (Ioo_subset_Icc_self hu) m1 hu.2
  have o2 := hT.anti (Ioo_subset_Icc_self hu) m1 hu.2
  have := hT.tip
  linarith

/-- **The window at the right bank has no point of `L`.** -/
theorem off_near (M : Merge Y L u t) (h0 : 0 ≤ σ) (hT : Tip q gY Y σ ψ b yl yr) (hu : u ∈ Ioo σ 1) {φ : ℂ → ℂ} {s e x₀ : ℝ} (hx : x₀ ∈ Ioo s e)
    (hφ : Mp φ s e) (hφV : MapsTo φ H (ψ '' H)) (hν : Tendsto (fun w => invFunOn ψ H (φ w)) (𝓝[H] (x₀ : ℂ)) (𝓝 (yl u : ℂ)))
    (hp : pt (φ x₀) = L.run t) {τ' : ℝ → ℝ} (hτ : StrictAntiOn τ' (Ioo x₀ e)) (hτc : ContinuousOn τ' (Ioo x₀ e))
    (hr : ∀ x ∈ Ioo x₀ e, τ' x ∈ I ∧ pt (φ x) = L.run (τ' x)) : ∃ ρ > 0, ∀ w ∈ H, ‖w - yr u‖ < ρ → pt (ψ w) ∉ L.trace := by
  have h1 := hu.1.trans hu.2
  have hF := tip_folded M.simple h0 h1 hT
  have mu : u ∈ Ioc σ 1 := ⟨hu.1, hu.2.le⟩
  have hlt := bank_lt hT hu
  obtain ⟨t₁, ht₁, hnear⟩ := M.near
  obtain ⟨l1, l2⟩ := time_right M.once hx hφ hp hτ hr
  obtain ⟨ρ₁, B⟩ := bk_left hT hu
  obtain ⟨δ, hδ, hsub, T, -, hTx⟩ := lift_near M.simple h0 (fun w hw => (tip_off hT hw).2) hF.mp.inj B
    (lt_min (half_pos B.pos) (half_pos (sub_pos.2 hlt))) ((min_le_left _ _).trans_lt (half_lt_self B.pos)) hx hφ.cont hφV hν
  by_contra hcon
  push Not at hcon
  have hfr : ∃ᶠ w in 𝓝[H] (yr u : ℂ), w ∈ {w | pt (ψ w) ∈ L.trace} := by
    intro h2
    obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    obtain ⟨w, hw, h4, h5⟩ := hcon ρ hρ
    exact h3 ⟨mem_ball_iff_norm.2 h4, hw⟩ h5
  have hnb := frequently_mem_iff_neBot.1 hfr
  set l := 𝓝[H] (yr u : ℂ) ⊓ 𝓟 {w | pt (ψ w) ∈ L.trace} with hl
  have hex : ∀ w, ∃ v, pt (ψ w) ∈ L.trace → v ∈ I ∧ pt (ψ w) = L.run v := fun w => by
    by_cases h : pt (ψ w) ∈ L.trace
    · obtain ⟨v, hv, e⟩ := h; exact ⟨v, fun _ => ⟨hv, e.symm⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T' hT' using hex
  have hlm : ∀ᶠ w in l, pt (ψ w) ∈ L.trace := mem_inf_of_right (mem_principal_self _)
  have hlH : ∀ᶠ w in l, w ∈ H := mem_inf_of_left self_mem_nhdsWithin
  have hlt' : Tendsto T' l (𝓝 t) := by
    refine time_lim M.once (f := fun w : ℂ => pt (ψ w)) ?_ (hlm.mono fun w hw => hT' w hw)
    have := (OnePoint.continuous_coe.tendsto _).comp (hF.mp.lim (hF.inR u mu))
    rw [show ((ψ (yr u) : ℂ) : OnePoint ℂ) = L.run t from (hT.right u (Ioo_subset_Icc_self hu)).trans M.hit] at this
    exact this.mono_left inf_le_left
  have hnbx : (𝓝[>] x₀).NeBot := inferInstance
  obtain ⟨x₁, h3, h4⟩ := exists_between (show x₀ < x₀ + δ by linarith)
  have s1 : Ioc x₀ x₁ ⊆ Ioo x₀ e := fun x hxx => ⟨hxx.1, (hsub ⟨by linarith [hxx.1], hxx.2.trans_lt h4⟩).2⟩
  have hcov := (cover (S := Ioc x₀ x₁) isPreconnected_Ioc (hτc.mono s1) (l := 𝓝[>] x₀) (by filter_upwards [Ioc_mem_nhdsGT h3] with x hx using hx) l1
    (right_mem_Ioc.2 h3)).1
  have hd : ∀ᶠ w : ℂ in l, ‖w - yr u‖ < (yr u - yl u) / 2 := by
    have : ball (yr u : ℂ) ((yr u - yl u) / 2) ∈ 𝓝 (yr u : ℂ) := ball_mem_nhds _ (by linarith)
    filter_upwards [mem_inf_of_left (mem_nhdsWithin_of_mem_nhds this)] with w hw using mem_ball_iff_norm.1 hw
  obtain ⟨w, a1, a2, a3, a4, a5⟩ := (hlm.and (hlH.and (hd.and ((hlt'.eventually (lt_mem_nhds (l2 x₁ (s1 (right_mem_Ioc.2 h3))))).and
    (hlt'.eventually (gt_mem_nhds ht₁.1)))))).exists
  obtain ⟨b1, b2⟩ := hT' w a1
  rcases lt_or_ge (T' w) t with h | h
  · obtain ⟨x, c1, c2⟩ := hcov (T' w) ⟨a4, h⟩
    have hxx : x ∈ Ioo (x₀ - δ) (x₀ + δ) := ⟨by linarith [c1.1], c1.2.trans_lt h4⟩
    obtain ⟨-, d2, d3, d4⟩ := hTx x hxx
    have c3 : ψ w = φ x := pt_inj (b2.trans (by rw [← c2, (hr x (s1 c1)).2]))
    rcases d4 with h' | ⟨v, hv, -, e2⟩
    · have : w = T x := hF.mp.inj a2 h' (c3.trans d3.symm)
      rw [← this] at d2
      have h5 := d2.trans (min_le_right _ _)
      have h6 : ‖((yr u : ℂ) - yl u)‖ = yr u - yl u := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h7 : ‖((yr u : ℂ) - yl u)‖ ≤ ‖w - yl u‖ + ‖w - yr u‖ := by
        rw [show ((yr u : ℂ) - yl u) = (w - yl u) - (w - yr u) by ring]; exact norm_sub_le _ _
      linarith
    · exact (tip_off hT a2).2 (show pt (ψ w) ∈ Y.trace by rw [c3, e2]; exact ⟨v, ⟨h0.trans hv.1.le, hv.2.le⟩, rfl⟩)
  · obtain ⟨v, hv, e2⟩ := hnear ⟨T' w, ⟨h, a5.le⟩, rfl⟩
    exact (tip_off hT a2).2 (show pt (ψ w) ∈ Y.trace by rw [b2, ← e2]; exact ⟨v, ⟨M.hu.1.le.trans hv.1, hv.2⟩, rfl⟩)

/-- **The points of `Y` before the merge, seen in the window `m` at the right bank.** -/
theorem rematch (hs : Y.Simple) (h0 : 0 ≤ σ) (hT : Tip q gY Y σ ψ b yl yr) (hu : u ∈ Ioo σ 1) {φ : ℂ → ℂ} {s e x₀ : ℝ} (hx : x₀ ∈ Ioo s e)
    (hφ : Mp φ s e) (hp : pt (φ x₀) = Y.run u) {τ : ℝ → ℝ} (hτ : ∀ x ∈ Ioo s x₀, τ x ∈ I ∧ τ x < u ∧ pt (φ x) = Y.run (τ x))
    {m : ℝ → ℝ} (hm : ContinuousOn m (Ioo 0 2)) (hm' : StrictMonoOn m (Ioo 0 2)) (hm1 : m 1 = yr u) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ x in 𝓝[<] x₀, x ∈ Ioo s x₀ ∧ τ x ∈ Ioo σ u ∧ ∃ w ∈ Ioo 1 (1 + η), m w = yr (τ x) ∧ ψ (yr (τ x)) = φ x := by
  have uI : u ∈ I := ⟨h0.trans hu.1.le, hu.2.le⟩
  have l1 : Tendsto τ (𝓝[<] x₀) (𝓝 u) := by
    refine time_lim (fun v hv e => hs hv uI e) (f := fun x : ℝ => pt (φ x)) ?_ ?_
    · rw [← hp]
      exact (OnePoint.continuous_coe.tendsto _).comp ((hφ.creal.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [Ioo_mem_nhdsLT hx.1] with x hx using ⟨(hτ x hx).1, (hτ x hx).2.2⟩
  have muc := Ioo_subset_Icc_self hu
  have l2 : Tendsto (fun x => yr (τ x)) (𝓝[<] x₀) (𝓝 (yr u)) := ((hT.contR u muc).continuousAt (Icc_mem_nhds hu.1 hu.2)).tendsto.comp l1
  have s1 : Icc 1 (1 + η / 2) ⊆ Ioo 0 2 := fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have h2 : yr u < m (1 + η / 2) := hm1 ▸ hm' ⟨by norm_num, by norm_num⟩ (s1 ⟨by linarith, le_rfl⟩) (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hx.1, l1.eventually (lt_mem_nhds hu.1), l2.eventually (gt_mem_nhds h2)] with x h3 h4 h5
  obtain ⟨a1, a2, a3⟩ := hτ x h3
  have h6 : τ x ∈ Icc σ 1 := ⟨h4.le, a2.le.trans hu.2.le⟩
  have h7 : yr u < yr (τ x) := hT.anti h6 muc a2
  obtain ⟨w, hw, e1⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 1 + η / 2 by linarith) (hm.mono s1) ⟨hm1 ▸ h7, h5⟩
  exact ⟨h3, ⟨h4, a2⟩, w, ⟨hw.1, by linarith [hw.2]⟩, e1, pt_inj ((hT.right _ h6).trans a3.symm)⟩

end IGBlueprint.Lib.N78_Mvq
