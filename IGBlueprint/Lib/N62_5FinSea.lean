import IGBlueprint.Lib.N62_5FinCrv

/-!
# Node 62.5: the seam

`seamStep`: a landed ray has exactly one seam between its corners, and near every point of an open bank the chart is read on one bank
of a past of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked part_ofFun map_ofFun)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r p : ℝ} {D : Set ℝ} {s₁ : ℝ} {φ E κ : ℝ → ℝ}

theorem Whl.nonconst (h : Whl z γ c x φ E) (hr : Lnd z γ x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t ∈ Icc a b, whl z (N43_1Fin.pos hWin z γ) (realPt x) φ t ≠ whl z (N43_1Fin.pos hWin z γ) (realPt x) φ a := by
  obtain ⟨ψ, h1, h2⟩ := h.strict hr
  by_contra! hcon
  obtain ⟨u, hu1, hu2⟩ := exists_between hab
  obtain ⟨v, hv1, hv2⟩ := exists_between hu2
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hu1, hu2.trans_le hb⟩
  have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hv1, hv2.trans_le hb⟩
  obtain ⟨t, ht, hne⟩ := not_const hr (h.clk.maps hv) (h.clk.mono hu hv hv1)
  have ht' : t ∈ Alive (around hWin z) γ := N28_2Fin.low_alive (h.clk.maps hv) ht.2.le
  have e1 : u < E t := by
    have := h.lt (h.clk.maps hu) ht' ht.1; rwa [h.clk.inv hu] at this
  have e2 : E t < v := by
    have := h.lt ht' (h.clk.maps hv) ht.2; rwa [h.clk.inv hv] at this
  have h1 := hcon (E t) ⟨(hu1.trans e1).le, (e2.trans hv2).le⟩
  have h2 := hcon u ⟨hu1.le, hu2.le⟩
  rw [← h2, h.mid ht', whl_mid hu] at h1
  exact hne (OnePoint.coe_injective h1)

/-- **A final part of the curve runs along it.** -/
theorem suffix_clock (h : Hyd z γ c x l r) (hW : Whl z γ c x φ E) {e : ℝ} (hs : ((linePiece p e).map c.hydroChart).suffixOf c) :
    ∃ σ : ℝ → ℝ, MonotoneOn σ (Icc 0 1) ∧ ContinuousOn σ (Icc 0 1) ∧ MapsTo σ (Icc 0 1) (Icc 0 1) ∧ σ 1 = 1 ∧
      ∀ m ∈ Icc (0 : ℝ) 1, pth c p e m = whl z (N43_1Fin.pos hWin z γ) (realPt x) φ (σ m) := by
  have hr := h.lnd
  obtain ⟨ψ, hψ, hψs⟩ := hW.strict hr
  set G := whl z (N43_1Fin.pos hWin z γ) (realPt x) φ with hG
  obtain ⟨τ, hτ, h1⟩ := hs
  rw [map_line h] at h1
  obtain ⟨ψ₁, hψ₁⟩ := exists_clocked (pth_cont h p e).continuousOn
  obtain ⟨w, hw, rfl⟩ := hψ.surj hτ
  rcases hw.2.eq_or_lt with rfl | hw1
  · refine ⟨fun _ => 1, monotoneOn_const, continuousOn_const, fun _ _ => ⟨zero_le_one, le_rfl⟩, rfl, fun m hm => ?_⟩
    have h2 : c.part (ψ 1) 1 = Curve.ofFun fun _ => G 1 := by
      rw [N62_7Fin.part_eq]
      congr 1
      funext s
      rw [hψ.one, sub_self, zero_mul, add_zero, hW.eq]
      have := hψ.run 1 ⟨zero_le_one, le_rfl⟩
      rwa [hψ.one] at this
    obtain ⟨ψ₂, hψ₂⟩ := exists_clocked (F := fun _ => G 1) continuousOn_const
    rw [h2] at h1
    rw [← hψ₁.run m hm, ← h1]
    obtain ⟨m', hm', h3⟩ := hψ₂.surj (hψ₁.maps hm)
    rw [← h3, hψ₂.run m' hm']
  · obtain ⟨h2, h3⟩ := part_ofFun hψ hψs (τ := w) ⟨hw.1, hw1⟩
    rw [← hW.eq] at h3
    rw [h3] at h1
    have hd : 0 < 1 - w := by linarith
    have hmap : ∀ {a}, a ∈ Icc (0 : ℝ) 1 → w + (1 - w) * a ∈ Icc (0 : ℝ) 1 := fun {a} ha =>
      ⟨by nlinarith [ha.1, hw.1], by nlinarith [ha.2]⟩
    obtain ⟨ψ₂, hψ₂⟩ := exists_clocked (F := fun r => G (w + (1 - w) * r))
      ((hW.cont.comp (by fun_prop : Continuous fun r : ℝ => w + (1 - w) * r)).continuousOn)
    have hs2 : StrictMonoOn ψ₂ (Icc 0 1) := hψ₂.strict fun a b ha hab hb => by
      obtain ⟨t, ht, hne⟩ := hW.nonconst hr (hmap ⟨ha, hab.le.trans hb⟩).1 (show w + (1 - w) * a < w + (1 - w) * b by nlinarith)
        (hmap ⟨ha.trans hab.le, hb⟩).2
      have e1 : w + (1 - w) * ((t - w) / (1 - w)) = t := by rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
      refine ⟨(t - w) / (1 - w), ⟨(le_div_iff₀ hd).2 (by linarith [ht.1]), (div_le_iff₀ hd).2 (by linarith [ht.2])⟩, ?_⟩
      simp only [e1]; exact hne
    have hsur : ∀ v ∈ Icc (0 : ℝ) 1, ∃ m ∈ Icc (0 : ℝ) 1, ψ₂ m = v := fun v hv => hψ₂.surj hv
    choose! g hg1' hg2' using hsur
    have hg1 : ∀ {v}, v ∈ Icc (0 : ℝ) 1 → g v ∈ Icc (0 : ℝ) 1 := fun {v} hv => hg1' v hv
    have hg2 : ∀ {v}, v ∈ Icc (0 : ℝ) 1 → ψ₂ (g v) = v := fun {v} hv => hg2' v hv
    have hgm : MonotoneOn g (Icc 0 1) := fun a ha b hb hab => by
      by_contra hn
      have := hs2 (hg1 hb) (hg1 ha) (not_le.1 hn)
      rw [hg2 ha, hg2 hb] at this
      linarith
    have hclk : N62_7Fin.Clk fun m => g (ψ₁ m) := ⟨fun a ha b hb hab => hgm (hψ₁.maps ha) (hψ₁.maps hb) (hψ₁.mono ha hb hab),
      fun a ha => hg1 (hψ₁.maps ha), fun v hv => by
        obtain ⟨m, hm, h4⟩ := hψ₁.surj (hψ₂.maps hv)
        exact ⟨m, hm, hs2.injOn (hg1 (hψ₁.maps hm)) hv (by rw [hg2 (hψ₁.maps hm), h4])⟩⟩
    refine ⟨fun m => w + (1 - w) * g (ψ₁ m), fun a ha b hb hab => ?_, ?_, fun a ha => hmap (hclk.maps ha), ?_, fun m hm => ?_⟩
    · have := hclk.mono ha hb hab
      simp only at this ⊢; nlinarith
    · exact continuousOn_const.add (continuousOn_const.mul hclk.cont)
    · have := hclk.one
      simp only at this ⊢; rw [this]; ring
    · have h4 := hψ₂.run _ (hclk.maps hm)
      rw [← h4, hg2 (hψ₁.maps hm), h1, hψ₁.run m hm]

/-- **A path along which the clock first decreases is no final part of the curve.** -/
theorem no_back (h : Hyd z γ c x l r) (hD : Dom z γ D s₁) {e m₀ : ℝ} {τ : ℝ → ℝ} (h0 : 0 < m₀) (h1 : m₀ ≤ 1)
    (hτ : ∀ m ∈ Ioo (0 : ℝ) m₀, τ m ∈ D ∧ hf c ((p + m * (e - p) : ℝ) : ℂ) = N43_1Fin.pos hWin z γ (τ m))
    (ha : StrictAntiOn τ (Ioo 0 m₀)) (hx : ∀ m ∈ Ioo (0 : ℝ) 1, hf c ((p + m * (e - p) : ℝ) : ℂ) ≠ x)
    (hi : InjOn (pth c p e) (Ioo 0 1)) : ¬ ((linePiece p e).map c.hydroChart).suffixOf c := by
  intro hs
  have hr := h.lnd
  obtain ⟨φ, E, hW⟩ := whole_of h.wlk
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := suffix_clock h hW hs
  have hsub : ∀ {m}, m ∈ Ioo (0 : ℝ) m₀ → m ∈ Icc (0 : ℝ) 1 := fun hm => ⟨hm.1.le, hm.2.le.trans h1⟩
  have hin : ∀ m ∈ Ioo (0 : ℝ) m₀, σ m ∈ Ioo (0 : ℝ) 1 ∧ N43_1Fin.pos hWin z γ (φ (σ m)) = N43_1Fin.pos hWin z γ (τ m) := by
    intro m hm
    have h2 := s5 m (hsub hm)
    have h3 := s3 (hsub hm)
    rw [pth_eq h] at h2
    have h4 : σ m ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne h3.1 fun h5 => ?_, lt_of_le_of_ne h3.2 fun h5 => ?_⟩
      · rw [← h5, whl_zero, (hτ m hm).2] at h2
        exact hr.ne (hD.sub (hτ m hm).1) (OnePoint.coe_injective h2)
      · rw [h5, whl_one] at h2
        exact hx m ⟨hm.1, hm.2.trans_le h1⟩ (OnePoint.coe_injective h2)
    rw [whl_mid h4, (hτ m hm).2] at h2
    exact ⟨h4, (OnePoint.coe_injective h2).symm⟩
  have hφ : ∀ m ∈ Ioo (0 : ℝ) m₀, ∀ m' ∈ Ioo (0 : ℝ) m₀, m < m' → φ (σ m) ≤ φ (σ m') := fun m hm m' hm' hmm =>
    hW.clk.mono.monotoneOn (hin m hm).1 (hin m' hm').1 (s1 (hsub hm) (hsub hm') hmm.le)
  have hout : ∀ m ∈ Ioo (0 : ℝ) m₀, φ (σ m) ∉ D := fun m hm h2 => by
    obtain ⟨m', h3, h4⟩ := exists_between hm.2
    have hm' : m' ∈ Ioo (0 : ℝ) m₀ := ⟨hm.1.trans h3, h4⟩
    have h5 := hφ m hm m' hm' h3
    have h6 : φ (σ m') ∈ D := by
      rcases h5.eq_or_lt with h7 | h7
      · rwa [← h7]
      · exact hD.up _ h2 _ (hW.clk.maps (hin m' hm').1) h7
    have h7 := ha hm hm' h3
    rw [← hD.inj h2 (hτ m hm).1 (hin m hm).2, ← hD.inj h6 (hτ m' hm').1 (hin m' hm').2] at h7
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_between h0
  have hm : m ∈ Ioo (0 : ℝ) m₀ := ⟨hm1, hm2⟩
  have hI := hW.clk.maps (hin m hm).1
  rcases hD.kind with h2 | ⟨u, hu, v, hv, huv, h2⟩
  · exact hout m hm (h2 ▸ hI)
  · have h3 : φ (σ m) ≤ u := not_lt.1 fun h4 => hout m hm (h2 ▸ ⟨hI, h4⟩)
    have huv' : u < v := by rw [h2] at hv; exact hv.2
    have hvI := hD.sub hv
    have hhit : ∀ t ∈ Alive (around hWin z) γ, φ (σ m) ≤ t → ∃ n ∈ Ioo (0 : ℝ) 1, σ n = E t := fun t ht hle => by
      have h4 := (hW.clk.back t ht).1
      have h5 : σ m ≤ E t := by
        by_contra hn
        have := hW.clk.mono h4 (hin m hm).1 (not_le.1 hn)
        rw [(hW.clk.back t ht).2] at this
        linarith
      have h6 : Icc m 1 ⊆ Icc 0 1 := Icc_subset_Icc hm1.le le_rfl
      obtain ⟨n, hn, h7⟩ := intermediate_value_Icc (hm2.le.trans h1) (s2.mono h6) (show E t ∈ Icc (σ m) (σ 1) from ⟨h5, by rw [s4]; exact h4.2.le⟩)
      refine ⟨n, ⟨hm1.trans_le hn.1, lt_of_le_of_ne hn.2 fun h8 => ?_⟩, h7⟩
      rw [h8, s4] at h7
      exact h4.2.ne h7.symm
    obtain ⟨n, hn, h4⟩ := hhit u hu h3
    obtain ⟨n', hn', h5⟩ := hhit v hvI (h3.trans huv'.le)
    have h6 : n = n' := hi hn hn' (by rw [s5 n ⟨hn.1.le, hn.2.le⟩, s5 n' ⟨hn'.1.le, hn'.2.le⟩, h4, h5, hW.mid hu, hW.mid hvI, huv])
    rw [← h6, h4] at h5
    exact (hW.lt hu hvI huv').ne h5

theorem uIoo_mem {p e m : ℝ} (hne : p ≠ e) (hm : m ∈ Ioo (0 : ℝ) 1) : p + m * (e - p) ∈ uIoo p e := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [uIoo_of_lt h]; exact ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩
  · rw [uIoo_of_gt h]; exact ⟨by nlinarith [hm.2], by nlinarith [hm.1]⟩

/-- A seam gives an injective path. -/
theorem inj_pth {e : ℝ} (hne : p ≠ e) (hi : InjOn c.hydroChart (realPt '' uIoo p e)) : InjOn (pth c p e) (Ioo 0 1) := by
  intro a ha b hb hab
  have h1 : realPt (p + a * (e - p)) = realPt (p + b * (e - p)) :=
    hi ⟨_, uIoo_mem hne ha, rfl⟩ ⟨_, uIoo_mem hne hb, rfl⟩ hab
  have h2 : p + a * (e - p) = p + b * (e - p) := by
    have := OnePoint.coe_injective h1
    exact_mod_cast this
  have h3 : (a - b) * (e - p) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · exact absurd (sub_eq_zero.1 h4).symm hne

/-- **The point of the tour is a seam.** -/
theorem Tour.seam (h : Hyd z γ c x l r) (hD : Dom z γ D s₁) (hT : Tour z γ c D l r p κ) : SeamOf c l r p := by
  have hp := hT.mem
  refine ⟨hp, fun s => ?_⟩
  -- the injectivity
  have hinj : ∀ S : Set ℝ, S ⊆ Ioo l r → p ∉ S → InjOn κ S → InjOn c.hydroChart (realPt '' S) := by
    rintro S hS hpS hi _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ he
    rw [h.f_real, h.f_real] at he
    have h1 := hT.val t (hS ht) fun h0 => hpS (h0 ▸ ht)
    have h2 := hT.val t' (hS ht') fun h0 => hpS (h0 ▸ ht')
    have h3 := OnePoint.coe_injective he
    rw [h1.2, h2.2] at h3
    rw [hi ht ht' (hD.inj h1.1 h2.1 h3)]
  cases s
  · have hd : 0 < p - l := sub_pos.2 hp.1
    have hmem : ∀ m ∈ Ioo (0 : ℝ) 1, p + m * (l - p) ∈ Ioo l p := fun m hm => ⟨by nlinarith [hm.2], by nlinarith [hm.1]⟩
    refine ⟨bank_suffix (τ := fun m => κ (p + m * (l - p))) h hD ((h.tip_iff l).2 (Or.inl rfl)) (fun m hm => ?_) fun a ha b hb hab => ?_, ?_⟩
    · have h1 := hmem m hm
      exact hT.val _ ⟨h1.1, h1.2.trans hp.2⟩ h1.2.ne
    · exact hT.anti (hmem b hb) (hmem a ha) (by nlinarith)
    · show InjOn _ (realPt '' uIoo p l)
      rw [uIoo_of_gt hp.1]
      exact hinj _ (Ioo_subset_Ioo le_rfl hp.2.le) (fun h0 => lt_irrefl _ h0.2) hT.anti.injOn
  · have hd : 0 < r - p := sub_pos.2 hp.2
    have hmem : ∀ m ∈ Ioo (0 : ℝ) 1, p + m * (r - p) ∈ Ioo p r := fun m hm => ⟨by nlinarith [hm.1], by nlinarith [hm.2]⟩
    refine ⟨bank_suffix (τ := fun m => κ (p + m * (r - p))) h hD ((h.tip_iff r).2 (Or.inr rfl)) (fun m hm => ?_) fun a ha b hb hab => ?_, ?_⟩
    · have h1 := hmem m hm
      exact hT.val _ ⟨hp.1.trans h1.1, h1.2⟩ h1.1.ne'
    · exact hT.mono (hmem a ha) (hmem b hb) (by nlinarith)
    · show InjOn _ (realPt '' uIoo p r)
      rw [uIoo_of_lt hp.2]
      exact hinj _ (Ioo_subset_Ioo hp.1.le le_rfl) (fun h0 => lt_irrefl _ h0.1) hT.mono.injOn

/-- **There is no other seam.** -/
theorem Tour.unique (h : Hyd z γ c x l r) (hD : Dom z γ D s₁) (hT : Tour z γ c D l r p κ) {p' : ℝ} (hs : SeamOf c l r p') : p' = p := by
  have hp := hT.mem
  have hp' := hs.1
  have hx : ∀ {e m : ℝ}, p' ≠ e → uIoo p' e ⊆ Ioo l r → m ∈ Ioo (0 : ℝ) 1 → hf c ((p' + m * (e - p') : ℝ) : ℂ) ≠ x :=
    fun hne hsub hm h0 => by
      have h1 := hsub (uIoo_mem hne hm)
      rcases (h.tip_iff _).1 h0 with h2 | h2
      · rw [h2] at h1; exact lt_irrefl _ h1.1
      · rw [h2] at h1; exact lt_irrefl _ h1.2
  rcases lt_trichotomy p' p with hlt | heq | hlt
  · exfalso
    obtain ⟨h1, h2⟩ : ((linePiece p' r).map c.hydroChart).suffixOf c ∧ InjOn c.hydroChart (realPt '' uIoo p' r) := hs.2 .right
    have hd : 0 < r - p' := sub_pos.2 hp'.2
    have hmem : ∀ m ∈ Ioo (0 : ℝ) ((p - p') / (r - p')), p' + m * (r - p') ∈ Ioo l p := fun m hm =>
      ⟨by nlinarith [hm.1, hp'.1], by have := (lt_div_iff₀ hd).1 hm.2; linarith⟩
    refine no_back (m₀ := (p - p') / (r - p')) (τ := fun m => κ (p' + m * (r - p'))) h hD (div_pos (by linarith) hd) ((div_le_one hd).2 (by linarith [hp.2]))
      (fun m hm => ?_) (fun a ha b hb hab => ?_) (fun m hm => hx hp'.2.ne (by rw [uIoo_of_lt hp'.2]; exact Ioo_subset_Ioo hp'.1.le le_rfl) hm)
      (inj_pth hp'.2.ne h2) h1
    · have h3 := hmem m hm
      exact hT.val _ ⟨h3.1, h3.2.trans hp.2⟩ h3.2.ne
    · exact hT.anti (hmem a ha) (hmem b hb) (by nlinarith)
  · exact heq
  · exfalso
    obtain ⟨h1, h2⟩ : ((linePiece p' l).map c.hydroChart).suffixOf c ∧ InjOn c.hydroChart (realPt '' uIoo p' l) := hs.2 .left
    have hd : 0 < p' - l := sub_pos.2 hp'.1
    have hmem : ∀ m ∈ Ioo (0 : ℝ) ((p' - p) / (p' - l)), p' + m * (l - p') ∈ Ioo p r := fun m hm =>
      ⟨by have := (lt_div_iff₀ hd).1 hm.2; linarith, by nlinarith [hm.1, hp'.2]⟩
    refine no_back (m₀ := (p' - p) / (p' - l)) (τ := fun m => κ (p' + m * (l - p'))) h hD (div_pos (by linarith) hd) ((div_le_one hd).2 (by linarith [hp.1]))
      (fun m hm => ?_) (fun a ha b hb hab => ?_) (fun m hm => hx hp'.1.ne' (by rw [uIoo_of_gt hp'.1]; exact Ioo_subset_Ioo le_rfl hp'.2.le) hm)
      (inj_pth hp'.1.ne' h2) h1
    · have h3 := hmem m hm
      exact hT.val _ ⟨hp.1.trans h3.1, h3.2⟩ h3.1.ne'
    · exact hT.mono (hmem b hb) (hmem a ha) (by nlinarith)

/-- **The seam.** -/
theorem seamStep : SeamStep := fun z γ c x l r h hpl => by
  obtain ⟨D, s₁, hD⟩ := exists_dom h.lnd hpl
  obtain ⟨p, κ, hT, hB⟩ := exists_tour h hpl hD
  exact ⟨p, hT.seam h hD, hB, fun p' hp' => hT.unique h hD hp'⟩

end IGBlueprint.Lib.N62_5Fin
