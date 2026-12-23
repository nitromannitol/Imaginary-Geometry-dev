import IGBlueprint.Lib.N36_2FinReaNear

/-!
# Node 47.3, `JoinStep`: a ray which passes close to a seed joins the ray of this seed close to it

`tail_near`: for every neighbourhood `O` of the seed `a` there is a neighbourhood `N` such that every ray which is in `N` at some time merges
with the ray from `a` before it leaves `O`, and the ray from `a` does not leave `O` before the merger. The reason is `near_pair` (the visits of the
contour) for a seed next to a simple point of the passing ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin
open IGBlueprint.Lib.N31_7Fin (Fork tr Sim tr_closed)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {a : ℂ} {c : Contour} {T : ℂ → ℝ}

/-- A match can be started later; the skipped part of the second path is a part of the first. -/
theorem mat_later_on {x y : ℝ → ℂ} {O : Set ℂ} {s t s' : ℝ} (h : Mat x y s t) (hs : s ≤ s') (hx : ∀ r ∈ Icc s s', x r ∈ O) :
    ∃ t', t ≤ t' ∧ Mat x y s' t' ∧ ∀ r ∈ Icc t t', y r ∈ O := by
  obtain ⟨e, he⟩ := h
  let a : Ici s := ⟨s', hs⟩
  have hq : ∀ q : Ici ((e a : Ici t) : ℝ), (q : ℝ) ∈ Ici t := fun q => mem_Ici.2 (le_trans (mem_Ici.1 (e a).2) (mem_Ici.1 q.2))
  let f : Ici s' ≃o Ici ((e a : Ici t) : ℝ) :=
    { toFun := fun r => ⟨e ⟨r, hs.trans r.2⟩, e.monotone (show a ≤ ⟨r, _⟩ from r.2)⟩
      invFun := fun q => ⟨e.symm ⟨q, hq q⟩, by
        have h1 : e a ≤ e (e.symm ⟨q, hq q⟩) := by
          rw [e.apply_symm_apply]; exact q.2
        exact e.le_iff_le.1 h1⟩
      left_inv := fun r => by simp
      right_inv := fun q => by
        have h2 : ((e (e.symm ⟨(q : ℝ), hq q⟩) : Ici t) : ℝ) = q :=
          congrArg Subtype.val (e.apply_symm_apply ⟨(q : ℝ), hq q⟩)
        exact Subtype.ext h2
      map_rel_iff' := fun {p q} => by
        show e ⟨p, _⟩ ≤ e ⟨q, _⟩ ↔ _
        rw [e.le_iff_le]; rfl }
  refine ⟨_, (e a).2, ⟨f, fun r => he ⟨r, hs.trans r.2⟩⟩, fun r hr => ?_⟩
  have h2 : e.symm ⟨r, hr.1⟩ ≤ a := by rw [e.symm_apply_le]; exact hr.2
  have h3 := he (e.symm ⟨r, hr.1⟩)
  rw [e.apply_symm_apply] at h3
  exact (show y r = _ from h3) ▸ hx _ ⟨(e.symm ⟨r, hr.1⟩).2, h2⟩

/-- The later part of a ray is away from its seed. -/
theorem seed_away {x : ℝ → ℂ} {z : ℂ} (hx : Ridge x z) (hz : ∀ r, x r ≠ z) (r₀ : ℝ) : ∃ N ∈ 𝓝 z, ∀ r, r₀ ≤ r → x r ∉ N := by
  have h1 : ∀ᶠ r in atTop, ‖z‖ + 1 ≤ ‖x r‖ := (tendsto_norm_cobounded_atTop.comp hx.top).eventually_ge_atTop _
  obtain ⟨B, hB⟩ := eventually_atTop.1 h1
  have h2 : IsClosed (x '' Icc r₀ B) := (isCompact_Icc.image hx.cont).isClosed
  have h3 : z ∉ x '' Icc r₀ B := fun ⟨r, _, h⟩ => hz r h
  refine ⟨ball z 1 ∩ (x '' Icc r₀ B)ᶜ, inter_mem (ball_mem_nhds _ one_pos) (h2.isOpen_compl.mem_nhds h3), fun r hr h => ?_⟩
  rcases le_total r B with h4 | h4
  · exact h.2 ⟨r, ⟨hr, h4⟩, rfl⟩
  · have h5 : dist (x r) z < 1 := h.1
    have h6 := norm_sub_norm_le (x r) z
    rw [dist_eq_norm] at h5
    linarith [hB r h4]

/-- **A ray which passes close to `a` joins the ray from `a` close to `a`.** -/
theorem tail_near (W : World k e e' S) (F : Full e e' S c T) (hS : dyadicSeeds ⊤ ⊆ S) (hf : ∀ v ∈ S, Fork (pth e v) (pth e))
    (hf' : ∀ v ∈ S, Fork (pth e' v) (pth e')) (ha : a ∈ S) {O : Set ℂ} (hO : O ∈ 𝓝 a) :
    ∃ N ∈ 𝓝 a, ∀ b ∈ S, b ≠ a → ∀ τ, pth e b τ ∈ N → ∃ s t, τ ≤ t ∧ Mat (pth e a) (pth e b) s t ∧ (∀ r ≤ s, pth e a r ∈ O) ∧
      ∀ r ∈ Icc τ t, pth e b r ∈ O := by
  obtain ⟨N₁, h1, hN₁o, haN₁⟩ := _root_.eventually_nhds_iff.1 (N36_2Fin.near_pair W F hS hf hf' ha hO)
  have hra := W.ridge ha
  obtain ⟨r₀, hr₀⟩ := eventually_atBot.1 (hra.bot.eventually_mem hO)
  obtain ⟨N₂, hN₂, h2⟩ := seed_away hra (pth_ne W ha) r₀
  refine ⟨N₁ ∩ (interior O ∩ interior N₂), inter_mem (hN₁o.mem_nhds haN₁) (inter_mem (interior_mem_nhds.2 hO) (interior_mem_nhds.2 hN₂)),
    fun b hb hba τ hτ => ?_⟩
  set N := N₁ ∩ (interior O ∩ interior N₂) with hN
  have hNo : IsOpen N := hN₁o.inter (isOpen_interior.inter isOpen_interior)
  have hNO : N ⊆ O := fun x hx => interior_subset hx.2.1
  have hrb := W.ridge hb
  obtain ⟨s₀, t₀, m₀, hl⟩ := least W ha hb hba.symm
  rcases le_or_gt t₀ τ with h3 | h3
  · -- the rays have merged before
    obtain ⟨s₁, -, m₁, -⟩ := m₀.symm.later h3
    refine ⟨s₁, τ, le_rfl, m₁.symm, fun r hr => hr₀ r (hr.trans ?_), fun r hr => ?_⟩
    · by_contra hn
      refine h2 s₁ (not_le.1 hn).le ?_
      rw [← m₁.pos]; exact interior_subset hτ.2.2
    · rw [le_antisymm hr.2 hr.1]; exact hNO hτ
  -- a simple point just after the time `τ`
  obtain ⟨ε, hε, h4⟩ : ∃ ε > 0, ∀ r ∈ Icc τ (τ + ε), pth e b r ∈ N := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hrb.cont.continuousAt.preimage_mem_nhds (hNo.mem_nhds hτ))
    exact ⟨ε / 2, by linarith, fun r hr => h (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])⟩
  set q₀ := min t₀ (τ + ε) with hq₀
  obtain ⟨t₁, ht₁, hsim, hoff⟩ := time_off W hb ha hba (show τ < q₀ from lt_min h3 (by linarith)) fun s t h => (min_le_left _ _).trans (hl t s h.symm).2
  obtain ⟨f, hfl⟩ := exists_flat (hrb.arc t₁)
  have hpN : pth e b t₁ ∈ N := h4 t₁ ⟨ht₁.1.le, ht₁.2.le.trans (min_le_right _ _)⟩
  have hO' : N ∩ (closure (pth e b '' (Ioo τ q₀)ᶜ))ᶜ ∩ {a}ᶜ ∈ 𝓝 (pth e b t₁) :=
    inter_mem (inter_mem (hNo.mem_nhds hpN) (isClosed_closure.isOpen_compl.mem_nhds (hsim _ (Ioo_mem_nhds ht₁.1 ht₁.2))))
      (isOpen_compl_singleton.mem_nhds fun h => hoff (Or.inl h))
  obtain ⟨u, hu, huO, -, s', t', hm, h5⟩ := hf b hb t₁ hsim f hfl _ hO' .right
  have hs' : s' ∈ Ioo τ q₀ := by
    by_contra hcon
    have h6 := (h5 t' le_rfl).1.2
    rw [← hm.pos] at h6
    exact h6 (subset_closure ⟨s', hcon, rfl⟩)
  have hbN : ∀ r ∈ Icc τ s', pth e b r ∈ N := fun r hr => h4 r ⟨hr.1, hr.2.trans (hs'.2.le.trans (min_le_right _ _))⟩
  obtain ⟨s₂, t₂, m₂, h6, h7⟩ := (h1 u huO.1.1.1 (hS hu) huO.2).1
  have htt : t' < t₂ := by
    by_contra hn
    obtain ⟨s₃, -, m₃, -⟩ := m₂.symm.later (not_lt.1 hn)
    exact ((hs'.2.trans_le (min_le_left _ _)).trans_le (hl s₃ s' (m₃.symm.trans hm.symm)).2).false
  obtain ⟨s₃, h8, m₃, h9⟩ := mat_later_on (O := O) hm.symm htt.le fun r hr => h7 r hr.2
  refine ⟨s₂, s₃, hs'.1.le.trans h8, m₂.trans m₃, h6, fun r hr => ?_⟩
  rcases le_total r s' with h | h
  · exact hNO (hbN r ⟨hr.1, h⟩)
  · exact h9 r ⟨h, hr.2⟩

end IGBlueprint.Lib.N47_3Fin
