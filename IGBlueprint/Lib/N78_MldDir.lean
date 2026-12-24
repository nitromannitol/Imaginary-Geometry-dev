import IGBlueprint.Lib.N28_4FinGerm
import IGBlueprint.Lib.N9_4CutLocal
import IGBlueprint.Lib.N79_1CrossSets

/-!
# Node 78.1, `LandStep`: a path which runs on a simple curve

`run_time`: a path `p` of locally simple arcs which runs on a simple curve `X`, where `X` runs along paths which `p` never follows in the opposite
direction: then the time of `X` at the point of `p` is continuous and strictly increasing. `run_clock`: when `p` tends to the point of `X` at the time `t`, then `X` on
`[u,t)` runs along `p`, forward.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol Co neg LocArc)
open IGBlueprint.Lib.N28_4Fin (Germ)

/-- A function which increases a little after each time is strictly increasing. -/
theorem mono_of_local {A : Set ℝ} (hA : A.OrdConnected) {ψ : ℝ → ℝ} (hc : ContinuousOn ψ A)
    (h : ∀ s ∈ A, ∀ y ∈ A, s < y → ∃ r ∈ Ioc s y, ∀ x ∈ Ioc s r, ψ s < ψ x) : StrictMonoOn ψ A := by
  have weak : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → ψ a ≤ ψ b := by
    intro a ha b hb hab
    have hI : Icc a b ⊆ A := hA.out ha hb
    have hcl : IsClosed ({r | r ∈ Icc a b ∧ ψ a ≤ ψ r} ∩ Icc a b) := by
      have h1 : {r | r ∈ Icc a b ∧ ψ a ≤ ψ r} ∩ Icc a b = Icc a b ∩ ψ ⁻¹' Ici (ψ a) := by
        ext r; constructor
        · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h1⟩
      rw [h1]; exact (hc.mono hI).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    refine (hcl.Icc_subset_of_forall_exists_gt ⟨⟨le_rfl, hab⟩, le_rfl⟩ ?_ ⟨hab, le_rfl⟩).2
    rintro x ⟨⟨hx, hx1⟩, hx2⟩ y hy
    obtain ⟨r, hr, hr1⟩ := h x (hI hx) b hb hx2.2
    have hm : min r y ∈ Ioc x r := ⟨lt_min hr.1 hy, min_le_left _ _⟩
    exact ⟨min r y, ⟨⟨hx.1.trans hm.1.le, hm.2.trans hr.2⟩, hx1.trans (hr1 _ hm).le⟩, hm.1, min_le_right _ _⟩
  intro a ha b hb hab
  obtain ⟨r, hr, hr1⟩ := h a ha b hb hab
  exact (hr1 r ⟨hr.1, le_rfl⟩).trans_le (weak r (hA.out ha hb ⟨hr.1.le, hr.2⟩) b hb hr.2)

variable {X : Curve} {p : ℝ → ℂ} {A : Set ℝ}

/-- **The time of the curve at the points of the path.** -/
theorem run_time (hX : X.Simple) (hA : A.OrdConnected) (harc : ∀ s ∈ A, LocArc p s) (hT : ∀ s ∈ A, pt (p s) ∈ X.trace)
    (h0 : ∀ s ∈ A, pt (p s) ≠ X.run 0) (h1 : ∀ s ∈ A, pt (p s) ≠ X.run 1)
    (hR : ∀ s ∈ A, ∀ τ ∈ Ioo (0:ℝ) 1, X.run τ = pt (p s) → ∃ (c : ℝ → ℂ) (τ' : ℝ), Germ (fun x => value (X.run x)) c τ τ' ∧ ¬ Co p (neg c) s (-τ')) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ A ∧ StrictMonoOn ψ A ∧ (∀ s ∈ A, ψ s ∈ Ioo (0:ℝ) 1 ∧ X.run (ψ s) = pt (p s)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ l : Filter ℝ, l ≤ 𝓟 A → Tendsto (fun s => pt (p s)) l (𝓝 (X.run t)) → Tendsto ψ l (𝓝 t) := by
  have hXc : ContinuousOn X.run (Icc 0 1) := (N17_2Window.continuous_run X).continuousOn
  have hinv : ContinuousOn (Function.invFunOn X.run (Icc 0 1)) (X.run '' Icc 0 1) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨X.run '' (Icc 0 1 ∩ C), ((isCompact_Icc.inter_right hC).image_of_continuousOn
      (hXc.mono inter_subset_left)).isClosed, ?_⟩
    ext y; constructor
    · rintro ⟨h2, h3⟩
      exact ⟨⟨_, ⟨Function.invFunOn_mem h3, h2⟩, Function.invFunOn_eq h3⟩, h3⟩
    · rintro ⟨⟨x, ⟨h2, h3⟩, rfl⟩, h4⟩
      refine ⟨?_, h4⟩
      show Function.invFunOn X.run (Icc 0 1) (X.run x) ∈ C
      rwa [hX (Function.invFunOn_mem h4) h2 (Function.invFunOn_eq h4)]
  set ψ : ℝ → ℝ := fun s => Function.invFunOn X.run (Icc 0 1) (pt (p s)) with hψ
  have hpc : ContinuousOn p A := fun s hs => (harc s hs).contAt.continuousWithinAt
  have hc : ContinuousOn ψ A := hinv.comp (OnePoint.continuous_coe.comp_continuousOn hpc) hT
  have hs : ∀ s ∈ A, ψ s ∈ Ioo (0:ℝ) 1 ∧ X.run (ψ s) = pt (p s) := fun s hs => by
    have h2 : ψ s ∈ Icc (0:ℝ) 1 := Function.invFunOn_mem (hT s hs)
    have h3 : X.run (ψ s) = pt (p s) := Function.invFunOn_eq (hT s hs)
    exact ⟨⟨h2.1.lt_of_ne fun h => h0 s hs (by rw [← h3, ← h]), h2.2.lt_of_ne fun h => h1 s hs (by rw [← h3, h])⟩, h3⟩
  have hval : ∀ s ∈ A, value (X.run (ψ s)) = p s := fun s h => by rw [(hs s h).2, N79_1Cross.value_pt]
  refine ⟨ψ, hc, mono_of_local hA hc fun s hsA y hy hsy => ?_, hs, fun t ht l hl hlim => ?_⟩
  · obtain ⟨d, hd, -, hdi⟩ := harc s hsA
    set u := min y (s + d) with hu
    have hsu : s < u := lt_min hsy (by linarith)
    have hIA : Icc s u ⊆ A := (Icc_subset_Icc_right (min_le_left _ _)).trans (hA.out hsA hy)
    have hinj : InjOn ψ (Icc s u) := fun x hx x' hx' e => by
      have hs' : Icc s u ⊆ Icc (s - d) (s + d) := Icc_subset_Icc (by linarith) (min_le_right _ _)
      refine hdi (hs' hx) (hs' hx') ?_
      rw [← hval x (hIA hx), ← hval x' (hIA hx'), e]
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hsu.le (hc.mono hIA) hinj with hm | hm
    · exact ⟨u, ⟨hsu, min_le_left _ _⟩, fun x hx => hm ⟨le_rfl, hsu.le⟩ ⟨hx.1.le, hx.2⟩ hx.1⟩
    · exfalso
      obtain ⟨c, τ', ⟨ε, hε, σ, e, hF⟩, hno⟩ := hR s hsA _ (hs s hsA).1 (hs s hsA).2
      have h3 : ∀ᶠ r in 𝓝[Icc s u] s, ψ s - ε < ψ r := (hc.mono hIA s ⟨le_rfl, hsu.le⟩).eventually (lt_mem_nhds (by linarith))
      rw [nhdsWithin_Icc_eq_nhdsGE hsu] at h3
      obtain ⟨u₁, hu₁, h4⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h3
      have hu₁ : s < u₁ := hu₁
      set u₂ := min u u₁
      have h5 : s < u₂ := lt_min hsu hu₁
      have h6 : Icc s u₂ ⊆ Icc s u := Icc_subset_Icc_right (min_le_left _ _)
      have h7 : MapsTo ψ (Icc s u₂) (Icc (ψ s - ε) (ψ s + ε)) := fun r hr =>
        ⟨(h4 ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).le, (hm.antitoneOn ⟨le_rfl, hsu.le⟩ (h6 hr) hr.1).trans (by linarith)⟩
      refine hno ⟨u₂, h5, fun r => -σ (ψ r), by show -σ (ψ s) = -τ'; rw [e], ?_, fun x hx x' hx' h => ?_, fun r hr => ?_⟩
      · exact (hF.cont.comp (hc.mono (h6.trans hIA)) h7).neg
      · exact neg_lt_neg (hF.mono (h7 hx') (h7 hx) (hm (h6 hx) (h6 hx') h))
      · show c (- -σ (ψ r)) = p r
        rw [neg_neg, hF.pos _ (h7 hr)]; exact hval r (hIA (h6 hr))
  · have h2 : ContinuousWithinAt (Function.invFunOn X.run (Icc 0 1)) (X.run '' Icc 0 1) (X.run t) := hinv _ ⟨t, ht, rfl⟩
    have h3 : Function.invFunOn X.run (Icc 0 1) (X.run t) = t :=
      hX (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht (Function.invFunOn_eq ⟨t, ht, rfl⟩)
    have h4 := h2.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, mem_of_superset (le_principal_iff.1 hl) hT⟩)
    rwa [h3] at h4

/-- **The curve runs along the path, forward, up to the limit point.** -/
theorem run_clock (hX : X.Simple) (hA : A.OrdConnected) {s₀ : ℝ} (h₀ : IsLeast A s₀) (hup : ∀ s ∈ A, ∃ s' ∈ A, s < s') (harc : ∀ s ∈ A, LocArc p s)
    (hT : ∀ s ∈ A, pt (p s) ∈ X.trace) (h0 : ∀ s ∈ A, pt (p s) ≠ X.run 0) (h1 : ∀ s ∈ A, pt (p s) ≠ X.run 1)
    (hR : ∀ s ∈ A, ∀ τ ∈ Ioo (0:ℝ) 1, X.run τ = pt (p s) → ∃ (c : ℝ → ℂ) (τ' : ℝ), Germ (fun x => value (X.run x)) c τ τ' ∧ ¬ Co p (neg c) s (-τ'))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓟 A) (hl' : ∀ s ∈ A, ∀ᶠ r in l, s < r)
    (hlim : Tendsto (fun s => pt (p s)) l (𝓝 (X.run t))) :
    ∃ u ∈ Ioo 0 t, ∃ f : ℝ → ℝ, StrictMonoOn f (Ico u t) ∧ ContinuousOn f (Ico u t) ∧ ∀ r ∈ Ico u t, f r ∈ A ∧ X.run r = pt (p (f r)) := by
  obtain ⟨ψ, hc, hm, hs, hψ⟩ := run_time hX hA harc hT h0 h1 hR
  have hψt := hψ t ht l hl hlim
  have hlt : ∀ s ∈ A, ψ s < t := fun s h => by
    obtain ⟨s', h', hss⟩ := hup s h
    refine (hm h h' hss).trans_le (ge_of_tendsto hψt ?_)
    filter_upwards [hl' s' h', le_principal_iff.1 hl] with r h2 h3 using (hm h' h3 h2).le
  have him : ψ '' A = Ico (ψ s₀) t := by
    refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨s, h, rfl⟩; exact ⟨hm.monotoneOn h₀.1 h (h₀.2 h), hlt s h⟩
    · obtain ⟨s, h2, h3⟩ := ((hψt.eventually (lt_mem_nhds hr.2)).and (le_principal_iff.1 hl)).exists
      obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (h₀.2 h3) (hc.mono (hA.out h₀.1 h3)) ⟨hr.1, h2.le⟩
      exact ⟨v, hA.out h₀.1 h3 hv, rfl⟩
  have hO : (ψ '' A).OrdConnected := him ▸ ordConnected_Ico
  set e := StrictMonoOn.orderIso ψ A hm
  set f : ℝ → ℝ := fun r => if h : r ∈ ψ '' A then (e.symm ⟨r, h⟩ : ℝ) else 0 with hf
  have hfe : ∀ r (h : r ∈ ψ '' A), f r = (e.symm ⟨r, h⟩ : ℝ) := fun r h => dite_eq_left_of_eq_true (eq_true h)
  have hψf : ∀ r ∈ ψ '' A, f r ∈ A ∧ ψ (f r) = r := fun r h => by
    rw [hfe r h]
    exact ⟨(e.symm ⟨r, h⟩).2, congrArg Subtype.val (e.apply_symm_apply ⟨r, h⟩)⟩
  refine ⟨ψ s₀, ⟨(hs s₀ h₀.1).1.1, hlt s₀ h₀.1⟩, f, ?_, ?_, fun r hr => ?_⟩
  · rw [← him]; intro x hx y hy hxy
    rw [hfe x hx, hfe _ hy]; exact e.symm.strictMono (show (⟨x, hx⟩ : ψ '' A) < ⟨y, hy⟩ from hxy)
  · rw [← him, continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun r : ψ '' A => (e.symm r : ℝ) := continuous_subtype_val.comp e.symm.continuous
    exact h2.congr fun r => (hfe r r.2).symm
  · rw [← him] at hr
    obtain ⟨h2, h3⟩ := hψf r hr
    refine ⟨h2, ?_⟩
    rw [← (hs _ h2).2, h3]

end IGBlueprint.Lib.N78_Mld
