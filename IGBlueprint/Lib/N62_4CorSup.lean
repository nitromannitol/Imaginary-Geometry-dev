import IGBlueprint.Lib.N62_4CorSame
import IGBlueprint.Lib.N3_2FullBranch

/-! The agreement of two curves has no last time, provided it can always be continued. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_4Cor

open IGBlueprint

/-- The two curves agree up to the time `t` of the first one, before the end of the second one. -/
def SameTo (Φ Γ : SphereMap) (S : Region) (c d : Curve) (t : ℝ) : Prop :=
  ∃ e q, q < 1 ∧ Same Φ Γ S c d e t q

variable {Φ Γ : SphereMap} {S : Region} {c d : Curve}

theorem SameTo.mono {t s : ℝ} (h : SameTo Φ Γ S c d t) (h0 : 0 ≤ s) (hs : s ≤ t) :
    SameTo Φ Γ S c d s := by
  obtain ⟨e, q, hq, h⟩ := h
  have hs' : s ∈ Icc 0 t := ⟨h0, hs⟩
  exact ⟨e, e s, ((h.2.1 ▸ mem_image_of_mem e hs' : e s ∈ Icc 0 q).2).trans_lt hq, h.mono hs'⟩

/-- Agreement at all times before `T` gives agreement at `T`, unless the second curve ends there. -/
theorem sameTo_limit (hK : IsCompact S) (hΦ : ContinuousOn Φ S) (hi : InjOn Φ S)
    (hΓ : ContinuousOn Γ S) (hd : InjOn d.run (Ico 0 1)) {T : ℝ} (hT : 0 < T) (hT1 : T < 1)
    (h : ∀ t, 0 ≤ t → t < T → SameTo Φ Γ S c d t) {p : Sph} (hp : p ∈ S) (hc : c.run T = Φ p)
    (hend : d.run 1 ≠ Γ p) : SameTo Φ Γ S c d T := by
  choose! e q hq1 hS using h
  have hz (t : ℝ) (h0 : 0 ≤ t) (ht : t < T) := (hS t h0 ht).zero h0
  -- the point seen at each time
  have hpt (t : ℝ) (h0 : 0 ≤ t) (ht : t < T) : ∃ x ∈ S, c.run t = Φ x ∧ d.run (q t) = Γ x := by
    have := (hS t h0 ht).2.2 t ⟨h0, le_rfl⟩
    rwa [(hz t h0 ht).2.1] at this
  have hcon {τ t : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ t) (ht : t < T) : e t τ = q τ := by
    have h0t := h0.trans hτ
    obtain ⟨x, hx, hx1, hx2⟩ := (hS t h0t ht).2.2 τ ⟨h0, hτ⟩
    obtain ⟨y, hy, hy1, hy2⟩ := hpt τ h0 (hτ.trans_lt ht)
    have hxy : x = y := hi hx hy (hx1.symm.trans hy1)
    have hm : e t τ ∈ Icc 0 (q t) := (hS t h0t ht).2.1 ▸ mem_image_of_mem _ ⟨h0, hτ⟩
    exact hd ⟨hm.1, hm.2.trans_lt (hq1 t h0t ht)⟩
      ⟨(hz τ h0 (hτ.trans_lt ht)).2.2, hq1 τ h0 (hτ.trans_lt ht)⟩ (hx2.trans (hxy ▸ hy2.symm))
  have hmono {τ t : ℝ} (h0 : 0 ≤ τ) (hτ : τ < t) (ht : t < T) : q τ < q t := by
    have h0t := h0.trans hτ.le
    rw [← hcon h0 hτ.le ht, ← hcon h0t le_rfl ht]
    exact (hS t h0t ht).1 ⟨h0, hτ.le⟩ ⟨h0t, le_rfl⟩ hτ
  have hne : (q '' Ico 0 T).Nonempty := ⟨q 0, 0, ⟨le_rfl, hT⟩, rfl⟩
  have hbd : BddAbove (q '' Ico 0 T) := ⟨1, by
    rintro _ ⟨t, ht, rfl⟩; exact (hq1 t ht.1 ht.2).le⟩
  set Q := sSup (q '' Ico 0 T) with hQ
  have hle (t : ℝ) (h0 : 0 ≤ t) (ht : t < T) : q t < Q :=
    (hmono h0 (show t < (t + T) / 2 by linarith) (by linarith)).trans_le
      (le_csSup hbd ⟨_, ⟨by linarith, by linarith⟩, rfl⟩)
  have hQ1 : Q ≤ 1 := csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact (hq1 t ht.1 ht.2).le)
  have hQ0 : 0 ≤ Q := (hz 0 le_rfl hT).2.2.trans (hle 0 le_rfl hT).le
  have hlim : Tendsto q (𝓝[<] T) (𝓝 Q) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨t, ht, rfl⟩, hat⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      exact hat.trans (hmono ht.1 hs.1 hs.2)
    · filter_upwards [Ioo_mem_nhdsLT hT] with s hs
      exact (hle s hs.1.le hs.2).trans ha
  have hrun (x : Curve) : Continuous x.run := N17_2Window.continuous_run x
  have hdQ : d.run Q = Γ p := by
    have h1 : Tendsto (fun t => d.run (q t)) (𝓝[<] T) (𝓝 (d.run Q)) :=
      ((hrun d).tendsto Q).comp hlim
    have hinv : ContinuousOn (InverseOn Φ S) (Φ '' S) := _root_.IGBlueprint.Lib.N14_1.continuousOn_inverseOn hK hΦ hi
    have hl (x : Sph) (hx : x ∈ S) : InverseOn Φ S (Φ x) = x := by
      have := Classical.epsilon_spec (p := fun y => y ∈ S ∧ Φ y = Φ x) ⟨x, hx, rfl⟩
      exact hi this.1 hx this.2
    have hmem : ∀ᶠ t in 𝓝[<] T, 0 ≤ t ∧ t < T := by
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs using ⟨hs.1.le, hs.2⟩
    have h2 : Tendsto c.run (𝓝[<] T) (𝓝[Φ '' S] (Φ p)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hc ▸ ((hrun c).tendsto T).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [hmem] with t ht
      obtain ⟨x, hx, hx1, -⟩ := hpt t ht.1 ht.2
      exact ⟨x, hx, hx1.symm⟩
    have h3 : Tendsto (fun t => InverseOn Φ S (c.run t)) (𝓝[<] T) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (hinv (Φ p) ⟨p, hp, rfl⟩).tendsto.comp h2
        rwa [hl p hp] at this
      · filter_upwards [hmem] with t ht
        obtain ⟨x, hx, hx1, -⟩ := hpt t ht.1 ht.2
        rw [hx1, hl x hx]; exact hx
    refine tendsto_nhds_unique h1 (((hΓ p hp).tendsto.comp h3).congr' ?_)
    filter_upwards [hmem] with t ht
    obtain ⟨x, hx, hx1, hx2⟩ := hpt t ht.1 ht.2
    rw [Function.comp_apply, hx1, hl x hx, hx2]
  have hQlt : Q < 1 := lt_of_le_of_ne hQ1 fun he => hend (he ▸ hdQ)
  let e' := fun τ => if τ < T then q τ else Q
  have he1 {τ : ℝ} (h : τ < T) : e' τ = q τ := ite_eq_left h
  have he2 : e' T = Q := ite_eq_right (lt_irrefl T)
  refine ⟨e', Q, hQlt, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxT := hxy.trans_le hy.2
    rw [he1 hxT]
    rcases hy.2.eq_or_lt with rfl | hyT
    · rw [he2]; exact hle x hx.1 hxT
    · rw [he1 hyT]; exact hmono hx.1 hxy hyT
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx.2.eq_or_lt with rfl | hxT
      · rw [he2]; exact ⟨hQ0, le_rfl⟩
      · rw [he1 hxT]; exact ⟨(hz x hx.1 hxT).2.2, (hle x hx.1 hxT).le⟩
    · intro hy
      rcases hy.2.eq_or_lt with rfl | hyQ
      · exact ⟨T, ⟨hT.le, le_rfl⟩, he2⟩
      · obtain ⟨_, ⟨t, ht, rfl⟩, hyt⟩ := exists_lt_of_lt_csSup hne hyQ
        obtain ⟨x, hx, hxy⟩ : y ∈ e t '' Icc 0 t := (hS t ht.1 ht.2).2.1 ▸ ⟨hy.1, hyt.le⟩
        have hxT := hx.2.trans_lt ht.2
        exact ⟨x, ⟨hx.1, hxT.le⟩, by rw [he1 hxT, ← hcon hx.1 hx.2 ht.2, hxy]⟩
  · intro τ hτ
    rcases hτ.2.eq_or_lt with rfl | hτT
    · exact ⟨p, hp, hc, by rw [he2, hdQ]⟩
    · rw [he1 hτT]; exact hpt τ hτ.1 hτT

/-- Real induction for the agreement. -/
theorem sameTo_all {d' t₀ : ℝ} (h0 : 0 < t₀) (ht₀ : SameTo Φ Γ S c d t₀)
    (hstep : ∀ T, 0 < T → T < d' → (∀ t, 0 ≤ t → t < T → SameTo Φ Γ S c d t) →
      ∃ t' > T, SameTo Φ Γ S c d t') : ∀ t, 0 ≤ t → t < d' → SameTo Φ Γ S c d t := by
  intro t h0t htd
  by_contra hn
  let A := {x | 0 ≤ x ∧ ¬ SameTo Φ Γ S c d x}
  have hA : t ∈ A := ⟨h0t, hn⟩
  have hbd : BddBelow A := ⟨0, fun x hx => hx.1⟩
  have hlow : ∀ x ∈ A, t₀ ≤ x := fun x hx => by
    by_contra! h; exact hx.2 (ht₀.mono hx.1 h.le)
  have hT : 0 < sInf A := h0.trans_le (le_csInf ⟨t, hA⟩ hlow)
  obtain ⟨t', ht', hS⟩ := hstep (sInf A) hT ((csInf_le hbd hA).trans_lt htd) fun x hx hxT => by
    by_contra h; exact (csInf_le hbd ⟨hx, h⟩).not_gt hxT
  obtain ⟨y, hy, hyt⟩ := exists_lt_of_csInf_lt ⟨t, hA⟩ ht'
  exact hy.2 (hS.mono hy.1 hyt.le)

end IGBlueprint.Lib.N62_4Cor
