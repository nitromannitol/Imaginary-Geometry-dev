import IGBlueprint.Lib.N72_3FinCfgLim

/-!
# Node 72.3, `CfgStep`: the ends of the walls in the half-plane

* `end_b`: the upper wall ends at the root. `foot`: the lower wall ends at a foot `q` in `(-1, 0)`, at the time `t₁`, before all visits of the new lower wall.
* `real_nw`: a new wall point on the axis is over an old point some sheets below.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N77_2Fin (deck_cancel)

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ : ℝ}

namespace Cx

variable (h : Cx e a b T d s E Y x₀ y₀ y₁)
include h

theorem nwa {y : ℝ} (hy : y < y₁) : a.pos y ∈ Nw a b y₁ x₀ := Or.inl ⟨y, hy, rfl⟩
theorem nwb {x : ℝ} (hx : x < x₀) : b.pos x ∈ Nw a b y₁ x₀ := Or.inr ⟨x, hx, rfl⟩

/-- **The upper wall ends at the root.** -/
theorem end_b : Tendsto (fun x => Fw b E (b.pos x)) (𝓝[<] x₀) (𝓝 0) := by
  rw [← h.Ys]
  refine fun V hV => ?_
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (h.cY.continuousAt.preimage_mem_nhds hV)
  obtain ⟨t, ht, x', hx', -, -, e1, -⟩ := h.fresh h.hx h.hy hε
  refine mem_map.2 ?_
  filter_upwards [Ioo_mem_nhdsLT hx'] with x hx
  obtain ⟨r, hr, e2⟩ := h.sf.bkc x' x hx.1 t e1
  obtain ⟨h2, h3⟩ := h.fw_visit (h.nwb hx.2) e2
  show Fw b E (b.pos x) ∈ V
  rw [← h3]
  exact h1 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])

/-- An axis point is over the past. -/
theorem rim' (r : ℝ) : ∃ t ≤ s, E (ax r) = deck ⌈r⌉ (d.L t) := h.rim r _ ⟨by linarith [Int.ceil_lt_add_one r], Int.le_ceil r⟩

/-- **The foot.** -/
theorem foot : ∃ t₁ > s, ∃ q ∈ Ioo (-1 : ℝ) 0, Y t₁ = ax q ∧ d.L t₁ = a.pos y₁ ∧ Tendsto (fun y => Fw b E (a.pos y)) (𝓝[<] y₁) (𝓝 (ax q)) ∧
    ∀ t, ∀ y < y₁, d.L t = a.pos y → t₁ < t := by
  set V : Set ℝ := {t | ∃ y < y₁, d.L t = a.pos y}
  have hV : V.Nonempty := by
    obtain ⟨t, e1⟩ := h.sf.wall (a.pos (y₁ - 1)) (Or.inl ⟨_, rfl⟩)
    exact ⟨t, _, by linarith, e1⟩
  have hVb : BddBelow V := ⟨s, fun t ⟨y, hy, e1⟩ => (h.fw_visit (h.nwa hy) e1).1.le⟩
  set t₁ := sInf V
  have hs1 : s ≤ t₁ := le_csInf hV fun t ⟨y, hy, e1⟩ => (h.fw_visit (h.nwa hy) e1).1.le
  have hlt : ∀ t, ∀ y < y₁, d.L t = a.pos y → t₁ < t := fun t y hy e1 => by
    obtain ⟨r, hr, e2⟩ := h.sf.bka y ((y + y₁) / 2) (by linarith) t e1
    exact (csInf_le hVb ⟨_, by linarith, e2⟩).trans_lt hr
  -- visits right after the infimum
  have key : ∀ ε > 0, ∀ᶠ y in 𝓝[<] y₁, ∃ r ∈ Ioo t₁ (t₁ + ε), d.L r = a.pos y := fun ε hε => by
    obtain ⟨t, ⟨y, hy, e1⟩, ht⟩ := exists_lt_of_csInf_lt hV (show sInf V < t₁ + ε by linarith)
    filter_upwards [Ioo_mem_nhdsLT hy] with y' hy'
    obtain ⟨r, hr, e2⟩ := h.sf.bka y y' hy'.1 t e1
    exact ⟨r, ⟨hlt r y' hy'.2 e2, by linarith⟩, e2⟩
  have lim : ∀ {Z : Type} [TopologicalSpace Z] (F : ℝ → Z) (G : ℂ → Z), Continuous F → (∀ y < y₁, ∀ r, d.L r = a.pos y → F r = G (a.pos y)) →
      Tendsto (fun y => G (a.pos y)) (𝓝[<] y₁) (𝓝 (F t₁)) := fun {Z} _ F G hF hG => by
    refine fun W hW => ?_
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 (hF.continuousAt.preimage_mem_nhds hW)
    refine mem_map.2 ?_
    filter_upwards [key ε hε, self_mem_nhdsWithin] with y ⟨r, hr, e1⟩ hy
    rw [mem_preimage, ← hG y hy r e1]
    exact h1 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have h2 : d.L t₁ = a.pos y₁ := tendsto_nhds_unique (lim d.L id h.cL fun y _ r e1 => e1) (h.la.cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have h3 : Tendsto (fun y => Fw b E (a.pos y)) (𝓝[<] y₁) (𝓝 (Y t₁)) := lim Y (Fw b E) h.cY fun y hy r e1 => (h.fw_visit (h.nwa hy) e1).2
  have h4 : s < t₁ := by
    rcases hs1.eq_or_lt with h5 | h5
    · exact absurd ⟨y₁, by rw [h5]; exact h2.symm⟩ (h.tip_free h.hx)
    · exact h5
  obtain ⟨t', ht', e3⟩ := (h.old_a y₁).2 le_rfl
  have h5 : (Y t₁).re = 0 := by
    refine le_antisymm (h.Yre _) (not_lt.1 fun h5 => ?_)
    refine h.out (Y t₁) h5 0 t' ht' ?_
    rw [h.tim _ h4.le, h2, dz, e3]
  obtain ⟨q, hq⟩ := ax_of h5
  refine ⟨t₁, h4, q, ?_, hq, h2, hq ▸ h3, hlt⟩
  obtain ⟨t, ht, e4⟩ := h.rim' q
  rw [← hq, h.tim _ h4.le, h2] at e4
  have h6 : ⌈q⌉ = 0 := by
    rcases lt_trichotomy ⌈q⌉ 0 with h6 | h6 | h6
    · exfalso
      have e5 : deck (-⌈q⌉) (a.pos y₁) = d.L t := by rw [e4, deck_cancel]
      obtain ⟨-, h7⟩ := h.sheets (j := -⌈q⌉) (by omega) (h.a_bd y₁) (e5 ▸ h.bd t)
      obtain ⟨x', hx'⟩ := h7 1 (by norm_num) (by omega)
      have h8 : Old d s (deck 1 (a.pos y₁)) := h.old_down h.hx h.hy (hx' ▸ h.b_bd x') (j := -⌈q⌉ - 1) (by omega) ⟨t, ht, by rw [dk, sub_add_cancel, e5]⟩
      rw [← hx', h.old_b'] at h8
      rcases h8.eq_or_lt with h9 | h9
      · subst h9
        exact h.lt.ne (h.la.inj (deck_inj 1 (hx'.symm.trans h.hy)))
      · exact absurd (h.ord1 h.hy hx' h9) (not_lt.2 h.lt.le)
    · exact h6
    · exfalso
      obtain ⟨-, h7⟩ := h.sheets (j := ⌈q⌉) (by omega) (h.bd t) (e4 ▸ h.a_bd y₁)
      have h8 := h.sf.con (a.pos y₁) ⟨⟨_, rfl⟩, e4 ▸ h7 _ h6 le_rfl⟩ 0 t' t₁ (by rw [dz, e3]) (by rw [dz, h2])
      linarith
  have h7 : (0:ℝ) = (0:ℤ) := by simp
  refine ⟨by have := (Int.ceil_eq_iff.1 h6).1; push_cast at this; linarith, lt_of_le_of_ne (by have := (Int.ceil_eq_iff.1 h6).2; push_cast at this; exact this) fun h8 => ?_⟩
  exact h.ret t₁ h4 0 (by rw [hq, h8, ← h7])

/-- **A new wall point on the axis.** -/
theorem real_nw {u : ℂ} (hu : u ∈ Nw a b y₁ x₀) {r : ℝ} (hr : Fw b E u = ax r) : 1 ≤ ⌈r⌉ ∧ r ∈ Ioo ((⌈r⌉ : ℝ) - 1) ⌈r⌉ ∧ ∃ t ≤ s, u = deck ⌈r⌉ (d.L t) := by
  obtain ⟨t, ht, e1⟩ := h.rim' r
  rw [← hr, (h.fw_spec hu).2] at e1
  have h1 : 1 ≤ ⌈r⌉ := by
    by_contra hn
    exact h.new_low h.hx h.hy (h.nw_bd hu) (h.nw_new hu) ⟨_, by show ⌈r⌉ ≤ 0; omega, t, ht, e1⟩
  refine ⟨h1, ⟨by linarith [Int.ceil_lt_add_one r], lt_of_le_of_ne (Int.le_ceil r) fun h2 => ?_⟩, t, ht, e1⟩
  obtain ⟨t', e2⟩ : ∃ t', d.L t' = u := h.sf.wall u (by
    rcases hu with ⟨y, -, rfl⟩ | ⟨x, -, rfl⟩; exacts [Or.inl ⟨y, rfl⟩, Or.inr ⟨x, rfl⟩])
  obtain ⟨h3, h4⟩ := h.fw_visit hu e2
  exact h.ret t' h3 ⌈r⌉ (by rw [h4, hr, ← h2])

end Cx

end IGBlueprint.Lib.N72_3Fin.Cfg
