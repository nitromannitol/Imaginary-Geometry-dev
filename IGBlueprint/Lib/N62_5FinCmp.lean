import IGBlueprint.Lib.N62_5FinDom
import IGBlueprint.Lib.N62_2FinChr

/-!
# Node 62.5: the chart on the past of the ray

For a late time `q` the points between the corners whose values lie on the ray before `q` contain an interval `(a, b)` around any given
compact set, with both ends over the point of the time `q` (`exists_comp`). `frame_at`: there the chart is read in the cover of the past,
with one point `p` over the first access; to the right of `p` it follows the left bank, to the left of `p` the right bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Reads Lb Rb Times)
open IGBlueprint.Lib.N43_3Fin.Rst (Frm exists_frm)
open IGBlueprint.Lib.N59_2Fin (hf)
local notation "QH" => QuantumZipper.H

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r : ℝ} {D : Set ℝ} {s₁ : ℝ}

/-- The ray from the time `q` on, with its landing point. -/
def Fut (z : ℂ) (γ : Ray) (x q : ℝ) : Set ℂ :=
  {w | w = x ∨ ∃ t ∈ Alive (around hWin z) γ, q ≤ t ∧ w = N43_1Fin.pos hWin z γ t}

theorem closed_fut (hr : Lnd z γ x) (q : ℝ) : IsClosed (Fut z γ x q) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro w hw
  have hwx : w ≠ x := fun h => hw (Or.inl h)
  obtain ⟨O, O', hO, hO', hwO, hxO, hd⟩ := t2_separation hwx
  obtain ⟨a, ha, h1⟩ := (mem_late hr.path.ne).1 (hr.lim (hO'.mem_nhds hxO))
  have hc : IsCompact (N43_1Fin.pos hWin z γ '' Icc q a) :=
    isCompact_Icc.image_of_continuousOn (hr.path.cont.mono fun t ht => N28_2Fin.low_alive ha ht.2)
  have h2 : ∀ᶠ v in 𝓝 w, v ∉ N43_1Fin.pos hWin z γ '' Icc q a := hc.isClosed.isOpen_compl.mem_nhds (by
    rintro ⟨t, ht, h⟩; exact hw (Or.inr ⟨t, N28_2Fin.low_alive ha ht.2, ht.1, h.symm⟩))
  filter_upwards [h2, hO.mem_nhds hwO] with v b1 b2
  rintro (h | ⟨t, ht, hqt, h⟩)
  · exact disjoint_left.1 hd b2 (h ▸ hxO)
  · rcases le_or_gt t a with h3 | h3
    · exact b1 ⟨t, ⟨hqt, h3⟩, h.symm⟩
    · exact disjoint_left.1 hd b2 (h ▸ h1 ⟨ht, h3⟩)

/-- Inner compact sets avoid the late ray. -/
theorem exists_late (h : Hyd z γ c x l r) {t₁ t₂ : ℝ} (h1 : l < t₁) (h2 : t₂ < r) :
    ∃ s₀ ∈ Alive (around hWin z) γ, ∀ q, s₀ < q → ∀ t ∈ Icc t₁ t₂, hf c t ∉ Fut z γ x q := by
  have hr := h.lnd
  have hK : IsCompact ((fun t : ℝ => hf c t) '' Icc t₁ t₂) := isCompact_Icc.image h.crn.cont
  have hx : (x : ℂ) ∉ (fun t : ℝ => hf c t) '' Icc t₁ t₂ := by
    rintro ⟨t, ht, he⟩
    rcases (h.tip_iff t).1 he with h3 | h3
    · linarith [ht.1]
    · linarith [ht.2]
  obtain ⟨a, ha, h3⟩ := (mem_late hr.path.ne).1 (hr.lim (hK.isClosed.isOpen_compl.mem_nhds hx))
  refine ⟨a, ha, fun q hq t ht => ?_⟩
  rintro (h4 | ⟨s, hs, hqs, h4⟩)
  · exact hx ⟨t, ht, h4⟩
  · exact h3 ⟨hs, lt_of_lt_of_le hq hqs⟩ ⟨t, ht, h4⟩

/-- **The interval of the past.** -/
theorem exists_comp (h : Hyd z γ c x l r) (hpl : Pl z γ) (hD : Dom z γ D s₁) {q : ℝ} (hq : q ∈ Alive (around hWin z) γ) (hq1 : s₁ < q)
    {t₁ t₂ : ℝ} (h1 : l < t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ < r) (hF : ∀ t ∈ Icc t₁ t₂, hf c t ∉ Fut z γ x q) :
    ∃ a b, l ≤ a ∧ a < t₁ ∧ t₂ < b ∧ b ≤ r ∧ hf c a = N43_1Fin.pos hWin z γ q ∧ hf c b = N43_1Fin.pos hWin z γ q ∧
      ∀ t ∈ Ioo a b, hf c t = z ∨ ∃ s < q, hf c t = N43_1Fin.pos hWin z γ s := by
  have hr := h.lnd
  have hcont := h.crn.cont
  have hcl : IsClosed {t : ℝ | hf c t ∈ Fut z γ x q} := (closed_fut hr q).preimage hcont
  have hl : hf c l ∈ Fut z γ x q := Or.inl ((h.tip_iff l).2 (Or.inl rfl))
  have hrr : hf c r ∈ Fut z γ x q := Or.inl ((h.tip_iff r).2 (Or.inr rfl))
  -- inside, off the future
  have hpast : ∀ t ∈ Ioo l r, hf c t ∉ Fut z γ x q → hf c t = z ∨ ∃ s < q, hf c t = N43_1Fin.pos hWin z γ s := fun t ht hn => by
    rcases h.crn.onT t ht with h3 | ⟨s, hs, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨s, not_le.1 fun h4 => hn (Or.inr ⟨s, hs, h4, h3⟩), h3⟩
  -- both
  have hboth : ∀ w, w ∈ Fut z γ x q → (w = z ∨ ∃ t ≤ q, w = N43_1Fin.pos hWin z γ t) → w = N43_1Fin.pos hWin z γ q := by
    intro w h3 h4
    rcases h3 with rfl | ⟨s, hs, hqs, rfl⟩
    · exact absurd h4 (hr.x_past hq)
    · rcases h4 with h5 | ⟨t, ht, h5⟩
      · exact absurd h5 (hr.ne hs)
      · rcases hqs.eq_or_lt with h6 | h6
        · rw [h6]
        · have := (hD.simple s hs (hq1.trans h6)).2 t (N28_2Fin.low_alive hq ht) h5.symm
          linarith
  have hclp := hr.closed_past hpl hq
  have hK1 : IsCompact (Icc l t₁ ∩ {t : ℝ | hf c t ∈ Fut z γ x q}) := isCompact_Icc.inter_right hcl
  have hK2 : IsCompact (Icc t₂ r ∩ {t : ℝ | hf c t ∈ Fut z γ x q}) := isCompact_Icc.inter_right hcl
  obtain ⟨a, ⟨ha1, ha2⟩, ha3⟩ := hK1.exists_isGreatest ⟨l, ⟨le_rfl, h1.le⟩, hl⟩
  obtain ⟨b, ⟨hb1, hb2⟩, hb3⟩ := hK2.exists_isLeast ⟨r, ⟨h2.le, le_rfl⟩, hrr⟩
  have hat : a < t₁ := lt_of_le_of_ne ha1.2 fun h3 => hF t₁ ⟨le_rfl, h12⟩ (h3 ▸ ha2)
  have hbt : t₂ < b := lt_of_le_of_ne hb1.1 fun h3 => hF t₂ ⟨h12, le_rfl⟩ (h3 ▸ hb2)
  have hoff : ∀ t ∈ Ioo a b, hf c t ∉ Fut z γ x q := fun t ht hn => by
    rcases le_or_gt t t₁ with h3 | h3
    · exact absurd (ha3 ⟨⟨ha1.1.trans ht.1.le, h3⟩, hn⟩) (not_le.2 ht.1)
    · rcases le_or_gt t₂ t with h4 | h4
      · exact absurd (hb3 ⟨⟨h4, ht.2.le.trans hb1.2⟩, hn⟩) (not_le.2 ht.2)
      · exact hF t ⟨h3.le, h4.le⟩ hn
  have hin : ∀ t ∈ Ioo a b, hf c t = z ∨ ∃ s < q, hf c t = N43_1Fin.pos hWin z γ s := fun t ht =>
    hpast t ⟨ha1.1.trans_lt ht.1, ht.2.trans_le hb1.2⟩ (hoff t ht)
  have hab : a < b := hat.trans_le (h12.trans hbt.le)
  have hle : ∀ t ∈ Ioo a b, hf c t ∈ {w | w = z ∨ ∃ t ≤ q, w = N43_1Fin.pos hWin z γ t} := fun t ht => by
    rcases hin t ht with h3 | ⟨s, hs, h3⟩
    · exact Or.inl h3
    · exact Or.inr ⟨s, hs.le, h3⟩
  refine ⟨a, b, ha1.1, hat, hbt, hb1.2, hboth _ ha2 ?_, hboth _ hb2 ?_, hin⟩
  · exact hclp.mem_of_tendsto ((hcont.tendsto a).mono_left (nhdsWithin_le_nhds (s := Ioi a)))
      (by filter_upwards [Ioo_mem_nhdsGT hab] with t ht using hle t ht)
  · exact hclp.mem_of_tendsto ((hcont.tendsto b).mono_left (nhdsWithin_le_nhds (s := Iio b)))
      (by filter_upwards [Ioo_mem_nhdsLT hab] with t ht using hle t ht)

/-- What a late frame says: the point `p` over the first access and the clock `κ`. -/
structure Late (F : ℂ → ℂ) (z : ℂ) (γ : Ray) (D : Set ℝ) (e : PlaneRay) (q a b p : ℝ) (Z κ : ℝ → ℝ) : Prop where
  mem : p ∈ Ioo a b
  left : ∀ t ∈ Ioo p b, Z t ∈ Lb e q
  right : ∀ t ∈ Ioo a p, Z t + 2 * π ∈ Rb e q
  val : ∀ t ∈ Ioo a b, t ≠ p → κ t ∈ D ∧ F t = N43_1Fin.pos hWin z γ (κ t)
  mono : StrictMonoOn κ (Ioo p b)
  anti : StrictAntiOn κ (Ioo a p)

/-- **The frame at a late time.** -/
theorem frame_at (h : Hyd z γ c x l r) (hpl : Pl z γ) (hD : Dom z γ D s₁) {q : ℝ} (hq1 : s₁ < q) {e : PlaneRay} (he : Fine e)
    (hR : Reads hWin z γ e q) {a b : ℝ} (hab : a < b) (ha : hf c a = N43_1Fin.pos hWin z γ q) (hb : hf c b = N43_1Fin.pos hWin z γ q)
    (hin : ∀ t ∈ Ioo a b, hf c t = z ∨ ∃ s < q, hf c t = N43_1Fin.pos hWin z γ s) :
    ∃ p gL ζ Z κ, Frm (hf c) z e q a b gL ζ Z ∧ Late (hf c) z γ D e q a b p Z κ := by
  have hr := h.lnd
  have hq : q ∈ Alive (around hWin z) γ := hR.live
  have hpi := Real.pi_pos
  have hcont := h.crn.cont
  have hfr : ∀ s < q, N43_1Fin.pos hWin z γ s ≠ N43_1Fin.pos hWin z γ q := fun s hs h0 =>
    hs.ne ((hD.simple q hq hq1).2 s (N28_2Fin.low_alive hq hs.le) h0)
  obtain ⟨gL, ζ, Z₀, hf0⟩ := exists_frm h.near he (h.crn.off_trace hr he hR) (a := a) (b := b) fun t ht => by
    refine (hr.trace_iff he hR le_rfl).2 ?_
    rcases hin t ht with h1 | ⟨s, hs, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨s, hs.le, h1⟩
  -- the tip is not met
  have hno : ∀ t ∈ Ioo a b, ∀ j : ℤ, Z₀ t + 2 * π * j ≠ -e.U q := fun t ht j hj => by
    have h1 := vis_tip he.gen he.ne q
    have hf1 := hf0.shift j
    have h3 := hf1.value he ht (by rw [hj]; exact h1)
    rw [hj, Psi_tip, he.exp] at h3
    have h4 : hf c t = N43_1Fin.pos hWin z γ q := by rw [hr.pos_plane he hR le_rfl, ← h3]; ring
    rcases hin t ht with h5 | ⟨s, hs, h5⟩
    · exact hr.ne hq (h4.symm.trans h5)
    · exact hfr s hs (h5.symm.trans h4)
  -- the sheet
  obtain ⟨m, hm⟩ := exists_between hab
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Z₀ m + 2 * π * j ∈ Ioo (-e.U q - 2 * π) (-e.U q) := by
    have h2π : (0 : ℝ) < 2 * π := by positivity
    have h1 := sub_toIcoDiv_zsmul_mem_Ico h2π (-e.U q - 2 * π) (Z₀ m)
    set i := toIcoDiv h2π (-e.U q - 2 * π) (Z₀ m)
    rw [zsmul_eq_mul] at h1
    have e1 : Z₀ m + 2 * π * ((-i : ℤ) : ℝ) = Z₀ m - i * (2 * π) := by push_cast; ring
    refine ⟨-i, ?_, ?_⟩
    · refine lt_of_le_of_ne (by rw [e1]; exact h1.1) fun h2 => hno m hm (-i + 1) ?_
      push_cast at h2 ⊢; linarith
    · rw [e1]; linarith [h1.2]
  have hf1 := hf0.shift j
  set Z : ℝ → ℝ := fun t => Z₀ t + 2 * π * j with hZ
  have hZc : ContinuousOn Z (Ioo a b) := hf1.edge.cont
  have hZm : StrictMonoOn Z (Ioo a b) := hf1.edge.mono
  have hno1 : ∀ t ∈ Ioo a b, ∀ i : ℤ, Z t + 2 * π * i ≠ -e.U q := fun t ht i hi => hno t ht (j + i) (by
    rw [← hi, hZ]; push_cast; ring)
  have hrng : ∀ t ∈ Ioo a b, Z t ∈ Ioo (-e.U q - 2 * π) (-e.U q) := fun t ht => by
    have hsub : uIcc m t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hm ht
    have h1 := intermediate_value_uIcc (hZc.mono hsub)
    constructor
    · by_contra hcon
      obtain ⟨v, hv, h2⟩ := h1 (show -e.U q - 2 * π ∈ uIcc (Z m) (Z t) from mem_uIcc.2 (Or.inr ⟨not_lt.1 hcon, hj.1.le⟩))
      exact hno1 v (hsub hv) 1 (by rw [h2]; push_cast; ring)
    · by_contra hcon
      obtain ⟨v, hv, h2⟩ := h1 (show -e.U q ∈ uIcc (Z m) (Z t) from mem_uIcc.2 (Or.inl ⟨hj.2.le, not_lt.1 hcon⟩))
      exact hno1 v (hsub hv) 0 (by rw [h2]; push_cast; ring)
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  have hf2 := hf1.shift 1
  -- the times
  have hvL : ∀ t ∈ Ioo a b, Z t ∈ Lb e q → T (Z t) ∈ D ∧ hf c t = N43_1Fin.pos hWin z γ (T (Z t)) := fun t ht hLb => by
    obtain ⟨m1, m2, m3⟩ := hT1 _ (Or.inr hLb)
    have h1 := hf1.value he ht m1
    rw [m2, he.exp] at h1
    exact ⟨hD.times q e he hR hq1 T hT _ (Or.inr hLb), by rw [hr.pos_plane he hR m3, ← h1]; ring⟩
  have hvR : ∀ t ∈ Ioo a b, Z t + 2 * π ∈ Rb e q → T (Z t + 2 * π) ∈ D ∧ hf c t = N43_1Fin.pos hWin z γ (T (Z t + 2 * π)) :=
    fun t ht hRb => by
    obtain ⟨m1, m2, m3⟩ := hT1 _ (Or.inl hRb)
    have e1 : Z₀ t + 2 * π * j + 2 * π * ((1 : ℤ) : ℝ) = Z t + 2 * π := by rw [hZ]; push_cast; ring
    have h1 := hf2.value he ht (by rw [e1]; exact m1)
    rw [e1, m2, he.exp] at h1
    exact ⟨hD.times q e he hR hq1 T hT _ (Or.inl hRb), by rw [hr.pos_plane he hR m3, ← h1]; ring⟩
  -- a limit at an end cannot come from an earlier past
  have hend : ∀ (E : ℝ) (N : Filter ℝ) [N.NeBot], N ≤ 𝓝 E → hf c E = N43_1Fin.pos hWin z γ q → ∀ τ₁ < q,
      (∀ᶠ t : ℝ in N, ∃ s ≤ τ₁, hf c t = N43_1Fin.pos hWin z γ s) → False := fun E N _ hN hE τ₁ hτ hev => by
    have h1 := (hr.closed_past hpl (N28_2Fin.low_alive hq hτ.le)).mem_of_tendsto ((hcont.tendsto E).mono_left hN)
      (hev.mono fun t ht => Or.inr ht)
    rcases h1 with h2 | ⟨s, hs, h2⟩
    · exact hr.ne hq (hE.symm.trans h2)
    · exact hfr s (hs.trans_lt hτ) (h2.symm.trans hE)
  have hTq : ∀ y ∈ Lb e q, T y < q := fun y hy => by
    obtain ⟨y', h1, h2⟩ := exists_between hy.2
    have h3 : y' - e.U q ∈ Lb e q := ⟨by show _ < y' - e.U q + e.U q; linarith [hy.1], by show y' - e.U q + e.U q < _; linarith⟩
    exact (hT3 hy h3 (by linarith)).trans_le (hT1 _ (Or.inr h3)).2.2
  have hTq' : ∀ y ∈ Rb e q, T y < q := fun y hy => by
    obtain ⟨y', h1, h2⟩ := exists_between hy.1
    have h3 : y' - e.U q ∈ Rb e q := ⟨by show _ < y' - e.U q + e.U q; linarith, by show y' - e.U q + e.U q < _; linarith [hy.2]⟩
    exact (hT2 h3 hy (by linarith)).trans_le (hT1 _ (Or.inl h3)).2.2
  -- both sides of the first access are met
  have hlo : ∃ t ∈ Ioo a b, Z t ≤ -e.X q - e.U q := by
    by_contra! hcon
    have hall : ∀ t ∈ Ioo a b, Z t ∈ Lb e q := fun t ht => ⟨by show _ < Z t + e.U q; linarith [hcon t ht], by show Z t + e.U q < 0; linarith [(hrng t ht).2]⟩
    refine hend a (𝓝[>] a) nhdsWithin_le_nhds ha (T (Z m)) (hTq _ (hall m hm)) ?_
    filter_upwards [Ioo_mem_nhdsGT hm.1] with t ht
    have ht' : t ∈ Ioo a b := ⟨ht.1, ht.2.trans hm.2⟩
    exact ⟨_, (hT3 (hall t ht') (hall m hm) (hZm ht' hm ht.2)).le, (hvL t ht' (hall t ht')).2⟩
  have hhi : ∃ t ∈ Ioo a b, -e.X q - e.U q ≤ Z t := by
    by_contra! hcon
    have hall : ∀ t ∈ Ioo a b, Z t + 2 * π ∈ Rb e q := fun t ht =>
      ⟨by show 0 < Z t + 2 * π + e.U q; linarith [(hrng t ht).1], by show Z t + 2 * π + e.U q < _; linarith [hcon t ht]⟩
    refine hend b (𝓝[<] b) nhdsWithin_le_nhds hb (T (Z m + 2 * π)) (hTq' _ (hall m hm)) ?_
    filter_upwards [Ioo_mem_nhdsLT hm.2] with t ht
    have ht' : t ∈ Ioo a b := ⟨hm.1.trans ht.1, ht.2⟩
    exact ⟨_, (hT2 (hall m hm) (hall t ht') (by linarith [hZm hm ht' ht.1])).le, (hvR t ht' (hall t ht')).2⟩
  obtain ⟨t₁, ht₁, hz₁⟩ := hlo
  obtain ⟨t₂, ht₂, hz₂⟩ := hhi
  have hsub : uIcc t₁ t₂ ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset ht₁ ht₂
  obtain ⟨p, hp, hpZ⟩ := intermediate_value_uIcc (hZc.mono hsub) (show -e.X q - e.U q ∈ uIcc (Z t₁) (Z t₂) from mem_uIcc.2 (Or.inl ⟨hz₁, hz₂⟩))
  have hp' := hsub hp
  have hL : ∀ t ∈ Ioo p b, Z t ∈ Lb e q := fun t ht => by
    have h1 : t ∈ Ioo a b := ⟨hp'.1.trans ht.1, ht.2⟩
    have h2 := hZm hp' h1 ht.1
    exact ⟨by show _ < Z t + e.U q; linarith, by show Z t + e.U q < 0; linarith [(hrng t h1).2]⟩
  have hRr : ∀ t ∈ Ioo a p, Z t + 2 * π ∈ Rb e q := fun t ht => by
    have h1 : t ∈ Ioo a b := ⟨ht.1, ht.2.trans hp'.2⟩
    have h2 := hZm h1 hp' ht.2
    exact ⟨by show 0 < Z t + 2 * π + e.U q; linarith [(hrng t h1).1], by show Z t + 2 * π + e.U q < _; linarith⟩
  classical
  let κ : ℝ → ℝ := fun t => if p < t then T (Z t) else T (Z t + 2 * π)
  have k1 : ∀ t ∈ Ioo p b, κ t = T (Z t) := fun t ht => ite_eq_left ht.1
  have k2 : ∀ t ∈ Ioo a p, κ t = T (Z t + 2 * π) := fun t ht => ite_eq_right (not_lt.2 ht.2.le)
  refine ⟨p, _, _, Z, κ, hf1, hp', hL, hRr, fun t ht hne => ?_, fun t ht t' ht' htt => ?_, fun t ht t' ht' htt => ?_⟩
  · rcases lt_or_gt_of_ne hne with h1 | h1
    · rw [k2 t ⟨ht.1, h1⟩]; exact hvR t ht (hRr t ⟨ht.1, h1⟩)
    · rw [k1 t ⟨h1, ht.2⟩]; exact hvL t ht (hL t ⟨h1, ht.2⟩)
  · rw [k1 t ht, k1 t' ht']
    exact hT3 (hL t ht) (hL t' ht') (hZm ⟨hp'.1.trans ht.1, ht.2⟩ ⟨hp'.1.trans ht'.1, ht'.2⟩ htt)
  · rw [k2 t ht, k2 t' ht']
    refine hT2 (hRr t ht) (hRr t' ht') ?_
    linarith [hZm ⟨ht.1, ht.2.trans hp'.2⟩ ⟨ht'.1, ht'.2.trans hp'.2⟩ htt]

end IGBlueprint.Lib.N62_5Fin
