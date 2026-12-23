import IGBlueprint.Lib.N43_2FinCut

/-!
# Node 43.4: two arcs which part enclose a region (deterministic)

`follow`: two simple arcs `α`, `β` in the closed half-plane end on one side of the origin and touch the real line before only on the
other side. If every open set of the half-plane is joined to that other side off the two arcs, then after a common point the arcs
have the same points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut disjoint_jordanIn_jordanOut isOpen_jordanIn mem_closure_jordanIn JordanSides)
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc isJordanCurve_arc_union subset_jordanOut_of_not_isBounded
  subset_jordanIn_or_subset_jordanOut)
open IGBlueprint.Lib.N43_2Fin (glue)

/-- A piece of an arc, in either direction. -/
theorem arc_piece {g : ℝ → ℂ} (hc : ContinuousOn g (Icc 0 1)) (hi : InjOn g (Icc 0 1)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≠ b) : ∃ w, IsArcFrom w (g a) (g b) ∧ arc w = g '' uIcc a b := by
  have hm : ∀ x ∈ Icc (0 : ℝ) 1, a + x * (b - a) ∈ uIcc a b := fun x hx => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - x, x, by linarith [hx.2], hx.1, by ring, by simp only [smul_eq_mul]; ring⟩
  have hs : uIcc a b ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ha hb
  refine ⟨fun x => g (a + x * (b - a)), ⟨hc.comp (by fun_prop) fun x hx => hs (hm x hx), fun x hx y hy e => ?_, by simp, by simp⟩, ?_⟩
  · have h1 := hi (hs (hm x hx)) (hs (hm y hy)) e
    have h2 : (x - y) * (b - a) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd (by linarith) hab
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, hm x hx, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      rw [← segment_eq_uIcc] at hr
      obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hr
      refine ⟨q, ⟨hq, by linarith⟩, ?_⟩
      show g _ = g _
      congr 1
      simp only [smul_eq_mul]
      rw [show p = 1 - q by linarith]; ring

/-- An arc through the lower half-plane. -/
theorem exists_under {x y : ℝ} (hxy : x ≠ y) : ∃ l : ℝ → ℂ, IsArcFrom l (x : ℂ) (y : ℂ) ∧
    ∀ z ∈ arc l, z.re ∈ uIcc x y ∧ z.im ≤ 0 ∧ (z.im = 0 → z = x ∨ z = y) := by
  let l : ℝ → ℂ := fun t => ⟨x + t * (y - x), -(t * (1 - t))⟩
  have hc : Continuous l := by
    have h1 : Continuous fun t : ℝ => Complex.equivRealProdCLM.symm (x + t * (y - x), -(t * (1 - t))) :=
      Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
    exact h1.congr fun t => by apply Complex.ext <;> simp [l]
  refine ⟨l, ⟨hc.continuousOn, fun t _ u _ e => ?_, by apply Complex.ext <;> simp [l], by apply Complex.ext <;> simp [l]⟩, ?_⟩
  · have h1 : x + t * (y - x) = x + u * (y - x) := congrArg Complex.re e
    have h2 : (t - u) * (y - x) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd (by linarith) hxy
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_, fun h => ?_⟩
    · rw [← segment_eq_uIcc]
      exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by simp only [smul_eq_mul, l]; ring⟩
    · show -(t * (1 - t)) ≤ 0
      have := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
      linarith
    · have h1 : t * (1 - t) = 0 := by
        have : -(t * (1 - t)) = 0 := h
        linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · left; apply Complex.ext <;> simp [l, h2]
      · right
        have h3 : t = 1 := by linarith
        apply Complex.ext <;> simp [l, h3]

/-- A vertical half-line. -/
theorem vert_out {J : Set ℂ} {w : ℂ} {e : ℝ} (he : e ≠ 0) (h : ∀ r : ℝ, 0 ≤ r → w + ((e * r : ℝ) : ℂ) * Complex.I ∉ J) :
    w ∈ jordanOut J := by
  have h1 := subset_jordanOut_of_not_isBounded (J := J) (S := (fun r : ℝ => w + ((e * r : ℝ) : ℂ) * Complex.I) '' Ici 0)
    (isPreconnected_Ici.image _ (by fun_prop)) (by rintro _ ⟨r, hr, rfl⟩; exact h r hr) ?_
  · exact h1 ⟨0, self_mem_Ici, by simp⟩
  · intro hb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    have h0 : 0 ≤ M := (norm_nonneg _).trans (hM w ⟨(0 : ℝ), self_mem_Ici, by simp⟩)
    have h2 := hM _ ⟨(M + ‖w‖ + 1) / |e|, show (0 : ℝ) ≤ _ from div_nonneg (by positivity) (abs_nonneg _), rfl⟩
    have h3 : ‖((e * ((M + ‖w‖ + 1) / |e|) : ℝ) : ℂ) * Complex.I‖ = |M + ‖w‖ + 1| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_abs]
      exact mul_div_cancel₀ _ (abs_ne_zero.2 he)
    have h4 := norm_sub_le (w + ((e * ((M + ‖w‖ + 1) / |e|) : ℝ) : ℂ) * Complex.I) w
    dsimp only at h2
    rw [add_sub_cancel_left, h3] at h4
    have h5 := le_abs_self (M + ‖w‖ + 1)
    linarith

/-- Two arcs of one colour, as arcs of the plane. -/
structure Two (σ : ℝ) (α : ℝ → ℂ) : Prop where
  cont : ContinuousOn α (Icc 0 1)
  inj : InjOn α (Icc 0 1)
  up : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (α t).im
  last : (α 1).im = 0 ∧ 0 < σ * (α 1).re
  early : ∀ t ∈ Ico (0 : ℝ) 1, (α t).im = 0 → σ * (α t).re < 0

/-- Every open set of the half-plane is joined to the other side off the arcs. -/
def Free (σ : ℝ) (α β : ℝ → ℂ) : Prop :=
  ∀ O : Set ℂ, IsOpen O → (O ∩ H).Nonempty → ∃ C : Set ℂ, IsPreconnected C ∧ (C ∩ O).Nonempty ∧ (∀ z ∈ C, 0 ≤ z.im) ∧
    (∃ w ∈ C, w.im = 0 ∧ σ * w.re < 0) ∧ Disjoint C (α '' Icc 0 1) ∧ Disjoint C (β '' Icc 0 1)

variable {σ : ℝ} {α β : ℝ → ℂ}

/-- No loop of the two arcs and of an arc below the ending side. -/
theorem no_loop (hF : Free σ α β) {J : Set ℂ} (hJ : IsJordanCurve J) {p : ℂ} (hp : p ∈ J) (hp' : 0 < p.im)
    (h : ∀ z ∈ J, z ∈ α '' Icc 0 1 ∨ z ∈ β '' Icc 0 1 ∨ z.im < 0 ∧ 0 < σ * z.re) (hu : ∀ z ∈ α '' Icc 0 1 ∪ β '' Icc 0 1, 0 ≤ z.im) :
    False := by
  have h1 : (jordanIn J ∩ H).Nonempty := by
    rw [inter_comm]
    exact mem_closure_iff.1 (mem_closure_jordanIn hJ hp) H QuantumZipper.isOpen_H hp'
  obtain ⟨C, c1, ⟨y, hy, hyJ⟩, c3, ⟨w, hw, w1, w2⟩, c5, c6⟩ := hF _ (isOpen_jordanIn hJ) h1
  have hCJ : C ⊆ Jᶜ := fun z hz hzJ => by
    rcases h z hzJ with h2 | h2 | h2
    · exact disjoint_left.1 c5 hz h2
    · exact disjoint_left.1 c6 hz h2
    · exact absurd (c3 z hz) (not_le.2 h2.1)
  have hout : w ∈ jordanOut J := by
    refine vert_out (e := -1) (by norm_num) fun r hr hrJ => ?_
    have e1 : (w + ((-1 * r : ℝ) : ℂ) * Complex.I).im = -r := by simp [w1]
    have e2 : (w + ((-1 * r : ℝ) : ℂ) * Complex.I).re = w.re := by simp
    rcases hr.eq_or_lt with h0 | h0
    · rw [← h0] at hrJ
      exact hCJ hw (by simpa using hrJ)
    · rcases h _ hrJ with h2 | h2 | h2
      · have := hu _ (.inl h2); rw [e1] at this; linarith
      · have := hu _ (.inr h2); rw [e1] at this; linarith
      · rw [e2] at h2; linarith [h2.2]
  rcases subset_jordanIn_or_subset_jordanOut hJ c1 hCJ with h2 | h2
  · exact disjoint_left.1 (disjoint_jordanIn_jordanOut J) (h2 hw) hout
  · exact disjoint_left.1 (disjoint_jordanIn_jordanOut J) hyJ (h2 hy)

/-- **After a common point the arcs have the same points.** -/
theorem follow (ha : Two σ α) (hb : Two σ β) (hF : Free σ α β) {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : α t = β u) : α '' Icc t 1 ⊆ β '' Icc u 1 := by
  rintro _ ⟨τ, hτ, rfl⟩
  by_contra hn
  set B := β '' Icc u 1 with hB
  have hsu : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hu.1
  have hst : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1
  have hBc : IsClosed B := (isCompact_Icc.image_of_continuousOn (hb.cont.mono hsu)).isClosed
  have hup : ∀ z ∈ α '' Icc 0 1 ∪ β '' Icc 0 1, 0 ≤ z.im := by
    rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ha.up r hr
    · exact hb.up r hr
  -- the last common time before `τ`
  have hS : IsCompact (Icc t τ ∩ α ⁻¹' B) :=
    isCompact_Icc.of_isClosed_subset ((ha.cont.mono ((Icc_subset_Icc_right hτ.2).trans hst)).preimage_isClosed_of_isClosed
      isClosed_Icc hBc) inter_subset_left
  obtain ⟨t₁, ⟨h1, h2⟩, h3⟩ := hS.exists_isGreatest ⟨t, ⟨le_rfl, hτ.1⟩, u, ⟨le_rfl, hu.2⟩, h.symm⟩
  obtain ⟨u₁, hu₁, e₁⟩ := h2
  have hlt : t₁ < τ := h1.2.lt_of_ne fun e => hn (e ▸ ⟨u₁, hu₁, e₁⟩)
  have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans h1.1, hlt.le.trans hτ.2⟩
  have hu₁' : u₁ ∈ Icc (0 : ℝ) 1 := hsu hu₁
  rcases (Icc τ 1 ∩ α ⁻¹' B).eq_empty_or_nonempty with he | hne
  · -- no later common point
    have hα1 : α 1 ∉ B := fun h => by
      have : (1 : ℝ) ∈ Icc τ 1 ∩ α ⁻¹' B := ⟨⟨hτ.2, le_rfl⟩, h⟩
      rw [he] at this; exact this
    have hu1 : u₁ ≠ 1 := fun e => by
      have h4 := ha.early t₁ ⟨ht₁.1, hlt.trans_le hτ.2⟩ (by rw [← e₁, e]; exact hb.last.1)
      rw [← e₁, e] at h4
      exact lt_asymm h4 hb.last.2
    have r1 : α 1 = ((α 1).re : ℂ) := Complex.ext (by simp) (by simp [ha.last.1])
    have r2 : β 1 = ((β 1).re : ℂ) := Complex.ext (by simp) (by simp [hb.last.1])
    have hne : (α 1).re ≠ (β 1).re := fun e => hα1 (by rw [r1, e, ← r2]; exact ⟨1, ⟨hu.2, le_rfl⟩, rfl⟩)
    obtain ⟨l, hl, hl'⟩ := exists_under hne
    rw [← r1, ← r2] at hl
    obtain ⟨b₁, hb₁, hb₁'⟩ := arc_piece hb.cont hb.inj ⟨zero_le_one, le_rfl⟩ hu₁' hu1.symm
    obtain ⟨a₁, ha₁, ha₁'⟩ := arc_piece ha.cont ha.inj ⟨zero_le_one, le_rfl⟩ ht₁ (hlt.trans_le hτ.2).ne'
    rw [uIcc_of_ge ht₁.2] at ha₁'
    rw [uIcc_of_ge hu₁'.2] at hb₁'
    have hb₁B : arc b₁ ⊆ B := by rw [hb₁']; exact image_mono (Icc_subset_Icc_left hu₁.1)
    have hreal : ∀ z ∈ arc l, z ∈ α '' Icc 0 1 ∪ β '' Icc 0 1 → z = α 1 ∨ z = β 1 := fun z hz hz' => by
      rw [r1, r2]
      exact (hl' z hz).2.2 (le_antisymm (hl' z hz).2.1 (hup z hz'))
    obtain ⟨c, hc, hc'⟩ := glue hl hb₁ (by
      rintro z ⟨hz, hz'⟩
      rcases hreal z hz (.inr (image_mono hsu (hb₁B hz'))) with rfl | rfl
      · exact absurd (hb₁B hz') hα1
      · rfl)
    rw [e₁] at hc
    have hαB : ∀ z ∈ arc a₁, z ∈ B → z = α t₁ := by
      rw [ha₁']
      rintro _ ⟨r, hr, rfl⟩ hz
      rcases le_total r τ with h4 | h4
      · rw [le_antisymm (h3 ⟨⟨h1.1.trans hr.1, h4⟩, hz⟩) hr.1]
      · have : r ∈ Icc τ 1 ∩ α ⁻¹' B := ⟨⟨h4, hr.2⟩, hz⟩
        rw [he] at this; exact this.elim
    have hJ : IsJordanCurve (arc a₁ ∪ arc c) := isJordanCurve_arc_union ha₁ hc (by
      rintro z ⟨hz, hz'⟩
      rw [hc'] at hz'
      rcases hz' with h4 | h4
      · rcases hreal z h4 (.inl (by rw [ha₁'] at hz; exact image_mono (Icc_subset_Icc_left ht₁.1) hz)) with h5 | h5
        · exact .inl h5
        · exact .inr (hαB z hz (h5 ▸ ⟨1, ⟨hu.2, le_rfl⟩, rfl⟩))
      · exact .inr (hαB z hz (hb₁B h4)))
    -- near its end the first arc is in the half-plane
    obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo t₁ 1, 0 < (α r).im := by
      have h4 : Tendsto (fun r => σ * (α r).re) (𝓝[<] 1) (𝓝 (σ * (α 1).re)) := by
        have h5 := (ha.cont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono (1 : ℝ) (Ico_subset_Icc_self (α := ℝ) : Ico (0 : ℝ) 1 ⊆ Icc 0 1))
        rw [nhdsWithin_Ico_eq_nhdsLT zero_lt_one] at h5
        exact ((Complex.continuous_re.tendsto _).comp h5).const_mul σ
      have h6 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo t₁ 1 := Ioo_mem_nhdsLT (hlt.trans_le hτ.2)
      obtain ⟨r, h7, h8⟩ := ((h4.eventually (lt_mem_nhds ha.last.2)).and h6).exists
      have hr0 : 0 ≤ r := ht₁.1.trans h8.1.le
      refine ⟨r, h8, (ha.up r ⟨hr0, h8.2.le⟩).lt_of_ne fun e => ?_⟩
      exact lt_asymm h7 (ha.early r ⟨hr0, h8.2⟩ e.symm)
    refine no_loop hF hJ (p := α r) (.inl (by rw [ha₁']; exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩)) hr' (fun z hz => ?_) hup
    rcases hz with hz | hz
    · rw [ha₁'] at hz; exact .inl (image_mono (Icc_subset_Icc_left ht₁.1) hz)
    · rw [hc'] at hz
      rcases hz with hz | hz
      · obtain ⟨g1, g2, g3⟩ := hl' z hz
        rcases g2.eq_or_lt with g4 | g4
        · rcases g3 g4 with g5 | g5
          · exact .inl ⟨1, ⟨zero_le_one, le_rfl⟩, r1.trans g5.symm⟩
          · exact .inr (.inl ⟨1, ⟨zero_le_one, le_rfl⟩, r2.trans g5.symm⟩)
        · refine .inr (.inr ⟨g4, ?_⟩)
          rw [← segment_eq_uIcc] at g1
          obtain ⟨p, q, hp, hq, hpq, e⟩ := g1
          rw [← e]
          simp only [smul_eq_mul]
          have k1 := ha.last.2
          have k2 := hb.last.2
          rcases hp.eq_or_lt with h0 | h0
          · have : q = 1 := by linarith
            rw [← h0, this]; simpa using k2
          · nlinarith [mul_pos h0 k1, mul_nonneg hq k2.le]
      · exact .inr (.inl (image_mono hsu (hb₁B hz)))
  · -- the next common point
    have hS' : IsCompact (Icc τ 1 ∩ α ⁻¹' B) :=
      isCompact_Icc.of_isClosed_subset ((ha.cont.mono ((Icc_subset_Icc_left hτ.1).trans hst)).preimage_isClosed_of_isClosed
        isClosed_Icc hBc) inter_subset_left
    obtain ⟨t₂, ⟨g1, u₂, hu₂, e₂⟩, g3⟩ := hS'.exists_isLeast hne
    have ht₂ : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.trans (hlt.le.trans g1.1), g1.2⟩
    have h12 : t₁ < t₂ := hlt.trans_le g1.1
    have hu12 : u₁ ≠ u₂ := fun e => h12.ne (ha.inj ht₁ ht₂ (by rw [← e₁, ← e₂, e]))
    obtain ⟨a₁, ha₁, ha₁'⟩ := arc_piece ha.cont ha.inj ht₁ ht₂ h12.ne
    obtain ⟨b₁, hb₁, hb₁'⟩ := arc_piece hb.cont hb.inj hu₁' (hsu hu₂) hu12
    rw [uIcc_of_le h12.le] at ha₁'
    rw [e₁, e₂] at hb₁
    have hb₁B : arc b₁ ⊆ B := by rw [hb₁']; exact image_mono (uIcc_subset_Icc hu₁ hu₂)
    have hJ : IsJordanCurve (arc a₁ ∪ arc b₁) := isJordanCurve_arc_union ha₁ hb₁ (by
      rintro z ⟨hz, hz'⟩
      rw [ha₁'] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      rcases le_total r τ with h4 | h4
      · exact .inl (by rw [le_antisymm (h3 ⟨⟨h1.1.trans hr.1, h4⟩, hb₁B hz'⟩) hr.1])
      · exact .inr (by
          show _ = _
          rw [le_antisymm hr.2 (g3 ⟨⟨h4, hr.2.trans g1.2⟩, hb₁B hz'⟩)]))
    have hsub : ∀ z ∈ arc a₁ ∪ arc b₁, z ∈ α '' Icc 0 1 ∨ z ∈ β '' Icc 0 1 := by
      rintro z (hz | hz)
      · rw [ha₁'] at hz; exact .inl (image_mono (Icc_subset_Icc ht₁.1 ht₂.2) hz)
      · exact .inr (image_mono hsu (hb₁B hz))
    by_cases hex : ∃ p ∈ arc a₁ ∪ arc b₁, 0 < p.im
    · obtain ⟨p, hp, hp'⟩ := hex
      exact no_loop hF hJ hp hp' (fun z hz => (hsub z hz).elim .inl fun h => .inr (.inl h)) hup
    · push Not at hex
      have hz0 : ∀ z ∈ arc a₁ ∪ arc b₁, z.im = 0 := fun z hz => le_antisymm (hex z hz) (hup z (hsub z hz))
      obtain ⟨-, -, -, ⟨y, hy⟩, -⟩ := JordanSides hJ
      refine disjoint_left.1 (disjoint_jordanIn_jordanOut _) hy ?_
      have key : ∀ e : ℝ, e ≠ 0 → 0 ≤ e * y.im → y ∈ jordanOut (arc a₁ ∪ arc b₁) := fun e he h4 => by
        refine vert_out he fun r hr hrJ => ?_
        have h5 := hz0 _ hrJ
        have h6 : (y + ((e * r : ℝ) : ℂ) * Complex.I).im = y.im + e * r := by simp
        rw [h6] at h5
        rcases hr.eq_or_lt with h0 | h0
        · rw [← h0] at hrJ; exact hy.1 (by simpa using hrJ)
        · have h7 : e * y.im + e * e * r = 0 := by linear_combination e * h5
          have h8 : 0 < e * e * r := mul_pos (mul_self_pos.2 he) h0
          linarith
      rcases le_total 0 y.im with h4 | h4
      · exact key 1 one_ne_zero (by linarith)
      · exact key (-1) (by norm_num) (by linarith)

end IGBlueprint.Lib.N43_4Fin
