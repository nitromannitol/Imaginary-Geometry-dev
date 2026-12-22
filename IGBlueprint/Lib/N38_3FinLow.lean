import IGBlueprint.Lib.N38_3FinLowRun
import IGBlueprint.Lib.N38_3FinLowFlow

/-!
# Node 38.3: the points hit on the side without force, from below

Points near `0` on this side are swallowed at once, so the gap has zeros at small times. After such a zero the reflected chord
follows a copy `d` of the chord of weight zero for a while, and `d` swallows a neighbourhood of `0` in that time. The flow
carries the points next to the last swallowed one onto a neighbourhood of `0`, and hits of `d` are hits of the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.ExtMillerWu

section

variable {K : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- The copy, along one path. -/
theorem low_path (h : Lf K 0 xL ρL P 𝓖 W V VL B) {p : (ℝ → ℝ) → Prop} {ω : Ω}
    (hp : IsIntegratedSLEPath K xL (fun _ : Fin 1 => (0 : ℝ)) ρL (fun _ : Fin 1 => (0 : ℝ)) (W · ω)
      (fun i t => VL i t ω) (fun _ t => V t ω) (B · ω) ⊤) (hw0 : W 0 ω = 0)
    (hcop : ∀ j : ℕ × ℕ, ∃ f, Cop K p f ∧
      (V (zt W V (denseSeq ℝ≥0 j.1) 1 ω) ω = W (zt W V (denseSeq ℝ≥0 j.1) 1 ω) ω →
        Fol K 0 W VL (zt W V (denseSeq ℝ≥0 j.1) 1 ω) 1 (1 / ((j.2 : ℝ) + 1)) f ω))
    (hsw : ∀ t : ℝ≥0, 0 < t → ∃ x : ℝ, 0 < x ∧ ¬ Alive (wr W ω) x t) :
    ∀ e > 0, ∃ d, p d ∧ ∃ (r₀ r₁ e' : ℝ) (φ : ℝ → ℝ), 0 ≤ r₀ ∧ r₀ < r₁ ∧ r₁ ≤ e ∧ 0 < e' ∧
      StrictMonoOn φ (Ioo r₀ r₁) ∧ LipschitzOnWith 1 φ (Ioo r₀ r₁) ∧ Ioo 0 e' ⊆ φ '' Ioo r₀ r₁ ∧
      ∀ x ∈ Ioo r₀ r₁, φ x ∈ Hs d → x ∈ Hs (wr W ω) := by
  intro e he
  have hwc := h.wrc ω
  have hw0' : wr W ω 0 = 0 := by simp [wr, hw0]
  have hP : Pth (wr W ω) _ _ := pth_of_path (h.Wc ω) (h.Vc ω) hp
  have he2 : 0 < e / 2 := half_pos he
  -- a small time at which the gap closes
  obtain ⟨t', ht', hal'⟩ := alive_open hwc le_rfl (alive_of_forall_lt hwc (y := e / 2) le_rfl fun s hs => by
    rw [le_antisymm hs.2 hs.1, hw0']; exact he2)
  obtain ⟨x₀, hx₀, hna⟩ := hsw ⟨min t' 1, (lt_min ht' one_pos).le⟩ (lt_min ht' one_pos)
  obtain ⟨t₀, ht₀, ht₀le, hna₀, hal₀⟩ := first_dead hwc hw0' hx₀ (lt_min ht' one_pos).le hna
  lift t₀ to ℝ≥0 using ht₀.le
  have hz : V t₀ ω = W t₀ ω := by
    have := gap_zero hP hx₀ ht₀ hna₀ hal₀
    simpa [sub_eq_zero] using this
  have ht₀' : 0 < t₀ := NNReal.coe_pos.1 ht₀
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℕ, 0 < denseSeq ℝ≥0 q ∧ denseSeq ℝ≥0 q < t₀ := by
    obtain ⟨_, hq, ⟨q, rfl⟩⟩ := (denseRange_denseSeq ℝ≥0).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 ht₀')
    exact ⟨q, hq⟩
  set ε := denseSeq ℝ≥0 q with hε
  set σ := zt W V ε 1 ω with hσ
  have hσt : σ ≤ t₀ := h.zt_le hq2.le hz
  have hσ0 : 0 < σ := hq1.trans_le (le_zt W V ε 1 ω)
  have ht₀1 : t₀ ≤ ε + 1 := by
    have : t₀ ≤ 1 := NNReal.coe_le_coe.1 (ht₀le.trans (min_le_right _ _))
    exact this.trans le_add_self
  have hσz : V σ ω = W σ ω := h.zt_zero hq2.le ht₀1 hz
  have halσ : Alive (wr W ω) (e / 2) σ :=
    hal'.mono ((NNReal.coe_le_coe.2 hσt).trans (ht₀le.trans (min_le_left _ _)))
  -- the other marks stay away for a while
  have hroom := fun i => left_room h.xn hp hσ0 hσz i
  obtain ⟨m, hm, hmi⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, m < W σ ω - VL i σ ω := by
    rcases isEmpty_or_nonempty (Fin nL) with he | hne
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => W σ ω - VL i σ ω
      exact ⟨_, half_pos (sub_pos.2 (hroom i₀)), fun i =>
        (half_lt_self (sub_pos.2 (hroom i₀))).trans_le (hi₀ i)⟩
  have hev : ∀ᶠ s in 𝓝 σ, ∀ i, m < W s ω - VL i s ω := eventually_all.2 fun i =>
    (((h.Wc ω).sub (h.Lc i ω)).tendsto σ).eventually_const_lt (hmi i)
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm
  set S : ℝ≥0 := ⟨min (η / 2) 1, (lt_min (half_pos hη) one_pos).le⟩ with hS
  have hS0 : 0 < S := lt_min (half_pos hη) one_pos
  have hS1 : S ≤ 1 := NNReal.coe_le_coe.1 (min_le_right _ _)
  have hgap : ∀ t ≤ S, ∀ i, 1 / ((n : ℝ) + 1) ≤ W (σ + t) ω - VL i (σ + t) ω := fun t ht i => by
    refine hn.le.trans (hb (y := σ + t) ?_ i).le
    have h1 : (t : ℝ) ≤ η / 2 := (NNReal.coe_le_coe.2 ht).trans (min_le_left _ _)
    rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg t.coe_nonneg]
    linarith
  obtain ⟨f, ⟨hpf, hdc, hsf⟩, hF⟩ := hcop (q, n)
  have hd : ∀ s ∈ Icc (0 : ℝ) S, cDr K 0 f s = wr W ω (σ + s) - wr W ω σ := fun s hs => by
    have h4 := hF hσz S hS1 hgap s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
    rw [cDr, ← h4, wr, wr, Real.toNNReal_add σ.coe_nonneg hs.1, Real.toNNReal_coe]
  obtain ⟨x₁, hx₁, hna₁⟩ := hsf S hS0
  have hTσ : V (σ : ℝ).toNNReal ω - W (σ : ℝ).toNNReal ω = 0 := by rw [Real.toNNReal_coe, hσz, sub_self]
  obtain ⟨r₀, r₁, h0, h01, h1e, hup, h1x, h1p, hmono, hlip, himg⟩ :=
    flow_window hP hw0' σ.coe_nonneg hTσ he2 halσ hx₁
  refine ⟨cDr K 0 f, hpf, r₀, r₁, _, _, h0, h01, by linarith, h1p, hmono.mono fun x hx => hx.1,
    hlip.mono fun x hx => hx.1, himg, fun x hx hxH => ⟨h0.trans_lt hx.1, fun y hxy => ?_⟩⟩
  obtain ⟨s, h2, h3⟩ := hxH.2 _ (hmono hx.1 (hx.1.trans hxy) hxy)
  have hmin : (0 : ℝ) ≤ min s S := NNReal.coe_nonneg _
  have hd' : ∀ r ∈ Icc (0 : ℝ) (min s S : ℝ≥0), cDr K 0 f r = wr W ω (σ + r) - wr W ω σ := fun r hr =>
    hd r ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 (min_le_right _ _))⟩
  refine ⟨σ + min s S, ?_, ?_⟩
  · rw [NNReal.coe_add, alive_shift hwc hdc σ.coe_nonneg (NNReal.coe_nonneg _) (hup y (hx.1.trans hxy)) hd']
    exact h2.mono (NNReal.coe_le_coe.2 (min_le_left _ _))
  · rw [NNReal.coe_add, alive_shift hwc hdc σ.coe_nonneg (NNReal.coe_nonneg _) (hup x hx.1) hd']
    intro h5
    rcases min_choice s S with h6 | h6
    · rw [h6] at h5; exact h3 h5
    · rw [h6] at h5
      exact hna₁ (h5.of_le hdc ((hmono hx.1 h01 hx.2).le.trans h1x) S.coe_nonneg)

end

/-- **The other side, from below.** -/
theorem lowCopy : LowCopy := by
  intro K ρ hK hρ p hp ν hν
  obtain ⟨e, 𝓖, W, V, VL, B, β, hstd, hP, h, hβ, hβB, hW⟩ := exists_run (by linarith : 0 < K) hρ
  rw [← wiener_unique hβB hν]
  have := borel_cpath
  refine ae_transfer hβ ?_
  filter_upwards [hW, h.w0, h.ev.2.2.2.2, ae_copies h hK hp hν, ae_of_ae_map hβ.aemeasurable (ae_left hK hρ hβB)]
    with ω h1 h2 h3 h4 h5
  have e1 : (fun s => -cDr K ρ (β ω) s) = wr W ω := funext fun s => (h1 s.toNNReal).symm
  simp only [e1] at h5 ⊢
  exact low_path h h3 h2 h4 h5

end IGBlueprint.Lib.N38_3Fin
