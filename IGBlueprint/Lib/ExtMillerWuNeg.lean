import IGBlueprint.Lib.ExtMillerWuSw

/-!
# Miller–Wu, intersection dimension: small families are not hit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper.RS (CPath canonBM)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {κ ρ : ℝ} {nL : ℕ} {xL ρL : Fin nL → ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {𝓖 : Filtration ℝ≥0 mΩ} {W V : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ}

/-- The points hit soon after the restart, with room on the left in between. -/
def Aj (W V : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (ε : ℝ≥0) (δ : ℝ) (ω : Ω) : Set ℝ :=
  {x | V (zt W V ε 1 ω) ω = W (zt W V ε 1 ω) ω ∧ ω ∈ RegM W V ε 1 δ x ∧ ∃ t : ℝ≥0, t ≤ 1 ∧
    (∀ s ≤ t, ∀ i, δ ≤ W (zt W V ε 1 ω + s) ω - VL i (zt W V ε 1 ω + s) ω) ∧
    Eat (wr W ω) x (zt W V ε 1 ω + t)}

/-- **Every hit is soon after a restart, up to countably many.** -/
theorem Lf.cover (h : Lf κ ρ xL ρL P 𝓖 W V VL B) {ω : Ω}
    (hp : IsIntegratedSLEPath κ xL (fun _ : Fin 1 => (0 : ℝ)) ρL (fun _ : Fin 1 => ρ) (W · ω)
      (fun i t => VL i t ω) (fun _ t => V t ω) (B · ω) ⊤) (hw0 : W 0 ω = 0) :
    Hs (wr W ω) ⊆ {x | ∃ p : ℕ, Eat (wr W ω) x (zt W V (denseSeq ℝ≥0 p) 1 ω)} ∪
      ⋃ j : ℕ × ℕ, Aj W V VL (denseSeq ℝ≥0 j.1) (1 / ((j.2 : ℝ) + 1)) ω := by
  intro x hx
  have hwc := h.wrc ω
  have hw0' : wr W ω 0 = 0 := by simp [wr, hw0]
  obtain ⟨t, ht0, hE, hal⟩ := exists_eat hwc hw0' hx
  have hz : V t ω = W t ω := by
    have := gap_zero (pth_of_path (h.Wc ω) (h.Vc ω) hp) hx.1 (NNReal.coe_pos.2 ht0) hE.1 hal
    simpa [sub_eq_zero] using this
  have hroom := fun i => left_room h.xn hp ht0 hz i
  obtain ⟨m, hm, hmi⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, m < W t ω - VL i t ω := by
    rcases isEmpty_or_nonempty (Fin nL) with he | hne
    · exact ⟨1, one_pos, fun i => he.elim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => W t ω - VL i t ω
      exact ⟨_, half_pos (sub_pos.2 (hroom i₀)), fun i =>
        (half_lt_self (sub_pos.2 (hroom i₀))).trans_le (hi₀ i)⟩
  have hev : ∀ᶠ s in 𝓝 t, ∀ i, m < W s ω - VL i s ω := eventually_all.2 fun i =>
    (((h.Wc ω).sub (h.Lc i ω)).tendsto t).eventually_const_lt (hmi i)
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 hev
  let η' : ℝ≥0 := ⟨η, hη.le⟩
  let M : ℝ≥0 := max (t - 1) (t - η')
  obtain ⟨p, hp1, hp2⟩ : ∃ p : ℕ, M < denseSeq ℝ≥0 p ∧ denseSeq ℝ≥0 p < t := by
    have : (Ioo M t).Nonempty :=
      nonempty_Ioo.2 (max_lt (tsub_lt_self ht0 one_pos) (tsub_lt_self ht0 hη))
    obtain ⟨_, hp, ⟨p, rfl⟩⟩ := (denseRange_denseSeq ℝ≥0).inter_open_nonempty _ isOpen_Ioo this
    exact ⟨p, hp⟩
  have hp3 : t < denseSeq ℝ≥0 p + 1 := lt_of_not_ge fun h =>
    absurd (le_tsub_of_add_le_right h) (not_le.2 ((le_max_left _ _).trans_lt hp1))
  have hp4 : t < denseSeq ℝ≥0 p + η' := lt_of_not_ge fun h =>
    absurd (le_tsub_of_add_le_right h) (not_le.2 ((le_max_right _ _).trans_lt hp1))
  set ε := denseSeq ℝ≥0 p with hε
  set σ := zt W V ε 1 ω with hσ
  have hσt : σ ≤ t := h.zt_le hp2.le hz
  have hεσ : ε ≤ σ := le_zt W V ε 1 ω
  rcases hσt.eq_or_lt with h1 | h1
  · exact Or.inl ⟨p, by rw [← hσ, h1]; exact hE⟩
  · right
    have hσz : V σ ω = W σ ω := h.zt_zero hp2.le hp3.le hz
    obtain ⟨δ₁, hδ₁, hr⟩ := exists_reg hwc (hal σ σ.coe_nonneg h1) σ.coe_nonneg
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ₁ hm)
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hr' := hr.of_le hwc hδ₁ hδ (hn.le.trans (min_le_left _ _))
    refine mem_iUnion.2 ⟨(p, n), hσz, h.mem_of_reg hδ hw0 fun s hs => ?_, t - σ, ?_, ?_, ?_⟩
    · rw [← cflow_eq_regFlow hwc hδ hr' hs, cflow_eq_regFlow hwc hδ₁ hr hs]
      exact (hn.trans_le (min_le_left _ _)).trans_le (hr s hs)
    · exact tsub_le_iff_left.2 (hp3.le.trans (by gcongr))
    · intro s hs i
      refine (hn.trans_le (min_le_right _ _)).le.trans (hb (y := σ + s) ?_ i).le
      have h2 : σ + s ≤ t := by
        calc σ + s ≤ σ + (t - σ) := by gcongr
          _ = t := add_tsub_cancel_of_le hσt
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h2))]
      have h3 : (t : ℝ) < ε + η := NNReal.coe_lt_coe.2 hp4
      have h4 : (ε : ℝ) ≤ σ + s := by exact_mod_cast hεσ.trans le_self_add
      push_cast
      linarith
    · show Eat (wr W ω) x (σ + (t - σ))
      rw [add_tsub_cancel_of_le hσt]
      exact hE

omit mΩ in
theorem countable_eat {ω : Ω} : {x | ∃ p : ℕ, Eat (wr W ω) x (zt W V (denseSeq ℝ≥0 p) 1 ω)}.Countable := by
  have : {x | ∃ p : ℕ, Eat (wr W ω) x (zt W V (denseSeq ℝ≥0 p) 1 ω)} =
      ⋃ p : ℕ, {x | Eat (wr W ω) x (zt W V (denseSeq ℝ≥0 p) 1 ω)} := by ext; simp
  rw [this]
  exact countable_iUnion fun p => (Set.Subsingleton.countable fun x hx y hy => Eat.unique hx hy)

/-- **A hit of the evolution is a hit of the pure driver after the restart.** -/
theorem Lf.transport' (h : Lf κ ρ xL ρL P 𝓖 W V VL B) {ω : Ω} (hw0 : W 0 ω = 0)
    {ε : ℝ≥0} {δ x r η : ℝ} (hδ : 0 < δ) {f : CPath} (hdc : Continuous (cDr κ ρ f))
    (hF : Fol κ ρ W VL (zt W V ε 1 ω) 1 δ f ω) (hx : x ∈ Aj W V VL ε δ ω) (hxr : x ≤ r) (hη : r - x ≤ η)
    {x' y' : ℝ} (hx' : x' ≤ regFlow (wr W ω) δ r (zt W V ε 1 ω) - η)
    (hy' : regFlow (wr W ω) δ r (zt W V ε 1 ω) < y') : f ∈ HD κ ρ x' y' := by
  set σ := zt W V ε 1 ω with hσd
  have hwc := h.wrc ω
  have hσm : (σ : ℝ) ∈ Icc (0 : ℝ) σ := ⟨σ.coe_nonneg, le_rfl⟩
  obtain ⟨-, hreg, t, ht1, hgap, hE⟩ := hx
  have hrx := h.reg_of_mem hδ hw0 hreg
  set φ := fun x => regFlow (wr W ω) δ x σ with hφ
  set y := x + (y' - φ r) with hy
  have hxy : x < y := by have : φ r < y' := hy'; simp only [hy]; linarith
  have hct := hrx.ctr hwc hδ (x₁ := max r y) σ.coe_nonneg le_rfl le_rfl
  have hxm : x ∈ Icc x (max r y) := ⟨le_rfl, hxr.trans (le_max_left _ _)⟩
  have hrm : r ∈ Icc x (max r y) := ⟨hxr, le_max_left _ _⟩
  have hym : y ∈ Icc x (max r y) := ⟨hxy.le, le_max_right _ _⟩
  have h1 : φ r - φ x ≤ r - x := hct.hi x hxm r hrm hxr
  have h2 : φ y - φ x ≤ y - x := hct.hi x hxm y hym hxy.le
  have h3 : φ x ≤ φ r := by
    have := hct.lo x hxm r hrm hxr
    have h4 := mul_nonneg hct.c0.le (sub_nonneg.2 hxr)
    simp only [hφ]; linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) t, cDr κ ρ f s = wr W ω (σ + s) - wr W ω σ := fun s hs => by
    have h4 := hF t ht1 hgap s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
    rw [cDr, ← h4, wr, wr, Real.toNNReal_add σ.coe_nonneg hs.1, Real.toNNReal_coe]
  refine ⟨t, ?_, fun h5 => hE.1 ?_⟩
  · have h5 := hE.2 y hxy
    rw [NNReal.coe_add, alive_shift hwc hdc σ.coe_nonneg t.coe_nonneg ((hrx.up hwc hδ hxy.le).alive hwc hδ) hd,
      cflow_eq_regFlow hwc hδ (hrx.up hwc hδ hxy.le) hσm] at h5
    refine h5.of_le hdc ?_ t.coe_nonneg
    show φ y ≤ y'
    simp only [hy] at h2 ⊢; linarith
  · rw [NNReal.coe_add, alive_shift hwc hdc σ.coe_nonneg t.coe_nonneg (hrx.alive hwc hδ) hd,
      cflow_eq_regFlow hwc hδ hrx hσm]
    refine h5.of_le hdc ?_ t.coe_nonneg
    show x' ≤ φ x
    have : x' ≤ φ r - η := hx'
    linarith

end IGBlueprint.Lib.ExtMillerWu
