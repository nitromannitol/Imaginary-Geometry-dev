import IGBlueprint.Lib.N37_4FinViw
import IGBlueprint.Lib.N42_4FinCpt

/-!
# Node 37.4: the physical chart of a lens and its clocks

`exists_clocks`: along the two walls a lens between two lines follows the lines with strictly monotone clocks, which run through all times
between the ends. `phys l`: the chart of the lens in the plane, continuous up to the real line. `Holes`: a compact set in the physical lens
has positive height in the chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens

variable {l : Lens} {a c : Passage}

/-- The clocks of a lens between two lines. -/
structure Clocks (l : Lens) (f g : ℝ → ℂ) (s₀ s₁ t₀ t₁ : ℝ) (τ σ : ℝ → ℝ) : Prop where
  ok : LiftOK l
  s0 : 0 ≤ s₀
  slt : s₀ < s₁
  s1 : s₁ ≤ 1
  t0 : 0 ≤ t₀
  tlt : t₀ < t₁
  t1 : t₁ ≤ 1
  entry : l.entry = pt (lineArc f s₀)
  entry' : l.entry = pt (lineArc g t₀)
  exit : l.exit = pt (lineArc f s₁)
  exit' : l.exit = pt (lineArc g t₁)
  right : ∀ x > 0, l.liftMap ((x : ℝ) : ℂ) = f (τ x)
  left : ∀ x < 0, l.liftMap ((x : ℝ) : ℂ) = g (σ x)
  rm : StrictMonoOn τ (Ioi 0)
  lm : StrictAntiOn σ (Iio 0)
  rt : ∀ x > 0, ∃ s ∈ Ioo s₀ s₁, τ x = lt s
  lt' : ∀ x < 0, ∃ t ∈ Ioo t₀ t₁, σ x = lt t
  rs : ∀ s ∈ Ioo s₀ s₁, ∃ x > 0, τ x = lt s
  ls : ∀ t ∈ Ioo t₀ t₁, ∃ x < 0, σ x = lt t

theorem exists_clocks (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hv : l.valid) (hw : l.walls a.packedLine c.packedLine) :
    ∃ s₀ s₁ t₀ t₁ τ σ, Clocks l a.pos c.pos s₀ s₁ t₀ t₁ τ σ := by
  have hee := entry_ne_exit hv
  obtain ⟨hL, τ, σ, W⟩ := exists_walls ha hc hv hw
  obtain ⟨s₀, s₁, hs0, hs, hs1, hen, hex, hbr⟩ := wall_times ha hee hw.1 hw.2.2.1
  obtain ⟨t₀, t₁, ht0, ht, ht1, hen', hex', hbl⟩ := wall_times hc hee hw.2.1 hw.2.2.2
  have hone : ∀ {q : ℝ → ℂ} {e : Side} {κ : ℝ → ℝ} {u₀ u₁ : ℝ}, ProperLine q → 0 ≤ u₀ → u₁ ≤ 1 →
      bank l.chart e = pt '' (lineArc q '' Ioo u₀ u₁) → (∀ x ∈ e.ray, l.liftMap ((x : ℝ) : ℂ) = q (κ x)) →
      (∀ x ∈ e.ray, ∃ s ∈ Ioo u₀ u₁, κ x = lt s) ∧ ∀ s ∈ Ioo u₀ u₁, ∃ x ∈ e.ray, κ x = lt s := by
    intro q e κ u₀ u₁ hq h0 h1 hb hv'
    have hI : ∀ s ∈ Ioo u₀ u₁, s ∈ Ioo (0 : ℝ) 1 := fun s hs => ⟨h0.trans_lt hs.1, hs.2.trans_le h1⟩
    refine ⟨fun x hx => ?_, fun s hs => ?_⟩
    · obtain ⟨w, -, h3, s, hs, h4⟩ := lift_wall h0 h1 hb hx
      refine ⟨s, hs, hq.inj (pk_injective ?_)⟩
      rw [← hv' x hx, h3, ← h4, lineArc_mid (hI s hs)]
    · have h2 : pt (lineArc q s) ∈ bank l.chart e := by rw [hb]; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, h3⟩ := h2
      obtain ⟨w, h4, h5, -⟩ := lift_wall h0 h1 hb hx
      refine ⟨x, hx, hq.inj (pk_injective ?_)⟩
      rw [← hv' x hx, h5, ← lineArc_mid (hI s hs)]
      exact OnePoint.coe_injective (h4.symm.trans h3)
  obtain ⟨r1, r2⟩ := hone (e := .right) ha hs0 hs1 hbr fun x hx => W.right x (mem_ray.1.1 hx)
  obtain ⟨l1, l2⟩ := hone (e := .left) hc ht0 ht1 hbl fun x hx => W.left x (mem_ray.2.1 hx)
  exact ⟨s₀, s₁, t₀, t₁, τ, σ, hL, hs0, hs, hs1, ht0, ht, ht1, hen, hen', hex, hex', W.right, W.left, W.rm, W.la,
    fun x hx => r1 x (mem_ray.1.2 hx), fun x hx => l1 x (mem_ray.2.2 hx),
    fun s hs => (r2 s hs).imp fun x hx => ⟨mem_ray.1.1 hx.1, hx.2⟩, fun s hs => (l2 s hs).imp fun x hx => ⟨mem_ray.2.1 hx.1, hx.2⟩⟩

theorem exp_pk (w : ℂ) : expPacked (pt (pk w)) = pt (cexp w) := by
  rw [N42_4Fin.expPacked_diam (pk_mem w), unpk_pk]

/-- **The physical chart.** -/
def phys (l : Lens) (z : ℂ) : ℂ := value (expPacked (l.chart (pt z)))

theorem phys_eq (hL : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) : phys l z = cexp (l.liftMap z) := by
  unfold phys; rw [hL.chart z hz, exp_pk]; rfl

theorem H_sub {z : ℂ} (hz : z ∈ H) : z ∈ closure H \ {0} := ⟨subset_closure hz, fun h => by
  rw [mem_singleton_iff] at h; rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)⟩

theorem phys_zero {f : ℝ → ℂ} {s₀ : ℝ} (hen : l.entry = pt (lineArc f s₀)) (h0 : 0 ≤ s₀) (h1 : s₀ < 1) :
    phys l 0 = if s₀ = 0 then 0 else cexp (f (lt s₀)) := by
  have h2 : l.chart (pt 0) = pt (lineArc f s₀) := hen
  unfold phys
  rw [h2]
  split_ifs with h
  · rw [h, lineArc_zero, N42_4Fin.expPacked_neg]; rfl
  · rw [lineArc_mid ⟨h0.lt_of_ne' h, h1⟩, exp_pk]; rfl

theorem phys_cont (hv : l.valid) (hL : LiftOK l) {f : ℝ → ℂ} {s₀ : ℝ} (hen : l.entry = pt (lineArc f s₀)) (h0 : 0 ≤ s₀) (h1 : s₀ < 1) :
    ContinuousOn (phys l) (closure H) := by
  set q : ℂ → ℂ := fun z => value (l.chart (pt z)) with hq
  have hqe : ∀ z ∈ closure H, l.chart (pt z) = pt (q z) ∧ (q z ∈ Diam ∨ q z = 1 ∨ q z = -1) := fun z hz => by
    by_cases hz0 : z = 0
    · have h2 : l.chart (pt z) = pt (lineArc f s₀) := by rw [hz0]; exact hen
      have h3 : q z = lineArc f s₀ := by simp only [hq]; rw [h2]; rfl
      refine ⟨by rw [h3]; exact h2, ?_⟩
      rw [h3]
      rcases h0.eq_or_lt with h | h
      · rw [← h, lineArc_zero]; exact Or.inr (Or.inr rfl)
      · exact Or.inl (lineArc_mem ⟨h, h1⟩)
    · have h2 := hL.chart z ⟨hz, hz0⟩
      have h3 : q z = pk (l.liftMap z) := by simp only [hq]; rw [h2]; rfl
      exact ⟨by rw [h3]; exact h2, Or.inl (h3 ▸ pk_mem _)⟩
  have hqc : ContinuousOn q (closure H) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (ContinuousOn.congr ?_ fun z hz => (hqe z hz).1.symm)
    refine hv.2.2.1.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have h2 := N42_4Fin.expPacked_cont.comp hqc fun z hz => (hqe z hz).2
  refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 (h2.congr fun z hz => ?_)
  show pt (phys l z) = expPacked (pt (q z))
  unfold phys
  rw [(hqe z hz).1]
  by_cases hz0 : z = 0
  · have h3 : pt (q z) = pt (lineArc f s₀) := by rw [← (hqe z hz).1, hz0]; exact hen
    rw [h3]
    rcases h0.eq_or_lt with h | h
    · rw [← h, lineArc_zero, N42_4Fin.expPacked_neg]; rfl
    · rw [lineArc_mid ⟨h, h1⟩, exp_pk]; rfl
  · have h3 : pt (q z) = pt (pk (l.liftMap z)) := by rw [← (hqe z hz).1]; exact hL.chart z ⟨hz, hz0⟩
    rw [h3, exp_pk]; rfl

/-- On the half plane the physical chart is injective if the exponential is injective on the lens. -/
theorem phys_uni (hL : LiftOK l) (hi : InjOn cexp (points l.dom)) :
    DifferentiableOn ℂ (phys l) H ∧ InjOn (phys l) H ∧ phys l '' H = l.physical := by
  have h1 : EqOn (phys l) (fun z => cexp (l.liftMap z)) H := fun z hz => phys_eq hL (H_sub hz)
  refine ⟨(hL.diff.cexp).congr h1, fun z hz w hw h => ?_, ?_⟩
  · rw [h1 hz, h1 hw] at h
    exact hL.inj (H_sub hz) (H_sub hw) (hi (hL.maps hz) (hL.maps hw) h)
  · rw [image_congr h1]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, hL.maps hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨z, hz, rfl⟩ := hL.surj hy; exact ⟨z, hz, rfl⟩

/-- **A compact subset of the image has positive height in the chart.** -/
theorem exists_height {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ φ '' H) :
    ∃ ε > 0, ∀ z ∈ H, φ z ∈ K → ε < z.im := by
  have ho : ∀ n : ℕ, IsOpen {z : ℂ | 1 / ((n : ℝ) + 1) < z.im} := fun n => isOpen_lt continuous_const Complex.continuous_im
  have hs : ∀ n : ℕ, {z : ℂ | 1 / ((n : ℝ) + 1) < z.im} ⊆ H := fun n z hz => lt_trans (by positivity) (show 1 / ((n : ℝ) + 1) < z.im from hz)
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n : ℕ => φ '' {z : ℂ | 1 / ((n : ℝ) + 1) < z.im})
    (fun n => QuantumZipper.CA.isOpen_image_of_injOn open_H hd hi (ho n) (hs n)) (fun w hw => by
      obtain ⟨z, hz, rfl⟩ := hKs hw
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < z.im from hz)
      exact mem_iUnion.2 ⟨n, z, hn, rfl⟩) (Monotone.directed_le fun m n hmn => image_mono fun z hz => by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
        exact h1.trans_lt hz)
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun z hz hzK => ?_⟩
  obtain ⟨w, hw, he⟩ := hn hzK
  rwa [← hi (hs n hw) hz he]

end IGBlueprint.Lib.N37_4Fin
