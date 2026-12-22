import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.LensFields

/-! The lifted map of a lens: it is conformal, continuous and injective up to the two open
half lines, and follows the two walls there with strictly monotone clocks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

/-- The lifted map follows the curves `f` and `g` on the two half lines. -/
structure Walls (F : ℂ → ℂ) (f g : ℝ → ℂ) (τ σ : ℝ → ℝ) : Prop where
  right : ∀ x > 0, F ((x : ℝ) : ℂ) = f (τ x)
  left : ∀ x < 0, F ((x : ℝ) : ℂ) = g (σ x)
  rc : ContinuousOn τ (Ioi 0)
  rm : StrictMonoOn τ (Ioi 0)
  lc : ContinuousOn σ (Iio 0)
  la : StrictAntiOn σ (Iio 0)

/-- A curve in compactified coordinates which follows a proper line from the point of time `s₀`. -/
theorem wall_clock {q : ℝ → ℂ} (hq : ProperLine q) {s₀ s₁ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₁ ≤ 1)
    {k : ℝ → ℂ} (hk : ContinuousOn k (Ici 0)) (hki : InjOn k (Ici 0)) (hk0 : k 0 = lineArc q s₀)
    (hkm : ∀ x > 0, k x ∈ lineArc q '' Ioo s₀ s₁) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioi 0) ∧ StrictMonoOn τ (Ioi 0) ∧ (∀ x > 0, k x = pk (q (τ x))) ∧
      ∀ x > 0, ∃ t ∈ Ioo s₀ s₁, t ∈ Ioo (0 : ℝ) 1 ∧ τ x = lt t := by
  have hs : s₀ < s₁ := by obtain ⟨t, ht, -⟩ := hkm 1 one_pos; exact ht.1.trans ht.2
  have hsub : Icc s₀ s₁ ⊆ Icc 0 1 := Icc_subset_Icc h0 h1
  have hcont := (lineArc_continuousOn hq).mono hsub
  have hinj := (lineArc_injOn hq).mono hsub
  set T : ℝ → ℝ := Function.invFunOn (lineArc q) (Icc s₀ s₁) ∘ k with hT
  have hkI : ∀ x ∈ Ici (0 : ℝ), k x ∈ lineArc q '' Icc s₀ s₁ := by
    intro x hx
    rcases (show (0 : ℝ) ≤ x from hx).eq_or_lt with h | h
    · exact ⟨s₀, left_mem_Icc.2 hs.le, by rw [← h, hk0]⟩
    · exact image_mono Ioo_subset_Icc_self (hkm x h)
  have hTc : ContinuousOn T (Ici 0) := (continuousOn_invFunOn isCompact_Icc hcont hinj).comp hk hkI
  have hTv : ∀ x ∈ Ici (0 : ℝ), T x ∈ Icc s₀ s₁ ∧ lineArc q (T x) = k x := fun x hx =>
    ⟨Function.invFunOn_mem (hkI x hx), Function.invFunOn_eq (hkI x hx)⟩
  have hTi : InjOn T (Ici 0) := fun x hx y hy h => hki hx hy (by rw [← (hTv x hx).2, ← (hTv y hy).2, h])
  have hT0 : T 0 = s₀ := hinj (hTv 0 self_mem_Ici).1 (left_mem_Icc.2 hs.le) ((hTv 0 self_mem_Ici).2.trans hk0)
  have hTm : StrictMonoOn T (Ici 0) := by
    intro x hx y hy hxy
    have hy0 : (0 : ℝ) ≤ y := hy
    have h2 := ContinuousOn.strictMonoOn_of_injOn_Icc hy0 (by rw [hT0]; exact (hTv y hy).1.1)
      (hTc.mono fun z hz => hz.1) (hTi.mono fun z hz => hz.1)
    exact h2 ⟨hx, hxy.le⟩ ⟨hy0, le_rfl⟩ hxy
  have hTo : ∀ x > 0, T x ∈ Ioo s₀ s₁ := by
    intro x hx
    obtain ⟨t, ht, he⟩ := hkm x hx
    have := hinj (hTv x hx.le).1 (Ioo_subset_Icc_self ht) ((hTv x hx.le).2.trans he.symm)
    rw [this]; exact ht
  have hT1 : ∀ x > 0, T x ∈ Ioo (0 : ℝ) 1 := fun x hx => ⟨h0.trans_lt (hTo x hx).1, (hTo x hx).2.trans_le h1⟩
  refine ⟨lt ∘ T, continuousOn_lt.comp (hTc.mono Ioi_subset_Ici_self) hT1, fun x hx y hy hxy =>
    lt_strictMono (hT1 x hx) (hT1 y hy) (hTm (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy), fun x hx => ?_, fun x hx =>
      ⟨T x, hTo x hx, hT1 x hx, rfl⟩⟩
  rw [← (hTv x hx.le).2, lineArc_mid (hT1 x hx)]; rfl

/-- The basic properties of the lifted map. -/
structure LiftOK (l : Lens) : Prop where
  chart : ∀ z ∈ closure H \ {0}, l.chart (pt z) = pt (pk (l.liftMap z))
  cont : ContinuousOn l.liftMap (closure H \ {0})
  inj : InjOn l.liftMap (closure H \ {0})
  diff : DifferentiableOn ℂ l.liftMap H
  maps : MapsTo l.liftMap H (points l.dom)
  surj : SurjOn l.liftMap H (points l.dom)

theorem mem_clH {z : ℂ} : z ∈ closure H ↔ 0 ≤ z.im := by
  have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h1]; rfl

theorem ofReal_clH (x : ℝ) : ((x : ℝ) : ℂ) ∈ closure H := mem_clH.2 (by simp)

variable {l : Lens} {a c : Passage}

/-- The end points and the open walls of a lens in compactified time. -/
theorem wall_times (ha : ProperLine a.pos) (hee : l.entry ≠ l.exit) {s : Side} (hp : a.packedLine.precedes l.entry l.exit)
    (hb : (a.packedLine.between l.entry l.exit).openTrace = bank l.chart s) :
    ∃ s₀ s₁, 0 ≤ s₀ ∧ s₀ < s₁ ∧ s₁ ≤ 1 ∧ l.entry = pt (lineArc a.pos s₀) ∧ l.exit = pt (lineArc a.pos s₁) ∧
      bank l.chart s = pt '' (lineArc a.pos '' Ioo s₀ s₁) := by
  obtain ⟨s₀, hs₀, he₀⟩ := packed_point ha hp.1
  obtain ⟨s₁, hs₁, he₁⟩ := packed_point ha hp.2.1
  have hle : s₀ ≤ s₁ := by rw [he₀, he₁] at hp; exact (precedes_iff ha hs₀ hs₁).1 hp
  have hne : s₀ < s₁ := lt_of_le_of_ne hle fun h => hee (by rw [he₀, he₁, h])
  exact ⟨s₀, s₁, hs₀.1, hne, hs₁.2, he₀, he₁, by rw [← hb, he₀, he₁]; exact (between_eq ha hs₀ hs₁ hne).2⟩

theorem entry_ne_exit (hv : l.valid) : l.entry ≠ l.exit := fun h =>
  OnePoint.coe_ne_infty (0 : ℂ) (hv.2.2.2.1.injOn (N4_5.pt_mem_closure_half (by simp))
    N4_5.pole_mem_closure_half h)

theorem half_mem {z : ℂ} (hz : z ∈ H) : pt z ∈ half := mem_image_of_mem pt hz

theorem lift_open (hv : l.valid) {z : ℂ} (hz : z ∈ H) :
    l.liftMap z ∈ points l.dom ∧ l.chart (pt z) = pt (pk (l.liftMap z)) := by
  obtain ⟨w, hw, he⟩ := hv.2.1 (half_mem hz)
  have he' : l.chart (pt z) = pt (pk w) := he.symm
  have h1 : l.liftMap z = w := by
    unfold Lens.liftMap
    rw [Function.comp_apply, Function.comp_apply, he', unpack_pk]
  rw [h1]; exact ⟨hw, he'⟩

theorem lift_wall {q : ℝ → ℂ} {s₀ s₁ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₁ ≤ 1) {e : Side}
    (hb : bank l.chart e = pt '' (lineArc q '' Ioo s₀ s₁)) {x : ℝ} (hx : x ∈ e.ray) :
    ∃ w, l.chart (pt x) = pt (pk w) ∧ l.liftMap x = w ∧ pk w ∈ lineArc q '' Ioo s₀ s₁ := by
  have hm : l.chart (pt x) ∈ bank l.chart e := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [hb] at hm
  obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := hm
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩
  rw [lineArc_mid ht'] at he
  refine ⟨q (lt t), he.symm, ?_, t, ht, lineArc_mid ht'⟩
  unfold Lens.liftMap
  rw [Function.comp_apply, Function.comp_apply, ← he, unpack_pk]

theorem mem_ray {x : ℝ} : (x ∈ Side.right.ray ↔ 0 < x) ∧ (x ∈ Side.left.ray ↔ x < 0) := by
  constructor
  · simp [Side.ray, Side.sign]
  · simp [Side.ray, Side.sign]

theorem real_cases {z : ℂ} (hz : z ∈ closure H \ {0}) : z ∈ H ∨ ∃ x : ℝ, z = x ∧ (0 < x ∨ x < 0) := by
  rcases (mem_clH.1 hz.1).eq_or_lt with h | h
  · right
    have h1 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
    refine ⟨z.re, h1, ?_⟩
    rcases lt_trichotomy z.re 0 with h2 | h2 | h2
    · exact Or.inr h2
    · exact absurd (by rw [h1, h2]; simp) hz.2
    · exact Or.inl h2
  · exact Or.inl h

/-- **The lifted map of an incident lens.** -/
theorem exists_walls (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hv : l.valid)
    (hw : l.walls a.packedLine c.packedLine) :
    LiftOK l ∧ ∃ τ σ, Walls l.liftMap a.pos c.pos τ σ := by
  have hee := entry_ne_exit hv
  obtain ⟨s₀, s₁, hs0, hs, hs1, hen, -, hbr⟩ := wall_times ha hee hw.1 hw.2.2.1
  obtain ⟨t₀, t₁, ht0, ht, ht1, hen', -, hbl⟩ := wall_times hc hee hw.2.1 hw.2.2.2
  have hcc := hv.2.2.1
  have hci := hv.2.2.2.1.injOn
  have hch : ∀ z ∈ closure H \ {0}, l.chart (pt z) = pt (pk (l.liftMap z)) := by
    intro z hz
    rcases real_cases hz with h | ⟨x, rfl, hx | hx⟩
    · exact (lift_open hv h).2
    · obtain ⟨w, h1, h2, -⟩ := lift_wall hs0 hs1 hbr (mem_ray.1.2 hx)
      rw [h2]; exact h1
    · obtain ⟨w, h1, h2, -⟩ := lift_wall ht0 ht1 hbl (mem_ray.2.2 hx)
      rw [h2]; exact h1
  have hpts : MapsTo pt (closure H) (closure half) := fun z hz => N4_5.pt_mem_closure_half (mem_clH.1 hz)
  have hval : ContinuousOn (fun z => pk (l.liftMap z)) (closure H \ {0}) := by
    have h1 : ContinuousOn (fun z => l.chart (pt z)) (closure H \ {0}) :=
      hcc.comp OnePoint.continuous_coe.continuousOn fun z hz => hpts hz.1
    have h2 : ContinuousOn (fun z => pt (pk (l.liftMap z))) (closure H \ {0}) := h1.congr fun z hz => (hch z hz).symm
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 h2
  have hcont : ContinuousOn l.liftMap (closure H \ {0}) := by
    have := continuousOn_unpk.comp hval fun z _ => pk_mem _
    exact this.congr fun z _ => (unpk_pk _).symm
  have hinj : InjOn l.liftMap (closure H \ {0}) := by
    intro z hz w hw' h
    exact OnePoint.coe_injective (hci (hpts hz.1) (hpts hw'.1)
      ((hch z hz).trans ((congrArg (fun q => pt (pk q)) h).trans (hch w hw').symm)))
  refine ⟨⟨hch, hcont, hinj, fun z hz => ?_, fun z hz => (lift_open hv hz).1, fun w hw' => ?_⟩, ?_⟩
  · have h1 := hv.1.2.2.2.2 z (half_mem hz) (OnePoint.coe_ne_infty _)
    exact h1.differentiableWithinAt
  · obtain ⟨p, hp, he⟩ := hv.1.2.2.1.surjOn (mem_image_of_mem pt hw')
    obtain ⟨z, hz, rfl⟩ := hp
    exact ⟨z, hz, OnePoint.coe_injective he⟩
  -- the two clocks
  have hk : ∀ u : ℝ, u ≠ 0 → ContinuousOn (fun x : ℝ => value (l.chart (pt ((u * x : ℝ) : ℂ)))) (Ici 0) ∧
      InjOn (fun x : ℝ => value (l.chart (pt ((u * x : ℝ) : ℂ)))) (Ici 0) := by
    intro u hu
    have hfin : ∀ x : ℝ, 0 ≤ x → ∃ w, l.chart (pt ((u * x : ℝ) : ℂ)) = pt w := by
      intro x hx
      rcases hx.eq_or_lt with h | h
      · refine ⟨lineArc a.pos s₀, ?_⟩
        rw [← hen, ← h]; simp [Lens.entry]
      · exact ⟨_, hch _ ⟨ofReal_clH _, by simp [hu, h.ne']⟩⟩
    constructor
    · have h1 : ContinuousOn (fun x : ℝ => l.chart (pt ((u * x : ℝ) : ℂ))) (Ici 0) :=
        hcc.comp (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn fun x _ => hpts (ofReal_clH _)
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff).2 (h1.congr fun x hx => ?_)
      obtain ⟨w, hw'⟩ := hfin x hx
      change pt (value (l.chart (pt ((u * x : ℝ) : ℂ)))) = l.chart (pt ((u * x : ℝ) : ℂ))
      rw [hw']; rfl
    · intro x hx y hy h
      obtain ⟨w, hw'⟩ := hfin x hx
      obtain ⟨w', hw''⟩ := hfin y hy
      simp only [hw', hw''] at h
      have h2 := hci (hpts (ofReal_clH _)) (hpts (ofReal_clH _)) (hw'.trans ((congrArg pt h).trans hw''.symm))
      have h3 : u * x = u * y := by exact_mod_cast OnePoint.coe_injective h2
      exact mul_left_cancel₀ hu h3
  have hk0 : ∀ (u : ℝ) (q : ℝ → ℂ) (r : ℝ), l.entry = pt (lineArc q r) →
      value (l.chart (pt ((u * 0 : ℝ) : ℂ))) = lineArc q r := by
    intro u q r h
    rw [mul_zero, Complex.ofReal_zero]
    change value l.entry = _
    rw [h]; rfl
  obtain ⟨τ, h1, h2, h3, -⟩ := wall_clock ha hs0 hs1 (hk 1 one_ne_zero).1 (hk 1 one_ne_zero).2
    (hk0 1 _ _ hen) (fun x hx => by
      obtain ⟨w, a1, -, a3⟩ := lift_wall hs0 hs1 hbr (mem_ray.1.2 hx)
      simp only [one_mul]
      rw [a1]; exact a3)
  obtain ⟨σ, k1, k2, k3, -⟩ := wall_clock hc ht0 ht1 (hk (-1) (by norm_num)).1 (hk (-1) (by norm_num)).2
    (hk0 (-1) _ _ hen') (fun x hx => by
      obtain ⟨w, a1, -, a3⟩ := lift_wall ht0 ht1 hbl (mem_ray.2.2 (show -x < 0 by linarith))
      simp only [neg_one_mul]
      rw [a1]; exact a3)
  refine ⟨τ, fun x => σ (-x), fun x hx => ?_, fun x hx => ?_, h1, h2,
    k1.comp continuous_neg.continuousOn fun x hx => neg_pos.2 (show x < 0 from hx),
    fun x hx y hy hxy => k2 (neg_pos.2 (show y < 0 from hy)) (neg_pos.2 (show x < 0 from hx)) (neg_lt_neg hxy)⟩
  · have := h3 x hx
    simp only [one_mul] at this
    rw [hch _ ⟨ofReal_clH _, by simp [hx.ne']⟩] at this
    exact pk_injective this
  · have := k3 (-x) (neg_pos.2 hx)
    simp only [neg_mul_neg, one_mul] at this
    rw [hch _ ⟨ofReal_clH _, by simp [hx.ne]⟩] at this
    exact pk_injective this

end IGBlueprint.Lib.N29_7Fin
