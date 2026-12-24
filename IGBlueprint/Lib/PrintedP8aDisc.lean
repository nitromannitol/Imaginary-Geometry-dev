/-
Copyright (c) 2026 InteractingSLE contributors. All rights reserved.
-/
import IGBlueprint.Lib.PrintedArcPocket
import IGBlueprint.Lib.PrintedP8aCross
import InteractingSLE.Foundations.Complex.RiemannMap
import InteractingSLE.Foundations.Loewner.HullKernel

/-!
# The components of the complement of two lines of the half plane

Two good lines, each missing a side of the other, bound components with only finitely many
exceptional prime ends.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex Bornology Function
open scoped NNReal ENNReal
open QuantumZipper (H Hbar)
open QuantumZipper.CA (cayley cayleyInv diskMobius)
open SupercriticalConformalCovariance (IsConformalBijection)
open InteractingSLE InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn jordanOut)
open LQGMetric.JordanMap (IsJordanCurve)
open IGBlueprint.PrintedIV.ArcPocket (DiscArc exists_halfDisc)

namespace IGBlueprint.PrintedIV.P8a

/-! ## The Cayley transform -/

theorem im_nonneg_add_I {z : ℂ} (hz : 0 ≤ z.im) : z + I ≠ 0 :=
  QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz

theorem cayley_injOn : InjOn cayley {z : ℂ | 0 ≤ z.im} := fun a ha b hb h => by
  rw [← QuantumZipper.CA.cayleyInv_cayley (im_nonneg_add_I ha), h,
    QuantumZipper.CA.cayleyInv_cayley (im_nonneg_add_I hb)]

theorem cayley_real_mem_sphere {z : ℂ} (hz : z.im = 0) : cayley z ∈ sphere (0 : ℂ) 1 := by
  have h := QuantumZipper.CA.one_sub_sq_norm_cayley z (im_nonneg_add_I hz.ge)
  rw [hz, mul_zero, zero_div, sub_eq_zero] at h
  rw [mem_sphere_zero_iff_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact h.symm)

theorem cayley_continuousAt {z : ℂ} (hz : 0 ≤ z.im) : ContinuousAt cayley z :=
  (QuantumZipper.CA.differentiableAt_cayley (im_nonneg_add_I hz)).continuousAt

theorem cayley_mem_ball' {z : ℂ} (hz : z ∈ H) : cayley z ∈ ball (0 : ℂ) 1 :=
  QuantumZipper.CA.cayley_mem_ball hz

theorem cayleyInv_cayley' {z : ℂ} (hz : z ∈ H) : cayleyInv (cayley z) = z :=
  QuantumZipper.CA.cayleyInv_cayley (im_nonneg_add_I (le_of_lt hz))

theorem ne_one_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : w ≠ 1 := by
  rintro rfl
  simp at hw

theorem cayley_inv_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : cayley (cayleyInv w) = w :=
  QuantumZipper.CA.cayley_cayleyInv (ne_one_of_mem_ball hw)

theorem cayley_image_eq {S : Set ℂ} (hS : S ⊆ H) : cayley '' S = ball 0 1 ∩ cayleyInv ⁻¹' S := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨cayley_mem_ball' (hS hz), by rw [mem_preimage, cayleyInv_cayley' (hS hz)]; exact hz⟩
  · rintro ⟨hw, h⟩
    exact ⟨_, h, cayley_inv_of_mem_ball hw⟩

theorem isOpen_cayley_image {S : Set ℂ} (hSo : IsOpen S) (hS : S ⊆ H) : IsOpen (cayley '' S) := by
  rw [cayley_image_eq hS]
  exact (QuantumZipper.CA.continuousOn_cayleyInv.mono fun w hw =>
    ne_one_of_mem_ball hw).isOpen_inter_preimage isOpen_ball hSo

theorem continuousOn_cayley_H : ContinuousOn cayley H := fun _ hz =>
  (cayley_continuousAt (le_of_lt hz)).continuousWithinAt

/-- The Cayley transform carries components to components. -/
theorem image_cayley_component {S : Set ℂ} (hS : S ⊆ H) {z : ℂ} (hz : z ∈ S) :
    cayley '' connectedComponentIn S z = connectedComponentIn (cayley '' S) (cayley z) := by
  have hsub := connectedComponentIn_subset S z
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image _
      (continuousOn_cayley_H.mono (hsub.trans hS))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hz)) (image_mono hsub)
  · set D := connectedComponentIn (cayley '' S) (cayley z) with hD
    have hDS : D ⊆ cayley '' S := connectedComponentIn_subset _ _
    have hDb : D ⊆ ball 0 1 := fun w hw => by
      obtain ⟨s, hs, rfl⟩ := hDS hw
      exact cayley_mem_ball' (hS hs)
    have hpc : IsPreconnected (cayleyInv '' D) := isPreconnected_connectedComponentIn.image _
      (QuantumZipper.CA.continuousOn_cayleyInv.mono fun w hw => ne_one_of_mem_ball (hDb hw))
    have hsubS : cayleyInv '' D ⊆ S := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hDS hw
      rwa [cayleyInv_cayley' (hS hs)]
    have h := hpc.subset_connectedComponentIn
      ⟨cayley z, mem_connectedComponentIn (mem_image_of_mem _ hz), cayleyInv_cayley' (hS hz)⟩ hsubS
    intro w hw
    exact ⟨cayleyInv w, h (mem_image_of_mem _ hw), cayley_inv_of_mem_ball (hDb hw)⟩

/-! ## A line as an arc of the disc -/

section Line

variable {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ}

theorem exists_discArc (hη : GoodLine η ζ x) :
    ∃ g : ℝ → ℂ, DiscArc g ∧ g 0 = cayley x ∧
      arc g = cayley '' trace η ζ ∪ {w | w = 1 ∧ ζ = ⊤} := by
  have hleft : cayley (η 0) ∈ sphere (0 : ℂ) 1 := by
    rw [hη.zero]; exact cayley_real_mem_sphere (ofReal_im x)
  have him : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → 0 ≤ (η t).im := fun t ht => hη.im_nonneg ht
  have hmem : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → cayley (η t) ∈ closedBall (0 : ℂ) 1 := fun t ht =>
    QuantumZipper.CA.cayley_mem_closedBall (him t ht)
  by_cases h : ζ = ⊤
  swap
  · obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 h
    have hT' : (T : ℝ≥0∞) = ζ := hT
    have hT0 : 0 < T := by have := hη.pos; rw [← hT'] at this; exact_mod_cast this
    have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
    set τ : ℝ → ℝ≥0 := fun s => Real.toNNReal (s * T) with hτ
    have hτv : ∀ s ∈ Icc (0 : ℝ) 1, (τ s : ℝ) = s * T := fun s hs =>
      Real.coe_toNNReal _ (mul_nonneg hs.1 T.coe_nonneg)
    have hτm : ∀ s ∈ Icc (0 : ℝ) 1, (τ s : ℝ≥0∞) ≤ ζ := by
      intro s hs
      rw [← hT', ENNReal.coe_le_coe, ← NNReal.coe_le_coe, hτv s hs]
      exact mul_le_of_le_one_left T.coe_nonneg hs.2
    have hτc : Continuous τ := continuous_real_toNNReal.comp (by fun_prop)
    have h0 : τ 0 = 0 := by simp [hτ]
    have h1 : τ 1 = T := by simp [hτ]
    refine ⟨fun s => cayley (η (τ s)), ⟨?_, ?_, ?_, ?_, ?_⟩, by simp only [h0, hη.zero], ?_⟩
    · intro s hs
      have h2 : ContinuousWithinAt (fun s => η (τ s)) (Icc 0 1) s :=
        (hη.cont.comp hτc.continuousOn hτm) s hs
      show ContinuousWithinAt (cayley ∘ fun s => η (τ s)) (Icc 0 1) s
      exact ContinuousAt.comp_continuousWithinAt (g := cayley) (f := fun s => η (τ s)) (x := s)
        (cayley_continuousAt (him _ (hτm s hs))) h2
    · intro a ha b hb e
      have h2 := hη.inj (hτm a ha) (hτm b hb)
        (cayley_injOn (him _ (hτm a ha)) (him _ (hτm b hb)) e)
      have h3 := congrArg (fun q : ℝ≥0 => (q : ℝ)) h2
      simp only [hτv a ha, hτv b hb] at h3
      exact mul_right_cancel₀ hT0'.ne' h3
    · exact fun s hs => hmem _ (hτm s hs)
    · simpa only [h0] using hleft
    · simp only [h1]
      exact cayley_real_mem_sphere (hη.endReal T hT')
    · have e : {w : ℂ | w = 1 ∧ ζ = ⊤} = ∅ := by
        ext w; simp [h]
      rw [e, union_empty]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact mem_image_of_mem _ ⟨τ s, hτm s hs, rfl⟩
      · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        have htT : (t : ℝ) ≤ T := by rw [← hT'] at ht; exact_mod_cast ht
        have hs : (t : ℝ) / T ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg t.coe_nonneg T.coe_nonneg, (div_le_one hT0').2 htT⟩
        refine ⟨_, hs, ?_⟩
        have : τ ((t : ℝ) / T) = t := NNReal.coe_injective (by
          rw [hτv _ hs, div_mul_cancel₀ _ hT0'.ne'])
        simp only [this]
  · have htop : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ := fun t => by simp [h]
    have hcont := hη.continuous_top h
    set τ : ℝ → ℝ≥0 := fun s => Real.toNNReal (s / (1 - s)) with hτ
    set g : ℝ → ℂ := fun s => if s < 1 then cayley (η (τ s)) else 1 with hg
    have hg1 : ∀ s < 1, g s = cayley (η (τ s)) := fun s hs => ite_eq_left hs
    have hg2 : g 1 = 1 := ite_eq_right (lt_irrefl 1)
    have hτv : ∀ s ∈ Ico (0 : ℝ) 1, (τ s : ℝ) = s / (1 - s) := fun s hs =>
      Real.coe_toNNReal _ (div_nonneg hs.1 (sub_nonneg.2 hs.2.le))
    have hne1 : ∀ t : ℝ≥0, cayley (η t) ≠ 1 := fun t =>
      QuantumZipper.CA.cayley_ne_one (im_nonneg_add_I (him t (htop t)))
    have hfar : Tendsto (fun t => cayley (η t)) atTop (𝓝 1) :=
      QuantumZipper.CA.tendsto_cayley_cobounded.comp
        (tendsto_norm_atTop_iff_cobounded.1 (hη.trans h))
    have hτtop : Tendsto τ (𝓝[<] 1) atTop := by
      refine tendsto_real_toNNReal_atTop.comp ?_
      have h1 : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact sub_pos.2 (mem_Iio.1 hs)
      have h2 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp h1
      exact Tendsto.pos_mul_atTop one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) h2
    have hsurj : ∀ t : ℝ≥0, ∃ s ∈ Ico (0 : ℝ) 1, τ s = t := by
      intro t
      have h1 : (0 : ℝ) < 1 + t := add_pos_of_pos_of_nonneg one_pos t.coe_nonneg
      have hs : (t : ℝ) / (1 + t) ∈ Ico (0 : ℝ) 1 :=
        ⟨div_nonneg t.coe_nonneg h1.le, (div_lt_one h1).2 (lt_one_add _)⟩
      refine ⟨_, hs, NNReal.coe_injective ?_⟩
      rw [hτv _ hs, one_sub_div h1.ne', add_sub_cancel_right, div_div_div_cancel_right₀ h1.ne',
        div_one]
    refine ⟨g, ⟨?_, ?_, ?_, ?_, ?_⟩, by
      rw [hg1 0 one_pos, show τ 0 = 0 by simp [hτ], hη.zero], ?_⟩
    · intro s hs
      rcases hs.2.lt_or_eq with h1 | rfl
      · refine ContinuousAt.continuousWithinAt ?_
        have h3 : ContinuousAt τ s :=
          continuous_real_toNNReal.continuousAt.comp
            (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne')
        have h4 : ContinuousAt (fun s => η (τ s)) s := hcont.continuousAt.comp h3
        have h2 : ContinuousAt (fun s => cayley (η (τ s))) s := by
          show ContinuousAt (cayley ∘ fun s => η (τ s)) s
          exact ContinuousAt.comp (g := cayley) (f := fun s => η (τ s)) (x := s)
            (cayley_continuousAt (him _ (htop (τ s)))) h4
        exact h2.congr ((gt_mem_nhds h1).mono fun a ha => (hg1 a ha).symm)
      · refine ContinuousWithinAt.mono ?_ (show Icc (0 : ℝ) 1 ⊆ Iic 1 from fun a ha => ha.2)
        rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, hg2]
        refine (hfar.comp hτtop).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with a ha
        exact (hg1 a ha).symm
    · intro a ha b hb e
      rcases ha.2.lt_or_eq with h1 | h1 <;> rcases hb.2.lt_or_eq with h2 | h2
      · rw [hg1 a h1, hg1 b h2] at e
        have h3 := hη.inj (htop _) (htop _)
          (cayley_injOn (him _ (htop _)) (him _ (htop _)) e)
        have h4 := congrArg (fun q : ℝ≥0 => (q : ℝ)) h3
        simp only [hτv a ⟨ha.1, h1⟩, hτv b ⟨hb.1, h2⟩] at h4
        rw [div_eq_div_iff (sub_pos.2 h1).ne' (sub_pos.2 h2).ne'] at h4
        linear_combination h4
      · rw [hg1 a h1, h2, hg2] at e
        exact absurd e (hne1 _)
      · rw [h1, hg2, hg1 b h2] at e
        exact absurd e.symm (hne1 _)
      · rw [h1, h2]
    · intro s hs
      rcases hs.2.lt_or_eq with h1 | rfl
      · rw [hg1 s h1]; exact hmem _ (htop _)
      · rw [hg2]; simp
    · rw [hg1 0 one_pos, show τ 0 = 0 by simp [hτ]]
      exact hleft
    · rw [hg2]; simp
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        rcases hs.2.lt_or_eq with h1 | rfl
        · rw [hg1 s h1]
          exact Or.inl (mem_image_of_mem _ ⟨_, htop _, rfl⟩)
        · exact Or.inr ⟨hg2, h⟩
      · rintro w (⟨_, ⟨t, -, rfl⟩, rfl⟩ | ⟨rfl, -⟩)
        · obtain ⟨s, hs, e⟩ := hsurj t
          exact ⟨s, ⟨hs.1, hs.2.le⟩, by rw [hg1 s hs.2, e]⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hg2⟩

variable {g : ℝ → ℂ}

/-- The arc of a line, in the open disc. -/
theorem cayley_mem_arc_iff (hη : GoodLine η ζ x)
    (hg : arc g = cayley '' trace η ζ ∪ {w | w = 1 ∧ ζ = ⊤}) {a : ℂ} (ha : a ∈ H) :
    cayley a ∈ arc g ↔ a ∈ trace η ζ := by
  have ha' : 0 ≤ a.im := le_of_lt ha
  rw [hg]
  constructor
  · rintro (⟨b, hb, e⟩ | ⟨e, -⟩)
    · exact cayley_injOn (hη.trace_subset_im hb) ha' e ▸ hb
    · exact absurd e (ne_one_of_mem_ball (cayley_mem_ball' ha))
  · exact fun h => Or.inl (mem_image_of_mem _ h)

/-- The line runs through the open disc near every point of its arc. -/
theorem exists_cayley_mem_of_mem_arc (hη : GoodLine η ζ x)
    (hg : arc g = cayley '' trace η ζ ∪ {w | w = 1 ∧ ζ = ⊤}) {p : ℂ} (hp : p ∈ arc g)
    {V : Set ℂ} (hV : V ∈ 𝓝 p) : ∃ b ∈ trace η ζ, b ∈ H ∧ cayley b ∈ V := by
  rw [hg] at hp
  rcases hp with ⟨_, ⟨s, hs, rfl⟩, rfl⟩ | ⟨rfl, htop⟩
  · have h1 : cayley ⁻¹' V ∈ 𝓝 (η s) := cayley_continuousAt (hη.im_nonneg hs) hV
    obtain ⟨u, hu, -, -, huV, huH⟩ := hη.exists_mem_H hs h1 one_pos
    exact ⟨η u, ⟨u, hu, rfl⟩, huH, huV⟩
  · have hfar : Tendsto (fun t => cayley (η t)) atTop (𝓝 1) :=
      QuantumZipper.CA.tendsto_cayley_cobounded.comp
        (tendsto_norm_atTop_iff_cobounded.1 (hη.trans htop))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hfar.eventually_mem hV)
    obtain ⟨u, hu, huH⟩ := hη.fresh T (T + 1) (lt_add_one T) (by simp [htop])
    exact ⟨η u, ⟨u, by simp [htop], rfl⟩, huH.1, hT u hu.1.le⟩

end Line

/-! ## The sides of the arc -/

theorem sides_image {A L R : Set ℂ} {g : ℝ → ℂ} (h : Sides A L R)
    (hg : ∀ a ∈ H, cayley a ∈ arc g ↔ a ∈ A) :
    IsOpen (cayley '' L) ∧ IsOpen (cayley '' R) ∧ Disjoint (cayley '' L) (cayley '' R) ∧
      cayley '' L ∪ cayley '' R = ball 0 1 \ arc g ∧ arc g ∩ ball 0 1 ⊆ closure (cayley '' L) := by
  have hLH : L ⊆ H := fun z hz => (h.union ▸ Or.inl hz : z ∈ H \ A).1
  have hRH : R ⊆ H := fun z hz => (h.union ▸ Or.inr hz : z ∈ H \ A).1
  refine ⟨isOpen_cayley_image h.openL hLH, isOpen_cayley_image h.openR hRH, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have := cayley_injOn (le_of_lt (show 0 < b.im from hRH hb))
      (le_of_lt (show 0 < a.im from hLH ha)) e
    exact h.disj.notMem_of_mem_left ha (this ▸ hb)
  · rw [← image_union, h.union]
    refine Subset.antisymm ?_ fun w ⟨hw, hwg⟩ => ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨cayley_mem_ball' ha.1, fun hc => ha.2 ((hg a ha.1).1 hc)⟩
    · have hH : cayleyInv w ∈ H := QuantumZipper.CA.cayleyInv_mem_H hw
      refine ⟨cayleyInv w, ⟨hH, fun hc => hwg ?_⟩, cayley_inv_of_mem_ball hw⟩
      rw [← cayley_inv_of_mem_ball hw]
      exact (hg _ hH).2 hc
  · rintro w ⟨hwg, hw⟩
    have hH : cayleyInv w ∈ H := QuantumZipper.CA.cayleyInv_mem_H hw
    have hA : cayleyInv w ∈ A := (hg _ hH).1 (by rwa [cayley_inv_of_mem_ball hw])
    have h1 := h.adhL ⟨hA, hH⟩
    have h2 := mem_closure_image (cayley_continuousAt (le_of_lt hH)) h1
    rwa [cayley_inv_of_mem_ball hw] at h2

/-- The other arc does not come to the side which its line misses. -/
theorem closure_image_inter_arc {η' : ℝ≥0 → ℂ} {ζ' : ℝ≥0∞} {y : ℝ} {L R : Set ℂ} {gA gB : ℝ → ℂ}
    {A : Set ℂ} (hη' : GoodLine η' ζ' y)
    (hgB : arc gB = cayley '' trace η' ζ' ∪ {w | w = 1 ∧ ζ' = ⊤}) (hgA : DiscArc gA)
    (h : Sides A L R) (hg : ∀ a ∈ H, cayley a ∈ arc gA ↔ a ∈ A)
    (hmiss : Disjoint (trace η' ζ') L) : closure (cayley '' L) ∩ arc gB ⊆ arc gA := by
  rintro p ⟨hpL, hpB⟩
  by_contra hpA
  obtain ⟨hLo, hRo, hdisj, hun, -⟩ := sides_image h hg
  obtain ⟨ρ, hρ, hpc, hd, -⟩ := exists_halfDisc (q := p) hgA.isClosed hpA
  have hLH : L ⊆ H := fun z hz => (h.union ▸ Or.inl hz : z ∈ H \ A).1
  have hsub : ball p ρ ∩ ball 0 1 ⊆ cayley '' L ∪ cayley '' R := by
    rw [hun]
    exact fun w hw => ⟨hw.2, hd.notMem_of_mem_left hw⟩
  obtain ⟨w, hwb, hwL⟩ := mem_closure_iff.1 hpL _ isOpen_ball (mem_ball_self hρ)
  have hwb1 : w ∈ ball (0 : ℂ) 1 := by
    obtain ⟨a, ha, rfl⟩ := hwL
    exact cayley_mem_ball' (hLH ha)
  have hBL : ball p ρ ∩ ball 0 1 ⊆ cayley '' L := by
    rcases hpc.subset_or_subset hLo hRo hdisj hsub with h1 | h1
    · exact h1
    · exact absurd (h1 ⟨hwb, hwb1⟩) (hdisj.notMem_of_mem_left hwL)
  obtain ⟨b, hb, hbH, hbV⟩ :=
    exists_cayley_mem_of_mem_arc hη' hgB hpB (ball_mem_nhds p hρ)
  obtain ⟨a, ha, e⟩ := hBL ⟨hbV, cayley_mem_ball' hbH⟩
  have : a = b := cayley_injOn (le_of_lt (show 0 < a.im from hLH ha))
    (le_of_lt (show 0 < b.im from hbH)) e
  exact hmiss.notMem_of_mem_left hb (this ▸ ha)

/-! ## The exceptional ends -/

/-- **Back to the half plane.** A component of the complement of two lines whose image in the disc
is a Jordan domain, with the alternative at all but finitely many points of its boundary, has
finitely many exceptional prime ends. -/
theorem carry_back {A B : Set ℂ} {gA gB : ℝ → ℂ} {ζA ζB : ℝ≥0∞}
    (hAim : A ⊆ {z : ℂ | 0 ≤ z.im}) (hBim : B ⊆ {z : ℂ | 0 ≤ z.im})
    (hgAe : arc gA = cayley '' A ∪ {w | w = 1 ∧ ζA = ⊤})
    (hgBe : arc gB = cayley '' B ∪ {w | w = 1 ∧ ζB = ⊤})
    {C : Set ℂ} (hCH : C ⊆ H) (hCne : C.Nonempty) {J F : Set ℂ} (hJ : IsJordanCurve J)
    (hCJ' : cayley '' C = jordanIn J) (hF : F.Finite)
    (hgood : ∀ p ∈ J, p ∉ F →
      (p ∈ arc gB ∪ sphere 0 1 ∧ ∃ r > 0, arc gA ∩ ball p r ⊆ arc gB) ∨
        (p ∈ arc gA ∪ sphere 0 1 ∧ ∃ r > 0, arc gB ∩ ball p r ⊆ arc gA))
    {f : ℂ → ℂ} (hf : IsConformalBijection f (ball 0 1) C) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p ∈ B ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, A ∩ ball p r ⊆ B) ∨
          (p ∈ A ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, B ∩ ball p r ⊆ A)) := by
  set U : Set ℂ := cayley '' C with hU
  have hUJ : U = jordanIn J := hCJ'
  -- the conformal map of the disc onto `U` extends to the closed disc
  have hUo : IsOpen U := hUJ ▸ WangWu.isOpen_jordanIn hJ
  have hUpc : IsPreconnected U := hUJ ▸ WangWu.isPreconnected_jordanIn hJ
  have hUb : IsBounded U := hUJ ▸ WangWu.isBounded_jordanIn hJ
  obtain ⟨c₀, hc₀⟩ := hCne
  have hp : cayley c₀ ∈ U := mem_image_of_mem _ hc₀
  have hfr : frontier U = J := hUJ ▸ WangWu.frontier_jordanIn hJ
  have hcomp : ∀ a ∉ U, ¬ IsBounded (connectedComponentIn Uᶜ a) := by
    intro a ha hb
    have hJo : J ⊆ closure (jordanOut J) := by
      intro w hw
      rw [← WangWu.frontier_jordanOut hJ] at hw
      exact hw.1
    have hsub : closure (jordanOut J) ⊆ Uᶜ := by
      rw [hUJ]
      exact closure_minimal
        (fun w hw h => (WangWu.disjoint_jordanIn_jordanOut J).notMem_of_mem_left h hw)
        (WangWu.isOpen_jordanIn hJ).isClosed_compl
    have haO : a ∈ closure (jordanOut J) := by
      rcases em (a ∈ J) with h | h
      · exact hJo h
      have : a ∈ jordanIn J ∪ jordanOut J := (WangWu.compl_eq_jordanIn_union_jordanOut J) ▸ h
      exact subset_closure (this.resolve_left (hUJ ▸ ha))
    have h1 : closure (jordanOut J) ⊆ connectedComponentIn Uᶜ a :=
      (WangWu.isPreconnected_jordanOut hJ).closure.subset_connectedComponentIn haO hsub
    obtain ⟨j, hj⟩ : J.Nonempty := by
      rw [← hfr]
      exact nonempty_frontier_iff.2 ⟨⟨_, hp⟩, fun h =>
        NormedSpace.unbounded_univ ℝ ℂ (h ▸ hUb)⟩
    obtain ⟨q, hq⟩ : (jordanOut J).Nonempty := closure_nonempty_iff.1 ⟨j, hJo hj⟩
    refine hq.2 (hb.subset (Subset.trans ?_ h1))
    intro w hw
    refine subset_closure ⟨connectedComponentIn_subset _ _ hw, ?_⟩
    rw [← connectedComponentIn_eq hw]
    exact hq.2
  obtain ⟨φ, hφc, hφi, hφd, -, hφU, hφS⟩ :=
    Foundations.Schoenflies.carath_basepoint hUo hUpc hp hUb hcomp (hfr.symm ▸ hJ)
  have hφ : IsConformalBijection φ (ball 0 1) U :=
    ⟨hφd, hφU ▸ (hφi.mono ball_subset_closedBall).bijOn_image⟩
  have hcf : IsConformalBijection (cayley ∘ f) (ball 0 1) U := by
    refine isConformalBijection_comp ⟨fun w hw => ?_, ?_⟩ hf
    · exact (QuantumZipper.CA.differentiableAt_cayley
        (im_nonneg_add_I (le_of_lt (hCH hw)))).differentiableWithinAt
    · exact InjOn.bijOn_image ((cayley_injOn).mono fun w hw => le_of_lt (show 0 < w.im from hCH hw))
  set g : ℂ → ℂ := invFunOn φ (ball 0 1) ∘ (cayley ∘ f) with hg
  have hgc : IsConformalBijection g (ball 0 1) (ball 0 1) :=
    isConformalBijection_comp (isConformalBijection_invFunOn isOpen_ball hφ) hcf
  obtain ⟨u, a, hu, ha, hga⟩ := exists_eqOn_mul_diskMobius_of_isConformalBijection hgc
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  set G : ℂ → ℂ := fun z => u * diskMobius a z with hG
  have hGc : ContinuousOn G (closedBall 0 1) :=
    continuousOn_const.mul (QuantumZipper.CA.differentiableOn_diskMobius ha').continuousOn
  have hGn : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ closedBall (0 : ℂ) 1 := by
    intro z hz
    have h1 : MapsTo G (closure (ball 0 1)) (closure (ball 0 1)) := by
      refine MapsTo.closure_of_continuousOn (fun w hw => ?_)
        (by rwa [closure_ball _ one_ne_zero])
      show u * diskMobius a w ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
      exact mem_ball_zero_iff.1 (QuantumZipper.CA.diskMobius_mem_ball ha' hw)
    rw [closure_ball _ one_ne_zero] at h1
    exact h1 hz
  have hGi : InjOn G (closedBall 0 1) := by
    intro z hz w hw e
    have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; exact zero_ne_one hu
    have e' := mul_left_cancel₀ hu0 e
    rw [← QuantumZipper.CA.diskMobius_neg_diskMobius ha' (mem_closedBall_zero_iff.1 hz), e',
      QuantumZipper.CA.diskMobius_neg_diskMobius ha' (mem_closedBall_zero_iff.1 hw)]
  set Φ : ℂ → ℂ := φ ∘ G with hΦ
  have hΦc : ContinuousOn Φ (closedBall 0 1) := hφc.comp hGc hGn
  have hΦi : InjOn Φ (closedBall 0 1) := hφi.comp hGi hGn
  have hΦf : ∀ z ∈ ball (0 : ℂ) 1, Φ z = cayley (f z) := by
    intro z hz
    have h1 : cayley (f z) ∈ φ '' ball 0 1 := by
      rw [hφU]
      exact hcf.2.mapsTo hz
    show φ (u * diskMobius a z) = cayley (f z)
    have e : g z = u * diskMobius a z := hga hz
    rw [← e]
    exact invFunOn_eq h1
  -- the exceptional points
  set E : Set ℂ := {q ∈ sphere (0 : ℂ) 1 | Φ q ∈ insert 1 F} with hE
  have hEfin : E.Finite := by
    refine Set.Finite.of_finite_image (f := Φ) ((hF.insert 1).subset ?_)
      (hΦi.mono fun q hq => sphere_subset_closedBall hq.1)
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2
  refine ⟨E, hEfin, fun q hq hqE => ?_⟩
  have hqc : q ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hq
  have hq1 : Φ q ≠ 1 := fun h => hqE ⟨hq, Or.inl h⟩
  have hqF : Φ q ∉ F := fun h => hqE ⟨hq, Or.inr h⟩
  have hqJ : Φ q ∈ J := by
    have h1 : ‖G q‖ = 1 := by
      have h2 := QuantumZipper.CA.one_sub_sq_norm_diskMobius ha' (mem_sphere_zero_iff_norm.1 hq).le
      rw [mem_sphere_zero_iff_norm.1 hq, one_pow, sub_self, mul_zero, zero_div, sub_eq_zero] at h2
      show ‖u * diskMobius a q‖ = 1
      rw [norm_mul, hu, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact h2.symm)
    rw [← hfr, ← hφS]
    exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h1)
  have hqD : Φ q ∈ closedBall (0 : ℂ) 1 := by
    have h1 : φ (G q) ∈ closure (φ '' ball 0 1) := by
      have h2 : G q ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]; exact hGn q hqc
      refine ContinuousWithinAt.mem_closure_image ?_ h2
      exact (hφc _ (hGn q hqc)).mono ball_subset_closedBall
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    refine closure_mono ?_ h1
    rw [hφU]
    rintro w ⟨c, hc, rfl⟩
    exact cayley_mem_ball' (hCH hc)
  set p : ℂ := cayleyInv (Φ q) with hp'
  have hpim : 0 ≤ p.im := QuantumZipper.CA.cayleyInv_mem_Hbar hqD
  have hcp : cayley p = Φ q := QuantumZipper.CA.cayley_cayleyInv hq1
  refine ⟨p, ?_, ?_⟩
  · have h1 : Tendsto Φ (𝓝[ball 0 1] q) (𝓝 (Φ q)) := (hΦc q hqc).mono ball_subset_closedBall
    have h2 : ContinuousAt cayleyInv (Φ q) :=
      (QuantumZipper.CA.differentiableAt_cayleyInv hq1).continuousAt
    refine (h2.tendsto.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    show cayleyInv (Φ z) = f z
    rw [hΦf z hz]
    exact cayleyInv_cayley' (hCH (hf.2.mapsTo hz))
  -- carry the alternative back to the half plane
  have key : ∀ (X Y : Set ℂ) (gX gY : ℝ → ℂ) (ζY : ℝ≥0∞), X ⊆ {z : ℂ | 0 ≤ z.im} →
      Y ⊆ {z : ℂ | 0 ≤ z.im} → cayley '' X ⊆ arc gX →
      arc gY = cayley '' Y ∪ {w | w = 1 ∧ ζY = ⊤} →
      (Φ q ∈ arc gY ∪ sphere 0 1 ∧ ∃ r > 0, arc gX ∩ ball (Φ q) r ⊆ arc gY) →
      p ∈ Y ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, X ∩ ball p r ⊆ Y := by
    intro X Y gX gY ζY hX hY hgX hgY ⟨hmem, r, hr, hsub⟩
    constructor
    · rcases hmem with h | h
      · rw [hgY] at h
        rcases h with ⟨b, hb, e⟩ | ⟨e, -⟩
        · left
          have : b = p := cayley_injOn (hY hb) hpim (e.trans hcp.symm)
          exact this ▸ hb
        · exact absurd e hq1
      · right
        show p.im = 0
        rw [hp', QuantumZipper.CA.im_cayleyInv, mem_sphere_zero_iff_norm.1 h, one_pow, sub_self,
          zero_div]
    · have h1 : cayley ⁻¹' ball (Φ q) r ∈ 𝓝 p :=
        cayley_continuousAt hpim (hcp.symm ▸ ball_mem_nhds _ hr)
      obtain ⟨r', hr', h2⟩ := Metric.mem_nhds_iff.1 h1
      refine ⟨r', hr', fun w hw => ?_⟩
      have h3 := hsub ⟨hgX (mem_image_of_mem _ hw.1), h2 hw.2⟩
      rw [hgY] at h3
      rcases h3 with ⟨b, hb, e⟩ | ⟨e, -⟩
      · exact cayley_injOn (hY hb) (hX hw.1) e ▸ hb
      · exact absurd e (QuantumZipper.CA.cayley_ne_one (im_nonneg_add_I (hX hw.1)))
  have hgAsub : cayley '' A ⊆ arc gA := hgAe ▸ subset_union_left
  have hgBsub : cayley '' B ⊆ arc gB := hgBe ▸ subset_union_left
  rcases hgood _ hqJ hqF with h | h
  · exact Or.inl (key A B gA gB ζB hAim hBim hgAsub hgBe h)
  · exact Or.inr (key B A gB gA ζA hBim hAim hgBsub hgAe h)

/-- **Finitely many exceptional prime ends.** Let two good lines each miss a side of the other, and
let `C` be a component of the complement of both which is a component of the complement of
neither. Under a conformal map of the disc onto `C`, at all but finitely many points of the circle
the limit exists, lies on one line or on the real line, and near it the other line is contained in
the first. -/
theorem finite_exceptional_ends {η η' : ℝ≥0 → ℂ} {ζ ζ' : ℝ≥0∞} {x y : ℝ}
    (hη : GoodLine η ζ x) (hη' : GoodLine η' ζ' y)
    (hAB : Misses (trace η ζ) (trace η' ζ')) (hBA : Misses (trace η' ζ') (trace η ζ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ H \ (trace η ζ ∪ trace η' ζ'))
    (hCA : connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀ ≠
      connectedComponentIn (H \ trace η ζ) z₀)
    (hCB : connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀ ≠
      connectedComponentIn (H \ trace η' ζ') z₀)
    {f : ℂ → ℂ} (hf : IsConformalBijection f (ball 0 1)
      (connectedComponentIn (H \ (trace η ζ ∪ trace η' ζ')) z₀)) :
    ∃ E : Set ℂ, E.Finite ∧ ∀ q ∈ sphere (0 : ℂ) 1, q ∉ E →
      ∃ p : ℂ, Tendsto f (𝓝[ball 0 1] q) (𝓝 p) ∧
        ((p ∈ trace η' ζ' ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, trace η ζ ∩ ball p r ⊆ trace η' ζ') ∨
          (p ∈ trace η ζ ∪ {z : ℂ | z.im = 0} ∧ ∃ r > 0, trace η' ζ' ∩ ball p r ⊆ trace η ζ)) := by
  set A : Set ℂ := trace η ζ with hAdef
  set B : Set ℂ := trace η' ζ' with hBdef
  obtain ⟨gA, hgA, -, hgAe⟩ := exists_discArc hη
  obtain ⟨gB, hgB, -, hgBe⟩ := exists_discArc hη'
  have hmA : ∀ a ∈ H, cayley a ∈ arc gA ↔ a ∈ A := fun a ha => cayley_mem_arc_iff hη hgAe ha
  have hmB : ∀ a ∈ H, cayley a ∈ arc gB ↔ a ∈ B := fun a ha => cayley_mem_arc_iff hη' hgBe ha
  obtain ⟨LA, RA, hSA, hdA⟩ := hAB
  obtain ⟨LB, RB, hSB, hdB⟩ := hBA
  obtain ⟨hLAo, hRAo, hLRA, hLRAu, hALc⟩ := sides_image hSA hmA
  obtain ⟨hLBo, hRBo, hLRB, hLRBu, hBLc⟩ := sides_image hSB hmB
  have hLB := closure_image_inter_arc hη' hgBe hgA hSA hmA hdA
  have hLA := closure_image_inter_arc hη hgAe hgB hSB hmB hdB
  -- the components in the disc
  have himg : ∀ (X : Set ℂ) (S : Set ℂ), (∀ a ∈ H, cayley a ∈ S ↔ a ∈ X) →
      cayley '' (H \ X) = ball 0 1 \ S := by
    intro X S h
    refine Subset.antisymm ?_ fun w ⟨hw, hwS⟩ => ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨cayley_mem_ball' ha.1, fun hc => ha.2 ((h a ha.1).1 hc)⟩
    · have hH : cayleyInv w ∈ H := QuantumZipper.CA.cayleyInv_mem_H hw
      refine ⟨cayleyInv w, ⟨hH, fun hc => hwS ?_⟩, cayley_inv_of_mem_ball hw⟩
      rw [← cayley_inv_of_mem_ball hw]
      exact (h _ hH).2 hc
  have himgAB : cayley '' (H \ (A ∪ B)) = ball 0 1 \ (arc gA ∪ arc gB) :=
    himg _ _ fun a ha => or_congr (hmA a ha) (hmB a ha)
  have hzA : z₀ ∈ H \ A := ⟨hz₀.1, fun h => hz₀.2 (Or.inl h)⟩
  have hzB : z₀ ∈ H \ B := ⟨hz₀.1, fun h => hz₀.2 (Or.inr h)⟩
  set C : Set ℂ := connectedComponentIn (H \ (A ∪ B)) z₀ with hC
  have hCH : C ⊆ H := (connectedComponentIn_subset _ _).trans sdiff_subset
  set U : Set ℂ := cayley '' C with hU
  have hUc : U = connectedComponentIn (ball 0 1 \ (arc gA ∪ arc gB)) (cayley z₀) := by
    rw [hU, hC, image_cayley_component sdiff_subset hz₀, himgAB]
  have hinj : ∀ S T : Set ℂ, S ⊆ H → T ⊆ H → cayley '' S = cayley '' T → S = T := by
    intro S T hS hT e
    have h1 : ∀ S ⊆ H, cayleyInv '' (cayley '' S) = S := fun S hS => by
      rw [image_image]
      exact (image_congr fun a ha => cayleyInv_cayley' (hS ha)).trans (image_id' S)
    rw [← h1 S hS, ← h1 T hT, e]
  have hne : ∀ (X : Set ℂ) (S : Set ℂ), (∀ a ∈ H, cayley a ∈ S ↔ a ∈ X) → z₀ ∈ H \ X →
      C ≠ connectedComponentIn (H \ X) z₀ →
      connectedComponentIn (ball 0 1 \ (arc gA ∪ arc gB)) (cayley z₀) ≠
        connectedComponentIn (ball 0 1 \ S) (cayley z₀) := by
    intro X S h hz hC' e
    rw [← hUc, ← himg X S h, ← image_cayley_component sdiff_subset hz] at e
    exact hC' (hinj _ _ hCH ((connectedComponentIn_subset _ _).trans sdiff_subset) e)
  have hzD : cayley z₀ ∈ ball 0 1 \ (arc gA ∪ arc gB) := himgAB ▸ mem_image_of_mem _ hz₀
  obtain ⟨J, hJ, hCJ, F, hF, hgood⟩ :=
    ArcPocket.exists_finite_exceptional_of_two_arcs hgA hgB hLAo hRAo hLRA hLRAu hALc hLB
      hLBo hRBo hLRB hLRBu hBLc hLA hzD (hne A _ hmA hzA hCA) (hne B _ hmB hzB hCB)
  exact carry_back hη.trace_subset_im hη'.trace_subset_im hgAe hgBe hCH
    ⟨z₀, mem_connectedComponentIn hz₀⟩ hJ (hUc.trans hCJ) hF hgood hf

end IGBlueprint.PrintedIV.P8a
