import IGBlueprint.Lib.N78_MldFol

/-!
# Node 78.1: `BeginStep` from its parts

`common`: a line `ℓ` which runs into `A` and into `C` near their common start gives a common arc of `A` and `C`, and from there on they go together. `begin_together`: when
this holds as near to the start as one likes, `A` and `C` begin together. `beginStep_of`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom

variable {q : ℝ} {w : Word} {h : HField}

/-- A simple curve is away from its start after a positive time. -/
theorem far {D : Curve} (hD : D.Simple) {x : ℝ} (h0 : D.run 0 = realPt x) {r : ℝ} (hr : 0 < r) (_ : r ≤ 1) :
    ∃ ε₀ > 0, ∀ s ∈ Icc r 1, D.run s ∉ pt '' ball (x : ℂ) ε₀ := by
  have hc : IsClosed (D.run '' Icc r 1) := (isCompact_Icc.image (N17_2Window.continuous_run D)).isClosed
  have hn : pt (x : ℂ) ∈ (D.run '' Icc r 1)ᶜ := by
    rintro ⟨s, hs, e⟩
    exact (hr.trans_le hs.1).ne' (hD ⟨hr.le.trans hs.1, hs.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm))
  have h1 : pt ⁻¹' (D.run '' Icc r 1)ᶜ ∈ 𝓝 (x : ℂ) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨ε, hε, fun s hs h3 => ?_⟩
  obtain ⟨v, hv, e⟩ := h3
  exact h2 hv (show pt v ∈ D.run '' Icc r 1 from ⟨s, hs, e.symm⟩)

/-- A part of a common arc. -/
theorem sub_arc {l A : Curve} (hl : l.Simple) (hA : A.Simple) {a b c d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (e : l.run '' Icc a b = A.run '' Icc c d) (e0 : l.run a = A.run c) {σ m : ℝ} (hσ : a ≤ σ) (hσm : σ < m) (hm : m ≤ b) :
    ∃ α α' : ℝ, c ≤ α ∧ α < α' ∧ α' ≤ d ∧ l.run σ = A.run α ∧ l.run '' Icc σ m = A.run '' Icc α α' := by
  obtain ⟨k, k0, k1, kc, km, kmap, kr, -⟩ := N79_1Nest.arc_change hl hA ha hab hb hc hcd hd e e0
  have mσ : σ ∈ Icc a b := ⟨hσ, hσm.le.trans hm⟩
  have mm : m ∈ Icc a b := ⟨hσ.trans hσm.le, hm⟩
  have hsub : Icc σ m ⊆ Icc a b := Icc_subset_Icc hσ hm
  refine ⟨k σ, k m, (kmap mσ).1, km mσ mm hσm, (kmap mm).2, (kr σ mσ).symm, ?_⟩
  rw [← (kc.mono hsub).image_Icc_of_monotoneOn hσm.le (km.monotoneOn.mono hsub), image_image]
  exact image_congr fun z hz => (kr z (hsub hz)).symm

/-- **A line which runs into both curves.** -/
theorem common {A C : Curve} (hA : A.Simple) (hC : C.Simple) (hP : Apart q w h) (hA1 : A.run 1 = pole) (hC1 : C.run 1 = pole) {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1)
    (hRA : ∀ s ∈ Ioo (0:ℝ) 1, Runs q w h A s) (hRC : ∀ s ∈ Ioo (0:ℝ) δ, Runs q w h C s) {x ε : ℝ} {y : ℚ}
    (hl : ((N7_1H.stepsOf q w).line q y 0 h).Simple) (hlf : ∀ s ∈ Ico (0:ℝ) 1, ((N7_1H.stepsOf q w).line q y 0 h).run s ≠ pole)
    (hRl : ∀ s ∈ Ioo (0:ℝ) 1, Runs q w h ((N7_1H.stepsOf q w).line q y 0 h) s) (hfar : ∀ s ∈ Icc δ 1, C.run s ∉ pt '' ball (x : ℂ) ε)
    (cA : Catches q w h A x ε y) (cC : Catches q w h C x ε y) :
    ∃ α γ u : ℝ, 0 ≤ α ∧ α < u ∧ u ≤ 1 ∧ 0 ≤ γ ∧ γ < δ ∧ A.run α = C.run γ ∧ A.run α ∈ pt '' ball (x : ℂ) ε ∧ A.run '' Icc α u = C.run '' Icc γ δ ∧ A.run u = C.run δ := by
  set l := (N7_1H.stepsOf q w).line q y 0 h
  obtain ⟨-, a, b, c, d, a0, ab, b1, c0, cd, d1, e0, e, hb⟩ := cA
  obtain ⟨-, a', b', c', d', a0', ab', b1', c0', cd', d1', e0', e', hb'⟩ := cC
  -- the arc of `C` is before `δ`
  have hCd : ∀ s ∈ Icc c' d', s < δ := fun s hs => by
    by_contra! hn
    have h1 : C.run s ∈ l.run '' Icc a' b' := e' ▸ mem_image_of_mem _ hs
    exact hfar s ⟨hn, hs.2.trans d1'⟩ (hb' (image_mono (Icc_subset_Icc_left a0') h1))
  have hcδ := hCd c' ⟨le_rfl, cd'.le⟩
  have hdδ := hCd d' ⟨cd'.le, le_rfl⟩
  have ha1 := ab.trans_le b1
  have ha1' := ab'.trans_le b1'
  -- `l` runs along `A` up to its end
  obtain ⟨v, hv, f1, f2⟩ : ∃ v ∈ Ioc c 1, l.run '' Icc a 1 = A.run '' Icc c v ∧ l.run 1 = A.run v := by
    rcases follow hl hA hP a0 ha1 le_rfl c0 (cd.trans_le d1) le_rfl (fun s hs => hRl s ⟨a0.trans_lt hs.1, hs.2⟩) (fun s hs => hRA s ⟨c0.trans_lt hs.1, hs.2⟩) e0
      ⟨b, ⟨ab, b1⟩, d, ⟨cd, d1⟩, e⟩ with h1 | ⟨u, hu, h1, h2⟩
    · exact h1
    · have hu1 : u = 1 := by
        by_contra hn
        exact hlf u ⟨a0.trans hu.1.le, lt_of_le_of_ne hu.2 hn⟩ (h2.trans hA1)
      exact ⟨1, ⟨cd.trans_le d1, le_rfl⟩, by rw [← h1, hu1], by rw [← h2, hu1]⟩
  -- `l` runs along `C` up to the time `δ` of `C` or to its end
  obtain ⟨m, v', hm, hm1, hv1, hv2, g1⟩ : ∃ m v' : ℝ, max a a' < m ∧ m ≤ 1 ∧ c' < v' ∧ v' ≤ δ ∧ l.run '' Icc a' m = C.run '' Icc c' v' := by
    rcases follow hl hC hP a0' ha1' le_rfl c0' hcδ hδ.2.le (fun s hs => hRl s ⟨a0'.trans_lt hs.1, hs.2⟩) (fun s hs => hRC s ⟨c0'.trans_lt hs.1, hs.2⟩) e0'
      ⟨b', ⟨ab', b1'⟩, d', ⟨cd', hdδ.le⟩, e'⟩ with ⟨v', hv', h1, -⟩ | ⟨u, hu, h1, h2⟩
    · exact ⟨1, v', max_lt ha1 ha1', le_rfl, hv'.1, hv'.2, h1⟩
    · refine ⟨u, δ, max_lt ?_ hu.1, hu.2, hcδ, le_rfl, h1⟩
      by_contra! hn
      refine hfar δ ⟨le_rfl, hδ.2.le⟩ (h2 ▸ hb (mem_image_of_mem _ ⟨a0'.trans hu.1.le, hn.trans ab.le⟩))
  obtain ⟨α, α', i1, i2, i3, i4, i5⟩ := sub_arc hl hA a0 ha1.le le_rfl c0 hv.1.le hv.2 f1 e0 (le_max_left a a') hm hm1
  obtain ⟨γ, γ', j1, j2, j3, j4, j5⟩ := sub_arc hl hC a0' ((le_max_right a a').trans hm.le) hm1 c0' hv1.le (hv2.trans hδ.2.le) g1 e0' (le_max_right a a') hm le_rfl
  have hα0 : 0 ≤ α := c0.trans i1
  have hγ0 : 0 ≤ γ := c0'.trans j1
  have hball : A.run α ∈ pt '' ball (x : ℂ) ε := by
    rw [← i4]
    rcases max_choice a a' with h1 | h1 <;> rw [h1]
    · exact hb (mem_image_of_mem _ ⟨a0, ab.le⟩)
    · exact hb' (mem_image_of_mem _ ⟨a0', ab'.le⟩)
  have hγδ : γ < δ := j2.trans_le (j3.trans hv2)
  have hαγ : A.run α = C.run γ := i4.symm.trans j4
  rcases follow hA hC hP hα0 (i2.trans_le (i3.trans hv.2)) le_rfl hγ0 hγδ hδ.2.le (fun s hs => hRA s ⟨hα0.trans_lt hs.1, hs.2⟩)
    (fun s hs => hRC s ⟨hγ0.trans_lt hs.1, hs.2⟩) hαγ ⟨α', ⟨i2, i3.trans hv.2⟩, γ', ⟨j2, j3.trans hv2⟩, i5.symm.trans j5⟩ with ⟨r, hr, -, h2⟩ | ⟨u, hu, h1, h2⟩
  · exact absurd (hC ⟨hγ0.trans hr.1.le, hr.2.trans hδ.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h2.symm.trans (hA1.trans hC1.symm))) (hr.2.trans_lt hδ.2).ne
  · exact ⟨α, γ, u, hα0, hu.1, hu.2, hγ0, hγδ, hαγ, hball, h1, h2⟩

/-- **Curves with common arcs near their common start begin together.** -/
theorem begin_together {A C : Curve} (hA : A.Simple) (hC : C.Simple) {x δ : ℝ} (hA0 : A.run 0 = realPt x) (hC0 : C.run 0 = realPt x) (hδ : δ ∈ Ioo (0:ℝ) 1) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (H : ∀ ε, 0 < ε → ε ≤ ε₁ → ∃ α γ u : ℝ, 0 ≤ α ∧ α < u ∧ u ≤ 1 ∧ 0 ≤ γ ∧ γ < δ ∧ A.run α = C.run γ ∧ A.run α ∈ pt '' ball (x : ℂ) ε ∧
      A.run '' Icc α u = C.run '' Icc γ δ ∧ A.run u = C.run δ) :
    ∃ u ∈ Ioc (0:ℝ) 1, ∃ v ∈ Ioc (0:ℝ) 1, A.run '' Icc 0 u = C.run '' Icc 0 v := by
  obtain ⟨α₀, γ₀, u, h1, h2, h3, -, -, -, -, -, h4⟩ := H ε₁ hε₁ le_rfl
  have hu0 : 0 < u := h1.trans_lt h2
  refine ⟨u, ⟨hu0, h3⟩, δ, ⟨hδ.1, hδ.2.le⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, hδ.1.le⟩, by rw [← h, hA0, hC0]⟩
    obtain ⟨ε₀, hε₀, hfar⟩ := far hA hA0 h (hr.2.trans h3)
    obtain ⟨α, γ, u', k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := H (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _)
    have hu' : u' = u := hA ⟨k1.trans k2.le, k3⟩ ⟨hu0.le, h3⟩ (k9.trans h4.symm)
    have hαr : α < r := by
      by_contra! hn
      exact hfar α ⟨hn, k2.le.trans k3⟩ (image_mono (ball_subset_ball (min_le_left _ _)) k7)
    obtain ⟨s, hs, e⟩ : A.run r ∈ C.run '' Icc γ δ := k8 ▸ mem_image_of_mem _ ⟨hαr.le, hu' ▸ hr.2⟩
    exact ⟨s, ⟨k4.trans hs.1, hs.2⟩, e⟩
  · rintro _ ⟨r, hr, rfl⟩
    rcases hr.1.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, hu0.le⟩, by rw [← h, hA0, hC0]⟩
    obtain ⟨ε₀, hε₀, hfar⟩ := far hC hC0 h (hr.2.trans hδ.2.le)
    obtain ⟨α, γ, u', k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := H (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _)
    have hu' : u' = u := hA ⟨k1.trans k2.le, k3⟩ ⟨hu0.le, h3⟩ (k9.trans h4.symm)
    have hγr : γ < r := by
      by_contra! hn
      exact hfar γ ⟨hn, k5.le.trans hδ.2.le⟩ (image_mono (ball_subset_ball (min_le_left _ _)) (k6 ▸ k7))
    obtain ⟨s, hs, e⟩ : C.run r ∈ A.run '' Icc α u' := k8.symm ▸ mem_image_of_mem _ ⟨hγr.le, hr.2⟩
    exact ⟨s, ⟨k1.trans hs.1, hu' ▸ hs.2⟩, e⟩

/-- **`BeginStep`** from its three parts and from three parts of `N78_MomTxt`. -/
theorem beginStep_of (hS : ShapeStep) (hI : InnerStep) (hR : RealStep) (h1 : CatchLineStep) (h2 : CatchContStep) (h3 : LeaveStep) : BeginStep := by
  intro p hp j z hz
  have hq := hp.1
  have hw := moving_legal hp j
  filter_upwards [hS p hp j z hz, hI p hp j z hz, hR p hp j z hz, h1 p hp j z hz, h2 p hp j z hz, h3 p hp j z hz, ae_stem (w := movingWord p j) hq hz,
    ae_chordX hq hw, ae_runs hq hw, ae_apart (w := movingWord p j) hq, ae_line (w := movingWord p j) hq] with h a1 a2 a3 a4 a5 a6 hst hX hRX hP hl hM hG
  obtain ⟨c1, c2, c3, c4⟩ := a1 hG
  have a2 := a2 hG
  have a3 := a3 hG
  obtain ⟨δ, hδ, a6⟩ := a6 hG
  have a4 := a4 hM hG
  have a5 := a5 hG
  set L := seedCurve p.q (movingWord p j) z 0 h
  set X := graphPath p.q (movingWord p j) h with hXd
  set C := contLine p.q (movingWord p j) z h
  set x := (arr p.q (movingWord p j) z h).x
  set A := afterEnd X L with hA
  have hfin : L.finish = realPt x := by rw [← hst]; exact hG.1.1.2.2
  have hLX : L.finish ∈ X.trace := by
    obtain ⟨t, ht, -, hs⟩ := hM
    exact hs (mem_image_of_mem _ ⟨ht.2.le, le_rfl⟩)
  obtain ⟨hτ, hτX⟩ := first_at hLX (by rw [hX.2.1, hfin]; exact OnePoint.coe_ne_infty _)
  have hAX : A = X.part (X.firstTime {L.finish}) 1 := rfl
  have hAs : A.Simple := hAX ▸ N4_5B.simple_part hX.1 hτ.1 hτ.2 le_rfl
  have hA0 : A.run 0 = realPt x := ((N47_3Fin.run_part_zero X _ 1).trans hτX).trans hfin
  have hA1 : A.run 1 = pole := (N47_3Fin.run_part_one X _ 1).trans hX.2.1
  have hAt : A.trace ⊆ closure half := by
    rw [hAX, N15_1.trace_part X hτ.1 hτ.2.le le_rfl]
    exact (image_mono (Icc_subset_Icc_left hτ.1)).trans hX.2.2
  have hRA : ∀ s ∈ Ioo (0:ℝ) 1, Runs p.q (movingWord p j) h A s := fun s hs => by
    have hsp : A.run s ≠ pole := fun h => hs.2.ne (hAs ⟨hs.1.le, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans hA1.symm))
    rcases half_or_real (hAt (mem_image_of_mem _ ⟨hs.1.le, hs.2.le⟩)) hsp with hH | ⟨y, hy⟩
    · exact Or.inl ⟨hH, ray_moves hX.1 hτ hAX hRX.1 hs hH⟩
    · exact Or.inr ⟨⟨y, hy⟩, line_moves hX.1 hτ hAX hRX.2 hs hy⟩
  have hRC : ∀ s ∈ Ioo (0:ℝ) δ, Runs p.q (movingWord p j) h C s := fun s hs => by
    have hs1 : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1, hs.2.trans hδ.2⟩
    have hsp : C.run s ≠ pole := fun h => hs1.2.ne (c1 ⟨hs1.1.le, hs1.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans c3.symm))
    rcases half_or_real (c4 (mem_image_of_mem _ ⟨hs1.1.le, hs1.2.le⟩)) hsp with hH | ⟨y, hy⟩
    · exact Or.inl ⟨hH, a2 s hs1 hH (a6 s ⟨hs.1, hs.2.le⟩)⟩
    · exact Or.inr ⟨⟨y, hy⟩, a3 s hs1 y hy⟩
  have hC0 : C.run 0 = realPt x := c2.trans hfin
  obtain ⟨ε₁, hε₁, hfar⟩ := far c1 hC0 hδ.1 hδ.2.le
  refine begin_together hAs c1 hA0 hC0 hδ hε₁ fun ε hε hεε => ?_
  obtain ⟨η, hη, h5⟩ := a5 ε hε
  obtain ⟨y, y1, y2, y3⟩ := a4 (min ε η) (lt_min hε hη)
  have y4 := h5 y y1 (y2.trans_le (min_le_right _ _))
  obtain ⟨m1, m2, m3⟩ := hl y y4.1
  obtain ⟨n1, a, b, c, d, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := y3
  exact common hAs c1 hP hA1 c3 hδ hRA hRC m1 m2 m3 (fun s hs h6 => hfar s hs (image_mono (ball_subset_ball hεε) h6))
    ⟨n1, a, b, c, d, n2, n3, n4, n5, n6, n7, n8, n9, n10.trans (image_mono (ball_subset_ball (min_le_left _ _)))⟩ y4

end IGBlueprint.Lib.N78_Mld
