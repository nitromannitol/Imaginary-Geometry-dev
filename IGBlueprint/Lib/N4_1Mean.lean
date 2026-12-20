import IGBlueprint.Lib.N4_1FlatL
import IGBlueprint.Lib.HarmBoundary

/-! # Node 4.1: the means of matched launches agree at the contacts (`MeanMatch`)

At a contact point the difference of the pulled-back means of two matched launches is harmonic
on a half-disk. At real points whose walls are not marks it tends to
`(height − χ l) − (height − χ l) = 0` (flat charts, the boundary limits of the means, matched
heights and arg limits). The points whose walls are marks are finitely many, and the difference is
bounded near each of them (bounded means, convergent args), so they are removable
(`HarmRemovable.tendsto_zero_of_finite`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N4_1

open IGBlueprint IGBlueprint.Lib.N2_2Integrand

/-- The pulled-back mean of a valid launch is harmonic on the outer corridor. -/
theorem harmonic_pulled {q : ℝ} {N : Nest} {A : Launch} (hA : A.valid N) :
    InnerProductSpace.HarmonicOnNhd
      (fun z => A.word.mean q (localCoord A.embed z) - chi q * A.arg z)
      (points N.outer.inside) := by
  obtain ⟨-, -, -, -, -, -, hd, hl, -⟩ := id hA
  have hOo : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
  intro z hz
  exact (harmonicAt_comp ((mean_ext A.word q).1 _ (embed_pt hA hz).2)
    (hd.analyticAt (hOo.mem_nhds hz))).sub
      ((harmonicOnNhd_lift hOo hd hl z hz).const_smul (c := chi q))

/-- The chart of a valid launch sends a flat point to its wall. -/
theorem localCoord_real {N : Nest} {A : Launch} (hA : A.valid N) {s : ℝ}
    (hs : s ∈ N.outer.flat) : localCoord A.embed s = (A.wall s : ℂ) := by
  show value (A.embed (realPt s)) = _
  rw [hA.2.2.2.2.2.2.2.2.2 s hs]
  rfl

theorem marks_finite (w : Word) : w.marks.Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).insert 0

/-- **MeanMatch.** -/
theorem meanMatch (q : ℝ) : MeanMatch q := by
  intro N A B hN hA hB hAB x hx
  obtain ⟨⟨hxl, hxr⟩, -⟩ := contact_strict hN hx
  obtain ⟨δA, hδA, hsubA, hcA, -, -⟩ := flatAt_launch hN hA x hx
  obtain ⟨δB, hδB, -, hcB, -, -⟩ := flatAt_launch hN hB x hx
  set ρ := min (min δA δB) (min (x - N.outer.l) (N.outer.r - x)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hδA hδB) (lt_min (by linarith) (by linarith))
  have hρA : ρ ≤ δA := (min_le_left _ _).trans (min_le_left _ _)
  have hρB : ρ ≤ δB := (min_le_left _ _).trans (min_le_right _ _)
  have hρl : ρ ≤ x - N.outer.l := (min_le_right _ _).trans (min_le_left _ _)
  have hρr : ρ ≤ N.outer.r - x := (min_le_right _ _).trans (min_le_right _ _)
  have hIoo : ∀ t ∈ Ioo (x - ρ) (x + ρ), t ∈ Ioo N.outer.l N.outer.r := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hball : ∀ t ∈ Ioo (x - ρ) (x + ρ), (t : ℂ) ∈ ball (x : ℂ) ρ := fun t ht => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hO : ball (x : ℂ) ρ ∩ H ⊆ points N.outer.inside := fun z hz =>
    hsubA ⟨ball_subset_ball hρA hz.1, hz.2⟩
  refine ⟨ρ, hρ0, ?_⟩
  set F := {t | t ∈ Ioo (x - ρ) (x + ρ) ∧ A.wall t ∈ A.word.marks} with hF
  have hFfin : F.Finite := by
    refine Set.Finite.of_finite_image (f := A.wall) ((marks_finite A.word).subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact ht.2
    · intro s hs t ht he
      exact hA.2.2.2.2.2.2.2.2.1.injOn (Ioo_subset_Icc_self (hIoo s hs.1))
        (Ioo_subset_Icc_self (hIoo t ht.1)) he
  -- the outer corridor near a point of the window
  have hnhd : ∀ t ∈ Ioo (x - ρ) (x + ρ), points N.outer.inside ∈ 𝓝[H] (t : ℂ) := by
    intro t ht
    rw [mem_nhdsWithin]
    exact ⟨ball (x : ℂ) ρ, isOpen_ball, hball t ht, hO⟩
  refine HarmRemovable.tendsto_zero_of_finite hFfin
    (((harmonic_pulled hA).sub (harmonic_pulled hB)).mono hO) ?_ ?_
  · -- a local bound at each exceptional point
    rintro t ⟨ht, -⟩ -
    obtain ⟨-, ⟨l, hlA, hlB⟩, -⟩ := hAB t (hIoo t ht)
    obtain ⟨CA, hCA⟩ := (mean_ext A.word q).2.1
    obtain ⟨CB, hCB⟩ := (mean_ext B.word q).2.1
    obtain ⟨ea, hea, hA1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlA 1 one_pos
    obtain ⟨eb, heb, hB1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlB 1 one_pos
    obtain ⟨e, he, hesub⟩ := Metric.isOpen_iff.1 isOpen_ball _ (hball t ht)
    refine ⟨min e (min ea eb), lt_min he (lt_min hea heb),
      CA + |chi q| * (|l| + 1) + (CB + |chi q| * (|l| + 1)), fun z hz => ?_⟩
    have hzO : z ∈ points N.outer.inside :=
      hO ⟨hesub (ball_subset_ball (min_le_left _ _) hz.1), hz.2⟩
    have hdz : dist z (t : ℂ) < min e (min ea eb) := hz.1
    have ha : |A.arg z| ≤ |l| + 1 := by
      have := hA1 hzO (lt_of_lt_of_le hdz ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (A.arg z) l
      linarith
    have hb : |B.arg z| ≤ |l| + 1 := by
      have := hB1 hzO (lt_of_lt_of_le hdz ((min_le_right _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (B.arg z) l
      linarith
    have hmA := hCA _ (embed_pt hA hzO).2
    have hmB := hCB _ (embed_pt hB hzO).2
    have k1 : |chi q * A.arg z| ≤ |chi q| * (|l| + 1) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have k2 : |chi q * B.arg z| ≤ |chi q| * (|l| + 1) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    show |(A.word.mean q (localCoord A.embed z) - chi q * A.arg z) -
      (B.word.mean q (localCoord B.embed z) - chi q * B.arg z)| ≤ _
    have e1 := abs_sub (A.word.mean q (localCoord A.embed z) - chi q * A.arg z)
      (B.word.mean q (localCoord B.embed z) - chi q * B.arg z)
    have e2 := abs_sub (A.word.mean q (localCoord A.embed z)) (chi q * A.arg z)
    have e3 := abs_sub (B.word.mean q (localCoord B.embed z)) (chi q * B.arg z)
    linarith
  · -- the limit at an ordinary point
    intro s hs hsF
    have hsA : A.wall s ∉ A.word.marks := fun h => hsF ⟨hs, h⟩
    obtain ⟨hmk, ⟨l, hlA, hlB⟩, hht⟩ := hAB s (hIoo s hs)
    have hsB : B.wall s ∉ B.word.marks := fun h => hsA (hmk.2 h)
    have hflat : s ∈ N.outer.flat := Ioo_subset_Icc_self (hIoo s hs)
    have hle : 𝓝[H] (s : ℂ) ≤ 𝓝[points N.outer.inside] (s : ℂ) :=
      nhdsWithin_le_of_mem (hnhd s hs)
    have hchart : ∀ {C : Launch} (hC : C.valid N) {δ : ℝ}, ρ ≤ δ →
        ContinuousOn (localCoord C.embed) (ball (x : ℂ) δ ∩ {z | 0 ≤ z.im}) →
        Tendsto (localCoord C.embed) (𝓝[H] (s : ℂ)) (𝓝[H] (C.wall s : ℂ)) := by
      intro C hC δ hρδ hc
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [← localCoord_real hC hflat]
        have hsm : (s : ℂ) ∈ ball (x : ℂ) δ ∩ {z | 0 ≤ z.im} :=
          ⟨ball_subset_ball hρδ (hball s hs), by simp⟩
        refine (hc _ hsm).tendsto.mono_left (nhdsWithin_le_of_mem ?_)
        rw [mem_nhdsWithin]
        refine ⟨ball (x : ℂ) ρ, isOpen_ball, hball s hs, fun z hz => ⟨?_, ?_⟩⟩
        · exact ball_subset_ball hρδ hz.1
        · exact le_of_lt (show (0 : ℝ) < z.im from hz.2)
      · filter_upwards [hnhd s hs] with z hz
        exact (embed_pt hC hz).2
    have hmA : Tendsto (fun z => A.word.mean q (localCoord A.embed z)) (𝓝[H] (s : ℂ))
        (𝓝 (A.word.heights q (A.wall s))) :=
      ((mean_ext A.word q).2.2 _ hsA).comp (hchart hA hρA hcA)
    have hmB : Tendsto (fun z => B.word.mean q (localCoord B.embed z)) (𝓝[H] (s : ℂ))
        (𝓝 (B.word.heights q (B.wall s))) :=
      ((mean_ext B.word q).2.2 _ hsB).comp (hchart hB hρB hcB)
    have hT := (hmA.sub ((hlA.mono_left hle).const_mul (chi q))).sub
      (hmB.sub ((hlB.mono_left hle).const_mul (chi q)))
    rw [hht hsA, sub_self] at hT
    exact hT

/-- **Node 4.1 from its two remaining parts**: the common graph (b2) and statement V1 for the
conditional domain of a fitting corridor. -/
theorem n4_1_of_two {q : ℝ} (hq : 0 < q) (hG : GraphShare q)
    (hBV : ∀ (C : Corridor) (V : Window), C.fits V → ∀ (hd : DifferentiableOn ℂ C.f (points C.outer))
      (hi : InjOn C.f (points C.outer)), BV V (imgWin C.outer C.f hd hi) C.f C.obs) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m) :=
  n4_1_of_parts hq (meanMatch q) hG hBV

end IGBlueprint.Lib.N4_1
