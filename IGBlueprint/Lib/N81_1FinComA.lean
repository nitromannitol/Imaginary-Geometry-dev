import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N20_0EntranceLaw
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.N74_1Access
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N29_1Y
import IGBlueprint.Lib.N29_1Z
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_2B
import IGBlueprint.Lib.N27_3_Flat
import IGBlueprint.Lib.N29_5FinOrd
import IGBlueprint.Lib.N34_3_StripChart
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N6_3CondPos
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N27_5BankOpen

/-!
# Node 81.1: the first arrival of the lower of two ordered lines

Taken over from `81.1/P15_firstEndCommon.lean` of the other group (lines 111 to 537), text and names unchanged.
-/

section
attribute [-instance] IGBlueprint.curveTopology

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1

/-- A proper line has a straightening chart at each of its points. -/
theorem exists_chart {g : ℝ → ℂ} (hg : ProperLine g) (s : ℝ) : ∃ φ, StraightChart g s φ := by
  let a : Passage := ⟨univ, g, logSecants univ g, 0⟩
  have hl : (a.project 0).localArc s := project_localArc_of_logSecants (a := a) rfl hg rfl 0 s
  obtain ⟨f, hf⟩ := N27_3.exists_straight hl
  exact ⟨_, projectStraightChart (a := a) (z := 0) hf⟩

/-- A point with no point of the line above it on the same vertical lies on the upper side. -/
theorem mem_upSet_of_top {g : ℝ → ℂ} (hg : ProperLine g) {z : ℂ}
    (h : ∀ t, (g t).re = z.re → (g t).im < z.im) : z ∈ upSet g := by
  refine hg.mem_upSet_of_ray fun u hu ⟨t, ht⟩ => ?_
  have h1 := h t (by rw [ht]; simp)
  rw [ht] at h1
  simp at h1
  linarith

/-- The highest point of a proper line on a vertical far to the left of a half line of parameters. -/
theorem exists_top {g : ℝ → ℂ} (hg : ProperLine g) {X T : ℝ} (hX : ∀ t, T ≤ t → X < (g t).re) :
    ∃ s < T, (g s).re = X ∧ ∀ t, (g t).re = X → (g t).im ≤ (g s).im := by
  have hne : ∃ t, (g t).re = X := by
    have h1 : ∀ᶠ t in atBot, (g t).re ≤ X := hg.lo.eventually_le_atBot X
    obtain ⟨t, ht, htT⟩ := (h1.and (eventually_le_atBot T)).exists
    have hc : Continuous fun t => (g t).re := Complex.continuous_re.comp hg.cont
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc htT hc.continuousOn ⟨ht, (hX T le_rfl).le⟩
    exact ⟨u, hu⟩
  have hK : IsCompact {t | (g t).re = X} := by
    have h := hg.isCompact_pre X X
    simpa only [Icc_self, mem_singleton_iff] using h
  obtain ⟨s, hs, hmax⟩ := hK.exists_isMaxOn hne (Complex.continuous_im.comp hg.cont).continuousOn
  refine ⟨s, ?_, hs, fun t ht => hmax ht⟩
  by_contra h
  exact (hX s (not_lt.1 h)).ne' hs

/-- The real part of a proper line is bounded below on every half line `[T, ∞)`. -/
theorem exists_re_lower {g : ℝ → ℂ} (hg : ProperLine g) (T : ℝ) :
    ∃ m : ℝ, ∀ t, T ≤ t → m < (g t).re := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hg.hi.eventually_ge_atTop 0)
  have hc : Continuous fun t => (g t).re := Complex.continuous_re.comp hg.cont
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := T) (b := max T S)).bddBelow_image hc.continuousOn
  refine ⟨min m 0 - 1, fun t ht => ?_⟩
  rcases le_total t (max T S) with h | h
  · have := hm (mem_image_of_mem _ (show t ∈ Icc T (max T S) from ⟨ht, h⟩))
    have := min_le_left m 0
    linarith
  · have h0 : 0 ≤ (g t).re := hS t ((le_max_right _ _).trans h)
    have := min_le_right m 0
    linarith

/-- Two proper lines which agree up to `T` have, near each earlier point, the same two sides. -/
theorem eventually_side_eq {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {T : ℝ}
    (h : EqOn f g (Iic T)) {x : ℝ} (hx : x < T) :
    ∀ᶠ z in 𝓝 (f x), (z ∈ upSet f ↔ z ∈ upSet g) ∧ (z ∈ downSet f ↔ z ∈ downSet g) := by
  set P : ℝ → Prop := fun s => ∀ᶠ z in 𝓝 (f s),
    (z ∈ upSet f ↔ z ∈ upSet g) ∧ (z ∈ downSet f ↔ z ∈ downSet g) with hP
  set Q : ℝ → Prop := fun s => ∀ᶠ z in 𝓝 (f s),
    (z ∈ upSet f ↔ z ∈ downSet g) ∧ (z ∈ downSet f ↔ z ∈ upSet g) with hQ
  obtain ⟨-, -, hdf, -⟩ := hf.sides
  obtain ⟨hgU, hgD, hdg, hgcov, -⟩ := hg.sides
  have hPo : IsOpen ({s | P s} ∩ Iio T) :=
    (isOpen_setOfPred_eventually_nhds.preimage hf.cont).inter isOpen_Iio
  have hQo : IsOpen ({s | Q s} ∩ Iio T) :=
    (isOpen_setOfPred_eventually_nhds.preimage hf.cont).inter isOpen_Iio
  have hdisj : Disjoint ({s | P s} ∩ Iio T) ({s | Q s} ∩ Iio T) := by
    rw [Set.disjoint_left]
    rintro s ⟨h1, -⟩ ⟨h2, -⟩
    have hcl : f s ∈ closure (upSet f) := (hf.subset_closure_sides ⟨s, rfl⟩).1
    obtain ⟨z, hz, hzP, hzQ⟩ :=
      ((mem_closure_iff_frequently.1 hcl).and_eventually (h1.and h2)).exists
    exact Set.disjoint_left.1 hdg (hzP.1.1 hz) (hzQ.1.1 hz)
  have hcover : Iio T ⊆ ({s | P s} ∩ Iio T) ∪ ({s | Q s} ∩ Iio T) := by
    intro s (hs : s < T)
    suffices P s ∨ Q s by
      rcases this with h | h
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr ⟨h, hs⟩
    have hfg : f s = g s := h (show s ≤ T from hs.le)
    -- a neighbourhood which meets the two lines only before `T`
    obtain ⟨O, hOo, hsO, hOf, hOg⟩ : ∃ O : Set ℂ, IsOpen O ∧ f s ∈ O ∧
        (∀ t, f t ∈ O → t < T) ∧ (∀ t, g t ∈ O → t < T) := by
      set a := (f s).re - 1
      set b := (f s).re + 1
      have hK : ∀ k : ℝ → ℂ, ProperLine k → IsClosed (k '' ({t | (k t).re ∈ Icc a b} ∩ Ici T)) :=
        fun k hk => (((hk.isCompact_pre a b).inter_right isClosed_Ici).image hk.cont).isClosed
      refine ⟨Complex.re ⁻¹' Ioo a b ∩ (f '' ({t | (f t).re ∈ Icc a b} ∩ Ici T))ᶜ ∩
        (g '' ({t | (g t).re ∈ Icc a b} ∩ Ici T))ᶜ, ?_, ?_, ?_, ?_⟩
      · exact ((isOpen_Ioo.preimage Complex.continuous_re).inter (hK f hf).isOpen_compl).inter
          (hK g hg).isOpen_compl
      · refine ⟨⟨⟨by simp [a], by simp [b]⟩, ?_⟩, ?_⟩
        · rintro ⟨t, ⟨-, ht⟩, he⟩
          exact absurd (hf.inj he ▸ ht : T ≤ s) (not_le.2 hs)
        · rintro ⟨t, ⟨-, ht⟩, he⟩
          rw [hfg] at he
          exact absurd (hg.inj he ▸ ht : T ≤ s) (not_le.2 hs)
      · rintro t ⟨⟨h1, h2⟩, -⟩
        by_contra hc
        exact h2 ⟨t, ⟨Ioo_subset_Icc_self h1, not_lt.1 hc⟩, rfl⟩
      · rintro t ⟨⟨h1, -⟩, h2⟩
        by_contra hc
        exact h2 ⟨t, ⟨Ioo_subset_Icc_self h1, not_lt.1 hc⟩, rfl⟩
    have hrange : ∀ z ∈ O, (z ∈ range f ↔ z ∈ range g) := by
      intro z hz
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, (h (show t ≤ T from (hOf t hz).le)).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, h (show t ≤ T from (hOg t hz).le)⟩
    obtain ⟨φ, hφ⟩ := exists_chart hf s
    obtain ⟨W, hW, Sp, Sm, hS, hsides⟩ := two_sided hf hφ
    obtain ⟨V, hVo, hxV, hφc, hφi, hφo, hφ0, -⟩ := hφ
    set U := V ∩ O ∩ interior W with hU
    have hUo : IsOpen U := (hVo.inter hOo).inter isOpen_interior
    have hxU : f s ∈ U := ⟨⟨hxV, hsO⟩, mem_interior_iff_mem_nhds.2 hW⟩
    have hUV : U ⊆ V := fun z hz => hz.1.1
    have h0 : (0 : ℂ) ∈ φ '' U := ⟨f s, hxU, hφ0⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hφo U hUV hUo) 0 h0
    set r : U → ℂ := fun u => φ u with hr
    have hri : Function.Injective r := fun u v huv =>
      Subtype.ext (hφi (hUV u.2) (hUV v.2) huv)
    have hro : IsOpenMap r := by
      intro A hA
      have e : r '' A = φ '' (Subtype.val '' A) := by rw [image_image]
      rw [e]
      exact hφo _ (fun z ⟨u, _, hu⟩ => hu ▸ hUV u.2) (hUo.isOpenMap_subtype_val A hA)
    have hrr : ∀ B : Set ℂ, B ⊆ ball 0 ε → B ⊆ range r := by
      intro B hB w hw
      obtain ⟨u, hu, he⟩ := hball (hB hw)
      exact ⟨⟨u, hu⟩, he⟩
    have hpre : ∀ B : Set ℂ, Convex ℝ B → B ⊆ ball 0 ε →
        IsPreconnected (Subtype.val '' (r ⁻¹' B)) := fun B hB hsub =>
      (hB.isPreconnected.preimage_of_isOpenMap hri hro (hrr B hsub)).image _
        continuous_subtype_val.continuousOn
    set Bp := ball (0 : ℂ) ε ∩ {w | 0 < w.im} with hBp
    set Bm := ball (0 : ℂ) ε ∩ {w | w.im < 0} with hBm
    set Hp := Subtype.val '' (r ⁻¹' Bp) with hHp
    set Hm := Subtype.val '' (r ⁻¹' Bm) with hHm
    have hHpc : IsPreconnected Hp :=
      hpre _ ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)) inter_subset_left
    have hHmc : IsPreconnected Hm :=
      hpre _ ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)) inter_subset_left
    have hne : ∀ c : ℝ, |c| < ε → ∀ B : Set ℂ, (c : ℂ) * Complex.I ∈ B → B ⊆ ball 0 ε →
        (Subtype.val '' (r ⁻¹' B)).Nonempty := by
      intro c _ B hcB hsub
      obtain ⟨u, hu⟩ := hrr B hsub hcB
      exact ⟨u, u, show r u ∈ B by rw [hu]; exact hcB, rfl⟩
    have hHpne : Hp.Nonempty := by
      refine hne (ε/2) (by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε) Bp
        ⟨?_, ?_⟩ inter_subset_left
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε
      · simpa using half_pos hε
    have hHmne : Hm.Nonempty := by
      refine hne (-(ε/2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε) Bm
        ⟨?_, ?_⟩ inter_subset_left
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          norm_neg, Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε
      · simpa using half_pos hε
    have hmemp : ∀ z ∈ Hp, z ∈ Sp ∧ z ∈ O := by
      rintro z ⟨u, hu, rfl⟩
      exact ⟨(hsides u (interior_subset u.2.2)).1 hu.2, u.2.1.2⟩
    have hmemm : ∀ z ∈ Hm, z ∈ Sm ∧ z ∈ O := by
      rintro z ⟨u, hu, rfl⟩
      exact ⟨(hsides u (interior_subset u.2.2)).2.1 hu.2, u.2.1.2⟩
    obtain ⟨hSpo, hSmo, hSd, hScov⟩ := hS.props hf
    have hSpf : ∀ z, z ∈ Sp → z ∉ range f := fun z hz => by
      have : z ∈ Sp ∪ Sm := Or.inl hz
      rwa [hScov] at this
    have hSmf : ∀ z, z ∈ Sm → z ∉ range f := fun z hz => by
      have : z ∈ Sp ∪ Sm := Or.inr hz
      rwa [hScov] at this
    have hoff : ∀ H : Set ℂ, (∀ z ∈ H, z ∈ O ∧ z ∉ range f) → H ⊆ upSet g ∪ downSet g := by
      intro H hH z hz
      rw [hgcov]
      exact fun hzg => (hH z hz).2 ((hrange z (hH z hz).1).2 hzg)
    have hpone := hHpc.subset_or_subset hgU hgD hdg
      (hoff Hp fun z hz => ⟨(hmemp z hz).2, hSpf z (hmemp z hz).1⟩)
    have hmone := hHmc.subset_or_subset hgU hgD hdg
      (hoff Hm fun z hz => ⟨(hmemm z hz).2, hSmf z (hmemm z hz).1⟩)
    -- the neighbourhood of `f s` cut out by the chart
    set N := U ∩ φ ⁻¹' ball 0 ε with hNdef
    have hN : N ∈ 𝓝 (f s) := by
      refine inter_mem (hUo.mem_nhds hxU) ?_
      refine (hφc.continuousAt (hVo.mem_nhds hxV)).preimage_mem_nhds ?_
      rw [hφ0]
      exact ball_mem_nhds _ hε
    have hsplit : ∀ z ∈ N, z ∈ Hp ∨ z ∈ Hm ∨ (z ∈ range f ∧ z ∈ range g) := by
      rintro z ⟨hzU, hzb⟩
      rcases lt_trichotomy (φ z).im 0 with h1 | h1 | h1
      · exact Or.inr (Or.inl ⟨⟨z, hzU⟩, ⟨hzb, h1⟩, rfl⟩)
      · have hzf := (hsides z (interior_subset hzU.2)).2.2 h1
        exact Or.inr (Or.inr ⟨hzf, (hrange z hzU.1.2).1 hzf⟩)
      · exact Or.inl ⟨⟨z, hzU⟩, ⟨hzb, h1⟩, rfl⟩
    have hhit : ∀ A : Set ℂ, A ⊆ (range g)ᶜ → g s ∈ closure A →
        ∃ z ∈ A, z ∈ Hp ∨ z ∈ Hm := by
      intro A hA hcl
      rw [← hfg] at hcl
      obtain ⟨z, hzA, hzN⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually hN).exists
      rcases hsplit z hzN with h1 | h1 | h1
      · exact ⟨z, hzA, Or.inl h1⟩
      · exact ⟨z, hzA, Or.inr h1⟩
      · exact absurd h1.2 (hA hzA)
    have hclg := hg.subset_closure_sides ⟨s, rfl⟩
    have hup := hhit (upSet g) (fun z hz => by
      have : z ∈ upSet g ∪ downSet g := Or.inl hz
      rwa [hgcov] at this) hclg.1
    have hdn := hhit (downSet g) (fun z hz => by
      have : z ∈ upSet g ∪ downSet g := Or.inr hz
      rwa [hgcov] at this) hclg.2
    obtain ⟨Tp, Tm, hTS, hpT, hmT⟩ : ∃ Tp Tm, SidePair g Tp Tm ∧ Hp ⊆ Tp ∧ Hm ⊆ Tm := by
      rcases hpone with h1 | h1 <;> rcases hmone with h2 | h2
      · obtain ⟨z, hz, h3 | h3⟩ := hdn
        · exact absurd hz (Set.disjoint_left.1 hdg (h1 h3))
        · exact absurd hz (Set.disjoint_left.1 hdg (h2 h3))
      · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
      · obtain ⟨z, hz, h3 | h3⟩ := hup
        · exact absurd (h1 h3) (Set.disjoint_left.1 hdg hz)
        · exact absurd (h2 h3) (Set.disjoint_left.1 hdg hz)
    obtain ⟨-, -, hTd, hTcov⟩ := hTS.props hg
    have hkey : ∀ z ∈ N, (z ∈ Sp ↔ z ∈ Tp) ∧ (z ∈ Sm ↔ z ∈ Tm) := by
      intro z hz
      rcases hsplit z hz with h1 | h1 | h1
      · have a1 := (hmemp z h1).1
        have a2 := hpT h1
        exact ⟨iff_of_true a1 a2, iff_of_false (Set.disjoint_left.1 hSd a1)
          (Set.disjoint_left.1 hTd a2)⟩
      · have a1 := (hmemm z h1).1
        have a2 := hmT h1
        exact ⟨iff_of_false (fun c => Set.disjoint_left.1 hSd c a1)
          (fun c => Set.disjoint_left.1 hTd c a2), iff_of_true a1 a2⟩
      · have n1 : z ∉ Sp ∪ Sm := by rw [hScov]; exact fun c => c h1.1
        have n2 : z ∉ Tp ∪ Tm := by rw [hTcov]; exact fun c => c h1.2
        exact ⟨iff_of_false (fun c => n1 (Or.inl c)) (fun c => n2 (Or.inl c)),
          iff_of_false (fun c => n1 (Or.inr c)) (fun c => n2 (Or.inr c))⟩
    rcases hS with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hTS with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;>
      subst e1 e2 e3 e4
    · exact Or.inl (Filter.mem_of_superset hN hkey)
    · exact Or.inr (Filter.mem_of_superset hN hkey)
    · exact Or.inr (Filter.mem_of_superset hN fun z hz => ⟨(hkey z hz).2, (hkey z hz).1⟩)
    · exact Or.inl (Filter.mem_of_superset hN fun z hz => ⟨(hkey z hz).2, (hkey z hz).1⟩)
  -- far to the left the upper sides agree
  have hone : (Iio T ∩ ({s | P s} ∩ Iio T)).Nonempty := by
    obtain ⟨m1, h1⟩ := exists_re_lower hf T
    obtain ⟨m2, h2⟩ := exists_re_lower hg T
    obtain ⟨s, hs, hsX, htop⟩ := exists_top hf (X := min m1 m2) (T := T)
      fun t ht => (min_le_left _ _).trans_lt (h1 t ht)
    rcases hcover hs with hPs | hQs
    · exact ⟨s, hs, hPs⟩
    · exfalso
      have hup : ∀ u : ℝ, 0 < u → f s + u * Complex.I ∈ upSet f ∧ f s + u * Complex.I ∈ upSet g := by
        intro u hu
        have hre : (f s + u * Complex.I).re = min m1 m2 := by simp [hsX]
        have him : (f s + u * Complex.I).im = (f s).im + u := by simp
        constructor
        · refine mem_upSet_of_top hf fun t ht => ?_
          rw [hre] at ht
          rw [him]
          linarith [htop t ht]
        · refine mem_upSet_of_top hg fun t ht => ?_
          rw [hre] at ht
          rw [him]
          have htT : t < T := by
            by_contra hc
            exact ((min_le_right _ _).trans_lt (h2 t (not_lt.1 hc))).ne' ht
          rw [← h (show t ≤ T from htT.le)] at ht ⊢
          linarith [htop t ht]
      have hc : Tendsto (fun u : ℝ => f s + u * Complex.I) (𝓝[>] 0) (𝓝 (f s)) := by
        have h0 : Continuous fun u : ℝ => f s + (u : ℂ) * Complex.I := by fun_prop
        have := h0.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      obtain ⟨u, hu, hu0⟩ := ((hc.eventually hQs.1).and self_mem_nhdsWithin).exists
      exact Set.disjoint_left.1 hdg (hup u hu0).2 (hu.1.1 (hup u hu0).1)
  have hall := isPreconnected_Iio.subset_left_of_subset_union hPo hQo hdisj hcover hone
  exact (hall hx).1

/-- Of two ordered proper lines, the upper one is higher when they first reach a vertical. -/
theorem first_arrival {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hab : Above f g)
    {L tf tg : ℝ} (htf : (f tf).re = L) (hfm : ∀ t < tf, (f t).re < L)
    (htg : (g tg).re = L) (hgm : ∀ t < tg, (g t).re < L) : (f tf).im ≤ (g tg).im := by
  by_contra hlt
  rw [not_le] at hlt
  -- the line `f` up to its arrival, then horizontally to the right
  set Γ : ℝ → ℂ := fun t => if t ≤ tf then f t else f tf + ((t - tf : ℝ) : ℂ) with hΓ
  have hΓle : ∀ t ≤ tf, Γ t = f t := fun t ht => ite_eq_left ht
  have hΓgt : ∀ t, tf < t → Γ t = f tf + ((t - tf : ℝ) : ℂ) := fun t ht => ite_eq_right (not_le.2 ht)
  have hΓre : ∀ t, tf < t → (Γ t).re = L + (t - tf) := fun t ht => by
    rw [hΓgt t ht]; simp [htf]
  have hfle : ∀ t ≤ tf, (f t).re ≤ L := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact (hfm t h).le
    · exact (h ▸ htf : (f t).re = L).le
  have hgle : ∀ t ≤ tg, (g t).re ≤ L := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact (hgm t h).le
    · exact (h ▸ htg : (g t).re = L).le
  have hΓp : ProperLine Γ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine Continuous.if_le hf.cont (by fun_prop) continuous_id continuous_const ?_
      intro t ht
      subst ht
      simp
    · intro s t h
      rcases le_or_gt s tf with hs | hs <;> rcases le_or_gt t tf with ht | ht
      · rw [hΓle s hs, hΓle t ht] at h
        exact hf.inj h
      · have := congrArg Complex.re h
        rw [hΓre t ht, hΓle s hs] at this
        linarith [hfle s hs]
      · have := congrArg Complex.re h
        rw [hΓre s hs, hΓle t ht] at this
        linarith [hfle t ht]
      · have := congrArg Complex.re h
        rw [hΓre s hs, hΓre t ht] at this
        linarith
    · refine hf.lo.congr' ?_
      filter_upwards [eventually_le_atBot tf] with t ht
      simp only [Function.comp_apply, hΓle t ht]
    · have h1 : Tendsto (fun t : ℝ => L - tf + t) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_id
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop tf] with t ht
      simp only [Function.comp_apply, hΓre t ht]
      ring
  obtain ⟨hΓU, hΓD, hΓd, hΓcov, -⟩ := hΓp.sides
  obtain ⟨hfU, hfD, hfd, -, -⟩ := hf.sides
  obtain ⟨hgU, hgD, hgd, -, -⟩ := hg.sides
  have hstart : g tg ∈ downSet Γ := by
    refine hΓp.mem_downSet_of_ray fun u hu ⟨t, ht⟩ => ?_
    have hre := congrArg Complex.re ht
    have him := congrArg Complex.im ht
    simp [htg] at hre
    rcases le_or_gt t tf with h | h
    · rw [hΓle t h] at hre him
      rcases h.lt_or_eq with h' | h'
      · exact absurd hre (hfm t h').ne
      · subst h'
        simp at him
        linarith
    · rw [hΓre t h] at hre
      linarith
  have hsub : Iic tg ⊆ g ⁻¹' downSet Γ := by
    refine isPreconnected_Iic.subset_of_closure_inter_subset (hΓD.preimage hg.cont)
      ⟨tg, show tg ∈ Iic tg from self_mem_Iic, hstart⟩ ?_
    rintro x ⟨hxcl, (hx : x ≤ tg)⟩
    have hgx : g x ∈ closure (downSet Γ) :=
      (hg.cont.closure_preimage_subset _) hxcl
    have hnu : g x ∉ upSet Γ := fun h => by
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hgx _ hΓU h
      exact Set.disjoint_left.1 hΓd hz hz'
    by_contra hnd
    have hr : g x ∈ range Γ := by
      by_contra h
      have : g x ∈ upSet Γ ∪ downSet Γ := by rw [hΓcov]; exact h
      exact this.elim hnu hnd
    obtain ⟨y, hy⟩ := hr
    have hytf : y ≤ tf := by
      by_contra h
      rw [not_le] at h
      have := hΓre y h
      rw [hy] at this
      linarith [hgle x hx]
    rw [hΓle y hytf] at hy
    rcases hytf.lt_or_eq with h | h
    · have hagree : EqOn f Γ (Iic tf) := fun t ht => (hΓle t ht).symm
      have hev := eventually_side_eq hf hΓp hagree h
      rw [hy] at hev
      have hpre : ∀ᶠ x' in 𝓝 x, (g x' ∈ upSet f ↔ g x' ∈ upSet Γ) ∧
          (g x' ∈ downSet f ↔ g x' ∈ downSet Γ) := hg.cont.continuousAt.eventually hev
      obtain ⟨x', hx', he⟩ := ((mem_closure_iff_frequently.1 hxcl).and_eventually hpre).exists
      have h1 : g x' ∈ downSet f := he.2.2 hx'
      have h2 : g x' ∈ closure (upSet f) := hab ⟨x', rfl⟩
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 h2 _ hfD h1
      exact Set.disjoint_left.1 hfd hz' hz
    · subst h
      have hre : (g x).re = L := by rw [← hy]; exact htf
      have hxtg : x = tg := le_antisymm hx (not_lt.1 fun c => (hgm x c).ne hre)
      have := congrArg (fun z => z.im) (show g tg = f y by rw [← hxtg]; exact hy.symm)
      linarith
  -- far to the left
  obtain ⟨m1, h1⟩ := exists_re_lower hf tf
  obtain ⟨m2, h2⟩ := exists_re_lower hg tg
  set X := min m1 m2 with hXdef
  have hX1 : ∀ t, tf ≤ t → X < (f t).re := fun t ht => (min_le_left _ _).trans_lt (h1 t ht)
  have hX2 : ∀ t, tg ≤ t → X < (g t).re := fun t ht => (min_le_right _ _).trans_lt (h2 t ht)
  have hXL : X < L := htg ▸ hX2 tg le_rfl
  obtain ⟨sq, hsq, hqre, hqtop⟩ := exists_top hg hX2
  obtain ⟨sp, hsp, hpre, hptop⟩ := exists_top hf hX1
  have hpq : (f sp).im ≤ (g sq).im := by
    by_contra h
    rw [not_le] at h
    have hpU : f sp ∈ upSet g := by
      refine mem_upSet_of_top hg fun t ht => ?_
      rw [hpre] at ht
      exact (hqtop t ht).trans_lt h
    have hpD : f sp ∈ closure (downSet g) := Above.dual hf hg hab ⟨sp, rfl⟩
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hpD _ hgU hpU
    exact Set.disjoint_left.1 hgd hz hz'
  have hqD : g sq ∈ downSet Γ := hsub (show sq ≤ tg from hsq.le)
  rcases hpq.lt_or_eq with h | h
  · have hqU : g sq ∈ upSet Γ := by
      refine mem_upSet_of_top hΓp fun t ht => ?_
      rw [hqre] at ht
      rcases le_or_gt t tf with h' | h'
      · rw [hΓle t h'] at ht ⊢
        exact (hptop t ht).trans_lt h
      · rw [hΓre t h'] at ht
        linarith
    exact Set.disjoint_left.1 hΓd hqU hqD
  · have e : f sp = g sq := Complex.ext (by rw [hpre, hqre]) h
    have : g sq ∈ upSet Γ ∪ downSet Γ := Or.inr hqD
    rw [hΓcov] at this
    exact this ⟨sp, by rw [hΓle sp hsp.le, e]⟩

end IGBlueprint.Piece
end
