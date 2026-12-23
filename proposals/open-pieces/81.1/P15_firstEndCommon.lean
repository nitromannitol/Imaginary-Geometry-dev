import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.S81Ends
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
# Root of `Two common winding statistics` (node 81.1)

The node is proved from the pieces `ResamplingReversal`, `FirstEndExists`, `FirstEndCommon`,
`EndReversal`, `WindingMeasurable`, `Resample`, `CanonicalFirstEnd`.

The second statistic is the first statistic of the inverted reversed pair, so only first ends are
asked for.  Measurability of the statistic and the preservation of the two conditional laws under
disintegration are proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root811

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology


/-! ### Node text, word for word -/

def T81_1 : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
    OrderedResampling p P →
    (∀ᵐ x ∂P, let j := windingStats p x.1
      x.1.windingEnds p j.1 j.2 ∧ x.2.windingEnds p j.1 j.2 ∧ windingStats p x.2 = j) ∧
    Recovers P Prod.fst (fun x => windingStats p x.1) ∧
    Recovers P Prod.snd (fun x => windingStats p x.1) ∧
    Conditional P (windingStats p ∘ Prod.fst) id (fun _ J => OrderedResampling p J) ∧
    (∀ β, ∀ᵐ x ∂canonicalPair p β, (windingStats p x.1).1 = β) ∧
    OrderedResampling p.swap (P.map directedReverse)

example : T81_1 := n81_1

/-! ### Pieces -/

/-- The statistic of the end at the start of the curve. -/
def firstEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c)

/-- The statistic of the end at infinity. -/
def lastEnd (p : PairParameters) (A : Curve) (c : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, A.argLift θ ∧
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.lastRadius r)/Real.log r) atTop (𝓝 c)

/-- Inversion with reversal keeps the two resampling rules, with the sides exchanged. -/
def ResamplingReversal : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → OrderedResampling p.swap (P.map directedReverse)

def FirstEndExists : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ᵐ x ∂P, ∃ c : ℝ, firstEnd p x.1 c

/-- The two ordered lines have the same winding. -/
def FirstEndCommon : Prop := ∀ (p : PairParameters), p.good → ∀ (P : Measure DirectedPair),
  OrderedResampling p P → ∀ᵐ x ∂P, ∀ c : ℝ, firstEnd p x.1 c → firstEnd p x.2 c

end IGBlueprint.Root811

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

namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-! ### The winding between two times -/

/-- The sum of the principal angles of a polygon inscribed in the curve between two times. -/
noncomputable def wind (c : Curve) (s t : ℝ) : ℝ :=
  limUnder atTop fun n : ℕ => ∑ k ∈ Finset.range (n+1),
    Complex.arg (value (c.run (s + (k+1 : ℕ) * (t-s) / (n+1))) /
      value (c.run (s + (k : ℕ) * (t-s) / (n+1))))

theorem measurable_value' : Measurable value := by
  have : BorelSpace Sph := ⟨rfl⟩
  refine measurable_of_continuousOn_compl_singleton pole fun y hy => ?_
  refine ContinuousAt.continuousWithinAt ?_
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe z => exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem run_proj (c : Curve) (q : ℝ) : c.run q = c.rep (projIcc (0 : ℝ) 1 zero_le_one q) := by
  unfold Curve.run
  by_cases h : q ∈ unitInterval
  · rw [dite_eq_left h, projIcc_of_mem zero_le_one h]
  · rw [dite_eq_right h]
    split_ifs with h0
    · rw [projIcc_of_le_left zero_le_one h0.le]; rfl
    · have h1 : (1 : ℝ) ≤ q := by
        by_contra h1
        exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
      rw [projIcc_of_right_le zero_le_one h1]; rfl

theorem measurable_value_run {τ : Curve → ℝ} (hτ : Measurable τ) :
    Measurable fun c : Curve => value (c.run (τ c)) := by
  have : BorelSpace Sph := ⟨rfl⟩
  have h : Measurable fun c : Curve => (c.rep, projIcc (0 : ℝ) 1 zero_le_one (τ c)) :=
    CurveRepMeasurable.measurable_rep.prodMk (continuous_projIcc.measurable.comp hτ)
  have he : Measurable fun q : RawCurve × unitInterval => q.1 q.2 := continuous_eval.measurable
  have h2 := measurable_value'.comp (he.comp h)
  simpa only [Function.comp_def, ← run_proj] using h2

theorem measurable_wind {s t : Curve → ℝ} (hs : Measurable s) (ht : Measurable t) :
    Measurable fun c : Curve => wind c (s c) (t c) := by
  refine (StronglyMeasurable.limUnder fun n : ℕ => ?_).measurable
  refine (Finset.measurable_sum _ fun k _ => ?_).stronglyMeasurable
  refine Complex.measurable_arg.comp (Measurable.div ?_ ?_)
  · exact measurable_value_run (hs.add ((measurable_const.mul (ht.sub hs)).div_const _))
  · exact measurable_value_run (hs.add ((measurable_const.mul (ht.sub hs)).div_const _))

theorem wind_eq {c : Curve} {θ : ℝ → ℝ} (hθ : c.argLift θ) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : wind c s t = θ t - θ s := by
  have hsub : uIcc s t ⊆ Ioo (0 : ℝ) 1 := ordConnected_Ioo.uIcc_subset hs ht
  have hu := isCompact_uIcc.uniformContinuousOn_of_continuous (hθ.1.mono hsub)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  have hmem : ∀ n k : ℕ, k ≤ n+1 → s + (k : ℕ) * (t-s) / (n+1) ∈ uIcc s t := by
    intro n k hk
    have hn : (0 : ℝ) < n+1 := by positivity
    have h1 : (k : ℝ) / (n+1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hk)⟩
    have h2 := (convex_uIcc s t).add_smul_sub_mem (left_mem_uIcc) (right_mem_uIcc) h1
    rw [smul_eq_mul] at h2
    convert h2 using 2; ring
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have hsmall : ∀ᶠ n : ℕ in atTop, |t-s| / (n+1) < δ := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |t-s|
    rw [mul_zero] at h
    filter_upwards [h.eventually_lt_const hδ] with n hn
    rwa [mul_one_div] at hn
  filter_upwards [hsmall] with n hn
  set u : ℕ → ℝ := fun k => s + (k : ℕ) * (t-s) / (n+1) with hudef
  have hterm : ∀ k ∈ Finset.range (n+1),
      Complex.arg (value (c.run (u (k+1))) / value (c.run (u k))) = θ (u (k+1)) - θ (u k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h0 : u k ∈ uIcc s t := hmem n k (by omega)
    have h1 : u (k+1) ∈ uIcc s t := hmem n (k+1) (by omega)
    have hstep : dist (u (k+1)) (u k) < δ := by
      have e : u (k+1) - u k = (t-s) / (n+1) := by
        simp only [hudef]; push_cast; ring
      rw [Real.dist_eq, e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n+1)]
      exact hn
    have hsmallθ := hd _ h1 _ h0 hstep
    rw [Real.dist_eq, abs_lt] at hsmallθ
    have hval : ∀ v ∈ uIcc s t, value (c.run v) ≠ 0 ∧
        value (c.run v) = (‖value (c.run v)‖ : ℂ) * cis (θ v) := by
      intro v hv
      obtain ⟨hp, h0', hc⟩ := hθ.2 v (hsub hv)
      have hne : value (c.run v) ≠ 0 := by
        intro hz
        apply h0'
        revert hz hp
        induction c.run v using OnePoint.rec with
        | infty => exact fun hp _ => absurd rfl hp
        | coe z => exact fun _ (hz : z = 0) => by rw [hz]; rfl
      refine ⟨hne, ?_⟩
      rw [hc, mul_div_cancel₀]
      exact_mod_cast (norm_pos_iff.2 hne).ne'
    obtain ⟨n0, e0⟩ := hval _ h0
    obtain ⟨n1, e1⟩ := hval _ h1
    have hq : value (c.run (u (k+1))) / value (c.run (u k))
        = ((‖value (c.run (u (k+1)))‖ / ‖value (c.run (u k))‖ : ℝ) : ℂ) *
          (Complex.cos ((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) +
            Complex.sin ((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_mul_I]
      conv_lhs => rw [e1, e0]
      have e2 : Complex.exp (((θ (u (k+1)) - θ (u k) : ℝ) : ℂ) * Complex.I)
          = cis (θ (u (k+1))) / cis (θ (u k)) := by
        unfold cis
        rw [← Complex.exp_sub]; congr 1; push_cast; ring
      rw [e2, Complex.ofReal_div, div_mul_div_comm]
    rw [hq, Complex.arg_mul_cos_add_sin_mul_I
      (div_pos (norm_pos_iff.2 n1) (norm_pos_iff.2 n0)) ⟨hsmallθ.1, hsmallθ.2.le⟩]
  have h := Finset.sum_range_sub (fun k => θ (u k)) (n+1)
  rw [← Finset.sum_congr rfl hterm] at h
  have e0 : u 0 = s := by simp [hudef]
  have e1 : u (n+1) = t := by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [hudef]; push_cast; field_simp; ring
  rw [e0, e1] at h
  exact h.symm

/-- A proper curve has a continuous argument between its ends. -/
theorem exists_argLift {A : Curve} (hA : A ∈ properCurves) : ∃ θ : ℝ → ℝ, A.argLift θ := by
  have hav : ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ≠ pole ∧ A.run t ≠ pt 0 := by
    intro t ht
    have h : A.run t ∈ A.openTrace := ⟨t, ht, rfl⟩
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact hA.2.2.le_bot ⟨h, by rw [h0]; exact Or.inr rfl⟩
    · exact hA.2.2.le_bot ⟨h, by rw [h0]; exact Or.inl rfl⟩
  have hpt : ∀ q : Sph, q ≠ pole → q ≠ pt 0 → pt (value q) = q ∧ value q ≠ 0 := by
    intro q
    induction q using OnePoint.rec with
    | infty => exact fun h _ => absurd rfl h
    | coe z =>
      intro _ h0
      refine ⟨rfl, fun hz => h0 ?_⟩
      have : z = 0 := hz
      rw [this]; rfl
  have : ContractibleSpace (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.2 one_pos)
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := (convex_Ioo (0 : ℝ) 1).locallyPathConnectedSpace
  set f : Ioo (0 : ℝ) 1 → ℂ := fun t => value (A.run t) with hf
  have hfc : Continuous f := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.2 ?_
    have h : (fun t : Ioo (0 : ℝ) 1 => A.run t) = ((↑) : ℂ → Sph) ∘ f := by
      funext t
      exact ((hpt _ (hav t t.2).1 (hav t t.2).2).1).symm
    rw [← h]
    exact (N17_2Window.continuous_run A).comp continuous_subtype_val
  have hf0 : ∀ t, f t ≠ 0 := fun t => (hpt _ (hav t t.2).1 (hav t t.2).2).2
  obtain ⟨l, hl, hexp⟩ := N27_5.exists_continuous_log f hfc hf0
  refine ⟨fun t => if h : t ∈ Ioo (0 : ℝ) 1 then (l ⟨t, h⟩).im else 0, ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (Complex.continuous_im.comp hl).congr fun t => ?_
    change (l t).im = if h : (t : ℝ) ∈ Ioo (0 : ℝ) 1 then (l ⟨t, h⟩).im else 0
    rw [dite_eq_left t.2]
  · refine ⟨(hav t ht).1, (hav t ht).2, ?_⟩
    have he : Complex.exp (l ⟨t, ht⟩) = value (A.run t) := hexp ⟨t, ht⟩
    simp only [dite_eq_left ht]
    rw [← he, Complex.norm_exp, cis, eq_div_iff (by
      exact_mod_cast (Real.exp_pos _).ne'), mul_comm, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]

/-! ### The first time at a radius -/

theorem mem_radiusSet {y : Sph} {r : ℝ} : y ∈ radiusSet r ↔ y ≠ pole ∧ ‖value y‖ = r := by
  induction y using OnePoint.rec with
  | infty =>
    constructor
    · rintro ⟨z, -, hz⟩
      exact absurd hz (OnePoint.coe_ne_infty z)
    · exact fun h => absurd rfl h.1
  | coe z =>
    constructor
    · rintro ⟨w, hw, he⟩
      obtain rfl : w = z := OnePoint.coe_injective he
      exact ⟨OnePoint.coe_ne_infty _, hw⟩
    · exact fun h => ⟨z, h.2, rfl⟩

theorem isClosed_radiusSet (r : ℝ) : IsClosed (radiusSet r : Set Sph) := by
  have h : IsCompact {z : ℂ | ‖z‖ = r} := by
    have e : {z : ℂ | ‖z‖ = r} = Metric.sphere 0 r := by ext z; simp
    rw [e]; exact isCompact_sphere _ _
  exact (h.image OnePoint.continuous_coe).isClosed

theorem measurable_radius (r : ℝ) : Measurable fun c : Curve => c.firstRadius r :=
  N2_9.measurable_firstTime (isClosed_radiusSet r)

/-- The times at which the curve has modulus `r`. -/
def radTimes (A : Curve) (r : ℝ) : Set ℝ := {t ∈ unitInterval | A.run t ∈ radiusSet r}

theorem compact_radTimes (A : Curve) (r : ℝ) : IsCompact (radTimes A r) := by
  have h : IsClosed (unitInterval ∩ A.run ⁻¹' radiusSet r) :=
    (N17_2Window.continuous_run A).continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_radiusSet r)
  exact isCompact_Icc.of_isClosed_subset h inter_subset_left

theorem firstRadius_eq {A : Curve} {r : ℝ} (h : (radTimes A r).Nonempty) :
    A.firstRadius r = sInf (radTimes A r) := by
  have hb : BddBelow (radTimes A r) := (compact_radTimes A r).bddBelow
  have h1 : sInf (radTimes A r) ≤ 1 := by
    obtain ⟨t, ht⟩ := h
    exact (csInf_le hb ht).trans ht.1.2
  show sInf (insert 1 (radTimes A r)) = _
  rw [csInf_insert hb h, inf_eq_right.2 h1]

theorem proper_run {A : Curve} (hA : A ∈ properCurves) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    A.run t ≠ pt 0 ∧ A.run t ≠ pole := by
  have h : A.run t ∈ A.openTrace := ⟨t, ht, rfl⟩
  have h2 := disjoint_left.1 hA.2.2 h
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at h2
  exact h2

/-- Before the time `b` at which a curve from the origin has modulus `r` it takes every smaller modulus. -/
theorem exists_modulus {A : Curve} (hA : A ∈ properCurves) {b r s : ℝ} (hb : b ∈ radTimes A r)
    (hb1 : b < 1) (hs : 0 < s) (hsr : s ≤ r) : ∃ t ∈ Icc 0 b, t ∈ radTimes A s := by
  have h0 : A.run 0 = pt 0 := hA.1
  have hfin : ∀ t ∈ Icc 0 b, A.run t ≠ pole := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, h0]; exact OnePoint.coe_ne_infty _
    · exact (proper_run hA ⟨h, ht.2.trans_lt hb1⟩).2
  have hcont : ContinuousOn (fun t => ‖value (A.run t)‖) (Icc 0 b) := by
    intro t ht
    have hv : ContinuousAt value (A.run t) := by
      have hne := hfin t ht
      revert hne
      induction A.run t using OnePoint.rec with
      | infty => exact fun h => absurd rfl h
      | coe z => exact fun _ => OnePoint.continuousAt_coe.2 continuousAt_id
    exact (hv.comp_continuousWithinAt (N17_2Window.continuous_run A).continuousWithinAt).norm
  have hz : ‖value (A.run 0)‖ = 0 := by rw [h0]; exact norm_zero
  have hbr : ‖value (A.run b)‖ = r := (mem_radiusSet.1 hb.2).2
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hb.1.1 hcont
    (show s ∈ Icc ‖value (A.run 0)‖ ‖value (A.run b)‖ from
      ⟨by rw [hz]; exact hs.le, by rw [hbr]; exact hsr⟩)
  exact ⟨t, ht, ⟨ht.1, ht.2.trans hb.1.2⟩, mem_radiusSet.2 ⟨hfin t ht, he⟩⟩

/-! ### A curve lifted by a proper line -/

/-- The curve of a proper logarithmic line, parametrised by the logit. -/
noncomputable def lineCurve (f : ℝ → ℂ) (t : ℝ) : Sph :=
  if t ≤ 0 then pt 0 else if 1 ≤ t then pole else pt (Complex.exp (f (lt t)))

theorem lineCurve_zero (f : ℝ → ℂ) : lineCurve f 0 = pt 0 := by simp [lineCurve]

theorem lineCurve_one (f : ℝ → ℂ) : lineCurve f 1 = pole := by
  rw [lineCurve, ite_eq_right (by norm_num), ite_eq_left le_rfl]

theorem lineCurve_mid (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    lineCurve f t = pt (Complex.exp (f (lt t))) := by
  rw [lineCurve, ite_eq_right (not_le.2 ht.1), ite_eq_right (not_le.2 ht.2)]

theorem continuousOn_lineCurve {f : ℝ → ℂ} (hf : ProperLine f) : ContinuousOn (lineCurve f) (Icc 0 1) := by
  intro t ht
  rcases Icc_cases ht with rfl | rfl | h
  · have h1 : Tendsto (lineCurve f) (𝓝[>] 0) (𝓝 (pt 0)) := by
      have h2 : Tendsto (fun t => Complex.exp (f (lt t))) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        simp only [Complex.norm_exp]
        exact Real.tendsto_exp_atBot.comp (hf.lo.comp tendsto_lt_zero)
      refine ((OnePoint.continuous_coe.tendsto _).comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      exact (lineCurve_mid f ht).symm
    have h2 : ContinuousWithinAt (lineCurve f) (insert 0 (Ioi 0)) 0 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, lineCurve_zero]; exact h1)
    exact h2.mono fun x hx => hx.1.eq_or_lt.imp Eq.symm id
  · have h1 : Tendsto (lineCurve f) (𝓝[<] 1) (𝓝 pole) := by
      have h2 : Tendsto (fun t => Complex.exp (f (lt t))) (𝓝[<] 1) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simp only [Complex.norm_exp]
        exact Real.tendsto_exp_atTop.comp (hf.hi.comp tendsto_lt_one)
      have h3 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
        have := OnePoint.tendsto_coe_infty (X := ℂ)
        rwa [coclosedCompact_eq_cocompact] at this
      refine (h3.comp h2).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      exact (lineCurve_mid f ht).symm
    have h2 : ContinuousWithinAt (lineCurve f) (insert 1 (Iio 1)) 1 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, lineCurve_one]; exact h1)
    exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id
  · have h1 : ContinuousAt (fun t => pt (Complex.exp (f (lt t)))) t :=
      (OnePoint.continuous_coe.comp (Complex.continuous_exp.comp hf.cont)).continuousAt.comp (f := lt)
        (continuousOn_lt.continuousAt (Ioo_mem_nhds h.1 h.2))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
    exact (lineCurve_mid f hs).symm

theorem proper_of_line {a : Passage} (ha : a.line) : ProperLine a.pos :=
  ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2⟩

theorem lift_eq {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.map expPacked = Curve.ofFun (lineCurve a.pos) := by
  have e1 : a.packedLine = Curve.ofFun fun t => pt (lineArc a.pos t) := by
    unfold Passage.packedLine
    congr 1
    funext t
    unfold lineArc
    split_ifs <;> rfl
  have e2 : (fun t => expPacked (pt (lineArc a.pos t))) = lineCurve a.pos := by
    funext t
    unfold lineArc lineCurve
    split_ifs
    · exact N34_3.expPacked_neg_one
    · exact N34_3.expPacked_one
    · exact N34_3.expPacked_packed_gap _
  have hF : ContinuousOn (fun t => pt (lineArc a.pos t)) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (lineArc_continuousOn ha)
  rw [e1, N62_7Fin.map_ofFun hF (by rw [e2]; exact continuousOn_lineCurve ha), e2]

/-- A lifted curve is proper. -/
theorem lifted_proper {a : Passage} {A : Curve} (ha : ProperLine a.pos)
    (hA : A = Curve.ofFun (lineCurve a.pos)) : A ∈ properCurves := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (continuousOn_lineCurve ha)
  subst hA
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : (Curve.ofFun (lineCurve a.pos)).run 0 = pt 0 := by
    have := hφ.run 0 h0
    rwa [hφ.toClk.zero, lineCurve_zero] at this
  have e1 : (Curve.ofFun (lineCurve a.pos)).run 1 = pole := by
    have := hφ.run 1 h1
    rwa [hφ.toClk.one, lineCurve_one] at this
  refine ⟨e0, e1, Set.disjoint_left.2 ?_⟩
  rintro y ⟨t, ht, rfl⟩ hy
  obtain ⟨u, hu, rfl⟩ := hφ.surj (Ioo_subset_Icc_self ht)
  have hu' : u ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hu.1.lt_of_ne fun h => ?_, hu.2.lt_of_ne fun h => ?_⟩
    · rw [← h, hφ.toClk.zero] at ht
      exact lt_irrefl _ ht.1
    · rw [h, hφ.toClk.one] at ht
      exact lt_irrefl _ ht.2
  rw [hφ.run u hu, lineCurve_mid _ hu'] at hy
  rcases hy with hy | hy
  · exact Complex.exp_ne_zero _ (OnePoint.coe_injective hy)
  · exact OnePoint.coe_ne_infty _ hy

/-- The argument of a lifted curve at its first time of modulus `r` is the height of the line when it
first reaches the vertical `log r`, up to a constant. -/
theorem lifted_arg {a : Passage} {A : Curve} (ha : ProperLine a.pos)
    (hA : A = Curve.ofFun (lineCurve a.pos)) {θ : ℝ → ℝ} (hθ : A.argLift θ) :
    ∃ c : ℝ, ∀ r : ℝ, 0 < r → ∀ T : ℝ, (a.pos T).re = Real.log r →
      (∀ x < T, (a.pos x).re < Real.log r) →
      A.firstRadius r ∈ Ioo (0 : ℝ) 1 ∧ θ (A.firstRadius r) = (a.pos T).im + c := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (continuousOn_lineCurve ha)
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, A.run (φ u) = lineCurve a.pos u := fun u hu => by
    rw [hA]
    exact hφ.run u hu
  -- the logistic clock
  set k : ℝ → ℝ := fun x => Real.exp x / (1 + Real.exp x) with hk
  have hkI : ∀ x, k x ∈ Ioo (0 : ℝ) 1 := fun x => by
    have := Real.exp_pos x
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hkl : ∀ x, lt (k x) = x := fun x => by
    have h := Real.exp_pos x
    have e : k x / (1 - k x) = Real.exp x := by
      simp only [hk]
      field_simp
      ring
    rw [N29_5Fin.lt, e, Real.log_exp]
  have hkc : Continuous k := by
    refine Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun x => ?_
    have := Real.exp_pos x
    positivity
  have hval : ∀ x, A.run (φ (k x)) = pt (Complex.exp (a.pos x)) := fun x => by
    rw [hrun _ (Ioo_subset_Icc_self (hkI x)), lineCurve_mid _ (hkI x), hkl]
  have hin : ∀ x, φ (k x) ∈ Ioo (0 : ℝ) 1 := fun x => by
    have hm := hφ.maps (Ioo_subset_Icc_self (hkI x))
    refine ⟨hm.1.lt_of_ne fun h => ?_, hm.2.lt_of_ne fun h => ?_⟩
    · have h0 := hrun 0 ⟨le_rfl, zero_le_one⟩
      rw [hφ.toClk.zero, lineCurve_zero, h, hval] at h0
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective h0)
    · have h1 := hrun 1 ⟨zero_le_one, le_rfl⟩
      rw [hφ.toClk.one, lineCurve_one, ← h, hval] at h1
      exact OnePoint.coe_ne_infty _ h1
  -- the difference of the two arguments is a constant
  set d : ℝ → ℝ := fun x => θ (φ (k x)) - (a.pos x).im with hd
  have hdc : Continuous d := by
    refine Continuous.sub ?_ (Complex.continuous_im.comp ha.cont)
    refine hθ.1.comp_continuous ?_ hin
    exact hφ.toClk.cont.comp_continuous hkc fun x => Ioo_subset_Icc_self (hkI x)
  have hcis : ∀ x, cis (d x) = 1 := fun x => by
    obtain ⟨-, -, h⟩ := hθ.2 _ (hin x)
    rw [hval] at h
    change cis (θ (φ (k x))) = Complex.exp (a.pos x) / (‖Complex.exp (a.pos x)‖ : ℂ) at h
    have e : Complex.exp (a.pos x) / (‖Complex.exp (a.pos x)‖ : ℂ) = cis ((a.pos x).im) := by
      rw [Complex.norm_exp, div_eq_iff (by exact_mod_cast (Real.exp_pos _).ne'), cis,
        Complex.ofReal_exp, ← Complex.exp_add, add_comm, Complex.re_add_im]
    rw [e] at h
    have e2 : cis (d x) = cis (θ (φ (k x))) / cis ((a.pos x).im) := by
      unfold cis
      rw [← Complex.exp_sub]; congr 1; simp only [hd]; push_cast; ring
    rw [e2, h, div_self]
    exact Complex.exp_ne_zero _
  have hconst : ∀ x y, d x = d y := by
    intro x y
    by_contra hne
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp ((d y : ℂ) * Complex.I) = Complex.exp ((d x : ℂ) * Complex.I) from
        (hcis y).trans (hcis x).symm)
    have hn' : d y = d x + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_mul, add_zero] at hn'
      exact hne hn'.symm
    have hπ := Real.pi_pos
    have hmid : ∃ w ∈ uIcc (d x) (d y), w = d x + π ∨ w = d x - π := by
      rcases lt_or_gt_of_ne hn0 with h | h
      · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        have hb : d y ≤ d x - π := by rw [hn']; nlinarith
        exact ⟨d x - π, mem_uIcc_of_ge hb (by linarith), Or.inr rfl⟩
      · have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
        have hb : d x + π ≤ d y := by rw [hn']; nlinarith
        exact ⟨d x + π, mem_uIcc_of_le (by linarith) hb, Or.inl rfl⟩
    obtain ⟨w, hw, hw'⟩ := hmid
    obtain ⟨z, -, hzw⟩ := intermediate_value_uIcc hdc.continuousOn hw
    have h2 := hcis z
    rw [hzw] at h2
    have h3 : cis w = -cis (d x) := by
      unfold cis
      rcases hw' with rfl | rfl
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      · push_cast
        rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    rw [h3, hcis x] at h2
    norm_num at h2
  refine ⟨d 0, fun r hr T hT hfirst => ?_⟩
  have hmemT : φ (k T) ∈ radTimes A r := by
    refine ⟨Ioo_subset_Icc_self (hin T), mem_radiusSet.2 ?_⟩
    rw [hval]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    change ‖Complex.exp (a.pos T)‖ = r
    rw [Complex.norm_exp, hT, Real.exp_log hr]
  have hFR : A.firstRadius r = φ (k T) := by
    rw [firstRadius_eq ⟨_, hmemT⟩]
    refine IsLeast.csInf_eq ⟨hmemT, fun s hs => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hφ.surj hs.1
    obtain ⟨hsp, hsn⟩ := mem_radiusSet.1 hs.2
    rw [hrun u hu] at hsp hsn
    have hu' : u ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hu.1.lt_of_ne fun h => ?_, hu.2.lt_of_ne fun h => ?_⟩
      · rw [← h, lineCurve_zero] at hsn
        have : ‖value (pt 0)‖ = 0 := norm_zero
        exact hr.ne (this.symm.trans hsn)
      · rw [h, lineCurve_one] at hsp
        exact hsp rfl
    rw [lineCurve_mid _ hu'] at hsn
    change ‖Complex.exp (a.pos (lt u))‖ = r at hsn
    rw [Complex.norm_exp] at hsn
    have hre : (a.pos (lt u)).re = Real.log r := by rw [← hsn, Real.log_exp]
    have hTu : T ≤ lt u := not_lt.1 fun h => (hfirst _ h).ne hre
    have hkT : k T ≤ u := by
      refine (lt_strictMono.le_iff_le (hkI T) hu').1 ?_
      rw [hkl]
      exact hTu
    exact hφ.mono (Ioo_subset_Icc_self (hkI T)) hu hkT
  rw [hFR]
  refine ⟨hin T, ?_⟩
  have := hconst T 0
  simp only [hd] at this ⊢
  linarith

/-- A proper line reaches each vertical for a first time. -/
theorem exists_first {f : ℝ → ℂ} (hf : ProperLine f) (L : ℝ) :
    ∃ T, (f T).re = L ∧ ∀ x < T, (f x).re < L := by
  have hc : Continuous fun t => (f t).re := Complex.continuous_re.comp hf.cont
  obtain ⟨t0, h0⟩ := (hf.lo.eventually_le_atBot L).exists
  obtain ⟨t1, h1, h01⟩ := ((hf.hi.eventually_ge_atTop L).and (eventually_ge_atTop t0)).exists
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc h01 hc.continuousOn ⟨h0, h1⟩
  have hK : IsCompact {t | (f t).re = L} := by
    have h := hf.isCompact_pre L L
    simpa only [Icc_self, mem_singleton_iff] using h
  obtain ⟨T, hT⟩ := hK.exists_isLeast ⟨u, hu⟩
  refine ⟨T, hT.1, fun x hx => ?_⟩
  by_contra h
  rw [not_lt] at h
  obtain ⟨t2, h2, h2x⟩ := ((hf.lo.eventually_le_atBot L).and (eventually_le_atBot x)).exists
  obtain ⟨w, hw, hwL⟩ := intermediate_value_Icc h2x hc.continuousOn ⟨h2, h⟩
  exact absurd (hT.2 hwL) (not_le.2 (hw.2.trans_lt hx))

end IGBlueprint.Piece

namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

/-! ### Every proper curve reaches every radius -/

theorem radTimes_nonempty {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    (radTimes A r).Nonempty := by
  by_contra h
  set U : Set Sph := ((↑) : ℂ → Sph) '' Metric.ball 0 r with hU
  set V : Set Sph := (((↑) : ℂ → Sph) '' Metric.closedBall 0 r)ᶜ with hV
  have hUo : IsOpen U := OnePoint.isOpenMap_coe _ isOpen_ball
  have hVo : IsOpen V :=
    ((isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hdisj : Disjoint U V := by
    refine Set.disjoint_left.2 ?_
    rintro y ⟨z, hz, rfl⟩ hy
    exact hy ⟨z, ball_subset_closedBall hz, rfl⟩
  have hcover : A.run '' Icc 0 1 ⊆ U ∪ V := by
    rintro y ⟨t, ht, rfl⟩
    by_contra hc
    rw [mem_union, not_or] at hc
    obtain ⟨z, hz, he⟩ := not_not.1 hc.2
    have hnr : ¬ ‖z‖ < r := fun h' => hc.1 ⟨z, by simpa using h', he⟩
    have hzr : ‖z‖ = r := le_antisymm (by simpa using hz) (not_lt.1 hnr)
    exact h ⟨t, ht, ⟨z, hzr, he⟩⟩
  have h0 : (A.run '' Icc 0 1 ∩ U).Nonempty := by
    refine ⟨A.run 0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩, ?_⟩
    have e : A.run 0 = pt 0 := hA.1
    rw [e]
    exact ⟨0, mem_ball_self hr, rfl⟩
  have hsub := (isPreconnected_Icc.image A.run
    (N17_2Window.continuous_run A).continuousOn).subset_left_of_subset_union hUo hVo hdisj hcover h0
  obtain ⟨z, -, hz⟩ := hsub (mem_image_of_mem A.run (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
    ⟨zero_le_one, le_rfl⟩))
  have e : A.run 1 = pole := hA.2.1
  rw [e] at hz
  exact OnePoint.coe_ne_infty _ hz

theorem radius_mem {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    A.firstRadius r ∈ radTimes A r ∧ A.firstRadius r ∈ Ioo (0 : ℝ) 1 := by
  have hne := radTimes_nonempty hA hr
  have hm : A.firstRadius r ∈ radTimes A r := by
    rw [firstRadius_eq hne]
    exact (compact_radTimes A r).sInf_mem hne
  refine ⟨hm, hm.1.1.lt_of_ne fun h => ?_, hm.1.2.lt_of_ne fun h => ?_⟩
  · have h2 := (mem_radiusSet.1 hm.2).2
    have e : A.run 0 = pt 0 := hA.1
    rw [← h, e] at h2
    have h3 : ‖value (pt 0)‖ = 0 := norm_zero
    exact hr.ne (h3.symm.trans h2)
  · have h2 := (mem_radiusSet.1 hm.2).1
    have e : A.run 1 = pole := hA.2.1
    rw [h, e] at h2
    exact h2 rfl

theorem radius_mono {A : Curve} (hA : A ∈ properCurves) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    A.firstRadius s ≤ A.firstRadius r := by
  have h := radius_mem hA (hs.trans_le hsr)
  obtain ⟨t, ht, htm⟩ := exists_modulus hA h.1 h.2.2 hs hsr
  rw [firstRadius_eq ⟨t, htm⟩]
  exact (csInf_le (compact_radTimes A s).bddBelow htm).trans ht.2

/-- The first time at a radius depends continuously on the radius from the left. -/
theorem tendsto_radius {A : Curve} (hA : A ∈ properCurves) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s => A.firstRadius s) (𝓝[<] r) (𝓝 (A.firstRadius r)) := by
  have hR := radius_mem hA hr
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [Ioo_mem_nhdsLT hr] with s hs
      exact ha0.trans (radius_mem hA hs.1).2.1
    have ha1 : a < 1 := ha.trans hR.2.2
    have hcont : ContinuousOn (fun t => ‖value (A.run t)‖) (Icc 0 a) := by
      intro t ht
      have hne : A.run t ≠ pole := by
        rcases ht.1.eq_or_lt with h | h
        · have e : A.run 0 = pt 0 := hA.1
          rw [← h, e]; exact OnePoint.coe_ne_infty _
        · exact (proper_run hA ⟨h, ht.2.trans_lt ha1⟩).2
      have hv : ContinuousAt value (A.run t) := by
        revert hne
        induction A.run t using OnePoint.rec with
        | infty => exact fun h => absurd rfl h
        | coe z => exact fun _ => OnePoint.continuousAt_coe.2 continuousAt_id
      exact (hv.comp_continuousWithinAt
        (N17_2Window.continuous_run A).continuousWithinAt).norm
    obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 ha0) hcont
    have hm : ‖value (A.run t0)‖ < r := by
      by_contra h
      rw [not_lt] at h
      have ht01 : t0 < 1 := ht0.2.trans_lt ha1
      have hsub : Icc 0 t0 ⊆ Icc 0 a := Icc_subset_Icc le_rfl ht0.2
      have hz : ‖value (A.run 0)‖ = 0 := by
        have e : A.run 0 = pt 0 := hA.1
        rw [e]; exact norm_zero
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc ht0.1 (hcont.mono hsub)
        (show r ∈ Icc ‖value (A.run 0)‖ ‖value (A.run t0)‖ from ⟨by rw [hz]; exact hr.le, h⟩)
      have htm : t ∈ radTimes A r := by
        refine ⟨⟨ht.1, (ht.2.trans ht01.le)⟩, mem_radiusSet.2 ⟨?_, he⟩⟩
        rcases ht.1.eq_or_lt with h' | h'
        · have e : A.run 0 = pt 0 := hA.1
          rw [← h', e]; exact OnePoint.coe_ne_infty _
        · exact (proper_run hA ⟨h', ht.2.trans_lt ht01⟩).2
      have h1 : A.firstRadius r ≤ t := by
        rw [firstRadius_eq ⟨t, htm⟩]
        exact csInf_le (compact_radTimes A r).bddBelow htm
      exact absurd (h1.trans (ht.2.trans ht0.2)) (not_le.2 ha)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hm hr)] with s hs
    have hs0 : 0 < s := (le_max_right _ _).trans_lt hs.1
    by_contra h
    rw [not_lt] at h
    have hRs := radius_mem hA hs0
    have h1 := hmax (show A.firstRadius s ∈ Icc (0 : ℝ) a from ⟨hRs.2.1.le, h⟩)
    have h2 := (mem_radiusSet.1 hRs.1.2).2
    exact absurd ((le_max_left _ _).trans_lt hs.1) (not_lt.2 (h2 ▸ h1))
  · filter_upwards [Ioo_mem_nhdsLT hr] with s hs
    exact (radius_mono hA hs.1 hs.2.le).trans_lt ha

/-! ### The two curves of an ordered pair -/

/-- Between rational radii the windings of the two curves differ by at most `7`. -/
def closeSet : Set DirectedPair :=
  {x | ∀ q r : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → (r : ℝ) ∈ Ioo (0 : ℝ) 1 →
    |wind x.2 (x.2.firstRadius q) (x.2.firstRadius r)
      - wind x.1 (x.1.firstRadius q) (x.1.firstRadius r)| ≤ 7}

theorem measurableSet_closeSet : MeasurableSet closeSet := by
  have e : closeSet = ⋂ q : ℚ, ⋂ r : ℚ, ⋂ _ : (q : ℝ) ∈ Ioo (0 : ℝ) 1,
      ⋂ _ : (r : ℝ) ∈ Ioo (0 : ℝ) 1, {x : DirectedPair |
        |wind x.2 (x.2.firstRadius q) (x.2.firstRadius r)
          - wind x.1 (x.1.firstRadius q) (x.1.firstRadius r)| ≤ 7} := by
    ext x; simp only [closeSet, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun r =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  have h : Measurable fun c : Curve => wind c (c.firstRadius q) (c.firstRadius r) :=
    measurable_wind (measurable_radius q) (measurable_radius r)
  exact measurableSet_le (continuous_abs.measurable.comp
    ((h.comp measurable_snd).sub (h.comp measurable_fst))) measurable_const

theorem translate_pos (a : Passage) (i : ℤ) (t : ℝ) :
    (a.translate i).pos t = a.pos t + fullTurn * i * Complex.I := rfl

theorem properLine_translate {a : Passage} (ha : ProperLine a.pos) (i : ℤ) :
    ProperLine (a.translate i).pos := by
  have hre : ∀ t, ((a.translate i).pos t).re = (a.pos t).re := fun t => by
    rw [translate_pos]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (a.translate i).pos = fun t => a.pos t + fullTurn * i * Complex.I :=
      funext (translate_pos a i)
    rw [e]; exact ha.cont.add continuous_const
  · intro s t h
    rw [translate_pos, translate_pos] at h
    exact ha.inj (add_right_cancel h)
  · exact ha.lo.congr fun t => (hre t).symm
  · exact ha.hi.congr fun t => (hre t).symm

theorem mem_closeSet {p q : Passage} {x : DirectedPair} (h : orderedLifts p q x) : x ∈ closeSet := by
  obtain ⟨⟨hpl, hpA⟩, ⟨hql, hqB⟩, hord⟩ := h
  have hp := proper_of_line hpl
  have hq := proper_of_line hql
  have eA : x.1 = Curve.ofFun (lineCurve p.pos) := by rw [← hpA]; exact lift_eq hp
  have eB : x.2 = Curve.ofFun (lineCurve q.pos) := by rw [← hqB]; exact lift_eq hq
  have e0 : ∀ a : Passage, (a.translate 0).pos = a.pos := fun a => funext fun t => by
    rw [translate_pos]; simp
  obtain ⟨hab, hbc, -⟩ := hord 0
  have h1 : Above p.pos q.pos := by
    have h := hab.2.2.2
    have e : (p.translate 0).above = upSet p.pos := by
      unfold Passage.above upSet
      rw [e0 p]
    rw [e, e0 q] at h
    exact h
  have h2 : Above q.pos (p.translate 1).pos := by
    have h := hbc.2.2.2
    have e : (q.translate 0).above = upSet q.pos := by
      unfold Passage.above upSet
      rw [e0 q]
    rw [e] at h
    exact h
  have hp1 := properLine_translate hp 1
  have hAp := lifted_proper hp eA
  have hBp := lifted_proper hq eB
  obtain ⟨θA, hθA⟩ := exists_argLift hAp
  obtain ⟨θB, hθB⟩ := exists_argLift hBp
  obtain ⟨cA, hA⟩ := lifted_arg hp eA hθA
  obtain ⟨cB, hB⟩ := lifted_arg hq eB hθB
  have key : ∀ r : ℝ, 0 < r → x.1.firstRadius r ∈ Ioo (0 : ℝ) 1 ∧
      x.2.firstRadius r ∈ Ioo (0 : ℝ) 1 ∧
      θB (x.2.firstRadius r) - θA (x.1.firstRadius r) ∈ Icc (cB - cA) (cB - cA + 2 * π) := by
    intro r hr
    obtain ⟨Ta, hTa, hfa⟩ := exists_first hp (Real.log r)
    obtain ⟨Tb, hTb, hfb⟩ := exists_first hq (Real.log r)
    have hAr := hA r hr Ta hTa hfa
    have hBr := hB r hr Tb hTb hfb
    have hre : ∀ t, ((p.translate 1).pos t).re = (p.pos t).re := fun t => by
      rw [translate_pos]; simp
    have i1 := first_arrival hp hq h1 hTa hfa hTb hfb
    have i2 := first_arrival hq hp1 h2 hTb hfb (tg := Ta) (by rw [hre]; exact hTa)
      (fun t ht => by rw [hre]; exact hfa t ht)
    have e : ((p.translate 1).pos Ta).im = (p.pos Ta).im + 2 * π := by
      rw [translate_pos]; simp [fullTurn]
    rw [e] at i2
    refine ⟨hAr.1, hBr.1, ?_, ?_⟩
    · rw [hAr.2, hBr.2]; linarith
    · rw [hAr.2, hBr.2]; linarith
  intro s r hs hr
  obtain ⟨sA, sB, ⟨s1, s2⟩⟩ := key s hs.1
  obtain ⟨rA, rB, ⟨r1, r2⟩⟩ := key r hr.1
  rw [wind_eq hθB sB rB, wind_eq hθA sA rA, abs_le]
  have hπ := Real.pi_lt_d2
  constructor <;> linarith

/-- Under the resampling rule almost every pair is ordered in this sense. -/
theorem ae_closeSet (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) :
    ∀ᵐ x ∂P, x ∈ closeSet := by
  obtain ⟨hprob, -, ⟨K, hK, hR⟩, -⟩ := hP
  have : IsProbabilityMeasure P := hprob
  obtain ⟨κ, hκ, hκK⟩ := N6_3CondPos.exists_kernel hK
  have e := N6_3CondPos.map_eq_compProd hK measurable_fst measurable_snd hκK
  have eid : P.map (fun x : DirectedPair => (x.1, x.2)) = P := Measure.map_id
  rw [eid] at e
  rw [ae_iff]
  change P closeSetᶜ = 0
  have h0 : ((P.map Prod.fst).compProd κ) closeSetᶜ = 0 := by
    rw [Measure.compProd_apply measurableSet_closeSet.compl]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hκK, hR] with A h1 h2
    rw [h1]
    have h3 : ∀ᵐ B ∂K A, (A, B) ∈ closeSet := by
      refine h2.2.2.2.mono fun B hB => ?_
      exact mem_closeSet hB.1
    exact ae_iff.1 h3
  rwa [← e] at h0

theorem firstEndCommon_aux : IGBlueprint.Root811.FirstEndCommon := by
  intro p _ P hP
  filter_upwards [hP.2.1, ae_closeSet p P hP] with x hx hc
  rintro c ⟨θA, hθA, hlim⟩
  obtain ⟨θB, hθB⟩ := exists_argLift hx.2
  refine ⟨θB, hθB, ?_⟩
  set D : ℝ → ℝ := fun r => θB (x.2.firstRadius r) - θA (x.1.firstRadius r) with hD
  have hcont : ∀ r ∈ Ioo (0 : ℝ) 1, Tendsto D (𝓝[<] r) (𝓝 (D r)) := by
    intro r hr
    have h1 : ∀ (A : Curve), A ∈ properCurves → ∀ θ : ℝ → ℝ, A.argLift θ →
        Tendsto (fun s => θ (A.firstRadius s)) (𝓝[<] r) (𝓝 (θ (A.firstRadius r))) := by
      intro A hA θ hθ
      have hm := (radius_mem hA hr.1).2
      exact (hθ.1.continuousAt (Ioo_mem_nhds hm.1 hm.2)).tendsto.comp (tendsto_radius hA hr.1)
    exact (h1 x.2 hx.2 θB hθB).sub (h1 x.1 hx.1 θA hθA)
  have hrat : ∀ q s : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → (s : ℝ) ∈ Ioo (0 : ℝ) 1 → |D s - D q| ≤ 7 := by
    intro q s hq hs
    have h := hc q s hq hs
    rw [wind_eq hθB (radius_mem hx.2 hq.1).2 (radius_mem hx.2 hs.1).2,
      wind_eq hθA (radius_mem hx.1 hq.1).2 (radius_mem hx.1 hs.1).2] at h
    have e : D s - D q = θB (x.2.firstRadius s) - θB (x.2.firstRadius q)
        - (θA (x.1.firstRadius s) - θA (x.1.firstRadius q)) := by
      simp only [hD]; ring
    rw [e]; exact h
  have hne : ∀ r : ℝ, (comap ((↑) : ℚ → ℝ) (𝓝[<] r)).NeBot := by
    intro r
    refine comap_neBot fun t ht => ?_
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ht
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < r from hl)
    exact ⟨q, hsub ⟨hq1, hq2⟩⟩
  have hext : ∀ (r : ℝ), r ∈ Ioo (0 : ℝ) 1 → ∀ v : ℝ,
      (∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → |D q - v| ≤ 7) → |D r - v| ≤ 7 := by
    intro r hr v h
    have := hne r
    have h1 : Tendsto (fun q : ℚ => |D q - v|) (comap ((↑) : ℚ → ℝ) (𝓝[<] r)) (𝓝 |D r - v|) :=
      (((hcont r hr).comp tendsto_comap).sub_const v).abs
    refine le_of_tendsto h1 ?_
    have h2 : ∀ᶠ q : ℚ in comap ((↑) : ℚ → ℝ) (𝓝[<] r), (q : ℝ) ∈ Ioo (0 : ℝ) r :=
      tendsto_comap.eventually (Ioo_mem_nhdsLT hr.1)
    exact h2.mono fun q hq => h q ⟨hq.1, hq.2.trans hr.2⟩
  have hbound : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, |D r - D s| ≤ 7 := by
    intro r hr s hs
    refine hext r hr (D s) fun q hq => ?_
    rw [abs_sub_comm]
    refine hext s hs (D q) fun q' hq' => ?_
    exact hrat q q' hq hq'
  set M := |D (1/2)| + 7 with hM
  have hDM : ∀ r ∈ Ioo (0 : ℝ) 1, |D r| ≤ M := by
    intro r hr
    have h := hbound r hr (1/2) ⟨by norm_num, by norm_num⟩
    have h2 := abs_sub_abs_le_abs_sub (D r) (D (1/2))
    linarith
  have hlog : Tendsto (fun r => (Real.log r)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have hsmall : Tendsto (fun r => -(AnnularCut.γ p) * D r / Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => |AnnularCut.γ p| * M * |(Real.log r)⁻¹|) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
      rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hDM r hr) (abs_nonneg _)) (abs_nonneg _)
    · have h := (hlog.abs).const_mul (|AnnularCut.γ p| * M)
      rwa [abs_zero, mul_zero] at h
  have h := hlim.add hsmall
  rw [add_zero] at h
  refine h.congr fun r => ?_
  simp only [hD]
  ring

end IGBlueprint.Piece

end

namespace IGBlueprint.Root811

attribute [-instance] curveTopology

/-! The piece (ig-general, 23 December 2026). Replace the sorry; not a word of the statement changes. -/

theorem firstEndCommon : FirstEndCommon := by
  exact IGBlueprint.Piece.firstEndCommon_aux

end IGBlueprint.Root811

#print axioms IGBlueprint.Root811.firstEndCommon
