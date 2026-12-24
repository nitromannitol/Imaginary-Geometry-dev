import IGBlueprint.Lib.S2_N11_4StageChart
import IGBlueprint.Lib.N42_1FinFlowP

/-!
# 11.4: the chord after a segment of its path

The chords of the arrival and middle comparisons are cut at a gate: the data after the cut is the
chart of the old chord composed with the zipping chart of a segment, with the word carried along.
Its banks lie on the old banks and on the segment, it reads on the flanks what the old chord read
and nothing on the two banks of the segment, and no mark comes near an end which the old marks and
the segment keep away from.
-/

open Set Filter
open scoped Topology NNReal ENNReal

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N6_4Fin (Al img)

/-- The banks of a chart after the zipping chart of a segment. -/
theorem gate_banks {g φ : SphereMap} {q : Curve} (hg : Geo g q) (s : Side) :
    bank (φ ∘ g) s ⊆ bank φ s ∪ φ '' q.trace := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rcases hg.bd s x hx with h | ⟨y, hy, e⟩
  · exact Or.inr ⟨_, h, rfl⟩
  · exact Or.inl ⟨realPt y, mem_image_of_mem realPt hy, congrArg φ e.symm⟩

/-- A closed set which holds the two banks of a chart holds its values at every boundary point. -/
theorem bank_boundary {φ : SphereMap} (hφ : ContinuousOn φ (closure half)) {F : Set Sph}
    (hFc : IsClosed F) (hF : ∀ t, bank φ t ⊆ F) {p : Sph} (hp : p ∈ closure half)
    (hn : p ∉ half) : φ p ∈ F := by
  by_cases hpole : p = pole
  · have h1 : pole ∈ closure (realPt '' Ioi (0 : ℝ)) := by
      have ht : Tendsto (fun x : ℝ => realPt x) atTop (𝓝 pole) := by
        have h2 : Tendsto (fun x : ℝ => (x : ℂ)) atTop (Filter.coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact]
          exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left
            atTop_le_cocompact
        exact OnePoint.tendsto_coe_infty.comp h2
      exact mem_closure_of_tendsto ht
        ((eventually_gt_atTop 0).mono fun x hx => mem_image_of_mem realPt hx)
    have hsub : realPt '' Ioi (0 : ℝ) ⊆ closure half ∩ φ ⁻¹' F := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨realPt_mem x, bank_real hφ hFc hF x⟩
    have hcl : IsClosed (closure half ∩ φ ⁻¹' F) :=
      hφ.preimage_isClosed_of_isClosed isClosed_closure hFc
    exact hpole ▸ (closure_minimal hsub hcl h1).2
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hpole
    have hz' : pt z = p := hz
    have h1 : z ∈ QuantumZipper.Hbar := Lib.N1_1.mem_closure_half (by rw [hz']; exact hp)
    have h2 : ¬ 0 < z.im := fun h => hn (hz' ▸ ⟨z, h, rfl⟩)
    have h3 : z.im = 0 := le_antisymm (not_lt.1 h2) h1
    have h4 : p = realPt z.re := by
      rw [← hz']
      show pt z = pt (z.re : ℂ)
      congr 1
      exact Complex.ext (by simp) (by simp [h3])
    rw [h4]
    exact bank_real hφ hFc hF _

private theorem cont_boundary {g : SphereMap} {q : Curve} (hg : Geo g q) (s : Side) :
    Continuous fun x : ℝ => g (realPt (s.sign * x)) :=
  hg.cont.comp_continuous (OnePoint.continuous_coe.comp
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))) fun x => realPt_mem _

private theorem cont_real {g : SphereMap} {q : Curve} (hg : Geo g q) :
    Continuous fun x : ℝ => g (realPt x) :=
  hg.cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
    fun x => realPt_mem _

private theorem sign_abs (s : Side) {v : ℝ} (hv : v ∈ s.ray) : s.sign * |v| = v ∧ |v| = s.sign * v := by
  have hv' : 0 < s.sign * v := hv
  have habs : |v| = s.sign * v := by
    rw [← abs_of_pos hv', abs_mul]
    cases s <;> simp [Side.sign]
  exact ⟨by rw [habs, ← mul_assoc, sign_sq, one_mul], habs⟩

/-- The region after a segment is a component of the half-plane off what was there before and the
segment. -/
theorem gate_region {w : Word} {a : Stage} (h : N42_1Fin.Reg w a) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) ≤ a.life) (hS : (a.segment t).trace ⊆ closure half) {φ : SphereMap}
    {V : Region} {A : Set Sph} (hφ : Extended φ half V) (hV : V ⊆ half) (hA : IsComp (half \ A) V) :
    IsComp (half \ (A ∪ φ '' (a.segment t).trace)) ((φ ∘ a.zipChart t) '' half) := by
  obtain ⟨b, hb, -, -, hbZ, hbs, -⟩ := h.exists_fine ht0 ht
  obtain ⟨U, hU, ⟨hE, -, -⟩⟩ := Lib.StrongMarkov.zipChart_chord hb.good.2.2.1 hb.good.2.2.2
    hb.good.1 hb.good.2.1 ht0
  rw [hbZ, hbs] at *
  have hVe : φ '' half = V := hφ.1.2.2.1.image_eq
  have hUe : a.zipChart t '' half = U := hE.1.2.2.1.image_eq
  exact isComp_comp hφ.2 hφ.1.2.2.1.injOn (fun W => isOpen_image_uniform hφ hV) (hVe ▸ hA)
    ((h.geo ht0 ht).up.mono_right sdiff_subset) (hUe ▸ hU) hS

/-- **The readings after a segment.**  `N` is the window of an end, `F` the two flanks and `P` the
path drawn before. -/
theorem gate_reading {w : Word} (hw : w.ordered) {a : Stage} (h : N42_1Fin.Reg w a) {t : ℝ≥0}
    (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {φ : SphereMap}
    (hφ : ContinuousOn φ (closure half)) {N F P : Set Sph} {r : Side → Sph → ℝ} (hFc : IsClosed F)
    (hF : ∀ s, bank φ s ⊆ F)
    (hold : ∀ s, ∀ v ∈ s.ray, φ (realPt v) ∈ N →
      (φ (realPt v) ∉ P → w.cum s |v| = r s (φ (realPt v))) ∧ (φ (realPt v) ∉ F → w.cum s |v| = 0)) :
    ∀ s, ∀ v ∈ s.ray, φ (a.zipChart t (realPt v)) ∈ N →
      (φ (a.zipChart t (realPt v)) ∉ P ∪ φ '' (a.segment t).trace →
        (a.reword w t).cum s |v| = r s (φ (a.zipChart t (realPt v)))) ∧
      (φ (a.zipChart t (realPt v)) ∉ F → (a.reword w t).cum s |v| = 0) := by
  intro s v hv hN
  have hg := h.geo ht0 ht
  obtain ⟨W, -, hd, hcases, hnot, hzip, hre, hord⟩ := h.alive ht0 ht
  have ho := hord hw
  rw [hre] at ho ⊢
  set g := a.zipChart t
  have hk : (0 : ℝ) < 1 := one_pos
  have hlam : s.sign * lam 1 ≠ 0 :=
    mul_ne_zero (by cases s <;> simp [Side.sign]) (Lib.N7_3Fin.lam_pos hk).ne'
  have hss : s.sign * s.sign = 1 := sign_sq s
  obtain ⟨hsv, habs⟩ := sign_abs s hv
  have hP : IsClosed (a.segment t).trace := (Lib.N19_2.isCompact_trace _).isClosed
  have hray : ∀ z : ℝ, 0 < z → 0 < s.sign * (s.sign * z) := fun z hz => by
    rwa [← mul_assoc, hss, one_mul]
  -- beyond `|v|` the point avoids the carried marks and the word keeps its value
  have hlocs : ∀ᶠ z in 𝓝[>] |v|, s.sign * z ∉ locs w W t := by
    have hfin : ((s.sign * ·) ⁻¹' (↑(locs w W t) : Set ℝ)).Finite :=
      (locs w W t).finite_toSet.preimage
        (mul_right_injective₀ (by cases s <;> simp [Side.sign])).injOn
    have h7 : ((s.sign * ·) ⁻¹' (↑(locs w W t) : Set ℝ) \ {|v|})ᶜ ∈ 𝓝 |v| :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds h7, self_mem_nhdsWithin] with z hz (hzv : |v| < z) hmem
    exact hz ⟨hmem, hzv.ne'⟩
  have hnew : ∀ z : ℝ, 0 < z → s.sign * z ∉ locs w W t →
      (pushed w W t).heights 1 (s.sign * z) = s.sign * lam 1 * (1 + (pushed w W t).cum s z) := by
    intro z hz hzl
    have h1 := heights_cum (k := 1) ho s (hray z hz) fun m hm e => by
      rw [atSide_pushed] at hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact hzl (e ▸ mem_locs hp)
    rwa [← mul_assoc, hss, one_mul] at h1
  refine ⟨fun hnP => ?_, fun hnF => ?_⟩
  · have hnt : g (realPt v) ∉ (a.segment t).trace := fun hm =>
      hnP (Or.inr (mem_image_of_mem φ hm))
    obtain h1 | ⟨y, hy, hgy, hal, himg⟩ := hcases s v hv
    · exact absurd h1 hnt
    have hy' : 0 < s.sign * y := hy
    obtain ⟨hsy, habsy⟩ := sign_abs s hy
    have hcum : w.cum s |y| = r s (φ (g (realPt v))) :=
      hgy ▸ (hold s y hy (hgy ▸ hN)).1 fun hm => hnP (Or.inl (hgy ▸ hm))
    -- the preimage of the point beyond `|v|`
    set Y : ℝ → ℝ := fun z => (value (g (realPt (s.sign * z)))).re with hY
    have hYv : g (realPt (s.sign * |v|)) = realPt y := by rw [hsv, hgy]
    have hnear : ∀ᶠ z in 𝓝[>] |v|, g (realPt (s.sign * z)) ∉ (a.segment t).trace := by
      refine ((cont_boundary hg s).continuousAt.eventually
        (hP.isOpen_compl.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      show g (realPt (s.sign * |v|)) ∈ (a.segment t).traceᶜ
      rw [hsv]
      exact hnt
    have hpre : ∀ᶠ z in 𝓝[>] |v|, 0 < s.sign * Y z ∧ Al W t (Y z) ∧
        img W t (Y z) = s.sign * z ∧ |y| < s.sign * Y z := by
      filter_upwards [hnear, self_mem_nhdsWithin] with z hz (hzv : |v| < z)
      have hz0 : 0 < z := (abs_nonneg v).trans_lt hzv
      obtain h2 | ⟨y', hy1, hgy', hal', himg'⟩ := hcases s (s.sign * z) (hray z hz0)
      · exact absurd h2 hz
      have e : Y z = y' := by
        show (value (g (realPt (s.sign * z)))).re = y'
        rw [hgy']
        exact Complex.ofReal_re y'
      rw [e]
      refine ⟨hy1, hal', himg', ?_⟩
      have hne : y ≠ y' := fun e1 => by
        have h3 : v = s.sign * z := by rw [← himg, ← himg', e1]
        have h4 : |v| = z := by rw [habs, h3, ← mul_assoc, hss, one_mul]
        exact hzv.ne h4
      have h5 := hd.order (s := s) (m := y) (z := y') hy1 hal' hne
      rw [hd.loc_self hy' hal, himg, himg', ← habs, ← mul_assoc, hss, one_mul] at h5
      rw [habsy]
      exact h5.1 hzv.le
    have hYc : Tendsto (fun z => s.sign * Y z) (𝓝[>] |v|) (𝓝 |y|) := by
      have h1 : ContinuousAt Y |v| := by
        have h2 : ContinuousAt (fun z : ℝ => g (realPt (s.sign * z))) |v| :=
          (cont_boundary hg s).continuousAt
        have h3 : ContinuousAt value (g (realPt (s.sign * |v|))) := by
          rw [hYv]
          exact Lib.N1_1.continuousAt_value _
        exact Complex.continuous_re.continuousAt.comp (h3.comp (f := fun z : ℝ =>
          g (realPt (s.sign * z))) h2)
      have h4 : Y |v| = y := by
        show (value (g (realPt (s.sign * |v|)))).re = y
        rw [hYv]
        exact Complex.ofReal_re y
      have h5 : s.sign * Y |v| = |y| := by rw [h4, habsy]
      exact h5 ▸ (h1.const_mul s.sign).tendsto.mono_left nhdsWithin_le_nhds
    have hYr : ∀ᶠ z in 𝓝[>] |v|, w.cum s (s.sign * Y z) = w.cum s |y| :=
      (tendsto_nhdsWithin_iff.2 ⟨hYc, hpre.mono fun z hz => hz.2.2.2⟩ :
        Tendsto (fun z => s.sign * Y z) (𝓝[>] |v|) (𝓝[>] |y|)).eventually
        (cum_right_cont hw s |y|)
    have hsp : ∀ᶠ z in 𝓝[>] |v|, z ∉ (fun m => s.sign * img W t m) '' ↑(spots w s) := by
      have hfin : ((fun m => s.sign * img W t m) '' (↑(spots w s) : Set ℝ)).Finite :=
        (spots w s).finite_toSet.image _
      have h7 : ((fun m => s.sign * img W t m) '' (↑(spots w s) : Set ℝ) \ {|v|})ᶜ ∈ 𝓝 |v| :=
        (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds h7, self_mem_nhdsWithin] with z hz (hzv : |v| < z) hmem
      exact hz ⟨hmem, hzv.ne'⟩
    obtain ⟨z, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hzv⟩ :=
      ((((hpre.and hlocs).and hYr).and hsp).and (cum_right_cont ho s |v|) |>.and
        self_mem_nhdsWithin).exists
    have hz0 : 0 < z := (abs_nonneg v).trans_lt hzv
    have hzm : ∀ m ∈ w.atSide s, m.1 ≠ Y z := not_spot fun hm => h4
      ⟨Y z, hm, by
        show s.sign * img W t (Y z) = z
        rw [h1.2.2.1, ← mul_assoc, hss, one_mul]⟩
    have h6 := hd.heights_alive 1 s w h1.1 h1.2.1 h1.2.2.1 (hray z hz0) h2 hzm
    have h8 := heights_cum (k := 1) hw s h1.1 hzm
    rw [hnew z hz0 h2, h8] at h6
    have h9 := mul_left_cancel₀ hlam h6
    rw [← h5, ← hcum, ← h3]
    linarith
  · have hgv : g (realPt v) ∈ half := by
      by_contra hn
      exact hnF (bank_boundary hφ hFc hF ((hg.up.mono_right sdiff_subset).closure_of_continuousOn hg.cont (realPt_mem v)) hn)
    have hHo : IsOpen half := OnePoint.isOpenMap_coe _ isOpen_H'
    have hnear : ∀ᶠ z in 𝓝[>] |v|, g (realPt (s.sign * z)) ∈ half := by
      refine ((cont_boundary hg s).continuousAt.eventually
        (hHo.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      show g (realPt (s.sign * |v|)) ∈ half
      rw [hsv]
      exact hgv
    obtain ⟨z, ⟨⟨h1, h2⟩, h3⟩, hzv⟩ :=
      (((hnear.and hlocs).and (cum_right_cont ho s |v|)).and self_mem_nhdsWithin).exists
    have hz0 : 0 < z := (abs_nonneg v).trans_lt hzv
    have h4 := hd.heights_flank 1 s w (hray z hz0) h2 (signs hw s) fun y _ hal e => by
      rw [← e, hzip y hal] at h1
      exact realPt_not_half y h1
    rw [hnew z hz0 h2] at h4
    have h5 : s.sign * lam 1 * (1 + (pushed w W t).cum s z) = s.sign * lam 1 * 1 := by
      rw [h4, mul_one]
    have h6 := mul_left_cancel₀ hlam h5
    rw [← h3]
    linarith

/-- **No mark comes near an end** which the old marks, the launch point and the segment keep away
from. -/
theorem gate_clean {w : Word} (hw : w.ordered) {a : Stage} (h : N42_1Fin.Reg w a) {t : ℝ≥0}
    (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {φ : SphereMap} {N : Set Sph}
    (hold : ∀ u ∈ w.marks, u ≠ 0 → φ (realPt u) ∉ N)
    (hpath : ∀ q ∈ (a.segment t).trace, φ q ∉ N) :
    ∀ u ∈ (a.reword w t).marks, u ≠ 0 → φ (a.zipChart t (realPt u)) ∉ N := by
  intro u hu h0 hN
  have hg := h.geo ht0 ht
  obtain ⟨W, -, hd, hcases, -, -, hre, hord⟩ := h.alive ht0 ht
  have ho := hord hw
  rw [hre] at ho hu
  set g := a.zipChart t
  have hmem : ∃ (s : Side) (b : ℝ), (u, b) ∈ (pushed w W t).atSide s ∧ u ∈ s.ray := by
    unfold Word.marks InteractingSLE.forceJumpSet at hu
    rcases hu with h | ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd h h0
    · have h1 : u ≤ 0 := hi ▸ ho.2.1 i
      refine ⟨.left, ((pushed w W t).left.get i).2, ?_, ?_⟩
      · have e : (u, ((pushed w W t).left.get i).2) = (pushed w W t).left.get i := by rw [← hi]; rfl
        rw [e]
        exact List.get_mem _ _
      · show 0 < Side.sign .left * u
        simpa [Side.sign] using lt_of_le_of_ne h1 h0
    · have h1 : 0 ≤ u := hi ▸ ho.2.2.2 i
      refine ⟨.right, ((pushed w W t).right.get i).2, ?_, ?_⟩
      · have e : (u, ((pushed w W t).right.get i).2) = (pushed w W t).right.get i := by
          rw [← hi]; rfl
        rw [e]
        exact List.get_mem _ _
      · show 0 < Side.sign .right * u
        simpa [Side.sign] using lt_of_le_of_ne h1 (Ne.symm h0)
  obtain ⟨s, b, hm, hus⟩ := hmem
  rw [atSide_pushed] at hm
  obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
  have hloc : loc s W t p.1 = u := (Prod.ext_iff.1 e).1
  have hP : IsClosed (a.segment t).trace := (Lib.N19_2.isCompact_trace _).isClosed
  have hnt : g (realPt u) ∉ (a.segment t).trace := fun hm => hpath _ hm hN
  obtain h1 | ⟨y, hy, hgy, hal, himg⟩ := hcases s u hus
  · exact hnt h1
  have hy' : 0 < s.sign * y := hy
  have hss : s.sign * s.sign = 1 := sign_sq s
  by_cases hpy : p.1 = y
  · have hp0 : p.1 ≠ 0 := fun e0 => by
      rw [← hpy, e0, mul_zero] at hy'
      exact lt_irrefl _ hy'
    have hpm : p.1 ∈ w.marks := by
      unfold Word.marks InteractingSLE.forceJumpSet
      cases s
      · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show p ∈ w.left from hp)
        exact Or.inr (Or.inl ⟨i, congrArg Prod.fst hi⟩)
      · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show p ∈ w.right from hp)
        exact Or.inr (Or.inr ⟨i, congrArg Prod.fst hi⟩)
    exact hold p.1 hpm hp0 (by rw [hpy, ← hgy]; exact hN)
  have h2 := hd.order (s := s) (m := p.1) (z := y) hy' hal hpy
  rw [hloc, himg] at h2
  have h3 : s.sign * p.1 < s.sign * y := h2.1 le_rfl
  -- points just short of `u` still come from beyond the mark, which is carried to `u`
  have hcont : ContinuousAt (fun x : ℝ => g (realPt x)) u := (cont_real hg).continuousAt
  have h4 : ∀ᶠ x in 𝓝 u, g (realPt x) ∉ (a.segment t).trace :=
    hcont.eventually (hP.isOpen_compl.mem_nhds hnt)
  have h5 : ∀ᶠ x in 𝓝 u, s.sign * p.1 < s.sign * (value (g (realPt x))).re := by
    have h6 : ContinuousAt (fun x : ℝ => s.sign * (value (g (realPt x))).re) u := by
      have h7 : ContinuousAt value (g (realPt u)) := by
        rw [hgy]
        exact Lib.N1_1.continuousAt_value _
      exact (Complex.continuous_re.continuousAt.comp
        (h7.comp (f := fun x : ℝ => g (realPt x)) hcont)).const_mul _
    have h8 : s.sign * p.1 < s.sign * (value (g (realPt u))).re := by
      have e1 : (value (g (realPt u))).re = y := by
        rw [hgy]
        exact Complex.ofReal_re y
      rwa [e1]
    exact h6.eventually (lt_mem_nhds h8)
  have h9 : ∀ᶠ x in 𝓝 u, x ∈ s.ray :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hus
  have h10 : ∀ᶠ x in 𝓝[{x | s.sign * x < s.sign * u}] u, s.sign * x < s.sign * u :=
    self_mem_nhdsWithin
  have hne : (𝓝[{x | s.sign * x < s.sign * u}] u).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    cases s
    · have e1 : {x : ℝ | Side.sign .left * x < Side.sign .left * u} = Ioi u := by
        ext x; simp [Side.sign]
      rw [e1, closure_Ioi]
      exact self_mem_Ici
    · have e1 : {x : ℝ | Side.sign .right * x < Side.sign .right * u} = Iio u := by
        ext x; simp [Side.sign]
      rw [e1, closure_Iio]
      exact self_mem_Iic
  obtain ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, hx4⟩ :=
    ((((h4.and h5).and h9).filter_mono nhdsWithin_le_nhds).and h10).exists
  obtain h11 | ⟨y', hy1, hgy', hal', himg'⟩ := hcases s x hx3
  · exact hx1 h11
  have e1 : (value (g (realPt x))).re = y' := by
    rw [hgy']
    exact Complex.ofReal_re y'
  rw [e1] at hx2
  have h12 := hd.order (s := s) (m := p.1) (z := y') hy1 hal' fun e0 => (e0 ▸ hx2).false
  rw [hloc, himg'] at h12
  exact (not_le.2 hx4) (h12.2 hx2)

end IGBlueprint.Lib.N11_4
