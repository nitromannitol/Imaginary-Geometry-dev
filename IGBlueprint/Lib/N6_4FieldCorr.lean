import IGBlueprint.Lib.N6_4FieldObs
import IGBlueprint.Lib.N4_1LaunchLawAssembly
import IGBlueprint.Lib.N22_1MeasureCore
import IGBlueprint.Lib.N14_1LiftAgreement

/-! Node 6.4, field comparison near the chord end, assembled. Over a chart
window staying away from the point sent to infinity, the first field read
through the inverse Möbius chart and the second field read through the
matching chart and the inverse Möbius chart are both comparable with the
reference word on the Möbius window, by the corridor clause of 4.1. A common
observation coupling of the two fields, pulled back along the Möbius chart,
realizes the matching relation on the chart window. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N2_2Integrand

theorem mobSr_gt_neg {j c : ℝ} (hj : j < 0) (hcj : c < j) : -j < mobSr j c := by
  unfold mobSr
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < j - c)]
  nlinarith

theorem lift_on {U V : Set ℂ} {f : ℂ → ℂ} {a : ℂ → ℝ} (h : Lift U f a) (hVU : V ⊆ U) : Lift V f a :=
  ⟨h.1.mono hVU, fun z hz => h.2 z (hVU hz)⟩

/-- A real point with a neighbourhood whose upper half lies in a window is a
boundary point of the window. -/
theorem ofReal_mem_closure {W : Window} {x : ℝ} {U : Set ℂ} (hU : U ∈ 𝓝 (x : ℂ))
    (hUW : ∀ ζ ∈ U, ζ ∈ QuantumZipper.H → ζ ∈ points W) : (x : ℂ) ∈ closure (points W) := by
  have hpath : Tendsto (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have h : Continuous (fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I) := by fun_prop
    have h0 := h.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hpath ?_
  filter_upwards [hpath.eventually hU, self_mem_nhdsWithin] with s hs hs0
  exact hUW _ hs (by show 0 < ((x : ℂ) + (s : ℂ) * Complex.I).im; simpa using hs0)

/-- **Local data at a boundary point of the Möbius window.** -/
theorem contact_data {j c : ℝ} (hj : j < 0) (hcj : c < j) {v w : Word} (M : MatchChart v w)
    {W' W'' : Window}
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ closure (points W') →
      (x < c ∨ j < x) ∧ ∃ r > 0, ∀ ζ ∈ QuantumZipper.H, ‖ζ - x‖ < r → ζ ∈ points W'')
    (hI : ∀ x : ℝ, (x : ℂ) ∈ closure (points W'') → x ∈ M.I)
    {R0 : ℝ} (hfar : ∀ ζ ∈ QuantumZipper.H, R0 < ‖ζ‖ → ζ ∈ points W'')
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points (mobWin j W'))) :
    ∃ ρ > 0, ball (x : ℂ) ρ ∩ QuantumZipper.H ⊆ points (mobWin j W'') ∧
      (∀ s ∈ Ioo (x - ρ) (x + ρ), s ≠ -j → mobRr j s ∈ M.I) ∧
      Ioo (x - ρ) (x + ρ) ⊆ Iio (mobSr j c) := by
  have hj0 : j ≠ 0 := hj.ne
  have hSc := mobSr_gt_neg hj hcj
  by_cases hxj : x = -j
  · subst hxj
    obtain ⟨δ, hδ, hgt⟩ := norm_mobR_gt hj0 R0
    refine ⟨min δ (mobSr j c + j), lt_min hδ (by linarith), ?_, ?_, ?_⟩
    · intro z hz
      exact ⟨hz.2, hfar _ (mobR_mem_QH hj0 hz.2)
        (hgt z (ball_subset_ball (min_le_left _ _) hz.1) (add_ne_zero_of_QH hz.2))⟩
    · intro s hs hsj
      have hjs : j + s ≠ 0 := fun h => hsj (by linarith)
      have hsb : (s : ℂ) ∈ ball (((-j : ℝ)) : ℂ) δ :=
        ball_subset_ball (min_le_left _ _) (mem_ball_of_Ioo hs)
      have hg := hgt _ hsb (ofReal_add_ne_zero hjs)
      rw [mobR_ofReal] at hg
      exact hI _ (ofReal_mem_closure (U := {ζ | R0 < ‖ζ‖})
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hg) fun ζ hζ hζH => hfar ζ hζH hζ)
    · intro s hs
      have h2 : min δ (mobSr j c + j) ≤ mobSr j c + j := min_le_right _ _
      show s < mobSr j c
      linarith [hs.2]
  · have hjx : j + x ≠ 0 := fun h => hxj (by linarith)
    have hRx : ((mobRr j x : ℝ) : ℂ) ∈ closure (points W') := by
      rw [← mobR_ofReal]
      exact mobR_mem_closure hx (ofReal_add_ne_zero hjx)
    obtain ⟨hside, r, hr, hcol⟩ := hreal _ hRx
    have hxS : x < mobSr j c := by
      rcases lt_or_gt_of_ne hxj with hlt | hgt'
      · linarith
      · have hlt := mobRr_lt_far hj hgt'
        have hRc : mobRr j x < c := hside.resolve_right (by linarith)
        rw [← mobSr_mobRr hj0 hjx]
        exact (mobSr_lt_iff hj0 (mul_pos (by linarith) (by linarith))).2 hRc
    have hc := (hasDerivAt_mobR (ofReal_add_ne_zero hjx)).continuousAt
    obtain ⟨δ, hδ, hδR⟩ := Metric.continuousAt_iff.1 hc r hr
    have hxj' : 0 < |x + j| := abs_pos.2 (by intro h; apply hjx; linarith)
    set ρ := min δ (min (|x + j|) (mobSr j c - x)) with hρ
    have hρ0 : 0 < ρ := lt_min hδ (lt_min hxj' (by linarith))
    have hball : ∀ z ∈ ball (x : ℂ) ρ, ‖mobR j z - ((mobRr j x : ℝ) : ℂ)‖ < r := by
      intro z hz
      have := hδR (lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _))
      rw [dist_eq_norm, mobR_ofReal] at this
      exact this
    refine ⟨ρ, hρ0, fun z hz => ⟨hz.2, hcol _ (mobR_mem_QH hj0 hz.2) (hball z hz.1)⟩, ?_, ?_⟩
    · intro s hs _
      have hsb := hball _ (mem_ball_of_Ioo hs)
      rw [mobR_ofReal] at hsb
      exact hI _ (ofReal_mem_closure (Metric.isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hsb))
        fun ζ hζ hζH => hcol ζ hζH (mem_ball_iff_norm.1 hζ))
    · intro s hs
      have h2 : ρ ≤ mobSr j c - x := le_trans (min_le_right _ _) (min_le_right _ _)
      show s < mobSr j c
      linarith [hs.2]

/-- **The matching relation on a chart window is realized by a field
coupling.** -/
theorem exists_field_coupling {k j c : ℝ} (hk : 0 < k) (hj : j < 0) (hcj : c < j)
    {v w : Word} (hv : v.ordered) (hw : w.ordered) (hc : ∀ m ∈ v.left, c < m.1)
    (M : MatchChart v w) {W' W'' : Window}
    (hW'W'' : points W' ⊆ points W'') (hW''M : points W'' ⊆ points M.W)
    (hcl : closure (points W') ∩ QuantumZipper.H ⊆ points W'')
    (hW'c : IsConnected (points W')) (hW''c : IsConnected (points W''))
    {δ : ℝ} (hδ : 0 < δ) (hW'j : ∀ ζ ∈ points W', δ ≤ ‖ζ - j‖)
    {ε : ℝ} (hε : 0 < ε) (hW'0 : ∀ ζ ∈ QuantumZipper.H, ‖ζ‖ < ε → ζ ∈ points W')
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ closure (points W') →
      (x < c ∨ j < x) ∧ ∃ r > 0, ∀ ζ ∈ QuantumZipper.H, ‖ζ - x‖ < r → ζ ∈ points W'')
    (hI : ∀ x : ℝ, (x : ℂ) ∈ closure (points W'') → x ∈ M.I)
    {R0 : ℝ} (hfar : ∀ ζ ∈ QuantumZipper.H, R0 < ‖ζ‖ → ζ ∈ points W'')
    {B : ℝ} (hfarA : ∀ ζ ∈ points M.W, R0 < ‖ζ‖ → |M.a ζ| ≤ B)
    (hfarF : ∀ K ⊆ QuantumZipper.H, IsCompact K → ∃ R1, ∀ ζ ∈ points M.W, R1 < ‖ζ‖ → M.f ζ ∉ K) :
    ∃ P : Measure (HField × HField), IsProbabilityMeasure P ∧ P.map Prod.fst = v.field k ∧
      P.map Prod.snd ≪ w.field k ∧
      ∀ᵐ z ∂P, restrictField W' z.1 = coordField W' M.f M.a (chi k) z.2 := by
  have hj0 : j ≠ 0 := hj.ne
  have hMH : points M.W ⊆ QuantumZipper.H := M.W_sub
  have hW''H : points W'' ⊆ QuantumZipper.H := hW''M.trans hMH
  have hW'H : points W' ⊆ QuantumZipper.H := hW'W''.trans hW''H
  have hOH : points (mobWin j W') ⊆ QuantumZipper.H := fun z hz => hz.1
  have hO₂H : points (mobWin j W'') ⊆ QuantumZipper.H := fun z hz => hz.1
  have hOO₂ : points (mobWin j W') ⊆ points (mobWin j W'') := fun z hz => ⟨hz.1, hW'W'' hz.2⟩
  have hO₂M : MapsTo (mobR j) (points (mobWin j W'')) (points M.W) := fun z hz => hW''M hz.2
  have hu_ord : (refWord k j v).ordered := refWord_ordered hj hv
  obtain ⟨r₀, hr₀, hIoo⟩ := Ioo_sub_contacts hj0 hε hW'0
  have hint : ∀ t ∈ Ioo (-r₀) r₀,
      t ∈ interior {x : ℝ | (x : ℂ) ∈ closure (points (mobWin j W'))} := fun t ht =>
    mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => hIoo s hs)
  have h0 : (0 : ℝ) ∈ Ioo (-r₀) r₀ := ⟨by linarith, hr₀⟩
  have hy : r₀ / 2 ∈ Ioo (-r₀) r₀ := ⟨by linarith, by linarith⟩
  have hne : (0 : ℝ) ≠ r₀ / 2 := by
    intro h
    linarith
  have hOreg := isRegion_mobWin hj0 hW'H hW'c
  have hO₂reg := isRegion_mobWin hj0 hW''H hW''c
  have hOcpt := isCompact_closure_mobWin hj0 hδ hW'H hW'j
  have hclO : closure (points (mobWin j W')) ∩ QuantumZipper.H ⊆ points (mobWin j W'') := by
    intro z hz
    exact ⟨hz.2, hcl ⟨mobR_mem_closure hz.1 (add_ne_zero_of_QH hz.2), mobR_mem_QH hj0 hz.2⟩⟩
  have hend : ∃ δ' > 0, ∃ B', ∀ z ∈ ball ((-j : ℝ) : ℂ) δ' ∩ QuantumZipper.H,
      |M.a (mobR j z)| ≤ B' := by
    obtain ⟨δ', hδ', hgt⟩ := norm_mobR_gt hj0 R0
    refine ⟨δ', hδ', B, fun z hz => ?_⟩
    have hg := hgt z hz.1 (add_ne_zero_of_QH hz.2)
    exact hfarA _ (hW''M (hfar _ (mobR_mem_QH hj0 hz.2) hg)) hg
  have hescF : ∀ K ⊆ QuantumZipper.H, IsCompact K →
      ∀ᶠ z in 𝓝[QuantumZipper.H] ((-j : ℝ) : ℂ), M.f (mobR j z) ∉ K := by
    intro K hKH hK
    obtain ⟨R1, hR1⟩ := hfarF K hKH hK
    obtain ⟨δ', hδ', hgt⟩ := norm_mobR_gt hj0 (max R0 R1)
    filter_upwards [inter_mem_nhdsWithin QuantumZipper.H (Metric.ball_mem_nhds _ hδ')] with z hz
    have hg := hgt z hz.2 (add_ne_zero_of_QH hz.1)
    exact hR1 _ (hW''M (hfar _ (mobR_mem_QH hj0 hz.1) (lt_of_le_of_lt (le_max_left _ _) hg)))
      (lt_of_le_of_lt (le_max_right _ _) hg)
  have hgreen : Greenian hWin :=
    ⟨⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩, N7_1F.hWin_adm⟩
  have hliftR : Lift (points (mobWin j W'')) (mobR j) (mobArg j) := lift_on (lift_mobR hj0) hO₂H
  have hlift2 := N14_1.lift_comp_on (mobWin j W'').isOpen M.W.isOpen M.diff
    (differentiableOn_mobR.mono hO₂H) hO₂M M.lift hliftR
  let C1 : Corridor := ⟨hWin, mobWin j W', 0, r₀ / 2, mobR j, mobArg j⟩
  have hfits1 : C1.fits hWin := by
    refine ⟨hgreen, N2_3.isRegion_H, fun z hz => hz, hOreg, hOcpt, fun z hz => hz.2,
      fun z hz => hOH hz, hne, hint 0 h0, hint _ hy, differentiableOn_mobR, injOn_mobR hj0,
      fun z hz => mobR_mem_QH hj0 hz, lift_mobR hj0, fun x _ => ⟨1, one_pos, inter_subset_right,
        fun t _ K hKV hK => eventually_mobR_not_mem hj0 t hK hKV⟩⟩
  have hmatch1 : C1.matched k (refWord k j v) (v.mean k) := by
    intro x hx
    obtain ⟨ρ, hρ, -, -, hS⟩ := contact_data hj hcj M hreal hI hfar hx
    exact ⟨ρ, hρ, fun t ht => tendsto_ref_v hk hj hcj hv hc (hS ht)⟩
  let C2 : Corridor := ⟨mobWin j W'', mobWin j W', 0, r₀ / 2, M.f ∘ mobR j,
    fun z => M.a (mobR j z) + mobArg j z⟩
  have hfits2 : C2.fits hWin := by
    refine ⟨hgreen, hO₂reg, hO₂H, hOreg, hOcpt, hclO, hOO₂, hne, hint 0 h0, hint _ hy,
      M.diff.comp (differentiableOn_mobR.mono hO₂H) hO₂M,
      (M.inj.mono subset_union_left).comp ((injOn_mobR hj0).mono hO₂H) hO₂M,
      fun z hz => M.maps (hO₂M hz), hlift2, fun x hx => ?_⟩
    obtain ⟨ρ, hρ, hball, hIR, -⟩ := contact_data hj hcj M hreal hI hfar hx
    refine ⟨ρ, hρ, hball, fun t ht K hKV hK => ?_⟩
    by_cases htj : t = -j
    · subst htj
      exact hescF K hKV hK
    · have hjt : j + t ≠ 0 := fun h => htj (by linarith)
      have hRt := hIR t ht htj
      have hWR : ∀ z ∈ ball (x : ℂ) ρ ∩ QuantumZipper.H, mobR j z ∈ points M.W :=
        fun z hz => hO₂M (hball hz)
      have hT := tendsto_mobR_W hj0 M hWR ht hjt
      have hfc : Tendsto M.f (𝓝[points M.W] ((mobRr j t : ℝ) : ℂ)) (𝓝 (M.f (mobRr j t))) :=
        ((M.cont _ (Or.inr ⟨_, hRt, rfl⟩)).tendsto).mono_left (nhdsWithin_mono _ subset_union_left)
      have hnot : M.f (mobRr j t) ∉ K := fun h => by
        have := hKV h
        change (0 : ℝ) < (M.f (mobRr j t)).im at this
        rw [M.real _ hRt] at this
        exact lt_irrefl _ this
      exact (hfc.comp hT).eventually (hK.isClosed.isOpen_compl.mem_nhds hnot)
  have hmatch2 : C2.matched k (refWord k j v) (w.mean k) := by
    intro x hx
    obtain ⟨ρ, hρ, hball, hIR, hS⟩ := contact_data hj hcj M hreal hI hfar hx
    have hWR : ∀ z ∈ ball (x : ℂ) ρ ∩ QuantumZipper.H, mobR j z ∈ points M.W :=
      fun z hz => hO₂M (hball hz)
    exact ⟨ρ, hρ, fun t ht => tendsto_ref_w hk hj hcj hv hw hc M hWR hIR (fun _ => hend) ht (hS ht)⟩
  have hcmp1 := N4_1.corridor_clause k C1 hWin (refWord k j v) (v.mean k) hfits1 hu_ord
    (mean_ext v k).1 hmatch1
  have hcmp2 := N4_1.corridor_clause k C2 hWin (refWord k j v) (w.mean k) hfits2 hu_ord
    (mean_ext w k).1 hmatch2
  have hE : Equivalent ((v.field k).map (coordField (mobWin j W') (mobR j) (mobArg j) (chi k)))
      ((w.field k).map (coordField (mobWin j W') (M.f ∘ mobR j)
        (fun z => M.a (mobR j z) + mobArg j z) (chi k))) :=
    N25_2.equivalent_trans hcmp1 (N25_2.equivalent_symm hcmp2)
  haveI := N7_1F.isProb_word k v
  haveI := N7_1F.isProb_word k w
  have hg1 : Measurable (coordField (mobWin j W') (mobR j) (mobArg j) (chi k) :
      HField → Fld (mobWin j W')) :=
    N4_1.measurable_pullAdd (differentiableOn_mobR.mono hOH) ((injOn_mobR hj0).mono hOH)
      (fun z hz => mobR_mem_QH hj0 (hOH hz)) (fun z hz => ((lift_mobR hj0).2 z (hOH hz)).1)
      (continuousOn_const.mul (continuousOn_mobArg.mono hOH))
  have hg2 : Measurable (coordField (mobWin j W') (M.f ∘ mobR j)
      (fun z => M.a (mobR j z) + mobArg j z) (chi k) : HField → Fld (mobWin j W')) :=
    N4_1.measurable_pullAdd ((M.diff.comp (differentiableOn_mobR.mono hO₂H) hO₂M).mono hOO₂)
      (((M.inj.mono subset_union_left).comp ((injOn_mobR hj0).mono hO₂H) hO₂M).mono hOO₂)
      (fun z hz => M.maps (hO₂M (hOO₂ hz))) (fun z hz => (hlift2.2 z (hOO₂ hz)).1)
      (continuousOn_const.mul (hlift2.1.mono hOO₂))
  obtain ⟨P, hP, hP1, hP2, hPeq⟩ :=
    N14_1.exists_common_observation (v.field k) (w.field k) _ hg1 _ hg2 hE.1
  have hS : MapsTo (mobS j) (points W') (points (mobWin j W')) := fun ζ hζ =>
    ⟨mobS_mem_QH hj0 (hW'H hζ), show mobR j (mobS j ζ) ∈ points W' by
      rw [mobR_mobS hj0 (sub_ne_zero_of_QH (hW'H hζ))]; exact hζ⟩
  have hR : MapsTo (mobR j) (points (mobWin j W')) (points M.W) := fun z hz => hO₂M (hOO₂ hz)
  refine ⟨P, hP, hP1, hP2, ?_⟩
  filter_upwards [hPeq] with z hz
  rw [← restrict_of_obs (k := k) hj0 hW'H hOH hS z.1, hz,
    coord_of_obs hj0 hW'H hOH hS hR M.diff (M.inj.mono subset_union_left) M.maps M.lift.1 z.2]

end IGBlueprint.Lib.N6_4
