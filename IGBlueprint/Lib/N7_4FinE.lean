import IGBlueprint.Lib.N7_4FinD

/-!
# Node 7.4: the comparison of two lines, for boundary data read in a chart

`fits_steps`: the words of boundary data that correspond through a chart fit in every view of the
chart. `line_eq`: a line of a field and the line of its reading in a region are the same curve as soon
as one of them stays in a common half-infinite window of the two domains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb)
open IGBlueprint.Lib.N17_2Chart (aff)

theorem tendsto_sym_lt {K : ℂ → ℂ} (hK : Sym 1 K) {x : ℝ} (hx : |x| < 1) (x₀ : ℝ) :
    Tendsto (fun y : ℝ => (K y).re + x₀) (𝓝[<] x) (𝓝[<] ((K x).re + x₀)) := by
  have hc : ContinuousAt (fun y : ℝ => (K y).re + x₀) x := by
    have h1 := (hK.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Sym.mem_ball_real.2 hx)))
    have h2 : ContinuousAt (fun y : ℝ => K y) x :=
      ContinuousAt.comp (f := fun y : ℝ => (y : ℂ)) (g := K) h1 Complex.continuous_ofReal.continuousAt
    exact (Complex.continuous_re.continuousAt.comp h2).add continuousAt_const
  refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have h3 : ∀ᶠ y : ℝ in 𝓝[<] x, |y| < 1 :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
  filter_upwards [h3, self_mem_nhdsWithin] with y hy hyx
  exact add_lt_add_left (hK.strictMono hy hx hyx) x₀

theorem tendsto_sym_gt {K : ℂ → ℂ} (hK : Sym 1 K) {x : ℝ} (hx : |x| < 1) (x₀ : ℝ) :
    Tendsto (fun y : ℝ => (K y).re + x₀) (𝓝[>] x) (𝓝[>] ((K x).re + x₀)) := by
  have hc : ContinuousAt (fun y : ℝ => (K y).re + x₀) x := by
    have h1 := (hK.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Sym.mem_ball_real.2 hx)))
    have h2 : ContinuousAt (fun y : ℝ => K y) x :=
      ContinuousAt.comp (f := fun y : ℝ => (y : ℂ)) (g := K) h1 Complex.continuous_ofReal.continuousAt
    exact (Complex.continuous_re.continuousAt.comp h2).add continuousAt_const
  refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  have h3 : ∀ᶠ y : ℝ in 𝓝[>] x, |y| < 1 :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
  filter_upwards [h3, self_mem_nhdsWithin] with y hy hyx
  exact add_lt_add_left (hK.strictMono hx hy hyx) x₀

theorem eventually_notMem {S : Set ℝ} (hS : S.Finite) (z : ℝ) : ∀ᶠ y in 𝓝[≠] z, y ∉ S := by
  have h : (S \ {z})ᶜ ∈ 𝓝 z := (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy hyz hyS
  exact hy ⟨hyS, hyz⟩

/-- **Words of corresponding boundary data fit in the view.** -/
theorem fits_steps {k : ℝ} (hk : 0 < k) {b b' : Steps} (hb : b.valid) (hb' : b'.valid) {ψ : SphereMap}
    {x₀ y₀ : ℝ} {K F : ℂ → ℂ} (hV : View ψ x₀ y₀ K F) {S : Set ℝ} (hS : S.Finite)
    (hmat : ∀ x : ℝ, |x| < 1 → (K x).re + x₀ ∉ S → ∀ v : ℝ, ψ (realPt ((K x).re + x₀)) = realPt v →
      b'.value ((K x).re + x₀) = b.value v) :
    Fits k K F (b'.word k x₀ 0) (b.word k y₀ 0) := by
  have hreal : ∀ x : ℝ, |x| < 1 → ψ (realPt ((K x).re + x₀)) = realPt ((F x).re + y₀) := by
    intro x hx
    have h1 := hV.rel x (Sym.mem_ball_real.2 hx) (by simp)
    rw [hV.src.real_eq hx, hV.tgt.real_eq hx] at h1
    unfold realPt
    push_cast
    exact h1
  have hval : ∀ x : ℝ, |x| < 1 → (K x).re + x₀ ∉ S → b'.value ((K x).re + x₀) = b.value ((F x).re + y₀) :=
    fun x hx h => hmat x hx h _ (hreal x hx)
  have hnear : ∀ {x : ℝ}, |x| < 1 → ∀ᶠ y : ℝ in 𝓝 x, |y| < 1 := fun {x} hx =>
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  have hL : ∀ x : ℝ, |x| < 1 → limL b'.value ((K x).re + x₀) = limL b.value ((F x).re + y₀) := by
    intro x hx
    have h1 := (tendsto_sym_lt hV.src hx x₀).eventually (eventually_limL hb' _)
    have h2 := (tendsto_sym_lt hV.tgt hx y₀).eventually (eventually_limL hb _)
    have h3 := (tendsto_sym_lt hV.src hx x₀).eventually
      ((nhdsWithin_mono _ fun _ h => ne_of_lt h) (eventually_notMem hS _))
    obtain ⟨y, h1, h2, h3, h4⟩ := (h1.and (h2.and (h3.and (nhdsWithin_le_nhds (hnear hx))))).exists
    rw [← h1.2, ← h2.2, hval y h4 h3]
  have hR : ∀ x : ℝ, |x| < 1 → limR b'.value ((K x).re + x₀) = limR b.value ((F x).re + y₀) := by
    intro x hx
    have h1 := (tendsto_sym_gt hV.src hx x₀).eventually (eventually_limR hb' _)
    have h2 := (tendsto_sym_gt hV.tgt hx y₀).eventually (eventually_limR hb _)
    have h3 := (tendsto_sym_gt hV.src hx x₀).eventually
      ((nhdsWithin_mono _ fun _ h => ne_of_gt h) (eventually_notMem hS _))
    obtain ⟨y, h1, h2, h3, h4⟩ := (h1.and (h2.and (h3.and (nhdsWithin_le_nhds (hnear hx))))).exists
    rw [← h1.2, ← h2.2, hval y h4 h3]
  have hz : ∀ {G : ℂ → ℂ}, Sym 1 G → ∀ {x : ℝ}, |x| < 1 → ((G x).re = 0 ↔ x = 0) := by
    intro G hG x hx
    constructor
    · intro h
      refine hG.strictMono.injOn (show |x| < 1 from hx) (show |(0 : ℝ)| < 1 by simp) ?_
      show (G x).re = (G ((0 : ℝ) : ℂ)).re
      rw [h, Complex.ofReal_zero, hG.zero, Complex.zero_re]
    · rintro rfl
      rw [Complex.ofReal_zero, hG.zero, Complex.zero_re]
  intro x hx
  have hm : (F x).re ∈ (b.word k y₀ 0).marks ↔ (K x).re ∈ (b'.word k x₀ 0).marks := by
    rw [word_marks hb, word_marks hb', hL x hx, hR x hx, hz hV.src hx, hz hV.tgt hx]
  refine ⟨hm, fun h => ?_⟩
  rw [word_heights hk hb y₀ 0 h, word_heights hk hb' x₀ 0 fun h' => h (hm.2 h'), hR x hx]

/-- The curve, read from the root `x₀`, stays in the half-plane with the ray beyond `e`. -/
def Stay (s : Side) (d : ℝ) (c : Curve) : Prop :=
  (∀ t ∈ Ico (0 : ℝ) 1, ∃ z : ℂ, z + (d : ℂ) ∈ openSide s ∧ c.run t = pt z) ∧
    (c.run 1 = pole ∨ ∃ z : ℂ, z + (d : ℂ) ∈ openSide s ∧ c.run 1 = pt z)

theorem aff_undo (y : ℝ) (p : Sph) : aff 1 y (aff 1 (-y) p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show aff 1 y (aff 1 (-y) (pt z)) = pt z
    rw [N17_2Chart.aff_pt, N17_2Chart.aff_pt]
    congr 1
    push_cast
    ring

/-- **A curve that avoids the images of the points off the window stays in the window.** -/
theorem stay_target {ψ : SphereMap} (hψ : Emb ψ) {x₀ y₀ : ℝ} {K F : ℂ → ℂ} (hV : View ψ x₀ y₀ K F)
    {s : Side} {d : ℝ} (hsurj : ∀ z : ℂ, z + (d : ℂ) ∈ openSide s →
      ∃ y ∈ ball (0 : ℂ) 1, 0 ≤ y.im ∧ K y = z) {c : Curve} (hc : Line c)
    (hav : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y : ℝ, s.sign * (y + d) ≤ 0 → c.run t ≠ rel ψ x₀ y₀ (realPt y)) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∃ z ∈ ball (0 : ℂ) 1, c.run t = pt (F z) := by
  set W : Set Sph := pt '' (F '' ball 0 1) with hW
  have hFo : IsOpen (F '' ball (0 : ℂ) 1) := by
    have h1 : AnalyticOnNhd ℂ F (ball 0 1) := hV.tgt.diff.analyticOnNhd isOpen_ball
    rcases h1.is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨w, hw⟩ | h
    · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have h2 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := Sym.mem_ball_real.2 (by norm_num [abs_of_pos])
      have h3 := hV.tgt.inj h0 h2 ((hw _ h0).trans (hw _ h2).symm)
      norm_num at h3
    · exact h _ subset_rfl isOpen_ball
  have hWo : IsOpen W := OnePoint.isOpenEmbedding_coe.isOpenMap _ hFo
  set C : Set Sph := rel ψ x₀ y₀ '' closure half with hC
  have hE := emb_rel hψ x₀ y₀
  have hCc : IsClosed C := (isClosed_closure.isCompact.image_of_continuousOn hE.cont).isClosed
  have hrun : ContinuousOn c.run (Ico (0 : ℝ) 1) := (continuousOn_runI c).mono Ico_subset_Icc_self
  have hsub : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∈ closure half := fun t ht => hc.sub ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  have hWC : ∀ t ∈ Ico (0 : ℝ) 1, (c.run t ∈ W ↔ c.run t ∈ C) := by
    intro t ht
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hz'⟩
      obtain ⟨y, hy, hyi, hyF⟩ := upper_of_mem hV.tgt hz (by rw [hz']; exact hsub t ht)
      refine ⟨pt (K y), pt_mem_closed (hV.src.nonneg hy hyi), ?_⟩
      rw [rel_view hV hy hyi, hyF, hz']
    · rintro ⟨p, hp, hp'⟩
      have hreal : ∀ y : ℝ, p = realPt y → 0 < s.sign * (y + d) := fun y hy => by
        by_contra hn
        exact hav t ht y (not_lt.1 hn) (by rw [← hy, hp'])
      obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, z + (d : ℂ) ∈ openSide s ∧ p = pt z := by
        rcases N7_3Fin.closed_cases hp with h | rfl | ⟨y, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := h
          exact ⟨z, .inl (by simpa using (show 0 < z.im from hz)), rfl⟩
        · exact absurd (by rw [← hp', hE.inf]) (hc.alive t ht)
        · exact ⟨y, .inr ⟨by simp, by simpa using hreal y rfl⟩, rfl⟩
      obtain ⟨y, hy, hyi, rfl⟩ := hsurj z hz
      exact ⟨_, ⟨y, hy, rfl⟩, by rw [← hp', rel_view hV hy hyi]⟩
  have hpre : IsPreconnected (c.run '' Ico (0 : ℝ) 1) := isPreconnected_Ico.image _ hrun
  have h0 : c.run 0 ∈ W := by
    rw [hc.zero]
    exact ⟨_, ⟨0, mem_ball_self one_pos, hV.tgt.zero⟩, rfl⟩
  have hall : c.run '' Ico (0 : ℝ) 1 ⊆ W := by
    by_contra hn
    obtain ⟨_, ⟨t, ht, rfl⟩, htW⟩ := not_subset.1 hn
    obtain ⟨_, ⟨r, hr, rfl⟩, hrW, hrC⟩ := hpre W Cᶜ hWo hCc.isOpen_compl
      (by
        rintro _ ⟨r, hr, rfl⟩
        by_cases h : c.run r ∈ W
        · exact .inl h
        · exact .inr fun h' => h ((hWC r hr).2 h'))
      ⟨_, ⟨0, ⟨le_rfl, one_pos⟩, rfl⟩, h0⟩ ⟨_, ⟨t, ht, rfl⟩, fun h' => htW ((hWC t ht).2 h')⟩
    exact hrC ((hWC r hr).1 hrW)
  intro t ht
  obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hall ⟨t, ht, rfl⟩
  exact ⟨z, hz, hz'.symm⟩

/-- **The comparison of two lines.** -/
theorem line_eq {k : ℝ} (hk : ordinary k) (h41 : Local41 k) {b b' : Steps} (hb : b.valid)
    (hb' : b'.valid) {x₀ y₀ e : ℝ} (hw : (b.word k y₀ 0).ready) (hv : (b'.word k x₀ 0).ready)
    {ψ : SphereMap} (hψ : Emb ψ) {s : Side} (he : 0 < s.sign * (x₀ - e))
    (hreal : ∀ y : ℝ, 0 < s.sign * (y - e) → ∃ v, ψ (realPt y) = realPt v)
    (h0 : ψ (realPt x₀) = realPt y₀) {S : Set ℝ} (hS : S.Finite)
    (hmat : ∀ y ∉ S, 0 < s.sign * (y - e) → ∀ v : ℝ, ψ (realPt y) = realPt v → b'.value y = b.value v)
    {a : ℂ → ℝ} (hl : Lift IGBlueprint.H (localCoord ψ) a)
    (ha0 : Tendsto a (𝓝[IGBlueprint.H] (x₀ : ℂ)) (𝓝 0)) (Φ : Fam k (b.word k y₀ 0))
    {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'} {h : Ω' → HField}
    (hg : AEMeasurable (fun ω => shiftField x₀ (readField k (localCoord ψ) a (h ω))) μ)
    (hlaw : μ.map (fun ω => shiftField x₀ (readField k (localCoord ψ) a (h ω))) =
      (b'.word k x₀ 0).field k)
    (hgood : ∀ᵐ ω ∂μ, Φ.good (shiftField y₀ (h ω)) ∧
      Line (graphPath k (b.word k y₀ 0) (shiftField y₀ (h ω)))) :
    ∀ᵐ ω ∂μ,
      let c := graphPath k (b'.word k x₀ 0) (shiftField x₀ (readField k (localCoord ψ) a (h ω)))
      let d := graphPath k (b.word k y₀ 0) (shiftField y₀ (h ω))
      Line c ∧ (c.Simple → Stay s (x₀ - e) c → d = c.map (rel ψ x₀ y₀)) ∧
        (d.Simple → d.run 1 = pole →
          (∀ t ∈ Ico (0 : ℝ) 1, ∀ y : ℝ, s.sign * (y - e) ≤ 0 → aff 1 y₀ (d.run t) ≠ ψ (realPt y)) →
          d = c.map (rel ψ x₀ y₀)) := by
  set ρ := s.sign * (x₀ - e) with hρ
  have hs2 : s.sign * s.sign = 1 := N5_2Fin.sign_sq s
  have hρe : s.sign * ρ = x₀ - e := by rw [hρ, ← mul_assoc, hs2, one_mul]
  have hK : Sym 1 (koe s.sign ρ) := sym_koe hs2 he
  have hin : ∀ x : ℝ, |x| < 1 → 0 < s.sign * ((koe s.sign ρ x).re + x₀ - e) := by
    intro x hx
    have h1 := koe_mem (s := s) he (Sym.mem_ball_real.2 hx) (by simp)
    rw [hρe, hK.real_eq hx, ← Complex.ofReal_add] at h1
    rcases h1 with h1 | ⟨-, h1⟩
    · simp at h1
    · rw [Complex.ofReal_re] at h1
      convert h1 using 2
      ring
  obtain ⟨F, hV⟩ := exists_view hψ hK h0 fun x hx => hreal _ (hin x hx)
  have hfit : Fits k (koe s.sign ρ) F (b'.word k x₀ 0) (b.word k y₀ 0) :=
    fits_steps hk.1 hb hb' hV hS fun x hx hxS v hxv => hmat _ hxS (hin x hx) v hxv
  have h1 := track hk.1 h41 hw hv hψ hl ha0 hV hfit Φ hg hlaw (hgood.mono fun _ h => h.1)
  have h2 : ∀ᵐ ω ∂μ, Line (graphPath k (b'.word k x₀ 0)
      (shiftField x₀ (readField k (localCoord ψ) a (h ω)))) := by
    have h := ae_line hk hv
    rw [← hlaw] at h
    exact ae_of_ae_map hg h
  have hsurj : ∀ z : ℂ, z + ((x₀ - e : ℝ) : ℂ) ∈ openSide s →
      ∃ y ∈ ball (0 : ℂ) 1, 0 ≤ y.im ∧ koe s.sign ρ y = z := by
    intro z hz
    obtain ⟨y, hy1, hy2, hy3⟩ := koe_surj hs2 he hz
    rw [hρe] at hy3
    exact ⟨y, hy1, hy2, add_right_cancel hy3⟩
  filter_upwards [h1, h2, hgood] with ω h1 h2 h3
  obtain ⟨g1, g2⟩ := eq_of_steps_iff hψ hV h2 h3.2 h1
  refine ⟨h2, fun hs hc => g1 hs ⟨fun t ht => ?_, ?_⟩, fun hs h1' hd => g2 hs ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hc.1 t ht
    obtain ⟨y, hy, -, rfl⟩ := hsurj z hz
    exact ⟨y, hy, hz'⟩
  · rcases hc.2 with h | ⟨z, hz, hz'⟩
    · exact .inl h
    · obtain ⟨y, hy, -, rfl⟩ := hsurj z hz
      exact .inr ⟨y, hy, hz'⟩
  · refine ⟨?_, .inl h1'⟩
    refine stay_target hψ hV (s := s) (d := x₀ - e) hsurj h3.2 fun t ht y hy => ?_
    intro h5
    refine hd t ht (y + x₀) (by convert hy using 2; ring) ?_
    rw [h5]
    show aff 1 y₀ (aff 1 (-y₀) (ψ (aff 1 x₀ (realPt y)))) = _
    rw [N7_3Fin.aff_realPt, one_mul, aff_undo]

end IGBlueprint.Lib.N7_4Fin
