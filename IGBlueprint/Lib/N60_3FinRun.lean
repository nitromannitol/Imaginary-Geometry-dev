import IGBlueprint.Lib.N60_3FinDefs
import IGBlueprint.Lib.N60_1FinRun

/-!
# Node 60.3: a boundary chart runs along the arc of a pocket, also over the real line

`pocket_runs`: as `N60_1Fin.runs_along`, but the boundary values may lie on the real line or be the end of the walk. `M` is conformal from
the half-disc at the real point `x` into the pocket `p`, and `ψ ∘ M = Φ`, where `ψ` and `Φ` are continuous up to the boundary. In the chart
of the pocket and after the real map `w ↦ 1/(σ-w)` the boundary values are in a bounded interval; its ends are the two ends of the arc. By
reflection the boundary map is open, so it does not take the ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good arc_real_lt chart_inj)

/-- The real map `w ↦ 1/(σ-w)` of the sphere without `σ`. -/
def kap (σ : ℝ) (q : Sph) : ℂ := q.elim 0 fun w => 1 / (σ - w)

theorem kap_pole (σ : ℝ) : kap σ pole = 0 := rfl
theorem kap_pt (σ : ℝ) (w : ℂ) : kap σ (pt w) = 1 / (σ - w) := rfl

theorem kap_cont {σ : ℝ} {q : Sph} (hq : q ≠ realPt σ) : ContinuousAt (kap σ) q := by
  induction q using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty']
    show Tendsto (fun w : ℂ => 1 / ((σ : ℂ) - w)) (coclosedCompact ℂ) (𝓝 0)
    rw [coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun w : ℂ => (σ : ℂ) - w) (cocompact ℂ) (cocompact ℂ) :=
      (Homeomorph.subLeft (σ : ℂ)).isClosedEmbedding.tendsto_cocompact
    rw [← Metric.cobounded_eq_cocompact] at h1 ⊢
    simp only [one_div]
    exact (tendsto_inv₀_cobounded (α := ℂ)).comp h1
  | coe w =>
    rw [OnePoint.continuousAt_coe]
    have h1 : (σ : ℂ) - w ≠ 0 := fun h => hq (by rw [sub_eq_zero] at h; show (w : Sph) = pt (σ : ℂ); rw [h]; rfl)
    show ContinuousAt (fun w : ℂ => 1 / ((σ : ℂ) - w)) w
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1

theorem kap_im {σ : ℝ} {w : ℂ} (hw : 0 < w.im) : 0 < (1 / ((σ : ℂ) - w)).im := by
  have h1 : (σ : ℂ) - w ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [one_div, Complex.inv_im]
  refine div_pos ?_ (Complex.normSq_pos.2 h1)
  simp [hw]

theorem sq_sign (s : Side) : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]

theorem pocket_runs {c : Curve} (hc : Good c) {p : Pocket} (hp : p.ofChord c) {Φ ψ : SphereMap} {M : ℂ → Sph} {x δ : ℝ} (hδ : 0 < δ)
    (hψ : ContinuousOn ψ (closure half)) (hΦ : ContinuousOn (fun z : ℂ => Φ (pt z)) (closure H ∩ ball (x : ℂ) δ))
    (hM : ∀ z ∈ H ∩ ball (x : ℂ) δ, M z ∈ onSphere p.dom ∧ ψ (M z) = Φ (pt z)) (hMi : InjOn M (H ∩ ball (x : ℂ) δ))
    (hMd : DifferentiableOn ℂ (fun z => value (M z)) (H ∩ ball (x : ℂ) δ))
    (hbd : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ → ∀ ζ ∈ closure half, ψ ζ = Φ (realPt y) → ζ ∉ onSphere p.dom ∧ ζ ∉ p.base) :
    ∃ τ : ℝ → ℝ, (∀ y ∈ Ioo (x - δ) (x + δ), τ y ∈ Ioo p.first p.last ∧ ψ (c.run (τ y)) = Φ (realPt y)) ∧
      StrictAntiOn (fun y => p.side.sign * τ y) (Ioo (x - δ) (x + δ)) := by
  set B := ball (x : ℂ) δ with hB
  set σ := p.side.sign with hσ
  have hσs : σ = 1 ∨ σ = -1 := sq_sign _
  have hst : StripChart p.chart (onSphere p.dom) (c.run p.first) (c.run p.last) := hp.2.2.2.2.1
  have hφc : ContinuousOn p.chart (closure half) := hst.1.1.2
  have hφi : InjOn p.chart (closure half) := hst.2
  have hK : IsCompact (closure (half : Set Sph)) := isClosed_closure.isCompact
  set J := InverseOn p.chart (closure half) with hJ
  have hJc : ContinuousOn J (p.chart '' closure half) := N14_1.continuousOn_inverseOn hK hφc hφi
  have himg := N6_6Branch.closed_image hp
  have hJs : ∀ q ∈ p.chart '' closure half, J q ∈ closure half ∧ p.chart (J q) = q := fun q hq => N14_1.inverseOn_spec hq
  have hdcl : closure (onSphere p.dom) ⊆ closure half := closure_mono ((N6_6Region.dom_in hp).trans sdiff_subset)
  have hhalf : ∀ z ∈ H ∩ B, ∃ w ∈ H, J (M z) = pt w ∧ p.chart (pt w) = M z := by
    intro z hz
    have h1 := (hM z hz).1
    rw [← N9_8.image_half hp] at h1
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h1
    exact ⟨w, hw, by rw [← e, hJ, N6_4Fin.inverseOn_eq hφi (subset_closure ⟨w, hw, rfl⟩)], e⟩
  choose! W hW hWJ hWc using hhalf
  set f : ℂ → ℂ := fun z => kap σ (J (M z)) with hf
  have hfW : ∀ z ∈ H ∩ B, f z = 1 / ((σ : ℂ) - W z) := fun z hz => by rw [hf]; simp only [hWJ z hz, kap_pt]
  have hWn : ∀ z ∈ H ∩ B, (σ : ℂ) - W z ≠ 0 := fun z hz h => by
    have h1 := congrArg Complex.im h
    have h2 : 0 < (W z).im := hW z hz
    simp at h1; linarith
  have hfH : MapsTo f (H ∩ B) H := fun z hz => by rw [hfW z hz]; exact kap_im (hW z hz)
  have hfi : InjOn f (H ∩ B) := fun z hz w hw e => by
    rw [hfW z hz, hfW w hw, one_div, one_div, inv_inj] at e
    refine hMi hz hw ?_
    rw [← hWc z hz, ← hWc w hw, sub_right_injective e]
  have hfd : DifferentiableOn ℂ f (H ∩ B) := by
    have hcf := N17_2Chart.conformal (N6_4Fin.pole_dom hp) hst
    have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hcf
    have hmap : ∀ z ∈ H ∩ B, pt (value (M z)) = M z ∧ value (M z) ∈ pt ⁻¹' onSphere p.dom := fun z hz => by
      obtain ⟨v, hv, e⟩ := (hM z hz).1
      rw [← e]; exact ⟨rfl, ⟨v, hv, rfl⟩⟩
    have hWd : DifferentiableOn ℂ W (H ∩ B) := by
      refine (hinv.1.comp hMd fun z hz => (hmap z hz).2).congr fun z hz => ?_
      have hz' : value (M z) ∈ localCoord p.chart '' H := hcf.2.surjOn (hmap z hz).2
      have h1 := Function.invFunOn_mem hz'
      have h2 := Function.invFunOn_eq hz'
      have h3 := N17_2Chart.chart_pt (N6_4Fin.pole_dom hp) hst (z := Function.invFunOn (localCoord p.chart) H (value (M z))) h1
      rw [h2, (hmap z hz).1] at h3
      exact OnePoint.coe_injective (hφi (subset_closure ⟨_, hW z hz, rfl⟩) (subset_closure ⟨_, h1, rfl⟩) ((hWc z hz).trans h3.symm))
    exact ((differentiableOn_const _).div ((differentiableOn_const _).sub hWd) hWn).congr hfW
  -- the boundary values along an ultrafilter
  have hlim : ∀ y : ℝ, (y : ℂ) ∈ B → ∀ 𝓤 : Ultrafilter ℂ, (𝓤 : Filter ℂ) ≤ 𝓝[B ∩ H] (y : ℂ) →
      ∃ q ∈ closure half, Tendsto f 𝓤 (𝓝 (kap σ q)) ∧ ψ (p.chart q) = Φ (realPt y) ∧
        (q = pole ∨ q = pt 0 ∨ ∃ r ∈ p.side.opp.ray, q = realPt r) := by
    intro y hy 𝓤 h𝓤
    have hmem : ∀ᶠ z in (𝓤 : Filter ℂ), z ∈ H ∩ B := by
      rw [inter_comm]; exact h𝓤 self_mem_nhdsWithin
    have hin : ∀ᶠ z in (𝓤 : Filter ℂ), M z ∈ closure (onSphere p.dom) := hmem.mono fun z hz => subset_closure (hM z hz).1
    obtain ⟨ζ, hζ, hζ'⟩ := isClosed_closure.isCompact.ultrafilter_le_nhds (𝓤.map M) (tendsto_principal.2 hin)
    have h1 : Tendsto M 𝓤 (𝓝 ζ) := hζ'
    have h2 : Tendsto M 𝓤 (𝓝[closure (onSphere p.dom)] ζ) := tendsto_nhdsWithin_iff.2 ⟨h1, hin⟩
    have h3 : Tendsto (fun z => ψ (M z)) 𝓤 (𝓝 (ψ ζ)) :=
      (hψ ζ (hdcl hζ)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hin.mono fun z hz => hdcl hz⟩)
    have h4 : Tendsto (fun z : ℂ => Φ (pt z)) 𝓤 (𝓝 (Φ (realPt y))) := by
      refine (hΦ y ⟨N60_1Fin.real_mem_half y, hy⟩).tendsto.mono_left (h𝓤.trans (nhdsWithin_mono _ ?_))
      rw [inter_comm]; exact inter_subset_inter_left _ subset_closure
    have h5 : ψ ζ = Φ (realPt y) := tendsto_nhds_unique (h3.congr' (hmem.mono fun z hz => (hM z hz).2)) h4
    have hζi : ζ ∈ p.chart '' closure half := himg ▸ hζ
    obtain ⟨hq, hqe⟩ := hJs ζ hζi
    obtain ⟨hn1, hn2⟩ := hbd y hy ζ (hdcl hζ) h5
    have hcase : J ζ = pole ∨ J ζ = pt 0 ∨ ∃ r ∈ p.side.opp.ray, J ζ = realPt r := by
      rcases N5_2Fin.closure_half_cases' hq with h | h | ⟨r, h⟩
      · exact absurd (by rw [← N9_8.image_half hp, ← hqe]; exact mem_image_of_mem _ h) hn1
      · exact Or.inl h
      · by_cases hr : r = 0
        · right; left; rw [h, hr, N7_3Fin.realPt_zero]
        · rcases N4_5H.ray_cases p.side hr with h' | h'
          · refine absurd ?_ hn2
            rw [← hqe, h]; exact ⟨_, ⟨r, h', rfl⟩, rfl⟩
          · exact Or.inr (Or.inr ⟨r, h', h⟩)
    have hns : J ζ ≠ realPt σ := by
      rintro h
      rcases hcase with e | e | ⟨r, hr, e⟩
      · rw [h] at e; exact OnePoint.coe_ne_infty _ e
      · rw [h, ← N7_3Fin.realPt_zero] at e
        have := N9_8.realPt_injective e
        rcases hσs with h' | h' <;> rw [h'] at this <;> norm_num at this
      · rw [h] at e
        have h6 := N9_8.realPt_injective e
        have h7 : 0 < p.side.opp.sign * r := hr
        rw [N6_6.opp_sign, ← h6] at h7
        rcases hσs with h' | h' <;> rw [← hσ, h'] at h7 <;> norm_num at h7
    refine ⟨J ζ, hq, ?_, by rw [hqe, h5], hcase⟩
    have h6 : Tendsto (fun z => J (M z)) 𝓤 (𝓝 (J ζ)) := by
      refine (hJc ζ hζi).tendsto.comp ?_
      rw [himg]; exact h2
    exact (kap_cont hns).tendsto.comp h6
  have hval : ∀ q : Sph, (q = pole ∨ q = pt 0 ∨ ∃ r ∈ p.side.opp.ray, q = realPt r) → ∃ g : ℝ, kap σ q = (g : ℂ) ∧ σ * g ∈ Icc (0 : ℝ) 1 := by
    rintro q (rfl | rfl | ⟨r, hr, rfl⟩)
    · exact ⟨0, by rw [kap_pole]; simp, by simp⟩
    · refine ⟨1 / σ, by rw [kap_pt]; simp, ?_⟩
      rcases hσs with h | h <;> rw [h] <;> norm_num
    · refine ⟨1 / (σ - r), by show 1 / ((σ : ℂ) - ((r : ℝ) : ℂ)) = _; push_cast; ring, ?_⟩
      have h7 : 0 < p.side.opp.sign * r := hr
      rw [N6_6.opp_sign, ← hσ] at h7
      rcases hσs with h | h <;> rw [h] at h7 ⊢
      · have h8 : 0 < 1 - r := by linarith
        exact ⟨by positivity, by rw [one_mul, div_le_one h8]; linarith⟩
      · have h8 : 0 < 1 + r := by linarith
        have h9 : -1 * (1 / (-1 - r)) = 1 / (1 + r) := by
          rw [show (-1 : ℝ) - r = -(1 + r) by ring, one_div_neg_eq_neg_one_div]; ring
        rw [h9]
        exact ⟨by positivity, by rw [div_le_one h8]; linarith⟩
  obtain ⟨G, hG, hGe⟩ := N27_1Fin.exists_flat_ext (φ := f) hδ hfd hfi hfH fun t ht => by
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝓤 h𝓤 => ?_
    obtain ⟨q, -, h1, -, h2⟩ := hlim t ht 𝓤 h𝓤
    obtain ⟨g, hg, -⟩ := hval q h2
    have h3 := (Complex.continuous_im.tendsto _).comp h1
    rwa [hg, Complex.ofReal_im] at h3
  have hball : ∀ y : ℝ, (y : ℂ) ∈ B ↔ y ∈ Ioo (x - δ) (x + δ) := fun y => by
    rw [hB, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  -- one point of the boundary
  have hpt : ∀ y : ℝ, (y : ℂ) ∈ B → ∃ q ∈ closure half, G y = kap σ q ∧ ψ (p.chart q) = Φ (realPt y) ∧
      (q = pole ∨ q = pt 0 ∨ ∃ r ∈ p.side.opp.ray, q = realPt r) := by
    intro y hy
    have h2 : (𝓝[B ∩ H] (y : ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (isOpen_ball.inter_closure ⟨hy, N60_1Fin.real_mem_half y⟩)
    obtain ⟨q, hq, h3, h4, h5⟩ := hlim y hy (Ultrafilter.of (𝓝[B ∩ H] (y : ℂ))) (Ultrafilter.of_le _)
    refine ⟨q, hq, tendsto_nhds_unique (f := G) ?_ (h3.congr' ?_), h4, h5⟩
    · exact (hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)).tendsto.mono_left
        ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)
    · refine (Ultrafilter.of_le _) (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
      exact (hGe ⟨hz.2, hz.1⟩).symm
  have hmono : StrictMonoOn (fun y : ℝ => (G y).re) (Ioo (x - δ) (x + δ)) := by
    have hder : ∀ y : ℝ, (y : ℂ) ∈ B → HasDerivAt (fun y : ℝ => (G y).re) (deriv G y).re y := fun y hy =>
      ((hG.diff.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt).real_of_complex
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun y hy => (hder y ((hball y).2 hy)).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioo] at hy
    rw [(hder y ((hball y).2 hy)).deriv]
    exact (hG.pos y ((hball y).2 hy)).2
  have hbox : ∀ y ∈ Ioo (x - δ) (x + δ), σ * (G y).re ∈ Icc (0 : ℝ) 1 := fun y hy => by
    obtain ⟨q, -, h1, -, h2⟩ := hpt y ((hball y).2 hy)
    obtain ⟨g, hg, hg'⟩ := hval q h2
    rw [h1, hg]; simpa using hg'
  have hopen : ∀ y ∈ Ioo (x - δ) (x + δ), σ * (G y).re ∈ Ioo (0 : ℝ) 1 := fun y hy => by
    obtain ⟨a, ha⟩ := exists_between hy.1
    obtain ⟨b, hb⟩ := exists_between hy.2
    have ha' : a ∈ Ioo (x - δ) (x + δ) := ⟨ha.1, ha.2.trans hy.2⟩
    have hb' : b ∈ Ioo (x - δ) (x + δ) := ⟨hy.1.trans hb.1, hb.2⟩
    have h1 := hmono ha' hy ha.2
    have h2 := hmono hy hb' hb.1
    have h3 := hbox a ha'
    have h4 := hbox b hb'
    simp only at h1 h2
    rcases hσs with h | h <;> rw [h] at h3 h4 ⊢ <;> constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hfin : ∀ y ∈ Ioo (x - δ) (x + δ), ∃ r ∈ p.side.opp.ray, ∃ t ∈ Ioo p.first p.last, p.chart (realPt r) = c.run t ∧
      ψ (c.run t) = Φ (realPt y) ∧ σ * (G y).re = 1 / (1 + |r|) := by
    intro y hy
    obtain ⟨q, hq, h1, h2, h3⟩ := hpt y ((hball y).2 hy)
    have h4 := hopen y hy
    rcases h3 with rfl | rfl | ⟨r, hr, rfl⟩
    · rw [h1, kap_pole] at h4; simp at h4
    · rw [h1, kap_pt] at h4
      rcases hσs with h | h <;> rw [h] at h4 <;> norm_num at h4
    · have h7 : 0 < p.side.opp.sign * r := hr
      rw [N6_6.opp_sign, ← hσ] at h7
      have h5 : p.chart (realPt r) ∈ closure (onSphere p.dom) := himg ▸ mem_image_of_mem _ hq
      have h6 := hbd y ((hball y).2 hy) _ (hdcl h5) h2
      obtain ⟨t, ht, e⟩ : p.chart (realPt r) ∈ c.run '' Icc p.first p.last := by
        rcases N6_6Region.closed_cases hp h5 with h | h | h
        exacts [absurd h h6.1, absurd h h6.2, h]
      have hr0 : r ≠ 0 := fun h => by rw [h] at h7; simp at h7
      have ht' : t ∈ Ioo p.first p.last := by
        refine ⟨lt_of_le_of_ne ht.1 fun h => hr0 ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
        · rw [← h, ← hst.1.2.1] at e
          have := hφi N5_3Fin.zero_half hq e
          rw [← N7_3Fin.realPt_zero] at this
          exact (N9_8.realPt_injective this).symm
        · rw [h, ← hst.1.2.2] at e
          exact OnePoint.infty_ne_coe _ (hφi N17_2Chart.pole_mem hq e)
      refine ⟨r, hr, t, ht', e.symm, e ▸ h2, ?_⟩
      have h8 : kap σ (realPt r) = ((1 / (σ - r) : ℝ) : ℂ) := by
        show 1 / ((σ : ℂ) - ((r : ℝ) : ℂ)) = _; push_cast; ring
      rw [h1, h8, Complex.ofReal_re]
      rcases hσs with h | h <;> rw [h] at h7 ⊢
      · rw [abs_of_neg (by linarith)]; ring
      · rw [abs_of_pos (by linarith), show (-1 : ℝ) - r = -(1 + r) by ring, one_div_neg_eq_neg_one_div]; ring
  choose! r hr τ hτ e1 e2 e3 using hfin
  refine ⟨τ, fun y hy => ⟨hτ y hy, e2 y hy⟩, fun y hy y' hy' hyy => ?_⟩
  have h1 := hmono hy hy' hyy
  simp only at h1 ⊢
  have key : ∀ a ∈ Ioo (x - δ) (x + δ), ∀ b ∈ Ioo (x - δ) (x + δ), σ * (G a).re < σ * (G b).re → τ b < τ a := by
    intro a ha b hb hab
    rw [e3 a ha, e3 b hb, one_div_lt_one_div (by positivity) (by positivity)] at hab
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h | h
    · have := arc_real_lt hc hp (hτ a ha) (hτ b hb) h (hr a ha) (hr b hb) (e1 a ha) (e1 b hb)
      linarith
    · have h3 : p.chart (realPt (r a)) = p.chart (realPt (r b)) := by rw [e1 a ha, e1 b hb, h]
      have h4 := N9_8.realPt_injective (hφi (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) h3)
      rw [h4] at hab; exact lt_irrefl _ hab
  rcases hσs with h | h <;> rw [h] at key ⊢
  · have := key y hy y' hy' (by linarith); linarith
  · have := key y' hy' y hy (by linarith); linarith

end IGBlueprint.Lib.N60_3Fin
