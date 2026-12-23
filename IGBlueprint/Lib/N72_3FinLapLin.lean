import IGBlueprint.Lib.N40_4FinCmp
import IGBlueprint.Lib.N40_4FinPrt
import IGBlueprint.Lib.N53_2FinOri
import IGBlueprint.Lib.N69_1FinOri

/-!
# Node 72.3: conformal maps along a proper line

* `exists_strip`: the region between a proper line `f` with `|im f| < 1` and the horizontal line at the height `1` is a lens whose right bank is `f`, in
  its order.
* `orient_up`: **orientation**. A conformal map of the upper half-plane into the upper side of a proper line, whose boundary values on an interval run on the line, runs there
  in the order of the line. `orient_down`: into the lower side, it runs against the order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N72_3Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK exists_walls)
open IGBlueprint.Lib.N48_2Fin (Along exists_ivl)

/-! ### The horizontal line -/

theorem hor_line (h : ℝ) : ProperLine fun t : ℝ => (t : ℂ) + h * Complex.I := by
  refine ⟨by fun_prop, fun s t e => ?_, ?_, ?_⟩
  · exact Complex.ofReal_injective (add_right_cancel e)
  · refine tendsto_id.congr fun t => ?_
    simp
  · refine tendsto_id.congr fun t => ?_
    simp

theorem hor_down (h : ℝ) : downSet (fun t : ℝ => (t : ℂ) + h * Complex.I) = {z | z.im < h} := by
  have hi : ∀ t : ℝ, ((t : ℂ) + h * Complex.I).im = h := fun t => by simp
  have hl := hor_line h
  apply Subset.antisymm
  · intro z hz
    by_contra hn
    have hn : h ≤ z.im := not_lt.1 hn
    rcases hn.eq_or_lt with e | e
    · refine (range_notMem_sides hl z.re).2 ?_
      have : ((z.re : ℝ) : ℂ) + h * Complex.I = z := by rw [e]; exact Complex.re_add_im z
      show ((z.re : ℝ) : ℂ) + h * Complex.I ∈ _
      rwa [this]
    · have h1 := (N53_2Fin.strip_sides hl (a := h - 1) (b := z.im) fun t => ⟨by rw [hi]; linarith, by rw [hi]; exact e⟩).2 (show z.im ≤ z.im from le_rfl)
      exact Set.disjoint_left.1 hl.sides.2.2.1 h1 hz
  · intro z hz
    exact (N53_2Fin.strip_sides hl (a := z.im) (b := h + 1) fun t => ⟨by rw [hi]; exact hz, by rw [hi]; linarith⟩).1 (show z.im ≤ z.im from le_rfl)

/-! ### The strip above a line -/

/-- **The lens between a proper line and a horizontal line.** -/
theorem exists_strip {f : ℝ → ℂ} (hf : ProperLine f) (hb : ∀ t, |(f t).im| < 1) : ∃ l : Lens, l.valid ∧ LiftOK l ∧
    points l.dom = {z | z ∈ upSet f ∧ z.im < 1} ∧ ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioi 0) ∧ (∀ x > 0, l.liftMap ((x : ℝ) : ℂ) = f (τ x)) ∧
      ∀ s, ∃ x > 0, τ x = s := by
  set g : ℝ → ℂ := fun t => (t : ℂ) + (1 : ℝ) * Complex.I with hg'
  have hg : ProperLine g := hor_line 1
  have hgi : ∀ t, (g t).im = 1 := fun t => by simp [hg']
  have hd := N29_2.properLine_deck hf 1
  have hpi := Real.pi_gt_three
  have hdi : ∀ t, ((deck 1 ∘ f) t).im = (f t).im + 2 * π := fun t => by
    simp [deck, fullTurn]
  have hfg : Below f g := below_of_up hf hg (by
    rintro _ ⟨t, rfl⟩
    exact subset_closure ((N53_2Fin.strip_sides hf (a := -1) (b := 1) fun t => abs_lt.1 (hb t)).2 (hgi t).ge))
  have hgd : Below g (deck 1 ∘ f) := below_of_down hg hd (by
    rintro _ ⟨t, rfl⟩
    refine subset_closure ((N53_2Fin.strip_sides hd (a := 1) (b := 2 * π + 1) fun t => ?_).1 (hgi t).le)
    rw [hdi]; have := abs_lt.1 (hb t); constructor <;> linarith)
  have hZ : range f ∩ range g = ∅ := by
    ext z
    refine ⟨?_, fun h => h.elim⟩
    rintro ⟨⟨t, rfl⟩, ⟨s, e⟩⟩
    have h1 := hgi s
    rw [e] at h1
    have := abs_lt.1 (hb t); linarith
  have hgap : Gap f g = {z | z ∈ upSet f ∧ z.im < 1} := by
    unfold Gap; rw [hg', hor_down 1]; rfl
  obtain ⟨z, hz⟩ : (Gap f g).Nonempty := by
    obtain ⟨z, h1, h2⟩ := _root_.mem_closure_iff.1 (hf.subset_closure_sides ⟨0, rfl⟩).1 {z | z.im < 1}
      (isOpen_lt Complex.continuous_im continuous_const) (abs_lt.1 (hb 0)).2
    exact ⟨z, by rw [hgap]; exact ⟨h2, h1⟩⟩
  obtain ⟨s₀, s₁, t₀, t₁, h, hin, ht⟩ := exists_cell hf hg hfg hz
  obtain ⟨rfl, rfl, rfl, rfl⟩ := N40_4Fin.cell_full h hf hg hZ
  obtain ⟨l, hv, hdm, hen, hex, hr, hl⟩ := N40_4Fin.exists_lens h hf hg hfg hgd hin ht
  have hcomp := h.comp_eq hf hg hfg hin
  have hconn := N40_4Fin.gap_connected hf hg hfg hZ ⟨z, hz⟩
  let a : Passage := ⟨univ, f, fun _ _ => 0, 0⟩
  let c : Passage := ⟨univ, g, fun _ _ => 0, 0⟩
  have hw : l.walls a.packedLine c.packedLine := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hen, hex]; exact (precedes_iff (a := a) hf h.s0I h.s1I).2 h.slt.le
    · rw [hen, hex, h.opening, h.closing]; exact (precedes_iff (a := c) hg h.t0I h.t1I).2 h.tlt.le
    · rw [hen, hex, hr]; exact (between_eq (a := a) hf h.s0I h.s1I h.slt).2
    · rw [hen, hex, hl, h.opening, h.closing]; exact (between_eq (a := c) hg h.t0I h.t1I h.tlt).2
  obtain ⟨hL, τ, σ, hW⟩ := exists_walls (a := a) (c := c) hf hg hv hw
  refine ⟨l, hv, hL, ?_, τ, hW.rm, hW.right, fun s => ?_⟩
  · rw [hdm, ← hcomp, ← hgap]
    exact (connectedComponentIn_subset _ _).antisymm (hconn.isPreconnected.subset_connectedComponentIn hz Subset.rfl)
  · obtain ⟨u, hu, hus⟩ := N29_5Fin.exists_lt s
    have h1 : pt (lineArc f u) ∈ bank l.chart .right := by rw [hr]; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
    have hx0 : 0 < x := N29_7Fin.mem_ray.1.1 hx
    refine ⟨x, hx0, hf.inj ?_⟩
    have h2 := hL.chart (x : ℂ) ⟨N29_7Fin.ofReal_clH _, by simpa using hx0.ne'⟩
    rw [show l.chart (pt (x : ℂ)) = _ from e, lineArc_mid hu, hus] at h2
    have h3 := pk_injective (OnePoint.coe_injective h2)
    exact (hW.right x hx0).symm.trans h3.symm

/-! ### Orientation -/

theorem orient_one {f : ℝ → ℂ} (hf : ProperLine f) (hM : ∀ t, |(f t).im| < 1) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H)
    (hm : MapsTo Φ H (upSet f)) (hb : ∀ w ∈ H, (Φ w).im < 1) {L R : ℝ} {q : ℝ → ℝ}
    (h : ∀ x ∈ Ioo L R, Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (f (q x)))) : StrictMonoOn q (Ioo L R) := by
  obtain ⟨l, hv, hL, hD, τ, ht, hτ, hs⟩ := exists_strip hf hM
  choose r hr0 hr using hs
  obtain ⟨h1, h2⟩ := N69_1Fin.along_tra (q := fun x => r (q x)) hv hL hd hi (fun w hw => by rw [hD]; exact ⟨hm hw, hb w hw⟩)
    fun x hx => ⟨(hr0 _).ne', by rw [hτ _ (hr0 _), hr]; exact h x hx⟩
  obtain ⟨P, _, -, -, h3, h4⟩ := exists_ivl h1
  have h5 : ∀ x ∈ Ioo L R, P x = r (q x) := fun x hx => by
    have : (𝓝[H] (x : ℂ)).NeBot := N43_5Fin.Two.neBot x
    exact Complex.ofReal_injective (tendsto_nhds_unique ((h4 x hx).1.mono_right nhdsWithin_le_nhds) (h2 x hx))
  intro x hx y hy hxy
  have h6 := h3 hx hy hxy
  rw [h5 x hx, h5 y hy] at h6
  have h7 := ht (hr0 _) (hr0 _) h6
  rwa [hr, hr] at h7

theorem mul_line {f : ℝ → ℂ} (hf : ProperLine f) {c : ℝ} (hc : 0 < c) : ProperLine fun t => (c : ℂ) * f t := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine ⟨continuous_const.mul hf.cont, fun s t e => hf.inj (mul_left_cancel₀ hc0 e), ?_, ?_⟩
  · exact (hf.lo.const_mul_atBot hc).congr fun t => by simp
  · exact (hf.hi.const_mul_atTop hc).congr fun t => by simp

theorem neg_line {f : ℝ → ℂ} (hf : ProperLine f) : ProperLine fun t => -f (-t) := by
  refine ⟨(hf.cont.comp continuous_neg).neg, fun s t e => neg_injective (hf.inj (neg_injective e)), ?_, ?_⟩
  · exact (tendsto_neg_atTop_atBot.comp (hf.hi.comp tendsto_neg_atBot_atTop)).congr fun t => by simp
  · exact (tendsto_neg_atBot_atTop.comp (hf.lo.comp tendsto_neg_atTop_atBot)).congr fun t => by simp

/-- The upper side goes to the upper side under a homeomorphism of the plane which takes the line to the line and one high half axis to high points. -/
theorem side_map {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (m : ℂ ≃ₜ ℂ) (hr : m '' range f = range g) {S T : Set ℂ} (hS : N29_1.SidePair f S T)
    (h : (m '' S ∩ upSet g).Nonempty) : m '' S ⊆ upSet g := by
  obtain ⟨ho1, ho2, hd, hc, -⟩ := hg.sides
  obtain ⟨-, -, -, hc'⟩ := hS.props hf
  have hp : IsPreconnected S := by
    obtain ⟨-, -, -, -, p1, p2, -⟩ := hf.sides
    rcases hS with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [p1, p2]
  refine (hp.image m m.continuous.continuousOn).subset_left_of_subset_union ho1 ho2 hd ?_ h
  rw [hc, ← hr, ← image_compl_eq m.bijective, ← hc']
  exact image_mono subset_union_left

theorem mul_up {f : ℝ → ℂ} (hf : ProperLine f) {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ upSet f) : (c : ℂ) * z ∈ upSet fun t => (c : ℂ) * f t := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hg := mul_line hf hc
  obtain ⟨-, -, -, -, -, -, ⟨Y, hY⟩, -⟩ := hf.sides
  obtain ⟨-, -, -, -, -, -, ⟨Y', hY'⟩, -⟩ := hg.sides
  refine side_map hf hg (Homeomorph.mulLeft₀ (c : ℂ) hc0) ?_ (S := upSet f) (T := downSet f) (Or.inl ⟨rfl, rfl⟩) ⟨((c * max Y (Y' / c) : ℝ) : ℂ) * Complex.I, ⟨((max Y (Y' / c) : ℝ) : ℂ) * Complex.I, hY _ (le_max_left _ _), ?_⟩, hY' _ ?_⟩ ⟨z, hz, rfl⟩
  · rw [← range_comp]; rfl
  · show (c : ℂ) * _ = _
    push_cast; ring
  · have := mul_le_mul_of_nonneg_left (le_max_right Y (Y' / c)) hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this

theorem neg_down {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∈ downSet f) : -z ∈ upSet fun t => -f (-t) := by
  have hg := neg_line hf
  obtain ⟨-, -, -, -, -, -, -, ⟨Y, hY⟩⟩ := hf.sides
  obtain ⟨-, -, -, -, -, -, ⟨Y', hY'⟩, -⟩ := hg.sides
  refine side_map hf hg (Homeomorph.neg ℂ) ?_ (S := downSet f) (T := upSet f) (Or.inr ⟨rfl, rfl⟩) ⟨((-min Y (-Y') : ℝ) : ℂ) * Complex.I, ⟨((min Y (-Y') : ℝ) : ℂ) * Complex.I, hY _ (min_le_left _ _), ?_⟩, hY' _ ?_⟩ ⟨z, hz, rfl⟩
  · ext w
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨-t, by simp⟩
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨-t, rfl⟩, rfl⟩
  · show -(_ : ℂ) = _
    push_cast; ring
  · have := min_le_right Y (-Y'); show Y' ≤ _; linarith

/-- **Orientation above a proper line.** The boundary values of a conformal map into the upper side run in the order of the line. -/
theorem orient_up {f : ℝ → ℂ} (hf : ProperLine f) {M : ℝ} (hM : ∀ t, |(f t).im| < M) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H)
    (hm : MapsTo Φ H (upSet f)) (hb : ∀ w ∈ H, (Φ w).im < M) {L R : ℝ} {q : ℝ → ℝ}
    (h : ∀ x ∈ Ioo L R, Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (f (q x)))) : StrictMonoOn q (Ioo L R) := by
  have hM0 : 0 < M := (abs_nonneg _).trans_lt (hM 0)
  have hc : 0 < M⁻¹ := inv_pos.2 hM0
  have hc0 : ((M⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine orient_one (f := fun t => ((M⁻¹ : ℝ) : ℂ) * f t) (Φ := fun w => ((M⁻¹ : ℝ) : ℂ) * Φ w) (mul_line hf hc) (fun t => ?_) (hd.const_mul _)
    (fun x hx y hy e => hi hx hy (mul_left_cancel₀ hc0 e)) (fun w hw => mul_up hf hc (hm hw)) (fun w hw => ?_) fun x hx => (h x hx).const_mul _
  · rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hc, inv_mul_lt_iff₀ hM0, mul_one]; exact hM t
  · rw [Complex.im_ofReal_mul, inv_mul_lt_iff₀ hM0, mul_one]; exact hb w hw

/-- **Orientation below a proper line.** -/
theorem orient_down {f : ℝ → ℂ} (hf : ProperLine f) {M : ℝ} (hM : ∀ t, |(f t).im| < M) {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H)
    (hm : MapsTo Φ H (downSet f)) (hb : ∀ w ∈ H, -M < (Φ w).im) {L R : ℝ} {q : ℝ → ℝ}
    (h : ∀ x ∈ Ioo L R, Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (f (q x)))) : StrictAntiOn q (Ioo L R) := by
  have := orient_up (neg_line hf) (M := M) (fun t => by rw [Complex.neg_im, abs_neg]; exact hM _) (Φ := fun w => -Φ w) hd.neg
    (fun x hx y hy e => hi hx hy (neg_injective e)) (fun w hw => neg_down hf (hm hw)) (fun w hw => by rw [Complex.neg_im]; linarith [hb w hw])
    (q := fun x => -q x) fun x hx => by simpa using (h x hx).neg
  exact fun x hx y hy hxy => neg_lt_neg_iff.1 (this hx hy hxy)

end IGBlueprint.Lib.N72_3Fin
