import IGBlueprint.Lib.N14_1FinOvlGph
import IGBlueprint.Lib.N10_9FinClo
import IGBlueprint.Lib.N14_1FinTstCfg

/-!
# Node 14.1, the overlap: the region to the right of a graph

`img_open`: the chart of the region between the graph of `h` and the right wall maps the half-plane onto `opn h`, the set of the
points with angle in `(0, h)`. `img_closed`: it maps the closed half-plane onto `cl h`. `opn_sub`: if the points of `opn h` are
not on `z`, then `opn h` is a part of the region between `z` and the right wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinOvl
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint logPoint_half logPoint_bank)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {h : ℝ → ℝ} {z : Curve} {Φ : SphereMap}

/-- The open region to the right of the graph. -/
def opn (h : ℝ → ℝ) : Set Sph := logPoint '' {ζ | 0 < ζ.im ∧ ζ.im < h ζ.re}

theorem opn_half (hh : Ang h) : opn h ⊆ half := by
  rintro _ ⟨ζ, h1, rfl⟩
  exact mem_half.2 (logPoint_half ⟨h1.1, h1.2.trans (hh.lt _)⟩)

theorem opn_conn (hh : Ang h) : IsPreconnected (opn h) := by
  have e : opn h = (fun x : ℝ × ℝ => logPoint ⟨x.1, x.2 * h x.1⟩) '' (univ ×ˢ Ioo 0 1) := by
    ext q
    constructor
    · rintro ⟨ζ, h1, rfl⟩
      have h2 := hh.pos ζ.re
      refine ⟨(ζ.re, ζ.im / h ζ.re), ⟨mem_univ _, div_pos h1.1 h2, (div_lt_one h2).2 h1.2⟩, ?_⟩
      show logPoint ⟨ζ.re, ζ.im / h ζ.re * h ζ.re⟩ = _
      rw [div_mul_cancel₀ _ h2.ne']
    · rintro ⟨⟨s, u⟩, ⟨-, h1⟩, rfl⟩
      have h2 := hh.pos s
      exact ⟨_, ⟨mul_pos h1.1 h2, by show u * h s < h s; nlinarith [h1.2]⟩, rfl⟩
  rw [e]
  refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  refine N14_1FinTst.continuous_logPoint.comp ?_
  have h1 : (fun x : ℝ × ℝ => (⟨x.1, x.2 * h x.1⟩ : ℂ)) = fun x : ℝ × ℝ => (x.1 : ℂ) + ((x.2 * h x.1 : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp
  rw [h1]
  have h2 := hh.cont.comp continuous_fst (X := ℝ × ℝ)
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp (continuous_snd.mul h2)).mul continuous_const)

/-- A set of the open strip which is open gives an open set of the sphere. -/
theorem log_open {S : Set ℂ} (hS : IsOpen S) (h1 : S ⊆ Sopen) : IsOpen (logPoint '' S) := by
  have e : logPoint '' S = pt '' (H ∩ Complex.log ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨ζ, h2, rfl⟩
      refine ⟨Complex.exp ζ, ⟨logPoint_half (h1 h2), ?_⟩, rfl⟩
      show Complex.log (Complex.exp ζ) ∈ S
      rw [Complex.log_exp (by linarith [(h1 h2).1, Real.pi_pos]) (h1 h2).2.le]; exact h2
    · rintro ⟨v, ⟨hv, h2⟩, rfl⟩
      exact ⟨_, h2, (N10_9Fin.lg_pt hv).2⟩
  rw [e]
  refine OnePoint.isOpenMap_coe _ (ContinuousOn.isOpen_inter_preimage (fun v hv => ?_) QuantumZipper.isOpen_H hS)
  exact (continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hv)))).continuousWithinAt

theorem opn_open (hh : Ang h) : IsOpen (opn h) := by
  refine log_open ?_ fun ζ h1 => ⟨h1.1, h1.2.trans (hh.lt _)⟩
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im (hh.cont.comp Complex.continuous_re))

/-- A point above the real line which is not on the graph is not on the boundary of the region. -/
theorem opn_front (hh : Ang h) {q : Sph} (hq : q ∈ half) (h1 : q ∉ (gph h).trace) : q ∉ frontier (opn h) := by
  obtain ⟨v, hv, rfl⟩ := hq
  obtain ⟨h2, h3⟩ := N10_9Fin.lg_pt hv
  set ζ := lg (pt v)
  rw [← h3] at h1 ⊢
  have ho := opn_open hh
  rcases lt_trichotomy ζ.im (h ζ.re) with h4 | h4 | h4
  · rw [ho.frontier_eq]; exact fun h5 => h5.2 ⟨ζ, ⟨h2.1, h4⟩, rfl⟩
  · refine absurd ?_ h1
    rw [gph_trace hh.cont]
    exact Or.inr ⟨ζ.re, by show logPoint ⟨ζ.re, h ζ.re⟩ = _; rw [← h4]⟩
  · intro h5
    have h6 : IsOpen (logPoint '' {ζ : ℂ | (0 < ζ.im ∧ ζ.im < π) ∧ h ζ.re < ζ.im}) := by
      refine log_open ?_ fun ζ h1 => h1.1
      exact ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)).inter
        (isOpen_lt (hh.cont.comp Complex.continuous_re) Complex.continuous_im)
    obtain ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩ := mem_closure_iff.1 h5.1 _ h6 ⟨ζ, ⟨h2, h4⟩, rfl⟩
    have e2 : b = a := by
      rw [← lg_logPoint (z := b) ⟨hb.1.le, (hb.2.trans (hh.lt _)).le⟩, ← lg_logPoint (z := a) ⟨ha.1.1.le, ha.1.2.le⟩, e]
    rw [e2] at hb
    exact lt_asymm hb.2 ha.2

/-- The region of the chart reaches the region of the graph near the right wall. -/
theorem meets (hh : Ang h) (C : Cfg .right z Φ) : (opn h ∩ Φ '' half).Nonempty := by
  obtain ⟨U, hU⟩ := C.strip
  obtain ⟨y, hy, h1⟩ := N14_1.reaches_upper_right hU C.wall
  have hc : ContinuousAt Complex.log (y : ℂ) := continuousAt_clog (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hy)))
  have h2 : ∀ᶠ w in 𝓝 (y : ℂ), (Complex.log w).im < h (Complex.log w).re := by
    refine ContinuousAt.eventually_lt (Complex.continuous_im.continuousAt.comp hc)
      (hh.cont.continuousAt.comp (Complex.continuous_re.continuousAt.comp hc)) ?_
    show (Complex.log (y : ℂ)).im < h (Complex.log (y : ℂ)).re
    rw [Complex.log_im, Complex.arg_ofReal_of_nonneg hy.le]; exact hh.pos _
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨w, hw, hw0, hwU⟩ := h1 ρ hρ
  obtain ⟨a, b⟩ := N10_9Fin.lg_pt (show w ∈ H from hw0)
  refine ⟨pt w, ⟨Complex.log w, ⟨a.1, h3 hw⟩, b⟩, ?_⟩
  rw [hU.1.1.1.2.2.1.image_eq]; exact hwU

/-- **The region of a graph which is not met by `z` is a part of the region of `z`.** -/
theorem opn_sub (hh : Ang h) (C : Cfg .right z Φ) (h1 : Disjoint (opn h) z.trace) : opn h ⊆ Φ '' half := by
  obtain ⟨U, hU⟩ := C.strip
  refine N14_1.subset_of_frontier (opn_conn hh) C.cht.isOpen_image (fun q hq h2 => ?_) (meets hh C)
  rw [hU.1.1.1.2.2.1.image_eq] at h2
  have hqh := opn_half hh hq
  obtain ⟨r, hr, rfl⟩ := N17_2Far.frontier_subset_image hU h2
  rcases N17_2Far.frontier_half_cases hr with rfl | ⟨t, rfl⟩
  · rw [C.pole] at hqh; exact N17_2Comp.pole_not_mem_half hqh
  · rcases eq_or_ne t 0 with rfl | ht0
    · rw [Complex.ofReal_zero, C.zero] at hqh
      exact lt_irrefl _ (mem_half.1 hqh)
    rcases N4_5H.ray_cases .right ht0 with ht | ht
    · have : Φ (realPt t) ∈ bank Φ .right := ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [C.wall] at this
      exact ray_not_half this hqh
    · exact disjoint_left.1 h1 hq (by rw [← C.crv']; exact ⟨_, subset_closure ⟨t, ht, rfl⟩, rfl⟩)

/-- **The region of the chart of a graph.** -/
theorem img_open (hh : Ang h) (C : Cfg .right (gph h) Φ) : Φ '' half = opn h := by
  have hoff : ∀ q ∈ Φ '' half, q ∉ (gph h).trace := by
    rintro _ ⟨r, hr, rfl⟩ h1
    rw [← C.crv'] at h1
    obtain ⟨s, hs, e⟩ := h1
    have hs' : s ∈ closure half := by
      rw [N10_7Fin.closure_ray] at hs
      rcases hs with rfl | rfl | ⟨x, -, rfl⟩
      exacts [pt_zero_mem, pole_mem, N7_3Fin.realPt_mem x]
    have h2 := C.inj hs' (subset_closure hr) e
    subst h2
    rw [N10_7Fin.closure_ray] at hs
    rcases hs with rfl | rfl | ⟨x, -, rfl⟩
    exacts [lt_irrefl _ (mem_half.1 hr), N17_2Comp.pole_not_mem_half hr, N7_3Fin.realPt_not_half x hr]
  refine Subset.antisymm ?_ (opn_sub hh C (disjoint_left.2 ?_))
  · refine N14_1.subset_of_frontier ?_ (opn_open hh) (fun q hq => ?_) (by rw [inter_comm]; exact meets hh C)
    · obtain ⟨U, hU⟩ := C.strip
      rw [hU.1.1.1.2.2.1.image_eq]; exact hU.1.1.1.2.1.2.isPreconnected
    · obtain ⟨r, hr, rfl⟩ := hq
      exact opn_front hh (C.up hr) (hoff _ ⟨r, hr, rfl⟩)
  · rintro _ ⟨ζ, h1, rfl⟩ h2
    rw [gph_trace hh.cont] at h2
    rcases h2 with (h2 | h2) | ⟨t, h2⟩
    · exact log_ne.1 h2
    · exact log_ne.2 h2
    · have h3 := congrArg lg h2
      simp only at h3
      rw [lg_logPoint ⟨(hh.pos t).le, (hh.lt t).le⟩, lg_logPoint ⟨h1.1.le, (h1.2.trans (hh.lt _)).le⟩] at h3
      rw [← h3] at h1
      exact lt_irrefl _ h1.2

/-- **The closed region of the chart of a graph.** -/
theorem img_closed (hh : Ang h) (C : Cfg .right (gph h) Φ) : Φ '' closure half = cl h := by
  have tr : (gph h).trace ⊆ cl h := by
    rw [gph_trace hh.cont]
    rintro q (h1 | ⟨t, rfl⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨_, ⟨(hh.pos t).le, le_rfl⟩, rfl⟩
  have cr : ∀ s : Side, closure s.physicalRay ⊆ closure half := fun s q hq => by
    rw [N10_7Fin.closure_ray] at hq
    rcases hq with rfl | rfl | ⟨x, -, rfl⟩
    exacts [pt_zero_mem, pole_mem, N7_3Fin.realPt_mem x]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    rcases N7_3Fin.closed_cases hq with h1 | rfl | ⟨x, rfl⟩
    · have h2 : Φ q ∈ opn h := by rw [← img_open hh C]; exact ⟨q, h1, rfl⟩
      obtain ⟨ζ, h3, h4⟩ := h2
      exact Or.inr ⟨ζ, ⟨h3.1.le, h3.2.le⟩, h4⟩
    · rw [C.pole]; exact Or.inl (Or.inr rfl)
    · rcases eq_or_ne x 0 with rfl | hx
      · rw [N7_3Fin.realPt_zero, C.zero]; exact Or.inl (Or.inl rfl)
      rcases N4_5H.ray_cases .right hx with ht | ht
      · have h1 : Φ (realPt x) ∈ bank Φ .right := ⟨_, ⟨x, ht, rfl⟩, rfl⟩
        rw [C.wall] at h1
        obtain ⟨y, hy, e⟩ := h1
        rw [← e]
        have hy' : 0 < Side.right.sign * y := hy
        have hyc := N7_3Fin.realPt_mem y
        have hy0 : realPt y ≠ pt 0 := fun e => by
          have h5 : y = 0 := Complex.ofReal_injective (OnePoint.coe_injective e)
          rw [h5] at hy'; simp at hy'
        obtain ⟨h2, h3⟩ := lg_spec hyc hy0 (OnePoint.coe_ne_infty _)
        refine Or.inr ⟨_, ⟨h2.1, ?_⟩, h3⟩
        rw [N9_3Fin.lg_bank hy']; exact (hh.pos _).le
      · exact tr (by rw [← C.crv']; exact ⟨_, subset_closure ⟨x, ht, rfl⟩, rfl⟩)
  · rintro q ((rfl | rfl) | ⟨ζ, h1, rfl⟩)
    · exact ⟨_, pt_zero_mem, C.zero⟩
    · exact ⟨_, pole_mem, C.pole⟩
    · rcases h1.1.eq_or_lt with h2 | h2
      · have h3 : logPoint ζ ∈ closure Side.right.physicalRay := subset_closure (logPoint_bank (s := .right) h2.symm)
        rw [← C.wall'] at h3
        exact image_mono (cr .right) h3
      · rcases h1.2.eq_or_lt with h4 | h4
        · refine image_mono (cr .left) ?_
          rw [show closure Side.left.physicalRay = closure (Side.opp .right).physicalRay from rfl, C.crv', gph_trace hh.cont]
          exact Or.inr ⟨ζ.re, by show logPoint ⟨ζ.re, h ζ.re⟩ = _; rw [← h4]⟩
        · refine image_mono subset_closure ?_
          rw [img_open hh C]; exact ⟨ζ, ⟨h2, h4⟩, rfl⟩

end IGBlueprint.Lib.N14_1FinOvl
