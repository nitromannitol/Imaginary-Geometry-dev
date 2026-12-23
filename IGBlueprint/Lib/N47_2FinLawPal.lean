import IGBlueprint.Lib.N47_2FinLawCel

/-!
# Node 47.2, step `LawStep`: the secants of a normalized component chart

`path01_of`: a simple chord as a path of the plane. `pin_all`: **the lift of a normalized component chart gives the secants of the walks.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open InteractingSLE (betweenComponents IsComponentChart ExplSpec ExplState upperHalfPlaneOpens)
open InteractingSLE.Theorem14.WalkMean (walkRuns)
open InteractingSLE.Theorem14.WalkBdry (IsNormChart)

/-- The points of a curve in the plane. -/
def vl (c : Curve) (r : ℝ) : ℂ := value (c.run r)

theorem run_ne_pole {c : Curve} (hs : c.Simple) (hh : halfChord c) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : c.run r ≠ pole := fun e =>
  hr.2.ne (hs ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hh.2.1.symm))

theorem pt_vl {c : Curve} (hs : c.Simple) (hh : halfChord c) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : pt (vl c r) = c.run r :=
  N47_2Fin.Wal.pt_value' (run_ne_pole hs hh hr)

/-- **A simple chord as a path in the plane.** -/
theorem path01_of {c : Curve} (hs : c.Simple) (hh : halfChord c) : Path01 (vl c) ∧ vl c 0 = 0 ∧
    Tendsto (vl c) (𝓝[<] (1 : ℝ)) (cobounded ℂ) ∧ vl c '' Ico 0 1 = c.finiteTrace := by
  have hrun := N17_2Window.continuous_run c
  have hpt := fun {r} hr => pt_vl hs hh (r := r) hr
  have h0 : vl c 0 = 0 := by
    have h1 : c.run 0 = pt 0 := hh.1
    show value (c.run 0) = 0
    rw [h1]; rfl
  have hc : ContinuousOn (vl c) (Ico 0 1) :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.continuousOn_iff.2 (hrun.continuousOn.congr fun r hr => hpt hr)
  refine ⟨⟨hc, fun r hr t ht e => ?_, by rw [h0]; rfl, fun r hr => ?_, fun t ht ε hε => ?_⟩, h0, ?_, ?_⟩
  · exact hs (Ico_subset_Icc_self hr) (Ico_subset_Icc_self ht) (by rw [← hpt hr, ← hpt ht, e])
  · refine cl_iff.1 (cl_of_pt ?_)
    rw [hpt hr]
    exact hh.2.2 ⟨r, Ico_subset_Icc_self hr, rfl⟩
  · have hK : IsCompact (Icc (0 : ℝ) 1 ∩ {r | ε ≤ |r - t|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
    have h1 : c.run t ∉ c.run '' (Icc (0 : ℝ) 1 ∩ {r | ε ≤ |r - t|}) := by
      rintro ⟨r, ⟨hr, hrε⟩, e⟩
      have h2 : r = t := hs hr (Ico_subset_Icc_self ht) e
      rw [h2] at hrε
      simp only [mem_ofPred_eq, sub_self, abs_zero] at hrε
      linarith
    have h2 : ∀ᶠ p : ℂ in 𝓝 (vl c t), pt p ∉ c.run '' (Icc (0 : ℝ) 1 ∩ {r | ε ≤ |r - t|}) :=
      (OnePoint.continuous_coe.tendsto _).eventually ((hK.image hrun).isClosed.isOpen_compl.mem_nhds (by
        show pt (vl c t) ∉ _
        rw [hpt ht]; exact h1))
    filter_upwards [h2] with p hp r hr e
    by_contra hn
    exact hp ⟨r, ⟨Ico_subset_Icc_self hr, not_lt.1 hn⟩, by rw [← e, hpt hr]⟩
  · have h1 : Tendsto c.run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
      have h2 : Tendsto c.run (𝓝 1) (𝓝 (c.run 1)) := hrun.tendsto 1
      rw [show c.run 1 = pole from hh.2.1] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r => pt (vl c r)) (𝓝[<] (1 : ℝ)) (𝓝 pole) := h1.congr' (by
      filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr using (hpt hr).symm)
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h2
  · ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      show pt (vl c r) ∈ c.trace
      rw [hpt hr]; exact ⟨r, Ico_subset_Icc_self hr, rfl⟩
    · rintro ⟨r, hr, e⟩
      have h1 : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr.2.lt_of_ne fun h1 => by
        rw [h1] at e
        exact OnePoint.coe_ne_infty z (e.symm.trans hh.2.1)⟩
      exact ⟨r, h1, by show value (c.run r) = z; rw [e]; rfl⟩

/-- The angle of the two directions of the line on a half-line. -/
theorem ar0_side (s : Side) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) (hxy : |x| < |y|) : ar0 ((y : ℂ) - x) = s.select π 0 := by
  rw [← Complex.ofReal_sub]
  cases s
  · have h1 : 0 < (-1 : ℝ) * x := hx
    have h2 : 0 < (-1 : ℝ) * y := hy
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hxy
    exact ar0_neg (by linarith)
  · have h1 : 0 < (1 : ℝ) * x := hx
    have h2 : 0 < (1 : ℝ) * y := hy
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hxy
    exact ar0_pos (by linarith)

theorem Sec.congr {f g : ℂ → ℂ} {a : ℂ → ℝ} {S : ℂ × ℂ → ℝ} (h : Sec f a S) (e : EqOn g f H) : Sec g a S := by
  refine ⟨h.cont, fun z hz w hw => ?_, h.diag⟩
  have h1 : dslope g z w = dslope f z w := by
    by_cases hzw : w = z
    · rw [hzw, dslope_same, dslope_same]
      exact Filter.EventuallyEq.deriv_eq (by filter_upwards [isOpen_H.mem_nhds hz] with v hv using e hv)
    · rw [dslope_of_ne _ hzw, dslope_of_ne _ hzw, slope_def_field, slope_def_field, e hz, e hw]
  rw [h1]
  exact h.arg z hz w hw

variable {κ : ℝ} {b : ℝ → ℝ} {jumps : Finset ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens}
  {W' : ℝ≥0 → Ω → ℝ} {ζ' : Ω → ℝ≥0∞} {E : ExplSpec → ℕ → Ω → (ℝ≥0 → ℝ) × ℝ≥0∞}

/-- **The secants of a chart of a cell with the lift `a` of the derivative follow the walks.** -/
structure Follows (L R : Curve) (g : ℂ → ℂ) (a : ℂ → ℝ) (T : ℂ → ℂ → ℝ) : Prop where
  pair : PairLift (closure H) g T
  diag : ∀ z ∈ H, Tendsto (fun w => T z w) (𝓝[≠] z) (𝓝 (a z))
  turn : ∀ s : Side, ∀ x ∈ s.ray, ∀ y ∈ s.ray, ∀ t t' : ℝ, 0 ≤ t → t < t' → t' < 1 → g x = vl (s.select L R) t →
    0 < (vl (s.select L R) t).im → g y = vl (s.select L R) t' → T x y + s.select π 0 = br (vl (s.select L R)) t (vl (s.select L R) t')

/-- **The lift of a normalized component chart.** -/
theorem pin_all (S : Setting κ b jumps P h W' ζ' E) : ∀ᵐ ω ∂P, ∀ L R c₀ : Curve, frontierOrder L R c₀ →
    L.finiteTrace = ph κ b jumps E false ω → R.finiteTrace = ph κ b jumps E true ω → ∀ V ch C, Cel L R V ch C →
    ∀ q, IsNormChart κ b jumps (walkRuns κ b jumps E ω) V (ch, q) → ∀ sp g, Geom L R sp g → (∀ z ∈ H, g z = ch.2.1 z) →
    ∃ T, Follows L R g (fun z => -ch.2.2 (ch.2.1 z)) T := by
  filter_upwards [ae_match S] with ω hma L R c₀ hf hL hR V ch C hcel q hq sp g hG hg
  have hsimp : ∀ s : Side, (s.select L R).Simple ∧ halfChord (s.select L R) := fun s => by
    cases s; exacts [⟨hf.1, hf.2.2.1⟩, ⟨hf.2.1, hf.2.2.2.1⟩]
  have hVoff : ∀ z ∈ V, z ∈ QuantumZipper.H \ (R.finiteTrace ∪ L.finiteTrace) := by
    obtain ⟨v, -, -, -, rfl⟩ := hcel.mem
    exact fun z hz => connectedComponentIn_subset _ _ hz
  have hcht := hcel.cht
  have hdiff := InteractingSLE.Theorem14.GW3Word.differentiableOn_inv_of_isComponentChart hcht hcel.isOpen
  have hconf : ch.IsConformal := ⟨hdiff, fun z hz => (hVoff _ (hcht.2.2.1 hz)).1, fun w hw => hcht.2.2.2.1.2 hw⟩
  have hgi : InjOn ch.2.1 H := hconf.injOn
  have hlift : Lift H ch.2.1 fun z => -ch.2.2 (ch.2.1 z) := by
    refine ⟨(hcht.2.2.2.2.2.1.comp hdiff.continuousOn hcht.2.2.1).neg, fun w hw => ?_⟩
    have hw' := hcht.2.2.1 hw
    have d1 : HasDerivAt ch.2.1 (deriv ch.2.1 w) w := (hdiff.differentiableAt (isOpen_H.mem_nhds hw)).hasDerivAt
    have d2 : HasDerivAt ch.1 (deriv ch.1 (ch.2.1 w)) (ch.2.1 w) :=
      (hcht.1.differentiableAt (hcel.isOpen.mem_nhds hw')).hasDerivAt
    have d4 : HasDerivAt (ch.1 ∘ ch.2.1) 1 w := (hasDerivAt_id w).congr_of_eventuallyEq (by
      filter_upwards [isOpen_H.mem_nhds hw] with v hv using hcht.2.2.2.1.2 hv)
    have e1 := (d2.comp w d1).unique d4
    have e2 : ArgOf (ch.2.2 (ch.2.1 w)) (deriv ch.1 (ch.2.1 w)) :=
      ⟨fun h0 => by rw [h0, zero_mul] at e1; exact zero_ne_one e1, hcht.2.2.2.2.2.2 _ hw'⟩
    have e3 := argInv e2
    rwa [show (deriv ch.1 (ch.2.1 w))⁻¹ = deriv ch.2.1 w from inv_eq_of_mul_eq_one_right e1] at e3
  obtain ⟨S₀, hS₀⟩ := exists_sec hdiff hgi hlift
  have hSg := hS₀.congr hg
  obtain ⟨T, hT, hST⟩ := sec_pair hSg hG.hol hG.gcont hG.ginj
  obtain ⟨Eℝ, hEf, hE⟩ := hq.2.2.2
  refine ⟨T, hT, fun z hz => ?_, fun s x hx y hy t t' h0 htt ht1 e1 hi e2 => ?_⟩
  · have h1 : Tendsto (fun w => S₀ (z, w)) (𝓝 z) (𝓝 (S₀ (z, z))) :=
      (hS₀.cont.continuousAt ((isOpen_H.prod isOpen_H).mem_nhds ⟨hz, hz⟩)).tendsto.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
    rw [hS₀.diag z hz] at h1
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_H.mem_nhds hz)] with w h2 h3 using hST z hz w h3 (Ne.symm h2)
  · obtain ⟨hsS, hsh⟩ := hsimp s
    obtain ⟨p1, p2, p3, p4⟩ := path01_of hsS hsh
    set W := vl (s.select L R) with hW
    have ht : t ∈ Ico (0 : ℝ) 1 := ⟨h0, htt.trans ht1⟩
    have ht' : t' ∈ Ico (0 : ℝ) 1 := ⟨h0.trans htt.le, ht1⟩
    have hft : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) 1 → ∀ {x : ℝ}, g x = W r → (s.select L R).firstTime {pt (g x)} = r := fun {r} hr {x} e => by
      rw [e, pt_vl hsS hsh hr]; exact N15_1.firstTime_run hsS (Ico_subset_Icc_self hr)
    have hxy : |x| < |y| := by
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with h1 | h1
      · have h2 := hG.times hf.1 hf.2.1 s hy.le hx.le h1
        rw [hft ht e1, hft ht' e2] at h2
        exact absurd h2 (not_lt.2 htt.le)
      · have h2 : x = y := by
          rcases abs_eq_abs.1 h1 with h3 | h3
          · exact h3.symm
          · have a1 : 0 < s.sign * x := hx
            have a2 : 0 < s.sign * y := hy
            rw [h3] at a2
            linarith
        rw [h2] at e1
        exact htt.ne (p1.inj ht ht' (e1.symm.trans e2))
    rw [← ar0_side s hx hy hxy]
    have hphy : W '' Ico 0 1 = ph κ b jumps E (decide (s = .right)) ω := by
      rw [p4]; cases s; exacts [hL, hR]
    refine pin_id hG.gcont hT hST p1 (E := Eℝ) hEf (fun x hx hi => ?_) (fun x hx hxE r hr e hri w hw => ?_) hx (fun e => hxy.ne (by rw [e])) h0 htt ht1
      e1 hi e2
    · have h1 := hG.mem_wall s hx.le
      have h2 : g x ∈ W '' Ico 0 1 := by rw [p4]; exact h1
      obtain ⟨r, hr, e⟩ := h2
      exact ⟨r, hr, e.symm⟩
    · have hlim : Tendsto ch.2.1 (𝓝[H] (x : ℂ)) (𝓝 (W r)) := by
        rw [← e]
        refine (((hG.gcont _ (real_cl x)).mono subset_closure).tendsto).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using hg z hz
      have := nebot_real x
      have hnr : ∀ bx, ¬ InteractingSLE.Theorem14.WalkBdry.IsRealMatch (walkRuns κ b jumps E ω).1 (walkRuns κ b jumps E ω).2 b jumps ch x bx := by
        rintro bx ⟨a, _, -, -, h1, -⟩
        have h2 := tendsto_nhds_unique hlim h1
        rw [h2] at hri
        simp at hri
      have hoff : ∀ z ∈ H, ∀ r ∈ Ico (0 : ℝ) 1, W r ≠ ch.2.1 z := fun z hz r hr e => by
        have h1 : W r ∈ (s.select L R).finiteTrace := by rw [← p4]; exact mem_image_of_mem _ hr
        rw [e] at h1
        have h2 := (hVoff _ (hcht.2.2.1 hz)).2
        cases s
        exacts [h2 (Or.inr h1), h2 (Or.inl h1)]
      have key : ∀ s', InteractingSLE.Theorem14.WalkBdry.IsPieceMatch (rn κ b jumps E (decide (s = .right)) ω) s' (decide (s = .right)) ch x →
          Tendsto (fun z => S₀ (z, w) + ar0 (w - x) - br W r (g w)) (𝓝[H] (x : ℂ)) (𝓝 0) := fun s' hm => by
        rw [hg w hw]
        exact hma (decide (s = .right)) W p1 p2 p3 hphy s' ch x hm hconf hoff S₀ hS₀ r hr hlim hri w hw
      cases s
      · have hx' : x < 0 := by
          have : 0 < (-1 : ℝ) * x := hx
          linarith
        exact key _ (((hE x hxE).2 hx').resolve_right (hnr _)).1
      · have hx' : 0 < x := by
          have : 0 < (1 : ℝ) * x := hx
          linarith
        exact key _ (((hE x hxE).1 hx').resolve_right (hnr _)).1

end IGBlueprint.Lib.N47_2FinLaw
