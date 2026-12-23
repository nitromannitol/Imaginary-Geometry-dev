import IGBlueprint.Lib.N79_1FedMat

/-!
# `follows_edge` of node 79.1: the data near a fresh contact

`const_near`: near a real point of the cap which is not read into the earlier path, the data of the word of the opening and the data of the
inner edge are the same constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)

variable {p : PairParameters} {I : AnnularCut} {r : Radial} {s : ℝ≥0} {o : Opening} {Υ : ℂ → ℂ} {x₀ x₁ δ : ℝ}

/-- The word at the time `s`. -/
theorem cut_word (p : PairParameters) (I : AnnularCut) (r : Radial) (s : ℝ≥0) :
    r.atCut (refWord p I) s = CircleWord.reciprocal (r.W s) (r.V 0 s) p.ρ := rfl

theorem const_near (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hr : Rn p I r) (hv : o.valid)
    (ha : o.a = r.atCut (refWord p I) s) (hc : IsCht p I r s o Υ x₁ δ) (hx0 : x₁ ≠ 0) (hV1 : (o.lift x₁).im ≠ r.V 0 s)
    (hV2 : (o.lift x₁).im ≠ r.V 0 s + 2 * π) (hoff : OffT r s (radialCoverInv r.W s (capT o x₁))) :
    ∃ δ' ∈ Ioc 0 δ, ∃ η > 0, ∃ v : ℝ, (∀ x : ℝ, |x - x₁| < δ' → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x = v) ∧
      ∀ y : ℝ, |y + (Υ x₁).re| < η → I.leftHeight p y + π * chi p.q / 2 = v := by
  obtain ⟨α, hαc, hanti, hper, hdr, hfo, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  have hA := hr.run.gen
  have hR := hv.2.1
  rw [cut_word] at ha
  have haw : o.a.w = r.W s := by rw [ha]; rfl
  have hδ := hc.cht.pos
  have hmemb : ∀ x : ℝ, |x - x₁| < δ → (x : ℂ) ∈ ball (x₁ : ℂ) δ := fun x hx => by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hx
  have hxR : ∀ x : ℝ, |x - x₁| < δ → |x| < 3 * o.R := fun x hx => by
    have := hc.sub x (hmemb x hx); rw [Complex.norm_real] at this
    exact lt_trans this (by linarith)
  have hmr : ∀ᶠ x : ℝ in 𝓝 x₁, |x - x₁| < δ := by
    have : ball x₁ δ ∈ 𝓝 x₁ := ball_mem_nhds _ hδ
    filter_upwards [this] with x hx using by rwa [mem_ball, Real.dist_eq] at hx
  have hx1 : |x₁ - x₁| < δ := by rw [sub_self, abs_zero]; exact hδ
  -- the height on the cover
  set β : ℝ → ℝ := fun x => (o.lift x).im with hβ
  have hβc : ContinuousAt β x₁ := by
    have h1 := (N24_1.opening_log_specs o hR hv.2.2.1).1.1.continuousOn
    have h2 : ContinuousAt o.lift (x₁ : ℂ) := h1.continuousAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact hxR _ hx1))
    exact Complex.continuous_im.continuousAt.comp (h2.comp Complex.continuous_ofReal.continuousAt)
  have hcap : ∀ x : ℝ, |x - x₁| < δ → capT o x = (β x : ℂ) := fun x hx => capT_real hv (hxR x hx)
  have hside : ∀ x : ℝ, |x - x₁| < δ → r.W s - 2 * π ≤ β x ∧ β x ≤ r.W s + 2 * π ∧ (x < 0 → β x ≤ r.W s) ∧ (0 < x → r.W s ≤ β x) := by
    intro x hx
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := cap_side hR hv.2.2.1 (hxR x hx)
    have hp1 := (N24_1.opening_pivot_spec o (by linarith [hv.2.2.1])).1
    rw [haw] at b1 b2 b3 b4
    have hT : fullTurn = 2 * π := rfl
    rw [hT] at b1 hp1
    exact ⟨by linarith [hp1.1], by linarith [hp1.2], fun h => (b3 h).le, fun h => (b4 h).le⟩
  -- fresh near the point
  have hoffn : ∀ᶠ x : ℝ in 𝓝 x₁, OffT r s (radialCoverInv r.W s (β x)) := by
    have hK : IsClosed (radialTip r.W '' Icc 0 s) := by
      have hct : Continuous (radialTip r.W) := by
        have : radialTip r.W = fun t : ℝ≥0 => Complex.exp (Complex.I * radialCoverTip r.W t) := funext fun t => (hr.exp t).symm
        rw [this]; exact Complex.continuous_exp.comp (continuous_const.mul hr.cont)
      exact (isCompact_Icc.image hct).isClosed
    have hcc : ContinuousAt (fun x : ℝ => Complex.exp (Complex.I * radialCoverInv r.W s (β x))) x₁ := by
      have h1 : Continuous fun u : ℝ => radialCoverInv r.W s u := N80_3Fin.Loc.cont_real hA s
      exact (Complex.continuous_exp.comp (continuous_const.mul h1)).continuousAt.comp hβc
    have h2 : Complex.exp (Complex.I * radialCoverInv r.W s (β x₁)) ∉ radialTip r.W '' Icc 0 s := by
      rintro ⟨u, hu, e⟩
      rw [hcap _ hx1] at hoff
      exact (offT_iff hr.exp _).1 hoff u hu.2 e.symm
    filter_upwards [hcc.eventually_mem (hK.isOpen_compl.mem_nhds h2)] with x hx
    exact (offT_iff hr.exp _).2 fun u hu e => hx ⟨u, ⟨zero_le, hu⟩, e.symm⟩
  have hvals : ∀ x : ℝ, |x - x₁| < δ → radialCoverInv r.W s (β x) = α (-(Υ x).re) := fun x hx => by
    rw [← hcap x hx]; exact cht_val hI ht hA hv hc hα hx
  -- the chart as a real function
  have hfc : ContinuousOn (fun x : ℝ => (Υ x).re) {x | |x - x₁| < δ} :=
    Complex.continuous_re.comp_continuousOn (hc.cht.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => hmemb x hx)
  have hfi : InjOn (fun x : ℝ => (Υ x).re) {x | |x - x₁| < δ} := fun x hx y hy e => by
    have h1 : Υ x = Υ y := Complex.ext e (by rw [hc.cht.real x hx, hc.cht.real y hy])
    exact_mod_cast hc.cht.inj (hmemb x hx) (hmemb y hy) h1
  have hg : r.V 0 s + 2 * π - r.W s ∈ Icc 0 (2 * π) := hr.run.force.mem s
  have hw0 : r.W 0 = (refRay I).w I.time := hr.run.zero
  -- it is enough to know the arc and the value on it
  suffices H : ∃ l u v : ℝ, (∀ᶠ x : ℝ in 𝓝 x₁, x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x = v ∧
      ∃ b : ℝ, radialCoverInv r.W s (β x) = b ∧ b ∈ Icc l u) ∧ ∀ y, α y ∈ Ioo l u → I.leftHeight p y + π * chi p.q / 2 = v by
    obtain ⟨l, u, v, h1, h2⟩ := H
    obtain ⟨η, hη, h3⟩ := arc_open hanti hδ hfc hfi (by
      filter_upwards [h1, hmr] with x hx hxd
      obtain ⟨-, -, -, b, e, hb⟩ := hx
      rw [hvals x hxd] at e
      have : α (-(Υ x).re) = b := by exact_mod_cast e
      rw [this]; exact hb)
    obtain ⟨e, he, hes⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min e δ, ⟨lt_min he hδ, min_le_right _ _⟩, η, hη, v, fun x hx => ?_, fun y hy => h2 y (h3 y hy)⟩
    obtain ⟨a1, a2, a3, -⟩ := hes (by rw [Real.dist_eq]; exact hx.trans_le (min_le_left _ _))
    exact ⟨a1, a2, a3⟩
  have hD := edge_data (I := I) (p := p) hp hs hanti hper
  rw [← hfo, hdr] at hD
  have hword : ∀ᶠ x : ℝ in 𝓝 x₁, β x ≠ r.V 0 s ∧ β x ≠ r.V 0 s + 2 * π := (hβc.eventually_ne hV1).and (hβc.eventually_ne hV2)
  have e0 : (refRay I).w I.time - ((refRay I).w I.time - refForce I) = refForce I := by ring
  rcases lt_or_gt_of_ne hx0 with hn | hpos
  · have hsg : ∀ᶠ x : ℝ in 𝓝 x₁, x < 0 := eventually_lt_nhds hn
    rcases lt_or_gt_of_ne hV1 with h4 | h4
    · refine ⟨(refRay I).w I.time - 2 * π, refForce I, -(lam p.q * (1 + p.ρ)), ?_, fun y => (hD y).2.1⟩
      filter_upwards [hsg, hword, hoffn, hmr, hβc.eventually_lt_const h4] with x a1 a2 a3 a4 a5
      obtain ⟨c1, c2⟩ := cap_heights (q := p.q) ha hv hg a1.ne (hxR x a4) a2.1 a2.2
      obtain ⟨b, b1, b2⟩ := back_left' hr.run a3 (hside x a4).1 a5.le
      rw [e0] at b2
      exact ⟨a1.ne, c1, by rw [c2, ite_eq_left a1, ite_eq_right (not_lt.2 a5.le)], b, b1, b2⟩
    · refine ⟨refForce I, (refRay I).w I.time, -lam p.q, ?_, fun y => (hD y).1⟩
      filter_upwards [hsg, hword, hoffn, hmr, hβc.eventually_const_lt h4] with x a1 a2 a3 a4 a5
      obtain ⟨c1, c2⟩ := cap_heights (q := p.q) ha hv hg a1.ne (hxR x a4) a2.1 a2.2
      obtain ⟨b, b1, b2⟩ := back_left hr.run a3 a5.le ((hside x a4).2.2.1 a1)
      rw [e0] at b2
      exact ⟨a1.ne, c1, by rw [c2, ite_eq_left a1, ite_eq_left a5], b, b1, b2⟩
  · have hsg : ∀ᶠ x : ℝ in 𝓝 x₁, 0 < x := eventually_gt_nhds hpos
    rcases lt_or_gt_of_ne hV2 with h4 | h4
    · refine ⟨(refRay I).w I.time, refForce I + 2 * π, lam p.q, ?_, fun y => (hD y).2.2.1⟩
      filter_upwards [hsg, hword, hoffn, hmr, hβc.eventually_lt_const h4] with x a1 a2 a3 a4 a5
      obtain ⟨c1, c2⟩ := cap_heights (q := p.q) ha hv hg a1.ne' (hxR x a4) a2.1 a2.2
      obtain ⟨b, b1, b2⟩ := back_right hr.run a3 ((hside x a4).2.2.2 a1) a5.le
      rw [e0] at b2
      exact ⟨a1.ne', c1, by rw [c2, ite_eq_right (not_lt.2 a1.le), ite_eq_left a5], b, b1, b2⟩
    · refine ⟨refForce I + 2 * π, (refRay I).w I.time + 2 * π, lam p.q * (1 + p.ρ), ?_, fun y => (hD y).2.2.2⟩
      filter_upwards [hsg, hword, hoffn, hmr, hβc.eventually_const_lt h4] with x a1 a2 a3 a4 a5
      obtain ⟨c1, c2⟩ := cap_heights (q := p.q) ha hv hg a1.ne' (hxR x a4) a2.1 a2.2
      obtain ⟨b, b1, b2⟩ := back_right' hr.run a3 a5.le (hside x a4).2.1
      rw [e0] at b2
      exact ⟨a1.ne', c1, by rw [c2, ite_eq_right (not_lt.2 a1.le), ite_eq_right (not_lt.2 a5.le)], b, b1, b2⟩

end IGBlueprint.Lib.N79_1Fed
