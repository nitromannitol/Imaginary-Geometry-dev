import IGBlueprint.Lib.N79_1FedSnfBas
import IGBlueprint.Lib.N79_1FedSnfHgt
import IGBlueprint.Lib.N79_1FedSnfCht

/-!
# Second line of node 79.1: the data near a fresh contact

`const_two`: near a real point of the cap which is no mark and is not read into the earlier path, the data of the word of the opening and the data of the inner edge plus `p.d` are
the same constant. `real_two`: near such a point the inverse map of the time `s` is real on the real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)

variable {p : PairParameters} {I : AnnularCut} {r : Radial} {s : ℝ≥0} {o : Opening} {Υ : ℂ → ℂ} {x₁ δ : ℝ}

/-- The marks of a word of three forces. -/
theorem three_marks {w v₀ v₁ v₂ a b : ℝ} (ha : o.a = ⟨w, [(v₀, a, 0), (v₁, 2, 0), (v₂, b, 1)]⟩) :
    (∀ P : ℝ → Prop, (∀ i, P (o.a.gap i)) → P (v₀ - w) ∧ P (v₁ - w) ∧ P (v₂ + 2 * π - w)) ∧
      ∀ f : ℝ → ℝ → ℝ, ∑ i, f (o.a.gap i) (o.a.ρ i) = f (v₀ - w) a + f (v₁ - w) 2 + f (v₂ + 2 * π - w) b := by
  obtain ⟨a', z, R, x⟩ := o
  subst ha
  set A : CircleWord := ⟨w, [(v₀, a, 0), (v₁, 2, 0), (v₂, b, 1)]⟩ with hA
  have g0 : A.gap (0 : Fin 3) = v₀ - w := by show v₀ + 2 * π * ((0 : ℤ) : ℝ) - w = _; push_cast; ring
  have g1 : A.gap (1 : Fin 3) = v₁ - w := by show v₁ + 2 * π * ((0 : ℤ) : ℝ) - w = _; push_cast; ring
  have g2 : A.gap (2 : Fin 3) = v₂ + 2 * π - w := by show v₂ + 2 * π * ((1 : ℤ) : ℝ) - w = _; push_cast; ring
  refine ⟨fun P h => ⟨g0 ▸ h (0 : Fin 3), g1 ▸ h (1 : Fin 3), g2 ▸ h (2 : Fin 3)⟩, fun f => ?_⟩
  refine (Fin.sum_univ_three fun i : Fin 3 => f (A.gap i) (A.ρ i)).trans ?_
  rw [g0, g1, g2]; rfl

/-- The marks stay in order. -/
theorem Rs.mono (h : Rs p I r) (s : ℝ≥0) : r.V 0 s ≤ r.V 1 s ∧ r.V 1 s ≤ r.V 2 s + 2 * π := by
  have h1 := (h.leg s).1.1
  rw [cut_word] at h1
  set A : CircleWord := ⟨r.W s, [(r.V 0 s, p.right, 0), (r.V 1 s, 2, 0), (r.V 2 s, p.left, 1)]⟩ with hA
  have g0 : A.gap (0 : Fin 3) = r.V 0 s - r.W s := by show r.V 0 s + 2 * π * ((0 : ℤ) : ℝ) - r.W s = _; push_cast; ring
  have g1 : A.gap (1 : Fin 3) = r.V 1 s - r.W s := by show r.V 1 s + 2 * π * ((0 : ℤ) : ℝ) - r.W s = _; push_cast; ring
  have g2 : A.gap (2 : Fin 3) = r.V 2 s + 2 * π - r.W s := by show r.V 2 s + 2 * π * ((1 : ℤ) : ℝ) - r.W s = _; push_cast; ring
  have h2 : A.gap (0 : Fin 3) ≤ A.gap (1 : Fin 3) := h1 (show (0 : Fin 3) ≤ 1 by decide)
  have h3 : A.gap (1 : Fin 3) ≤ A.gap (2 : Fin 3) := h1 (show (1 : Fin 3) ≤ 2 by decide)
  rw [g0, g1] at h2; rw [g1, g2] at h3
  exact ⟨by linarith, by linarith⟩

theorem const_two (hp : p.good) (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hr : Rs p I r) (hv : o.valid)
    (ha : o.a = r.atCut (foreWord p I) s) (hc : IsChS p I r s o Υ x₁ δ) (hxm : x₁ ∉ o.word.marks)
    (hoff : OffT r s (radialCoverInv r.W s (capT o x₁))) :
    ∃ δ' ∈ Ioc 0 δ, ∃ η > 0, ∃ v : ℝ, (∀ x : ℝ, |x - x₁| < δ' → x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x = v) ∧
      ∀ y : ℝ, |y + (Υ x₁).re| < η → I.leftHeight p y + π * chi p.q / 2 + p.d = v := by
  have hx0 : x₁ ≠ 0 := fun e => hxm (e ▸ zero_mark _)
  obtain ⟨α, hαc, hanti, hper, hdr, hfo, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  have hA := hr.gen
  have hR := hv.2.1
  rw [cut_word] at ha
  have haw : o.a.w = r.W s := by rw [ha]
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
    rw [← hcap x hx]; exact cht_valS hI ht hA hv hc hα hx
  -- the chart as a real function
  have hfc : ContinuousOn (fun x : ℝ => (Υ x).re) {x | |x - x₁| < δ} :=
    Complex.continuous_re.comp_continuousOn (hc.cht.diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => hmemb x hx)
  have hfi : InjOn (fun x : ℝ => (Υ x).re) {x | |x - x₁| < δ} := fun x hx y hy e => by
    have h1 : Υ x = Υ y := Complex.ext e (by rw [hc.cht.real x hx, hc.cht.real y hy])
    exact_mod_cast hc.cht.inj (hmemb x hx) (hmemb y hy) h1
  -- it is enough to know the arc and the value on it
  suffices H : ∃ l u v : ℝ, (∀ᶠ x : ℝ in 𝓝 x₁, x ≠ 0 ∧ x ∉ o.word.marks ∧ o.word.heights p.q x = v ∧
      ∃ b : ℝ, radialCoverInv r.W s (β x) = b ∧ b ∈ Icc l u) ∧ ∀ y, α y ∈ Ioo l u → I.leftHeight p y + π * chi p.q / 2 + p.d = v by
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

  have hD := edge_two (I := I) (p := p) hp hs hanti hper
  rw [← hfo, hdr] at hD
  have hmk := off_marks o.word hxm
  obtain ⟨hP, hS⟩ := three_marks ha
  obtain ⟨m1, m2⟩ := hr.mono s
  have hsum : ∀ x : ℝ, |x - x₁| < δ → x ∉ o.word.marks → _ := fun x hx hm => cap_sum (q := p.q) hv (hxR x hx) hm
  simp only [haw] at hsum
  have hoff1 : OffT r s (radialCoverInv r.W s (β x₁)) := by rw [← hcap x₁ hx1]; exact hoff
  obtain ⟨t1, t2, t3, t4⟩ := hside x₁ hx1
  rcases lt_or_gt_of_ne hx0 with hn | hpos
  · have hsg : ∀ᶠ x : ℝ in 𝓝 x₁, x < 0 := eventually_lt_nhds hn
    obtain ⟨n0, n1, n2⟩ := hP (fun g => g ≠ (o.lift x₁).im - r.W s + 2 * π) ((hsum x₁ hx1 hxm).1 hn).1
    have f0 : r.V 0 s - 2 * π < β x₁ := not_le.1 fun h => no_low' hr hoff1 t1 h
    have f2 : β x₁ < r.V 2 s := not_le.1 fun h => no_high hr hoff1 h (t3 hn)
    rcases lt_or_gt_of_ne (show β x₁ ≠ r.V 1 s - 2 * π from fun e => n1 (by show _ = β x₁ - _ + _; rw [e]; ring)) with h4 | h4
    · refine ⟨refForce I - 2 * π, (refRay I).w I.time - 2 * π, -(lam p.q * (1 + (2 + p.left))), ?_, fun y => (hD y).2.2.2⟩
      filter_upwards [hsg, hmk, hoffn, hmr, hβc.eventually_lt_const h4, hβc.eventually_const_lt f0] with x a1 a2 a3 a4 a5 a6
      obtain ⟨-, c2⟩ := (hsum x a4 a2).1 a1
      rw [hS fun g ρ => if (o.lift x).im - r.W s + 2 * π < g then ρ else 0] at c2
      refine ⟨a1.ne, a2, ?_, arc_four hr a3 (hside x a4).1 a5.le⟩
      have b1 : (o.lift x).im < r.V 1 s - 2 * π := a5
      have b2 : r.V 0 s - 2 * π < (o.lift x).im := a6
      rw [c2, ite_eq_right (by linarith), ite_eq_left (by linarith), ite_eq_left (by linarith)]; ring
    · refine ⟨(refRay I).w I.time - 2 * π, refForce I, -(lam p.q * (1 + p.left)), ?_, fun y => (hD y).2.1⟩
      filter_upwards [hsg, hmk, hoffn, hmr, hβc.eventually_const_lt h4, hβc.eventually_lt_const f2] with x a1 a2 a3 a4 a5 a6
      obtain ⟨-, c2⟩ := (hsum x a4 a2).1 a1
      rw [hS fun g ρ => if (o.lift x).im - r.W s + 2 * π < g then ρ else 0] at c2
      refine ⟨a1.ne, a2, ?_, arc_two hr a3 a5.le ((hside x a4).2.2.1 a1)⟩
      have b1 : r.V 1 s - 2 * π < (o.lift x).im := a5
      have b2 : (o.lift x).im < r.V 2 s := a6
      rw [c2, ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring
  · have hsg : ∀ᶠ x : ℝ in 𝓝 x₁, 0 < x := eventually_gt_nhds hpos
    obtain ⟨n0, n1, n2⟩ := hP (fun g => g ≠ (o.lift x₁).im - r.W s) ((hsum x₁ hx1 hxm).2 hpos).1
    have f0 : r.V 0 s < β x₁ := not_le.1 fun h => no_low hr hoff1 (t4 hpos) h
    have f2 : β x₁ < r.V 2 s + 2 * π := not_le.1 fun h => no_high' hr hoff1 h t2
    rcases lt_or_gt_of_ne (show β x₁ ≠ r.V 1 s from fun e => n1 (by show _ = β x₁ - _; rw [e])) with h4 | h4
    · refine ⟨refForce I, (refRay I).w I.time, lam p.q * (1 + p.right), ?_, fun y => (hD y).1⟩
      filter_upwards [hsg, hmk, hoffn, hmr, hβc.eventually_lt_const h4, hβc.eventually_const_lt f0] with x a1 a2 a3 a4 a5 a6
      obtain ⟨-, c2⟩ := (hsum x a4 a2).2 a1
      rw [hS fun g ρ => if g < (o.lift x).im - r.W s then ρ else 0] at c2
      refine ⟨a1.ne', a2, ?_, arc_one hr a3 ((hside x a4).2.2.2 a1) a5.le⟩
      have b1 : (o.lift x).im < r.V 1 s := a5
      have b2 : r.V 0 s < (o.lift x).im := a6
      rw [c2, ite_eq_left (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
    · refine ⟨(refRay I).w I.time, refForce I + 2 * π, lam p.q * (1 + (p.right + 2)), ?_, fun y => (hD y).2.2.1⟩
      filter_upwards [hsg, hmk, hoffn, hmr, hβc.eventually_const_lt h4, hβc.eventually_lt_const f2] with x a1 a2 a3 a4 a5 a6
      obtain ⟨-, c2⟩ := (hsum x a4 a2).2 a1
      rw [hS fun g ρ => if g < (o.lift x).im - r.W s then ρ else 0] at c2
      refine ⟨a1.ne', a2, ?_, arc_three hr a3 a5.le (hside x a4).2.1⟩
      have b1 : r.V 1 s < (o.lift x).im := a5
      have b2 : (o.lift x).im < r.V 2 s + 2 * π := a6
      rw [c2, ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_right (by linarith)]; ring

/-- **The inverse map is real near a fresh point.** -/
theorem real_two (hr : Rs p I r) (hv : o.valid) (ha : o.a = r.atCut (foreWord p I) s) (hx : |x₁| < o.R)
    (hoff : OffT r s (radialCoverInv r.W s (capT o x₁))) : ∀ᶠ x : ℝ in 𝓝 x₁, (radialCoverInv r.W s (capT o x)).im = 0 := by
  have hA := hr.gen
  have hR := hv.2.1
  rw [cut_word] at ha
  have haw : o.a.w = r.W s := by rw [ha]
  have hxR : ∀ᶠ x : ℝ in 𝓝 x₁, |x| < 3 * o.R := (continuous_abs.continuousAt).eventually_lt_const (by linarith)
  set β : ℝ → ℝ := fun x => (o.lift x).im with hβ
  have hβc : ContinuousAt β x₁ := by
    have h1 := (N24_1.opening_log_specs o hR hv.2.2.1).1.1.continuousOn
    have h2 : ContinuousAt o.lift (x₁ : ℂ) := h1.continuousAt (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith))
    exact Complex.continuous_im.continuousAt.comp (h2.comp Complex.continuous_ofReal.continuousAt)
  have hcap : ∀ x : ℝ, |x| < 3 * o.R → capT o x = (β x : ℂ) := fun x hx => capT_real hv hx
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
      rw [hcap _ (by linarith)] at hoff
      exact (offT_iff hr.exp _).1 hoff u hu.2 e.symm
    filter_upwards [hcc.eventually_mem (hK.isOpen_compl.mem_nhds h2)] with x hx
    exact (offT_iff hr.exp _).2 fun u hu e => hx ⟨u, ⟨zero_le, hu⟩, e.symm⟩
  filter_upwards [hxR, hoffn] with x a1 a2
  rw [hcap x a1]
  obtain ⟨⟨b1, b2⟩, -, -⟩ := cap_side hR hv.2.2.1 a1
  have hp1 := (N24_1.opening_pivot_spec o (by linarith [hv.2.2.1])).1
  rw [haw] at b1 b2
  have hT : fullTurn = 2 * π := rfl
  rw [hT] at b1 hp1
  have c1 : r.W s - 2 * π ≤ β x := by linarith [hp1.1]
  have c2 : β x ≤ r.W s + 2 * π := by linarith [hp1.2]
  have : ∃ b : ℝ, radialCoverInv r.W s (β x) = b := by
    rcases le_total (β x) (r.W s) with h' | h'
    · rcases le_total (β x) (r.V 1 s - 2 * π) with h | h
      · obtain ⟨b, e, -⟩ := arc_four hr a2 c1 h; exact ⟨b, e⟩
      · obtain ⟨b, e, -⟩ := arc_two hr a2 h h'; exact ⟨b, e⟩
    · rcases le_total (β x) (r.V 1 s) with h | h
      · obtain ⟨b, e, -⟩ := arc_one hr a2 h' h; exact ⟨b, e⟩
      · obtain ⟨b, e, -⟩ := arc_three hr a2 h c2; exact ⟨b, e⟩
  obtain ⟨b, e⟩ := this
  rw [e, Complex.ofReal_im]

end IGBlueprint.Lib.N79_1FedSnf
