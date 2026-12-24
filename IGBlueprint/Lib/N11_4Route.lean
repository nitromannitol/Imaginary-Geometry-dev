import IGBlueprint.Story
import IGBlueprint.Lib.N11_4Discs
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N31_6

/-!
# Node 11.4: the reference completion of a crossing

In a box whose chart is an open embedding of the plane, let `α` run from the end to the box without
meeting the exterior side.  Every point of `v` with `|im| ≤ 1/2` is joined to the first entry of `α` into
the square `re ∈ [-1,ρ]`, `|im| ≤ 1`, where `0 ≤ ρ < 1/2` and `α` misses the part
`re ≥ ρ` of the box by a path inside the square which meets a crossing in the middle half
only at its start.  The path followed by `α` backwards is a route; it follows every tube which `α` follows,
with a margin which does not depend on the starting point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Ro
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local notation "I" => unitInterval

/-- The part of the box in which the connectors run. -/
def square (ρ : ℝ) : Set ℂ := {z | z.re ∈ Icc (-1) ρ ∧ |z.im| ≤ 1}

theorem square_compact {ρ : ℝ} (hρ : ρ ≤ 1) : IsCompact (square ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : |z.re| ≤ 1 := abs_le.2 ⟨hz.1.1, hz.1.2.trans hρ⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z, hz.2]

theorem square_frame {ρ : ℝ} (hρ : ρ ≤ 1) : square ρ ⊆ EndBox.frame := by
  rintro z ⟨⟨h1, h2⟩, h3⟩
  exact ⟨⟨by linarith, by linarith⟩, h3.trans (by norm_num)⟩

/-- A path in the square from `(0, y₀)` to a point of its boundary left of `re = 1/2`, which meets
`re ∈ [0,2]`, `|im| ≤ 1/2` only at its start and does not reach `re ≥ 1/2` there. -/
theorem exists_connector {y₀ : ℝ} (hy : |y₀| ≤ 1 / 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ) {p : ℂ}
    (hp : p ∈ square ρ) (hb : p.re = -1 ∨ |p.im| = 1) (hr : p.re < 1 / 2) :
    ∃ g : ℝ → ℂ, ContinuousOn g I ∧ InjOn g I ∧ g 0 = ⟨0, y₀⟩ ∧ g 1 = p ∧ MapsTo g I (square ρ) ∧
      (∀ x ∈ I, (g x).re < 1 / 2) ∧
      ∀ x ∈ I, 0 ≤ (g x).re → |(g x).im| ≤ 1 / 2 → x = 0 := by
  have hy' := abs_le.1 hy
  have hpim := abs_le.1 hp.2
  by_cases hcase : p.im = y₀
  · have hre : p.re = -1 := by
      rcases hb with h | h
      · exact h
      · rw [hcase] at h; linarith
    set g : ℝ → ℂ := fun x => ⟨-x, y₀⟩ with hg
    have hgc : Continuous g := by
      have : g = fun x : ℝ => (-x : ℂ) + (y₀ : ℂ) * Complex.I := by
        funext x
        apply Complex.ext <;> simp [hg]
      rw [this]
      fun_prop
    refine ⟨g, hgc.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a _ b _ h
      have := congrArg Complex.re h
      simpa [hg] using this
    · apply Complex.ext <;> simp [hg]
    · apply Complex.ext <;> simp [hg, hre, hcase]
    · intro x hx
      exact ⟨⟨by simp only [hg]; linarith [hx.2], by simp only [hg]; linarith [hx.1]⟩,
        by simp only [hg]; linarith⟩
    · intro x hx
      simp only [hg]; linarith [hx.1]
    · intro x hx h _
      simp only [hg] at h; linarith [hx.1]
  · -- the vertical segment runs on a line which misses `p`
    obtain ⟨c, hc0, hc1, hpc⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 3 / 4 ∧ p.re + c ≠ 0 := by
      by_cases h : p.re + 3 / 4 = 0
      · exact ⟨1 / 2, by norm_num, by norm_num, fun h' => by linarith⟩
      · exact ⟨3 / 4, by norm_num, le_rfl, h⟩
    set X : ℝ → ℝ := fun x => if x ≤ 1 / 3 then -(3 * c) * x
      else if x ≤ 2 / 3 then -c else -c + (3 * x - 2) * (p.re + c) with hX
    set Y : ℝ → ℝ := fun x => if x ≤ 1 / 3 then y₀
      else if x ≤ 2 / 3 then y₀ + (3 * x - 1) * (p.im - y₀) else p.im with hY
    have hXc : Continuous X := by
      refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
        intro x hx
        rw [hx]
        ring
      · intro x hx
        rw [ite_eq_left (show x ≤ 2 / 3 by rw [hx]; norm_num), hx]
        ring
    have hYc : Continuous Y := by
      refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
      · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const ?_
        intro x hx
        rw [hx]
        ring
      · intro x hx
        rw [ite_eq_left (show x ≤ 2 / 3 by rw [hx]; norm_num), hx]
        ring
    set g : ℝ → ℂ := fun x => ⟨X x, Y x⟩ with hg
    have hgc : Continuous g := by
      have : g = fun x : ℝ => (X x : ℂ) + (Y x : ℂ) * Complex.I := by
        funext x
        apply Complex.ext <;> simp [hg]
      rw [this]
      exact (Complex.continuous_ofReal.comp hXc).add
        ((Complex.continuous_ofReal.comp hYc).mul continuous_const)
    -- the three pieces
    have h1 : ∀ x, x ≤ 1 / 3 → X x = -(3 * c) * x ∧ Y x = y₀ := fun x h =>
      ⟨ite_eq_left h, ite_eq_left h⟩
    have h2 : ∀ x, 1 / 3 < x → x ≤ 2 / 3 →
        X x = -c ∧ Y x = y₀ + (3 * x - 1) * (p.im - y₀) := fun x h h' =>
      ⟨(ite_eq_right h.not_ge).trans (ite_eq_left h'),
        (ite_eq_right h.not_ge).trans (ite_eq_left h')⟩
    have h3 : ∀ x, 2 / 3 < x → X x = -c + (3 * x - 2) * (p.re + c) ∧ Y x = p.im := fun x h =>
      ⟨(ite_eq_right (by linarith : ¬ x ≤ 1 / 3)).trans (ite_eq_right h.not_ge),
        (ite_eq_right (by linarith : ¬ x ≤ 1 / 3)).trans (ite_eq_right h.not_ge)⟩
    have hd : p.im - y₀ ≠ 0 := sub_ne_zero.2 hcase
    have hpre : -1 ≤ p.re := hp.1.1
    have htri : ∀ x : ℝ, x ≤ 1 / 3 ∨ (1 / 3 < x ∧ x ≤ 2 / 3) ∨ 2 / 3 < x := fun x => by
      rcases le_or_gt x (1 / 3) with h | h
      · exact Or.inl h
      rcases le_or_gt x (2 / 3) with h' | h'
      exacts [Or.inr (Or.inl ⟨h, h'⟩), Or.inr (Or.inr h')]
    have hinj : ∀ a b : ℝ, a ≤ b → X a = X b → Y a = Y b → a = b := by
      intro a b hab hx hy2
      rcases htri a with ha | ⟨ha, ha'⟩ | ha <;> rcases htri b with hb' | ⟨hb', hb''⟩ | hb'
      · rw [(h1 a ha).1, (h1 b hb').1] at hx
        exact mul_left_cancel₀ (by linarith : -(3 * c) ≠ 0) hx
      · rw [(h1 a ha).2, (h2 b hb' hb'').2] at hy2
        have : (3 * b - 1) * (p.im - y₀) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact (hd h).elim
      · rw [(h1 a ha).2, (h3 b hb').2] at hy2
        exact (hcase hy2.symm).elim
      · linarith
      · rw [(h2 a ha ha').2, (h2 b hb' hb'').2] at hy2
        have := mul_right_cancel₀ hd (add_left_cancel hy2)
        linarith
      · rw [(h2 a ha ha').1, (h3 b hb').1] at hx
        have : (3 * b - 2) * (p.re + c) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact (hpc h).elim
      · linarith
      · linarith
      · rw [(h3 a ha).1, (h3 b hb').1] at hx
        have := mul_right_cancel₀ hpc (add_left_cancel hx)
        linarith
    -- position of the three pieces
    have hpos : ∀ x ∈ I, -1 ≤ X x ∧ X x < 1 / 2 ∧ |Y x| ≤ 1 ∧
        (0 ≤ X x → |Y x| ≤ 1 / 2 → x = 0) ∧ X x ≤ ρ := by
      intro x hx
      rcases htri x with h | ⟨h, h'⟩ | h
      · rw [(h1 x h).1, (h1 x h).2]
        have hm := mul_nonneg hc0.le hx.1
        have hm' : c * x ≤ 1 / 4 := by nlinarith
        refine ⟨by nlinarith, by nlinarith, hy.trans (by norm_num), fun h0 _ => ?_, by nlinarith⟩
        have : c * x = 0 := by nlinarith
        exact (mul_eq_zero.1 this).resolve_left hc0.ne'
      · rw [(h2 x h h').1, (h2 x h h').2]
        have ht : (3 * x - 1) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨by linarith, by linarith, abs_le.2 ⟨?_, ?_⟩, fun h0 _ => by linarith,
          by linarith⟩
        · nlinarith [mul_le_mul_of_nonneg_left hpim.1 ht.1,
            mul_le_mul_of_nonneg_left hy'.1 (sub_nonneg.2 ht.2)]
        · nlinarith [mul_le_mul_of_nonneg_left hpim.2 ht.1,
            mul_le_mul_of_nonneg_left hy'.2 (sub_nonneg.2 ht.2)]
      · rw [(h3 x h).1, (h3 x h).2]
        have ht : (3 * x - 2) ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
        have e1 : -c + (3 * x - 2) * (p.re + c) =
            (1 - (3 * x - 2)) * (-c) + (3 * x - 2) * p.re := by ring
        refine ⟨?_, ?_, abs_le.2 hpim, fun h0 h12 => ?_, ?_⟩
        · rw [e1]
          nlinarith [mul_le_mul_of_nonneg_left hpre ht.1.le,
            mul_le_mul_of_nonneg_left (by linarith : (-1 : ℝ) ≤ -c) (sub_nonneg.2 ht.2)]
        · rw [e1]
          nlinarith [mul_le_mul_of_nonneg_left hr.le ht.1.le,
            mul_nonneg hc0.le (sub_nonneg.2 ht.2)]
        · exfalso
          rcases hb with h4 | h4
          · rw [e1, h4] at h0
            nlinarith [mul_nonneg hc0.le (sub_nonneg.2 ht.2), ht.1]
          · rw [h4] at h12; norm_num at h12
        · rw [e1]
          have hpρ : p.re ≤ ρ := hp.1.2
          nlinarith [mul_le_mul_of_nonneg_left hpρ ht.1.le,
            mul_le_mul_of_nonneg_left (by linarith : -c ≤ ρ) (sub_nonneg.2 ht.2)]
    refine ⟨g, hgc.continuousOn, ?_, ?_, ?_, fun x hx => ?_, fun x hx => (hpos x hx).2.1,
      fun x hx h0 h12 => (hpos x hx).2.2.2.1 h0 h12⟩
    · intro a _ b _ h
      have hx : X a = X b := congrArg Complex.re h
      have hy2 : Y a = Y b := congrArg Complex.im h
      rcases le_total a b with hab | hab
      · exact hinj a b hab hx hy2
      · exact (hinj b a hab hx.symm hy2.symm).symm
    · apply Complex.ext
      · show X 0 = 0
        rw [(h1 0 (by norm_num)).1, mul_zero]
      · exact (h1 0 (by norm_num)).2
    · apply Complex.ext
      · show X 1 = p.re
        rw [(h3 1 (by norm_num)).1]; ring
      · exact (h3 1 (by norm_num)).2
    · have := hpos x hx
      exact ⟨⟨this.1, this.2.2.2.2⟩, this.2.2.1⟩

/-- The route through the square and back along `α`. -/
theorem exists_route (B : EndBox) (hF : IsOpenEmbedding B.F) (T : Tube) (hT : T.valid)
    (α : Curve) (hα : α.Simple) (hin : ∀ s ∈ Ioc (0 : ℝ) 1, α.run s ∈ half)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2)
    (hext : Disjoint α.trace (B.F '' {z ∈ EndBox.frame | ρ ≤ z.re ∧ |z.im| ≤ 2}))
    (h0 : α.run 0 ∉ B.F '' square ρ) (h1 : α.run 1 ∈ B.F '' interior (square ρ))
    (harea : B.area ⊆ half) (t : ℕ → ℝ) (t0 : t 0 = 1) (tn : t T.n = 0)
    (hanti : ∀ i < T.n, t (i + 1) ≤ t i)
    (hsub : ∀ i < T.n, α.run '' Icc (t (i + 1)) (t i) ⊆ T.patch i)
    (henter : ∀ s ∈ I, α.run s ∈ B.F '' square ρ → t 1 ≤ s)
    (hsq : B.F '' square ρ ⊆ T.patch 0) :
    ∃ δ > 0, ∀ x : Curve, x.start ∈ B.v →
      x.trace ⊆ B.F '' {z ∈ EndBox.frame | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1 / 2} →
      ∃ r : Curve, r.start = x.start ∧ r.finish = α.start ∧ r.Simple ∧ r.openTrace ⊆ half ∧
        r.trace ∩ x.trace ⊆ {x.start} ∧ B.exterior r.rev ∧ r.trace ⊆ B.F '' square ρ ∪ α.trace ∧
        ∃ a, T.division a ∧ ∀ i, i < T.n → ∀ z ∈ (r.part (a i) (a (i + 1))).trace,
          sBall z δ ∩ closure half ⊆ T.patch i := by
  have hn : 0 < T.n := hT.1
  have hρ1 : ρ ≤ 1 := by linarith
  have hsf := square_frame hρ1
  have hrc := N11_3Fin.run_cont α
  -- the margins
  set K : ℕ → Set Sph := fun i => if i = 0 then B.F '' square ρ ∪ α.run '' Icc (t 1) 1
    else α.run '' Icc (t (i + 1)) (t i) with hK
  have hle : ∀ i, i ≤ T.n → t i ≤ 1 := by
    intro i
    induction i with
    | zero => exact fun _ => t0.le
    | succ i ih => exact fun h => (hanti i (by omega)).trans (ih (by omega))
  have hge : ∀ j i, i + j = T.n → 0 ≤ t i := by
    intro j
    induction j with
    | zero => intro i h; rw [Nat.add_zero] at h; rw [h, tn]
    | succ j ih => exact fun i h => (ih (i + 1) (by omega)).trans (hanti i (by omega))
  have ht0 : ∀ i, i ≤ T.n → 0 ≤ t i := fun i hi => hge (T.n - i) i (by omega)
  have hmono : ∀ i j, i ≤ j → j ≤ T.n → t j ≤ t i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (hanti j (by omega)).trans (ih (by omega))
  have hKc : ∀ i < T.n, IsCompact (K i) ∧ K i ⊆ T.patch i := by
    intro i hi
    have hIcc : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → IsCompact (α.run '' Icc a b) := fun a b ha hb =>
      isCompact_Icc.image_of_continuousOn (hrc.mono (Icc_subset_Icc ha hb))
    by_cases h : i = 0
    · subst h
      have e : K 0 = B.F '' square ρ ∪ α.run '' Icc (t 1) 1 := ite_eq_left rfl
      rw [e]
      refine ⟨((square_compact hρ1).image hF.continuous).union (hIcc _ _ (ht0 1 hn) le_rfl),
        union_subset hsq ?_⟩
      have := hsub 0 hn
      rwa [t0] at this
    · have e : K i = α.run '' Icc (t (i + 1)) (t i) := ite_eq_right h
      rw [e]
      exact ⟨hIcc _ _ (ht0 _ hi) (hle i hi.le), hsub i hi⟩
  have hcol : ∀ i, ∃ r > 0, i < T.n → ∀ p ∈ K i, ∀ q, sdist p q < r → q ∈ T.patch i := by
    intro i
    by_cases hi : i < T.n
    · obtain ⟨r, hr, h⟩ := N11_4D.collar (hKc i hi).1 (hT.2 i hi) (hKc i hi).2
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (hi h).elim⟩
  choose rad hrad hradc using hcol
  have hne : (Finset.range T.n).Nonempty := Finset.nonempty_range_iff.2 hn.ne'
  set δ := (Finset.range T.n).inf' hne rad with hδ
  have hδ0 : 0 < δ := (Finset.lt_inf'_iff hne).2 fun i _ => hrad i
  refine ⟨δ, hδ0, fun x hxv hxt => ?_⟩
  -- the first entry of `α` into the square
  have hQc : IsClosed (B.F '' square ρ) := ((square_compact hρ1).image hF.continuous).isClosed
  set E : Set ℝ := I ∩ α.run ⁻¹' (B.F '' square ρ) with hE
  have hEc : IsCompact E := isCompact_Icc.of_isClosed_subset
    (hrc.preimage_isClosed_of_isClosed isClosed_Icc hQc) inter_subset_left
  have hEne : E.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, image_mono interior_subset h1⟩
  obtain ⟨τ, hτE, hτmin⟩ := hEc.exists_isLeast hEne
  have hτI : τ ∈ I := hτE.1
  have hτ0 : 0 < τ := by
    refine hτI.1.lt_of_ne fun h => h0 ?_
    rw [h]
    exact hτE.2
  have ht1τ : t 1 ≤ τ := henter τ hτI hτE.2
  obtain ⟨p, hp, hpτ⟩ := hτE.2
  have hfirst : ∀ s ∈ I, α.run s ∈ B.F '' square ρ → τ ≤ s := fun s hs h => hτmin ⟨hs, h⟩
  have hpbd : p ∉ interior (square ρ) := by
    intro hpi
    have ho : IsOpen (B.F '' interior (square ρ)) := hF.isOpenMap _ isOpen_interior
    have hmem : α.run τ ∈ B.F '' interior (square ρ) := hpτ ▸ mem_image_of_mem _ hpi
    have h2 : ∀ᶠ s in 𝓝[I] τ, α.run s ∈ B.F '' interior (square ρ) :=
      (hrc τ hτI).tendsto.eventually (ho.mem_nhds hmem)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h2
    set s := max 0 (τ - ε / 2) with hs
    have hsτ : s < τ := max_lt hτ0 (by linarith)
    have hsI : s ∈ I := ⟨le_max_left _ _, hsτ.le.trans hτI.2⟩
    have hsb : s ∈ Metric.ball τ ε := by
      rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hsτ)]
      linarith [le_max_right 0 (τ - ε / 2)]
    exact (hfirst s hsI (image_mono interior_subset (hb ⟨hsb, hsI⟩))).not_gt hsτ
  have hpb : p.re = -1 ∨ |p.im| = 1 := by
    by_contra h
    rw [not_or] at h
    apply hpbd
    rcases hp with ⟨⟨a1, a2⟩, a3⟩
    have hp2 : p.re ≠ ρ := by
      intro h2
      refine hext.ne_of_mem (show α.run τ ∈ α.trace from ⟨τ, hτI, rfl⟩) ⟨p, ⟨hsf ⟨⟨a1, a2⟩, a3⟩, ?_,
        a3.trans (by norm_num)⟩, rfl⟩ hpτ.symm
      rw [h2]
    have hU : IsOpen {z : ℂ | z.re ∈ Ioo (-1) ρ ∧ |z.im| < 1} :=
      (isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    refine interior_maximal (s := square ρ) ?_ hU
      ⟨⟨lt_of_le_of_ne a1 (Ne.symm h.1), lt_of_le_of_ne a2 hp2⟩, lt_of_le_of_ne a3 h.2⟩
    exact fun z hz => ⟨Ioo_subset_Icc_self hz.1, hz.2.le⟩
  have hpr : p.re < ρ := by
    by_contra h
    exact hext.ne_of_mem (show α.run τ ∈ α.trace from ⟨τ, hτI, rfl⟩) ⟨p, ⟨hsf hp, not_lt.1 h,
      hp.2.trans (by norm_num)⟩, rfl⟩ hpτ.symm
  obtain ⟨z0, ⟨hz0f, hz0r⟩, hz0⟩ := hxv
  have hz0x : z0.re ∈ Icc (0 : ℝ) 2 ∧ |z0.im| ≤ 1 / 2 := by
    obtain ⟨z, ⟨_, hz⟩, h⟩ := hxt (show x.start ∈ x.trace from ⟨0, N11_3Fin.I0, rfl⟩)
    have : z = z0 := hF.injective (h.trans hz0.symm)
    exact this ▸ hz
  obtain ⟨g, hgc, hgi, hg0, hg1, hgQ, hgr, hgx⟩ :=
    exists_connector hz0x.2 hρ0 hp hpb (hpr.trans hρ)
  -- the path
  set f : ℝ → Sph := fun u => if u ≤ 1 / 2 then B.F (g (2 * u)) else α.run (τ * (2 - 2 * u))
    with hf
  have hfa : ∀ u, u ≤ 1 / 2 → f u = B.F (g (2 * u)) := fun u h => ite_eq_left h
  have hfb : ∀ u, 1 / 2 ≤ u → f u = α.run (τ * (2 - 2 * u)) := by
    intro u h
    rcases h.eq_or_lt with h | h
    · subst h
      rw [hfa _ le_rfl]
      norm_num [hg1]
      exact hpτ
    · exact ite_eq_right h.not_ge
  have hmA : ∀ u ∈ I, u ≤ 1 / 2 → 2 * u ∈ I := fun u hu h =>
    ⟨by linarith [hu.1], by linarith⟩
  have hmB : ∀ u ∈ I, 1 / 2 ≤ u → τ * (2 - 2 * u) ∈ Icc 0 τ := fun u hu h =>
    ⟨mul_nonneg hτ0.le (by linarith [hu.2]), mul_le_of_le_one_right hτ0.le (by linarith)⟩
  have hmB' : ∀ u ∈ I, 1 / 2 ≤ u → τ * (2 - 2 * u) ∈ I := fun u hu h =>
    Icc_subset_Icc le_rfl hτI.2 (hmB u hu h)
  have hfc : ContinuousOn f I := by
    have hI : I = Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hI]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine ContinuousOn.congr ?_ (fun u hu => hfa u hu.2)
      refine hF.continuous.comp_continuousOn (hgc.comp (by fun_prop) fun u hu => ?_)
      exact hmA u ⟨hu.1, by linarith [hu.2]⟩ hu.2
    · refine ContinuousOn.congr ?_ (fun u hu => hfb u hu.1)
      refine hrc.comp (by fun_prop) fun u hu => ?_
      exact hmB' u ⟨by linarith [hu.1], hu.2⟩ hu.1
  have hαi : InjOn α.run I := hα
  have hext2 : Disjoint α.trace (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) :=
    have hs : {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2} ⊆
        {z ∈ EndBox.frame | ρ ≤ z.re ∧ |z.im| ≤ 2} :=
      fun z hz => ⟨hz.1, hρ.le.trans hz.2.1, hz.2.2⟩
    hext.mono_right (image_mono hs)
  have hcross : ∀ u ∈ I, ∀ v ∈ I, u ≤ 1 / 2 → 1 / 2 < v → f u ≠ f v := by
    intro u hu v hv hu' hv' h
    rw [hfa u hu', hfb v hv'.le] at h
    have h2 := hfirst _ (hmB' v hv hv'.le) (h ▸ mem_image_of_mem _ (hgQ (hmA u hu hu')))
    have h3 : τ * (2 - 2 * v) < τ := mul_lt_of_lt_one_right hτ0 (by linarith)
    exact h2.not_gt h3
  have hfi : InjOn f I := by
    intro u hu v hv h
    rcases le_or_gt u (1 / 2) with hu' | hu' <;> rcases le_or_gt v (1 / 2) with hv' | hv'
    · rw [hfa u hu', hfa v hv'] at h
      have := hgi (hmA u hu hu') (hmA v hv hv') (hF.injective h)
      linarith
    · exact (hcross u hu v hv hu' hv' h).elim
    · exact (hcross v hv u hu hv' hu' h.symm).elim
    · rw [hfb u hu'.le, hfb v hv'.le] at h
      have := hαi (hmB' u hu hu'.le) (hmB' v hv hv'.le) h
      have := mul_left_cancel₀ hτ0.ne' this
      linarith
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj (γ := f) hfc hfi
  set r := Curve.ofFun f with hr
  have hrun : ∀ u ∈ I, r.run (φ u) = f u := hφ.run
  have hsurj : ∀ s ∈ I, ∃ u ∈ I, φ u = s := by
    intro s hs
    exact intermediate_value_Icc (zero_le_one' ℝ) hφ.cont.continuousOn
      (show s ∈ Icc (φ 0) (φ 1) by rw [hφ.zero, hφ.one]; exact hs)
  have hstart : r.start = x.start := by
    have := hrun 0 N11_3Fin.I0
    rw [hφ.zero, hfa 0 (by norm_num), mul_zero, hg0] at this
    change r.run 0 = x.start
    rw [this, ← hz0]
    congr 1
    apply Complex.ext <;> simp [hz0r]
  have hfin : r.finish = α.start := by
    have := hrun 1 N11_3Fin.I1
    rw [hφ.one, hfb 1 (by norm_num), show τ * (2 - 2 * 1) = 0 by ring] at this
    exact this
  have hrimg : ∀ s ∈ I, ∃ u ∈ I, φ u = s ∧ r.run s = f u := by
    intro s hs
    obtain ⟨u, hu, h⟩ := hsurj s hs
    exact ⟨u, hu, h, h ▸ hrun u hu⟩
  have htr : ∀ z ∈ r.trace, ∃ u ∈ I, z = f u := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := hz
    obtain ⟨u, hu, -, h⟩ := hrimg s hs
    exact ⟨u, hu, h⟩
  have hsqα : r.trace ⊆ B.F '' square ρ ∪ α.trace := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := htr z hz
    rcases le_or_gt u (1 / 2) with h | h
    · rw [hfa u h]
      exact Or.inl (mem_image_of_mem _ (hgQ (hmA u hu h)))
    · rw [hfb u h.le]
      exact Or.inr ⟨_, hmB' u hu h.le, rfl⟩
  refine ⟨r, hstart, hfin, ?_, ?_, ?_, ⟨?_, ?_⟩, hsqα, ?_⟩
  · intro a ha b hb h
    obtain ⟨u, hu, rfl, h1'⟩ := hrimg a ha
    obtain ⟨v, hv, rfl, h2'⟩ := hrimg b hb
    rw [h1', h2'] at h
    rw [hfi hu hv h]
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := hz
    obtain ⟨u, hu, hus, h⟩ := hrimg s (Ioo_subset_Icc_self hs)
    rw [h]
    have hu1 : u < 1 := by
      refine hu.2.lt_of_ne fun h' => ?_
      rw [h', hφ.one] at hus
      exact hs.2.ne hus.symm
    rcases le_or_gt u (1 / 2) with h' | h'
    · rw [hfa u h']
      exact harea (mem_image_of_mem _ (hsf (hgQ (hmA u hu h'))))
    · rw [hfb u h'.le]
      exact hin _ ⟨mul_pos hτ0 (by linarith), (hmB' u hu h'.le).2⟩
  · rintro z ⟨hz, hzx⟩
    obtain ⟨u, hu, rfl⟩ := htr z hz
    obtain ⟨w, ⟨hwf, hw⟩, hwe⟩ := hxt hzx
    rw [mem_singleton_iff, ← hstart]
    rcases le_or_gt u (1 / 2) with h | h
    · rw [hfa u h] at hwe ⊢
      have hwg : w = g (2 * u) := hF.injective hwe
      rw [hwg] at hw
      have hu0 := hgx _ (hmA u hu h) hw.1.1 hw.2
      rw [hu0, hg0, hstart, ← hz0]
      congr 1
      apply Complex.ext <;> simp [hz0r]
    · rw [hfb u h.le] at hwe
      have hwr : w.re < ρ := by
        by_contra h'
        exact hext.ne_of_mem (show α.run (τ * (2 - 2 * u)) ∈ α.trace from ⟨_, hmB' u hu h.le, rfl⟩)
          ⟨w, ⟨hwf, not_lt.1 h', hw.2.trans (by norm_num)⟩, rfl⟩ hwe.symm
      have hwQ : w ∈ square ρ :=
        ⟨⟨by linarith [hw.1.1], by linarith⟩, hw.2.trans (by norm_num)⟩
      have h2 := hfirst _ (hmB' u hu h.le) (hwe ▸ mem_image_of_mem _ hwQ)
      have h3 : τ * (2 - 2 * u) < τ := mul_lt_of_lt_one_right hτ0 (by linarith)
      exact (h2.not_gt h3).elim
  · show r.rev.finish ∈ B.v
    rw [N31_6.finish_rev, hstart, ← hz0]
    exact mem_image_of_mem _ ⟨hz0f, hz0r⟩
  · rw [N10_7Fin.rev_trace, disjoint_left]
    intro z hz hzX
    obtain ⟨u, hu, rfl⟩ := htr z hz
    obtain ⟨w, ⟨_, hw1, hw2⟩, hwe⟩ := hzX
    rcases le_or_gt u (1 / 2) with h | h
    · rw [hfa u h] at hwe
      have hwg : w = g (2 * u) := hF.injective hwe
      rw [hwg] at hw1
      exact (hgr _ (hmA u hu h)).not_ge hw1
    · rw [hfb u h.le] at hwe
      exact hext2.ne_of_mem (show α.run (τ * (2 - 2 * u)) ∈ α.trace from ⟨_, hmB' u hu h.le, rfl⟩)
        ⟨w, ⟨‹w ∈ EndBox.frame›, hw1, hw2⟩, rfl⟩ hwe.symm
  · set u : ℕ → ℝ := fun i => if i = 0 then 0 else 1 - t i / (2 * τ) with hu
    have hu0 : u 0 = 0 := ite_eq_left rfl
    have hus : ∀ i, i ≠ 0 → u i = 1 - t i / (2 * τ) := fun i h => ite_eq_right h
    have htτ : ∀ i, i ≠ 0 → i ≤ T.n → t i ≤ τ := fun i hi h =>
      (hmono 1 i (Nat.one_le_iff_ne_zero.2 hi) h).trans ht1τ
    have huh : ∀ i, i ≠ 0 → i ≤ T.n → 1 / 2 ≤ u i ∧ u i ≤ 1 := by
      intro i hi h
      rw [hus i hi]
      have h1' : t i / (2 * τ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith [htτ i hi h]
      have h2' : 0 ≤ t i / (2 * τ) := div_nonneg (ht0 i h) (by linarith)
      constructor <;> linarith
    have huI : ∀ i, i ≤ T.n → u i ∈ I := by
      intro i hi
      by_cases h : i = 0
      · rw [h, hu0]; exact N11_3Fin.I0
      · exact ⟨by linarith [(huh i h hi).1], (huh i h hi).2⟩
    have hum : ∀ i < T.n, u i ≤ u (i + 1) := by
      intro i hi
      by_cases h : i = 0
      · rw [h, hu0]
        exact (huI 1 hn).1
      · rw [hus i h, hus (i + 1) (Nat.succ_ne_zero _)]
        have := div_le_div_of_nonneg_right (hanti i hi) (show 0 ≤ 2 * τ by linarith)
        linarith
    have hback : ∀ i, i ≠ 0 → τ * (2 - 2 * u i) = t i := by
      intro i hi
      rw [hus i hi]
      field_simp
      ring
    refine ⟨fun i => φ (u i), ⟨by simp only [hu0, hφ.zero], ?_, fun i hi => hφ.mono (hum i hi)⟩,
      fun i hi z hz => ?_⟩
    · have hn0 : T.n ≠ 0 := hn.ne'
      simp only [hus _ hn0, tn, zero_div, sub_zero, hφ.one]
    · have hi' : i + 1 ≤ T.n := hi
      have hz' : z ∈ K i := by
        rw [N15_1.trace_part _ (hφ.mem (huI i hi.le)).1 (hφ.mono (hum i hi))
          (hφ.mem (huI _ hi')).2] at hz
        obtain ⟨s, hs, rfl⟩ := hz
        obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (hum i hi) hφ.cont.continuousOn hs
        have hvI : v ∈ I := ⟨(huI i hi.le).1.trans hv.1, hv.2.trans (huI _ hi').2⟩
        rw [hrun v hvI]
        have h1u := huh (i + 1) (Nat.succ_ne_zero _) hi'
        by_cases h : i = 0
        · subst h
          have e : K 0 = B.F '' square ρ ∪ α.run '' Icc (t 1) 1 := ite_eq_left rfl
          rw [e]
          rcases le_or_gt v (1 / 2) with h' | h'
          · rw [hfa v h']
            exact Or.inl (mem_image_of_mem _ (hgQ (hmA v hvI h')))
          · rw [hfb v h'.le]
            refine Or.inr (mem_image_of_mem _ ⟨?_, (hmB' v hvI h'.le).2⟩)
            have hv2 : v ≤ u (0 + 1) := hv.2
            have := hback 1 one_ne_zero
            simp only [zero_add] at hv2
            nlinarith
        · have e : K i = α.run '' Icc (t (i + 1)) (t i) := ite_eq_right h
          rw [e]
          have hv1 : 1 / 2 ≤ v := (huh i h hi.le).1.trans hv.1
          rw [hfb v hv1]
          refine mem_image_of_mem _ ⟨?_, ?_⟩
          · rw [← hback (i + 1) (Nat.succ_ne_zero _)]
            exact mul_le_mul_of_nonneg_left (by linarith [hv.2]) hτ0.le
          · rw [← hback i h]
            exact mul_le_mul_of_nonneg_left (by linarith [hv.1]) hτ0.le
      rintro q ⟨hq, -⟩
      refine hradc i hi z hz' q (lt_of_lt_of_le hq ?_)
      exact Finset.inf'_le _ (Finset.mem_range.2 hi)

end IGBlueprint.Lib.N11_4Ro
