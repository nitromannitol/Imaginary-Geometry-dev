import IGBlueprint.Lib.N6_5FinMatch

/-!
# Node 6.5: the common tail of two holders

* `through_share`: the part up to an early visit of `K` is common;
* `choice`: for two holders with a common tail beside which the resampled curves have late
  contacts with the opposite shore, a closed set `J` of that shore, met by the holders late only,
  which both resampled curves visit with positive probability; the tail is off the near shore
  between its visits of `J`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_5Fin

open IGBlueprint IGBlueprint.Lib.N5_3Fin
open N15_4Fin (ft_mem)

local notation "I" => unitInterval

variable {τ : Side} {K : Set Sph}

theorem through_share (hK : IsClosed K) {x₁ x₂ : Curve} (h1 : x₁.Simple) (h2 : x₂.Simple)
    {a u : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hu : 0 < u) (hu1 : u ≤ 1)
    (h : x₁.part 0 a = x₂.part 0 u) (hf0 : 0 < x₁.firstTime K) (hf : x₁.firstTime K < a) :
    x₁.through K = x₂.through K ∧ x₂.firstTime K < u := by
  obtain ⟨θ, hθ⟩ := share h1 h2 le_rfl ha ha1 le_rfl hu hu1 h
  have i0 : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have ie : x₁.firstTime K ∈ Icc 0 a := ⟨hf0.le, hf.le⟩
  have hvis : x₂.run (θ (x₁.firstTime K)) ∈ K := by
    rw [hθ.run _ ie]; exact first_spec hK (hf.trans_le ha1)
  have hlt : θ (x₁.firstTime K) < u := by
    have := hθ.mono ie (right_mem_Icc.2 ha.le) hf
    rwa [hθ.right] at this
  have hθ0 : 0 ≤ θ (x₁.firstTime K) := (hθ.mem _ ie).1
  have he : x₂.firstTime K = θ (x₁.firstTime K) := by
    refine le_antisymm (first_le ⟨hθ0, hlt.le.trans hu1⟩ hvis) ?_
    by_contra hn
    have hn' := not_le.1 hn
    have hmem : x₂.firstTime K ∈ Icc 0 u := ⟨(ft_mem K x₂).1, (hn'.trans hlt).le⟩
    obtain ⟨r, hr, hre⟩ := hθ.surj _ hmem
    have hK2 : x₂.run (x₂.firstTime K) ∈ K := first_spec hK ((hn'.trans hlt).trans_le hu1)
    rw [← hre, hθ.run r hr] at hK2
    refine first_min hr.1 ?_ hK2
    rw [← hre, hθ.mono.lt_iff_lt hr ie] at hn'
    exact hn'
  refine ⟨?_, he ▸ hlt⟩
  rw [Curve.through, Curve.through, he, hθ.part h1 h2 le_rfl ha1 le_rfl hu1 i0 ie hf0, hθ.left]

/-- The real points visited before a time are bounded. -/
theorem bounded_before {y : Curve} (hy : Good y) {s : ℝ} (hs : s < 1) :
    ∃ B, ∀ t ∈ Icc 0 s, ∀ x : ℝ, y.run t = realPt x → |x| < B := by
  have hS : IsClosed (y.run '' Icc 0 s) :=
    (isCompact_Icc.image (N17_2Window.continuous_run y)).isClosed
  have hp : (id pole : Sph) ∉ y.run '' Icc 0 s := by
    rintro ⟨t, ht, he⟩
    exact (ht.2.trans_lt hs).ne (hy.1 ⟨ht.1, (ht.2.trans hs.le)⟩ ⟨zero_le_one, le_rfl⟩
      (he.trans hy.2.2.1.symm))
  obtain ⟨M, hM⟩ := (compact_reals continuousOn_id hS hp).isBounded.exists_norm_le
  refine ⟨M + 1, fun t ht x he => ?_⟩
  have := hM x ⟨t, ht, he⟩
  rw [Real.norm_eq_abs] at this
  linarith

theorem abs_sign_mul (σ : Side) {r : ℝ} (hr : 0 ≤ r) : |σ.sign * r| = r := by
  rw [abs_mul, abs_of_nonneg hr]
  cases σ <;> simp [Side.sign]

/-- The closed sets of the shore used for landings. -/
def landings (σ : Side) : Set (Set Sph) :=
  (range fun q : {q : ℚ × ℚ // (0 : ℝ) < q.1} => bar σ q.1.1 q.1.2) ∪
    range fun B : {B : ℚ // (0 : ℝ) < B} => farBar σ B

theorem landings_countable (σ : Side) : (landings σ).Countable :=
  (countable_range _).union (countable_range _)

theorem landings_closed {σ : Side} {J : Set Sph} (h : J ∈ landings σ) :
    IsClosed J ∧ J ⊆ shore σ := by
  rcases h with ⟨q, rfl⟩ | ⟨B, rfl⟩
  · exact ⟨isClosed_bar _ _ _, bar_shore q.2⟩
  · exact ⟨isClosed_farBar _ _, farBar_shore B.2⟩

variable {k b : ℝ} {w : Word}

/-- **A common landing.** -/
theorem choice (hk : ordinary k) (hw : w.legal) (hb : -2 < b) {x₁ x₂ : Curve} (h1 : Good x₁)
    (h2 : Good x₂) (g1 : ∀ᵐ y ∂N5_3Fin.resample k w b τ h1, Good y ∧ Far τ.opp y)
    (g2 : ∀ᵐ y ∂N5_3Fin.resample k w b τ h2, Good y ∧ Far τ.opp y) {s₀ s₀' : ℝ} (hs₀ : 0 < s₀)
    (hs₀1 : s₀ < 1) (hs₀' : 0 < s₀') (hs₀1' : s₀' < 1) (ht₀ : x₁.part s₀ 1 = x₂.part s₀' 1) :
    ∃ J ∈ landings τ.opp, ∃ s s', s₀ ≤ s ∧ s < 1 ∧ s₀' ≤ s' ∧ s' < 1 ∧
      x₁.part s 1 = x₂.part s' 1 ∧ (∀ t ∈ Icc 0 s, x₁.run t ∉ J) ∧ (∀ t ∈ Icc 0 s', x₂.run t ∉ J) ∧
      0 < N5_3Fin.resample k w b τ h1 {y | y.firstTime J < 1} ∧
      0 < N5_3Fin.resample k w b τ h2 {y | y.firstTime J < 1} ∧
      ∀ t₁ ∈ Ioo s 1, ∀ t₂ ∈ Ioo s 1, x₁.run t₁ ∈ J → x₁.run t₂ ∈ J →
        ∀ q ∈ Icc (min t₁ t₂) (max t₁ t₂), x₁.run q ∉ shore τ := by
  obtain ⟨θ, hθ⟩ := share h1.1 h2.1 hs₀.le hs₀1 le_rfl hs₀'.le hs₀1' le_rfl ht₀
  have i1 : (1 : ℝ) ∈ Icc s₀ 1 := ⟨hs₀1.le, le_rfl⟩
  have hprob : ∀ {x : Curve} (hx : Good x), IsProbabilityMeasure (N5_3Fin.resample k w b τ hx) := by
    intro x hx
    have := countable_disks (σ := τ) hx
    have : ∀ i : Disks τ x, IsProbabilityMeasure (armLaw k w b i) := prob_arm hk.1 hw hb
    have hP : IsProbabilityMeasure (armProd k w b τ x) := by unfold armProd; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (measurable_glue hx).aemeasurable).2 hP
  by_cases hcon : ∀ s : ℝ, s < 1 → ∃ t ∈ Ioo s 1, t ∈ contacts τ x₁
  · -- late contacts: a late common disk
    obtain ⟨B, hB⟩ := bounded_before h2 hs₀1'
    obtain ⟨i, R₁, R₂, ⟨c1, c2, c3, c4, c5⟩, hpos⟩ :=
      late_disk h1 hk hw hb hcon (g1.mono fun y hy => hy.2) hs₀.le hs₀1 B
    have hcl := isClosed_bar τ.opp R₁ R₂
    have hpole := pole_bar τ.opp R₁ R₂
    have mf : (representative i).first ∈ Icc s₀ 1 := ⟨c1.le, (rep_mem i).1.2⟩
    have ml : (representative i).last ∈ Icc s₀ 1 :=
      ⟨c1.le.trans (rep_mem i).2.2.le, (rep_mem i).2.1.2⟩
    have hct : ∀ {t}, t ∈ Icc s₀ 1 → t ∈ contacts τ x₁ → θ t ∈ contacts τ x₂ := fun {t} ht h =>
      ⟨⟨hs₀'.le.trans (hθ.mem t ht).1, (hθ.mem t ht).2⟩, by
        show x₂.run (θ t) ∈ shore τ
        rw [hθ.run t ht]; exact h.2⟩
    have hno : Disjoint (Ioo (θ (representative i).first) (θ (representative i).last))
        (contacts τ x₂) := by
      rw [disjoint_left]
      intro q hq hqc
      obtain ⟨r, hr, rfl⟩ := hθ.surj q ⟨(hθ.mem _ mf).1.trans hq.1.le, hq.2.le.trans (hθ.mem _ ml).2⟩
      refine disjoint_left.1 (gap_left h1 (rep_info i).1 (rep_info i).2.1)
        (show r ∈ _ from ⟨(hθ.mono.lt_iff_lt mf hr).1 hq.1, (hθ.mono.lt_iff_lt hr ml).1 hq.2⟩)
        ⟨⟨hs₀.le.trans hr.1, hr.2⟩, ?_⟩
      have h3 : x₂.run (θ r) ∈ shore τ := hqc.2
      rwa [hθ.run r hr] at h3
    obtain ⟨j, -, -, hj⟩ := arm_transfer hk.1 hw hb h1 h2 i (hct mf (first_contact i))
      (hct ml (last_contact i)) (hθ.mono mf ml (rep_mem i).2.2) hno
      (hθ.part h1.1 h2.1 hs₀.le le_rfl hs₀'.le le_rfl mf ml (rep_mem i).2.2)
    refine ⟨bar τ.opp R₁ R₂, Or.inl ⟨⟨(R₁, R₂), c4⟩, rfl⟩, s₀, s₀', le_rfl, hs₀1, le_rfl, hs₀1', ht₀,
      ?_, ?_, hit_pos h1 hk hw hb hcl hpole hpos,
      hit_pos h2 hk hw hb hcl hpole (i := j) (by rw [hj]; exact hpos), ?_⟩
    · intro t ht hJ
      exact absurd (c5 t ⟨ht.1, ht.2.trans hs₀1.le⟩ hJ).1 (not_lt.2 (ht.2.trans c1.le))
    · rintro t ht ⟨r, hr, he⟩
      have h3 := hB t ht _ he.symm
      rw [abs_sign_mul _ (c4.le.trans hr.1)] at h3
      linarith [hr.1]
    · intro t₁ ht₁ t₂ ht₂ hJ1 hJ2 q hq hqS
      have a1 := c5 t₁ ⟨hs₀.le.trans ht₁.1.le, ht₁.2.le⟩ hJ1
      have a2 := c5 t₂ ⟨hs₀.le.trans ht₂.1.le, ht₂.2.le⟩ hJ2
      have hqi : q ∈ Ioo (representative i).first (representative i).last :=
        ⟨(lt_min a1.1 a2.1).trans_le hq.1, hq.2.trans_lt (max_lt a1.2 a2.2)⟩
      exact disjoint_left.1 (gap_left h1 (rep_info i).1 (rep_info i).2.1) hqi
        ⟨⟨(rep_mem i).1.1.trans hqi.1.le, hqi.2.le.trans (rep_mem i).2.1.2⟩, hqS⟩
  · -- no late contacts: a neighbourhood of the end
    push Not at hcon
    obtain ⟨r, hr, hrn⟩ := hcon
    obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hs₀1 hr)
    have is : s ∈ Icc s₀ 1 := ⟨(le_max_left _ _).trans hs.le, hs1.le⟩
    have hθs : θ s < 1 := by
      have := hθ.mono is i1 hs1
      rwa [hθ.right] at this
    obtain ⟨B, hB⟩ := bounded_before h1 hs1
    obtain ⟨B', hB'⟩ := bounded_before h2 hθs
    obtain ⟨R, hR⟩ := exists_rat_gt (max 0 (max B B'))
    have hR0 : (0 : ℝ) < R := (le_max_left _ _).trans_lt hR
    have hRB : B < R := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR
    have hRB' : B' < R := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR
    have hfull : ∀ {x : Curve} (hx : Good x)
        (_ : ∀ᵐ y ∂N5_3Fin.resample k w b τ hx, Good y ∧ Far τ.opp y),
        0 < N5_3Fin.resample k w b τ hx {y | y.firstTime (farBar τ.opp R) < 1} := by
      intro x hx hg
      have := hprob hx
      have h3 : ∀ᵐ y ∂N5_3Fin.resample k w b τ hx, y.firstTime (farBar τ.opp R) < 1 :=
        hg.mono fun y hy => tail_hit hy.1 hy.2 R
      rw [pos_iff_ne_zero]
      intro h0
      have h4 := measure_eq_zero_iff_ae_notMem.1 h0
      obtain ⟨y, hy1, hy2⟩ := (h3.and h4).exists
      exact hy2 hy1
    have hoffJ : ∀ {x : Curve} (hx : Good x) {q Bx : ℝ} (hq : q < 1)
        (_ : ∀ t ∈ Icc 0 q, ∀ y : ℝ, x.run t = realPt y → |y| < Bx) (_ : Bx < R),
        ∀ t ∈ Icc 0 q, x.run t ∉ farBar τ.opp R := by
      rintro x hx q Bx hq hBx hBR t ht (h | ⟨v, hv, he⟩)
      · exact (ht.2.trans_lt hq).ne (hx.1 ⟨ht.1, ht.2.trans hq.le⟩ ⟨zero_le_one, le_rfl⟩
          (h.trans hx.2.2.1.symm))
      · have h3 := hBx t ht _ he.symm
        have hv' : (R : ℝ) ≤ v := hv
        rw [abs_sign_mul _ (hR0.le.trans hv')] at h3
        linarith
    refine ⟨farBar τ.opp R, Or.inr ⟨⟨R, hR0⟩, rfl⟩, s, θ s, is.1, hs1, (hθ.mem s is).1, hθs, ?_,
      hoffJ h1 hs1 hB hRB, hoffJ h2 hθs hB' hRB', hfull h1 g1, hfull h2 g2, ?_⟩
    · rw [hθ.part h1.1 h2.1 hs₀.le le_rfl hs₀'.le le_rfl is i1 hs1, hθ.right]
    · intro t₁ ht₁ t₂ ht₂ _ _ q hq hqS
      have hq1 : s < q := (lt_min ht₁.1 ht₂.1).trans_le hq.1
      have hq2 : q < 1 := hq.2.trans_lt (max_lt ht₁.2 ht₂.2)
      exact hrn q ⟨(le_max_right _ _).trans_lt (hs.trans hq1), hq2⟩
        ⟨⟨(hs₀.le.trans is.1).trans hq1.le, hq2.le⟩, hqS⟩

end IGBlueprint.Lib.N6_5Fin
