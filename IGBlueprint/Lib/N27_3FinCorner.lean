import IGBlueprint.Lib.N27_3FinSame

/-!
# Node 27.3: the secants of two arcs at their first contact

Two curves `α`, `β` in the closed half-plane start at distinct real points and meet for the first
time at the interior point `p`. Their secants to `p` are normalized by principal values from the
starts (`A`, `B`). If `β` starts on the side `e` of `α`, both are read from one continuous argument
`Θ (u, v)` of `β v - α u` (`exists_cross`). Hence, for every local straightening `g` of `α` at `p`
with a pair lift, if `β` arrives from the side `e`, then the two branch integers agree (`corner`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint

/-- Two arcs from real starts to their first common point. -/
structure Arrive (α β : ℝ → ℂ) (s₀ s t₀ t : ℝ) (e : Side) : Prop where
  hs : s₀ < s
  ht : t₀ < t
  cα : ContinuousOn α (Icc s₀ s)
  cβ : ContinuousOn β (Icc t₀ t)
  meet : α s = β t
  only : ∀ u ∈ Icc s₀ s, ∀ v ∈ Icc t₀ t, α u = β v → u = s ∧ v = t
  up : ∀ u ∈ Icc s₀ s, 0 ≤ (α u).im
  up' : ∀ v ∈ Icc t₀ t, 0 ≤ (β v).im
  real : (α s₀).im = 0
  real' : (β t₀).im = 0
  side : 0 < e.sign * ((β t₀).re - (α s₀).re)

/-- A secant argument to the end of an arc, principal at the start. -/
structure Secant (α : ℝ → ℂ) (s₀ s : ℝ) (A : ℝ → ℝ) : Prop where
  cont : ContinuousOn A (Ico s₀ s)
  arg : ∀ u ∈ Ico s₀ s, ArgOf (A u) (α s - α u)
  start : A s₀ ∈ Icc 0 π

theorem sign_left : Side.left.sign = -1 := rfl
theorem sign_right : Side.right.sign = 1 := rfl

theorem wavg_lt {c d x y s : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hcd : c + d = 1) (hx : x < s)
    (hy : y ≤ s) : c * x + d * y < s := by
  have h1 := mul_lt_mul_of_pos_left hx hc
  have h2 := mul_le_mul_of_nonneg_left hy hd
  have h3 : c * s + d * s = s := by rw [← add_mul, hcd, one_mul]
  linarith

theorem corner_open (s t : ℝ) : IsOpen {q : ℝ × ℝ | ¬ (s ≤ q.1 ∧ t ≤ q.2)} := by
  have : {q : ℝ × ℝ | ¬ (s ≤ q.1 ∧ t ≤ q.2)} = {q | q.1 < s} ∪ {q | q.2 < t} := by
    ext q; simp only [mem_ofPred_eq, mem_union, not_and_or, not_le]
  rw [this]
  exact (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_snd continuous_const)

theorem corner_simply {s₀ s t₀ t : ℝ} (hs : s₀ < s) (ht : t₀ < t) :
    IsSimplyConnected {q : ℝ × ℝ | ¬ (s ≤ q.1 ∧ t ≤ q.2)} := by
  have hstar : StarConvex ℝ ((s₀, t₀) : ℝ × ℝ) {q : ℝ × ℝ | ¬ (s ≤ q.1 ∧ t ≤ q.2)} := by
    rintro ⟨u, v⟩ hq a b ha hb hab ⟨h1, h2⟩
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at h1 h2
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this
      exact hq ⟨by linarith, by linarith⟩
    refine hq ⟨?_, ?_⟩
    · show s ≤ u
      by_contra! h
      exact absurd (wavg_lt ha' hb hab hs h.le) (not_lt.2 h1)
    · show t ≤ v
      by_contra! h
      exact absurd (wavg_lt ha' hb hab ht h.le) (not_lt.2 h2)
  have : ContractibleSpace {q : ℝ × ℝ | ¬ (s ≤ q.1 ∧ t ≤ q.2)} :=
    hstar.contractibleSpace ⟨(s₀, t₀), fun h => absurd h.1 (not_le.2 hs)⟩
  exact (inferInstance : SimplyConnectedSpace {q : ℝ × ℝ | ¬ (s ≤ q.1 ∧ t ≤ q.2)})

/-- Base value of the cross argument. -/
def base (e : Side) : ℝ := e.select π 0

variable {α β : ℝ → ℂ} {s₀ s t₀ t : ℝ} {e : Side}

theorem Arrive.base_arg (h : Arrive α β s₀ s t₀ t e) : ArgOf (base e) (β t₀ - α s₀) := by
  have h1 : β t₀ - α s₀ = (((β t₀).re - (α s₀).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [h.real, h.real'])
  have h2 := h.side
  rw [h1]
  cases e
  · rw [sign_left] at h2
    have h3 := argOf_neg (argOf_of_pos (show 0 < -((β t₀).re - (α s₀).re) by linarith))
    simpa [base, Side.select] using h3
  · rw [sign_right, one_mul] at h2
    exact argOf_of_pos h2

/-- **One continuous argument of `β v - α u` gives both normalized secants.** -/
theorem exists_cross (h : Arrive α β s₀ s t₀ t e) {A B : ℝ → ℝ} (hA : Secant α s₀ s A)
    (hB : Secant β t₀ t B) : ∃ Θ : ℝ × ℝ → ℝ,
      ContinuousOn Θ {q | q.1 ∈ Icc s₀ s ∧ q.2 ∈ Icc t₀ t ∧ ¬ (s ≤ q.1 ∧ t ≤ q.2)} ∧
      (∀ u ∈ Icc s₀ s, ∀ v ∈ Icc t₀ t, ¬ (s ≤ u ∧ t ≤ v) → ArgOf (Θ (u, v)) (β v - α u)) ∧
      (∀ u ∈ Ico s₀ s, A u = Θ (u, t)) ∧ ∀ v ∈ Ico t₀ t, B v = Θ (s, v) + e.sign * π := by
  have hs := h.hs
  have ht := h.ht
  have hpi := Real.pi_pos
  let pr (a b u : ℝ) : ℝ := max a (min b u)
  have hpr {a b : ℝ} (hab : a ≤ b) (u : ℝ) : pr a b u ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hpr' {a b u : ℝ} (hu : u ∈ Icc a b) : pr a b u = u := by
    show max a (min b u) = u
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hprc (a b : ℝ) : Continuous (pr a b) := by fun_prop
  have hα : Continuous fun q : ℝ × ℝ => α (pr s₀ s q.1) :=
    h.cα.comp_continuous ((hprc _ _).comp continuous_fst) fun q => hpr hs.le _
  have hβ : Continuous fun q : ℝ × ℝ => β (pr t₀ t q.2) :=
    h.cβ.comp_continuous ((hprc _ _).comp continuous_snd) fun q => hpr ht.le _
  obtain ⟨ℓ, hℓ, hℓe⟩ := Complex.exists_continuousOn_eqOn_exp_comp (corner_simply hs ht)
    (corner_open s t) (g := fun q : ℝ × ℝ => β (pr t₀ t q.2) - α (pr s₀ s q.1))
    (hβ.sub hα).continuousOn (by
      rintro ⟨q, hq, h0⟩
      have h1 := h.only _ (hpr hs.le q.1) _ (hpr ht.le q.2) (sub_eq_zero.1 h0).symm
      refine hq ⟨?_, ?_⟩
      · by_contra! h2
        have : pr s₀ s q.1 < s := max_lt hs (by rw [min_eq_right h2.le]; exact h2)
        exact this.ne h1.1
      · by_contra! h2
        have : pr t₀ t q.2 < t := max_lt ht (by rw [min_eq_right h2.le]; exact h2)
        exact this.ne h1.2)
  have hΘ₀ : ∀ u ∈ Icc s₀ s, ∀ v ∈ Icc t₀ t, ¬ (s ≤ u ∧ t ≤ v) →
      ArgOf (ℓ (u, v)).im (β v - α u) := by
    intro u hu v hv huv
    have h1 := hℓe (show ((u, v) : ℝ × ℝ) ∈ {q : ℝ × ℝ | ¬ (s ≤ q.1 ∧ t ≤ q.2)} from huv)
    simp only [Function.comp, hpr' hu, hpr' hv] at h1
    rw [← h1]
    exact N29_1.argOf_exp_im _
  have hs₀ : s₀ ∈ Icc s₀ s := ⟨le_rfl, hs.le⟩
  have hs₁ : s ∈ Icc s₀ s := ⟨hs.le, le_rfl⟩
  have ht₀ : t₀ ∈ Icc t₀ t := ⟨le_rfl, ht.le⟩
  have ht₁ : t ∈ Icc t₀ t := ⟨ht.le, le_rfl⟩
  obtain ⟨j, hj⟩ := argOf_diff h.base_arg (hΘ₀ s₀ hs₀ t₀ ht₀ fun h1 => absurd h1.1 (not_le.2 hs))
  let Θ : ℝ × ℝ → ℝ := fun q => (ℓ q).im + j * fullTurn
  have hΘa : ∀ u ∈ Icc s₀ s, ∀ v ∈ Icc t₀ t, ¬ (s ≤ u ∧ t ≤ v) → ArgOf (Θ (u, v)) (β v - α u) :=
    fun u hu v hv huv => argOf_add_turn (hΘ₀ u hu v hv huv) j
  have hΘb : Θ (s₀, t₀) = base e := by show (ℓ (s₀, t₀)).im + _ = _; linarith
  have hΘc : ContinuousOn Θ {q | q.1 ∈ Icc s₀ s ∧ q.2 ∈ Icc t₀ t ∧ ¬ (s ≤ q.1 ∧ t ≤ q.2)} :=
    ((Complex.continuous_im.comp_continuousOn hℓ).add continuousOn_const).mono fun q hq => hq.2.2
  refine ⟨Θ, hΘc, hΘa, ?_, ?_⟩
  · -- the row at `s₀`, then the secants of `α`
    have hrow : ∀ v ∈ Icc t₀ t, Θ (s₀, v) - (0 : ℤ) * fullTurn ∈ Icc 0 (0 + π) := by
      refine window_const (x := fun v => Θ (s₀, v)) isPreconnected_Icc
        (hΘc.comp (by fun_prop) fun v hv => ⟨hs₀, hv, fun h1 => absurd h1.1 (not_le.2 hs)⟩)
        (fun v hv => winP (hΘa s₀ hs₀ v hv fun h1 => absurd h1.1 (not_le.2 hs)) (by
          rw [Complex.sub_im, h.real, sub_zero]; exact h.up' v hv)) ht₀ ?_
      show Θ (s₀, t₀) - _ ∈ _
      rw [hΘb]
      cases e <;> simp [base, Side.select, hpi.le]
    have hstart : A s₀ = Θ (s₀, t) := by
      have h1 := hrow t ht₁
      simp only [Int.cast_zero, zero_mul, sub_zero] at h1
      refine eq_of_window (c := 0) (hA.arg s₀ ⟨le_rfl, hs⟩) ?_ (by simpa using hA.start) h1
      rw [h.meet]
      exact hΘa s₀ hs₀ t ht₁ fun h1 => absurd h1.1 (not_le.2 hs)
    intro u hu
    have h2 := N29_1.connected_turn_constant (U := Ico s₀ s) isPreconnected_Ico
      (d := fun u => A u - Θ (u, t))
      (hA.cont.sub (hΘc.comp (by fun_prop) fun u hu =>
        ⟨⟨hu.1, hu.2.le⟩, ht₁, fun h1 => absurd h1.1 (not_le.2 hu.2)⟩))
      (fun u hu => argOf_diff (hA.arg u hu) (by
        rw [h.meet]
        exact hΘa u ⟨hu.1, hu.2.le⟩ t ht₁ fun h1 => absurd h1.1 (not_le.2 hu.2)))
      hu (show s₀ ∈ Ico s₀ s from ⟨le_rfl, hs⟩)
    simp only [hstart, sub_self] at h2
    linarith
  · -- the column at `t₀`, then the secants of `β`
    have hcol : ∀ u ∈ Icc s₀ s, Θ (u, t₀) + e.sign * π ∈ Icc 0 π := by
      have hw : ∀ u ∈ Icc s₀ s, ∃ j : ℤ, Θ (u, t₀) - j * fullTurn ∈ Icc (-π) (-π + π) :=
        fun u hu => winN (hΘa u hu t₀ ht₀ fun h1 => absurd h1.2 (not_le.2 ht)) (by
          rw [Complex.sub_im, h.real', zero_sub]; exact neg_nonpos.2 (h.up u hu))
      have hc : ContinuousOn (fun u => Θ (u, t₀)) (Icc s₀ s) :=
        hΘc.comp (by fun_prop) fun u hu => ⟨hu, ht₀, fun h1 => absurd h1.2 (not_le.2 ht)⟩
      cases e with
      | left =>
        have h1 := window_const isPreconnected_Icc hc hw hs₀ (j₀ := 1) (by
          rw [hΘb]; simp [base, Side.select, fullTurn]; constructor <;> linarith)
        intro u hu
        have h2 := h1 u hu
        rw [sign_left]
        unfold fullTurn at h2
        push_cast at h2
        constructor <;> linarith [h2.1, h2.2]
      | right =>
        have h1 := window_const isPreconnected_Icc hc hw hs₀ (j₀ := 0) (by
          rw [hΘb]; simp [base, Side.select, hpi.le])
        intro u hu
        have h2 := h1 u hu
        rw [sign_right]
        push_cast at h2
        constructor <;> linarith [h2.1, h2.2]
    have hflip : ∀ v ∈ Ico t₀ t, ArgOf (Θ (s, v) + e.sign * π) (β t - β v) := by
      intro v hv
      have h1 := hΘa s hs₁ v ⟨hv.1, hv.2.le⟩ fun h1 => absurd h1.2 (not_le.2 hv.2)
      rw [← h.meet, ← neg_sub]
      cases e with
      | left => rw [sign_left, neg_one_mul, ← sub_eq_add_neg]; exact argOf_neg' h1
      | right => rw [sign_right, one_mul]; exact argOf_neg h1
    have hstart : B t₀ = Θ (s, t₀) + e.sign * π :=
      eq_of_window (c := 0) (hB.arg t₀ ⟨le_rfl, ht⟩) (hflip t₀ ⟨le_rfl, ht⟩)
        (by simpa using hB.start) (by simpa using hcol s hs₁)
    intro v hv
    have h2 := N29_1.connected_turn_constant (U := Ico t₀ t) isPreconnected_Ico
      (d := fun v => B v - (Θ (s, v) + e.sign * π))
      (hB.cont.sub ((hΘc.comp (by fun_prop) fun v hv =>
        ⟨hs₁, ⟨hv.1, hv.2.le⟩, fun h1 => absurd h1.2 (not_le.2 hv.2)⟩).add continuousOn_const))
      (fun v hv => argOf_diff (hB.arg v hv) (hflip v hv)) hv
      (show t₀ ∈ Ico t₀ t from ⟨le_rfl, ht⟩)
    simp only [hstart, sub_self] at h2
    linarith

/-- A rectangle without its upper corner is convex. -/
theorem corner_convex (a b s t : ℝ) :
    Convex ℝ {q : ℝ × ℝ | q.1 ∈ Ioc a s ∧ q.2 ∈ Ioc b t ∧ ¬ (s ≤ q.1 ∧ t ≤ q.2)} := by
  rintro ⟨u, v⟩ ⟨hu, hv, h1⟩ ⟨u', v'⟩ ⟨hu', hv', h2⟩ c d hc hd hcd
  refine ⟨convex_Ioc a s hu hu' hc hd hcd, convex_Ioc b t hv hv' hc hd hcd, ?_⟩
  rintro ⟨h3, h4⟩
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at h3 h4 hu hv hu' hv' h1 h2
  rcases hc.eq_or_lt with rfl | hc'
  · have : d = 1 := by linarith
    subst this
    exact h2 ⟨by linarith, by linarith⟩
  · refine h1 ⟨?_, ?_⟩
    · by_contra! h5
      exact absurd (wavg_lt hc' hd hcd h5 hu'.2) (not_lt.2 h3)
    · by_contra! h5
      exact absurd (wavg_lt hc' hd hcd h5 hv'.2) (not_lt.2 h4)

/-- **The branch integers of the two normalized secants agree at a contact from the side `e`.** -/
theorem corner (h : Arrive α β s₀ s t₀ t e) {A B : ℝ → ℝ} (hA : Secant α s₀ s A)
    (hB : Secant β t₀ t B) {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {U : Set ℂ} (hU : U ∈ 𝓝 (α s))
    (hg : PairLift U g L) (hg0 : g (α s) = 0) (hr : ∀ᶠ u in 𝓝[<] s, (g (α u)).im = 0)
    (hβ : ∀ᶠ v in 𝓝[<] t, 0 ≤ -e.sign * (g (β v)).im) {m : ℤ}
    (hm : ∀ᶠ u in 𝓝[<] s, A u + L (α u) (α s) = m * fullTurn) :
    ∀ᶠ v in 𝓝[<] t, B v + L (β v) (β t) =
      Flattening.halfArg e (-g (β v)) + m * fullTurn := by
  obtain ⟨Θ, hΘc, hΘa, hAΘ, hBΘ⟩ := exists_cross h hA hB
  have hs := h.hs
  have ht := h.ht
  have hpi := Real.pi_pos
  have hs₁ : s ∈ Icc s₀ s := ⟨hs.le, le_rfl⟩
  have ht₁ : t ∈ Icc t₀ t := ⟨ht.le, le_rfl⟩
  have hαU : ∀ᶠ u in 𝓝[<] s, α u ∈ U := by
    have h1 : Tendsto α (𝓝[<] s) (𝓝 (α s)) :=
      ((h.cα s hs₁).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)).mono_left
        (nhdsWithin_Ico_eq_nhdsLT hs).ge
    exact h1 hU
  have hβU : ∀ᶠ v in 𝓝[<] t, β v ∈ U := by
    have h1 : Tendsto β (𝓝[<] t) (𝓝 (β t)) :=
      ((h.cβ t ht₁).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)).mono_left
        (nhdsWithin_Ico_eq_nhdsLT ht).ge
    exact h1 (h.meet ▸ hU)
  obtain ⟨a, ha, haP⟩ : ∃ a < s, ∀ u ∈ Ioo a s, s₀ < u ∧ α u ∈ U ∧ (g (α u)).im = 0 ∧
      A u + L (α u) (α s) = m * fullTurn := by
    have h1 := (Ioo_mem_nhdsLT hs : Ioo s₀ s ∈ 𝓝[<] s)
    obtain ⟨a, ha, haP⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs).1
      (inter_mem h1 (inter_mem hαU (inter_mem hr hm)))
    exact ⟨a, ha, fun u hu => ⟨(haP hu).1.1, (haP hu).2.1, (haP hu).2.2.1, (haP hu).2.2.2⟩⟩
  obtain ⟨b, hb, hbP⟩ : ∃ b < t, ∀ v ∈ Ioo b t, t₀ < v ∧ β v ∈ U ∧ 0 ≤ -e.sign * (g (β v)).im := by
    have h1 := (Ioo_mem_nhdsLT ht : Ioo t₀ t ∈ 𝓝[<] t)
    obtain ⟨b, hb, hbP⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1
      (inter_mem h1 (inter_mem hβU hβ))
    exact ⟨b, hb, fun v hv => ⟨(hbP hv).1.1, (hbP hv).2.1, (hbP hv).2.2⟩⟩
  set K : Set (ℝ × ℝ) := {q | q.1 ∈ Ioc a s ∧ q.2 ∈ Ioc b t ∧ ¬ (s ≤ q.1 ∧ t ≤ q.2)} with hK
  have hu' : ∀ u ∈ Ioc a s, u ∈ Icc s₀ s ∧ α u ∈ U ∧ (g (α u)).im = 0 := by
    intro u hu
    rcases hu.2.lt_or_eq with h1 | rfl
    · have := haP u ⟨hu.1, h1⟩
      exact ⟨⟨this.1.le, h1.le⟩, this.2.1, this.2.2.1⟩
    · exact ⟨hs₁, mem_of_mem_nhds hU, by rw [hg0]; rfl⟩
  have hv' : ∀ v ∈ Ioc b t, v ∈ Icc t₀ t ∧ β v ∈ U ∧ 0 ≤ -e.sign * (g (β v)).im := by
    intro v hv
    rcases hv.2.lt_or_eq with h1 | rfl
    · have := hbP v ⟨hv.1, h1⟩
      exact ⟨⟨this.1.le, h1.le⟩, this.2.1, this.2.2⟩
    · refine ⟨ht₁, h.meet ▸ mem_of_mem_nhds hU, ?_⟩
      rw [← h.meet, hg0]; simp
  have hKsub : K ⊆ {q | q.1 ∈ Icc s₀ s ∧ q.2 ∈ Icc t₀ t ∧ ¬ (s ≤ q.1 ∧ t ≤ q.2)} := fun q hq =>
    ⟨(hu' _ hq.1).1, (hv' _ hq.2.1).1, hq.2.2⟩
  have hKne : ∀ q ∈ K, α q.1 ≠ β q.2 := fun q hq he => by
    have h1 := h.only _ (hKsub hq).1 _ (hKsub hq).2.1 he
    exact hq.2.2 ⟨h1.1.ge, h1.2.ge⟩
  let G : ℝ × ℝ → ℝ := fun q => Θ q + L (α q.1) (β q.2)
  have hGc : ContinuousOn G K := by
    refine (hΘc.mono hKsub).add (hg.1.comp (f := fun q : ℝ × ℝ => (α q.1, β q.2)) ?_ ?_)
    · exact (h.cα.comp continuousOn_fst fun q hq => (hKsub hq).1).prodMk
        (h.cβ.comp continuousOn_snd fun q hq => (hKsub hq).2.1)
    · exact fun q hq => ⟨(hu' _ hq.1).2.1, (hv' _ hq.2.1).2.1, hKne q hq⟩
  have hGa : ∀ q ∈ K, ArgOf (G q) (g (β q.2) - g (α q.1)) := fun q hq =>
    pairLift_add hg (hu' _ hq.1).2.1 (hv' _ hq.2.1).2.1
      (hΘa q.1 (hKsub hq).1 q.2 (hKsub hq).2.1 hq.2.2)
  have hGi : ∀ q ∈ K, 0 ≤ -e.sign * (g (β q.2) - g (α q.1)).im := fun q hq => by
    rw [Complex.sub_im, (hu' _ hq.1).2.2, sub_zero]; exact (hv' _ hq.2.1).2.2
  have hKpre : IsPreconnected K := (corner_convex a b s t).isPreconnected
  -- the corner value on the edge of `α`
  have hq₀ : (((a + s) / 2, t) : ℝ × ℝ) ∈ K :=
    ⟨⟨by linarith, by linarith⟩, ⟨hb, le_rfl⟩, fun h1 => by have := h1.1; dsimp at this; linarith⟩
  have hG₀ : G ((a + s) / 2, t) = m * fullTurn := by
    have h1 := haP ((a + s) / 2) ⟨by linarith, by linarith⟩
    show Θ _ + L _ (β t) = _
    rw [← h.meet, ← hAΘ _ ⟨h1.1.le, by linarith⟩, h1.2.2.2]
  have hedge : ∀ v ∈ Ioo b t, ((s, v) : ℝ × ℝ) ∈ K ∧
      G (s, v) = B v + L (β v) (β t) - e.sign * π := by
    intro v hv
    have h1 : ((s, v) : ℝ × ℝ) ∈ K := ⟨⟨ha, le_rfl⟩, ⟨hv.1, hv.2.le⟩, fun h1 => by
      have := h1.2; dsimp at this; linarith [hv.2]⟩
    refine ⟨h1, ?_⟩
    show Θ (s, v) + L (α s) (β v) = _
    rw [hBΘ v ⟨(hbP v hv).1.le, hv.2⟩, (hg.2 _ (mem_of_mem_nhds hU) _ (hbP v hv).2.1 (hKne _ h1)).2,
      h.meet]
    ring
  have hfin : ∀ v ∈ Ioo b t, ArgOf (B v + L (β v) (β t)) (-g (β v)) := by
    intro v hv
    have h1 := hB.arg v ⟨(hbP v hv).1.le, hv.2⟩
    have h2 := pairLift_add hg (hbP v hv).2.1 (h.meet ▸ mem_of_mem_nhds hU) h1
    rwa [← h.meet, hg0, zero_sub, h.meet] at h2
  filter_upwards [Ioo_mem_nhdsLT hb] with v hv
  obtain ⟨hvK, hvG⟩ := hedge v hv
  have h3 := hfin v hv
  have h4 := (hbP v hv).2.2
  cases e with
  | left =>
    rw [sign_left] at h4 hvG
    have h5 := window_const hKpre hGc (c := 0) (fun q hq => winP (hGa q hq) (by
      have := hGi q hq; rw [sign_left] at this; linarith)) hq₀ (j₀ := m) (by
        rw [hG₀, sub_self]; exact ⟨le_rfl, by linarith⟩) _ hvK
    rw [hvG] at h5
    have h6 : ArgOf (Flattening.halfArg .left (-g (β v)) + m * fullTurn) (-g (β v)) := by
      refine argOf_add_turn ?_ m
      have := argOf_star (argOf_arg (star_ne_zero.2 h3.1))
      rwa [star_star] at this
    have h7 : 0 ≤ (star (-g (β v))).im := by simp; linarith
    have h8 := Complex.arg_nonneg_iff.2 h7
    have h9 := Complex.arg_le_pi (star (-g (β v)))
    refine eq_of_window (c := -π + m * fullTurn) h3 h6 ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · linarith [h5.1]
    · linarith [h5.2]
    · show _ ≤ -(star (-g (β v))).arg + _; linarith
    · show -(star (-g (β v))).arg + _ ≤ _; linarith
  | right =>
    rw [sign_right] at h4 hvG
    have h5 := window_const hKpre hGc (c := -π) (fun q hq => winN (hGa q hq) (by
      have := hGi q hq; rw [sign_right] at this; linarith)) hq₀ (j₀ := m) (by
        rw [hG₀, sub_self]; exact ⟨by linarith, by linarith⟩) _ hvK
    rw [hvG] at h5
    have h6 : ArgOf (Flattening.halfArg .right (-g (β v)) + m * fullTurn) (-g (β v)) :=
      argOf_add_turn (argOf_arg h3.1) m
    have h7 : 0 ≤ (-g (β v)).im := by simp; linarith
    have h8 := Complex.arg_nonneg_iff.2 h7
    have h9 := Complex.arg_le_pi (-g (β v))
    refine eq_of_window (c := m * fullTurn) h3 h6 ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · linarith [h5.1]
    · linarith [h5.2]
    · show _ ≤ (-g (β v)).arg + _; linarith
    · show (-g (β v)).arg + _ ≤ _; linarith

end IGBlueprint.Lib.N27_3Fin
