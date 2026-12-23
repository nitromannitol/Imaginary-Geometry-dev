import IGBlueprint.Lib.N59_1FinTrkLin

/-!
# Node 59.1, Step 1: a line stage of the walk

`Along`: on `[t₀, t₁]` the walk moves along the line on the side `s`. `Along.lineAt`: how it arrives. `Along.no_land`: it does not land.
`Along.go`: it goes on along the line, and the reading of the data is at most `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin (turnW)

/-- On `[t₀, t₁]` the walk moves along the line. -/
structure Along (k : ℝ) (b : Steps) (i : BoundaryTurn) (r : ℝ) (S A : Curve) (t₀ t₁ : ℝ) (F : SphereMap) (q : Curve) (w : Word) (l : ℝ)
    (f : ℂ → ℂ) (θ : ℂ → ℝ) (s : Side) (ξ : ℝ → ℝ) : Prop where
  hk : flowing k
  pos : Pos k b i r S A t₀ F q w l f θ
  dead : (turnW k w (i.θ - l)).cum s 0 ≤ -2
  lin : Lin A (translate (r : ℂ) ∘ F) s (turnW k w (i.θ - l)) t₀ t₁ ξ
  simple : A.Simple

variable {k : ℝ} {b : Steps} {i : BoundaryTurn} {r : ℝ} {S A : Curve} {t₀ t₁ t : ℝ} {F : SphereMap}
  {q : Curve} {w : Word} {l : ℝ} {f : ℂ → ℂ} {θ : ℂ → ℝ} {s σ : Side} {ξ : ℝ → ℝ} {y : ℝ}

theorem side_unique {x : ℝ} (h1 : 0 < s.sign * x) (h2 : 0 < σ.sign * x) : s = σ := by
  cases s <;> cases σ <;> simp only [Side.sign] at h1 h2 <;> first | rfl | (exfalso; linarith)

namespace Along

variable (h : Along k b i r S A t₀ t₁ F q w l f θ s ξ)
include h

theorem ray {u : ℝ} (hu : u ∈ Ioc t₀ t₁) (hu1 : u < 1) : ξ u ∈ s.ray := by
  have h1 := h.lin.mono t₀ ⟨le_rfl, h.lin.lt_end.le⟩ u ⟨hu.1.le, hu.2⟩ hu.1 hu1
  rwa [h.lin.zero, mul_zero] at h1

/-- The points of the walk. -/
theorem real {u : ℝ} (hu : u ∈ Ioc t₀ t₁) (hu1 : u < 1) : ∃ y, A.run u = realPt y ∧ 0 < s.sign * (y - r) ∧
    F (realPt (ξ u)) = realPt (y - r) ∧ realPt (y - r) ∉ q.trace := by
  have hx := h.ray hu hu1
  have h1 := h.pos.fit.exp_walk h.hk.1 (List.mem_singleton_self i) h.dead hx (h.lin.le u ⟨hu.1.le, hu.2⟩ hu1)
  obtain ⟨v, hv, h2⟩ := (h.pos.fit.geo.bd s _ hx).resolve_left h1
  refine ⟨v + r, ?_, ?_, ?_, ?_⟩
  · rw [h.lin.run u ⟨hu.1.le, hu.2⟩ hu1]
    show translate (r : ℂ) (F _) = _
    rw [h2, translate_real]
  · rw [add_sub_cancel_right]; exact hv
  · rw [add_sub_cancel_right]; exact h2
  · rw [add_sub_cancel_right, ← h2]; exact h1

theorem lt_of {u u' y y' : ℝ} (hu : u ∈ Ioc t₀ t₁) (hu' : u' ∈ Ioc t₀ t₁) (huu : u < u') (hu1 : u' < 1) (hy : A.run u = realPt y)
    (hy' : A.run u' = realPt y') : s.sign * y < s.sign * y' := by
  obtain ⟨z, h1, -, h3, h4⟩ := h.real hu (huu.trans hu1)
  obtain ⟨z', h1', -, h3', -⟩ := h.real hu' hu1
  obtain rfl := N7_3Fin.realPt_inj (h1.symm.trans hy)
  obtain rfl := N7_3Fin.realPt_inj (h1'.symm.trans hy')
  obtain ⟨v, h5, -, h6⟩ := h.pos.fit.geo.mono s _ (h.ray hu (huu.trans hu1)) _
    (h.lin.mono u ⟨hu.1.le, hu.2⟩ u' ⟨hu'.1.le, hu'.2⟩ huu hu1) _ h3 h4
  have h7 := N7_3Fin.realPt_inj (h3'.symm.trans h5)
  rw [← h7, mul_sub, mul_sub] at h6
  linarith

/-- **The walk arrives along the line.** -/
theorem lineAt (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) (hy : A.run t = realPt y) : LineAt A r t y := by
  refine ⟨t₀, ⟨h.lin.zero_le, ht.1⟩, fun u hu => ?_⟩
  have huI : u ∈ Ioc t₀ t₁ := ⟨hu.1, hu.2.le.trans ht.2⟩
  obtain ⟨x, h1, -, -⟩ := h.real huI (hu.2.trans ht1)
  refine ⟨x, h1, fun σ' hσ' => ?_⟩
  obtain ⟨y', h2, h3, -⟩ := h.real ht ht1
  obtain rfl := N7_3Fin.realPt_inj (h2.symm.trans hy)
  obtain rfl := side_unique h3 hσ'
  have := h.lt_of huI ht hu.2 ht1 h1 hy
  rw [mul_sub]; linarith

/-- **The walk does not land.** -/
theorem no_land (ht : t ∈ Ioc t₀ t₁) (ht1 : t < 1) {a : ℝ} (ha : a ∈ Ico 0 t) (hup : (A.part a t).openTrace ⊆ half) : False := by
  obtain ⟨u, hu⟩ := exists_between (max_lt ha.2 ht.1)
  have h1 : a < u := (le_max_left _ _).trans_lt hu.1
  have h2 : t₀ < u := (le_max_right _ _).trans_lt hu.1
  obtain ⟨x, h3, -⟩ := h.real ⟨h2, hu.2.le.trans ht.2⟩ (hu.2.trans ht1)
  exact real_not_half x (h3 ▸ hup (by rw [arc_open h.simple ha.1 ha.2 ht1.le]; exact ⟨u, ⟨h1, hu.2⟩, rfl⟩))

/-- From a real point the walk moves away from the root. -/
theorem from_ (ht : t ∈ Ico t₀ t₁) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) : s = σ ∧
    ∀ u ∈ Ioc t t₁, u < 1 → ∃ x, A.run u = realPt x ∧ σ.sign * y < σ.sign * x := by
  have ht1 : t < 1 := ht.2.trans_le h.lin.le_one
  have hre := re_cont A hy
  -- the points shortly after `t`
  have hev : ∀ u ∈ Ioc t t₁, ∀ᶠ z in 𝓝[>] t, z ∈ Ioo t u := fun u hu => Ioo_mem_nhdsGT hu.1
  have hI : ∀ {u : ℝ}, u ∈ Ioc t t₁ → u ∈ Ioc t₀ t₁ := fun hu => ⟨ht.1.trans_lt hu.1, hu.2⟩
  have e1 : s = σ := by
    have h1 : 0 ≤ s.sign * (y - r) := by
      refine ge_of_tendsto (((hre.mono_left (nhdsWithin_le_nhds (s := Ioi t))).sub_const r).const_mul s.sign) ?_
      filter_upwards [hev t₁ ⟨ht.2, le_rfl⟩] with u hu
      obtain ⟨x, h2, h3, -⟩ := h.real (hI ⟨hu.1, hu.2.le⟩) (hu.2.trans_le h.lin.le_one)
      rw [h2]; exact h3.le
    refine side_unique (lt_of_le_of_ne h1 fun e => ?_) hσ
    have h2 := (mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne s)
    rw [h2, mul_zero] at hσ; exact lt_irrefl _ hσ
  refine ⟨e1, fun u hu hu1 => ?_⟩
  subst e1
  obtain ⟨x, h1, -⟩ := h.real (hI hu) hu1
  obtain ⟨u', hu'⟩ := exists_between hu.1
  have hu'I : u' ∈ Ioc t t₁ := ⟨hu'.1, hu'.2.le.trans hu.2⟩
  obtain ⟨x', h1', -⟩ := h.real (hI hu'I) (hu'.2.trans hu1)
  refine ⟨x, h1, lt_of_le_of_lt ?_ (h.lt_of (hI hu'I) (hI hu) hu'.2 hu1 h1' h1)⟩
  refine le_of_tendsto ((hre.mono_left (nhdsWithin_le_nhds (s := Ioi t))).const_mul s.sign) ?_
  filter_upwards [hev u' hu'I] with z hz
  have hzI : z ∈ Ioc t t₁ := ⟨hz.1, hz.2.le.trans hu'I.2⟩
  obtain ⟨x'', h1'', -⟩ := h.real (hI hzI) (hz.2.trans (hu'.2.trans hu1))
  rw [h1'']
  exact (h.lt_of (hI hzI) (hI hu'I) hz.2 (hu'.2.trans hu1) h1'' h1').le

/-- The points after `t` are the points of a segment. -/
theorem seg (ht : t ∈ Ico t₀ t₁) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) {u₁ : ℝ} (hu : u₁ ∈ Ioo t t₁) {z : ℝ}
    (hz : 0 < σ.sign * (z - y)) (hz' : 0 ≤ σ.sign * (realAt A u₁ - z)) : ∃ u ∈ Ioc t u₁, A.run u = realPt z := by
  obtain ⟨rfl, h1⟩ := h.from_ ht hy hσ
  have hr : ∀ u ∈ Icc t u₁, ∃ x, A.run u = realPt x := fun u hu' => by
    rcases hu'.1.eq_or_lt with e | e
    · exact ⟨y, e ▸ hy⟩
    · exact (h1 u ⟨e, hu'.2.trans hu.2.le⟩ (hu'.2.trans_lt (hu.2.trans_le h.lin.le_one))).imp fun x hx => hx.1
  have h2 := intermediate_value_uIcc (a := t) (b := u₁) (f := realAt A) (by rw [uIcc_of_le hu.1.le]; exact realAt_cont hr)
  rw [uIcc_of_le hu.1.le, realAt_of hy] at h2
  obtain ⟨u, h3, h4⟩ := h2 (show z ∈ uIcc y (realAt A u₁) by
    rw [mem_uIcc]
    cases s <;> simp only [Side.sign] at hz hz'
    · right; constructor <;> linarith
    · left; constructor <;> linarith)
  have h5 : A.run u = realPt z := by obtain ⟨x, hx⟩ := hr u h3; rw [hx, ← h4, realAt_of hx]
  refine ⟨u, ⟨lt_of_le_of_ne h3.1 fun e => ?_, h3.2⟩, h5⟩
  have h6 : y = z := N7_3Fin.realPt_inj (hy.symm.trans (e ▸ h5))
  rw [h6, sub_self, mul_zero] at hz; exact lt_irrefl _ hz

/-- **The walk goes on along the line.** -/
theorem go (ht : t ∈ Ico t₀ t₁) (hy : A.run t = realPt y) (hσ : 0 < σ.sign * (y - r)) :
    Near b k i.θ σ y (fun v => v ≤ -2) ∧ ∃ y' : ℝ, 0 < σ.sign * (y' - y) ∧ ∀ x : ℝ, 0 < σ.sign * (x - y) →
      0 ≤ σ.sign * (y' - x) → ∃ q ∈ Ioc t 1, A.part t q = linePiece y x := by
  obtain ⟨u₁, hu₁⟩ := exists_between ht.2
  have ht1 : t < 1 := ht.2.trans_le h.lin.le_one
  have hu1 : u₁ < 1 := hu₁.2.trans_le h.lin.le_one
  have hI : ∀ {u : ℝ}, u ∈ Ioc t t₁ → u ∈ Ioc t₀ t₁ := fun hu => ⟨ht.1.trans_lt hu.1, hu.2⟩
  obtain ⟨hsσ, h1⟩ := h.from_ ht hy hσ
  obtain ⟨y', hy', h2⟩ := h1 u₁ ⟨hu₁.1, hu₁.2.le⟩ hu1
  have h3 : 0 < σ.sign * (y' - y) := by rw [mul_sub]; linarith
  have hyr := realAt_of hy'
  refine ⟨?_, y', h3, fun x hx hx' => ?_⟩
  · obtain ⟨T, hT, hv⟩ := h.pos.fit.vis
    set v := turnW k w (i.θ - l) with hvd
    have hvo : v.ordered := N42_1Fin.turnW_ordered h.pos.fit.ord _
    set B : Set ℝ := (fun x => (value (F (realPt x))).re + r) '' T with hB
    have hBf : B.Finite := hT.image _
    have e1 : ∀ᶠ z : ℝ in 𝓝[≠] y, z ∉ B := by
      have h4 := (hBf.subset (sdiff_subset (t := {y}))).isClosed.isOpen_compl.mem_nhds (show y ∈ (B \ {y})ᶜ from fun h => h.2 rfl)
      filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with z h5 h6 h7
      exact h5 ⟨h7, h6⟩
    have e2 : ∀ᶠ z : ℝ in 𝓝 y, σ.sign * (z - y) < σ.sign * (y' - y) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds (by simpa using h3))
    rw [eventually_nhdsWithin_iff] at e1
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [e1, e2] with z hz1 hz2 hz
    have hz : 0 < σ.sign * (z - y) := hz
    have hzB := hz1 fun e => by
      rw [show z = y from e, sub_self, mul_zero] at hz; exact lt_irrefl _ hz
    obtain ⟨u, hu, hu'⟩ := h.seg ht hy hσ hu₁ hz (by rw [hyr, mul_sub]; rw [mul_sub, mul_sub] at hz2; linarith)
    have huI := hI ⟨hu.1, hu.2.trans hu₁.2.le⟩
    have hu1' : u < 1 := hu.2.trans_lt hu1
    obtain ⟨z', h5, -, h6, h7⟩ := h.real huI hu1'
    obtain rfl := N7_3Fin.realPt_inj (h5.symm.trans hu')
    have hray := h.ray huI hu1'
    subst hsσ
    have hfree : ∀ x ∈ v.sites s, x ∈ s.ray → s.sign * ξ u < s.sign * x := fun x hx hx' => by
      have huu : u < t₁ := hu.2.trans_lt hu₁.2
      obtain ⟨u', hu''⟩ := exists_between huu
      have h8 : u' ∈ Icc t₀ t₁ := ⟨(huI.1.trans hu''.1).le, hu''.2.le⟩
      have h9 := hu''.2.trans_le h.lin.le_one
      exact (h.lin.mono u ⟨huI.1.le, huI.2⟩ u' h8 hu''.1 h9).trans_le (h.lin.le u' h8 h9 x hx hx')
    have hm : ξ u ∉ v.marks := fun hm => lt_irrefl _ (hfree _ (N42_1Fin.site_of_mark hvo hray hm) hray)
    have hnT : ξ u ∉ T := fun hT => hzB ⟨_, hT, by
      show (value (F (realPt (ξ u)))).re + r = z'
      rw [h6]; exact sub_add_cancel z' r⟩
    have h8 := hv s _ hray hnT _ h6 h7
    have h9 : (b.moved r).value (z' - r) = b.value z' := by show b.value (z' - r + r) = _; rw [sub_add_cancel]
    have h10 : b.reading k i.θ s z' = v.cum s |ξ u| := by
      rw [N42_1Fin.cum_heights h.hk.1 hvo hray hm, hvd, N42_1Fin.turnW_heights h.hk.1 _ _ (N7_2Fin.ray_ne hray)]
      unfold Steps.reading
      rw [← h9, ← h8]
      ring_nf
    rw [h10, N42_1Fin.cum_first hvo hray hfree]
    exact h.dead
  · obtain ⟨u, hu, hu'⟩ := h.seg ht hy hσ hu₁ hx (by rw [hyr]; exact hx')
    have hu1' : u < 1 := hu.2.trans_lt hu1
    refine ⟨u, ⟨hu.1, hu1'.le⟩, ?_⟩
    have h4 := real_line (s := s) h.simple (h.lin.zero_le.trans ht.1) hu.1 hu1'.le (fun z hz => ?_) fun z hz z' hz' hzz => ?_
    · rwa [realAt_of hy, realAt_of hu'] at h4
    · rcases hz.1.eq_or_lt with e | e
      · exact ⟨y, e ▸ hy⟩
      · exact (h1 z ⟨e, hz.2.trans (hu.2.trans hu₁.2.le)⟩ (hz.2.trans_lt hu1')).imp fun x hx => hx.1
    · have h6 : z' ∈ Ioc t t₁ := ⟨hz.1.trans_lt hzz, hz'.2.trans (hu.2.trans hu₁.2.le)⟩
      have h7 : z' < 1 := hz'.2.trans_lt hu1'
      obtain ⟨x', h8, h9⟩ := h1 z' h6 h7
      show s.sign * realAt A z < s.sign * realAt A z'
      rw [realAt_of h8]
      rcases hz.1.eq_or_lt with e | e
      · rw [← e, realAt_of hy, hsσ]; exact h9
      · obtain ⟨x'', h10, -⟩ := h1 z ⟨e, hzz.le.trans h6.2⟩ (hzz.trans h7)
        rw [realAt_of h10]
        exact h.lt_of (hI ⟨e, hzz.le.trans h6.2⟩) (hI h6) hzz h7 h10 h8

end Along

end IGBlueprint.Lib.N59_1Fin
