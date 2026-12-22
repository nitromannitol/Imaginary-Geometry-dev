import IGBlueprint.Lib.N27_1Half12
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Traversals
import IGBlueprint.Meetings

/-! Node 27.3, piece `confined`: restriction of a curve matching to an initial segment, and
agreements of two passages read as increasing time correspondences. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

/-! ### Restriction of a matching -/

/-- The point `τ x` of the unit interval. -/
def reach (τ x : I) : I := ⟨τ * x, unitInterval.mul_mem τ.2 x.2⟩

/-- The initial part of a raw curve. -/
def scaled (p : RawCurve) (τ : I) : RawCurve :=
  p.comp ⟨reach τ, by unfold reach; fun_prop⟩

theorem matchCost_scaled {p q : RawCurve} (h : matchCost p q = 0) {τ : I} (hτ : 0 < (τ : ℝ))
    (hp : InjOn p (Iic τ)) :
    ∃ d : I, 0 < (d : ℝ) ∧ matchCost (scaled p τ) (scaled q d) = 0 := by
  have he (n : ℕ) : ∃ e : I ≃o I, mc p q e < 1 / ((n : ℝ) + 1) :=
    exists_mc_lt (by rw [h]; positivity)
  choose e he using he
  obtain ⟨d, -, ψ, hψ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n => e n τ) (fun n => mem_univ _)
  have hτpos : ∀ n, 0 < (e n τ : ℝ) := fun n => by
    have h1 : e n 0 < e n τ := (e n).strictMono (show (0 : I) < τ from hτ)
    exact lt_of_le_of_lt (e n 0).2.1 h1
  have hE : ∀ n, ∃ E : I ≃o I, ∀ x : I, (E x : ℝ) = (e n (reach τ x) : ℝ) / (e n τ) := by
    intro n
    have hmem : ∀ x : I, (e n (reach τ x) : ℝ) / (e n τ) ∈ unitInterval := fun x => by
      have h1 : e n (reach τ x) ≤ e n τ := (e n).monotone (show reach τ x ≤ τ from by
        show (τ : ℝ) * x ≤ τ
        exact mul_le_of_le_one_right τ.2.1 x.2.2)
      exact ⟨div_nonneg (e n (reach τ x)).2.1 (hτpos n).le, (div_le_one (hτpos n)).2 h1⟩
    let f : I → I := fun x => ⟨_, hmem x⟩
    have hm : StrictMono f := fun x y hxy => by
      show (e n (reach τ x) : ℝ) / (e n τ) < (e n (reach τ y) : ℝ) / (e n τ)
      apply div_lt_div_of_pos_right _ (hτpos n)
      exact (e n).strictMono (show reach τ x < reach τ y from
        show (τ : ℝ) * x < τ * y from mul_lt_mul_of_pos_left hxy hτ)
    have hs : Function.Surjective f := fun y => by
      have hmem2 : (y : ℝ) * (e n τ) ∈ unitInterval := unitInterval.mul_mem y.2 (e n τ).2
      set z := (e n).symm ⟨_, hmem2⟩ with hz
      have hzτ : z ≤ τ := by
        rw [hz, (e n).symm_apply_le]
        show (y : ℝ) * (e n τ) ≤ e n τ
        exact mul_le_of_le_one_left (e n τ).2.1 y.2.2
      have hmem3 : (z : ℝ) / τ ∈ unitInterval :=
        ⟨div_nonneg z.2.1 τ.2.1, (div_le_one hτ).2 hzτ⟩
      refine ⟨⟨_, hmem3⟩, Subtype.ext ?_⟩
      have h3 : reach τ ⟨_, hmem3⟩ = z := Subtype.ext (mul_div_cancel₀ _ hτ.ne')
      show (e n (reach τ ⟨_, hmem3⟩) : ℝ) / (e n τ) = y
      rw [h3, hz, (e n).apply_symm_apply]
      exact mul_div_cancel_right₀ _ (hτpos n).ne'
    exact ⟨hm.orderIsoOfSurjective f hs, fun x => rfl⟩
  choose E hE using hE
  have h0 : matchCost (scaled p τ) (scaled q d) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg _ _)
    obtain ⟨η, hη, hq⟩ := N4_3Rep.unif q (half_pos hε)
    have h1 : ∀ᶠ n in atTop, |((e (ψ n) τ : ℝ)) - d| < η := by
      have : Tendsto (fun n => ((e (ψ n) τ : ℝ))) atTop (𝓝 (d : ℝ)) :=
        (continuous_subtype_val.tendsto d).comp hlim
      exact (Metric.tendsto_nhds.1 this η hη).mono fun n hn => by rwa [Real.dist_eq] at hn
    have h2 : ∀ᶠ n in atTop, 1 / ((ψ n : ℝ) + 1) < ε / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).eventually
        (gt_mem_nhds (half_pos hε))
    obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
    rw [zero_add]
    refine (matchCost_le_mc _ _ (E (ψ n))).trans (mc_le _ _ _ fun x => ?_)
    show sdist (p (reach τ x)) (q (reach d (E (ψ n) x))) ≤ ε
    refine (CurveBorel.sdist_triangle _ (q (e (ψ n) (reach τ x))) _).trans ?_
    have a1 : sdist (p (reach τ x)) (q (e (ψ n) (reach τ x))) ≤ ε / 2 :=
      ((le_mc p q (e (ψ n)) _).trans (he _).le).trans h2.le
    have a2 : sdist (q (e (ψ n) (reach τ x))) (q (reach d (E (ψ n) x))) ≤ ε / 2 := by
      refine (hq _ _ ?_).le
      show |(e (ψ n) (reach τ x) : ℝ) - d * (E (ψ n) x : ℝ)| < η
      have h3 : (e (ψ n) (reach τ x) : ℝ) = (E (ψ n) x : ℝ) * (e (ψ n) τ) := by
        rw [hE, div_mul_cancel₀ _ (hτpos _).ne']
      rw [h3, show (E (ψ n) x : ℝ) * (e (ψ n) τ) - d * (E (ψ n) x : ℝ)
        = (E (ψ n) x : ℝ) * ((e (ψ n) τ : ℝ) - d) by ring, abs_mul,
        abs_of_nonneg (E (ψ n) x).2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (E (ψ n) x).2.2).trans_lt h1
    linarith
  refine ⟨d, ?_, h0⟩
  refine lt_of_le_of_ne d.2.1 fun hd => ?_
  have hsub := N19_2.range_subset_of_matchCost h0
  have hconst : ∀ x, p (reach τ x) = q 0 := fun x => by
    obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩
    have h4 : reach d y = 0 := Subtype.ext (by
      show (d : ℝ) * y = 0
      rw [← hd, zero_mul])
    have h5 : q (reach d y) = p (reach τ x) := hy
    rw [← h5, h4]
  have h6 : reach τ 0 = reach τ 1 := by
    refine hp ?_ ?_ ((hconst 0).trans (hconst 1).symm)
    · show (τ : ℝ) * 0 ≤ τ
      rw [mul_zero]; exact τ.2.1
    · show (τ : ℝ) * 1 ≤ τ
      rw [mul_one]
  have h7 := congrArg Subtype.val h6
  change (τ : ℝ) * 0 = τ * 1 at h7
  linarith

/-! ### Correspondences of two passages -/

/-- The affine clock of `[s,u]` on the unit interval. -/
def seg (s u : ℝ) (x : I) : ℝ := s + (u - s) * x

theorem seg_mem {s u : ℝ} (h : s ≤ u) (x : I) : seg s u x ∈ Icc s u := by
  have h1 := mul_nonneg (sub_nonneg.2 h) x.2.1
  have h2 := mul_le_of_le_one_right (sub_nonneg.2 h) x.2.2
  exact ⟨by unfold seg; linarith, by unfold seg; linarith⟩

theorem seg_strictMono {s u : ℝ} (h : s < u) : StrictMono (seg s u) := fun x y hxy => by
  unfold seg
  have := mul_lt_mul_of_pos_left (show (x : ℝ) < y from hxy) (sub_pos.2 h)
  linarith

theorem continuous_seg (s u : ℝ) : Continuous (seg s u) := by
  unfold seg; fun_prop

/-- The unit coordinate of a time of `[s,u]`. -/
def unit (s u x : ℝ) : I := projIcc (0 : ℝ) 1 zero_le_one ((x - s) / (u - s))

theorem continuous_unit (s u : ℝ) : Continuous (unit s u) :=
  continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)

theorem seg_unit {s u x : ℝ} (h : s < u) (hx : x ∈ Icc s u) : seg s u (unit s u x) = x := by
  have hmem : (x - s) / (u - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (sub_pos.2 h)).2 (by linarith [hx.2])⟩
  unfold seg unit
  rw [projIcc_of_mem _ hmem]
  show s + (u - s) * ((x - s) / (u - s)) = x
  rw [mul_div_cancel₀ _ (sub_pos.2 h).ne']
  ring

theorem unit_seg {s u : ℝ} (h : s < u) (x : I) : unit s u (seg s u x) = x := by
  have h1 := seg_mem h.le x
  exact (seg_strictMono h).injective (seg_unit h h1)

/-- `φ` carries the times of `a` on `[s,u]` increasingly onto the times of `b` on `[t,w]`,
keeping positions. -/
structure Corr (a b : Passage) (s u t w : ℝ) (φ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn φ (Icc s u)
  cont : ContinuousOn φ (Icc s u)
  left : φ s = t
  right : φ u = w
  onto : SurjOn φ (Icc s u) (Icc t w)
  pos : ∀ x ∈ Icc s u, a.pos x = b.pos (φ x)

theorem Corr.maps {a b : Passage} {s u t w : ℝ} {φ : ℝ → ℝ} (h : Corr a b s u t w φ)
    (hsu : s ≤ u) : MapsTo φ (Icc s u) (Icc t w) := fun x hx =>
  ⟨h.left ▸ h.mono.monotoneOn (left_mem_Icc.2 hsu) hx hx.1,
    h.right ▸ h.mono.monotoneOn hx (right_mem_Icc.2 hsu) hx.2⟩

theorem Corr.restrict {a b : Passage} {s u t w : ℝ} {φ : ℝ → ℝ} (h : Corr a b s u t w φ)
    {u' : ℝ} (hsu' : s ≤ u') (hu' : u' ≤ u) : Corr a b s u' t (φ u') φ := by
  have hsub : Icc s u' ⊆ Icc s u := Icc_subset_Icc_right hu'
  refine ⟨h.mono.mono hsub, h.cont.mono hsub, h.left, rfl, ?_, fun x hx => h.pos x (hsub hx)⟩
  have := intermediate_value_Icc hsu' (h.cont.mono hsub)
  rwa [h.left] at this

/-- The piece of a passage with continuous positions, as a raw curve. -/
theorem piece_eq_ofRaw {a : Passage} {s u : ℝ} (hsu : s ≤ u)
    (hc : ContinuousOn a.pos (Icc s u)) :
    ∃ p : RawCurve, (∀ x, p x = pt (a.pos (seg s u x))) ∧ a.piece s u = Curve.ofRaw p := by
  have h : Continuous fun x : I => pt (a.pos (seg s u x)) :=
    OnePoint.continuous_coe.comp
      (hc.comp_continuous (continuous_seg s u) (fun x => seg_mem hsu x))
  exact ⟨⟨_, h⟩, fun x => rfl, N17_2Chart.ofFun_eq (fun x => rfl)⟩

/-- A correspondence gives equal pieces. -/
theorem piece_eq_of_corr {a b : Passage} {s u t w : ℝ} {φ : ℝ → ℝ} (hsu : s < u)
    (htw : t < w) (h : Corr a b s u t w φ) (ha : ContinuousOn a.pos (Icc s u))
    (hb : ContinuousOn b.pos (Icc t w)) : a.piece s u = b.piece t w := by
  have hm := h.maps hsu.le
  have hmem : ∀ x : I, (φ (seg s u x) - t) / (w - t) ∈ unitInterval := fun x => by
    have h1 := hm (seg_mem hsu.le x)
    exact ⟨div_nonneg (by linarith [h1.1]) (by linarith),
      (div_le_one (sub_pos.2 htw)).2 (by linarith [h1.2])⟩
  let f : I → I := fun x => ⟨_, hmem x⟩
  have hf : ∀ x, seg t w (f x) = φ (seg s u x) := fun x => by
    show t + (w - t) * ((φ (seg s u x) - t) / (w - t)) = _
    rw [mul_div_cancel₀ _ (sub_pos.2 htw).ne']
    ring
  have hfm : StrictMono f := fun x y hxy => by
    have h1 := h.mono (seg_mem hsu.le x) (seg_mem hsu.le y) (seg_strictMono hsu hxy)
    rw [← hf, ← hf] at h1
    exact (seg_strictMono htw).lt_iff_lt.1 h1
  have hfs : Function.Surjective f := fun y => by
    obtain ⟨z, hz, hzy⟩ := h.onto (seg_mem htw.le y)
    refine ⟨unit s u z, (seg_strictMono htw).injective ?_⟩
    rw [hf, seg_unit hsu hz, hzy]
  obtain ⟨p, hp, hpa⟩ := piece_eq_ofRaw hsu.le ha
  obtain ⟨q, hq, hqb⟩ := piece_eq_ofRaw htw.le hb
  rw [hpa, hqb]
  apply Quot.sound
  refine N1_2.matchCost_eq_zero_of (hfm.orderIsoOfSurjective f hfs) fun x => ?_
  show p x = q (f x)
  rw [hp, hq, hf, h.pos _ (seg_mem hsu.le x)]

/-- Two distinct positions in every time interval. -/
def Moving (b : Passage) (t w : ℝ) : Prop := ∀ y ∈ Icc t w, b.localArc y

theorem nowhere_const {b : Passage} {t w : ℝ} (htw : t < w) (hb : Moving b t w)
    {q : RawCurve} (hq : ∀ x, q x = pt (b.pos (seg t w x))) :
    ∀ c d : I, c < d → ¬ ∀ x ∈ Icc c d, q x = q c := by
  intro c d hcd hconst
  obtain ⟨r, hr, -, -, hinj, -⟩ := hb _ (seg_mem htw.le c)
  have h1 : ∀ᶠ x in 𝓝[>] c, x ∈ Icc c d ∧ seg t w x ∈ Icc (seg t w c - r) (seg t w c + r) := by
    have h2 : ∀ᶠ x in 𝓝[>] c, seg t w x ∈ Icc (seg t w c - r) (seg t w c + r) :=
      nhdsWithin_le_nhds (((continuous_seg t w).tendsto c).eventually
        (Icc_mem_nhds (by linarith) (by linarith)))
    have h3 : ∀ᶠ x in 𝓝[>] c, x ∈ Icc c d := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hcd)] with x hx hxd
      exact ⟨le_of_lt hx, le_of_lt hxd⟩
    exact h3.and h2
  have : (𝓝[>] c).NeBot := nhdsGT_neBot_of_exists_gt ⟨d, hcd⟩
  obtain ⟨x, ⟨hx1, hx2⟩, hxc⟩ :=
    (h1.and (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] c, x ∈ Ioi c)).exists
  have h4 := hconst x hx1
  rw [hq, hq] at h4
  have h5 := hinj hx2 ⟨by linarith, by linarith⟩ (OnePoint.coe_injective h4)
  exact hxc.ne' ((seg_strictMono htw).injective h5)

/-- Equal pieces, the first of them injective, give a correspondence. -/
theorem corr_of_piece_eq {a b : Passage} {s u t w : ℝ} (hsu : s < u) (htw : t < w)
    (ha : ContinuousOn a.pos (Icc s u)) (hi : InjOn a.pos (Icc s u))
    (hb : ContinuousOn b.pos (Icc t w)) (hm : Moving b t w)
    (h : a.piece s u = b.piece t w) : ∃ φ, Corr a b s u t w φ := by
  obtain ⟨p, hp, hpa⟩ := piece_eq_ofRaw hsu.le ha
  obtain ⟨q, hq, hqb⟩ := piece_eq_ofRaw htw.le hb
  rw [hpa, hqb] at h
  have hpi : Function.Injective p := fun x y hxy => by
    rw [hp, hp] at hxy
    exact (seg_strictMono hsu).injective
      (hi (seg_mem hsu.le x) (seg_mem hsu.le y) (OnePoint.coe_injective hxy))
  obtain ⟨g, hg, hgs, hg0, hgq⟩ := N27_1.Q025.Half.exists_strictMono_of_matchCost
    (IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq h) hpi (nowhere_const htw hm hq)
  let G : I ≃o I := hg.orderIsoOfSurjective g hgs
  have hG : ∀ y, G y = g y := fun y => rfl
  have hGc : Continuous G.symm := G.symm.continuous
  have hG0 : G.symm 0 = 0 := by rw [G.symm_apply_eq, hG, hg0]
  have hG1 : G.symm 1 = 1 := by
    rw [G.symm_apply_eq, hG]
    obtain ⟨y, hy⟩ := hgs 1
    exact le_antisymm (hy.symm.trans_le (hg.monotone (show y ≤ 1 from y.2.2))) (g 1).2.2
  let φ : ℝ → ℝ := fun x => seg t w (G.symm (unit s u x))
  have hus : unit s u s = 0 := by
    have h1 : seg s u 0 = s := by simp [seg]
    simpa only [h1] using unit_seg hsu 0
  have huu : unit s u u = 1 := by
    have h1 : seg s u 1 = u := by simp [seg]
    simpa only [h1] using unit_seg hsu 1
  have h0 : φ s = t := by
    show seg t w (G.symm (unit s u s)) = t
    rw [hus, hG0]; simp [seg]
  have h1 : φ u = w := by
    show seg t w (G.symm (unit s u u)) = w
    rw [huu, hG1]; simp [seg]
  have hcont : Continuous φ :=
    (continuous_seg t w).comp (hGc.comp (continuous_unit s u))
  refine ⟨φ, ?_, hcont.continuousOn, h0, h1, ?_, ?_⟩
  · intro x hx y hy hxy
    refine seg_strictMono htw (G.symm.strictMono ?_)
    have : seg s u (unit s u x) < seg s u (unit s u y) := by
      rwa [seg_unit hsu hx, seg_unit hsu hy]
    exact (seg_strictMono hsu).lt_iff_lt.1 this
  · have := intermediate_value_Icc hsu.le hcont.continuousOn
    rwa [h0, h1] at this
  · intro x hx
    set y := G.symm (unit s u x) with hy
    have h2 : g y = unit s u x := by rw [← hG, hy, G.apply_symm_apply]
    have h3 := hgq y
    rw [hq, hp, h2, seg_unit hsu hx] at h3
    exact (OnePoint.coe_injective h3).symm

/-! ### The local secant condition -/

/-- The secant condition near the time `x`. -/
def Good (a b : Passage) (k s u : ℝ) (φ : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᶠ r in 𝓝 (x, x), r.1 ∈ Icc s u → r.2 ∈ Icc s u → r.1 < r.2 →
    a.offset + chi k * a.arg r.1 r.2 = b.offset + chi k * b.arg (φ r.1) (φ r.2)

theorem convex_secantDomain_Icc (l m : ℝ) : Convex ℝ (secantDomain (Icc l m)) := by
  have h : secantDomain (Icc l m)
      = (Icc l m ×ˢ Icc l m) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
    ext p
    simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
  rw [h]
  exact ((convex_Icc l m).prod (convex_Icc l m)).inter
    (convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ) - (LinearMap.snd ℝ ℝ ℝ)).isLinear 0)

/-- Pairs `p<q` of `[s,u]` accumulate at every time of `[s,u]`. -/
theorem frequently_pair {s u x : ℝ} (hsu : s < u) (hx : x ∈ Icc s u) :
    ∃ᶠ r in 𝓝 (x, x), r.1 ∈ Icc s u ∧ r.2 ∈ Icc s u ∧ r.1 < r.2 := by
  rw [frequently_nhds_iff]
  intro U hU hUo
  obtain ⟨d, hd, hdU⟩ := Metric.isOpen_iff.1 hUo _ hU
  set l := max s (x - d / 2) with hl
  set m := min u (x + d / 2) with hm
  have hlm : l < m := by
    refine max_lt (lt_min hsu ?_) (lt_min ?_ ?_)
    · linarith [hx.1]
    · linarith [hx.2]
    · linarith
  have hlx : l ≤ x := max_le hx.1 (by linarith)
  have hxm : x ≤ m := le_min hx.2 (by linarith)
  have hl2 : x - d / 2 ≤ l := le_max_right _ _
  have hm2 : m ≤ x + d / 2 := min_le_right _ _
  refine ⟨(l, m), hdU ?_, ⟨le_max_left _ _, hlm.le.trans (min_le_left _ _)⟩,
    ⟨(le_max_left _ _).trans hlm.le, min_le_left _ _⟩, hlm⟩
  rw [mem_ball, Prod.dist_eq]
  refine max_lt ?_ ?_
  · rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

theorem good_const {a b : Passage} {k s u t w : ℝ} {φ : ℝ → ℝ} (hsu : s < u)
    (h : Corr a b s u t w φ) (ha : Moving a s u) (hb : Moving b t w) {x y : ℝ}
    (hx : x ∈ Icc s u) (hy : y ∈ Icc s u) (hg : Good a b k s u φ x) :
    Good a b k s u φ y := by
  have hloc : ∀ z ∈ Icc s u, ∀ᶠ z' in 𝓝[Icc s u] z,
      (Good a b k s u φ z ↔ Good a b k s u φ z') := by
    intro z hz
    obtain ⟨d1, hd1, -, -, -, hl1⟩ := ha z hz
    obtain ⟨d2, hd2, -, -, -, hl2⟩ := hb (φ z) (h.maps hsu.le hz)
    obtain ⟨d3, hd3, hφ⟩ := Metric.continuousWithinAt_iff.1 (h.cont z hz) d2 hd2
    set δ := min d1 (d3 / 2) with hδ
    have hδ0 : 0 < δ := lt_min hd1 (half_pos hd3)
    have hδ1 : δ ≤ d1 := min_le_left _ _
    have hδ3 : δ ≤ d3 / 2 := min_le_right _ _
    set J := Icc (max s (z - δ)) (min u (z + δ)) with hJ
    have hJs : J ⊆ Icc s u := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hJ1 : J ⊆ Icc (z - d1) (z + d1) :=
      Icc_subset_Icc (le_trans (by linarith) (le_max_right _ _))
        (le_trans (min_le_right _ _) (by linarith))
    have hJ2 : ∀ p ∈ J, φ p ∈ Icc (φ z - d2) (φ z + d2) := fun p hp => by
      have h1 : z - δ ≤ p := (le_max_right _ _).trans hp.1
      have h2 : p ≤ z + δ := hp.2.trans (min_le_right _ _)
      have h3 := hφ (hJs hp) (show dist p z < d3 by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      rw [Real.dist_eq, abs_lt] at h3
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    set D := secantDomain J with hD
    have hmapa : D ⊆ secantDomain (Icc (z - d1) (z + d1)) := fun p hp =>
      ⟨hJ1 hp.1, hJ1 hp.2.1, hp.2.2⟩
    have hmapb : MapsTo (Prod.map φ φ) D (secantDomain (Icc (φ z - d2) (φ z + d2))) :=
      fun p hp => ⟨hJ2 _ hp.1, hJ2 _ hp.2.1, h.mono (hJs hp.1) (hJs hp.2.1) hp.2.2⟩
    let f : ℝ × ℝ → ℝ := fun r =>
      a.offset + chi k * a.arg r.1 r.2 - (b.offset + chi k * b.arg (φ r.1) (φ r.2))
    let g : ℝ × ℝ → ℝ := fun r => (a.arg r.1 r.2 - b.arg (φ r.1) (φ r.2)) / fullTurn
    have hφD : ContinuousOn (Prod.map φ φ) D :=
      ((h.cont.mono hJs).comp continuous_fst.continuousOn fun p hp => hp.1).prodMk
        ((h.cont.mono hJs).comp continuous_snd.continuousOn fun p hp => hp.2.1)
    have hgc : ContinuousOn g D :=
      ((hl1.1.mono hmapa).sub (hl2.1.comp hφD hmapb)).div_const _
    have hgZ : ∀ r ∈ D, ∃ n : ℤ, g r = n := fun r hr => by
      have h1 := hl1.2 r (hmapa hr)
      have h2 := hl2.2 (Prod.map φ φ r) (hmapb hr)
      simp only [Prod.map_fst, Prod.map_snd] at h2
      rw [← h.pos _ (hJs hr.2.1), ← h.pos _ (hJs hr.1)] at h2
      obtain ⟨n, hn⟩ := ArcTurn.argOf_sub h1 h2
      refine ⟨n, ?_⟩
      show (a.arg r.1 r.2 - b.arg (φ r.1) (φ r.2)) / fullTurn = n
      have h2pi : fullTurn ≠ 0 := by
        unfold fullTurn; exact (by positivity : (0 : ℝ) < 2 * π).ne'
      rw [hn, mul_div_cancel_right₀ _ h2pi]
    have hDc : IsPreconnected D := (convex_secantDomain_Icc _ _).isPreconnected
    have hconst : ∀ r ∈ D, ∀ r' ∈ D, g r = g r' := by
      intro r hr r' hr'
      have himg : IsPreconnected (g '' D) := hDc.image g hgc
      obtain ⟨m, hm⟩ := hgZ r hr
      obtain ⟨n, hn⟩ := hgZ r' hr'
      rw [hm, hn]
      by_contra hne
      have hne' : m ≠ n := fun e => hne (by rw [e])
      have hkey : ∀ i j : ℤ, i < j → (i : ℝ) ∈ g '' D → (j : ℝ) ∈ g '' D → False := by
        intro i j hij hi hj
        have h1 : ((i : ℝ) + 1 / 2) ∈ g '' D := by
          refine himg.Icc_subset hi hj ⟨by linarith, ?_⟩
          have : ((i + 1 : ℤ) : ℝ) ≤ j := Int.cast_le.2 hij
          push_cast at this
          linarith
        obtain ⟨r0, hr0, h2⟩ := h1
        obtain ⟨n0, hn0⟩ := hgZ r0 hr0
        rw [hn0] at h2
        have h3 : ((2 * n0 : ℤ) : ℝ) = ((2 * i + 1 : ℤ) : ℝ) := by push_cast; linarith
        have h4 := Int.cast_injective h3
        omega
      rcases lt_or_gt_of_ne hne' with h1 | h1
      · exact hkey m n h1 ⟨r, hr, hm⟩ ⟨r', hr', hn⟩
      · exact hkey n m h1 ⟨r', hr', hn⟩ ⟨r, hr, hm⟩
    have hfg : ∀ r ∈ D, ∀ r' ∈ D, f r = 0 → f r' = 0 := by
      intro r hr r' hr' h0
      have h1 := hconst r hr r' hr'
      have h2pi : fullTurn ≠ 0 := by
        unfold fullTurn; exact (by positivity : (0 : ℝ) < 2 * π).ne'
      have h2 : a.arg r.1 r.2 - b.arg (φ r.1) (φ r.2)
          = a.arg r'.1 r'.2 - b.arg (φ r'.1) (φ r'.2) := (div_left_inj' h2pi).1 h1
      have h3 : f r = f r' := by
        have h4 : ∀ v : ℝ × ℝ, f v
            = a.offset - b.offset + chi k * (a.arg v.1 v.2 - b.arg (φ v.1) (φ v.2)) :=
          fun v => by simp only [f]; ring
        rw [h4, h4, h2]
      rw [← h3, h0]
    have hmemD : ∀ z' ∈ Icc s u, |z' - z| < δ → ∀ᶠ r in 𝓝 (z', z'),
        r.1 ∈ Icc s u → r.2 ∈ Icc s u → r.1 < r.2 → r ∈ D := by
      intro z' _ hz'
      rw [abs_lt] at hz'
      have h1 : ∀ᶠ v in 𝓝 z', v ∈ Ioo (z - δ) (z + δ) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [(h1.prod_nhds h1)] with r hr hr1 hr2 h12
      exact ⟨⟨max_le hr1.1 hr.1.1.le, le_min hr1.2 hr.1.2.le⟩,
        ⟨max_le hr2.1 hr.2.1.le, le_min hr2.2 hr.2.2.le⟩, h12⟩
    have hiff : ∀ z' ∈ Icc s u, |z' - z| < δ →
        (Good a b k s u φ z' ↔ ∃ r ∈ D, f r = 0) := by
      intro z' hz' hzz
      constructor
      · intro hgz
        obtain ⟨r, ⟨h1, h2, h12⟩, h3, h4⟩ :=
          ((frequently_pair hsu hz').and_eventually (hgz.and (hmemD z' hz' hzz))).exists
        exact ⟨r, h4 h1 h2 h12, sub_eq_zero.2 (h3 h1 h2 h12)⟩
      · rintro ⟨r, hr, h0⟩
        filter_upwards [hmemD z' hz' hzz] with r' hr' h1 h2 h12
        exact sub_eq_zero.1 (hfg r hr r' (hr' h1 h2 h12) h0)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ0)] with z' hz' hzz
    rw [mem_ball, Real.dist_eq] at hzz
    rw [hiff z hz (by simpa using hδ0), hiff z' hz' hzz]
  have := isPreconnected_Icc.induction₂
    (fun z z' => Good a b k s u φ z ↔ Good a b k s u φ z') hloc
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h1 => h1.symm) hx hy
  exact this.1 hg

/-- A correspondence with the secant condition at one time is an agreement. -/
theorem agreesOn_of_corr {a b : Passage} {k s u t w : ℝ} {φ : ℝ → ℝ} (hsu : s < u)
    (htw : t < w) (h : Corr a b s u t w φ) (ha : ContinuousOn a.pos (Icc s u))
    (hi : InjOn a.pos (Icc s u)) (hb : ContinuousOn b.pos (Icc t w))
    (hma : Moving a s u) (hmb : Moving b t w) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc s u)
    (hg : Good a b k s u φ x₀) : a.agreesOn b k s u t w := by
  refine ⟨piece_eq_of_corr hsu htw h ha hb, fun x hx y hy hxy => ?_⟩
  have hbinj : ∀ x ∈ Icc s u, ∀ y ∈ Icc t w, a.pos x = b.pos y → y = φ x := by
    intro x hx y hy hxy
    obtain ⟨x', hx', hx'y⟩ := h.onto hy
    have : a.pos x = a.pos x' := by rw [hxy, h.pos x' hx', hx'y]
    rw [hi hx hx' this, hx'y]
  have hyx := hbinj x hx y hy hxy
  have hgx := good_const hsu h hma hmb hx₀ hx hg
  have hfst : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.1)) (𝓝 ((x, y), (x, y)))
      (𝓝 (x, x)) :=
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)).tendsto' _ _ rfl
  filter_upwards [hfst.eventually hgx] with z hz
  intro p q h1 h2 h3 h4 h5 h6 h7 h8
  have e1 := hbinj _ h1 _ h2 h7
  have e2 := hbinj _ h3 _ h4 h8
  rw [e1, e2]
  exact hz h1 h3 h5

/-- An agreement, the first piece injective, is a correspondence with the secant condition. -/
theorem corr_of_agreesOn {a b : Passage} {k s u t w : ℝ} (hsu : s < u) (htw : t < w)
    (ha : ContinuousOn a.pos (Icc s u)) (hi : InjOn a.pos (Icc s u))
    (hb : ContinuousOn b.pos (Icc t w)) (hmb : Moving b t w)
    (h : a.agreesOn b k s u t w) : ∃ φ, Corr a b s u t w φ ∧ Good a b k s u φ s := by
  obtain ⟨φ, hφ⟩ := corr_of_piece_eq hsu htw ha hi hb hmb h.1
  refine ⟨φ, hφ, ?_⟩
  have hs : s ∈ Icc s u := left_mem_Icc.2 hsu.le
  have hst : a.pos s = b.pos t := by rw [hφ.pos s hs, hφ.left]
  have hz := h.2 s hs t (left_mem_Icc.2 htw.le) hst
  set l : Filter (ℝ × ℝ) := 𝓝[Icc s u ×ˢ Icc s u] (s, s) with hl
  have h1 : Tendsto (Prod.fst : ℝ × ℝ → ℝ) l (𝓝[Icc s u] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_fst.tendsto (s, s)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r hr => hr.1)
  have h2 : Tendsto (Prod.snd : ℝ × ℝ → ℝ) l (𝓝[Icc s u] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_snd.tendsto (s, s)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r hr => hr.2)
  have hφs : Tendsto φ (𝓝[Icc s u] s) (𝓝 t) := hφ.left ▸ hφ.cont s hs
  have hm : Tendsto (fun r : ℝ × ℝ => ((r.1, φ r.1), (r.2, φ r.2))) l
      (𝓝 ((s, t), (s, t))) :=
    ((h1.mono_right nhdsWithin_le_nhds).prodMk_nhds (hφs.comp h1)).prodMk_nhds
      ((h2.mono_right nhdsWithin_le_nhds).prodMk_nhds (hφs.comp h2))
  have h3 := eventually_nhdsWithin_iff.1 (hm.eventually hz)
  refine h3.mono fun r hr h4 h5 h6 => ?_
  exact hr ⟨h4, h5⟩ h4 (hφ.maps hsu.le h4) h5 (hφ.maps hsu.le h5) h6 (hφ.mono h4 h5 h6)
    (hφ.pos _ h4) (hφ.pos _ h5)

end IGBlueprint.Lib.N27_3
