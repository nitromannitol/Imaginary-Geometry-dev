import IGBlueprint.Lib.N7_4FinJ

/-!
# Node 7.4: the root of a word and the order of a region chart

`near_word`: the cumulatives of a word read from boundary heights. `ready_transfer`: readiness is read
near the root. `lower_of_le`: the chart of the region beyond a line keeps the order before the root.
`reg_all`: the region beyond a stage that fits, for every lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Cls Fit FRel Trav Last Facts shut realPt_inj realPt_mem mem_opp sign_opp
  sign_ne)
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ} {s : Side} {ζ : SphereMap}

theorem sgn_tend (d : Side) (x r : ℝ) :
    Tendsto (fun z : ℝ => d.sign * z + x) (𝓝[>] r) (𝓝 (d.sign * r + x)) :=
  ((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem sgn_fin (d : Side) (x r : ℝ) {S : Set ℝ} (hS : S.Finite) :
    ∀ᶠ z in 𝓝[>] r, d.sign * z + x ∉ S :=
  N8_2Fin.ne_of_finite (finite_affine (sign_ne d) x hS) r

/-- **The cumulatives, read from the heights.** -/
theorem near_word (hk : 0 < k) {b : ℝ → ℝ} (hb : Stp b) (x : ℝ) (d : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ z in 𝓝[>] r, b (d.sign * z + x) = d.sign * lam k * (1 + (wdOf k b x).cum d r) := by
  obtain ⟨S, hS, h⟩ := wdOf_heights hk hb x
  have h1 := N5_2Fin.finite_marks (wdOf k b x)
  filter_upwards [sgn_fin d 0 r (hS.union h1), N7_3Fin.cum_right_cont (wdOf_ordered k b x) d r,
    self_mem_nhdsWithin] with z hz hc hzr
  rw [add_zero, mem_union, not_or] at hz
  have hz0 : 0 < z := lt_of_le_of_lt hr hzr
  have h0 : (wdOf k b x).heights k (d.sign * z) = b (d.sign * z + x) := h _ hz.1
  rw [← h0, N14_1.heights_of_unmarked_cum (wdOf_ordered k b x) k hz.2, ← hc]
  cases d
  · rw [ite_eq_left (by simp only [Side.sign]; linarith)]
    simp only [Side.sign, neg_mul, one_mul, abs_neg, abs_of_pos hz0]
  · rw [ite_eq_right (by simp only [Side.sign, one_mul]; linarith)]
    simp only [Side.sign, one_mul, abs_of_pos hz0]

theorem lam_pos (hk : 0 < k) : 0 < lam k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)

/-- Bounds of the cumulatives from bounds of the heights. -/
theorem cum_ge (hk : 0 < k) {b : ℝ → ℝ} (hb : Stp b) {x : ℝ} {d : Side} {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ z in 𝓝[>] r, lam k * (1 + C) ≤ d.sign * b (d.sign * z + x)) : C ≤ (wdOf k b x).cum d r := by
  obtain ⟨z, h1, h2⟩ := (h.and (near_word hk hb x d hr)).exists
  rw [h2, ← mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul] at h1
  have := le_of_mul_le_mul_left h1 (lam_pos hk)
  linarith

/-- **Readiness is read near the root.** -/
theorem ready_transfer (hk : 0 < k) {b b' : ℝ → ℝ} (hb : Stp b) (hb' : Stp b') {x x' : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousAt v x') (hv0 : v x' = x)
    (hm : ∀ d : Side, ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < d.sign * (v (d.sign * z + x') - x))
    {S : Set ℝ} (hS : S.Finite) (he : ∀ᶠ y in 𝓝 x', y ∉ S → b' y = b (v y)) :
    (∀ d, (wdOf k b' x').cum d 0 = (wdOf k b x).cum d 0) ∧
      ((wdOf k b x).ready → (wdOf k b' x').ready) := by
  have h1 : ∀ d, (wdOf k b' x').cum d 0 = (wdOf k b x).cum d 0 := by
    intro d
    have t0 := sgn_tend d x' 0
    rw [mul_zero, zero_add] at t0
    have t1 : Tendsto (fun z : ℝ => d.sign * (v (d.sign * z + x') - x)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hm d⟩
      have t2 : Tendsto (fun z : ℝ => d.sign * (v (d.sign * z + x') - x)) (𝓝[>] 0)
          (𝓝 (d.sign * (v x' - x))) := ((hv.tendsto.comp t0).sub_const x).const_mul _
      rwa [hv0, sub_self, mul_zero] at t2
    obtain ⟨z, h2, h3, h4, h5⟩ := ((t1.eventually (near_word hk hb x d le_rfl)).and
      ((near_word hk hb' x' d le_rfl).and ((t0.eventually he).and (sgn_fin d x' 0 hS)))).exists
    have e : d.sign * (d.sign * (v (d.sign * z + x') - x)) + x = v (d.sign * z + x') := by
      rw [← mul_assoc, N7_3Fin.sign_sq]; ring
    rw [e, ← h4 h5, h3] at h2
    have h6 := mul_left_cancel₀ (mul_ne_zero (sign_ne d) (lam_pos hk).ne') h2
    linarith
  exact ⟨h1, fun hr => ready_of_cum (wdOf_ordered _ _ _) fun d => by
    rw [h1 d]; exact N8_1Fin.cum_of_ready hr d⟩

/-! ### The order of a region chart -/

/-- The real function of a chart. -/
def rv (ζ : SphereMap) (y : ℝ) : ℝ := (value (ζ (realPt y))).re

theorem rv_of {y v : ℝ} (h : ζ (realPt y) = realPt v) : rv ζ y = v := by
  unfold rv; rw [h]; rfl

theorem rv_cont (hζ : Emb ζ) (y : ℝ) : ContinuousAt (rv ζ) y := by
  have h1 := (cont_real hζ).continuousAt (x := y)
  have h2 : ContinuousAt value (ζ (realPt y)) := by
    have h3 := hζ.ne_pole y
    rw [← N17_2Chart.pt_value h3]
    exact N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
  exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := fun y : ℝ => ζ (realPt y)) h2 h1)

/-- Far points are far on the ray. -/
theorem far_out (hζ : Emb ζ) {y₁ : ℝ} (hoff : ∀ y : ℝ, s.sign * y < s.sign * y₁ →
    ζ (realPt y) ∈ s.opp.physicalRay) (c t : ℝ) :
    ∃ y, s.sign * y < t ∧ s.sign * y < s.sign * y₁ ∧ s.sign * rv ζ y < c := by
  have h2 : Tendsto (fun n : ℕ => ζ (realPt (-(s.sign * n)))) atTop (𝓝 (ζ pole)) := by
    have h3 : Tendsto (fun n : ℕ => realPt (-(s.sign * n))) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_real_pole ?_, Eventually.of_forall fun n => realPt_mem _⟩
      have h4 : (fun n : ℕ => |-(s.sign * (n : ℝ))|) = fun n : ℕ => (n : ℝ) := by
        funext n
        rw [abs_neg, abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul, Nat.abs_cast]
      rw [h4]
      exact tendsto_natCast_atTop_atTop
    exact (hζ.cont pole N17_2Chart.pole_mem).tendsto.comp h3
  rw [hζ.inf] at h2
  have hK : IsCompact (realPt '' Icc (-|c|) |c|) :=
    isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hp : pole ∉ realPt '' Icc (-|c|) |c| := by
    rintro ⟨x, -, hx⟩
    exact OnePoint.coe_ne_infty _ hx
  obtain ⟨n, hn1, hn2⟩ := ((h2.eventually (hK.isClosed.isOpen_compl.mem_nhds hp)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max (-t) (-(s.sign * y₁)))))).exists
  have e : s.sign * -(s.sign * (n : ℝ)) = -(n : ℝ) := by
    rw [mul_neg, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  have h5 : s.sign * -(s.sign * (n : ℝ)) < s.sign * y₁ := by
    rw [e]; linarith [(le_max_right (-t) (-(s.sign * y₁))).trans_lt hn2]
  refine ⟨_, by rw [e]; linarith [(le_max_left (-t) (-(s.sign * y₁))).trans_lt hn2], h5, ?_⟩
  obtain ⟨v, hv, hv'⟩ := real_mem (hoff _ h5)
  rw [rv_of hv']
  rw [sign_opp] at hv
  by_contra hc
  refine hn1 ⟨v, abs_le.1 ?_, hv'.symm⟩
  have h6 : |v| = |s.sign * v| := by
    rw [abs_mul, show |s.sign| = 1 by cases s <;> simp [Side.sign], one_mul]
  rw [h6, abs_of_neg (by linarith)]
  have := neg_abs_le c
  linarith [not_lt.1 hc]

/-- Intermediate values on the opposite ray. -/
theorem ivt_ray (hζ : Emb ζ) {y₁ : ℝ} (hoff : ∀ y : ℝ, s.sign * y < s.sign * y₁ →
    ζ (realPt y) ∈ s.opp.physicalRay) {y c : ℝ} (hc : c < s.sign * rv ζ y) :
    ∃ y', s.sign * y' < s.sign * y ∧ s.sign * rv ζ y' = c := by
  obtain ⟨y₂, h1, h2, h3⟩ := far_out hζ hoff c (s.sign * y)
  let g : ℝ → ℝ := fun t => s.sign * rv ζ (s.sign * t)
  have hg : Continuous g := continuous_iff_continuousAt.2 fun t => by
    have h4 : ContinuousAt (fun t : ℝ => s.sign * t) t := (continuous_const.mul continuous_id).continuousAt
    exact continuousAt_const.mul (ContinuousAt.comp (f := fun t : ℝ => s.sign * t) (rv_cont hζ _) h4)
  have e : ∀ y, g (s.sign * y) = s.sign * rv ζ y := fun y => by
    show s.sign * rv ζ (s.sign * (s.sign * y)) = _
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Ioo h1.le hg.continuousOn (show c ∈ Ioo _ _ by
    rw [e, e]; exact ⟨h3, hc⟩)
  refine ⟨s.sign * t, ?_, ht'⟩
  rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  exact ht.2

/-- **The order before the root.** -/
theorem lower_of_le (hζ : Emb ζ) {y₁ : ℝ} (hoff : ∀ y : ℝ, s.sign * y < s.sign * y₁ →
    ζ (realPt y) ∈ s.opp.physicalRay) {o y : ℝ} (ho : s.sign * o < s.sign * y₁)
    (hy : s.sign * y < s.sign * o) : s.sign * rv ζ y < s.sign * rv ζ o := by
  have hr : ∀ z, s.sign * z < s.sign * y₁ → ζ (realPt z) = realPt (rv ζ z) := fun z hz => by
    obtain ⟨v, -, hv⟩ := real_mem (hoff z hz)
    rw [rv_of hv, hv]
  have hinj : ∀ z, s.sign * z < s.sign * o → rv ζ z ≠ rv ζ o := fun z hz h => by
    have h1 : ζ (realPt z) = ζ (realPt o) := by rw [hr z (hz.trans ho), hr o ho, h]
    rw [realPt_inj (hζ.inj (realPt_mem _) (realPt_mem _) h1)] at hz
    exact lt_irrefl _ hz
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h1 | h1
  · obtain ⟨z, hz, h2⟩ := ivt_ray hζ hoff h1
    exact hinj z (hz.trans hy) (mul_left_cancel₀ (sign_ne s) h2)
  · exact hinj y hy (mul_left_cancel₀ (sign_ne s) h1.symm)

/-- Every point of the opposite ray is met before the root. -/
theorem cover_ray (hζ : Emb ζ) {y₁ : ℝ} (hoff : ∀ y : ℝ, s.sign * y < s.sign * y₁ →
    ζ (realPt y) ∈ s.opp.physicalRay) (h1 : ζ (realPt y₁) = pt 0) {v : ℝ} (hv : s.sign * v < 0) :
    ∃ y, s.sign * y < s.sign * y₁ ∧ ζ (realPt y) = realPt v := by
  have h2 : rv ζ y₁ = 0 := by
    refine rv_of ?_
    rw [h1, N7_3Fin.realPt_zero]
  obtain ⟨y, hy, hy'⟩ := ivt_ray hζ hoff (y := y₁) (c := s.sign * v) (by rw [h2, mul_zero]; exact hv)
  obtain ⟨u, -, hu⟩ := real_mem (hoff y hy)
  refine ⟨y, hy, ?_⟩
  rw [hu, ← rv_of hu, mul_left_cancel₀ (sign_ne s) hy']

/-! ### The region beyond a stage -/

/-- The chart of the region beyond a stage. -/
def rch (s : Side) (a : Stage) : SphereMap :=
  if a.life = ⊤ then (incident a.path s.opp.sign).chart else a.zipChart a.life.toNNReal

/-- The heights in the region beyond a stage. -/
def rht (k : ℝ) (s : Side) (v : Word) (a : Stage) : ℝ → ℝ :=
  if a.life = ⊤ then (incident a.path s.opp.sign).pocketHeights v k else
    (a.reword v a.life.toNNReal).heights k

/-- The field in the region beyond a stage. -/
def rfd (k : ℝ) (s : Side) (a : Stage) : HField → HField :=
  if a.life = ⊤ then (incident a.path s.opp.sign).inPocket k else fun g => a.active k g a.life.toNNReal

/-- The region beyond a stage that fits. -/
structure Byd (k : ℝ) (s : Side) (w : Word) (e : ℝ) (a : Stage) (y₁ : ℝ) (J : Finset ℝ) : Prop where
  data : RegData k s w e (rfd k s a) (rch s a) ⟨rht k s (oword k s w e) a, J⟩ y₁
  hts : Hts k s (oword k s w e) a.path (rch s a) (rht k s (oword k s w e) a)
  le : s.sign * y₁ ≤ 0
  far : ∀ y, s.sign * y₁ ≤ s.sign * y → rch s a (realPt y) ∈ a.path.trace ∨
    ∃ v, 0 < s.sign * v ∧ rch s a (realPt y) = realPt v

/-- **The region beyond a stage that fits.** -/
theorem reg_all (hk : 0 < k) {w : Word} {e : ℝ} {a : Stage} (hF : Fit s (oword k s w e) a) :
    ∃ y₁ J, Byd k s w e a y₁ J := by
  by_cases hl : a.life = ⊤
  · have hfin : a.path.finish = pole := StrongMarkov.path_finish' hF.gen hl
    obtain ⟨-, h1⟩ := N7_3Fin.side1_incident hF.walk hF.simple hfin
    obtain ⟨h2, h3, h4⟩ := reg_inf (w := w) (e := e) hk h1
    refine ⟨0, (pst h1.chord (oword k s w e) k).changes, ⟨?_, ?_, by simp, fun y hy => ?_⟩⟩
    · unfold rfd rch rht
      rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left hl]
      exact h2
    · unfold rch rht
      rw [ite_eq_left hl, ite_eq_left hl]
      exact h4
    · unfold rch
      rw [ite_eq_left hl]
      rw [mul_zero] at hy
      exact .inl (h3.right y hy)
  · obtain ⟨y₁, h1, h2, h3, h4, h5⟩ := reg_fin hk hF hl
    refine ⟨y₁, (base k (a.reword (oword k s w e) a.life.toNNReal)).changes, ⟨?_, ?_, h1, fun y hy => ?_⟩⟩
    · unfold rfd rch rht
      rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right hl]
      exact h2
    · unfold rch rht
      rw [ite_eq_right hl, ite_eq_right hl]
      exact h5
    · unfold rch
      rw [ite_eq_right hl]
      rcases le_or_gt (s.sign * y) 0 with h6 | h6
      · left
        have h7 : a.zipChart a.life.toNNReal (realPt y) ∈ a.zipChart a.life.toNNReal '' shut s :=
          ⟨_, ⟨y, h6, rfl⟩, rfl⟩
        rw [h3.left] at h7
        rcases h7 with h7 | h7
        · exfalso
          obtain ⟨v, hv, h8⟩ := real_mem h7
          rw [sign_opp] at hv
          obtain ⟨y', hy', h9⟩ := cover_ray h2.emb h2.off h2.tip (v := v) (by linarith)
          have h10 := realPt_inj (h2.emb.inj (realPt_mem _) (realPt_mem _) (h9.trans h8.symm))
          rw [h10] at hy'
          exact absurd hy' (not_lt.2 hy)
        · exact h7
      · right
        obtain ⟨g, hg, hgm⟩ := h3.real
        refine ⟨g y, ?_, hg y h6.le⟩
        have h7 : a.path.finish ∈ a.path.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        have h8 : a.path.finish = realPt (g 0) := by
          rw [h3.tip, ← N7_3Fin.realPt_zero, hg 0 (by simp)]
        have h9 : 0 ≤ s.sign * g 0 := by
          by_contra hc
          exact disjoint_left.1 h3.walk.off (h8 ▸ h7) ⟨g 0, by
            show 0 < s.opp.sign * g 0
            rw [sign_opp]; linarith [not_le.1 hc], rfl⟩
        have h0 : (0 : ℝ) ∈ {x | 0 ≤ s.sign * x} := by simp
        cases s
        · have h11 := hgm (show y ∈ {x | 0 ≤ Side.left.sign * x} from h6.le) h0 (by
            simp only [Side.sign] at h6; linarith)
          simp only [Side.sign] at h9 ⊢
          linarith
        · have h11 := hgm h0 (show y ∈ {x | 0 ≤ Side.right.sign * x} from h6.le) (by
            simp only [Side.sign] at h6; linarith)
          simp only [Side.sign] at h9 ⊢
          linarith

end IGBlueprint.Lib.N7_4Fin
