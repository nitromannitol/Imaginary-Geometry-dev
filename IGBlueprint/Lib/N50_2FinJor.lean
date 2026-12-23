import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N28_2P5Loop
import InteractingSLE.WangWu.ChamberJordan

/-!
# Node 50.2: a chart of a full region is injective up to the boundary

`Full D`: the inside of each Jordan curve which lies in `D`, up to one point, lies in `D`. `inj_closed`: a chart of the disk onto a full region with
finite boundary values is injective on the closed disk. `Esc A`: from each point off `A` one can go to infinity off `A`, and off one more point of
the closure. `full_inter`: the intersection of two such regions is full.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut)

/-- The inside of a Jordan curve in `D`, up to one point, lies in `D`. -/
def Full (D : Set ℂ) : Prop := ∀ (Γ : Set ℂ) (P : ℂ), IsJordanCurve Γ → P ∈ Γ → P ∈ closure D → Γ \ {P} ⊆ D → jordanIn Γ ⊆ D

/-- One can go to infinity off `A`. -/
def Esc (A : Set ℂ) : Prop := ∀ P ∈ closure A, ∀ q ∉ A, q ≠ P → ∃ K : Set ℂ, IsPreconnected K ∧ ¬ Bornology.IsBounded K ∧ q ∈ K ∧
  Disjoint K A ∧ P ∉ K

theorem full_of_esc {A : Set ℂ} (h : Esc A) : Full A := by
  intro Γ P hΓ hP hPA hs q hq
  by_contra hn
  have hqP : q ≠ P := fun e => hq.1 (e ▸ hP)
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := h P hPA q hn hqP
  have hK : Disjoint K Γ := disjoint_left.2 fun w hw hwΓ => by
    by_cases e : w = P
    · exact h5 (e ▸ hw)
    · exact disjoint_left.1 h4 hw (hs ⟨hwΓ, e⟩)
  exact disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut Γ) hq
    (InteractingSLE.WangWu.subset_jordanOut_of_isPreconnected h1 h2 hK h3)

theorem full_inter {A B : Set ℂ} (hA : Full A) (hB : Full B) : Full (A ∩ B) := fun Γ P hΓ hP hPA hs =>
  subset_inter (hA Γ P hΓ hP (closure_mono inter_subset_left hPA) (hs.trans inter_subset_left))
    (hB Γ P hΓ hP (closure_mono inter_subset_right hPA) (hs.trans inter_subset_right))

/-- The side of the line through `x` and `y`. -/
def sd2 (x y z : ℂ) : ℝ := ((z - x) * (starRingEnd ℂ) (y - x)).im

theorem sd2_cont (x y : ℂ) : Continuous (sd2 x y) := by unfold sd2; fun_prop

theorem convex_side (x y : ℂ) (ε : ℝ) : Convex ℝ {z | 0 < ε * sd2 x y z} := by
  intro a ha b hb s t hs ht hst
  show 0 < ε * sd2 x y (s • a + t • b)
  have e : sd2 x y (s • a + t • b) = s * sd2 x y a + t * sd2 x y b := by
    unfold sd2
    rw [show s • a + t • b - x = (s:ℂ) * (a - x) + (t:ℂ) * (b - x) by
      rw [Complex.real_smul, Complex.real_smul]
      have : (s:ℂ) + t = 1 := by exact_mod_cast hst
      linear_combination (1 - (s:ℂ) - t) * 0 + x * this]
    simp only [add_mul, mul_assoc, Complex.add_im, Complex.im_ofReal_mul]
  rw [e]
  have h1 : 0 < ε * sd2 x y a := ha
  have h2 : 0 < ε * sd2 x y b := hb
  rcases hs.eq_or_lt with h | h
  · have : t = 1 := by linarith
    rw [← h, this]; linarith
  · nlinarith [mul_pos h h1, mul_nonneg ht h2.le]

/-! ### The chart -/

theorem cD {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) : z ∈ closure D := by
  have h : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← h] at hz; exact hz

section Inj

variable {f : SphereMap} {D : Set ℂ} {g : ℂ → ℂ} (hf : Extended f disc (pt '' D)) (hg : ∀ z ∈ closedBall (0:ℂ) 1, f (pt z) = pt (g z))
include hf hg

theorem g_cont : ContinuousOn g (closedBall 0 1) := by
  intro z hz
  have h1 : ContinuousWithinAt (fun w => f (pt w)) (closedBall 0 1) z := by
    have h2 := hf.2 (pt z) (by rw [N20_0.closure_disc_eq_image]; exact ⟨z, by first | exact cD hz | exact cD hw, rfl⟩)
    refine h2.comp OnePoint.continuous_coe.continuousWithinAt fun w hw => ?_
    rw [N20_0.closure_disc_eq_image]; exact ⟨w, by first | exact cD hz | exact cD hw, rfl⟩
  have h3 : ContinuousWithinAt (fun w => pt (g w)) (closedBall 0 1) z := h1.congr (fun w hw => (hg w hw).symm) (hg z hz).symm
  exact OnePoint.isOpenEmbedding_coe.isInducing.continuousWithinAt_iff.2 h3

theorem g_mem {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : g z ∈ D := by
  obtain ⟨w, hw, e⟩ := hf.1.2.2.1.mapsTo (show pt z ∈ disc from ⟨z, hz, rfl⟩)
  rw [hg z (ball_subset_closedBall hz)] at e
  exact OnePoint.coe_injective e ▸ hw

theorem g_surj {w : ℂ} (hw : w ∈ D) : ∃ z ∈ ball (0:ℂ) 1, g z = w := by
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hf.1.2.2.1.surjOn ⟨w, hw, rfl⟩
  exact ⟨z, hz, OnePoint.coe_injective ((hg z (ball_subset_closedBall hz)).symm.trans e)⟩

theorem g_inj : InjOn g (ball 0 1) := fun a ha b hb e => by
  have h1 : f (pt a) = f (pt b) := by rw [hg a (ball_subset_closedBall ha), hg b (ball_subset_closedBall hb), e]
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h1)

theorem D_open : IsOpen D := OnePoint.isOpenEmbedding_coe.isOpen_iff_image_isOpen.2 hf.1.2.1.1

/-- The boundary values are off the region. -/
theorem g_off {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) : g z ∉ D := fun h => by
  have h1 := ArcNonconstancy.mapsTo_frontier hf (show pt z ∈ unitCircle from ⟨z, hz, rfl⟩)
  rw [hg z (sphere_subset_closedBall hz)] at h1
  exact h1.2 (hf.1.2.1.1.interior_eq.symm ▸ ⟨_, h, rfl⟩)

/-- **A chart onto a full region is injective up to the boundary.** -/
theorem inj_closed (hD : Full D) : InjOn g (closedBall 0 1) := by
  have hc := g_cont hf hg
  -- two points of the circle
  have key : ∀ x ∈ sphere (0:ℂ) 1, ∀ y ∈ sphere (0:ℂ) 1, g x = g y → x = y := by
    intro x hx y hy e
    by_contra hne
    set p : ℝ → ℂ := fun t => g (AffineMap.lineMap x y t) with hp
    have hseg : ∀ t ∈ Icc (0:ℝ) 1, AffineMap.lineMap x y t ∈ closedBall (0:ℂ) 1 := fun t ht =>
      (convex_closedBall (0:ℂ) 1).lineMap_mem (sphere_subset_closedBall hx) (sphere_subset_closedBall hy) ht
    have hopen : ∀ t ∈ Ioo (0:ℝ) 1, AffineMap.lineMap x y t ∈ ball (0:ℂ) 1 := fun t ht => by
      have h1 := (strictConvex_closedBall ℝ (0:ℂ) 1).openSegment_subset (sphere_subset_closedBall hx) (sphere_subset_closedBall hy) hne
      rw [interior_closedBall _ one_ne_zero] at h1
      exact h1 (by rw [openSegment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩)
    have hlc : Continuous fun t : ℝ => (AffineMap.lineMap x y t : ℂ) := AffineMap.lineMap_continuous
    have hli : Function.Injective fun t : ℝ => (AffineMap.lineMap x y t : ℂ) := AffineMap.lineMap_injective ℝ hne
    have p0 : p 0 = g x := by simp [hp]
    have p1 : p 1 = g y := by simp [hp]
    have hpD : ∀ t ∈ Ioo (0:ℝ) 1, p t ∈ D := fun t ht => g_mem hf hg (hopen t ht)
    have hxD := g_off hf hg hx
    have hpi : InjOn p (Ico 0 1) := by
      intro s hs t ht h
      rcases hs.1.eq_or_lt with h0 | h0 <;> rcases ht.1.eq_or_lt with h1 | h1
      · rw [← h0, ← h1]
      · rw [← h0, p0] at h; exact absurd (h ▸ hpD t ⟨h1, ht.2⟩) hxD
      · rw [← h1, p0] at h; exact absurd (h ▸ hpD s ⟨h0, hs.2⟩) hxD
      · exact hli (g_inj hf hg (hopen s ⟨h0, hs.2⟩) (hopen t ⟨h1, ht.2⟩) h)
    set Γ := p '' Icc 0 1 with hΓd
    have hΓ : IsJordanCurve Γ := N28_2P5.loop_jordan one_pos (hc.comp hlc.continuousOn hseg) hpi (by rw [p0, p1, e])
    have hPΓ : g x ∈ Γ := ⟨0, ⟨le_rfl, zero_le_one⟩, p0⟩
    have hΓD : Γ \ {g x} ⊆ D := by
      rintro _ ⟨⟨t, ht, rfl⟩, hn⟩
      refine hpD t ⟨lt_of_le_of_ne ht.1 fun h => hn ?_, lt_of_le_of_ne ht.2 fun h => hn ?_⟩
      · rw [← h]; exact p0
      · rw [h]; exact p1.trans e.symm
    have hcl : ∀ z ∈ sphere (0:ℂ) 1, g z ∈ closure D := fun z hz => by
      have h1 : z ∈ closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hz
      have h2 := (hc z (sphere_subset_closedBall hz)).mono ball_subset_closedBall
      exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact g_mem hf hg hw) (h2.mem_closure_image h1)
    have hIn := hD Γ (g x) hΓ hPΓ (hcl x hx) hΓD
    -- the points of the chord
    have hsd0 : ∀ z ∈ ball (0:ℂ) 1, sd2 x y z = 0 → g z ∈ Γ := by
      intro z hz h0
      have hyx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      set c : ℝ := ((z - x) * (starRingEnd ℂ) (y - x)).re / Complex.normSq (y - x) with hcd
      have hN : Complex.normSq (y - x) ≠ 0 := (Complex.normSq_pos.2 hyx).ne'
      have h1 : (z - x) * (starRingEnd ℂ) (y - x) = ((c * Complex.normSq (y - x) : ℝ) : ℂ) := by
        rw [hcd, div_mul_cancel₀ _ hN]
        exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact h0)
      have h2 : z = AffineMap.lineMap x y c := by
        have h3 : (starRingEnd ℂ) (y - x) ≠ 0 := (map_ne_zero _).2 hyx
        have h4 : z - x = c * (y - x) := by
          refine mul_right_cancel₀ h3 (h1.trans ?_)
          rw [mul_assoc, Complex.mul_conj]; push_cast; ring
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, ← h4]; ring
      refine ⟨c, ?_, by rw [hp]; exact congrArg g h2.symm⟩
      -- the line meets the ball in the chord
      have hq : ∀ t : ℝ, Complex.normSq (AffineMap.lineMap x y t) = 1 - t * (1 - t) * Complex.normSq (y - x) := fun t => by
        have hx1 : Complex.normSq x = 1 := by rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx]; norm_num
        have hy1 : Complex.normSq y = 1 := by rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hy]; norm_num
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul] at hx1 hy1 ⊢
        linear_combination (1 - t) * hx1 + t * hy1
      have h5 : Complex.normSq z < 1 := by
        rw [Complex.normSq_eq_norm_sq]
        have := mem_ball_zero_iff.1 hz
        nlinarith [norm_nonneg z]
      rw [h2, hq] at h5
      have h6 : 0 < c * (1 - c) := by
        have : 0 < c * (1 - c) * Complex.normSq (y - x) := by linarith
        exact (pos_iff_pos_of_mul_pos this).2 (Complex.normSq_pos.2 hyx)
      constructor
      · by_contra h7; nlinarith [not_le.1 h7]
      · by_contra h7; nlinarith [not_le.1 h7]
    have hside : ∀ ε : ℝ, ε ≠ 0 → IsPreconnected (g '' (ball 0 1 ∩ {z | 0 < ε * sd2 x y z})) ∧
        g '' (ball 0 1 ∩ {z | 0 < ε * sd2 x y z}) ⊆ Γᶜ := fun ε hε => by
      refine ⟨((convex_ball _ _).inter (convex_side x y ε)).isPreconnected.image _ (hc.mono (inter_subset_left.trans ball_subset_closedBall)), ?_⟩
      rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ ⟨t, ht, h⟩
      have h1 : t ∈ Ioo (0:ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht.1 fun h' => hxD ?_, lt_of_le_of_ne ht.2 fun h' => hxD ?_⟩
        · rw [← p0, h', h]; exact g_mem hf hg hz
        · rw [e, ← p1, ← h', h]; exact g_mem hf hg hz
      have h2 := g_inj hf hg (hopen t h1) hz h
      have h3 : sd2 x y z = 0 := by
        rw [← h2]; unfold sd2
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul, add_sub_cancel_right, mul_assoc, Complex.mul_conj,
          ← Complex.ofReal_mul, Complex.ofReal_im]
      have h4 : 0 < ε * sd2 x y z := hz'
      rw [h3, mul_zero] at h4
      exact lt_irrefl _ h4
    -- no side is inside
    have hout : ∀ ε : ℝ, ε ≠ 0 → g '' (ball 0 1 ∩ {z | 0 < ε * sd2 x y z}) ⊆ jordanOut Γ := by
      intro ε hε
      obtain ⟨a1, a2⟩ := hside ε hε
      rcases InteractingSLE.WangWu.IsPreconnected.subset_jordanIn_or_subset_jordanOut hΓ a1 (subset_compl_iff_disjoint_right.1 a2) with h | h
      swap
      · exact h
      exfalso
      have hconst : ∀ z ∈ sphere (0:ℂ) 1, 0 < ε * sd2 x y z → g z = g x := by
        intro z hz hz'
        have hO : IsOpen {w | 0 < ε * sd2 x y w} := isOpen_lt continuous_const (continuous_const.mul (sd2_cont x y))
        have h1 : z ∈ closure (ball (0:ℂ) 1 ∩ {w | 0 < ε * sd2 x y w}) := by
          have : z ∈ closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hz
          exact (hO.inter_closure ⟨hz', this⟩ : z ∈ closure ({w | 0 < ε * sd2 x y w} ∩ ball (0:ℂ) 1)) |> fun h => by rwa [inter_comm] at h
        have h2 := ((hc z (sphere_subset_closedBall hz)).mono (inter_subset_left.trans ball_subset_closedBall)).mem_closure_image h1
        have h3 := closure_mono h h2
        rw [closure_eq_self_union_frontier, InteractingSLE.WangWu.frontier_jordanIn hΓ] at h3
        rcases h3 with h3 | h3
        · exact absurd (hIn h3) (g_off hf hg hz)
        · by_contra h4
          exact g_off hf hg hz (hΓD ⟨h3, h4⟩)
      obtain ⟨a, b, hab, hI⟩ : ∃ a b : ℝ, a < b ∧ ∀ t ∈ Ioo a b, 0 < ε * sd2 x y (cis t) := by
        -- a point of the circle on this side
        obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, 0 < ε * sd2 x y (cis t₀) := by
          have hyx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
          set v : ℂ := (y - x) / ‖y - x‖ with hv
          have hn : (‖y - x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hyx)
          have hv1 : ‖v‖ = 1 := by rw [hv, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hyx)]
          obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : ℝ, 0 < ε * σ ∧ (σ = 1 ∨ σ = -1) := by
            rcases lt_or_gt_of_ne hε with h | h
            · exact ⟨-1, by linarith, Or.inr rfl⟩
            · exact ⟨1, by linarith, Or.inl rfl⟩
          have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
          have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
          have hvv : v = cis v.arg := by
            unfold cis
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v, hv1]
            rw [Complex.ofReal_one, one_mul]
          have hw : (σ : ℂ) * (Complex.I * v) = cis (v.arg + σ * (π / 2)) := by
            rcases hσ2 with h | h <;> rw [h] <;> unfold cis at hvv ⊢
            · push_cast; rw [one_mul, one_mul, add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← hvv]; ring
            · push_cast; rw [neg_one_mul, neg_one_mul, add_mul, Complex.exp_add, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
                Complex.inv_I, ← hvv]; ring
          refine ⟨v.arg + σ * (π / 2), ?_⟩
          rw [← hw]
          have hvc : (starRingEnd ℂ) (y - x) = ‖y - x‖ * (starRingEnd ℂ) v := by
            rw [hv, map_div₀, Complex.conj_ofReal]; field_simp
          have e1 : sd2 x y (σ * (Complex.I * v)) = ‖y - x‖ * (σ - (x * (starRingEnd ℂ) v).im) := by
            unfold sd2
            rw [hvc]
            have : (σ * (Complex.I * v) - x) * (‖y - x‖ * (starRingEnd ℂ) v) =
                ((‖y - x‖ : ℝ) : ℂ) * (((σ : ℝ) : ℂ) * Complex.I * (v * (starRingEnd ℂ) v) - x * (starRingEnd ℂ) v) := by ring
            rw [this, Complex.im_ofReal_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, hv1]
            simp
          rw [e1]
          -- |Im (x conj v)| < 1, since x is not orthogonal to the chord
          have h7 : |(x * (starRingEnd ℂ) v).im| < 1 := by
            have h8 : Complex.normSq (x * (starRingEnd ℂ) v) = 1 := by
              rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, hv1, hx1]; norm_num
            have h9 : (x * (starRingEnd ℂ) v).re ≠ 0 := by
              intro h0
              have h10 : (x * (starRingEnd ℂ) (y - x)).re = 0 := by
                rw [hvc, show x * (‖y - x‖ * (starRingEnd ℂ) v) = ((‖y - x‖ : ℝ) : ℂ) * (x * (starRingEnd ℂ) v) by ring, Complex.re_ofReal_mul, h0,
                  mul_zero]
              have hx2 : Complex.normSq x = 1 := by rw [Complex.normSq_eq_norm_sq, hx1]; norm_num
              have hy2 : Complex.normSq y = 1 := by rw [Complex.normSq_eq_norm_sq, hy1]; norm_num
              have h11 : Complex.normSq (y - x) = 0 := by
                simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hx2 hy2 h10 ⊢
                linear_combination hy2 - hx2 - 2 * h10
              exact hyx (Complex.normSq_eq_zero.1 h11)
            rw [Complex.normSq_apply] at h8
            have h12 : 0 < (x * (starRingEnd ℂ) v).re * (x * (starRingEnd ℂ) v).re := mul_self_pos.2 h9
            exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
          have h13 : 0 < σ * (σ - (x * (starRingEnd ℂ) v).im) := by
            have := abs_lt.1 h7
            rcases hσ2 with h | h <;> rw [h] <;> linarith
          have hσσ : σ * σ = 1 := by rcases hσ2 with h | h <;> rw [h] <;> norm_num
          have : ε * (‖y - x‖ * (σ - (x * (starRingEnd ℂ) v).im)) = (ε * σ) * ‖y - x‖ * (σ * (σ - (x * (starRingEnd ℂ) v).im)) := by
            linear_combination (-(ε * ‖y - x‖ * (σ - (x * (starRingEnd ℂ) v).im))) * hσσ
          rw [this]
          exact mul_pos (mul_pos hσ1 (norm_pos_iff.2 hyx)) h13
        have hO : IsOpen {t : ℝ | 0 < ε * sd2 x y (cis t)} := isOpen_lt continuous_const (continuous_const.mul ((sd2_cont x y).comp (by
          unfold cis; fun_prop)))
        obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.1 hO t₀ ht₀
        exact ⟨t₀ - δ, t₀ + δ, by linarith, fun t ht => hB (by rw [Real.ball_eq_Ioo]; exact ht)⟩
      refine ArcNonconstancy.not_const_on_arc hf hab (pt (g x)) fun t ht => ?_
      have h5 : cis t ∈ sphere (0:ℂ) 1 := by rw [mem_sphere_zero_iff_norm]; unfold cis; exact Complex.norm_exp_ofReal_mul_I t
      show f (pt (cis t)) = _
      rw [hg _ (sphere_subset_closedBall h5), hconst _ h5 (hI t ht)]
    -- a point of the chord is close to the inside
    have hm : p (1/2) ∈ Γ := ⟨1/2, by norm_num, rfl⟩
    have h1 : p (1/2) ∈ closure (jordanIn Γ) := by
      rw [← InteractingSLE.WangWu.frontier_jordanIn hΓ] at hm; exact frontier_subset_closure hm
    obtain ⟨w, hwD, hwI⟩ := mem_closure_iff.1 h1 D (D_open hf hg) (hpD _ (by norm_num))
    obtain ⟨z, hz, rfl⟩ := g_surj hf hg hwD
    have hd := InteractingSLE.WangWu.disjoint_jordanIn_jordanOut Γ
    rcases lt_trichotomy (sd2 x y z) 0 with h | h | h
    · exact disjoint_left.1 hd hwI (hout (-1) (by norm_num) ⟨z, ⟨hz, by show 0 < -1 * sd2 x y z; linarith⟩, rfl⟩)
    · exact hwI.1 (hsd0 z hz h)
    · exact disjoint_left.1 hd hwI (hout 1 one_ne_zero ⟨z, ⟨hz, by show 0 < 1 * sd2 x y z; linarith⟩, rfl⟩)
  have hcase : ∀ z ∈ closedBall (0:ℂ) 1, z ∈ ball (0:ℂ) 1 ∨ z ∈ sphere (0:ℂ) 1 := fun z hz => by
    rw [← ball_union_sphere] at hz; exact hz
  intro x hx y hy e
  rcases hcase x hx with h1 | h1 <;> rcases hcase y hy with h2 | h2
  · exact g_inj hf hg h1 h2 e
  · exact absurd (e ▸ g_mem hf hg h1) (g_off hf hg h2)
  · exact absurd (e.symm ▸ g_mem hf hg h2) (g_off hf hg h1)
  · exact key x h1 y h2 e

end Inj

end IGBlueprint.Lib.N50_2Fin
