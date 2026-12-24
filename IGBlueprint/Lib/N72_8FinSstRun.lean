import IGBlueprint.Lib.N72_8FinSstLin
import IGBlueprint.Lib.N72_7FinAboDom
import IGBlueprint.Lib.N72_7FinAbtChd
import IGBlueprint.Lib.N72_7FinAbtCov
import IGBlueprint.Lib.N72_6FinWlkJnt

/-!
# Node 72.8, `RimStep`: the real line near the collision point runs on the right wall (not random)

`F = radialCoverInv W v`, `F α = gm 1`. `run_wall`: near `α` the real line goes under `F - 2π` to the right wall, on both sides of the cut point, against its order. The image of a small half
disc is above the line `rwl` (it meets the domain at the collision, `ee_top`), its real points are in the band, so they are on the line; the order is `orient_up`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal Pointwise

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N72_3Fin (Good T old orient_up)
open IGBlueprint.Lib.N72_3Fin.Lap
open IGBlueprint.Lib.N72_5Fin (sE_eq mE_sE)
open IGBlueprint.Lib.N72_6Fin (plate_ne)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverStep_im coverInv_step)
open IGBlueprint.Lib.N72_7Fin.Abo (EE TT ee_image ee_pre ee_exp_cl exp_D tt_of tt_exp dom_cl)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_sE mu_real mu_cont)
open IGBlueprint.Lib.N72_7Fin.Abt (mu_H cov)

/-! ### Proper lines and times -/

theorem line_closed {f : ℝ → ℂ} (h : ProperLine f) : IsClosedEmbedding f := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap h.cont h.inj (IsProperMap.isClosedMap (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, ?_⟩))
  rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded, cocompact_eq_atBot_atTop]
  have h1 : ∀ t, |(f t).re| ≤ ‖f t‖ := fun t => Complex.abs_re_le_norm _
  exact (tendsto_atTop_mono h1 (tendsto_abs_atBot_atTop.comp h.lo)).sup (tendsto_atTop_mono h1 (tendsto_abs_atTop_atTop.comp h.hi))

/-- The point of the wall at a time of the line. -/
def um (a t : ℝ) : ℝ := if t ≤ 0 then a - (1 - a) * t else a * (1 - t)

variable {A : ℝ → ℂ} {a : ℝ}

theorem um_cont : Continuous (um a) := by
  unfold um
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t e => ?_
  rw [e]; ring

theorem um_anti (h0 : 0 < a) (h1 : a < 1) : StrictAnti (um a) := fun s t h => by
  have h2 : 0 < 1 - a := by linarith
  unfold um
  split_ifs with c1 c2 c2 <;> nlinarith

theorem um_mem (h0 : 0 < a) (h1 : a < 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) (1 / 2)) : um a t ∈ Ioo (a / 2) 1 := by
  unfold um
  split_ifs with c <;> constructor <;> nlinarith [ht.1, ht.2]

theorem um_run (W : Wl A a) (h1 : a < 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) (1 / 2)) : rwl A a t = A (um a t) := by
  unfold um
  split_ifs with c
  · exact rwl_mid W h1 ⟨ht.1.le, c⟩
  · rw [rwl_hi W h1 (not_le.1 c).le, W.gam_on ⟨(not_le.1 c).le, by linarith [ht.2]⟩]

/-! ### The coordinate `mu` on the diameter -/

theorem mu_re {u : ℝ} (hu : u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : mu u = (((mu u).re : ℝ) : ℂ) ∧ |(mu u).re| < 1 := by
  obtain ⟨h1, h2⟩ := mu_real (t := u) (abs_lt.2 ⟨by linarith [hu.1], hu.2⟩)
  exact ⟨Complex.ext (by simp) (by simp [h1]), h2⟩

theorem mu_mono : StrictMonoOn (fun u : ℝ => (mu u).re) (Ioo (-(1 / 2)) (1 / 2)) := fun u hu w hw h => by
  have key : ∀ {u : ℝ}, u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → u * (1 + (mu u).re ^ 2) = (mu u).re := fun {u} hu => by
    obtain ⟨e, -⟩ := mu_re hu
    obtain ⟨h1, h2⟩ := mu_sE (z := (u : ℂ)) (by simp)
    rw [sE_eq, div_eq_iff h2, e] at h1
    exact_mod_cast h1.symm
  have k1 := key hu
  have k2 := key hw
  have a1 := abs_lt.1 (mu_re hu).2
  have a2 := abs_lt.1 (mu_re hw).2
  by_contra hn
  have h3 : (mu w).re ≤ (mu u).re := not_lt.1 hn
  generalize (mu u).re = b at *
  generalize (mu w).re = c at *
  have h4 : 0 ≤ (b - c) * (1 - b * c) := mul_nonneg (by linarith) (by nlinarith)
  have h5 : 0 < (1 + b ^ 2) * (1 + c ^ 2) := by positivity
  nlinarith [mul_pos (sub_pos.2 h) h5]

theorem mu_surj {ζ : ℝ} (h : |ζ| < 1) : ∃ u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), mu u = ζ := by
  have h1 := abs_lt.1 h
  have h2 : 0 < 1 + ζ ^ 2 := by positivity
  refine ⟨ζ / (1 + ζ ^ 2), ⟨by rw [lt_div_iff₀ h2]; nlinarith, by rw [div_lt_iff₀ h2]; nlinarith⟩, ?_⟩
  have h3 := mE_sE (ζ := (ζ : ℂ)) ⟨by simp, by rw [Complex.norm_real]; exact h.le⟩ (by rw [Complex.norm_real]; exact h)
  rw [sE_eq] at h3
  unfold mu; push_cast; exact h3

/-! ### The domain at the collision is above the line -/

variable {p : ConeProfile} {r : Radial}

theorem dom_off (hA : AllGen r.W) {v u : ℝ≥0} (hu : u ≤ v) {w : ℂ} (h : w ∈ radialDomain r.W v) : r.tip u ≠ w := fun e => by
  rw [(hA.gen0 v).2.2.2.2.2] at h
  exact (connectedComponentIn_subset _ _ h).2 ⟨u, ⟨bot_le, hu⟩, e⟩

variable (h : Good p r) {W : BankPair} (hW : W.encloses (old p r)) {q : ℝ} (L : Loop (gm p r) q) (hA : Wl (wal W .right) a) (h1 : a < 1)
  (e : wal W .right a = gm p r q)
include h hW L hA h1

theorem ee_top : EE r (T p r) ⊆ upSet (rwl (wal W .right) a) := by
  have hg := h.sound.gen
  have hT : (0 : ℝ) < T p r := h.sound.pos
  obtain ⟨o1, o2, d, c, -, -, ⟨Y, hY⟩, -⟩ := (line_rwl hA h1).sides
  have tr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ n : ℤ, wal W .right u + 2 * π * n ∈ TT p r ((T p r : ℝ) / T p r) := fun u hu n => by
    obtain ⟨t, ht, e1⟩ := wal_gm h hW L .right hu
    exact ⟨t, by rwa [div_self hT.ne'], n, by rw [e1]⟩
  have hoff : EE r (T p r) ⊆ upSet (rwl (wal W .right) a) ∪ downSet (rwl (wal W .right) a) := fun z hz => by
    rw [c]; intro hr
    have h2 : z ∈ TT p r ((T p r : ℝ) / T p r) := by
      rcases rwl_cases hA h1 hz.1.le hr with ⟨u, hu, rfl⟩ | h3
      · have := tr u hu 0; rwa [Int.cast_zero, mul_zero, add_zero] at this
      · obtain ⟨u, hu, n, rfl⟩ := hA.mem_range.1 h3; exact tr u (hA.sub hu) n
    obtain ⟨u, hu, e2⟩ := tt_exp h h2
    exact dom_off hg hu hz.2 e2
  have hex : ∃ y : ℝ, Y ≤ y ∧ 0 < y ∧ Complex.exp (Complex.I * ((y : ℂ) * Complex.I)) ∈ radialDomain r.W (T p r) := by
    have h2 : Tendsto (fun y : ℝ => Complex.exp (Complex.I * ((y : ℂ) * Complex.I))) atTop (𝓝 0) := by
      have h3 : (fun y : ℝ => Complex.exp (Complex.I * ((y : ℂ) * Complex.I))) = fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ) := funext fun y => by
        rw [Complex.ofReal_exp]; congr 1; push_cast; linear_combination (y : ℂ) * Complex.I_sq
      rw [h3, ← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_neg_atTop_nhds_zero)
    have h4 := h2.eventually ((RadGen.isOpen_radialDomain (RadSew.contW hg.cont (T p r))).mem_nhds (RadGen.zero_mem_radialDomain (RadSew.contW hg.cont (T p r))))
    obtain ⟨y, h5, h6, h7⟩ := (h4.and ((eventually_ge_atTop Y).and (eventually_gt_atTop 0))).exists
    exact ⟨y, h6, h7, h5⟩
  obtain ⟨y, y1, y2, y3⟩ := hex
  exact (ee_pre hg).subset_left_of_subset_union o1 o2 d hoff ⟨_, ⟨by simpa using y2, y3⟩, hY y y1⟩

omit h1 in
/-- **The wall near and after the cut point is old.** -/
theorem late_wall : ∃ t₀ ∈ Ico (0 : ℝ) 1, ∀ u ∈ Icc (a / 2) 1, ∃ t ∈ Icc (0 : ℝ) t₀, wal W .right u = gm p r t := by
  have h0 := hA.mem.1
  have hsub : Icc (a / 2) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
  set M := wal W .right '' Icc (a / 2) 1 with hM
  have hMc : IsCompact M := isCompact_Icc.image_of_continuousOn (hA.cont.mono hsub)
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ gm p r ⁻¹' M) := isCompact_Icc.inter_right (hMc.isClosed.preimage L.cont)
  have hm : ∀ u ∈ Icc (a / 2) 1, ∃ t ∈ Icc (0 : ℝ) 1 ∩ gm p r ⁻¹' M, wal W .right u = gm p r t := fun u hu => by
    obtain ⟨t, ht, e1⟩ := wal_gm h hW L .right (hsub hu)
    exact ⟨t, ⟨ht, u, hu, e1⟩, e1⟩
  obtain ⟨t', ht', -⟩ := hm 1 ⟨by linarith [hA.mem.2], le_rfl⟩
  obtain ⟨t₀, ⟨h2, u, hu, e1⟩, h3⟩ := hK.exists_isGreatest ⟨t', ht'⟩
  refine ⟨t₀, ⟨h2.1, lt_of_le_of_ne h2.2 fun e2 => ?_⟩, fun u hu => ?_⟩
  · rw [e2, ← wal_zero h hW L .right] at e1
    have := hA.inj (hsub hu) ⟨le_rfl, zero_le_one⟩ e1
    linarith [hu.1]
  · obtain ⟨t, ht, e2⟩ := hm u hu
    exact ⟨t, ⟨ht.1.1, h3 ht⟩, e2⟩

include e

/-- **The real line near the collision point runs on the right wall.** -/
theorem run_wall {t₀ : ℝ} (ht₀ : ∀ u ∈ Icc (a / 2) 1, ∃ t ∈ Icc (0 : ℝ) t₀, wal W .right u = gm p r t) {v : ℝ≥0} (hv : v < T p r) (htv : t₀ ≤ (v : ℝ) / T p r) {α : ℝ}
    (hα : coverStep r.W v (T p r) (r.W (T p r)) = α) (hF : radialCoverInv r.W v α = gm p r 1) (him : 0 < (gm p r 1).im) :
    ∃ η > 0, ∃ ν : ℝ → ℝ, ContinuousOn ν (Ioo (α - η) (α + η)) ∧ StrictAntiOn ν (Ioo (α - η) (α + η)) ∧ MapsTo ν (Ioo (α - η) (α + η)) (Ioo 0 1) ∧ ν α = a ∧
      ∀ b ∈ Ioo (α - η) (α + η), radialCoverInv r.W v b = wal W .right (ν b) + 2 * π := by
  have hg := h.sound.gen
  have hT : (0 : ℝ) < T p r := h.sound.pos
  have h0 := hA.mem.1
  have hvT : (v : ℝ) / T p r < 1 := (div_lt_one hT).2 hv
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := radialCoverInv_spec hg.cont (hg.gen0 v)
  set F := radialCoverInv r.W v with hFd
  set A := wal W .right with hAd
  set R := rwl A a with hR
  have hRl : ProperLine R := line_rwl hA h1
  have hRe := line_closed hRl
  obtain ⟨o1, o2, d, c, -⟩ := hRl.sides
  have z1 : F α - 2 * π = R 0 := by rw [hF, L.fin, hR, rwl_zero hA h1, e]; ring
  -- the two closed sets to avoid
  set P : Set ℂ := (fun n : ℤ => ((2 * π * (n : ℝ) : ℝ) : ℂ)) '' {1}ᶜ with hP
  have hPc : IsClosed P := by
    have h1 : IsClosedEmbedding fun n : ℤ => ((2 * π * (n : ℝ) : ℝ) : ℂ) :=
      Complex.isometry_ofReal.isClosedEmbedding.comp ((Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne').isClosedEmbedding.comp Int.isClosedEmbedding_coe_real)
    exact h1.isClosedMap _ (isClosed_discrete _)
  set C1 : Set ℂ := gm p r '' Icc 0 ((v : ℝ) / T p r) + P with hC1
  have c1 : IsClosed C1 := hPc.add_left_of_isCompact (isCompact_Icc.image L.cont)
  have m1 : F α ∉ C1 := by
    rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨n, hn, rfl⟩, e1⟩
    rw [hF, L.fin] at e1
    have := L.same t ⟨ht.1, ht.2.trans_lt hvT⟩ q L.mem (1 - n) (by push_cast at e1 ⊢; linear_combination e1)
    exact hn (by show n = 1; omega)
  set C2 : Set ℂ := R '' (Ioo (-1 : ℝ) (1 / 2))ᶜ with hC2
  have c2 : IsClosed C2 := hRe.isClosedMap _ isOpen_Ioo.isClosed_compl
  have m2 : F α - 2 * π ∉ C2 := by
    rintro ⟨t, ht, e1⟩
    rw [z1] at e1; rw [hRl.inj e1] at ht; exact ht ⟨by norm_num, by norm_num⟩
  have hc : ContinuousWithinAt F {z | 0 ≤ z.im} α := s1 _ (by simp)
  have hev : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (α : ℂ), F z ∉ C1 ∧ F z - 2 * π ∉ C2 ∧ 0 < (F z).im ∧ ‖F z‖ < ‖F α‖ + 1 := by
    refine (hc.eventually (c1.isOpen_compl.mem_nhds m1)).and (((hc.sub continuousWithinAt_const).eventually (c2.isOpen_compl.mem_nhds m2)).and
      (((Complex.continuous_im.continuousAt.comp_continuousWithinAt hc).eventually (lt_mem_nhds ?_)).and (hc.norm.eventually (gt_mem_nhds (lt_add_one _)))))
    show 0 < (F α).im
    rw [hF]; exact him
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have near : ∀ z : ℂ, 0 ≤ z.im → ‖z - α‖ < η → F z ∉ C1 ∧ F z - 2 * π ∉ C2 ∧ 0 < (F z).im ∧ ‖F z‖ < ‖F α‖ + 1 := fun z h2 h3 => hball ⟨by rwa [mem_ball, dist_eq_norm], h2⟩
  -- the half disc goes off the line
  set U : Set ℂ := {z | 0 < z.im} ∩ ball (α : ℂ) η with hU
  have hUn : ∀ z ∈ U, F z - 2 * π ∉ range R := by
    rintro z ⟨h2, h3⟩ ⟨t, e1⟩
    obtain ⟨-, n2, -, -⟩ := near z (le_of_lt h2) (by rwa [mem_ball, dist_eq_norm] at h3)
    have ht : t ∈ Ioo (-1 : ℝ) (1 / 2) := by by_contra hn; exact n2 ⟨t, hn, e1⟩
    have h4 := um_mem h0 h1 ht
    obtain ⟨t', ht', e2⟩ := ht₀ _ ⟨h4.1.le, h4.2.le⟩
    have h5 : F z ∈ TT p r ((v : ℝ) / T p r) := ⟨t', ⟨ht'.1, ht'.2.trans htv⟩, 1, by
      rw [← e2, ← um_run hA h1 ht, Int.cast_one, mul_one]
      show F z = R t + 2 * π
      rw [e1]; ring⟩
    obtain ⟨u, hu, e3⟩ := tt_exp h h5
    have h6 : F z ∈ EE r v := by rw [ee_image hg]; exact ⟨z, h2, rfl⟩
    exact dom_off hg hu h6.2 e3
  have hUc : IsPreconnected ((fun z => F z - 2 * π) '' U) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image _ ((s2.continuousOn.mono fun z hz => hz.1).sub continuousOn_const)
  have hUm : ∃ z ∈ U, F z - 2 * π ∈ upSet R := by
    have k1 : ContinuousWithinAt (coverStep r.W v (T p r)) {z | 0 ≤ z.im} (r.W (T p r) : ℂ) :=
      (radialCoverInv_spec (RadSew.continuous_shiftW hg.cont v) (hg.gen v (T p r - v))).1 _ (by simp)
    have k2 : Tendsto (fun s : ℝ => (r.W (T p r) : ℂ) + s * Complex.I) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] (r.W (T p r) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun s : ℝ => (r.W (T p r) : ℂ) + s * Complex.I := by fun_prop
        have h2 := this.tendsto 0
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        show 0 ≤ ((r.W (T p r) : ℂ) + s * Complex.I).im
        simpa using le_of_lt hs
    have k3 := k1.tendsto.comp k2
    rw [hα] at k3
    obtain ⟨s, k4, k5⟩ := ((k3.eventually (ball_mem_nhds _ hη)).and self_mem_nhdsWithin).exists
    set w : ℂ := (r.W (T p r) : ℂ) + s * Complex.I with hw
    have hwH : 0 < w.im := by rw [hw]; simpa using k5
    refine ⟨coverStep r.W v (T p r) w, ⟨?_, k4⟩, ee_top h hW L hA h1 ?_⟩
    · exact (radialCoverInv_spec (RadSew.continuous_shiftW hg.cont v) (hg.gen v (T p r - v))).2.2.2.1 hwH
    · rw [hFd, ← coverInv_step hg hv.le hwH.le, ee_image hg]
      refine ⟨w - 2 * π, ?_, ?_⟩
      · show 0 < (w - 2 * π).im
        rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hwH
      · have := (radialCoverInv_spec hg.cont (hg.gen0 (T p r))).2.2.2.2.2.2 w (-1)
        push_cast at this
        rw [show w - 2 * π = w + 2 * π * -1 by ring, this]; ring
  have hUp : ∀ z ∈ U, F z - 2 * π ∈ upSet R := by
    obtain ⟨z₀, a1, a2⟩ := hUm
    have h2 := hUc.subset_left_of_subset_union o1 o2 d (by rintro _ ⟨z, hz, rfl⟩; rw [c]; exact hUn z hz) ⟨F z₀ - 2 * π, mem_image_of_mem (fun z => F z - 2 * π) a1, a2⟩
    exact fun z hz => h2 ⟨z, hz, rfl⟩
  -- the real points
  have hreal : ∀ b : ℝ, |b - α| < η → ∃ t ∈ Ioo (-1 : ℝ) (1 / 2), R t = F b - 2 * π := fun b hb => by
    have hb' : ‖(b : ℂ) - α‖ < η := by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hb
    obtain ⟨n1, n2, n3, -⟩ := near b (by simp) hb'
    have hcl : ∀ {V : Set ℂ}, V ⊆ {z | 0 < z.im} → (b : ℂ) ∈ closure V → F b ∈ closure (F '' V) := fun {V} hV hx =>
      ((s1 _ (show (0 : ℝ) ≤ (b : ℂ).im by simp)).mono fun z hz => show 0 ≤ z.im from le_of_lt (show 0 < z.im from hV hz)).mem_closure_image hx
    have hbH : (b : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by rw [Complex.closure_setOfPred_lt_im]; simp
    have hbU : (b : ℂ) ∈ closure U := by
      rw [hU, inter_comm]; exact isOpen_ball.inter_closure (show (b : ℂ) ∈ ball (α : ℂ) η ∩ closure {z : ℂ | 0 < z.im} from ⟨by rwa [mem_ball, dist_eq_norm], hbH⟩)
    -- on the path
    have h2 : F b ∈ TT p r ((v : ℝ) / T p r) := by
      by_contra hn
      have h3 : F b ∈ closure (EE r v) := by rw [ee_image hg]; exact hcl subset_rfl hbH
      have h4 := dom_cl hg (exp_D.2 n3) (fun u hu e1 => hn (tt_of h hu e1)) (ee_exp_cl hg h3)
      have h5 : F b ∈ EE r v := ⟨n3, h4⟩
      rw [ee_image hg] at h5
      obtain ⟨w, hw, e1⟩ := h5
      refine plate_ne (cov (v := v) hg).plate (z := (b : ℂ)) (w := w) (show (0 : ℝ) ≤ (b : ℂ).im by simp) hw (fun e2 => ?_) e1.symm
      have : 0 < w.im := hw
      rw [← e2] at this; simp at this
    obtain ⟨t, ht, n, e1⟩ := h2
    have hn : n = 1 := by
      by_contra hn
      exact n1 ⟨_, ⟨t, ht, rfl⟩, _, ⟨n, hn, rfl⟩, by rw [e1]; push_cast; rfl⟩
    have e2 : F b - 2 * π = gm p r t := by rw [e1, hn]; push_cast; ring
    have h6 : F b - 2 * π ∉ upSet R := by
      have := band_rwl h hW L hA h1 e (tr_cl h hW L (t := t) ⟨ht.1, ht.2.trans hvT.le⟩)
      rwa [cu_dn, ← e2] at this
    have h7 : F b - 2 * π ∉ downSet R := by
      refine not_down hA h1 ?_
      have h8 := (continuous_id.sub continuous_const : Continuous fun z : ℂ => z - 2 * π).continuousAt.continuousWithinAt.mem_closure_image (hcl (fun z hz => hz.1) hbU)
      refine closure_mono ?_ h8
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact hUp z hz
    have h8 : F b - 2 * π ∈ range R := by
      by_contra hn
      have : F b - 2 * π ∈ upSet R ∪ downSet R := by rw [c]; exact hn
      exact this.elim h6 h7
    obtain ⟨t', e3⟩ := h8
    exact ⟨t', by by_contra hn; exact n2 ⟨t', hn, e3⟩, e3⟩
  choose! τ hτ using hreal
  have hab : ∀ b ∈ Ioo (α - η) (α + η), |b - α| < η := fun b hb => abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
  -- the order
  have hmono : StrictMonoOn τ (Ioo (α - η) (α + η)) := by
    obtain ⟨M, hM⟩ := rwl_bdd hA h1
    have hY : ∀ w : ℂ, 0 ≤ w.im → 0 ≤ ((α : ℂ) + η * mu w).im := fun w hw => by
      have := (N72_7Fin.Abf.mu_mem hw).1
      simpa using mul_nonneg hη.le this
    have hYU : ∀ w ∈ QuantumZipper.H, (α : ℂ) + η * mu w ∈ U := fun w hw => by
      obtain ⟨g1, g2⟩ := mu_H hw
      refine ⟨?_, ?_⟩
      · show 0 < ((α : ℂ) + η * mu w).im
        have : 0 < (mu w).im := g1
        simpa using mul_pos hη this
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
        exact mul_lt_of_lt_one_right hη g2
    have hmd : DifferentiableOn ℂ mu QuantumZipper.H := fun w hw => (N72_7Fin.Abf.mu_deriv hw).differentiableAt.differentiableWithinAt
    have h2 := orient_up hRl (M := max M (‖F α‖ + 1)) (fun t => (hM t).trans_le (le_max_left _ _)) (Φ := fun w => F (α + η * mu w) - 2 * π)
      ((s2.comp ((differentiableOn_const _).add ((differentiableOn_const _).mul hmd)) fun w hw => (hYU w hw).1).sub (differentiableOn_const _))
      (fun w hw w' hw' e1 => by
        have e2 := s5 (hYU w hw).1 (hYU w' hw').1 (sub_left_injective e1)
        have e3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hη.ne') (add_left_cancel e2)
        rw [← (mu_sE (le_of_lt hw)).1, e3, (mu_sE (le_of_lt hw')).1])
      (fun w hw => hUp _ (hYU w hw))
      (fun w hw => by
        obtain ⟨-, -, -, n4⟩ := near _ (le_of_lt (hYU w hw).1) (by have := (hYU w hw).2; rwa [mem_ball, dist_eq_norm] at this)
        have h3 : (F (α + η * mu w) - 2 * π).im = (F (α + η * mu w)).im := by
          rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.sub_im, Complex.ofReal_im, sub_zero]
        show (F (α + η * mu w) - 2 * π).im < _
        rw [h3]; exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans_lt (n4.trans_le (le_max_right _ _)))
      (L := -(1 / 2)) (R := 1 / 2) (q := fun x => τ (α + η * (mu x).re)) (fun x hx => by
        obtain ⟨g1, g2⟩ := mu_re hx
        have g3 : |α + η * (mu x).re - α| < η := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos hη]; exact mul_lt_of_lt_one_right hη g2
        rw [(hτ _ g3).2]
        have g4 : ((α + η * (mu x).re : ℝ) : ℂ) = α + η * mu x := by rw [Complex.ofReal_add, Complex.ofReal_mul, ← g1]
        rw [g4]
        have g5 : ContinuousWithinAt (fun w : ℂ => F (α + η * mu w) - 2 * π) {z | 0 ≤ z.im} (x : ℂ) :=
          ((s1.comp (continuousOn_const.add (continuousOn_const.mul mu_cont)) hY).sub continuousOn_const) _ (by simp)
        exact g5.tendsto.mono_left (nhdsWithin_mono _ fun z hz => show 0 ≤ z.im from le_of_lt (show 0 < z.im from hz)))
    intro b hb b' hb' hbb
    have hs : ∀ b ∈ Ioo (α - η) (α + η), ∃ u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), b = α + η * (mu u).re := fun b hb => by
      obtain ⟨u, hu, e1⟩ := mu_surj (ζ := (b - α) / η) (by rw [abs_div, abs_of_pos hη, div_lt_one hη]; exact hab b hb)
      exact ⟨u, hu, by rw [e1, Complex.ofReal_re]; field_simp; ring⟩
    obtain ⟨u, hu, e1⟩ := hs b hb
    obtain ⟨u', hu', e1'⟩ := hs b' hb'
    have h3 : u < u' := by
      refine (mu_mono.lt_iff_lt hu hu').1 ?_
      rw [e1, e1'] at hbb
      exact lt_of_mul_lt_mul_left (by linarith) hη.le
    have := h2 hu hu' h3
    simp only at this
    rwa [← e1, ← e1'] at this
  have hτc : ContinuousOn τ (Ioo (α - η) (α + η)) := by
    rw [hRe.isEmbedding.continuousOn_iff]
    refine ContinuousOn.congr (f := fun b : ℝ => F b - 2 * π) ?_ fun b hb => (hτ b (hab b hb)).2
    exact (s1.comp Complex.continuous_ofReal.continuousOn fun b _ => by simp).sub continuousOn_const
  refine ⟨η, hη, fun b => um a (τ b), um_cont.comp_continuousOn hτc, fun b hb b' hb' hbb => um_anti h0 h1 (hmono hb hb' hbb), fun b hb => ?_, ?_, fun b hb => ?_⟩
  · have := um_mem h0 h1 (hτ b (hab b hb)).1
    exact ⟨by linarith [this.1], this.2⟩
  · have h2 := (hτ α (by rw [sub_self, abs_zero]; exact hη)).2
    rw [z1] at h2
    show um a (τ α) = a
    rw [hRl.inj h2]; unfold um; simp
  · obtain ⟨h2, h3⟩ := hτ b (hab b hb)
    rw [← um_run hA h1 h2]
    show F b = R (τ b) + 2 * π
    rw [h3]; ring

end IGBlueprint.Lib.N72_8Fin.Sst
