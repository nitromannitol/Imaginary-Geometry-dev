import IGBlueprint.Lib.N69_3FinJla
import IGBlueprint.Lib.N69_3FinJnu
import IGBlueprint.Lib.N62_6FinQCCop
import IGBlueprint.Lib.N37_4FinLawInhC

/-!
# Node 69.3, `JunctStep`: ends of curves

**`tail_join`**: the end of a joined curve. **`tail_img`**, **`head_img`**: the ends of an image. **`mono_line`**: a monotone real curve is a line piece.
**`through_ends`**: a joint is through when it is through for two curves with the same ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (exists_clocked ofFun_reparam Clk)
open IGBlueprint.Lib.N62_6Fin (throughJoint)
open IGBlueprint.Lib.N62_6Fin.QC (image_clock sub_clock)

variable {A B A' B' c X : Curve} {Φ : SphereMap}

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

/-- **The end of a joined curve.** -/
theorem tail_join (h : A.finish = B.start) (hB : B.start ≠ B.finish) : ∃ t ∈ Ico (0:ℝ) 1, (A.join B).part t 1 = B := by
  let F : ℝ → Sph := fun t => if t ≤ 1/2 then A.run (2*t) else B.run (2*t-1)
  have hF : Continuous F := by
    refine Continuous.if_le ((run_cont A).comp (by fun_prop)) ((run_cont B).comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_
    have h1 : 2 * t = 1 := by rw [show t = 1/2 from ht]; norm_num
    show A.run (2*t) = B.run (2*t-1)
    rw [h1, sub_self]; exact h
  obtain ⟨φ, hφ⟩ := exists_clocked hF.continuousOn
  have hsub : Icc (1/2:ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hFB : ∀ s ∈ Icc (0:ℝ) 1, F (1/2 + (1 - 1/2) * s) = B.run s := fun s hs => by
    show (if 1/2 + (1 - 1/2) * s ≤ 1/2 then _ else _) = _
    split_ifs with h1
    · have h2 : s = 0 := le_antisymm (by linarith) hs.1
      subst h2
      rw [show (2:ℝ) * (1/2 + (1 - 1/2) * 0) = 1 by norm_num]; exact h
    · congr 1; ring
  have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := N47_2Fin.part_of (d := A.join B) (G := F) (σ := φ) (a := 1/2) (b := 1) (by norm_num) (hφ.toClk.cont.mono hsub) (hφ.mono.mono hsub)
    fun t ht => hφ.run t (hsub ht)
  rw [hφ.toClk.one] at h1
  refine ⟨φ (1/2), ⟨(hφ.maps hm).1, lt_of_le_of_ne (hφ.maps hm).2 fun e => hB ?_⟩, ?_⟩
  · have h2 := hφ.run (1/2) hm
    have h3 := hφ.run 1 ⟨zero_le_one, le_rfl⟩
    rw [e] at h2; rw [hφ.toClk.one] at h3
    have h4 := hFB 0 ⟨le_rfl, zero_le_one⟩
    have h5 := hFB 1 ⟨zero_le_one, le_rfl⟩
    rw [show (1/2 + (1 - 1/2) * 0 : ℝ) = 1/2 by norm_num] at h4
    rw [show (1/2 + (1 - 1/2) * 1 : ℝ) = 1 by norm_num] at h5
    exact h4.symm.trans (h2.symm.trans (h3.trans h5))
  · rw [h1]
    refine (N1_2.ofFun_congr fun s hs => hFB s hs).trans ?_
    exact N1_2.ofFun_run (N4_3Rep.hasRep B)

/-- **The end of an image.** -/
theorem tail_img (hΦ : ContinuousOn Φ c.trace) (hf : ∀ u ∈ Ico (0:ℝ) 1, ∃ r ∈ Icc u 1, Φ (c.run r) ≠ Φ (c.run 1)) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ t' ∈ Ico (0:ℝ) 1, (c.part t 1).map Φ = (c.map Φ).part t' 1 := by
  obtain ⟨φ, hφ, hr⟩ := image_clock hΦ
  have hs : Icc t 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ht.1 le_rfl
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have h1 := N47_2Fin.part_of (d := c.map Φ) (G := fun u => Φ (c.run u)) (σ := φ) ht.2.le (hφ.cont.mono hs) (hφ.mono.mono hs) fun u hu => hr u (hs hu)
  rw [hφ.one] at h1
  refine ⟨φ t, ⟨(hφ.maps ht').1, lt_of_le_of_ne (hφ.maps ht').2 fun e => ?_⟩, ?_⟩
  · obtain ⟨r, h2, h3⟩ := hf t ht
    have h4 : φ r = 1 := le_antisymm (hφ.maps (hs h2)).2 (e ▸ hφ.mono ht' (hs h2) h2.1)
    refine h3 ?_
    rw [← hr r (hs h2), h4, ← hr 1 ⟨zero_le_one, le_rfl⟩, hφ.one]
  · rw [N60_4Fin.part_map ht.1 ht.2.le le_rfl hΦ, h1]

/-- **The beginning of an image.** -/
theorem head_img (hΦ : ContinuousOn Φ c.trace) (hf : ∀ u ∈ Ioc (0:ℝ) 1, ∃ r ∈ Icc 0 u, Φ (c.run r) ≠ Φ (c.run 0)) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ∃ t' ∈ Ioc (0:ℝ) 1, (c.part 0 t).map Φ = (c.map Φ).part 0 t' := by
  obtain ⟨φ, hφ, hr⟩ := image_clock hΦ
  have hs : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have h1 := N47_2Fin.part_of (d := c.map Φ) (G := fun u => Φ (c.run u)) (σ := φ) ht.1.le (hφ.cont.mono hs) (hφ.mono.mono hs) fun u hu => hr u (hs hu)
  rw [hφ.zero] at h1
  refine ⟨φ t, ⟨lt_of_le_of_ne (hφ.maps ht').1 fun e => ?_, (hφ.maps ht').2⟩, ?_⟩
  · obtain ⟨r, h2, h3⟩ := hf t ht
    have h4 : φ r = 0 := le_antisymm (e ▸ hφ.mono (hs h2) ht' h2.2) (hφ.maps (hs h2)).1
    refine h3 ?_
    rw [← hr r (hs h2), h4, ← hr 0 ⟨le_rfl, zero_le_one⟩, hφ.zero]
  · rw [N60_4Fin.part_map le_rfl ht.1.le ht.2 hΦ, h1]

/-- **A monotone real curve is a line piece.** -/
theorem mono_line {ξ : ℝ → ℝ} {s : Side} (hξ : ContinuousOn ξ (Icc 0 1)) (hm : MonotoneOn (fun u => s.sign * ξ u) (Icc 0 1)) (hne : ξ 0 ≠ ξ 1) :
    Curve.ofFun (fun u => realPt (ξ u)) = linePiece (ξ 0) (ξ 1) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd : ξ 1 - ξ 0 ≠ 0 := sub_ne_zero.2 hne.symm
  have hs2 := sg_sq s
  have hd' : 0 < s.sign * (ξ 1 - ξ 0) := by
    refine lt_of_le_of_ne (by have := hm h0 h1 zero_le_one; simp only at this; linarith) fun e => hd ?_
    have := congrArg (fun x => s.sign * x) e
    simp only [← mul_assoc, hs2, one_mul, mul_zero] at this
    exact this.symm
  have key : ∀ u, (ξ u - ξ 0) / (ξ 1 - ξ 0) = (s.sign * ξ u - s.sign * ξ 0) / (s.sign * (ξ 1 - ξ 0)) := fun u => by
    rw [← mul_sub, mul_div_mul_left _ _ (fun e => by rw [e, zero_mul] at hs2; exact zero_ne_one hs2)]
  refine ofFun_reparam (φ := fun u => (ξ u - ξ 0) / (ξ 1 - ξ 0)) (by
    refine (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => ξ 0 + t * (ξ 1 - ξ 0)))).continuousOn) ⟨?_, ?_, ?_⟩ fun u _ => ?_
  · intro u hu v hv h
    simp only [key]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hm hu hv h) _) hd'.le
  · intro u hu
    simp only [key]
    refine ⟨div_nonneg (sub_nonneg.2 (hm h0 hu hu.1)) hd'.le, (div_le_one hd').2 ?_⟩
    have := hm hu h1 hu.2
    simp only at this; linarith
  · intro y hy
    have h2 : ContinuousOn (fun u => (ξ u - ξ 0) / (ξ 1 - ξ 0)) (Icc 0 1) := (hξ.sub continuousOn_const).div_const _
    have h3 := intermediate_value_Icc zero_le_one h2
    simp only [sub_self, zero_div, div_self hd] at h3
    exact h3 hy
  · show realPt (ξ 0 + (ξ u - ξ 0) / (ξ 1 - ξ 0) * (ξ 1 - ξ 0)) = _
    rw [div_mul_cancel₀ _ hd, add_sub_cancel]

/-- The end of an end. -/
theorem tail_tail {t v : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1) : ∃ r ∈ Ico (0:ℝ) 1, (0 < v → 0 < r) ∧ (c.part t 1).part v 1 = c.part r 1 := by
  obtain ⟨κ, k0, k1, k2, -, -, k3⟩ := sub_clock c t 1
  obtain ⟨u, hu, rfl⟩ := k2 (show v ∈ unitInterval from ⟨hv.1, hv.2.le⟩)
  have u1 : u < 1 := hu.2.lt_of_ne fun h => by rw [h, k1] at hv; exact lt_irrefl _ hv.2
  have p1 := k3 u 1 hu.1 hu.2 le_rfl
  rw [k1, show t + (1 - t) * 1 = 1 by ring] at p1
  refine ⟨t + (1 - t) * u, ⟨?_, ?_⟩, fun h => ?_, p1⟩
  · have := mul_nonneg (sub_nonneg.2 ht.2.le) hu.1; linarith [ht.1]
  · nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 u1)]
  · have u0 : 0 < u := hu.1.lt_of_ne fun h1 => by rw [← h1, k0] at h; exact lt_irrefl _ h
    have := mul_pos (sub_pos.2 ht.2) u0; linarith [ht.1]

/-- **A joint which is through for two curves with the same ends.** -/
theorem through_ends {P R W D W' Y : Curve} (h : throughJoint P R Y) (hW : W.finish = W'.start) {t v p q : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (e1 : W.part t 1 = P)
    (hv : v ∈ Ioc (0:ℝ) 1) (e2 : D.part 0 v = R) (hp : p ∈ Ioc (0:ℝ) 1) (hq : q ∈ Ioc (0:ℝ) 1) (e3 : W'.part 0 p = D.part 0 q) : throughJoint W W' Y := by
  obtain ⟨h0, r, hr, x, hx, h1⟩ := h
  subst e1 e2
  obtain ⟨r', hr', h2, h3⟩ := tail_tail (c := W) ht ⟨hr.1.le, hr.2⟩
  have hx' : v * x ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hv.1 hx.1, by nlinarith [hv.2, hx.2, hv.1]⟩
  rw [h3, N1_1.part_part D ⟨hv.1.le, hv.2⟩ ⟨hx.1.le, hx.2.le⟩] at h1
  set m := min (v * x) q / 2 with hm
  have m0 : 0 < min (v * x) q := lt_min hx'.1 hq.1
  have m1 : m < v * x := (half_lt_self m0).trans_le (min_le_left _ _)
  have m2 : m < q := (half_lt_self m0).trans_le (min_le_right _ _)
  have m3 : 0 < m := half_pos m0
  have hd : m / q ∈ Ioo (0:ℝ) 1 := ⟨div_pos m3 hq.1, (div_lt_one hq.1).2 m2⟩
  have e4 : W'.part 0 (p * (m / q)) = D.part 0 m := by
    rw [← N1_1.part_part W' ⟨hp.1.le, hp.2⟩ ⟨hd.1.le, hd.2.le⟩, e3, N1_1.part_part D ⟨hq.1.le, hq.2⟩ ⟨hd.1.le, hd.2.le⟩, mul_div_cancel₀ _ hq.1.ne']
  refine ⟨hW, r', ⟨h2 hr.1, hr'.2⟩, p * (m / q), ⟨mul_pos hp.1 hd.1, by nlinarith [hp.1, hp.2, hd.1, hd.2]⟩, ?_⟩
  rw [e4]
  have h4 : ((W.part r' 1).join (D.part 0 m)).Prefix ((W.part r' 1).join (D.part 0 (v * x))) := by
    refine N37_4Fin.join_prefix ?_ (StrongMarkov.prefix_part ⟨m3.le, m1.le.trans hx'.2⟩ ⟨hx'.1.le, hx'.2⟩ m1.le)
    rw [N59_2Fin.finish_part, hW]
    have a1 : (W'.part 0 p).start = (D.part 0 q).start := by rw [e3]
    have a2 : ∀ (c : Curve) (x : ℝ), (c.part 0 x).start = c.start := fun c x => N31_6.start_part c 0 x
    rw [a2] at a1 ⊢
    rw [a1, a2]
  obtain ⟨y, hy, e⟩ := h4
  exact N63_1Fin.subarc_trans ⟨0, ⟨le_rfl, zero_le_one⟩, y, hy, e⟩ h1

end IGBlueprint.Lib.N69_3Fin
