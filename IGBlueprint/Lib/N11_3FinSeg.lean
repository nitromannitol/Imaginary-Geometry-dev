import IGBlueprint.Lib.N11_3FinStp
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N31_6

/-! # Node 11.3: the pieces of one path

`seg F a b` is the path `F` from the time `a` to the time `b`, in either direction. The reversal, the join, the first
hit of a set and the rest after a piece of such pieces are again such pieces. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.N11_1FinFin

local notation "I" => unitInterval

/-- The path from the time `a` to the time `b`. -/
def seg (F : ℝ → Sph) (a b : ℝ) : Curve := Curve.ofFun fun x => F (a + (b - a) * x)

variable {F G : ℝ → Sph} {a b c s t : ℝ} {A : Set Sph}

theorem mid_mem (ha : a ∈ I) (hb : b ∈ I) {x : ℝ} (hx : x ∈ I) : a + (b - a) * x ∈ I :=
  ⟨by nlinarith [mul_nonneg ha.1 (sub_nonneg.2 hx.2), mul_nonneg hb.1 hx.1],
    by nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hx.2), mul_nonneg (sub_nonneg.2 hb.2) hx.1]⟩

theorem seg_cont (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) :
    ContinuousOn (fun x => F (a + (b - a) * x)) I :=
  hF.comp (by fun_prop) fun _ hx => mid_mem ha hb hx

theorem seg_ends (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) :
    (seg F a b).start = F a ∧ (seg F a b).finish = F b := by
  have h := ends_ofFun (seg_cont hF ha hb)
  simpa [seg] using h

theorem seg_all (F : ℝ → Sph) : seg F 0 1 = Curve.ofFun F := by simp [seg]

theorem seg_run (z : Curve) : z = seg z.run 0 1 := by rw [seg_all, N42_1Fin.ofFun_run]

theorem seg_upTo (F : ℝ → Sph) (s : ℝ) : seg F 0 s = upTo F s := by simp [seg, upTo]

theorem seg_seg (F : ℝ → Sph) (a b s t : ℝ) :
    seg (fun x => F (a + (b - a) * x)) s t = seg F (a + (b - a) * s) (a + (b - a) * t) := by
  refine N5_2.ofFun_congr fun x _ => ?_
  beta_reduce
  rw [show a + (b - a) * (s + (t - s) * x) = a + (b - a) * s + (a + (b - a) * t - (a + (b - a) * s)) * x by ring]

theorem seg_trace (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) : (seg F a b).trace = F '' uIcc a b := by
  rw [seg, N5_2.trace_ofFun (seg_cont hF ha hb)]
  have h : (fun x => a + (b - a) * x) '' I = uIcc a b := by
    rw [← segment_eq_uIcc, segment_eq_image']
    simp only [smul_eq_mul, mul_comm]
  rw [← h, image_image]

/-- A part of a path on the clock of its curve. -/
theorem part_seg {φ : ℝ → ℝ} (h1 : MonotoneOn φ I) (h2 : ContinuousOn φ I) (h3 : MapsTo φ I I)
    (h6 : ∀ s ∈ I, (Curve.ofFun G).run (φ s) = G s) (hs : s ∈ I) (ht : t ∈ I) :
    (Curve.ofFun G).part (φ s) (φ t) = seg G s t := by
  have hC := N1_2.continuousOn_run (Curve.ofFun G)
  have hm : ∀ x ∈ I, s + (t - s) * x ∈ I := fun x hx => mid_mem hs ht hx
  have hcφ : ContinuousOn (fun x => φ (s + (t - s) * x)) I := h2.comp (by fun_prop) hm
  by_cases e : φ t = φ s
  · refine N5_2.ofFun_congr fun x hx => ?_
    have h7 : φ (s + (t - s) * x) = φ s := by
      rcases le_total s t with h | h
      · refine le_antisymm (e ▸ h1 (hm x hx) ht (by nlinarith [hx.2])) (h1 hs (hm x hx) (by nlinarith [hx.1]))
      · refine le_antisymm (h1 (hm x hx) hs (by nlinarith [hx.1])) (e ▸ h1 ht (hm x hx) (by nlinarith [hx.2]))
    show (Curve.ofFun G).run (φ s + (φ t - φ s) * x) = G (s + (t - s) * x)
    rw [e, sub_self, zero_mul, add_zero, ← h6 _ (hm x hx), h7]
  · have hne : φ t - φ s ≠ 0 := sub_ne_zero.2 e
    set ψ : ℝ → ℝ := fun x => (φ (s + (t - s) * x) - φ s) / (φ t - φ s) with hψ
    have e1 : seg G s t = Curve.ofFun ((fun x => (Curve.ofFun G).run (φ s + (φ t - φ s) * x)) ∘ ψ) := by
      refine N5_2.ofFun_congr fun x hx => ?_
      show _ = (Curve.ofFun G).run (φ s + (φ t - φ s) * ((φ (s + (t - s) * x) - φ s) / (φ t - φ s)))
      rw [mul_div_cancel₀ _ hne, add_sub_cancel, h6 _ (hm x hx)]
    have p0 : ψ 0 = 0 := by simp [hψ]
    have p1 : ψ 1 = 1 := by
      show (φ (s + (t - s) * 1) - φ s) / (φ t - φ s) = 1
      rw [mul_one, add_sub_cancel, div_self hne]
    have pm : MonotoneOn ψ I := by
      intro x hx y hy hxy
      rcases le_total s t with h | h
      · have h8 : 0 ≤ φ t - φ s := sub_nonneg.2 (h1 hs ht h)
        exact div_le_div_of_nonneg_right (sub_le_sub_right (h1 (hm x hx) (hm y hy) (by nlinarith)) _) h8
      · have h8 : φ t - φ s ≤ 0 := sub_nonpos.2 (h1 ht hs h)
        exact div_le_div_of_nonpos_of_le h8 (sub_le_sub_right (h1 (hm y hy) (hm x hx) (by nlinarith)) _)
    rw [e1]
    refine (N5_2.ofFun_comp (seg_cont hC (h3 hs) (h3 ht)) (fun x hx => ?_) ((hcφ.sub continuousOn_const).div_const _)
      pm p0 p1).symm
    exact ⟨p0 ▸ pm ⟨le_rfl, zero_le_one⟩ hx hx.1, p1 ▸ pm hx ⟨zero_le_one, le_rfl⟩ hx.2⟩

theorem seg_rev (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) : (seg F a b).rev = seg F b a := by
  obtain ⟨φ, h1, h2, h3, h4, h4', -, h6⟩ := clock_exists (seg_cont hF ha hb)
  have h := part_seg h1 h2 h3 h6 (s := 1) (t := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rw [h4, h4', seg_seg] at h
  refine Eq.trans h ?_
  simp

/-- The first hit of a set on a piece. -/
theorem seg_through (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) (hA : IsClosed A) :
    ∃ x ∈ I, (∀ y ∈ I, y < x → F (a + (b - a) * y) ∉ A) ∧ (x < 1 → F (a + (b - a) * x) ∈ A) ∧
      (seg F a b).through A = seg F a (a + (b - a) * x) := by
  obtain ⟨x, hx, h1, h2, h3⟩ := through_spec (seg_cont hF ha hb) hA
  refine ⟨x, hx, h1, h2, h3.trans ?_⟩
  rw [← seg_upTo, seg_seg]
  simp

theorem seg_through_eq (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) (hA : IsClosed A) {x : ℝ} (hx : x ∈ I)
    (h1 : ∀ y ∈ I, y < x → F (a + (b - a) * y) ∉ A) (h2 : F (a + (b - a) * x) ∈ A) :
    (seg F a b).through A = seg F a (a + (b - a) * x) := by
  obtain ⟨x', hx', a1, a2, a3⟩ := seg_through hF ha hb hA
  rw [a3]
  rcases lt_trichotomy x' x with h | h | h
  · exact absurd (a2 (h.trans_le hx.2)) (h1 _ hx' h)
  · rw [h]
  · exact absurd h2 (a1 _ hx h)

theorem seg_after (hF : ContinuousOn F I) (ha : a ∈ I) (hb : b ∈ I) {x : ℝ} (hx : x ∈ I) :
    (seg F a b).after (seg F a (a + (b - a) * x)) = seg F (a + (b - a) * x) b := by
  have hG := seg_cont hF ha hb
  obtain ⟨φ, h1, h2, h3, h4, h4', -, h6⟩ := clock_exists hG
  have e1 := part_seg h1 h2 h3 h6 (s := 0) (t := x) ⟨le_rfl, zero_le_one⟩ hx
  have e2 := part_seg h1 h2 h3 h6 (s := x) (t := 1) hx ⟨zero_le_one, le_rfl⟩
  rw [h4, seg_seg, mul_zero, add_zero] at e1
  rw [h4', seg_seg, mul_one, add_sub_cancel] at e2
  rw [← e1, ← e2]
  have hp : ((seg F a b).part 0 (φ x)).Prefix (seg F a b) := ⟨φ x, h3 hx, rfl⟩
  show (seg F a b).after ((seg F a b).part 0 (φ x)) = (seg F a b).part (φ x) 1
  rw [N10_9Fin.after_eq hp, N10_9Fin.aft_eq]
  show (seg F a b).part (N1_1.Lc ((seg F a b).part 0 (φ x)) / N1_1.Lc (seg F a b)) 1 = _
  by_cases hL : N1_1.Lc (seg F a b) = 0
  · exact N5_2.ofFun_congr fun u _ => N10_9Fin.run_const hL _ _
  · rw [N1_1.Lc_part _ (h3 hx), mul_div_cancel_right₀ _ hL]

/-- **Two adjacent pieces.** -/
theorem seg_join (hF : ContinuousOn F I) (ha : a ∈ I) (hc : c ∈ I) {x : ℝ} (hx : x ∈ I) (hb : b = a + (c - a) * x) :
    (seg F a b).join (seg F b c) = seg F a c := by
  have hbI : b ∈ I := hb ▸ mid_mem ha hc hx
  have hAc := seg_cont hF ha hbI
  have hBc := seg_cont hF hbI hc
  have hCc := seg_cont hF ha hc
  obtain ⟨φ, f1, f2, f3, f4, f4', -, f6⟩ := clock_exists hAc
  obtain ⟨χ, g1, g2, g3, g4, g4', -, g6⟩ := clock_exists hBc
  have hab : (seg F a b).finish = (seg F b c).start := (seg_ends hF ha hbI).2.trans (seg_ends hF hbI hc).1.symm
  have h2x : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 2 * u ∈ I := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h2y : ∀ u ∈ Icc (1 / 2 : ℝ) 1, 2 * u - 1 ∈ I := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsplit : I = Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2) 1 := (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  -- the clock of the join
  set θ : ℝ → ℝ := fun u => if u ≤ 1 / 2 then φ (2 * u) / 2 else (1 + χ (2 * u - 1)) / 2 with hθ
  have t1 : ∀ u ∈ Icc (0 : ℝ) (1 / 2), θ u = φ (2 * u) / 2 := fun u hu => ite_eq_left hu.2
  have t2 : ∀ u ∈ Icc (1 / 2 : ℝ) 1, θ u = (1 + χ (2 * u - 1)) / 2 := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [t1 u ⟨by linarith [hu.1], h.symm.le⟩, ← h]; norm_num [f4', g4]
    · exact ite_eq_right (not_le.2 h)
  -- the clock of the path
  set ψ : ℝ → ℝ := fun u => if u ≤ 1 / 2 then x * (2 * u) else x + (1 - x) * (2 * u - 1) with hψ
  have s1 : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ψ u = x * (2 * u) := fun u hu => ite_eq_left hu.2
  have s2 : ∀ u ∈ Icc (1 / 2 : ℝ) 1, ψ u = x + (1 - x) * (2 * u - 1) := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [s1 u ⟨by linarith [hu.1], h.symm.le⟩, ← h]; norm_num
    · exact ite_eq_right (not_le.2 h)
  have mono : ∀ {f g h : ℝ → ℝ}, (∀ u ∈ Icc (0 : ℝ) (1 / 2), f u = g u) → (∀ u ∈ Icc (1 / 2 : ℝ) 1, f u = h u) →
      MonotoneOn g (Icc 0 (1 / 2)) → MonotoneOn h (Icc (1 / 2) 1) → MonotoneOn f I := by
    intro f g h e1 e2 m1 m2
    rw [hsplit]
    exact (m1.congr fun u hu => (e1 u hu).symm).union_right (m2.congr fun u hu => (e2 u hu).symm)
      (isGreatest_Icc (by norm_num)) (isLeast_Icc (by norm_num))
  have cont : ∀ {f g h : ℝ → ℝ}, (∀ u ∈ Icc (0 : ℝ) (1 / 2), f u = g u) → (∀ u ∈ Icc (1 / 2 : ℝ) 1, f u = h u) →
      ContinuousOn g (Icc 0 (1 / 2)) → ContinuousOn h (Icc (1 / 2) 1) → ContinuousOn f I := by
    intro f g h e1 e2 m1 m2
    rw [hsplit]
    exact (m1.congr e1).union_of_isClosed (m2.congr e2) isClosed_Icc isClosed_Icc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have θ0 : θ 0 = 0 := by rw [t1 0 h0]; simp [f4]
  have θ1 : θ 1 = 1 := by rw [t2 1 h1]; norm_num [g4']
  have ψ0 : ψ 0 = 0 := by rw [s1 0 h0]; simp
  have ψ1 : ψ 1 = 1 := by rw [s2 1 h1]; ring
  have θm : MonotoneOn θ I := mono t1 t2
    (fun u hu v hv h => by
      have := f1 (h2x u hu) (h2x v hv) (by linarith)
      linarith)
    (fun u hu v hv h => by
      have := g1 (h2y u hu) (h2y v hv) (by linarith)
      linarith)
  have θc : ContinuousOn θ I := cont t1 t2 ((f2.comp (by fun_prop) h2x).div_const _)
    ((continuousOn_const.add (g2.comp (by fun_prop) h2y)).div_const _)
  have ψm : MonotoneOn ψ I := mono s1 s2
    (fun u hu v hv h => by nlinarith [mul_nonneg hx.1 (sub_nonneg.2 h)])
    (fun u hu v hv h => by nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 h)])
  have ψc : ContinuousOn ψ I := cont s1 s2 (by fun_prop) (by fun_prop)
  have into : ∀ {f : ℝ → ℝ}, MonotoneOn f I → f 0 = 0 → f 1 = 1 → ∀ u ∈ I, f u ∈ I := fun m p0 p1 u hu =>
    ⟨p0 ▸ m ⟨le_rfl, zero_le_one⟩ hu hu.1, p1 ▸ m hu ⟨zero_le_one, le_rfl⟩ hu.2⟩
  have hJ : ContinuousOn (N1_1J.joinF (seg F a b) (seg F b c)) I := (N1_1J.continuous_joinF hab).continuousOn
  have eL : (seg F a b).join (seg F b c) = Curve.ofFun (N1_1J.joinF (seg F a b) (seg F b c) ∘ θ) :=
    (N5_2.ofFun_comp hJ (into θm θ0 θ1) θc θm θ0 θ1).symm
  have eR : seg F a c = Curve.ofFun ((fun x => F (a + (c - a) * x)) ∘ ψ) :=
    (N5_2.ofFun_comp hCc (into ψm ψ0 ψ1) ψc ψm ψ0 ψ1).symm
  rw [eL, eR]
  refine N5_2.ofFun_congr fun u hu => ?_
  rw [Function.comp_apply, Function.comp_apply]
  rw [hsplit] at hu
  rcases hu with hu | hu
  · have h4 := (f3 (h2x u hu)).2
    rw [t1 u hu, s1 u hu, N1_1J.joinF, ite_eq_left (by linarith), mul_div_cancel₀ _ (two_ne_zero)]
    refine (f6 _ (h2x u hu)).trans ?_
    rw [hb]; congr 1; ring
  · have h4 := (g3 (h2y u hu)).1
    have h5 : N1_1J.joinF (seg F a b) (seg F b c) ((1 + χ (2 * u - 1)) / 2) = (seg F b c).run (χ (2 * u - 1)) := by
      rw [N1_1J.joinF, mul_div_cancel₀ _ (two_ne_zero)]
      split_ifs with h
      · have h6 : χ (2 * u - 1) = 0 := by linarith
        rw [h6, add_zero]; exact hab
      · rw [add_sub_cancel_left]
    rw [t2 u hu, s2 u hu, h5]
    refine (g6 _ (h2y u hu)).trans ?_
    rw [hb]; congr 1; ring

end IGBlueprint.Lib.N11_3Fin
