import IGBlueprint.Lib.N27_2Turn

/-! The branch comparison for every realizing chart, with no regularity assumption
on either arm beyond the local arcs in the statement. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace IGBlueprint.Lib.N27_2

lemma mem_sector {r z : ℝ} (hz : |z| < r) : (z : ℂ) ∈ closure (halfDisk r) := by
  rw [halfDisk, inter_comm]
  refine isOpen_ball.inter_closure ⟨mem_ball_zero_iff.mpr (by simpa using hz), ?_⟩
  change (z : ℂ) ∈ closure {w : ℂ | 0 < w.im}
  rw [Complex.closure_setOfPred_lt_im]
  change 0 ≤ (z : ℂ).im
  simp

lemma on_right {s : ℝ} {P : ℝ → Prop} (h : ∀ᶠ u in 𝓝[>] s, P u) :
    ∀ᶠ u in 𝓝[>] s, ∀ i ∈ Ioc s u, P i := by
  obtain ⟨d,hd,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT (show s < d from hd)] with u hu
  exact fun _ hi => hs ⟨hi.1, hi.2.trans_lt hu.2⟩

lemma on_left {t : ℝ} {P : ℝ → Prop} (h : ∀ᶠ v in 𝓝[<] t, P v) :
    ∀ᶠ v in 𝓝[<] t, ∀ j ∈ Ico v t, P j := by
  obtain ⟨d,hd,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT (show d < t from hd)] with v hv
  exact fun _ hj => hs ⟨hv.1.trans_le hj.1, hj.2⟩

theorem difference {e : Side} {a b : Passage} {s t : ℝ}
    (hp : a.pairedAt b s t) {F : Flattening} (hf : F.straight a s)
    (hb : ∀ᶠ u in 𝓝[<] t, 0 < F.height e b u) {m n : ℤ}
    (hl : F.branches e a b s t m n)
    {r : ℝ} {f : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {x y : ℝ → ℝ}
    (hr : 0 < r) (hc : ContinuousOn f (closure (halfDisk r)))
    (hi : InjOn f (closure (halfDisk r))) (h : PairLift (closure (halfDisk r)) f L)
    (ha0 : f 0 = a.pos s) (hb0 : f 0 = b.pos t)
    (tx : Tendsto x (𝓝[>] s) (𝓝 0)) (ty : Tendsto y (𝓝[<] t) (𝓝 0))
    (hx : ∀ᶠ u in 𝓝[>] s, x u ∈ e.opp.ray ∧ f (x u) = a.pos u)
    (hy : ∀ᶠ v in 𝓝[<] t, y v ∈ e.ray ∧ f (y v) = b.pos v) :
    ∀ᶠ u in 𝓝[>] s, ∀ᶠ v in 𝓝[<] t,
      b.arg v t - L (y v) 0 - (a.arg s u - L 0 (x u)) = ((n-m : ℤ) : ℝ)*fullTurn := by
  obtain ⟨⟨d,hd,-,ca,-⟩,⟨c,hc',-,cb,-⟩,he⟩ := hp
  obtain ⟨hF,ha,N,hN,hm,hre⟩ := hf
  let K := closure (halfDisk r)
  have hK : IsCompact K := (isBounded_ball.subset
    (show halfDisk r ⊆ ball 0 r from inter_subset_right)).isCompact_closure
  have h0 : (0 : ℂ) ∈ K := by simpa using mem_sector (z := 0) (by simpa using hr)
  have hn := mem_of_mem_nhds hN
  have hxs : ∀ᶠ u in 𝓝[>] s, (x u : ℂ) ∈ K ∧ f (x u) = a.pos u ∧
      (F.F (a.pos u)).im = 0 ∧ e.sign * x u < 0 ∧ 0 < (F.F (a.pos u)).re := by
    filter_upwards [hx, tx (ball_mem_nhds (0 : ℝ) hr), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hN] with u hu hut hsu huN
    refine ⟨mem_sector (by simpa [Real.dist_eq] using mem_ball.mp hut), hu.2, hre u huN, ?_, ?_⟩
    · have ht : 0 < e.opp.sign * x u := hu.1
      cases e <;> simp [Side.opp, Side.sign] at ht ⊢ <;> exact ht
    · simpa [ha] using hm hn huN hsu
  have hys : ∀ᶠ v in 𝓝[<] t, (y v : ℂ) ∈ K ∧ f (y v) = b.pos v ∧
      0 < e.sign * y v ∧ (F.F (b.pos v)).im ≠ 0 := by
    filter_upwards [hy, ty (ball_mem_nhds (0 : ℝ) hr), hb] with v hv hvt hvh
    refine ⟨mem_sector (by simpa [Real.dist_eq] using mem_ball.mp hvt),hv.2,hv.1,?_⟩
    intro he0
    simp [Flattening.height,he0] at hvh
  let X := fun u => if u = s then 0 else x u
  let Y := fun v => if v = t then 0 else y v
  filter_upwards [on_right hxs, hl.1, Ioo_mem_nhdsGT (lt_add_of_pos_right s hd)] with u hu hua hus
  filter_upwards [on_left hys, hl.2, Ioo_mem_nhdsLT (sub_lt_self t hc')] with v hv hvb hvt
  have ca' := ca.mono (Icc_subset_Icc (sub_le_self s hd.le) hus.2.le)
  have cb' := cb.mono (Icc_subset_Icc hvt.1.le (le_add_of_nonneg_right hc'.le))
  have hcmp := compare hK hc h hi hF e a b hus.1 hvt.2 ca' cb' X Y
    (by
      intro i hi'
      rcases hi'.1.eq_or_lt with he'|hlt
      · subst i
        simp [X, ha0, ha, h0]
      · obtain ⟨hk,heq,him,hs⟩ := hu i ⟨hlt,hi'.2⟩
        simp only [X, if_neg hlt.ne']
        exact ⟨hk,heq,him,fun _ => hs⟩)
    (by
      intro j hj
      rcases hj.2.eq_or_lt with he'|hlt
      · subst j
        simp [Y,hb0,h0]
      · obtain ⟨hk,heq,hs⟩ := hv j ⟨hj.1,hlt⟩
        simp only [Y, if_neg hlt.ne]
        exact ⟨hk,heq,fun _ => hs⟩)
    (by simp [X]) (by simp [Y]) ha (he ▸ ha)
  simp only [Y, X, if_neg hvt.2.ne, if_neg hus.1.ne'] at hcmp
  unfold Flattening.angle at hua hvb
  rw [Int.cast_sub]
  linear_combination hvb - hua - hcmp

end IGBlueprint.Lib.N27_2
