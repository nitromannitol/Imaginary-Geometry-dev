import IGBlueprint.Lib.S6bCut

/-! # A simple arc from 0 is the prefix of a canonical ray: group A

`nearId`: an injective step of the disk with small capacity which opens only points near one point of the circle is
near the identity on the closed disk. `tipLimit`: in the chart of a shorter arc the rest of the arc starts at the tip.
`transitions`: the chart of a longer arc, read in the chart of a shorter one, is continuous up to the circle. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.ArcRay
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (Hull capOf ext Trans DiskStep Fam F J kr mem_punc)

/-! ## Piece 8 -/

/-- Away from the opened points the step moves by at most `2 ε`. -/
theorem nearId_far {P : ℂ → ℂ} {d ε : ℝ} {x₀ : ℂ} (s : DiskStep P d) (hx₀ : ‖x₀‖ = 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 100) (hd : d ≤ ε ^ 2) (hs : ∀ z : ℂ, ‖z‖ = 1 → ‖P z‖ < 1 → ‖z - x₀‖ < ε)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hzx : 4 * ε ≤ ‖z - x₀‖) : ‖P z - z‖ ≤ 2 * ε := by
  obtain ⟨q, hq, hk⟩ := s.kernel hx₀ hε hs hz (r₀ := 4 * ε) (by positivity) hzx le_rfl
  have hd0 := s.nonneg
  have h1 : 16 * ε / (4 * ε) ^ 2 * d ≤ ε := by
    have h : 16 * ε / (4 * ε) ^ 2 * d = d / ε := by field_simp <;> ring
    rw [h, div_le_iff₀ hε]; nlinarith
  have h2 : ‖(d : ℂ) * kr x₀ z‖ ≤ ε / 2 := by
    unfold kr
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hd0]
    have a : ‖x₀ + z‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    have b : 4 * ε ≤ ‖x₀ - z‖ := by rwa [norm_sub_rev]
    calc d * (‖x₀ + z‖ / ‖x₀ - z‖) ≤ ε ^ 2 * (2 / (4 * ε)) := by gcongr
      _ = ε / 2 := by field_simp <;> ring
  have h3 : ‖q‖ ≤ 3 / 2 * ε := by
    have h := norm_add_le (q - d * kr x₀ z) (d * kr x₀ z)
    rw [sub_add_cancel] at h; linarith
  have h4 : ‖Complex.exp (-q) - 1‖ ≤ 2 * ε := by
    have h5 := Complex.norm_exp_sub_one_sub_id_le (x := -q) (by rw [norm_neg]; linarith)
    have h6 := norm_add_le (Complex.exp (-q) - 1 - -q) (-q)
    rw [sub_add_cancel, norm_neg] at h6
    rw [norm_neg] at h5
    have h7 : ‖q‖ ^ 2 ≤ (3 / 2 * ε) ^ 2 := by gcongr
    nlinarith [mul_nonneg hε.le (sub_nonneg.2 hε1)]
  have h5 : P z - z = z * (Complex.exp (-q) - 1) := by rw [hq]; ring
  rw [h5, norm_mul]
  calc ‖z‖ * ‖Complex.exp (-q) - 1‖ ≤ 1 * (2 * ε) := by gcongr
    _ = 2 * ε := one_mul _

/-- On a segment towards `-x₀` the distance to `x₀` does not fall. -/
theorem dist_seg {x₀ w : ℂ} (hx₀ : ‖x₀‖ = 1) (hw : ‖w‖ < 1) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ‖w - x₀‖ ≤ ‖((1 - a : ℝ) : ℂ) * w - (a : ℂ) * x₀ - x₀‖ := by
  have e1 : x₀.re ^ 2 + x₀.im ^ 2 = 1 := by
    have h := Complex.sq_norm x₀
    rw [hx₀, Complex.normSq_apply] at h; nlinarith
  have e2 : w.re ^ 2 + w.im ^ 2 < 1 := by
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply] at h; nlinarith [norm_nonneg w]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  have hC : 0 ≤ 1 + (w.re * x₀.re + w.im * x₀.im) := by
    nlinarith [sq_nonneg (w.re + x₀.re), sq_nonneg (w.im + x₀.im)]
  have h2 : 0 ≤ a * ((2 - a) * (1 - (w.re ^ 2 + w.im ^ 2)) + 2 * (a * (1 + (w.re * x₀.re + w.im * x₀.im)))) := by
    have h3 : 0 ≤ (2 - a) * (1 - (w.re ^ 2 + w.im ^ 2)) := mul_nonneg (by linarith) (by linarith)
    have h4 := mul_nonneg h0 hC
    exact mul_nonneg h0 (by linarith)
  rw [← sub_nonneg]
  refine h2.trans (le_of_eq ?_)
  linear_combination (-(2 * a + a ^ 2)) * e1

/-- The disk without a small ball about a point of the circle is connected. -/
theorem preconn_cut {x₀ : ℂ} (hx₀ : ‖x₀‖ = 1) {r : ℝ} (hr : r ≤ 1 / 2) :
    IsPreconnected (ball (0 : ℂ) 1 \ closedBall x₀ r) := by
  let N : Set ℂ := ball 0 1 ∩ ball (-x₀) (3 / 2)
  have hN : N ⊆ ball (0 : ℂ) 1 \ closedBall x₀ r := by
    rintro v ⟨h1, h2⟩
    refine ⟨h1, fun h3 => ?_⟩
    have a : ‖v - -x₀‖ < 3 / 2 := mem_ball_iff_norm.1 h2
    have b : ‖v - x₀‖ ≤ r := mem_closedBall_iff_norm.1 h3
    have c := norm_sub_le (v - -x₀) (v - x₀)
    have e : v - -x₀ - (v - x₀) = (2 : ℂ) * x₀ := by ring
    have e2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [e, norm_mul, hx₀, e2] at c; linarith
  have h0 : (0 : ℂ) ∈ N := ⟨mem_ball_self one_pos, by
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add, zero_add, hx₀]; norm_num⟩
  refine isPreconnected_of_forall 0 fun w hw => ?_
  have hw1 : ‖w‖ < 1 := by simpa using hw.1
  have hw2 : r < ‖w - x₀‖ := by
    have h := hw.2
    rwa [mem_closedBall_iff_norm, not_le] at h
  let g : ℝ → ℂ := fun a => ((1 - a : ℝ) : ℂ) * w - (a : ℂ) * x₀
  have hg : Continuous g := by fun_prop
  have hgb : ∀ a ∈ Icc (0 : ℝ) (1 / 2), g a ∈ ball (0 : ℂ) 1 \ closedBall x₀ r := by
    intro a ha
    have ha1 : a ≤ 1 := ha.2.trans (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h := norm_sub_le (((1 - a : ℝ) : ℂ) * w) ((a : ℂ) * x₀)
      rw [norm_mul, norm_mul, hx₀, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.1,
        Real.norm_of_nonneg (sub_nonneg.2 ha1)] at h
      have h2 : (1 - a) * ‖w‖ < (1 - a) * 1 := mul_lt_mul_of_pos_left hw1 (by linarith [ha.2])
      show ‖((1 - a : ℝ) : ℂ) * w - (a : ℂ) * x₀‖ < 1
      linarith
    · rw [mem_closedBall_iff_norm, not_le]
      exact hw2.trans_le (dist_seg hx₀ hw1 ha.1 ha1)
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  refine ⟨g '' Icc 0 (1 / 2) ∪ N, union_subset (image_subset_iff.2 hgb) hN, Or.inr h0,
    Or.inl ⟨0, ⟨le_rfl, by norm_num⟩, by simp [g]⟩, ?_⟩
  refine IsPreconnected.union (g (1 / 2)) (mem_image_of_mem _ hh) ⟨(hgb _ hh).1, ?_⟩
    (isPreconnected_Icc.image _ hg.continuousOn) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  rw [mem_ball_iff_norm]
  have e : g (1 / 2) - -x₀ = ((1 / 2 : ℝ) : ℂ) * (w + x₀) := by
    simp only [g]; push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h := norm_add_le w x₀
  rw [hx₀] at h; linarith

/-- **Piece 8.** -/
theorem nearId : NearId := by
  intro P d ε x₀ s hinj hx₀ hε hε1 hd hs
  have far : ∀ z : ℂ, ‖z‖ ≤ 1 → 4 * ε ≤ ‖z - x₀‖ → ‖P z - z‖ ≤ 2 * ε :=
    fun z hz h => nearId_far s hx₀ hε hε1 hd hs hz h
  let A : Set ℂ := ball 0 1 ∩ {w | 4 * ε < ‖w - x₀‖}
  have hA : IsOpen A := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen : IsOpen (P '' A) := by
    rcases (s.diff.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      have h3 := hinj hb0 h2 ((hc _ hb0).trans (hc _ h2).symm)
      norm_num at h3
    · exact h A inter_subset_left hA
  have hM : ball (0 : ℂ) 1 \ closedBall x₀ (7 * ε) ⊆ P '' A := by
    have hx1 : ‖(0 : ℂ) - x₀‖ = 1 := by rw [zero_sub, norm_neg, hx₀]
    refine (preconn_cut hx₀ (by linarith)).subset_of_closure_inter_subset hopen
      ⟨0, ⟨hb0, ?_⟩, 0, ⟨hb0, ?_⟩, s.zero⟩ ?_
    · rw [mem_closedBall_iff_norm, not_le, hx1]; linarith
    · show 4 * ε < ‖(0 : ℂ) - x₀‖
      rw [hx1]; linarith
    rintro p ⟨hp, hpM⟩
    have hC : IsCompact (closedBall (0 : ℂ) 1 ∩ {w | 4 * ε ≤ ‖w - x₀‖}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
    have hCl : closure (P '' A) ⊆ P '' (closedBall (0 : ℂ) 1 ∩ {w | 4 * ε ≤ ‖w - x₀‖}) := by
      refine closure_minimal ?_ (hC.image_of_continuousOn (s.cont.mono inter_subset_left)).isClosed
      rintro _ ⟨w, hw, rfl⟩
      have h4 : 4 * ε < ‖w - x₀‖ := hw.2
      exact ⟨w, ⟨ball_subset_closedBall hw.1, show 4 * ε ≤ ‖w - x₀‖ from h4.le⟩, rfl⟩
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hCl hp
    have hw2' : 4 * ε ≤ ‖w - x₀‖ := hw2
    have hw1' : ‖w‖ ≤ 1 := by simpa using hw1
    have hPw : ‖P w‖ < 1 := by simpa using hpM.1
    have h7 : 7 * ε < ‖P w - x₀‖ := by
      have h := hpM.2
      rwa [mem_closedBall_iff_norm, not_le] at h
    have hwlt : ‖w‖ < 1 := lt_of_le_of_ne hw1' fun h => by linarith [hs w h hPw]
    have h8 := norm_sub_le_norm_sub_add_norm_sub (P w) w x₀
    refine ⟨w, ⟨by simpa using hwlt, ?_⟩, rfl⟩
    show 4 * ε < ‖w - x₀‖
    linarith [far w hw1' hw2']
  have hball : ∀ z : ℂ, ‖z‖ < 1 → ‖P z - z‖ ≤ 12 * ε := fun z hz => by
    rcases le_or_gt (4 * ε) ‖z - x₀‖ with h | h
    · linarith [far z hz.le h]
    · by_contra! hc
      have h7 : 7 * ε < ‖P z - x₀‖ := by
        have h8 := norm_sub_le_norm_sub_add_norm_sub (P z) x₀ z
        rw [norm_sub_rev x₀ z] at h8; linarith
      obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := hM ⟨by simpa using s.maps z hz, by
        rw [mem_closedBall_iff_norm, not_le]; exact h7⟩
      have hw2' : 4 * ε < ‖w - x₀‖ := hw2
      rw [hinj hw1 (by simpa using hz) hw] at hw2'
      linarith
  have hcl : IsClosed ({z ∈ closedBall (0 : ℂ) 1 | ‖P z - z‖ ≤ 12 * ε}) :=
    (s.cont.sub continuousOn_id).norm.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  intro z hz
  have hzc : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; simpa using hz
  have hsub : ball (0 : ℂ) 1 ⊆ {z ∈ closedBall (0 : ℂ) 1 | ‖P z - z‖ ≤ 12 * ε} :=
    fun w hw => ⟨ball_subset_closedBall hw, hball w (by simpa using hw)⟩
  exact (closure_minimal hsub hcl hzc).2

/-! ## The limit at the tip -/

/-- The arc after `u` lies in the exterior of the arc up to `u`. -/
theorem ext_arc (h1 : Hulls) {α : ℝ → ℂ} (hα : Arc α) {u r : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hr : r ∈ Ioc u 1) :
    α r ∈ ext (Kp α u) := by
  rw [(h1 α hα u hu).2]
  rintro ⟨s, hs, he⟩
  have h := hα.inj ⟨hs.1, hs.2.trans hu.2⟩ ⟨hu.1.le.trans hr.1.le, hr.2⟩ he
  linarith [hs.2, hr.1]

/-- **The limit at the tip.** -/
theorem tipLimit (h1 : Hulls) : TipLimit := by
  intro α x y hα ha u hu
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have hK := (h1 α hα u hu').1
  have hev : ∀ᶠ r in 𝓝[>] u, r ∈ Ioc u 1 := Ioc_mem_nhdsGT hu.2
  have hα' : Tendsto α (𝓝[>] u) (𝓝 (α u)) := by
    refine Tendsto.mono_left (hα.cont u ⟨hu.1.le, hu.2.le⟩) (nhdsWithin_le_iff.2 ?_)
    filter_upwards [hev] with r hr
    exact ⟨hu.1.le.trans hr.1.le, hr.2⟩
  have hN : ∀ ρ < (1 : ℝ), ∀ᶠ r in 𝓝[>] u, ρ < ‖J (Kp α u) (α r)‖ := fun ρ hρ => by
    obtain ⟨ε, hε, h3⟩ := hK.J_near hρ
    filter_upwards [hev, hα'.eventually (ball_mem_nhds _ hε)] with r hr hd
    exact h3 _ (ext_arc h1 hα hu' hr) ⟨α u, ⟨u, ⟨hu.1.le, le_rfl⟩, rfl⟩, hd⟩
  have hJ : ∀ᶠ r in 𝓝[>] u, ‖J (Kp α u) (α r)‖ < 1 ∧ J (Kp α u) (α r) ≠ 0 := by
    filter_upwards [hev] with r hr
    exact mem_punc.1 (hK.J_mem (ext_arc h1 hα hu' hr))
  refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hJ] with r hr
    simpa using hr.1.le
  · intro z hz hc
    obtain ⟨U, hU, hUz⟩ := mapClusterPt_iff_ultrafilter.1 hc
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have n1 : ‖z‖ = 1 := by
      refine le_antisymm hz1 ?_
      by_contra! h
      have h2 : (‖z‖ + 1) / 2 ≤ ‖z‖ := ge_of_tendsto hUz.norm
        (((hN ((‖z‖ + 1) / 2) (by linarith)).filter_mono hU).mono fun r hr => hr.le)
      linarith
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1
    refine ha.tip_only u hu' z n1 ?_
    have h4 : Tendsto (fun r => F (Kp α u) (J (Kp α u) (α r))) U (𝓝 (F (Kp α u) z)) := by
      refine Tendsto.comp (hK.F_cont z ⟨hz, hz0⟩) (tendsto_nhdsWithin_iff.2 ⟨hUz, ?_⟩)
      refine (hJ.filter_mono hU).mono fun r hr => ⟨by simpa using hr.1.le, hr.2⟩
    have h5 : Tendsto (fun r => F (Kp α u) (J (Kp α u) (α r))) U (𝓝 (α u)) := by
      refine (hα'.mono_left hU).congr' ((hev.filter_mono hU).mono fun r hr => ?_)
      exact (hK.F_J (ext_arc h1 hα hu' hr)).symm
    exact tendsto_nhds_unique h4 h5

/-! ## Piece 4 -/

/-- A set which is the union of two connected pieces has at most two components. -/
theorem comps_two {X : Type} [TopologicalSpace X] {A A₁ A₂ : Set X} (h : A = A₁ ∪ A₂) (h₁ : IsPreconnected A₁)
    (h₂ : IsPreconnected A₂) : (componentsOf A).encard ≤ 2 := by
  have key : ∀ B : Set X, IsPreconnected B → B ⊆ A → ∃ U, ∀ z ∈ B, connectedComponentIn A z = U := by
    intro B hB hBA
    rcases B.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · exact ⟨∅, fun z hz => absurd hz (notMem_empty z)⟩
    · exact ⟨_, fun z hz => connectedComponentIn_eq (hB.subset_connectedComponentIn hz hBA hw)⟩
  obtain ⟨U₁, hU₁⟩ := key A₁ h₁ (h ▸ subset_union_left)
  obtain ⟨U₂, hU₂⟩ := key A₂ h₂ (h ▸ subset_union_right)
  have hsub : componentsOf A ⊆ {U₁, U₂} := by
    rintro U ⟨z, hz, rfl⟩
    rw [h] at hz
    rcases hz with hz | hz
    · exact Or.inl (hU₁ z hz)
    · exact Or.inr (hU₂ z hz)
  calc (componentsOf A).encard ≤ ({U₁, U₂} : Set (Set X)).encard := encard_le_encard hsub
    _ ≤ ({U₂} : Set (Set X)).encard + 1 := encard_insert_le _ _
    _ = 2 := by rw [encard_singleton]; exact one_add_one_eq_two

/-- At most two points of the circle lie over a point of the arc. -/
theorem fibre_le (h1 : Hulls) {α : ℝ → ℂ} (hα : Arc α) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) v) : {z : ℂ | ‖z‖ = 1 ∧ F (Kp α v) z = α r}.encard ≤ 2 := by
  have hK := (h1 α hα v hv).1
  have hc : ∀ s ⊆ Icc (0 : ℝ) 1, ContinuousOn (fun t => pt (α t)) s := fun s hs =>
    OnePoint.continuous_coe.comp_continuousOn (hα.cont.mono hs)
  have he : pt '' Kp α v \ {pt (α r)} = (fun t => pt (α t)) '' Ico 0 r ∪ (fun t => pt (α t)) '' Ioc r v := by
    ext p
    constructor
    · rintro ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, hp⟩
      have hsr : s ≠ r := fun h => hp (by rw [h]; exact mem_singleton _)
      rcases lt_or_gt_of_ne hsr with h | h
      · exact Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨h, hs.2⟩, rfl⟩
    · have hne : ∀ s ∈ Icc (0 : ℝ) v, s ≠ r → pt (α s) ∈ pt '' Kp α v \ {pt (α r)} := fun s hs hsr =>
        ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, fun h => hsr (hα.inj ⟨hs.1, hs.2.trans hv.2⟩ ⟨hr.1, hr.2.trans hv.2⟩
          (OnePoint.coe_injective (mem_singleton_iff.1 h)))⟩
      rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact hne s ⟨hs.1, hs.2.le.trans hr.2⟩ hs.2.ne
      · exact hne s ⟨hr.1.trans hs.1.le, hs.2⟩ hs.1.ne'
  have h2 : (componentsOf (pt '' Kp α v \ {pt (α r)})).encard ≤ 2 :=
    comps_two he (isPreconnected_Ico.image _ (hc _ fun s hs => ⟨hs.1, hs.2.le.trans (hr.2.trans hv.2)⟩))
      (isPreconnected_Ioc.image _ (hc _ fun s hs => ⟨hr.1.trans hs.1.le, hs.2.trans hv.2⟩))
  have hfin : (componentsOf (pt '' Kp α v \ {pt (α r)})).Finite :=
    finite_of_encard_le_coe (k := 2) (by exact_mod_cast h2)
  have h3 := SectorSeparation.accesses_le hK.isClosed_pt Hull.ext_isComp hK.spec.1 (pt (α r)) hfin
  have hi : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
  rw [← hi.encard_image]
  refine (encard_le_encard ?_).trans (h3.trans h2)
  rintro _ ⟨z, ⟨hz, hzr⟩, rfl⟩
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  exact ⟨⟨z, by simpa [circle] using hz, rfl⟩, by rw [hK.mapOf_eq hz.le hz0, hzr]⟩

/-- A bounded map of the disk whose limit values at a point of the closed disk lie in a finite set has a limit there. -/
theorem exists_lim {f : ℂ → ℂ} {x : ℂ} {S : Set ℂ} (hf : ContinuousOn f (ball 0 1)) (hx : ‖x‖ ≤ 1)
    (hb : ∀ w : ℂ, ‖w‖ < 1 → ‖f w‖ ≤ 1) (hS : S.Finite)
    (hc : ∀ z, MapClusterPt z (𝓝[ball 0 1] x) f → z ∈ S) : ∃ y, Tendsto f (𝓝[ball 0 1] x) (𝓝 y) := by
  haveI : NeBot (𝓝[ball (0 : ℂ) 1] x) := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_ball _ one_ne_zero]; simpa using hx)
  have hev : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] x, f w ∈ closedBall (0 : ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa using hb w (by simpa using hw)
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt_of_frequently hev.frequently
  refine ⟨y, (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hev fun z _ hz => ?_⟩
  by_contra hzy
  have hpos : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
  obtain ⟨c, ⟨hc0, hc1⟩, hcS⟩ := (Ioo_infinite hpos).exists_notMem_finite (hS.image fun w => ‖w - y‖)
  have hfr : ∃ᶠ w in 𝓝[ball (0 : ℂ) 1] x, f w ∈ closedBall (0 : ℂ) 1 ∩ {w | ‖w - y‖ = c} := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hU
    have hV : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] x, w ∈ ball x δ ∩ ball (0 : ℂ) 1 :=
      Metric.mem_nhdsWithin_iff.2 ⟨δ, hδ, subset_rfl⟩
    obtain ⟨p, hp, hpV⟩ := ((mapClusterPt_iff_frequently.1 hy _ (ball_mem_nhds y hc0)).and_eventually hV).exists
    have hO : {w : ℂ | c < ‖w - y‖} ∈ 𝓝 z := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hc1
    obtain ⟨q, hq, hqV⟩ := ((mapClusterPt_iff_frequently.1 hz _ hO).and_eventually hV).exists
    have hpre : IsPreconnected (ball x δ ∩ ball (0 : ℂ) 1) :=
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hcont : ContinuousOn (fun w => ‖f w - y‖) (ball x δ ∩ ball (0 : ℂ) 1) :=
      ((hf.mono inter_subset_right).sub continuousOn_const).norm
    have hp' : ‖f p - y‖ ≤ c := (mem_ball_iff_norm.1 hp).le
    have hq' : c ≤ ‖f q - y‖ := le_of_lt hq
    obtain ⟨w, hwV, hw⟩ := hpre.intermediate_value hpV hqV hcont ⟨hp', hq'⟩
    exact ⟨w, hsub hwV, by simpa using hb w (by simpa using hwV.2), hw⟩
  obtain ⟨t, ht, htc⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter_right
    (isClosed_eq (by fun_prop) continuous_const)).exists_mapClusterPt_of_frequently hfr
  exact hcS ⟨t, hc t htc, ht.2⟩

/-- Limit values, in the chart of `K`, of points which tend to a point of `K` are points of the circle over it. -/
theorem cluster_fibre {K : Set ℂ} (hK : Hull K) {ι : Type} {l : Filter ι} {p : ι → ℂ} {a : ℂ} (ha : a ∈ K)
    (hp : Tendsto p l (𝓝 a)) (he : ∀ᶠ i in l, p i ∈ ext K) {z : ℂ} (hz : MapClusterPt z l fun i => J K (p i)) :
    ‖z‖ = 1 ∧ F K z = a := by
  obtain ⟨U, hU, hUz⟩ := mapClusterPt_iff_ultrafilter.1 hz
  have hev : ∀ᶠ i in (U : Filter ι), p i ∈ ext K := he.filter_mono hU
  have hpU := hp.mono_left hU
  have hJ : ∀ᶠ i in (U : Filter ι), ‖J K (p i)‖ < 1 ∧ J K (p i) ≠ 0 :=
    hev.mono fun i hi => mem_punc.1 (hK.J_mem hi)
  have hz1 : ‖z‖ ≤ 1 := le_of_tendsto hUz.norm (hJ.mono fun _ h => h.1.le)
  have n1 : ‖z‖ = 1 := by
    refine le_antisymm hz1 ?_
    by_contra! h
    obtain ⟨ε, hε, h3⟩ := hK.J_near (ρ := (‖z‖ + 1) / 2) (by linarith)
    have h4 : ∀ᶠ i in (U : Filter ι), (‖z‖ + 1) / 2 ≤ ‖J K (p i)‖ := by
      filter_upwards [hev, hpU.eventually (ball_mem_nhds a hε)] with i hi hd
      exact (h3 _ hi ⟨a, ha, hd⟩).le
    linarith [ge_of_tendsto hUz.norm h4]
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1
  refine ⟨n1, ?_⟩
  have h4 : Tendsto (fun i => F K (J K (p i))) U (𝓝 (F K z)) := by
    refine Tendsto.comp (hK.F_cont z ⟨by simpa using hz1, hz0⟩) (tendsto_nhdsWithin_iff.2 ⟨hUz, ?_⟩)
    exact hJ.mono fun i hi => ⟨by simpa using hi.1.le, hi.2⟩
  exact tendsto_nhds_unique h4 (hpU.congr' (hev.mono fun i hi => (hK.F_J hi).symm))

/-- The exterior of the longer arc lies in the exterior of the shorter one. -/
theorem ext_anti (h1 : Hulls) {α : ℝ → ℂ} (hα : Arc α) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    ext (Kp α v) ⊆ ext (Kp α u) := by
  rw [(h1 α hα u ⟨hu, huv.trans hv⟩).2, (h1 α hα v ⟨hu.trans_le huv, hv⟩).2]
  rintro z hz ⟨s, hs, he⟩
  exact hz ⟨s, ⟨hs.1, hs.2.trans huv⟩, he⟩

/-- Near 0 the chart of the longer hull, read in the chart of the shorter one, is at most linear. -/
theorem read_small {K K₂ : Set ℂ} (hK : Hull K) (hK₂ : Hull K₂) (hs : ext K₂ ⊆ ext K) :
    ∃ C : ℝ, ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 / 10 → ‖J K (F K₂ w)‖ ≤ C * ‖w‖ := by
  refine ⟨12 * Real.exp (capOf K) / Real.exp (capOf K₂), fun w h0 hw => ?_⟩
  have hq := hs (hK₂.F_mem (mem_punc.2 ⟨by linarith, h0⟩))
  obtain ⟨n1, n0⟩ := mem_punc.1 (hK.J_mem hq)
  have e1 := hK.F_est n1.le n0
  have e2 := hK₂.F_est (w := w) (by linarith) h0
  rw [hK.F_J hq] at e1
  set q := F K₂ w
  set ζ := J K q
  have ha := Real.exp_pos (capOf K)
  have hb := Real.exp_pos (capOf K₂)
  set a := Real.exp (capOf K)
  set b := Real.exp (capOf K₂)
  have p1 : 0 < ‖ζ‖ := norm_pos_iff.2 n0
  have p2 : 0 < ‖w‖ := norm_pos_iff.2 h0
  have t1 : ‖(b : ℂ) / w‖ ≤ ‖q‖ + 5 * b := by
    have h := norm_sub_le q (q - (b : ℂ) / w)
    rw [sub_sub_cancel] at h; linarith
  have t2 : ‖q‖ ≤ ‖(a : ℂ) / ζ‖ + 5 * a := by
    have h := norm_add_le (q - (a : ℂ) / ζ) ((a : ℂ) / ζ)
    rw [sub_add_cancel] at h; linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le] at t1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le] at t2
  have t3 : a ≤ a / ‖ζ‖ := by rw [le_div_iff₀ p1]; nlinarith
  have t4 : 10 * b ≤ b / ‖w‖ := by rw [le_div_iff₀ p2]; nlinarith
  have t5 : b / ‖w‖ ≤ 12 * a / ‖ζ‖ := by
    have h : 12 * a / ‖ζ‖ = 12 * (a / ‖ζ‖) := by ring
    rw [h]; linarith
  rw [div_le_div_iff₀ p2 p1] at t5
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith

/-- The transition from the shorter arc to the longer one. -/
theorem exists_trans (h1 : Hulls) {α : ℝ → ℂ} (hα : Arc α) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∃ ψ : ℂ → ℂ, Trans (Kp α u) (Kp α v) ψ := by
  have hK := (h1 α hα u ⟨hu, huv.trans hv⟩).1
  have hK₂ := (h1 α hα v ⟨hu.trans_le huv, hv⟩).1
  have hs := ext_anti h1 hα hu huv hv
  set K := Kp α u with hKdef
  set K₂ := Kp α v with hK₂def
  classical
  let f : ℂ → ℂ := fun w => if w = 0 then 0 else J K (F K₂ w)
  have f0 : f 0 = 0 := if_pos rfl
  have fne : ∀ w : ℂ, w ≠ 0 → f w = J K (F K₂ w) := fun w hw => if_neg hw
  have hmem : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → F K₂ w ∈ ext K := fun w hw h0 => hs (hK₂.F_mem (mem_punc.2 ⟨hw, h0⟩))
  have hin : ∀ w : ℂ, ‖w‖ < 1 → w ≠ 0 → ‖f w‖ < 1 ∧ f w ≠ 0 := fun w hw h0 => by
    rw [fne w h0]; exact mem_punc.1 (hK.J_mem (hmem w hw h0))
  have hlt : ∀ w : ℂ, ‖w‖ < 1 → ‖f w‖ < 1 := fun w hw => by
    rcases eq_or_ne w 0 with rfl | h0
    · rw [f0, norm_zero]; exact one_pos
    · exact (hin w hw h0).1
  have hJc : ∀ q ∈ ext K, ContinuousAt (J K) q := fun q hq =>
    hK.J_diff.continuousOn.continuousAt (hK.isOpen_ext.mem_nhds hq)
  have hfc : ContinuousOn f (ball 0 1) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by simpa using hw
    refine ContinuousAt.continuousWithinAt ?_
    rcases eq_or_ne w 0 with rfl | h0
    · obtain ⟨C, hC⟩ := read_small hK hK₂ hs
      have h2 : Tendsto (fun w : ℂ => C * ‖w‖) (𝓝 0) (𝓝 0) := by
        have h3 : Continuous fun w : ℂ => C * ‖w‖ := by fun_prop
        simpa using h3.tendsto 0
      show Tendsto f (𝓝 0) (𝓝 (f 0))
      rw [f0]
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 10 by norm_num)] with w hw
      rcases eq_or_ne w 0 with rfl | h0
      · rw [f0]; simp
      · rw [fne w h0]; exact hC w h0 (by simpa using hw)
    · have hp : w ∈ (N21_3.puncDisc : Set ℂ) := mem_punc.2 ⟨hw1, h0⟩
      have h3 : ContinuousAt (F K₂) w :=
        (hK₂.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hp)).continuousAt
      have h4 : ContinuousAt (fun w => J K (F K₂ w)) w :=
        ContinuousAt.comp (f := F K₂) (g := J K) (hJc _ (hmem w hw1 h0)) h3
      refine h4.congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with t ht
      exact (fne t ht).symm
  -- the limits at the points of the circle
  have hcirc : ∀ x : ℂ, ‖x‖ = 1 → ∃ ζ, Tendsto f (𝓝[ball 0 1] x) (𝓝 ζ) ∧ ζ ≠ 0 ∧ F K ζ = F K₂ x := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx
    have hev : ∀ᶠ w in 𝓝[ball (0 : ℂ) 1] x, ‖w‖ < 1 ∧ w ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx0)]
        with w hw hw0
      exact ⟨by simpa using hw, hw0⟩
    have hF : Tendsto (F K₂) (𝓝[ball 0 1] x) (𝓝 (F K₂ x)) := by
      refine Tendsto.mono_left (hK₂.F_cont x ⟨by simpa using hx.le, hx0⟩) (nhdsWithin_le_iff.2 ?_)
      filter_upwards [hev] with w hw
      exact ⟨by simpa using hw.1.le, hw.2⟩
    have hfe : (fun w => J K (F K₂ w)) =ᶠ[𝓝[ball 0 1] x] f := hev.mono fun w hw => (fne w hw.2).symm
    obtain ⟨r, hr, hrx⟩ : F K₂ x ∈ α '' Icc 0 v := hK₂.F_circle hx
    rcases le_or_gt r u with hru | hru
    · have haK : F K₂ x ∈ K := ⟨r, ⟨hr.1, hru⟩, hrx⟩
      have hcl : ∀ z, MapClusterPt z (𝓝[ball 0 1] x) f → ‖z‖ = 1 ∧ F K z = F K₂ x := by
        intro z hz
        refine cluster_fibre hK haK hF (hev.mono fun w hw => hmem w hw.1 hw.2) ?_
        have hm : map (fun w => J K (F K₂ w)) (𝓝[ball 0 1] x) = map f (𝓝[ball 0 1] x) := map_congr hfe
        unfold MapClusterPt at hz ⊢
        rw [hm]; exact hz
      have hfin : {z : ℂ | ‖z‖ = 1 ∧ F K z = F K₂ x}.Finite := by
        have h2 := fibre_le h1 hα ⟨hu, huv.trans hv⟩ (r := r) ⟨hr.1, hru⟩
        rw [hrx] at h2
        exact finite_of_encard_le_coe (k := 2) (by exact_mod_cast h2)
      obtain ⟨ζ, hζ⟩ := exists_lim hfc hx.le (fun w hw => (hlt w hw).le) hfin hcl
      haveI : NeBot (𝓝[ball (0 : ℂ) 1] x) := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_ball _ one_ne_zero]; simpa using hx.le)
      obtain ⟨n1, n2⟩ := hcl ζ hζ.mapClusterPt
      exact ⟨ζ, hζ, fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1, n2⟩
    · have hq : F K₂ x ∈ ext K := hrx ▸ ext_arc h1 hα ⟨hu, huv.trans hv⟩ ⟨hru, hr.2.trans hv⟩
      exact ⟨J K (F K₂ x), (((hJc _ hq).tendsto).comp hF).congr' hfe, (mem_punc.1 (hK.J_mem hq)).2, hK.F_J hq⟩
  have hcb : closedBall (0 : ℂ) 1 ⊆ closure (ball 0 1) := by rw [closure_ball _ one_ne_zero]
  have hin' : ∀ w : ℂ, ‖w‖ < 1 → extendFrom (ball 0 1) f w = f w := fun w hw =>
    extendFrom_eq (subset_closure (by simpa using hw)) (hfc w (by simpa using hw))
  have hbd : ∀ x : ℂ, ‖x‖ = 1 → extendFrom (ball 0 1) f x ≠ 0 ∧ F K (extendFrom (ball 0 1) f x) = F K₂ x := by
    intro x hx
    obtain ⟨ζ, h2, h3, h4⟩ := hcirc x hx
    rw [extendFrom_eq (hcb (by simpa using hx.le)) h2]
    exact ⟨h3, h4⟩
  refine ⟨extendFrom (ball 0 1) f, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_extendFrom hcb fun x hx => ?_
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    rcases hx'.lt_or_eq with h | h
    · exact ⟨f x, hfc x (by simpa using h)⟩
    · obtain ⟨ζ, h2, -⟩ := hcirc x h
      exact ⟨ζ, h2⟩
  · intro y hy
    rw [hin' y hy]; exact hlt y hy
  · rw [hin' 0 (by simp), f0]
  · intro y hy h0
    rcases hy.lt_or_eq with h | h
    · rw [hin' y h]; exact (hin y h h0).2
    · exact (hbd y h).1
  · intro y hy h0
    rcases hy.lt_or_eq with h | h
    · rw [hin' y h, fne y h0]; exact hK.F_J (hmem y h h0)
    · exact (hbd y h).2

/-- A point of the circle is sent inside exactly when it lies over the new part of the arc. -/
theorem trans_opened (h1 : Hulls) {α : ℝ → ℂ} (hα : Arc α) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1)
    {ψ : ℂ → ℂ} (t : Trans (Kp α u) (Kp α v) ψ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖ψ z‖ < 1 ↔ F (Kp α v) z ∈ α '' Ioc u v := by
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, huv.trans hv⟩
  have hK := (h1 α hα u hu').1
  have hK₂ := (h1 α hα v ⟨hu.trans_le huv, hv⟩).1
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hrel := t.rel z hz.le hz0
  constructor
  · intro h
    have h2 := Hull.ext_disjoint (hK.F_mem (mem_punc.2 ⟨h, t.ne z hz.le hz0⟩))
    rw [hrel] at h2
    obtain ⟨r, hr, he⟩ : F (Kp α v) z ∈ α '' Icc 0 v := hK₂.F_circle hz
    refine ⟨r, ⟨?_, hr.2⟩, he⟩
    by_contra! hru
    exact h2 ⟨r, ⟨hr.1, hru⟩, he⟩
  · rintro ⟨r, hr, he⟩
    refine lt_of_le_of_ne (t.le hz.le) fun h => ?_
    have h2 := hK.F_circle h
    rw [hrel, ← he] at h2
    exact Hull.ext_disjoint (ext_arc h1 hα hu' ⟨hr.1, hr.2.trans hv⟩) h2

/-- **Piece 4.** -/
theorem transitions (h1 : Hulls) (_ : Accesses) (_ : TipLimit) : Transitions := by
  intro α x y hα _
  have key : ∀ u v : ℝ, ∃ ψ : ℂ → ℂ, 0 < u → u ≤ v → v ≤ 1 → Trans (Kp α u) (Kp α v) ψ := by
    intro u v
    by_cases h : 0 < u ∧ u ≤ v ∧ v ≤ 1
    · obtain ⟨ψ, hψ⟩ := exists_trans h1 hα h.1 h.2.1 h.2.2
      exact ⟨ψ, fun _ _ _ => hψ⟩
    · exact ⟨id, fun a b c => absurd ⟨a, b, c⟩ h⟩
  choose P hP using key
  refine ⟨P, hP, fun u v hu huv hv a ha b hb hab => ?_, fun u v hu huv hv z hz =>
    trans_opened h1 hα hu huv hv (hP u v hu huv hv) hz⟩
  have t := hP u v hu huv hv
  have hK₂ := (h1 α hα v ⟨hu.trans_le huv, hv⟩).1
  have ha' : ‖a‖ < 1 := by simpa using ha
  have hb' : ‖b‖ < 1 := by simpa using hb
  rcases eq_or_ne a 0 with rfl | ha0
  · by_contra hne
    rw [t.zero] at hab
    exact t.ne b hb'.le (Ne.symm hne) hab.symm
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [t.zero] at hab
    exact absurd hab (t.ne a ha'.le ha0)
  refine hK₂.F_inj (mem_punc.2 ⟨ha', ha0⟩) (mem_punc.2 ⟨hb', hb0⟩) ?_
  rw [← t.rel a ha'.le ha0, ← t.rel b hb'.le hb0, hab]

end IGBlueprint.Lib.ArcRay
