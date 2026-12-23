import IGBlueprint.Lib.N77_4DeformCells
import IGBlueprint.Lib.N77_4DeformDrop
import IGBlueprint.Lib.N27_3_Tripod
import IGBlueprint.Lib.N27_3_OrientPrefix
import IGBlueprint.Lib.N29_5Access
import IGBlueprint.Lib.N29_2B

/-! Node 77.4, the deformation with fixed stubs: the planar tool. Two points of a line that runs
between two walls are joined by an arc that runs strictly inside the gap, except at points where the
walls touch, and that meets the two ends of the line only in the two given points. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_4
open InteractingSLE.Foundations.ThetaCurve (arc IsArcFrom)

namespace IGBlueprint.Lib.N77_4

open IGBlueprint IGBlueprint.Lib.N27_3Tripod

/-! ### Joining arcs -/

theorem isArc_piece {f : ℝ → ℂ} {a b : ℂ} (hf : IsArcFrom f a b) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ 1) :
    IsArcFrom (fun r => f (s + r * (t - s))) (f s) (f t) ∧
      arc (fun r => f (s + r * (t - s))) ⊆ f '' Icc s t := by
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, s + r * (t - s) ∈ Icc s t := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hsub : Icc s t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs ht
  refine ⟨⟨?_, ?_, by simp, by ring_nf⟩, ?_⟩
  · exact hf.1.comp (by fun_prop : Continuous fun r : ℝ => s + r * (t - s)).continuousOn
      fun r hr => hsub (hm r hr)
  · intro r hr r' hr' h
    have := hf.2.1 (hsub (hm r hr)) (hsub (hm r' hr')) h
    have h2 : (r - r') * (t - s) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, hm r hr, rfl⟩

/-- An arc from `x` to `b` and an arc from `b` to `z` contain an arc from `x` to `z`. -/
theorem arc_trans {f g : ℝ → ℂ} {x b z : ℂ} (hf : IsArcFrom f x b) (hg : IsArcFrom g b z)
    (hxz : x ≠ z) : ∃ h, IsArcFrom h x z ∧ arc h ⊆ arc f ∪ arc g := by
  have harcg : IsClosed (arc g) := (isCompact_Icc.image_of_continuousOn hg.1).isClosed
  set S : Set ℝ := Icc 0 1 ∩ f ⁻¹' arc g with hS
  have hSc : IsClosed S := hf.1.preimage_isClosed_of_isClosed isClosed_Icc harcg
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by
    rw [mem_preimage, hf.2.2.2, ← hg.2.2.1]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have hmin : sInf S ∈ S := hSc.csInf_mem ⟨1, h1S⟩ hbdd
  set s := sInf S with hs
  obtain ⟨τ, hτ, hgτ⟩ := hmin.2
  have hfirst : ∀ r ∈ Icc 0 s, f r ∈ arc g → r = s := fun r hr h =>
    le_antisymm hr.2 (csInf_le hbdd ⟨⟨hr.1, hr.2.trans hmin.1.2⟩, h⟩)
  rcases hmin.1.1.eq_or_lt with h0 | h0
  · have hgx : g τ = x := by rw [hgτ, ← h0]; exact hf.2.2.1
    have hτ1 : τ < 1 := lt_of_le_of_ne hτ.2 fun h => hxz (by rw [← hgx, h, hg.2.2.2])
    obtain ⟨hp, hpsub⟩ := isArc_piece hg hτ.1 hτ1 le_rfl
    rw [hgx, hg.2.2.2] at hp
    exact ⟨_, hp, hpsub.trans ((image_mono (Icc_subset_Icc hτ.1 le_rfl)).trans
      subset_union_right)⟩
  · obtain ⟨hp, hpsub⟩ := isArc_piece hf le_rfl h0 hmin.1.2
    rw [hf.2.2.1] at hp
    have hpsub' : arc (fun r => f (0 + r * (s - 0))) ⊆ arc f :=
      hpsub.trans (image_mono (Icc_subset_Icc le_rfl hmin.1.2))
    rcases hτ.2.eq_or_lt with h1 | h1
    · have : f s = z := by rw [← hgτ, h1, hg.2.2.2]
      rw [this] at hp
      exact ⟨_, hp, hpsub'.trans subset_union_left⟩
    · obtain ⟨hq, hqsub⟩ := isArc_piece hg hτ.1 h1 le_rfl
      rw [hgτ, hg.2.2.2] at hq
      have hqsub' := hqsub.trans (image_mono (Icc_subset_Icc hτ.1 le_rfl))
      refine ⟨_, isArc_cat hp hq ?_, ?_⟩
      · rintro w ⟨hw1, hw2⟩
        obtain ⟨r, hr, rfl⟩ := hpsub hw1
        rw [mem_singleton_iff, hfirst r hr (hqsub' hw2)]
      · rw [arc_cat (hp.2.2.2.trans hq.2.2.1.symm)]
        exact union_subset_union hpsub' hqsub'

/-! ### Joinable points -/

/-- `x` and `z` are equal or are joined by an arc whose points satisfy `P`. -/
def Joined' (P : ℂ → Prop) (x z : ℂ) : Prop :=
  x = z ∨ ∃ h, IsArcFrom h x z ∧ ∀ w ∈ arc h, P w

theorem Joined'.trans {P : ℂ → Prop} {x b z : ℂ} (h₁ : Joined' P x b) (h₂ : Joined' P b z) :
    Joined' P x z := by
  rcases h₁ with rfl | ⟨f, hf, hfP⟩
  · exact h₂
  rcases h₂ with rfl | ⟨g, hg, hgP⟩
  · exact Or.inr ⟨f, hf, hfP⟩
  by_cases hxz : x = z
  · exact Or.inl hxz
  obtain ⟨h, hh, hsub⟩ := arc_trans hf hg hxz
  exact Or.inr ⟨h, hh, fun w hw => (hsub hw).elim (hfP w) (hgP w)⟩

theorem Joined'.mono {P Q : ℂ → Prop} {x z : ℂ} (h : Joined' P x z) (hPQ : ∀ w, P w → Q w) :
    Joined' Q x z := by
  rcases h with h | ⟨f, hf, hfP⟩
  · exact Or.inl h
  · exact Or.inr ⟨f, hf, fun w hw => hPQ w (hfP w hw)⟩

/-! ### In the disc -/

/-- A path in the closed disc from a point of the open disc, whose end is its only possible point
in the closed set `F`, is replaced by an arc that stays in the open disc before its end. -/
theorem disc_arc {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ closedBall (0 : ℂ) 1) (h0 : g 0 ∈ ball (0 : ℂ) 1)
    {F : Set ℂ} (hF : IsClosed F) (hav : ∀ t ∈ Icc (0 : ℝ) 1, g t ∉ F) :
    Joined' (fun w => w = g 1 ∨ (w ∈ ball (0 : ℂ) 1 ∧ w ∉ F)) (g 0) (g 1) := by
  have hK : IsCompact (g '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hg
  have hKF : Disjoint (g '' Icc 0 1) F := by
    rw [disjoint_left]; rintro _ ⟨t, ht, rfl⟩; exact hav t ht
  obtain ⟨δ, hδ, hsep⟩ := hKF.exists_thickenings hK hF
  set l : ℝ := max (1 - δ / 2) ((1 + ‖g 0‖) / 2) with hl
  have h0n : ‖g 0‖ < 1 := mem_ball_zero_iff.1 h0
  have hl1 : l < 1 := max_lt (by linarith) (by linarith)
  have hl0 : 0 < l := lt_of_lt_of_le (by linarith [norm_nonneg (g 0)]) (le_max_right _ _)
  set W : Set ℂ := ball (0 : ℂ) 1 \ F with hW
  have hWo : IsOpen W := isOpen_ball.sdiff hF
  have hclose : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, l ≤ r → r ≤ 1 → (r : ℂ) * g t ∉ F := by
    intro t ht r hr hr1 hmem
    have hdj := Set.disjoint_left.1 hsep
    refine hdj ?_ (self_subset_thickening hδ F hmem)
    show (r : ℂ) * g t ∈ thickening δ (g '' Icc 0 1)
    refine mem_thickening_iff.2 ⟨g t, mem_image_of_mem g ht, ?_⟩
    have e : (r : ℂ) * g t - g t = ((r - 1 : ℝ) : ℂ) * g t := by push_cast; ring
    rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith)]
    have h2 : ‖g t‖ ≤ 1 := mem_closedBall_zero_iff.1 (hm t ht)
    have h3 : 1 - δ / 2 ≤ r := (le_max_left _ _).trans hr
    nlinarith [norm_nonneg (g t)]
  have hmul : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 ≤ r → r < 1 → (r : ℂ) * g t ∈ ball (0 : ℂ) 1 := by
    intro t ht r hr hr1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_of_le_one_right hr (mem_closedBall_zero_iff.1 (hm t ht))).trans_lt hr1
  set p : ℝ → ℂ := fun t => (l : ℂ) * g t with hp
  have hpc : ContinuousOn p (Icc 0 1) := continuousOn_const.mul hg
  have hpW : p '' Icc 0 1 ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hmul t ht l hl0.le hl1, hclose t ht l le_rfl hl1.le⟩
  -- the first end
  have hstart : ∀ r ∈ Icc l 1, (r : ℂ) * g 0 ∈ W := by
    intro r hr
    refine ⟨?_, hclose 0 ⟨le_rfl, zero_le_one⟩ r hr.1 hr.2⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hl0.le.trans hr.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt h0n
  set C : Set ℂ := p '' Icc 0 1 ∪ (fun r : ℝ => (r : ℂ) * g 0) '' Icc l 1 with hC
  have hCW : C ⊆ W := union_subset hpW (by rintro _ ⟨r, hr, rfl⟩; exact hstart r hr)
  have hCp : IsPreconnected C :=
    IsPreconnected.union (p 0) (mem_image_of_mem p ⟨le_rfl, zero_le_one⟩)
      ⟨l, ⟨le_rfl, hl1.le⟩, rfl⟩ (isPreconnected_Icc.image _ hpc)
      (isPreconnected_Icc.image _ (by fun_prop : Continuous fun r : ℝ => (r : ℂ) * g 0).continuousOn)
  have h00 : g 0 ∈ C := Or.inr ⟨1, ⟨hl1.le, le_rfl⟩, by simp⟩
  have h01 : p 1 ∈ C := Or.inl (mem_image_of_mem p ⟨zero_le_one, le_rfl⟩)
  set W' : Set ℂ := connectedComponentIn W (g 0) with hW'
  have hCW' : C ⊆ W' := hCp.subset_connectedComponentIn h00 hCW
  have hfirst : Joined' (fun w => w = g 1 ∨ (w ∈ ball (0 : ℂ) 1 ∧ w ∉ F)) (g 0) (p 1) := by
    by_cases hne : g 0 = p 1
    · exact Or.inl hne
    obtain ⟨σ, hσ, hσW⟩ := IGBlueprint.Lib.N27_3.exists_arc_in_open hWo.connectedComponentIn
      isPreconnected_connectedComponentIn (hCW' h00) (hCW' h01) hne
    refine Or.inr ⟨σ, hσ, fun w hw => ?_⟩
    have h2 : w ∈ W := connectedComponentIn_subset _ _ (hσW hw)
    exact Or.inr ⟨h2.1, h2.2⟩
  -- the last end
  refine hfirst.trans ?_
  by_cases hne : p 1 = g 1
  · exact Or.inl hne
  refine Or.inr ⟨seg (p 1) (g 1), isArc_seg hne, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have e : seg (p 1) (g 1) t = ((l + t * (1 - l) : ℝ) : ℂ) * g 1 := by
    simp only [seg, hp]; push_cast; ring
  rcases ht.2.eq_or_lt with h | h
  · left; rw [e, h]; norm_num
  · right
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hr0 : l ≤ l + t * (1 - l) := by nlinarith [ht.1]
    have hr1 : l + t * (1 - l) < 1 := by nlinarith
    rw [e]
    exact ⟨hmul 1 h1 _ (hl0.le.trans hr0) hr1, hclose 1 h1 _ hr0 hr1.le⟩

/-! ### Local connectedness of a side of a proper line -/

theorem lc_down {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∈ range f) {N : Set ℂ}
    (hN : N ∈ 𝓝 z) : ∃ M ∈ 𝓝 z, ∃ S : Set ℂ, IsPreconnected S ∧ downSet f ∩ M ⊆ S ∧
      S ⊆ downSet f ∩ N := by
  obtain ⟨s, rfl⟩ := hz
  obtain ⟨-, hD, -, -, -, hDc, -, ⟨Y, hY⟩, -⟩ := hf.sides'
  have hopen : IsOpen (dia '' downSet f) := isOpen_image_dia hD
  have hsub : dia '' downSet f ⊆ ball 0 1 := by
    rintro w ⟨v, -, rfl⟩
    have h1 : |(dia v).re| + |(dia v).im| < 1 := dia_mem v
    exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt h1)
  have hconn : IsConnected (dia '' downSet f) :=
    ⟨⟨_, mem_image_of_mem dia (hY Y le_rfl)⟩, hDc.image _ continuous_dia.continuousOn⟩
  have hmem : dia (f s) ∈ arc (phi f) ∪ arc lowerEdge :=
    Or.inl ⟨logistic s, Ioo_subset_Icc_self (logistic_mem s), phi_logistic f s⟩
  have hN' : dia '' interior N ∈ 𝓝 (dia (f s)) :=
    (isOpen_image_dia isOpen_interior).mem_nhds
      (mem_image_of_mem dia (mem_interior_iff_mem_nhds.2 hN))
  obtain ⟨M, hM, S, hS, h1, h2⟩ :=
    (jordan_domain (jordan_lower hf) hopen hconn hsub (frontier_lower hf)).2 _ hmem _ hN'
  have hSd : S ⊆ diamond := fun w hw => by
    obtain ⟨v, -, rfl⟩ := (h2 hw).1
    exact dia_mem v
  refine ⟨dia ⁻¹' M, continuous_dia.continuousAt.preimage_mem_nhds hM, diaInv '' S,
    hS.image _ (continuousOn_diaInv.mono hSd), ?_, ?_⟩
  · rintro w ⟨hw, hwM⟩
    exact ⟨dia w, h1 ⟨mem_image_of_mem dia hw, hwM⟩, diaInv_dia w⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨⟨v, hv, rfl⟩, ⟨v', hv', e⟩⟩ := h2 hw
    rw [diaInv_dia]
    exact ⟨hv, dia_injective e ▸ interior_subset hv'⟩

theorem downSet_of_upSet_conj {f : ℝ → ℂ} {z : ℂ}
    (h : z ∈ upSet fun t => (starRingEnd ℂ) (f t)) : (starRingEnd ℂ) z ∈ downSet f := by
  show ∀ᶠ y : ℝ in atBot, (starRingEnd ℂ) z ∈ connectedComponentIn (range f)ᶜ (y * I)
  filter_upwards [tendsto_neg_atBot_atTop.eventually h] with y hy
  set g : ℝ → ℂ := fun t => (starRingEnd ℂ) (f t) with hg
  set C := connectedComponentIn (range g)ᶜ (((-y : ℝ) : ℂ) * I) with hC
  have hbase : (((-y : ℝ) : ℂ) * I) ∈ (range g)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
  have hsub : (starRingEnd ℂ) '' C ⊆ (range f)ᶜ := by
    rintro w ⟨v, hv, rfl⟩ ⟨t, ht⟩
    refine connectedComponentIn_subset _ _ hv ⟨t, ?_⟩
    simp only [hg, ht, Complex.conj_conj]
  have hpre : IsPreconnected ((starRingEnd ℂ) '' C) :=
    isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn
  have hmem : (y : ℂ) * I ∈ (starRingEnd ℂ) '' C := by
    refine ⟨_, mem_connectedComponentIn hbase, ?_⟩
    simp
  exact hpre.subset_connectedComponentIn hmem hsub (mem_image_of_mem _ hy)

theorem lc_up {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∈ range f) {N : Set ℂ}
    (hN : N ∈ 𝓝 z) : ∃ M ∈ 𝓝 z, ∃ S : Set ℂ, IsPreconnected S ∧ upSet f ∩ M ⊆ S ∧
      S ⊆ upSet f ∩ N := by
  obtain ⟨s, rfl⟩ := hz
  have hcc : (starRingEnd ℂ) ((starRingEnd ℂ) (f s)) = f s := Complex.conj_conj _
  have hconj : ∀ {w : ℂ} {T : Set ℂ}, T ∈ 𝓝 ((starRingEnd ℂ) w) →
      (starRingEnd ℂ) ⁻¹' T ∈ 𝓝 w := fun h =>
    Complex.continuous_conj.continuousAt.preimage_mem_nhds h
  obtain ⟨M, hM, S, hS, h1, h2⟩ := lc_down (properLine_conj hf)
    (z := (starRingEnd ℂ) (f s)) ⟨s, rfl⟩ (hconj (T := N) (by rwa [hcc]))
  refine ⟨(starRingEnd ℂ) ⁻¹' M, hconj hM, (starRingEnd ℂ) '' S,
    hS.image _ Complex.continuous_conj.continuousOn, ?_, ?_⟩
  · rintro w ⟨hw, hwM⟩
    have e : (fun t => (starRingEnd ℂ) ((starRingEnd ℂ) (f t))) = f :=
      funext fun t => Complex.conj_conj _
    have hw' : (starRingEnd ℂ) w ∈ downSet fun t => (starRingEnd ℂ) (f t) := by
      have := downSet_of_upSet_conj (f := fun t => (starRingEnd ℂ) (f t)) (z := w) (by rwa [e])
      exact this
    exact ⟨_, h1 ⟨hw', hwM⟩, Complex.conj_conj _⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨upSet_of_downSet_conj (h2 hw).1, (h2 hw).2⟩

/-! ### Near a point of the closed gap that is not a contact -/

theorem near_gap {a c : Passage} (htw : TwoWalls a c) {z : ℂ}
    (ha : z ∈ upSet a.pos ∨ z ∈ range a.pos) (hc : z ∈ downSet c.pos ∨ z ∈ range c.pos)
    (hz : ¬(z ∈ range a.pos ∧ z ∈ range c.pos)) :
    z ∈ closure (upSet a.pos ∩ downSet c.pos) ∧
      ∃ M ∈ 𝓝 z, ∃ S : Set ℂ, IsPreconnected S ∧ upSet a.pos ∩ downSet c.pos ∩ M ⊆ S ∧
        S ⊆ upSet a.pos ∩ downSet c.pos := by
  have pa := properLine_of_line htw.1
  have pc := properLine_of_line htw.2.1
  obtain ⟨hUa, -, -, -, -, -, -, -, hcla⟩ := pa.sides'
  obtain ⟨-, hDc, -, -, -, -, -, -, hclc⟩ := pc.sides'
  set G := upSet a.pos ∩ downSet c.pos with hG
  have hGo : IsOpen G := hUa.inter hDc
  rcases ha with ha | ha
  · rcases hc with hc | hc
    · have hzG : z ∈ G := ⟨ha, hc⟩
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hGo z hzG
      exact ⟨subset_closure hzG, ball z ε, ball_mem_nhds z hε, ball z ε,
        (convex_ball z ε).isPreconnected, inter_subset_right, hb⟩
    · have hN : upSet a.pos ∈ 𝓝 z := hUa.mem_nhds ha
      obtain ⟨M, hM, S, hS, h1, h2⟩ := lc_down pc hc hN
      refine ⟨?_, M, hM, S, hS, fun w hw => h1 ⟨hw.1.2, hw.2⟩, fun w hw => ⟨(h2 hw).2, (h2 hw).1⟩⟩
      exact hUa.inter_closure ⟨ha, (hclc hc).2⟩
  · rcases hc with hc | hc
    · have hN : downSet c.pos ∈ 𝓝 z := hDc.mem_nhds hc
      obtain ⟨M, hM, S, hS, h1, h2⟩ := lc_up pa ha hN
      refine ⟨?_, M, hM, S, hS, fun w hw => h1 ⟨hw.1.1, hw.2⟩, h2⟩
      rw [hG, inter_comm]
      exact hDc.inter_closure ⟨hc, (hcla ha).1⟩
    · exact absurd ⟨ha, hc⟩ hz

/-- Walking along a path that stays in the closed gap and misses the contacts, one stays in the
closure of one component of the gap. -/
theorem walk {a c : Passage} (htw : TwoWalls a c) {f : ℝ → ℂ} (hf : Continuous f) {r0 τ : ℝ}
    (hr : r0 < τ) (hx : f r0 ∈ upSet a.pos ∩ downSet c.pos)
    (ha : ∀ t ∈ Ico r0 τ, f t ∈ upSet a.pos ∨ f t ∈ range a.pos)
    (hc : ∀ t ∈ Ico r0 τ, f t ∈ downSet c.pos ∨ f t ∈ range c.pos)
    (hz : ∀ t ∈ Ico r0 τ, ¬(f t ∈ range a.pos ∧ f t ∈ range c.pos)) :
    ∀ t ∈ Icc r0 τ, f t ∈ closure (connectedComponentIn (upSet a.pos ∩ downSet c.pos) (f r0)) := by
  have pa := properLine_of_line htw.1
  have pc := properLine_of_line htw.2.1
  set G := upSet a.pos ∩ downSet c.pos with hG
  have hGo : IsOpen G := pa.sides'.1.inter pc.sides'.2.1
  set C := connectedComponentIn G (f r0) with hC
  have hCo : IsOpen C := hGo.connectedComponentIn
  set u : Set ℂ := ⋃₀ {M | IsOpen M ∧ G ∩ M ⊆ C} with hu
  set v : Set ℂ := ⋃₀ {M | IsOpen M ∧ Disjoint (G ∩ M) C} with hv
  have huo : IsOpen u := isOpen_sUnion fun M h => h.1
  have hvo : IsOpen v := isOpen_sUnion fun M h => h.1
  set P : Set ℂ := f '' Ico r0 τ with hP
  have hPp : IsPreconnected P := isPreconnected_Ico.image _ hf.continuousOn
  have hcl : ∀ z ∈ P, z ∈ closure G := by
    rintro _ ⟨t, ht, rfl⟩
    exact (near_gap htw (ha t ht) (hc t ht) (hz t ht)).1
  have hPuv : P ⊆ u ∪ v := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨-, M, hM, S, hS, h1, h2⟩ := near_gap htw (ha t ht) (hc t ht) (hz t ht)
    have hi : f t ∈ interior M := mem_interior_iff_mem_nhds.2 hM
    by_cases h : (S ∩ C).Nonempty
    · obtain ⟨p, hpS, hpC⟩ := h
      have : S ⊆ C := by
        have := hS.subset_connectedComponentIn hpS h2
        rwa [← connectedComponentIn_eq hpC] at this
      exact Or.inl ⟨interior M, ⟨isOpen_interior, fun w hw =>
        this (h1 ⟨hw.1, interior_subset hw.2⟩)⟩, hi⟩
    · refine Or.inr ⟨interior M, ⟨isOpen_interior, disjoint_left.2 fun w hw hwC => h ?_⟩, hi⟩
      exact ⟨w, h1 ⟨hw.1, interior_subset hw.2⟩, hwC⟩
  have h0 : (P ∩ u).Nonempty := by
    refine ⟨f r0, mem_image_of_mem f ⟨le_rfl, hr⟩, C, ⟨hCo, inter_subset_right⟩, ?_⟩
    exact mem_connectedComponentIn hx
  have hPu : P ⊆ u := by
    intro z hzP
    by_contra hzu
    have hzv : z ∈ v := (hPuv hzP).resolve_left hzu
    obtain ⟨w, hwP, ⟨M, ⟨hMo, hM⟩, hwM⟩, ⟨M', ⟨hM'o, hM'⟩, hwM'⟩⟩ :=
      hPp u v huo hvo hPuv h0 ⟨z, hzP, hzv⟩
    obtain ⟨p, hp, hpG⟩ := _root_.mem_closure_iff.1 (hcl w hwP) (M ∩ M') (hMo.inter hM'o) ⟨hwM, hwM'⟩
    exact disjoint_left.1 hM' ⟨hpG, hp.2⟩ (hM ⟨hpG, hp.1⟩)
  have hmain : ∀ t ∈ Ico r0 τ, f t ∈ closure C := by
    intro t ht
    obtain ⟨M, ⟨hMo, hM⟩, htM⟩ := hPu (mem_image_of_mem f ht)
    rw [_root_.mem_closure_iff]
    intro o ho hto
    obtain ⟨p, hp, hpG⟩ := _root_.mem_closure_iff.1 (hcl _ (mem_image_of_mem f ht)) (o ∩ M)
      (ho.inter hMo) ⟨hto, htM⟩
    exact ⟨p, hp.1, hM ⟨hpG, hp.2⟩⟩
  intro t ht
  have h := (show MapsTo f (Ico r0 τ) (closure C) from hmain).closure hf
  rw [closure_Ico hr.ne, closure_closure] at h
  exact h ht

/-! ### Inside one component of the gap -/

theorem cell_arc {a c : Passage} (htw : TwoWalls a c) {f : ℝ → ℂ} (hf : Continuous f) {x : ℂ}
    (hx : x ∈ upSet a.pos ∩ downSet c.pos) {s t : ℝ} (hst : s ≤ t)
    (hs : f s ∈ connectedComponentIn (upSet a.pos ∩ downSet c.pos) x)
    (hmem : ∀ r ∈ Icc s t,
      f r ∈ closure (connectedComponentIn (upSet a.pos ∩ downSet c.pos) x))
    {E : Set ℂ} (hE : IsClosed E) (hav : ∀ r ∈ Icc s t, f r ∉ E) :
    Joined' (fun w => w = f t ∨
      (w ∈ connectedComponentIn (upSet a.pos ∩ downSet c.pos) x ∧ w ∉ E)) (f s) (f t) := by
  have pa := properLine_of_line htw.1
  have pc := properLine_of_line htw.2.1
  set G := upSet a.pos ∩ downSet c.pos with hG
  set C := connectedComponentIn G x with hC
  obtain ⟨u₁, u₂, v₁, v₂, e, hxc⟩ := exists_exc2 htw (z := x) hx
  obtain ⟨cu, cv, h, σ, P⟩ := exists_cellParam2 e htw
  obtain ⟨hopen, hpre, -, -, hfr⟩ := cell_props2 e htw
  set K := cell a c u₁ u₂ v₁ v₂ with hK
  have hKd : K ⊆ diamond := cell_diamond e
  have hCG : C ⊆ G := connectedComponentIn_subset _ _
  have hCp : IsPreconnected (dia '' C) :=
    isPreconnected_connectedComponentIn.image _ continuous_dia.continuousOn
  have hCK : dia '' C ⊆ K := by
    have hsplit : dia '' C ⊆ K ∪ (closure K)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      by_cases h1 : dia w ∈ closure K
      · rw [closure_eq_self_union_frontier, hfr] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        rcases (loop_mem_diamond_or e h1).2 (dia_mem w) with ⟨z, hz, e'⟩ | ⟨z, hz, e'⟩
        · cases dia_injective e'
          have : w ∈ (range a.pos)ᶜ := by
            rw [← pa.sides.2.2.2.1]; exact Or.inl (hCG hw).1
          exact absurd hz this
        · cases dia_injective e'
          have : w ∈ (range c.pos)ᶜ := by
            rw [← pc.sides.2.2.2.1]; exact Or.inr (hCG hw).2
          exact absurd hz this
      · exact Or.inr h1
    exact hCp.subset_left_of_subset_union hopen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsplit
      ⟨dia x, mem_image_of_mem dia (mem_connectedComponentIn hx), hxc⟩
  have hKC : diaInv '' K ⊆ C := by
    have h1 : IsPreconnected (diaInv '' K) := hpre.image _ (continuousOn_diaInv.mono hKd)
    refine h1.subset_connectedComponentIn ⟨dia x, hxc, diaInv_dia x⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨⟨z, hz, ez⟩, ⟨z', hz', ez'⟩⟩ := cell_gap2 e htw hw
    refine ⟨?_, ?_⟩
    · rw [← ez, diaInv_dia]; exact hz
    · rw [← ez', diaInv_dia]; exact hz'
  have hcl : closure K = h '' closedBall 0 1 := by
    rw [closure_eq_self_union_frontier, hfr, P.image_closed]
  have hfK : ∀ r ∈ Icc s t, dia (f r) ∈ h '' closedBall 0 1 := by
    intro r hr
    rw [← hcl]
    have h1 : dia (f r) ∈ closure (dia '' C) :=
      image_closure_subset_closure_image continuous_dia (mem_image_of_mem dia (hmem r hr))
    exact closure_mono hCK h1
  set hi := Function.invFunOn h (closedBall 0 1) with hhi
  have hic : ContinuousOn hi (h '' closedBall 0 1) :=
    continuousOn_invFunOn_compact (isCompact_closedBall _ _) P.cont P.inj
  set q : ℝ → ℂ := fun r => hi (dia (f (s + r * (t - s)))) with hq
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, s + r * (t - s) ∈ Icc s t := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hqc : ContinuousOn q (Icc 0 1) :=
    hic.comp (continuous_dia.comp (hf.comp
      (by fun_prop : Continuous fun r : ℝ => s + r * (t - s)))).continuousOn
      (fun r hr => hfK _ (hm r hr))
  have hqm : ∀ r ∈ Icc (0 : ℝ) 1, q r ∈ closedBall (0 : ℂ) 1 := fun r hr =>
    Function.invFunOn_mem (hfK _ (hm r hr))
  have hqe : ∀ r ∈ Icc (0 : ℝ) 1, h (q r) = dia (f (s + r * (t - s))) := fun r hr =>
    Function.invFunOn_eq (hfK _ (hm r hr))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : h (q 0) = dia (f s) := by simpa using hqe 0 h01
  have e1 : h (q 1) = dia (f t) := by simpa using hqe 1 h11
  have hq0 : q 0 ∈ ball (0 : ℂ) 1 := by
    have h1 : dia (f s) ∈ h '' ball 0 1 := by
      rw [P.image_open]; exact hCK (mem_image_of_mem dia hs)
    obtain ⟨b, hb, eb⟩ := h1
    have : b = q 0 := P.inj (ball_subset_closedBall hb) (hqm 0 h01) (eb.trans e0.symm)
    exact this ▸ hb
  set F : Set ℂ := closedBall 0 1 ∩ h ⁻¹' closure (dia '' E) with hF
  have hFc : IsClosed F := P.cont.preimage_isClosed_of_isClosed isClosed_closedBall
    isClosed_closure
  have hFE : ∀ w : ℂ, dia w ∈ closure (dia '' E) → w ∈ E := by
    intro w hw
    have h1 : diaInv (dia w) ∈ closure (diaInv '' (dia '' E)) := by
      have hcw : ContinuousWithinAt diaInv (dia '' E) (dia w) :=
        (continuousOn_diaInv.continuousAt
          (isOpen_diamond.mem_nhds (dia_mem w))).continuousWithinAt
      exact hcw.mem_closure_image hw
    rwa [diaInv_dia, image_image, show (fun v => diaInv (dia v)) = id from
      funext diaInv_dia, image_id, hE.closure_eq] at h1
  have hqF : ∀ r ∈ Icc (0 : ℝ) 1, q r ∉ F := by
    intro r hr hmem'
    exact hav _ (hm r hr) (hFE _ (hqe r hr ▸ hmem'.2))
  rcases disc_arc hqc hqm hq0 hFc hqF with h1 | ⟨τ, hτ, hτP⟩
  · left
    exact dia_injective (by rw [← e0, ← e1, h1])
  by_cases hne : f s = f t
  · exact Or.inl hne
  have hτm : ∀ r ∈ Icc (0 : ℝ) 1, τ r ∈ closedBall (0 : ℂ) 1 := by
    intro r hr
    rcases hτP _ (mem_image_of_mem τ hr) with h2 | h2
    · rw [h2]; exact hqm 1 h11
    · exact ball_subset_closedBall h2.1
  have hτd : ∀ r ∈ Icc (0 : ℝ) 1, h (τ r) ∈ diamond := by
    intro r hr
    rcases hτP _ (mem_image_of_mem τ hr) with h2 | h2
    · rw [h2, e1]; exact dia_mem _
    · exact hKd (P.image_open.subset (mem_image_of_mem h h2.1))
  refine Or.inr ⟨fun r => diaInv (h (τ r)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact continuousOn_diaInv.comp (P.cont.comp hτ.1 hτm) hτd
  · intro r hr r' hr' hrr
    have h2 : h (τ r) = h (τ r') := by
      rw [← dia_diaInv (hτd r hr), ← dia_diaInv (hτd r' hr')]
      exact congrArg dia hrr
    exact hτ.2.1 hr hr' (P.inj (hτm r hr) (hτm r' hr') h2)
  · show diaInv (h (τ 0)) = f s
    rw [hτ.2.2.1, e0, diaInv_dia]
  · show diaInv (h (τ 1)) = f t
    rw [hτ.2.2.2, e1, diaInv_dia]
  · rintro _ ⟨r, hr, rfl⟩
    rcases hτP _ (mem_image_of_mem τ hr) with h2 | ⟨h2, h3⟩
    · left
      show diaInv (h (τ r)) = f t
      rw [h2, e1, diaInv_dia]
    · have h4 : h (τ r) ∈ K := P.image_open.subset (mem_image_of_mem h h2)
      refine Or.inr ⟨hKC (mem_image_of_mem _ h4), fun hmemE => h3 ?_⟩
      refine ⟨ball_subset_closedBall h2, subset_closure ⟨_, hmemE, dia_diaInv (hKd h4)⟩⟩

/-! ### The two end pieces -/

/-- A path that is an arc on each interval. -/
theorem isArc_path {f : ℝ → ℂ} (hf : Continuous f) (hi : Function.Injective f) {s t : ℝ}
    (hst : s < t) : IsArcFrom (fun r => f (s + r * (t - s))) (f s) (f t) ∧
      arc (fun r => f (s + r * (t - s))) ⊆ f '' Icc s t := by
  refine ⟨⟨(hf.comp (by fun_prop : Continuous fun r : ℝ => s + r * (t - s))).continuousOn, ?_,
    by simp, by ring_nf⟩, ?_⟩
  · intro r _ r' _ h
    have h2 : (r - r') * (t - s) = 0 := by have := hi h; linarith
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, rfl⟩

theorem joined_path {f : ℝ → ℂ} (hf : Continuous f) (hi : Function.Injective f) {s t : ℝ}
    (hst : s < t) {P : ℂ → Prop} (hP : ∀ r ∈ Icc s t, P (f r)) : Joined' P (f s) (f t) := by
  obtain ⟨h1, h2⟩ := isArc_path hf hi hst
  refine Or.inr ⟨_, h1, fun w hw => ?_⟩
  obtain ⟨r, hr, rfl⟩ := h2 hw
  exact hP r hr

/-- The first end piece: from a point of the gap along the path up to its first contact. -/
theorem end_piece {a c : Passage} (htw : TwoWalls a c) {f : ℝ → ℂ} (hf : Continuous f)
    (hi : Function.Injective f) {r0 τ : ℝ} (hr : r0 < τ)
    (hx : f r0 ∈ upSet a.pos ∩ downSet c.pos)
    (ha : ∀ t ∈ Ico r0 τ, f t ∈ upSet a.pos ∨ f t ∈ range a.pos)
    (hc : ∀ t ∈ Ico r0 τ, f t ∈ downSet c.pos ∨ f t ∈ range c.pos)
    (hz : ∀ t ∈ Ico r0 τ, ¬(f t ∈ range a.pos ∧ f t ∈ range c.pos))
    {E : Set ℂ} (hE : IsClosed E) (hav : ∀ r ∈ Ioc r0 τ, f r ∉ E) :
    Joined' (fun w => (w = f τ ∨ w ∈ upSet a.pos ∩ downSet c.pos) ∧ (w ∈ E → w = f r0))
      (f r0) (f τ) := by
  have pa := properLine_of_line htw.1
  have pc := properLine_of_line htw.2.1
  set G := upSet a.pos ∩ downSet c.pos with hG
  have hGo : IsOpen G := pa.sides'.1.inter pc.sides'.2.1
  set C := connectedComponentIn G (f r0) with hC
  have hCo : IsOpen C := hGo.connectedComponentIn
  have hCG : C ⊆ G := connectedComponentIn_subset _ _
  have hmem := walk htw hf hr hx ha hc hz
  obtain ⟨η, hη, hηC⟩ := Metric.isOpen_iff.1 (hCo.preimage hf) r0 (mem_connectedComponentIn hx)
  set η' : ℝ := min (η / 2) ((τ - r0) / 2) with hη'
  have hη'0 : 0 < η' := lt_min (by linarith) (by linarith)
  have hη'τ : r0 + η' < τ := by
    have := min_le_right (η / 2) ((τ - r0) / 2)
    linarith
  have hfirst : ∀ r ∈ Icc r0 (r0 + η'), f r ∈ C := by
    intro r hr'
    refine hηC (mem_ball.2 ?_)
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr'.1])]
    have := min_le_left (η / 2) ((τ - r0) / 2)
    linarith [hr'.2]
  have h1 : Joined' (fun w => (w = f τ ∨ w ∈ G) ∧ (w ∈ E → w = f r0)) (f r0) (f (r0 + η')) := by
    refine joined_path hf hi (by linarith) fun r hr' => ?_
    refine ⟨Or.inr (hCG (hfirst r hr')), fun h => ?_⟩
    rcases hr'.1.eq_or_lt with h2 | h2
    · rw [← h2]
    · exact absurd h (hav r ⟨h2, hr'.2.trans hη'τ.le⟩)
  have hsub : Icc (r0 + η') τ ⊆ Ioc r0 τ := fun r hr' => ⟨by linarith [hr'.1], hr'.2⟩
  have h2 := cell_arc htw hf hx hη'τ.le (hfirst _ ⟨by linarith, le_rfl⟩)
    (fun r hr' => hmem r (Ioc_subset_Icc_self (hsub hr'))) hE (fun r hr' => hav r (hsub hr'))
  refine h1.trans (h2.mono fun w hw => ?_)
  rcases hw with hw | ⟨hwC, hwE⟩
  · exact ⟨Or.inl hw, fun h => absurd (hw ▸ h) (hav τ ⟨hr, le_rfl⟩)⟩
  · exact ⟨Or.inr (hCG hwC), fun h => absurd h hwE⟩

/-! ### The middle piece, along the upper wall -/

/-- Along a centre arc, the part beyond a contact lies on the side of a separating pair of open
sets on which the wall lies. -/
theorem centre_side {a c : Passage} {γ : ℝ → ℂ} {s₀ s₁ : ℝ}
    (hγ : ContinuousOn γ (Icc s₀ s₁))
    (hon : ∀ s ∈ Icc s₀ s₁, c.pos s ∈ range a.pos → γ s = c.pos s)
    (hoff : ∀ s ∈ Icc s₀ s₁, c.pos s ∉ range a.pos → γ s ∈ upSet a.pos ∩ downSet c.pos)
    (hc : Continuous c.pos) (ha : IsClosed (range a.pos))
    (h0 : c.pos s₀ ∈ range a.pos) (h1 : c.pos s₁ ∈ range a.pos)
    {V W : Set ℂ} (hV : IsOpen V) (hW : IsOpen W) (hd : Disjoint V W)
    (hG : upSet a.pos ∩ downSet c.pos ⊆ V ∪ W) :
    ((∀ s ∈ Ioc s₀ s₁, c.pos s ∈ W) → ∀ s ∈ Ioc s₀ s₁, γ s ∈ W) ∧
      ((∀ s ∈ Ico s₀ s₁, c.pos s ∈ V) → ∀ s ∈ Ico s₀ s₁, γ s ∈ V) := by
  set K : Set ℝ := Icc s₀ s₁ ∩ c.pos ⁻¹' range a.pos with hK
  have hKc : IsClosed K := isClosed_Icc.inter (ha.preimage hc)
  have gap : ∀ s ∈ Icc s₀ s₁, c.pos s ∉ range a.pos → ∃ u₁ ∈ K, ∃ u₂ ∈ K, u₁ < s ∧ s < u₂ ∧
      ∀ r ∈ Ioo u₁ u₂, γ r ∈ upSet a.pos ∩ downSet c.pos := by
    intro s hs hsa
    have hne1 : (K ∩ Iic s).Nonempty := ⟨s₀, ⟨⟨le_rfl, hs.1.trans hs.2⟩, h0⟩, hs.1⟩
    have hne2 : (K ∩ Ici s).Nonempty := ⟨s₁, ⟨⟨hs.1.trans hs.2, le_rfl⟩, h1⟩, hs.2⟩
    have hb1 : BddAbove (K ∩ Iic s) := ⟨s, fun r hr => hr.2⟩
    have hb2 : BddBelow (K ∩ Ici s) := ⟨s, fun r hr => hr.2⟩
    have m1 := (hKc.inter isClosed_Iic).csSup_mem hne1 hb1
    have m2 := (hKc.inter isClosed_Ici).csInf_mem hne2 hb2
    set u₁ := sSup (K ∩ Iic s)
    set u₂ := sInf (K ∩ Ici s)
    have l1 : u₁ < s := lt_of_le_of_ne m1.2 fun h => hsa (h ▸ m1.1.2)
    have l2 : s < u₂ := lt_of_le_of_ne m2.2 fun h => hsa (h ▸ m2.1.2)
    refine ⟨u₁, m1.1, u₂, m2.1, l1, l2, fun r hr => ?_⟩
    have hrI : r ∈ Icc s₀ s₁ := ⟨m1.1.1.1.trans hr.1.le, hr.2.le.trans m2.1.1.2⟩
    refine hoff r hrI fun hra => ?_
    rcases le_total r s with h | h
    · exact absurd (le_csSup hb1 ⟨⟨hrI, hra⟩, h⟩) (not_le.2 hr.1)
    · exact absurd (csInf_le hb2 ⟨⟨hrI, hra⟩, h⟩) (not_le.2 hr.2)
  constructor
  · intro hcW s hs
    have hsI : s ∈ Icc s₀ s₁ := Ioc_subset_Icc_self hs
    by_cases hsa : c.pos s ∈ range a.pos
    · rw [hon s hsI hsa]; exact hcW s hs
    obtain ⟨u₁, k1, u₂, k2, l1, l2, hin⟩ := gap s hsI hsa
    have hsub : Ioc u₁ u₂ ⊆ Icc s₀ s₁ := fun r hr =>
      ⟨k1.1.1.trans hr.1.le, hr.2.trans k2.1.2⟩
    have hu2 : γ u₂ ∈ W := by
      rw [hon u₂ k2.1 k2.2]
      exact hcW u₂ ⟨lt_of_le_of_lt hs.1.le l2, k2.1.2⟩
    have hP : IsPreconnected (γ '' Ioc u₁ u₂) := isPreconnected_Ioc.image _ (hγ.mono hsub)
    have hPVW : γ '' Ioc u₁ u₂ ⊆ V ∪ W := by
      rintro _ ⟨r, hr, rfl⟩
      rcases hr.2.eq_or_lt with h | h
      · exact Or.inr (h ▸ hu2)
      · exact hG (hin r ⟨hr.1, h⟩)
    exact hP.subset_right_of_subset_union hV hW hd hPVW
      ⟨γ u₂, mem_image_of_mem γ ⟨l1.trans l2, le_rfl⟩, hu2⟩ (mem_image_of_mem γ ⟨l1, l2.le⟩)
  · intro hcV s hs
    have hsI : s ∈ Icc s₀ s₁ := Ico_subset_Icc_self hs
    by_cases hsa : c.pos s ∈ range a.pos
    · rw [hon s hsI hsa]; exact hcV s hs
    obtain ⟨u₁, k1, u₂, k2, l1, l2, hin⟩ := gap s hsI hsa
    have hsub : Ico u₁ u₂ ⊆ Icc s₀ s₁ := fun r hr =>
      ⟨k1.1.1.trans hr.1, hr.2.le.trans k2.1.2⟩
    have hu1 : γ u₁ ∈ V := by
      rw [hon u₁ k1.1 k1.2]
      exact hcV u₁ ⟨k1.1.1, l1.trans hs.2⟩
    have hP : IsPreconnected (γ '' Ico u₁ u₂) := isPreconnected_Ico.image _ (hγ.mono hsub)
    have hPVW : γ '' Ico u₁ u₂ ⊆ V ∪ W := by
      rintro _ ⟨r, hr, rfl⟩
      rcases hr.1.eq_or_lt with h | h
      · exact Or.inl (h ▸ hu1)
      · exact hG (hin r ⟨h, hr.2⟩)
    exact hP.subset_left_of_subset_union hV hW hd hPVW
      ⟨γ u₁, mem_image_of_mem γ ⟨le_rfl, l1.trans l2⟩, hu1⟩ (mem_image_of_mem γ ⟨l1.le, l2⟩)

/-! ### The tool -/

theorem tool {a c : Passage} (htw : TwoWalls a c) {f : ℝ → ℂ} (hf : ProperLine f)
    (h1 : Disjoint (range f) (downSet a.pos)) (h2 : Disjoint (range f) (upSet c.pos))
    {r0 r1 : ℝ} (hr : r0 < r1) (hx : f r0 ∈ upSet a.pos ∩ downSet c.pos)
    (hy : f r1 ∈ upSet a.pos ∩ downSet c.pos) :
    ∃ γ : ℝ → ℂ, IsArcFrom γ (f r0) (f r1) ∧ ∀ z ∈ arc γ,
      (z ∈ upSet a.pos ∩ downSet c.pos ∨ (z ∈ range a.pos ∧ z ∈ range c.pos)) ∧
        (z ∈ f '' (Iic r0 ∪ Ici r1) → z = f r0 ∨ z = f r1) := by
  have pa := properLine_of_line htw.1
  have pc := properLine_of_line htw.2.1
  set G := upSet a.pos ∩ downSet c.pos with hG
  have hGo : IsOpen G := pa.sides'.1.inter pc.sides'.2.1
  have hac : IsClosed (range a.pos) := by
    rw [← isOpen_compl_iff, ← pa.sides.2.2.2.1]; exact pa.sides.1.union pa.sides.2.1
  have hcc : IsClosed (range c.pos) := by
    rw [← isOpen_compl_iff, ← pc.sides.2.2.2.1]; exact pc.sides.1.union pc.sides.2.1
  have hfa : ∀ t, f t ∈ upSet a.pos ∨ f t ∈ range a.pos := by
    intro t
    by_cases h : f t ∈ range a.pos
    · exact Or.inr h
    rw [← mem_compl_iff, ← pa.sides.2.2.2.1] at h
    exact Or.inl (h.resolve_right fun hd => disjoint_left.1 h1 (mem_range_self t) hd)
  have hfc : ∀ t, f t ∈ downSet c.pos ∨ f t ∈ range c.pos := by
    intro t
    by_cases h : f t ∈ range c.pos
    · exact Or.inr h
    rw [← mem_compl_iff, ← pc.sides.2.2.2.1] at h
    exact Or.inl (h.resolve_left fun hu => disjoint_left.1 h2 (mem_range_self t) hu)
  have hfcl : IsClosed (range f) := by
    rw [← isOpen_compl_iff, ← hf.sides.2.2.2.1]; exact hf.sides.1.union hf.sides.2.1
  set E : Set ℂ := f '' (Iic r0 ∪ Ici r1) with hE
  have hEc : IsClosed E :=
    (IsClosedEmbedding.mk (proper_embedding hf) hfcl).isClosedMap _
      (isClosed_Iic.union isClosed_Ici)
  have hEmem : ∀ r, f r ∈ E → r ≤ r0 ∨ r1 ≤ r := by
    rintro r ⟨r', hr', h⟩
    exact hf.inj h ▸ hr'
  set Q : ℂ → Prop := fun z => (z ∈ G ∨ (z ∈ range a.pos ∧ z ∈ range c.pos)) ∧
    (z ∈ E → z = f r0 ∨ z = f r1) with hQ
  suffices h : Joined' Q (f r0) (f r1) by
    rcases h with h | h
    · exact absurd (hf.inj h) hr.ne
    · exact h
  set T : Set ℝ := Icc r0 r1 ∩ f ⁻¹' (range a.pos ∩ range c.pos) with hT
  have hTc : IsClosed T := isClosed_Icc.inter ((hac.inter hcc).preimage hf.cont)
  have hnotG : ∀ z ∈ G, ¬(z ∈ range a.pos ∧ z ∈ range c.pos) := by
    intro z hz h
    have : z ∈ (range a.pos)ᶜ := by rw [← pa.sides.2.2.2.1]; exact Or.inl hz.1
    exact this h.1
  have hfree : ∀ t ∈ Icc r0 r1, t ∉ T → ¬(f t ∈ range a.pos ∧ f t ∈ range c.pos) :=
    fun t ht h hh => h ⟨ht, hh⟩
  rcases T.eq_empty_or_nonempty with h0 | hne
  · -- no contact: one component of the gap
    have hz : ∀ t ∈ Ico r0 r1, ¬(f t ∈ range a.pos ∧ f t ∈ range c.pos) := fun t ht =>
      hfree t (Ico_subset_Icc_self ht) (by rw [h0]; exact notMem_empty t)
    have hmem := walk htw hf.cont hr hx (fun t _ => hfa t) (fun t _ => hfc t) hz
    set C := connectedComponentIn G (f r0) with hC
    have hCo : IsOpen C := hGo.connectedComponentIn
    have hCG : C ⊆ G := connectedComponentIn_subset _ _
    set C' := connectedComponentIn G (f r1) with hC'
    have hC'o : IsOpen C' := hGo.connectedComponentIn
    have hC'G : C' ⊆ G := connectedComponentIn_subset _ _
    obtain ⟨η, hη, hηC⟩ := Metric.isOpen_iff.1 (hCo.preimage hf.cont) r0
      (mem_connectedComponentIn hx)
    obtain ⟨θ, hθ, hθC⟩ := Metric.isOpen_iff.1 (hC'o.preimage hf.cont) r1
      (mem_connectedComponentIn hy)
    set η' : ℝ := min (min (η / 2) (θ / 2)) ((r1 - r0) / 3) with hη'
    have hη'0 : 0 < η' := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have m1 : η' ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : η' ≤ θ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : η' ≤ (r1 - r0) / 3 := min_le_right _ _
    have hfirst : ∀ r ∈ Icc r0 (r0 + η'), f r ∈ C := by
      intro r hr'
      refine hηC (mem_ball.2 ?_)
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hr'.1])]
      linarith [hr'.2]
    have hlast : ∀ r ∈ Icc (r1 - η') r1, f r ∈ C' := by
      intro r hr'
      refine hθC (mem_ball.2 ?_)
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hr'.2])]
      linarith [hr'.1]
    have hCC : C' = C := by
      have hw : f (r1 - η') ∈ C' := hlast _ ⟨le_rfl, by linarith⟩
      have hcl := hmem (r1 - η') ⟨by linarith, by linarith⟩
      obtain ⟨p, hp', hp⟩ := _root_.mem_closure_iff.1 hcl C' hC'o hw
      exact (connectedComponentIn_eq hp').trans (connectedComponentIn_eq hp).symm
    have q1 : Joined' Q (f r0) (f (r0 + η')) := by
      refine joined_path hf.cont hf.inj (by linarith) fun r hr' => ?_
      refine ⟨Or.inl (hCG (hfirst r hr')), fun h => ?_⟩
      rcases hEmem r h with h3 | h3
      · exact Or.inl (by rw [le_antisymm h3 hr'.1])
      · linarith [hr'.2]
    have q3 : Joined' Q (f (r1 - η')) (f r1) := by
      refine joined_path hf.cont hf.inj (by linarith) fun r hr' => ?_
      refine ⟨Or.inl (hC'G (hlast r hr')), fun h => ?_⟩
      rcases hEmem r h with h3 | h3
      · linarith [hr'.1]
      · exact Or.inr (by rw [le_antisymm hr'.2 h3])
    have hav : ∀ r ∈ Icc (r0 + η') (r1 - η'), f r ∉ E := by
      intro r hr' h
      rcases hEmem r h with h3 | h3
      · linarith [hr'.1]
      · linarith [hr'.2]
    have q2 := cell_arc htw hf.cont hx (s := r0 + η') (t := r1 - η') (by linarith)
      (hfirst _ ⟨by linarith, le_rfl⟩)
      (fun r hr' => hmem r ⟨by linarith [hr'.1], by linarith [hr'.2]⟩) hEc hav
    refine q1.trans (Joined'.trans (q2.mono fun w hw => ?_) q3)
    rcases hw with hw | ⟨hwC, hwE⟩
    · subst hw
      refine ⟨Or.inl (hC'G (hlast _ ⟨le_rfl, by linarith⟩)), fun h => ?_⟩
      exact absurd h (hav _ ⟨by linarith, le_rfl⟩)
    · exact ⟨Or.inl (hCG hwC), fun h => absurd h hwE⟩
  · have hbb : BddBelow T := ⟨r0, fun t ht => ht.1.1⟩
    have hba : BddAbove T := ⟨r1, fun t ht => ht.1.2⟩
    have m1 := hTc.csInf_mem hne hbb
    have m2 := hTc.csSup_mem hne hba
    set τ₁ := sInf T with hτ₁
    set τ₂ := sSup T with hτ₂
    have h12 : τ₁ ≤ τ₂ := le_csSup hba m1
    have l1 : r0 < τ₁ := lt_of_le_of_ne m1.1.1 fun h => hnotG _ hx (h ▸ m1.2)
    have l2 : τ₂ < r1 := lt_of_le_of_ne m2.1.2 fun h => hnotG _ hy (h ▸ m2.2)
    have hnE : ∀ t, r0 < t → t < r1 → f t ∉ E := by
      intro t t0 t1 h
      rcases hEmem t h with h3 | h3 <;> linarith
    have q1 : Joined' Q (f r0) (f τ₁) := by
      refine (end_piece htw hf.cont hf.inj l1 hx (fun t _ => hfa t) (fun t _ => hfc t)
        (fun t ht => hfree t ⟨ht.1, ht.2.le.trans (h12.trans l2.le)⟩
          fun h => absurd (csInf_le hbb h) (not_le.2 ht.2))
        hEc (fun t ht => hnE t ht.1 (ht.2.trans_lt (h12.trans_lt l2)))).mono fun w hw => ?_
      refine ⟨?_, fun h => Or.inl (hw.2 h)⟩
      rcases hw.1 with h | h
      · exact Or.inr (h ▸ m1.2)
      · exact Or.inl h
    have q3 : Joined' Q (f τ₂) (f r1) := by
      -- the same along the reversed path
      set g : ℝ → ℂ := fun t => f (-t) with hg
      have hgc : Continuous g := hf.cont.comp continuous_neg
      have hgi : Function.Injective g := hf.inj.comp neg_injective
      have hgr : g (-r1) = f r1 := by simp [hg]
      have hgt : g (-τ₂) = f τ₂ := by simp [hg]
      have q := end_piece htw hgc hgi (r0 := -r1) (τ := -τ₂) (by linarith) (hgr ▸ hy)
        (fun t _ => hfa (-t)) (fun t _ => hfc (-t))
        (fun t ht => hfree (-t) ⟨by linarith [ht.2, m2.1.1], by linarith [ht.1]⟩
          fun h => absurd (le_csSup hba h) (not_le.2 (by linarith [ht.2])))
        hEc (fun t ht => hnE (-t) (by linarith [ht.2, h12, l1]) (by linarith [ht.1]))
      rw [hgr, hgt] at q
      have q' : Joined' Q (f r1) (f τ₂) := q.mono fun w hw => by
        refine ⟨?_, fun h => Or.inr (hw.2 h)⟩
        rcases hw.1 with h | h
        · exact Or.inr (h ▸ m2.2)
        · exact Or.inl h
      rcases q' with h | ⟨σ, hσ, hσQ⟩
      · exact Or.inl h.symm
      refine Or.inr ⟨fun t => σ (1 - t), ⟨hσ.1.comp
        (by fun_prop : Continuous fun t : ℝ => 1 - t).continuousOn
        (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩), ?_, ?_, ?_⟩, ?_⟩
      · intro s hs t ht h
        have := hσ.2.1 ⟨by linarith [hs.2], by linarith [hs.1]⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ h
        linarith
      · simp [hσ.2.2.2]
      · simp [hσ.2.2.1]
      · rintro _ ⟨t, ht, rfl⟩
        exact hσQ _ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    refine q1.trans (Joined'.trans ?_ q3)
    by_cases hz : f τ₁ = f τ₂
    · exact Or.inl hz
    have h12' : τ₁ < τ₂ := lt_of_le_of_ne h12 fun h => hz (by rw [h])
    obtain ⟨⟨t₀, ht₀⟩, ⟨s₀, hs₀⟩⟩ := m1.2
    obtain ⟨⟨t₁, ht₁⟩, ⟨s₁, hs₁⟩⟩ := m2.2
    obtain ⟨V, W, hVo, hWo, hVW, hGVW, hcut⟩ := exists_pin_cut2 htw m1.2.1 m1.2.2
    obtain ⟨V', W', hV'o, hW'o, hVW', hGVW', hcut'⟩ := exists_pin_cut2 htw m2.2.1 m2.2.2
    have hca : Disjoint (range c.pos) (downSet a.pos) :=
      (IGBlueprint.Lib.N29_1.ProperLine.disjoint_closure_up pa).symm.mono_left htw.2.2
    have hcc' : Disjoint (range c.pos) (upSet c.pos) := by
      refine disjoint_left.2 fun z hz hu => ?_
      have : z ∈ (range c.pos)ᶜ := by rw [← pc.sides.2.2.2.1]; exact Or.inl hu
      exact this hz
    have c1 := hcut c.pos pc hca hcc' s₀ hs₀
    have c2 := hcut' c.pos pc hca hcc' s₁ hs₁
    have d1 := hcut f hf h1 h2 τ₁ rfl
    have d2 := hcut' f hf h1 h2 τ₂ rfl
    have hs : s₀ < s₁ := by
      have hW : f τ₂ ∈ W := d1.2 τ₂ h12'
      rcases lt_trichotomy s₀ s₁ with h | h | h
      · exact h
      · exact absurd (by rw [← hs₀, ← hs₁, h]) hz
      · exact absurd hW (disjoint_left.1 hVW (hs₁ ▸ c1.1 s₁ h))
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z ∈ c.pos '' Icc s₀ s₁ ∪ a.pos '' uIcc t₀ t₁, ‖z‖ ≤ M :=
      ((isCompact_Icc.image pc.cont).union (isCompact_uIcc.image pa.cont)).isBounded.exists_norm_le
    obtain ⟨γ, hγc, hγi, hon, hoff⟩ := exists_centre htw hs.le (t₀ := t₀) (t₁ := t₁)
      (ht₀.trans hs₀.symm) (ht₁.trans hs₁.symm) (α := -M) (β := M) (fun z hz => by
        have h3 : ‖z‖ ≤ M := hM z (hz.imp_right fun h => image_mono Icc_subset_uIcc h)
        exact abs_le.1 ((Complex.abs_re_le_norm z).trans h3))
    have hsa : c.pos s₀ ∈ range a.pos := ⟨t₀, ht₀.trans hs₀.symm⟩
    have hsb : c.pos s₁ ∈ range a.pos := ⟨t₁, ht₁.trans hs₁.symm⟩
    have hoff' : ∀ s ∈ Icc s₀ s₁, c.pos s ∉ range a.pos → γ s ∈ upSet a.pos ∩ downSet c.pos :=
      fun s hs h => (hoff s hs h).1
    have g1 := (centre_side hγc hon hoff' pc.cont hac hsa hsb hVo hWo hVW hGVW).1
      (fun s hs => c1.2 s hs.1)
    have g2 := (centre_side hγc hon hoff' pc.cont hac hsa hsb hV'o hW'o hVW' hGVW').2
      (fun s hs => c2.1 s hs.2)
    have e0 : γ s₀ = f τ₁ := by rw [hon s₀ ⟨le_rfl, hs.le⟩ hsa, hs₀]
    have e1 : γ s₁ = f τ₂ := by rw [hon s₁ ⟨hs.le, le_rfl⟩ hsb, hs₁]
    have hm : ∀ r ∈ Icc (0 : ℝ) 1, s₀ + r * (s₁ - s₀) ∈ Icc s₀ s₁ := fun r hr =>
      ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    refine Or.inr ⟨fun r => γ (s₀ + r * (s₁ - s₀)), ⟨hγc.comp
      (by fun_prop : Continuous fun r : ℝ => s₀ + r * (s₁ - s₀)).continuousOn hm, ?_, ?_, ?_⟩, ?_⟩
    · intro r hr r' hr' h
      have := hγi (hm r hr) (hm r' hr') h
      have h3 : (r - r') * (s₁ - s₀) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
    · simp [e0]
    · simp [e1]
    · rintro _ ⟨r, hr, rfl⟩
      have hsI := hm r hr
      set s := s₀ + r * (s₁ - s₀) with hsdef
      refine ⟨?_, fun hmemE => ?_⟩
      · show γ s ∈ G ∨ (γ s ∈ range a.pos ∧ γ s ∈ range c.pos)
        by_cases h : c.pos s ∈ range a.pos
        · exact Or.inr (by rw [hon s hsI h]; exact ⟨h, mem_range_self s⟩)
        · exact Or.inl (hoff' s hsI h)
      exfalso
      obtain ⟨t, ht, htz'⟩ := hmemE
      have htz : f t = γ s := htz'
      rcases ht with ht | ht
      · have hV : f t ∈ V := d1.1 t (lt_of_le_of_lt ht l1)
        rcases hsI.1.eq_or_lt with h | h
        · have h5 : f t = f τ₁ := by rw [htz, ← h, e0]
          have : t = τ₁ := hf.inj h5
          have h6 : t ≤ r0 := ht
          linarith
        · exact disjoint_left.1 hVW hV (htz ▸ g1 s ⟨h, hsI.2⟩)
      · have hW : f t ∈ W' := d2.2 t (lt_of_lt_of_le l2 ht)
        rcases hsI.2.eq_or_lt with h | h
        · have h5 : f t = f τ₂ := by rw [htz, h, e1]
          have : t = τ₂ := hf.inj h5
          have h6 : r1 ≤ t := ht
          linarith
        · exact disjoint_left.1 hVW' (htz ▸ g2 s ⟨hsI.1, h⟩) hW

end IGBlueprint.Lib.N77_4
