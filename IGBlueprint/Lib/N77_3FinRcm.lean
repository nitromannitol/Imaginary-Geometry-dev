import IGBlueprint.Lib.N77_3FinStw
import IGBlueprint.Lib.N6_4FinRestart

/-!
# Node 77.3: the restarted words correspond under an inclusion

`moved_cum`: let two fine stages form a moved pair for the inclusion `F`, and let the partial sums of the words agree
through `F` off the missing interval. Then the partial sums of the two restarted words agree up to the dilation between
the two charts, also when a sum at the tip is at most `-2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint InteractingSLE MartChar.RealFlow IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N6_4Fin

variable {F : SphereMap} {a b x k : ℝ} {W W' : ℝ → ℝ} {t s : ℝ} {A A' : Set ℂ} {Z Z' : SphereMap}

theorem rl_mono' (I : Incl F a b) : StrictMonoOn (rl F) (Ioi b) := by
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  obtain ⟨j', hj'⟩ := I.gap
  have hj0 : 0 < j := I.apos.trans hj.1
  intro x hx y hy hxy
  obtain ⟨h1, h2⟩ := up_real_gt hj0 hj.2 hx
  obtain ⟨k1, k2⟩ := up_real_gt hj0 hj.2 hy
  have k3 := (up_real_gt hj0 (hj.2.trans hx) hxy).2.1
  have hm := mid_mem hj0 I.apos hj
  have ht : lo j x ∈ Ioo (lo j b) (hi j a) := ⟨h2.1, h2.2.trans hm.2⟩
  have ht' : lo j y ∈ Ioo (lo j b) (hi j a) := ⟨k2.1, k2.2.trans hm.2⟩
  have h3 := hat_mono I hj hj' ht' hm k2.2
  simp only [hat_mid I hj', Complex.ofReal_re] at h3
  have h4 := hat_mono I hj hj' ht ht' k3
  simp only at h4
  rw [rl_formula I hj hj' h1 ht h2.2.ne, rl_formula I hj hj' k1 ht' k2.2.ne]
  have h5 : 0 < j' ^ 2 := by have := gap_pos I hj'; positivity
  have := div_lt_div_of_pos_left h5
    (show 0 < -((hat F j j' (lo j y)).re - -j') by linarith)
    (show -((hat F j j' (lo j y)).re - -j') < -((hat F j j' (lo j x)).re - -j') by linarith)
  rw [div_neg, div_neg] at this
  linarith

theorem rl_onto' (I : Incl F a b) {y y' : ℝ} (hy : b < y) (hy' : rl F y < y') : ∃ z > y, rl F z = y' := by
  obtain ⟨j', hj'⟩ := I.gap
  have hneg : ∀ z, y ≤ z → z ∉ Icc a b := fun z hz h => absurd h.2 (not_le.2 (hy.trans_le hz))
  obtain ⟨z₁, hz₁, hz₁'⟩ : ∃ z > y, y' < rl F z := by
    have h1 : Tendsto (fun z : ℝ => F (realPt z)) atTop (𝓝 pole) := by
      have h2 : Tendsto (fun z : ℝ => realPt z) atTop (𝓝[closure half] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun z => N6_4Fin.realPt_mem z⟩
        have h3 : Tendsto (fun z : ℝ => (z : ℂ)) atTop (cobounded ℂ) := by
          rw [← tendsto_norm_atTop_iff_cobounded]
          simpa using tendsto_abs_atTop_atTop
        have h4 : Tendsto pt (cobounded ℂ) (𝓝 pole) := by
          rw [← pole_nhds]
          exact tendsto_comap
        exact h4.comp h3
      have h5 := (I.cont pole N6_4Fin.pole_mem).tendsto.comp h2
      rwa [I.top] at h5
    have h6 : Tendsto (fun z : ℝ => ((rl F z : ℝ) : ℂ)) atTop (cobounded ℂ) := by
      rw [← pole_nhds]
      refine tendsto_comap_iff.2 (h1.congr' ?_)
      filter_upwards [eventually_ge_atTop y] with z hz
      exact rl_spec I (hneg z hz)
    have h7 : Tendsto (fun z : ℝ => |rl F z|) atTop atTop := by
      have := tendsto_norm_atTop_iff_cobounded.2 h6
      simpa using this
    obtain ⟨z, hz, hz'⟩ := ((h7.eventually_gt_atTop y').and (eventually_gt_atTop y)).exists
    refine ⟨z, hz', ?_⟩
    rwa [abs_of_pos ((gap_pos I hj').trans (rl_gt I hj' (hy.trans hz')))] at hz
  have hsub : Icc y z₁ ⊆ (Icc a b)ᶜ := fun z hz => hneg z hz.1
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hz₁.le ((Moved.rl_cont I).mono hsub) ⟨hy'.le, hz₁'.le⟩
  refine ⟨z, lt_of_le_of_ne hz.1 fun h => ?_, he⟩
  rw [← h] at he
  exact hy'.ne he

theorem posR_mono (hW : Continuous W) (ht : 0 ≤ t) {y z : ℝ} (h : y ≤ z) : posR W t y ≤ posR W t z :=
  sub_le_sub_right (rightImg_mono_index hW ht h) _

theorem posL_mono (hW : Continuous W) (ht : 0 ≤ t) {y z : ℝ} (h : y ≤ z) : posL W t y ≤ posL W t z := by
  have : rightImg (fun s => -W s) (-z) t ≤ rightImg (fun s => -W s) (-y) t := rightImg_mono_index hW.neg ht (neg_le_neg h)
  unfold posL
  linarith

theorem posR_nonneg (hW : Continuous W) (ht : 0 ≤ t) (y : ℝ) : 0 ≤ posR W t y :=
  sub_nonneg.2 (le_rightImg hW y ht)

theorem posL_nonpos (hW : Continuous W) (ht : 0 ≤ t) (y : ℝ) : posL W t y ≤ 0 := by
  have : -W t ≤ rightImg (fun s => -W s) (-y) t := le_rightImg hW.neg (-y) ht
  unfold posL
  linarith

/-- The images of the force points beyond the landing point are dilated. -/
theorem posR_eq (M : Moved F a b x W t A Z W' s A' Z') {r : ℝ}
    (h : EqOn (Z' ∘ dilation r) (F ∘ Z) (closure half)) {y : ℝ} (hy : x < y) :
    posR W' s (rl F y) = r * posR W t y := by
  obtain ⟨j', hj'⟩ := M.I.gap
  have hyb := M.beyond.trans hy
  have hy0 := M.land.1.trans hy
  have hyi : y ∉ Icc a b := fun h => absurd h.2 (not_le.2 hyb)
  have ha := M.land.alive M.one hy
  have ha' := (M.al_iff hyi hy0.ne').2 ha
  rw [N17_2Chart.dilation_eq] at h
  have h1 := M.img_eq h hyi hy0.ne' ha
  obtain ⟨v, hv⟩ := ha
  obtain ⟨v', hv'⟩ := ha'
  have h2 := WangWu.rightImg_sub_eq_re_fwdMap M.one.cont M.one.zero M.one.pos.le hy0 hv
  have h3 := WangWu.rightImg_sub_eq_re_fwdMap M.two.cont M.two.zero M.two.pos.le
    ((gap_pos M.I hj').trans (rl_gt M.I hj' hyb)) hv'
  rw [add_zero] at h1
  exact h3.trans (h1.trans (congrArg _ h2.symm))

/-- **The restarted words correspond**, up to the dilation between the charts. -/
theorem moved_cum {w v : Word} (hw : w.ordered) (hv : v.ordered) (hf : Fit F a b w v) {c d : Stage} (hc : Fine w c)
    (hd : Fine v d) {t s : ℝ≥0} {A A' : Set ℂ} (M : Moved F a b x c.toDrive.realDriver t A (c.zipChart t)
      d.toDrive.realDriver s A' (d.zipChart s)) {r : ℝ} (hr : 0 < r)
    (h : EqOn (d.zipChart s ∘ dilation r) (F ∘ c.zipChart t) (closure half)) (e : Side) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (d.reword v s).cum e (r * ρ) = (c.reword w t).cum e ρ := by
  have hW := M.one.cont
  have hW' := M.two.cont
  have ht := M.one.pos.le
  have hs := M.two.pos.le
  have hxb := M.beyond
  have hx0 := M.land.1
  have hrr : 0 ≤ r * ρ := by positivity
  obtain ⟨j', hj'⟩ := M.I.gap
  have hxi : ∀ y, x ≤ y → y ∉ Icc a b := fun y hy h => absurd h.2 (not_le.2 (hxb.trans_le hy))
  have hni : ∀ y ≤ 0, y ∉ Icc a b := fun y hy h => absurd (M.I.apos.trans_le h.1) (not_lt.2 hy)
  have hmon : ∀ y z, x ≤ y → x ≤ z → (rl F y ≤ rl F z ↔ y ≤ z) := fun y z hy hz =>
    (rl_mono' M.I).le_iff_le (hxb.trans_le hy) (hxb.trans_le hz)
  have hmon' : ∀ y z, y ≤ 0 → z ≤ 0 → (rl F y ≤ rl F z ↔ y ≤ z) := fun y z hy hz =>
    (rl_mono M.I).le_iff_le (hy.trans_lt M.I.apos) (hz.trans_lt M.I.apos)
  have hrpos : ∀ y, x ≤ y → 0 < rl F y := fun y hy => (gap_pos M.I hj').trans (rl_gt M.I hj' (hxb.trans_le hy))
  cases e
  · -- the left side
    rw [cum_cl, cum_cl]
    show cl (d.reword v s).left _ = cl (c.reword w t).left _
    rw [reword_left hd, reword_left hc]
    set P : Set ℝ := {y | y ∈ w.marks} ∪ {y | y ≤ 0 ∧ rl F y ∈ v.marks} with hP
    have hPf : P.Finite := by
      refine (marks_finite w).union (Set.Finite.of_finite_image (f := rl F) ((marks_finite v).subset ?_)
        fun y hy z hz h => rl_inj M.I (hni y hy.1) (hni z hz.1) h)
      rintro _ ⟨y, hy, rfl⟩; exact hy.2
    set S : Set ℝ := {y ∈ P | y ≤ 0 ∧ -ρ ≤ posL c.toDrive.realDriver t y} with hS
    have hSf : S.Finite := hPf.subset fun y hy => hy.1
    have hwP : ∀ p ∈ w.left, p.1 ∈ P ∧ p.1 ≤ 0 := fun p hp =>
      ⟨.inl (mem_marks.2 (.inr (.inl ⟨p, hp, rfl⟩))), N14_1.left_nonpos hw hp⟩
    have hvP : ∀ p ∈ v.left, ∃ y ∈ P, y ≤ 0 ∧ rl F y = p.1 := fun p hp => by
      have h1 := N14_1.left_nonpos hv hp
      obtain ⟨y, hy, e⟩ : ∃ y ≤ 0, rl F y = p.1 := by
        rcases h1.lt_or_eq with h2 | h2
        · obtain ⟨z, hz, e⟩ := Moved.rl_onto M.I le_rfl (by rwa [rl_zero M.I])
          exact ⟨z, hz.le, e⟩
        · exact ⟨0, le_rfl, by rw [rl_zero M.I, h2]⟩
      exact ⟨y, .inr ⟨hy, by rw [e]; exact mem_marks.2 (.inr (.inl ⟨p, hp, rfl⟩))⟩, hy, e⟩
    have hab : ∀ {W : ℝ → ℝ} {t y q : ℝ}, Continuous W → 0 ≤ t → (|posL W t y| ≤ q ↔ -q ≤ posL W t y) := fun hW ht => by
      rw [abs_of_nonpos (posL_nonpos hW ht _), neg_le]
    have hvS : ∀ y ≤ 0, (|posL d.toDrive.realDriver s (rl F y)| ≤ r * ρ ↔ -ρ ≤ posL c.toDrive.realDriver t y) := fun y hy => by
      rw [hab hW' hs, M.posL_eq hr h hy, ← mul_neg]
      exact mul_le_mul_iff_right₀ hr
    by_cases hne : S.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := hSf.exists_minimalFor id S hne
      have hmin' : ∀ y ∈ S, y₀ ≤ y := fun y hy => by
        rcases le_total y₀ y with h1 | h1
        · exact h1
        · exact hmin hy h1
      have key : ∀ y ∈ P, y ≤ 0 → (-ρ ≤ posL c.toDrive.realDriver t y ↔ y₀ ≤ y) := fun y hy hy0 =>
        ⟨fun h1 => hmin' y ⟨hy, hy0, h1⟩, fun h1 => hy₀.2.2.trans (posL_mono hW ht h1)⟩
      have h0y := hy₀.2.1
      rw [cl_congr (r' := |rl F y₀|) (fun p hp => ?_), cl_congr (r' := |y₀|) (fun p hp => ?_)]
      · have := hf .left (-y₀) (by linarith) (by simpa [Side.sign] using hni y₀ h0y)
        rw [cum_cl, cum_cl] at this
        simpa [Side.sign, abs_of_nonpos h0y, Word.atSide, Side.select] using this
      · obtain ⟨h1, h2⟩ := hwP p hp
        rw [hab hW ht, key _ h1 h2, abs_of_nonpos h2, abs_of_nonpos h0y, neg_le_neg_iff]
      · obtain ⟨y, hy, h2, e⟩ := hvP p hp
        rw [← e, hvS y h2, key y hy h2, abs_of_nonpos (rl_nonpos M.I h2), abs_of_nonpos (rl_nonpos M.I h0y), neg_le_neg_iff,
          hmon' _ _ h0y h2]
    · have hz : ∀ (l : Marks) (q : ℝ), (∀ p ∈ l, ¬ |p.1| ≤ q) → N6_4Fin.cl l q = 0 := fun l q hl => by
        unfold N6_4Fin.cl
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        exact ite_eq_right (hl p hp)
      rw [hz, hz]
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨h1, h2⟩ := hwP q hq
        exact fun h3 => hne ⟨q.1, h1, h2, (hab hW ht).1 h3⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        obtain ⟨y, hy, h2, e⟩ := hvP q hq
        intro h3
        simp only [← e] at h3
        exact hne ⟨y, hy, h2, (hvS y h2).1 h3⟩
  · -- the right side
    rw [cum_cl, cum_cl]
    show cl (d.reword v s).right _ = cl (c.reword w t).right _
    rw [reword_right hd, reword_right hc]
    set P : Set ℝ := {x} ∪ ({y | y ∈ w.marks} ∪ {y | x ≤ y ∧ rl F y ∈ v.marks}) with hP
    have hPf : P.Finite := by
      refine (finite_singleton x).union ((marks_finite w).union (Set.Finite.of_finite_image (f := rl F)
        ((marks_finite v).subset ?_) fun y hy z hz h => rl_inj M.I (hxi y hy.1) (hxi z hz.1) h))
      rintro _ ⟨y, hy, rfl⟩; exact hy.2
    set S : Set ℝ := {y ∈ P | x ≤ y ∧ posR c.toDrive.realDriver t y ≤ ρ} with hS
    have hSf : S.Finite := hPf.subset fun y hy => hy.1
    have hx1 : ∀ y ≤ x, posR c.toDrive.realDriver t y = 0 := fun y hy => sub_eq_zero.2 ((M.land.2 y).2 hy)
    have hx2 : ∀ y ≤ rl F x, posR d.toDrive.realDriver s y = 0 := fun y hy => sub_eq_zero.2 ((M.land'.2 y).2 hy)
    obtain ⟨y₀, hy₀, hmax⟩ := hSf.exists_maximalFor id S ⟨x, .inl rfl, le_rfl, by rw [hx1 x le_rfl]; exact hρ⟩
    have hmax' : ∀ y ∈ S, y ≤ y₀ := fun y hy => by
      rcases le_total y y₀ with h1 | h1
      · exact h1
      · exact hmax hy h1
    have h0y := hy₀.2.1
    have key : ∀ y ∈ P, x ≤ y → (posR c.toDrive.realDriver t y ≤ ρ ↔ y ≤ y₀) := fun y hy hy0 =>
      ⟨fun h1 => hmax' y ⟨hy, hy0, h1⟩, fun h1 => (posR_mono hW ht h1).trans hy₀.2.2⟩
    rw [cl_congr (r' := |rl F y₀|) (fun p hp => ?_), cl_congr (r' := |y₀|) (fun p hp => ?_)]
    · have := hf .right y₀ (hx0.le.trans h0y) (by simpa [Side.sign] using hxi y₀ h0y)
      rw [cum_cl, cum_cl] at this
      simpa [Side.sign, abs_of_pos (hx0.trans_le h0y), Word.atSide, Side.select] using this
    · have h1 := N14_1.right_nonneg hw hp
      rw [abs_of_nonneg (posR_nonneg hW ht _), abs_of_nonneg h1, abs_of_pos (hx0.trans_le h0y)]
      rcases le_total p.1 x with h2 | h2
      · rw [hx1 _ h2]; exact ⟨fun _ => h2.trans h0y, fun _ => hρ⟩
      · exact key _ (.inr (.inl (mem_marks.2 (.inr (.inr ⟨p, hp, rfl⟩))))) h2
    · have h1 := N14_1.right_nonneg hv hp
      rw [abs_of_nonneg (posR_nonneg hW' hs _), abs_of_nonneg h1, abs_of_pos (hrpos _ h0y)]
      rcases le_or_gt p.1 (rl F x) with h2 | h2
      · rw [hx2 _ h2]; exact ⟨fun _ => h2.trans ((hmon _ _ le_rfl h0y).2 h0y), fun _ => hrr⟩
      · obtain ⟨y, hy, e⟩ := rl_onto' M.I hxb h2
        rw [← e, posR_eq M h hy, hmon _ _ hy.le h0y, ← key y (.inr (.inr ⟨hy.le, by
          rw [e]; exact mem_marks.2 (.inr (.inr ⟨p, hp, rfl⟩))⟩)) hy.le]
        exact mul_le_mul_iff_right₀ hr

/-- **The laws of the rest correspond**, and one of the restarted words is ready if and only if the other one is. -/
theorem moved_law (hk : 0 < k) {w v : Word} (hw : w.ordered) (hv : v.ordered) (hf : Fit F a b w v) {c d : Stage}
    (hc : Fine w c) (hd : Fine v d) {t s : ℝ≥0} {A A' : Set ℂ} (M : Moved F a b x c.toDrive.realDriver t A (c.zipChart t)
      d.toDrive.realDriver s A' (d.zipChart s)) :
    ((c.reword w t).ready ↔ (d.reword v s).ready) ∧
      ∃ r : ℝ, 0 < r ∧ EqOn (d.zipChart s ∘ dilation r) (F ∘ c.zipChart t) (closure half) ∧
        chordal k (d.reword v s) = (chordal k (c.reword w t)).map fun A => A.map (dilation r) := by
  obtain ⟨r, hr, he⟩ := M.exists_dil
  have oa := reword_ordered hw hc t
  have ob := reword_ordered hv hd s
  have hcum := fun e {ρ : ℝ} (hρ : 0 ≤ ρ) => moved_cum hw hv hf hc hd M hr he e hρ
  refine ⟨?_, r, hr, he, ?_⟩
  · rw [N42_1Fin.ready_iff, N42_1Fin.ready_iff]
    refine and_congr ⟨fun _ => ob, fun _ => oa⟩ (forall_congr' fun e => ?_)
    have := hcum e le_rfl
    rw [mul_zero] at this
    rw [this]
  · rw [← N61_1.chordal_wdil' hk oa hr]
    refine N14_1.chordal_eq_of_cum hk ob (N61_1.ordered_wdil hr oa) fun e ρ hρ => ?_
    have h1 := hcum e (ρ := ρ / r) (by positivity)
    rw [mul_div_cancel₀ _ hr.ne'] at h1
    rw [h1, N5_3Fin.cum_wdil_div hr]

end IGBlueprint.Lib.N77_3Fin.Sup
