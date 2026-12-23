import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N72_4FinHrdAsm

/-!
# Node 72.4, the merging: the topology of the assembly

* `caught`: lines of the field from both sides of `z`, which join one arc of the wall near `x`, catch the probe from `z` before the time `t` (from `trap`).
* `joins_of`: a caught probe which runs along the wall until a time after `t` satisfies `Joins`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_6Fin (Lk run_c)

variable {A C E : Curve} {x z t tb ε ε₀ a b : ℝ}

theorem lk_glue {γ δ ζ : ℝ → Sph} {a₀ b₀ c₀ a₁ b₁ c₁ : ℝ} (h : Lk γ δ a₀ b₀ a₁ b₁) (h' : Lk δ ζ b₀ c₀ b₁ c₁) : Lk γ ζ a₀ c₀ a₁ c₁ :=
  ⟨h.les, h'.let_, h.bot.trans h'.bot, h.top.trans h'.top, h.image.trans h'.image⟩

theorem lk_cut (hA : A.Simple) (hE : E.Simple) {s v s₁ t₁ q : ℝ} (h : Lk E.run A.run s v s₁ t₁) (h0 : 0 ≤ s) (h1 : s₁ ≤ 1) (h0' : 0 ≤ v) (h1' : t₁ ≤ 1)
    (hq : q ∈ Icc v t₁) : ∃ s' ∈ Icc s s₁, Lk E.run A.run s v s' q ∧ Lk E.run A.run s' q s₁ t₁ := by
  have iA : InjOn A.run (Icc 0 1) := hA
  have iE : InjOn E.run (Icc 0 1) := hE
  obtain ⟨s', hs', h2, h3⟩ := h.symm.cut (run_c A).continuousOn (iA.mono (Icc_subset_Icc h0' h1')) (run_c E).continuousOn (iE.mono (Icc_subset_Icc h0 h1)) hq
  exact ⟨s', hs', h2.symm, h3.symm⟩

theorem along_cut (hC : C.Simple) (hE : E.Simple) {s₁ s' : ℝ} (h : Along C E s₁) (hs : s' ≤ s₁) (h1 : s₁ ≤ 1) : Along C E s' := by
  intro r hr q hq e
  obtain ⟨r', hr', hl⟩ := h r hr q ⟨hq.1, hq.2.trans hs⟩ e
  obtain ⟨r'', h2, h3, -⟩ := lk_cut hE hC hl hr.1 hr'.2.le hq.1 h1 ⟨hq.2, hs⟩
  exact ⟨r'', ⟨h2.1, h2.2.trans_lt hr'.2⟩, h3⟩

theorem bl_mono (h : ε₀ ≤ ε) : bl x ε₀ ⊆ bl x ε := image_mono (Metric.ball_subset_ball h)

theorem bl_mem (h : 0 < ε) : realPt x ∈ bl x ε := ⟨x, Metric.mem_ball_self h, rfl⟩

/-- A closed set without `x` misses a disc at `x`. -/
theorem off_ball {K : Set Sph} (hK : IsClosed K) (hx : realPt x ∉ K) : ∃ ε₀ > 0, Disjoint (bl x ε₀) K := by
  obtain ⟨ε, h1, h2⟩ := miss_ball hK hx
  exact ⟨ε, h1, h2.mono_left (image_mono Metric.ball_subset_closedBall)⟩

/-- A point of the wall very near to `A.run t`, before `t`, is on a small last piece. -/
theorem near_back (hA : A.Simple) (ht : t ∈ Ioo (0:ℝ) 1) (hx : A.run t = realPt x) (hε : 0 < ε) {t₀ : ℝ} (h0 : t₀ < t) :
    ∃ ε₀ > 0, ε₀ ≤ ε ∧ ∀ q ∈ Icc 0 t, A.run q ∈ bl x ε₀ → t₀ < q ∧ A.run '' Icc q t ⊆ bl x ε := by
  have h1 : A.run ⁻¹' bl x ε ∈ 𝓝 t := (run_c A).continuousAt.preimage_mem_nhds ((bl_open x ε).mem_nhds (hx ▸ bl_mem hε))
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhds_iff.1 h1
  set q₀ := max t₀ (t - η/2) with hq₀
  have hq : q₀ < t := max_lt h0 (by linarith)
  obtain ⟨ε₀, h3, h4⟩ := off_ball (x := x) ((isCompact_Icc (a := (0:ℝ)) (b := q₀)).image (run_c A)).isClosed (by
    rintro ⟨q, hq1, e⟩
    have := hA ⟨hq1.1, hq1.2.trans (hq.trans ht.2).le⟩ ⟨ht.1.le, ht.2.le⟩ (e.trans hx.symm)
    linarith [hq1.2])
  refine ⟨min ε₀ ε, lt_min h3 hε, min_le_right _ _, fun q hq1 hq2 => ?_⟩
  have h5 : q₀ < q := by
    by_contra h
    exact disjoint_left.1 h4 (bl_mono (min_le_left _ _) hq2) ⟨q, ⟨hq1.1, not_lt.1 h⟩, rfl⟩
  refine ⟨(le_max_left _ _).trans_lt h5, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  refine h2 (Metric.mem_ball.2 ?_)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
  linarith [hr.1, le_max_right t₀ (t - η/2)]

/-- **The probe from `z` is caught.** -/
theorem caught_of {k h : ℝ} {U : TestFamily} {V : Window} {J : Set ℝ} {f : Fld V} (hA : A.Simple) (hAh : A.trace ⊆ closure half) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : A.run t = realPt x) (htb : t ≤ tb) (htb1 : tb < 1) (hC : FlatL z C) (hε : 0 < ε) (hle : ε₀ ≤ ε) (hA0 : A.run 0 ∉ bl x ε)
    (hback : ∀ q ∈ Icc 0 t, A.run q ∈ bl x ε₀ → A.run '' Icc q t ⊆ bl x ε) (hz : realPt z ∉ A.trace) (ha : 0 ≤ a) (hbt : b ≤ t)
    (harc : ∀ v ∈ Ioo a b, A.run v ∈ half) {N : Set ℝ} (hal : ∀ y ∉ N, ∀ (E : Curve) (s₁ : ℝ), s₁ ∈ Icc (0:ℝ) 1 → E.Simple → Ln k h U J f y E s₁ → Along C E s₁)
    {y' y : ℝ} (hy' : y' < z) (hyN' : y' ∉ N) (J' : Jl k h U J f A x ε₀ tb a b y') (hy : z < y) (hyN : y ∉ N) (J₀ : Jl k h U J f A x ε₀ tb a b y) :
    Caug A C (bl x ε) a b t := by
  have key : ∀ y, y ∉ N → Jl k h U J f A x ε₀ tb a b y → ∃ (E : Curve) (s v s₁ : ℝ), Joint A E (bl x ε) y a b t s v s₁ ∧ Along C E s₁ ∧
      ∀ r ∈ Icc 0 s, ∀ y' : ℝ, E.run r = realPt y' → x < y' := by
    rintro y hy ⟨E, s, v, s₁, hL, hE, h0, h1, h2, hv, hup, hin, hoff, hl, hre⟩
    have hv0 : 0 ≤ v := ha.trans hv.1.le
    have hvt : v ≤ t := hv.2.le.trans hbt
    obtain ⟨s', hs', h3, -⟩ := lk_cut hA hE hl h0 h2 hv0 htb1.le ⟨hvt, htb⟩
    have hE0 : E.run 0 = realPt y := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h4, _⟩ := hL; exact h4
    refine ⟨E, s, v, s', ⟨hE, hE0, h0, hs'.1, hs'.2.trans h2, hv, (image_mono (Icc_subset_Icc le_rfl hs'.2)).trans hup, ?_, fun r hr h => ?_, h3⟩, ?_, hre⟩
    · rw [← Icc_union_Icc_eq_Icc h0 hs'.1, image_union, h3.image]
      refine union_subset (hin.trans (bl_mono hle)) (hback v ⟨hv0, hvt⟩ ?_)
      rw [← h3.bot]; exact hin ⟨s, ⟨h0, le_rfl⟩, rfl⟩
    · exact hoff r hr (image_mono (Icc_subset_Icc le_rfl htb) h)
    · exact along_cut hC.simple hE (hal y hy E s₁ ⟨h0.trans h1, h2⟩ hE hL) hs'.2 h2
  obtain ⟨E', s', v', s₁', j', ag', re'⟩ := key y' hyN' J'
  obtain ⟨E, s, v, s₁, j, ag, re⟩ := key y hyN J₀
  have hcR : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hdis : ∀ {E : Curve} {s : ℝ}, (∀ r ∈ Icc 0 s, ∀ y' : ℝ, E.run r = realPt y' → x < y') → Disjoint (realPt '' Icc (x-ε) x) (E.run '' Icc 0 s) := by
    intro E s hr
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨r, hr', e⟩
    exact absurd (hr r hr' w e) (not_lt.2 hw.2)
  refine trap hA hAh hA0 hC.simple hC.upper hC.start (by rw [hC.fin]; exact bl_pole) (fun h => hz (image_mono (Icc_subset_Icc le_rfl ht.2.le) h)) ha hbt ht.2 j j' hy' hy ag ag'
    (S := realPt '' Icc (x-ε) x) (isPreconnected_Icc.image _ hcR.continuousOn) ?_ ?_ ?_ ?_ (hdis re) (hdis re') ?_
  · rintro _ ⟨w, -, rfl⟩; exact N9_8.realPt_mem_closure_half w
  · rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty _ e
  · rw [hx]; exact ⟨x, ⟨by linarith, le_rfl⟩, rfl⟩
  · intro h
    obtain ⟨w, hw, e⟩ := h ⟨x-ε, ⟨le_rfl, by linarith⟩, rfl⟩
    obtain rfl : w = ((x-ε : ℝ) : ℂ) := OnePoint.coe_injective e
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_of_pos hε] at hw
    exact lt_irrefl _ hw
  · rw [disjoint_left]
    rintro _ ⟨w, -, rfl⟩ ⟨r, hr, e⟩
    exact half_rl (harc r hr) (.inr ⟨w, by simp, e.symm⟩)

/-- **A caught probe which runs along the wall until after `t`.** -/
theorem joins_of (hA : A.Simple) (ht : t ∈ Ioo (0:ℝ) 1) (htb : t < tb) (htb1 : tb < 1) (hC : C.Simple) (hle : ε₀ ≤ ε) (ha : 0 ≤ a) (hbt : b ≤ t)
    (harc : ∀ v ∈ Ioo a b, A.run v ∈ half) (hfar : Disjoint (bl x ε₀) (A.run '' Icc tb 1)) (hin : A.run '' Icc t tb ⊆ bl x ε)
    {σ v₀ σ₁ r' : ℝ} (h0 : 0 < σ) (h1 : σ < σ₁) (hv : v₀ ∈ Ioo a b) (hoff : ∀ r ∈ Ico 0 σ, C.run r ∉ A.run '' Icc 0 t)
    (hl : Lk C.run A.run σ v₀ σ₁ t) (hb : C.run '' Icc 0 σ₁ ⊆ bl x ε₀) (hr' : r' < 1) (hl' : Lk C.run A.run σ₁ t r' tb) : Joins C A x ε t := by
  have h2 := hl.trans hl'
  have hσr : σ < r' := h1.trans_le hl'.les
  have hv0 : 0 < v₀ := ha.trans_lt hv.1
  have hvt : v₀ < t := hv.2.trans_le hbt
  have iC : InjOn C.run (Icc 0 1) := hC
  refine ⟨σ, ⟨h0, hσr.trans hr'⟩, v₀, ⟨hv0, hvt⟩, r', ⟨hσr, hr'⟩, tb, ⟨htb, htb1⟩, hl.bot, hl.bot ▸ harc v₀ hv, ?_, ?_, ?_⟩
  · rintro r hr ⟨q, hq, e⟩
    rcases le_or_gt q t with h | h
    · exact hoff r hr ⟨q, ⟨hq.1, h⟩, e⟩
    rcases le_or_gt q tb with h' | h'
    · obtain ⟨r₁, h3, h4⟩ := (hl'.image.symm ▸ mem_image_of_mem A.run ⟨h.le, h'⟩ : A.run q ∈ C.run '' Icc σ₁ r')
      have := iC ⟨(h0.trans h1).le.trans h3.1, h3.2.trans hr'.le⟩ ⟨hr.1, (hr.2.trans (hσr.trans hr')).le⟩ (h4.trans e)
      linarith [h3.1, hr.2]
    · exact disjoint_left.1 hfar (hb ⟨r, ⟨hr.1, (hr.2.trans h1).le⟩, rfl⟩) ⟨q, ⟨h'.le, hq.2⟩, e⟩
  · have h3 := N62_6Fin.part_of_lk (ψ := id) (c := C) (V := A) h2 h0.le hσr hr'.le hv0.le (hvt.trans htb) htb1.le continuousOn_id
      (iC.mono (Icc_subset_Icc h0.le hr'.le)) hA
    rwa [N61_1.map_id_curve] at h3
  · rw [N15_1.trace_part C le_rfl (h0.trans hσr).le hr'.le, ← Icc_union_Icc_eq_Icc (h0.trans h1).le hl'.les, image_union, hl'.image]
    exact union_subset (hb.trans (bl_mono hle)) hin

end IGBlueprint.Lib.N72_4Fin.Mg
