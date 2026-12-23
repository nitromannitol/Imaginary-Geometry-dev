import IGBlueprint.Lib.N77_4StubSplit
import IGBlueprint.Lib.N29_5FinExp
import IGBlueprint.Lib.N34_3_StripChart

/-!
The splitting of a pair of level zero: the model arc of the first path, and a cross-cut of the
cell of the walls which it lies on, with the two tails of the second path.
-/

noncomputable section

open Set Filter Topology Complex Metric
open InteractingSLE InteractingSLE.WangWu IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N77_4
open IGBlueprint.Lib.N62_7Fin (Clk Clocked)
open scoped Real

namespace IGBlueprint.Lib.N77_4S

/-! ### The turns of the first wall -/

theorem ut_zero_eq (u : ℝ → ℂ) : ut u 0 = u := by
  funext t
  simp [ut, turn_zero]

theorem mem_turns {u v : ℝ → ℂ} (W : SW u v) {y : ℂ} {k : ℤ} (h0 : y ∈ range u)
    (hk : y ∈ range (ut u k)) :
    (1 ≤ k → y ∈ range (ut u 1)) ∧ (k ≤ -1 → y ∈ range (ut u (-1))) := by
  have P : ∀ i, ProperLine (ut u i) := fun i => proper_ut W.U i
  have at_ : ∀ (i : ℤ), y ∈ range (ut u i) →
      ∃ s ∈ Ioo (0 : ℝ) 1, N29_5Fin.lineArc (ut u i) s = N29_5Fin.pk y := by
    rintro i ⟨a, rfl⟩
    refine ⟨logistic a, logistic_mem a, ?_⟩
    rw [N29_5Fin.lineArc_mid (logistic_mem a)]
    exact congrArg (fun z => N29_5Fin.pk (ut u i z)) (logit_logistic a)
  have back : ∀ (i : ℤ) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 →
      N29_5Fin.lineArc (ut u i) σ = N29_5Fin.pk y → y ∈ range (ut u i) := by
    intro i σ hσ e
    have h : N29_5Fin.pk y ∈ N29_5Fin.Diam := N29_5Fin.pk_mem y
    rcases icc_cases hσ with h1 | h1 | h1
    · rw [h1, N29_5Fin.lineArc_zero] at e
      rw [← e] at h
      have : |(-1 : ℂ).re| + |(-1 : ℂ).im| < 1 := h
      norm_num at this
    · rw [h1, N29_5Fin.lineArc_one] at e
      exact absurd (e ▸ h) N29_5Fin.one_notMem_Diam
    · rw [N29_5Fin.lineArc_mid h1] at e
      exact ⟨_, N29_5Fin.pk_injective e⟩
  have h0' : y ∈ range (ut u 0) := by rwa [ut_zero_eq]
  obtain ⟨s, hs, es⟩ := at_ 0 h0'
  obtain ⟨t, ht, et⟩ := at_ k hk
  constructor
  · intro k1
    obtain ⟨σ, hσ, e⟩ := N29_5Fin.middle_contact (P 0) (P 1) (P k) (below_chain W 0 1 zero_le_one)
      (below_chain W 1 k k1) (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (es.trans et.symm)
    exact back 1 σ hσ (e.trans es)
  · intro k1
    obtain ⟨σ, hσ, e⟩ := N29_5Fin.middle_contact (P k) (P (-1)) (P 0) (below_chain W k (-1) k1)
      (below_chain W (-1) 0 (by norm_num)) (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
      (et.trans es.symm)
    exact back (-1) σ hσ (e.trans et)

theorem nice_turn {u v : ℝ → ℂ} (W : SW u v) {p q : ℝ} (hn : Nice u p q) {a b : ℝ} {k : ℤ}
    (ha : a ∈ Icc p q) (e : u a = u b + turn k) : k = 0 := by
  have h := mem_turns W (y := u a) (k := k) (mem_range_self a) ⟨b, e.symm⟩
  by_contra ne
  rcases lt_or_gt_of_ne ne with k0 | k0
  · obtain ⟨c, hc⟩ := h.2 (by omega)
    refine (hn a ha).2 ⟨c, ?_⟩
    rw [← hc]
    simp [ut]
  · obtain ⟨c, hc⟩ := h.1 (by omega)
    refine (hn a ha).1 ⟨c, ?_⟩
    rw [← hc]
    simp [ut]

theorem gap_off {u v : ℝ → ℂ} (W : SW u v) {y : ℂ} {k : ℤ} (hk : y ∈ range (ut u k)) :
    y ∉ N29_5Fin.Gap u (ut u 1) := by
  rintro ⟨hu, hd⟩
  have P : ∀ i, ProperLine (ut u i) := fun i => proper_ut W.U i
  rcases le_or_gt k 0 with h | h
  · have b := below_chain W k 0 h
    rw [ut_zero_eq] at b
    exact notMem_of_mem_up (P k) (b.2 hu) hk
  · have b := below_chain W 1 k (by omega)
    exact notMem_of_mem_down (P k) (b.1 hd) hk

/-! ### The cross-cut of the half plane -/

theorem half_ray : ∃ σ : ℝ → Sph, ContinuousOn σ (Icc 0 1) ∧ InjOn σ (Icc 0 1) ∧ σ 0 = pt 0 ∧
    σ 1 = pole ∧ MapsTo σ (Icc 0 1) (closure half) ∧ MapsTo σ (Ioo 0 1) half := by
  set g : ℝ → ℂ := fun t => I * ((t / (1 - t) : ℝ) : ℂ) with hg
  set σ : ℝ → Sph := fun t => if t < 1 then pt (g t) else pole with hσ
  have lo : ∀ t, t < 1 → σ t = pt (g t) := fun t ht => if_pos ht
  have hi : σ 1 = pole := if_neg (lt_irrefl _)
  have cg : ∀ t : ℝ, t < 1 → ContinuousAt g t := by
    intro t ht
    have : (1 : ℝ) - t ≠ 0 := by linarith
    have c : ContinuousAt (fun t : ℝ => t / (1 - t)) t :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) this
    exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp c)
  have cσ : ContinuousOn σ (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · subst h
      rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic]
      show Tendsto σ (𝓝[<] 1) (𝓝 (σ 1))
      rw [hi]
      have h0 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
            (continuous_const.sub continuous_id).tendsto 1
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact show (0 : ℝ) < 1 - t from sub_pos.2 (show t < 1 from ht)
      have h1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
        have i := h0.inv_tendsto_nhdsGT_zero
        have j : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
        exact Filter.Tendsto.pos_mul_atTop zero_lt_one j i
      have h2 : Tendsto g (𝓝[<] 1) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun t => ?_) h1
        simp only [hg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
      have h3 : Tendsto (fun z : ℂ => (z : OnePoint ℂ)) (cocompact ℂ) (𝓝 OnePoint.infty) := by
        rw [← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      refine (h3.comp h2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (lo t ht).symm
    · have e : σ =ᶠ[𝓝 t] fun s => pt (g s) := by
        filter_upwards [Iio_mem_nhds h] with s hs
        exact lo s hs
      have c : ContinuousAt (fun s => (pt (g s) : Sph)) t :=
        OnePoint.continuous_coe.continuousAt.comp (cg t h)
      exact (c.congr e.symm).continuousWithinAt
  have gi : ∀ s t : ℝ, s < 1 → t < 1 → g s = g t → s = t := by
    intro s t hs ht e
    have e' : s / (1 - s) = t / (1 - t) := by
      have := mul_left_cancel₀ Complex.I_ne_zero e
      exact_mod_cast this
    have a : (1 : ℝ) - s ≠ 0 := by linarith
    have b : (1 : ℝ) - t ≠ 0 := by linarith
    rw [div_eq_div_iff a b] at e'
    linarith
  have σi : InjOn σ (Icc 0 1) := by
    intro s hs t ht e
    rcases eq_or_lt_of_le hs.2 with h | h <;> rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h, h']
    · rw [h, hi, lo t h'] at e
      exact absurd e.symm (OnePoint.coe_ne_infty _)
    · rw [h', hi, lo s h] at e
      exact absurd e (OnePoint.coe_ne_infty _)
    · rw [lo s h, lo t h'] at e
      exact gi s t h h' (OnePoint.coe_injective e)
  have inn : MapsTo σ (Ioo 0 1) half := by
    intro t ht
    rw [lo t ht.2]
    refine ⟨g t, ?_, rfl⟩
    show 0 < (g t).im
    have : 0 < t / (1 - t) := div_pos ht.1 (by linarith [ht.2])
    simpa only [hg, Complex.I_mul_im, Complex.ofReal_re] using this
  have cl : MapsTo σ (Icc 0 1) (closure half) := by
    intro t ht
    have c' : ContinuousOn σ (closure (Ioo (0 : ℝ) 1)) := by
      rwa [closure_Ioo zero_ne_one]
    have h := c'.image_closure
    rw [closure_Ioo (zero_ne_one (α := ℝ))] at h
    exact closure_mono inn.image_subset (h (mem_image_of_mem σ ht))
  refine ⟨σ, cσ, σi, ?_, hi, cl, inn⟩
  rw [lo 0 zero_lt_one]
  simp [hg]

/-! ### The splitting -/

theorem split_nice {A D : Curve} {j : ℤ} (hdis : Disjoint (innerF A) (outerF D))
    (rr : D.rev.rev = D) {x : Curve × Curve} {u v : ℝ → ℂ} {p q : ℝ}
    (R : Real' A D j x u v p q) (hn : Nice u p q) :
    ∃ β γ E F : Curve, β.Simple ∧ γ.Simple ∧ β.openTrace ⊆ (innerF A ∪ outerF D)ᶜ ∧
      γ.openTrace ⊆ (innerF A ∪ outerF D)ᶜ ∧ Disjoint β.openTrace γ.openTrace ∧
      β.start = A.finish ∧ β.finish = D.start ∧ E.finish = γ.start ∧ F.start = γ.finish ∧
      E.trace ⊆ innerF A ∧ F.trace ⊆ outerF D ∧ (A.join β).join D = x.1 ∧
      keeps A D j ((A.join β).join D, (E.join γ).join F) := by
  have W := R.W
  have S := R.S
  have En := R.E
  set w : ℝ → ℂ := ut u 1 with hw
  have U : ProperLine u := W.U
  have V : ProperLine v := W.V
  have U1 : ProperLine w := proper_ut W.U 1
  have Buv : N29_5Fin.Below u v := N29_5Fin.below_of_up U V W.uv
  have Bv1 : N29_5Fin.Below v w := N29_5Fin.below_of_up V U1 W.vu
  have Buw : N29_5Fin.Below u w := Buv.trans Bv1
  set m := logistic p with hm
  set M := logistic q with hM
  have mI : m ∈ Ioo (0 : ℝ) 1 := logistic_mem p
  have MI : M ∈ Ioo (0 : ℝ) 1 := logistic_mem q
  have mM : m < M := strictMono_logistic S.pq
  have mid : ∀ s ∈ Icc m M, s ∈ Ioo (0 : ℝ) 1 ∧ logit s ∈ Icc p q := by
    intro s hs
    have h : s ∈ Ioo (0 : ℝ) 1 := ⟨mI.1.trans_le hs.1, hs.2.trans_lt MI.2⟩
    refine ⟨h, ?_, ?_⟩
    · exact strictMono_logistic.le_iff_le.1 (by rw [logistic_logit h]; exact hs.1)
    · exact strictMono_logistic.le_iff_le.1 (by rw [logistic_logit h]; exact hs.2)
  have negD : (-1 : ℂ) ∉ N29_5Fin.Diam := fun h => by
    have : |(-1 : ℂ).re| + |(-1 : ℂ).im| < 1 := h
    norm_num at this
  -- contacts of the two walls
  have inner_of : ∀ (f : ℝ → ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      N29_5Fin.lineArc f t ∈ N29_5Fin.Diam → t ∈ Ioo (0 : ℝ) 1 := by
    intro f t ht h
    rcases icc_cases ht with h1 | h1 | h1
    · rw [h1, N29_5Fin.lineArc_zero] at h
      exact absurd h negD
    · rw [h1, N29_5Fin.lineArc_one] at h
      exact absurd h N29_5Fin.one_notMem_Diam
    · exact h1
  have con : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      N29_5Fin.lineArc u s = N29_5Fin.lineArc w t →
      t ∈ Ioo (0 : ℝ) 1 ∧ u (logit s) = u (logit t) + turn 1 ∧ logit s ∉ Icc p q ∧
        (logit s < p → logit t < p) ∧ (q < logit s → q < logit t) := by
    intro s hs t ht e
    have hD : N29_5Fin.lineArc w t ∈ N29_5Fin.Diam := e ▸ N29_5Fin.lineArc_mem hs
    have ht' := inner_of w t ht hD
    rw [N29_5Fin.lineArc_mid hs, N29_5Fin.lineArc_mid ht'] at e
    have e' : u (logit s) = u (logit t) + turn 1 := N29_5Fin.pk_injective e
    have out : logit s ∉ Icc p q := fun c => one_ne_zero (nice_turn W hn c e')
    have e'' : u (logit t) = u (logit s) + turn (-1) := by
      rw [e', turn_neg']
      ring
    have out' : logit t ∉ Icc p q := fun c =>
      (by norm_num : (-1 : ℤ) ≠ 0) (nice_turn W hn c e'')
    refine ⟨ht', e', out, fun c => ?_, fun c => ?_⟩
    · by_contra d
      rcases le_or_gt (logit t) q with h | h
      · exact out' ⟨not_lt.1 d, h⟩
      · exact S.ex _ c.le _ h.le 1 e'
    · by_contra d
      rcases le_or_gt p (logit t) with h | h
      · exact out' ⟨h, not_lt.1 d⟩
      · exact S.ex _ h.le _ c.le (-1) e''
  -- the contacts next to the middle
  set C : Set ℝ := Icc 0 1 ∩ N29_5Fin.lineArc u ⁻¹' (N29_5Fin.lineArc w '' Icc 0 1) with hC
  have Cc : IsClosed C :=
    (N29_5Fin.lineArc_continuousOn U).preimage_isClosed_of_isClosed isClosed_Icc
      (isCompact_Icc.image_of_continuousOn (N29_5Fin.lineArc_continuousOn U1)).isClosed
  have C0 : (0 : ℝ) ∈ C := ⟨⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by
    rw [N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]⟩
  have C1 : (1 : ℝ) ∈ C := ⟨⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by
    rw [N29_5Fin.lineArc_one, N29_5Fin.lineArc_one]⟩
  have Cmid : ∀ s ∈ Icc m M, s ∉ C := by
    rintro s hs ⟨-, t, ht, e⟩
    exact (con s (mid s hs).1 t ht e.symm).2.2.1 (mid s hs).2
  set s0 := sSup (C ∩ Icc 0 m) with hs0
  set s1 := sInf (C ∩ Icc M 1) with hs1
  have K0 : IsCompact (C ∩ Icc 0 m) := isCompact_Icc.inter_left Cc
  have K1 : IsCompact (C ∩ Icc M 1) := isCompact_Icc.inter_left Cc
  have s0m : s0 ∈ C ∩ Icc 0 m := K0.sSup_mem ⟨0, C0, le_rfl, mI.1.le⟩
  have s1m : s1 ∈ C ∩ Icc M 1 := K1.sInf_mem ⟨1, C1, MI.2.le, le_rfl⟩
  have s0lt : s0 < m := lt_of_le_of_ne s0m.2.2 fun e => Cmid m (left_mem_Icc.2 mM.le) (e ▸ s0m.1)
  have s1gt : M < s1 := lt_of_le_of_ne s1m.2.1 fun e =>
    Cmid M (right_mem_Icc.2 mM.le) (e.symm ▸ s1m.1)
  have free : ∀ s ∈ Ioo s0 s1, ∀ t ∈ Icc (0 : ℝ) 1,
      N29_5Fin.lineArc u s ≠ N29_5Fin.lineArc w t := by
    intro s hs t ht e
    have sC : s ∈ C := ⟨⟨s0m.2.1.trans hs.1.le, hs.2.le.trans s1m.2.2⟩, t, ht, e.symm⟩
    rcases le_total s m with h | h
    · exact not_le.2 hs.1 (le_csSup K0.bddAbove ⟨sC, sC.1.1, h⟩)
    rcases le_total M s with h' | h'
    · exact not_le.2 hs.2 (csInf_le K1.bddBelow ⟨sC, h', sC.1.2⟩)
    exact Cmid s ⟨h, h'⟩ sC
  obtain ⟨t0, t0I, et0⟩ := s0m.1.2
  obtain ⟨t1, t1I, et1⟩ := s1m.1.2
  have s01 : s0 < s1 := s0lt.trans (mM.trans s1gt)
  have t01 : t0 < t1 := (N29_5Fin.contact_lt_iff U U1 Buw s0m.1.1 t0I s1m.1.1 t1I et0.symm
    et1.symm).1 s01
  have h : N29_5Fin.Cell u w s0 s1 t0 t1 :=
    ⟨s0m.2.1, s01, s1m.2.2, t0I.1, t01, t1I.2, et0.symm, et1.symm, free⟩
  set J := N29_5Fin.loop u w s0 s1 t0 t1 with hJdef
  have hJ : LQGMetric.JordanMap.IsJordanCurve J := h.jordan U U1
  -- a point of the cell
  have Jne : (jordanIn J).Nonempty := by
    refine closure_nonempty_iff.1 ⟨_, mem_closure_jordanIn hJ h.open_mem⟩
  obtain ⟨y0, hy0⟩ := Jne
  obtain ⟨z, hz, ez⟩ := h.inside_gap U U1 Buw hy0
  have hzJ : N29_5Fin.pk z ∈ jordanIn J := ez.symm ▸ hy0
  -- its lens
  have Pc : (linePass w).pos = IGBlueprint.deck 1 ∘ (linePass u).pos := by
    funext t
    simp [linePass, hw, ut, turn, IGBlueprint.deck]
  obtain ⟨l, hl, hd⟩ := N29_5Fin.exists_incident (a := linePass u) (c := linePass w) U Pc Buw hz
  have dom : points l.dom = N29_5Fin.pk ⁻¹' jordanIn J := hd.trans (h.comp_eq U U1 Buw hzJ)
  have JD : jordanIn J ⊆ N29_5Fin.Diam := h.inside_Diam
  have room : l.room = pt '' jordanIn J := by
    have e : N29_5Fin.pk '' (N29_5Fin.pk ⁻¹' jordanIn J) = jordanIn J := by
      rw [image_preimage_eq_inter_range, N29_5Fin.range_pk, inter_eq_left.2 JD]
    have e' : ∀ S : Set ℂ, packed '' S = pt '' (N29_5Fin.pk '' S) := fun S => by
      rw [image_image]
      exact image_congr fun y _ => N29_5Fin.packed_eq y
    unfold Lens.room
    rw [dom, e', e]
  -- its two ends
  obtain ⟨s0', s1', t0', t1', h', en, ex, room'⟩ :=
    N29_5Fin.cell_of_incident (a := linePass u) (c := linePass w) U Pc Buw hl
  have h'' : N29_5Fin.Cell u w s0' s1' t0' t1' := h'
  have JJ : jordanIn (N29_5Fin.loop u w s0' s1' t0' t1') = jordanIn J :=
    (image_eq_image OnePoint.coe_injective).1 (room'.symm.trans room)
  have inside_times : ∀ τ ∈ Ioo s0 s1, τ ∈ Icc s0' s1' := by
    intro τ hτ
    have hI : τ ∈ Icc (0 : ℝ) 1 := ⟨s0m.2.1.trans hτ.1.le, hτ.2.le.trans s1m.2.2⟩
    have hc : N29_5Fin.lineArc u τ ∈ closure (jordanIn (N29_5Fin.loop u w s0' s1' t0' t1')) := by
      rw [JJ]
      exact mem_closure_jordanIn hJ (Or.inl ⟨τ, Ioo_subset_Icc_self hτ, rfl⟩)
    exact h''.mem_times U U U1 ⟨Subset.rfl, Subset.rfl⟩ Buw h''.s0I h''.s1I h''.slt rfl rfl hI hc
  have same : s0 = s0' ∧ s1 = s1' := by
    have a := inside_times m ⟨s0lt, mM.trans s1gt⟩
    have e := h.eq_of_overlap U1 h'' (a.1.trans_lt (mM.trans s1gt)) (s0lt.trans_le a.2)
    exact ⟨e.1, e.2.1⟩
  have entry : l.entry = pt (N29_5Fin.lineArc u s0) := by rw [same.1]; exact en
  have exit : l.exit = pt (N29_5Fin.lineArc u s1) := by rw [same.2]; exact ex
  -- the cross-cut
  obtain ⟨σ, σc, σi, σ0', σ1', σcl, σin⟩ := half_ray
  obtain ⟨-, lmaps, lc, lb, -⟩ := hl.1
  set δ : ℝ → Sph := fun t => l.chart (σ t) with hδ
  have δc : ContinuousOn δ (Icc 0 1) := lc.comp σc σcl
  have δi : InjOn δ (Icc 0 1) := fun a ha b hb e => σi ha hb (lb.injOn (σcl ha) (σcl hb) e)
  have δin : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ pt '' jordanIn J := fun t ht => by
    rw [← room]
    exact lmaps (σin ht)
  have δ0 : δ 0 = pt (N29_5Fin.lineArc u s0) := by
    show l.chart (σ 0) = _
    rw [σ0']
    exact entry
  have δ1 : δ 1 = pt (N29_5Fin.lineArc u s1) := by
    show l.chart (σ 1) = _
    rw [σ1']
    exact exit
  have δfin : ∀ t ∈ Icc (0 : ℝ) 1, ∃ y : ℂ, pt y = δ t := by
    intro t ht
    rcases icc_cases ht with c | c | c
    · exact ⟨_, (c ▸ δ0).symm⟩
    · exact ⟨_, (c ▸ δ1).symm⟩
    · obtain ⟨y, -, e⟩ := δin t c
      exact ⟨y, e⟩
  set ξ : ℝ → ℂ := fun t => Function.invFun (fun y : ℂ => (pt y : Sph)) (δ t) with hξ
  have pξ : ∀ t ∈ Icc (0 : ℝ) 1, (pt (ξ t) : Sph) = δ t := fun t ht =>
    Function.invFun_eq (f := fun y : ℂ => (pt y : Sph)) (δfin t ht)
  have ξc : ContinuousOn ξ (Icc 0 1) :=
    (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 (δc.congr pξ)
  have ξi : InjOn ξ (Icc 0 1) := fun a ha b hb e => δi ha hb (by rw [← pξ a ha, ← pξ b hb, e])
  have ξ0 : ξ 0 = N29_5Fin.lineArc u s0 :=
    OnePoint.coe_injective ((pξ 0 ⟨le_rfl, zero_le_one⟩).trans δ0)
  have ξ1 : ξ 1 = N29_5Fin.lineArc u s1 :=
    OnePoint.coe_injective ((pξ 1 ⟨zero_le_one, le_rfl⟩).trans δ1)
  have ξin : ∀ t ∈ Ioo (0 : ℝ) 1, ξ t ∈ jordanIn J := by
    intro t ht
    obtain ⟨y, hy, e⟩ := δin t ht
    have : y = ξ t := OnePoint.coe_injective (e.trans (pξ t (Ioo_subset_Icc_self ht)).symm)
    exact this ▸ hy
  -- the second path meets the two ends of the cell
  obtain ⟨σ0, σ1, i0, i1, σ01, e0, e1⟩ := h.exists_times U V U1 Buv Bv1
  set aff : ℝ → ℝ := fun t => (t - σ0) / (σ1 - σ0) with haff
  have d0 : 0 < σ1 - σ0 := by linarith
  have affc : Continuous aff := by rw [haff]; fun_prop
  have affm : ∀ t ∈ Icc σ0 σ1, aff t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (by linarith [ht.1]) d0.le, (div_le_one d0).2 (by linarith [ht.2])⟩
  have affo : ∀ t ∈ Ioo σ0 σ1, aff t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨div_pos (by linarith [ht.1]) d0, (div_lt_one d0).2 (by linarith [ht.2])⟩
  have aff0 : aff σ0 = 0 := by simp [haff]
  have aff1 : aff σ1 = 1 := by simp only [haff]; exact div_self d0.ne'
  set ω : ℝ → ℂ := fun t => if σ0 ≤ t ∧ t ≤ σ1 then ξ (aff t) else N29_5Fin.lineArc v t with hω
  have ωin : ∀ t ∈ Icc σ0 σ1, ω t = ξ (aff t) := fun t ht => if_pos ⟨ht.1, ht.2⟩
  have ωout : ∀ t, t ∉ Ioo σ0 σ1 → ω t = N29_5Fin.lineArc v t := by
    intro t ht
    by_cases c : σ0 ≤ t ∧ t ≤ σ1
    · rw [ωin t c]
      rcases eq_or_lt_of_le c.1 with a | a
      · rw [← a, aff0, ξ0, e0]
      rcases eq_or_lt_of_le c.2 with b | b
      · rw [b, aff1, ξ1, e1]
      exact absurd ⟨a, b⟩ ht
    · exact if_neg c
  have ωc : ContinuousOn ω (Icc 0 1) := by
    have vc := N29_5Fin.lineArc_continuousOn V
    have a : ContinuousOn ω (Icc 0 σ0) :=
      (vc.mono (Icc_subset_Icc le_rfl i0.2)).congr fun t ht =>
        ωout t fun c => not_lt.2 ht.2 c.1
    have b : ContinuousOn ω (Icc σ0 σ1) :=
      (ξc.comp affc.continuousOn affm).congr ωin
    have c : ContinuousOn ω (Icc σ1 1) :=
      (vc.mono (Icc_subset_Icc i1.1 le_rfl)).congr fun t ht =>
        ωout t fun c => not_lt.2 ht.1 c.2
    have ab := a.union_of_isClosed b isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc i0.1 σ01.le] at ab
    have abc := ab.union_of_isClosed c isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (i0.1.trans σ01.le) i1.2] at abc
  have ωJ : ∀ t ∈ Ioo σ0 σ1, ω t ∈ jordanIn J := fun t ht => by
    rw [ωin t (Ioo_subset_Icc_self ht)]
    exact ξin _ (affo t ht)
  have ωi : InjOn ω (Icc 0 1) := by
    have mixed : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ∈ Ioo σ0 σ1 → b ∉ Ioo σ0 σ1 →
        ω a ≠ ω b := by
      intro a _ b hb ha hb' e
      rw [ωout b hb'] at e
      have c : N29_5Fin.lineArc v b ∈ closure (jordanIn J) := e ▸ subset_closure (ωJ a ha)
      have t := h.mem_times U V U1 Buv Bv1 i0 i1 σ01 e0 e1 hb c
      have eb : ω b = N29_5Fin.lineArc v b := ωout b hb'
      have : ξ (aff a) = ξ (aff b) := by
        rw [← ωin a (Ioo_subset_Icc_self ha), ← ωin b t, eb, e]
      have q' := ξi (affm a (Ioo_subset_Icc_self ha)) (affm b t) this
      have : a = b := by
        simp only [haff] at q'
        rw [div_left_inj' d0.ne'] at q'
        linarith
      exact hb' (this ▸ ha)
    intro a ha b hb e
    by_cases c : a ∈ Ioo σ0 σ1 <;> by_cases c' : b ∈ Ioo σ0 σ1
    · rw [ωin a (Ioo_subset_Icc_self c), ωin b (Ioo_subset_Icc_self c')] at e
      have q' := ξi (affm a (Ioo_subset_Icc_self c)) (affm b (Ioo_subset_Icc_self c')) e
      simp only [haff] at q'
      rw [div_left_inj' d0.ne'] at q'
      linarith
    · exact absurd e (mixed a ha b hb c c')
    · exact absurd e.symm (mixed b hb a ha c' c)
    · rw [ωout a c, ωout b c'] at e
      exact N29_5Fin.lineArc_injOn V ha hb e
  have ω0 : ω 0 = -1 := by
    rw [ωout 0 fun c => not_lt.2 i0.1 c.1, N29_5Fin.lineArc_zero]
  have ω1 : ω 1 = 1 := by
    rw [ωout 1 fun c => not_lt.2 i1.2 c.2, N29_5Fin.lineArc_one]
  have ωD : ∀ t ∈ Ioo (0 : ℝ) 1, ω t ∈ N29_5Fin.Diam := by
    intro t ht
    by_cases c : t ∈ Ioo σ0 σ1
    · exact JD (ωJ t c)
    · rw [ωout t c]
      exact N29_5Fin.lineArc_mem ht
  obtain ⟨v', V', av, fv⟩ := line_of_arc ωc ωi ω0 ω1 ωD
  -- the new second path lies between the walls
  have JG : jordanIn J ⊆ N29_5Fin.pk '' N29_5Fin.Gap u w := h.inside_gap U U1 Buw
  have dich : ∀ y ∈ range v', y ∈ range v ∨ y ∈ N29_5Fin.Gap u w := by
    rintro _ ⟨a, rfl⟩
    have la := logistic_mem a
    by_cases c : logistic a ∈ Ioo σ0 σ1
    · obtain ⟨y, hy, e⟩ := JG (ωJ _ c)
      refine Or.inr ?_
      rw [fv a, ← e, N29_5Fin.unpk_pk]
      exact hy
    · refine Or.inl ⟨logit (logistic a), ?_⟩
      rw [fv a, ωout _ c, N29_5Fin.lineArc_mid la, N29_5Fin.unpk_pk]
      rfl
  have vw : range v ⊆ closure (downSet w) := Above.dual V U1 W.vu
  have W' : SW u v' := by
    refine ⟨U, V', fun y hy => ?_, above_of_subset_down U1 V' fun y hy => ?_, ?_, ?_⟩
    · rcases dich y hy with c | c
      · exact W.uv c
      · exact subset_closure c.1
    · rcases dich y hy with c | c
      · exact vw c
      · exact subset_closure c.2
    · rintro ⟨a, b, ab, hs⟩
      refine W.n1 ⟨a, b, ab, fun y hy => ?_⟩
      obtain ⟨t, ht, rfl⟩ := hy
      rcases dich _ (hs (mem_image_of_mem u ht)) with c | c
      · exact c
      · exact absurd c (gap_off W (k := 0) (by rw [ut_zero_eq]; exact mem_range_self t))
    · rintro ⟨a, b, ab, hs⟩
      refine W.n2 ⟨a, b, ab, fun y hy => ?_⟩
      obtain ⟨t, ht, rfl⟩ := hy
      rcases dich _ (hs (mem_image_of_mem (ut u 1) ht)) with c | c
      · exact c
      · exact absurd c (gap_off W (k := 1) (mem_range_self t))
  have off : ∀ (r : ℝ) (k : ℤ), u r - turn k ∉ range v → u r - turn k ∉ range v' := by
    intro r k hr c
    rcases dich _ c with d | d
    · exact hr d
    · refine gap_off W (k := -k) ⟨r, ?_⟩ d
      simp [ut, turn_neg', sub_eq_add_neg]
  have S' : Stubs u v' p q :=
    ⟨S.pq, S.ex, S.vp, S.vq, fun k => off p k (S.op k), fun k => off q k (S.oq k)⟩
  have R' : Real' A D j (cv u, cv v') u v' p q := ⟨W', S', En, rfl, rfl, R.J⟩
  have K' := keeps_of_real hdis rr R'
  -- the pieces
  have pu := cont_proj U
  have pv := cont_proj V'
  have sub_unit : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∀ r ∈ Icc (0 : ℝ) 1,
      a + (b - a) * r ∈ Icc a b := by
    intro a b _ ab _ r hr
    have e0 : 0 ≤ (b - a) * r := mul_nonneg (by linarith) hr.1
    have e1 : (b - a) * r ≤ b - a := mul_le_of_le_one_right (by linarith) hr.2
    exact ⟨by linarith, by linarith⟩
  have sub_open : ∀ a b : ℝ, a < b → ∀ r ∈ Ioo (0 : ℝ) 1, a + (b - a) * r ∈ Ioo a b := by
    intro a b ab r hr
    have e0 : 0 < (b - a) * r := mul_pos (by linarith) hr.1
    have e1 : (b - a) * r < b - a := mul_lt_of_lt_one_right (by linarith) hr.2
    exact ⟨by linarith, by linarith⟩
  have piece : ∀ (F : ℝ → Sph), ContinuousOn F (Icc 0 1) → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      ContinuousOn (fun r => F (a + (b - a) * r)) (Icc 0 1) := by
    intro F hF a b a0 ab b1
    refine hF.comp (by fun_prop) fun r hr => ?_
    have := sub_unit a b a0 ab b1 r hr
    exact ⟨a0.trans this.1, this.2.trans b1⟩
  set β : Curve := Curve.ofFun fun r => proj u (m + (M - m) * r) with hβ
  set γ : Curve := Curve.ofFun fun r => proj v' (σ0 + (σ1 - σ0) * r) with hγ
  set E : Curve := Curve.ofFun fun r => proj v' (σ0 * r) with hE
  set F : Curve := Curve.ofFun fun r => proj v' (σ1 + (1 - σ1) * r) with hF
  obtain ⟨φβ, kβ⟩ := N62_7Fin.exists_clocked (piece _ pu m M mI.1.le mM.le MI.2.le)
  obtain ⟨φγ, kγ⟩ := N62_7Fin.exists_clocked (piece _ pv σ0 σ1 i0.1 σ01.le i1.2)
  have cE : ContinuousOn (fun r => proj v' (σ0 * r)) (Icc 0 1) := by
    simpa using piece _ pv 0 σ0 le_rfl i0.1 i0.2
  obtain ⟨φE, kE⟩ := N62_7Fin.exists_clocked cE
  obtain ⟨φF, kF⟩ := N62_7Fin.exists_clocked (piece _ pv σ1 1 i1.1 i1.2 le_rfl)
  have mD : (A.join β).join D = cv u := by
    have := join_three pu (a := m) (b := M) mI.1.le mM.le MI.2.le
    rw [← En.a, ← En.d] at this
    exact this
  have mY : (E.join γ).join F = cv v' := join_three pv i0.1 σ01.le i1.2
  -- the sphere
  set Φ : ℂ → Sph := fun y => expPacked (pt y) with hΦ
  have Φc : ContinuousOn Φ (N29_5Fin.Diam ∪ {1, -1}) := by
    refine (N34_3.continuousOn_expPacked_gap univ).comp OnePoint.continuous_coe.continuousOn
      fun y hy => ?_
    rcases hy with hy | rfl | hy
    · refine Or.inr ⟨N29_5Fin.unpk y, mem_univ _, ?_⟩
      rw [N29_5Fin.packed_eq, N29_5Fin.pk_unpk hy]
    · exact Or.inl (Or.inr rfl)
    · have : y = -1 := hy
      exact Or.inl (Or.inl (by rw [this]; rfl))
  have Φp : ∀ y, Φ (N29_5Fin.pk y) = pt (cexp y) := fun y => expPacked_pk y
  have pΦ : ∀ (f : ℝ → ℂ), ∀ t ∈ Icc (0 : ℝ) 1, proj f t = Φ (N29_5Fin.lineArc f t) :=
    fun f t ht => proj_arc f ht
  have Φopen : ∀ O : Set ℂ, IsOpen O → O ⊆ N29_5Fin.Diam → IsOpen (Φ '' O) := by
    intro O oO OD
    have e : Φ '' O = (fun y : ℂ => (pt y : Sph)) '' (cexp '' (N29_5Fin.pk ⁻¹' O)) := by
      have oe : O = N29_5Fin.pk '' (N29_5Fin.pk ⁻¹' O) := by
        rw [image_preimage_eq_inter_range, N29_5Fin.range_pk, inter_eq_left.2 OD]
      conv_lhs => rw [oe]
      rw [image_image, image_image]
      exact image_congr fun y _ => Φp y
    rw [e]
    have pkc : Continuous N29_5Fin.pk := by
      have c := N29_5Fin.continuous_squeeze
      unfold N29_5Fin.pk
      fun_prop
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (Complex.isOpenMap_exp _ (oO.preimage pkc))
  -- the range of the first path
  have gapexp : ∀ y ∈ N29_5Fin.Gap u w, ∀ t ∈ Icc (0 : ℝ) 1, proj u t ≠ pt (cexp y) := by
    intro y hy t ht c
    rcases icc_cases ht with d | d | d
    · rw [d, proj_zero] at c
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective c).symm
    · rw [d, proj_one] at c
      exact OnePoint.coe_ne_infty _ c.symm
    · rw [proj_mem u d] at c
      obtain ⟨k, hk⟩ := pt_exp_eq c.symm
      exact gap_off W (k := k) ⟨logit t, hk.symm⟩ hy
  have VJ : ∀ y ∈ jordanIn J, ∀ t ∈ Icc (0 : ℝ) 1, proj u t ≠ Φ y := by
    intro y hy t ht
    obtain ⟨a, ha, rfl⟩ := JG hy
    rw [Φp]
    exact gapexp a ha t ht
  have Atr : A.trace = proj u '' Icc 0 m := by
    have c : ContinuousOn (fun r => proj u (m * r)) (Icc 0 1) := by
      simpa using piece _ pu 0 m le_rfl mI.1.le mI.2.le
    obtain ⟨φ, k⟩ := N62_7Fin.exists_clocked c
    rw [En.a, k.trace]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨m * r, ⟨mul_nonneg mI.1.le hr.1, mul_le_of_le_one_right mI.1.le hr.2⟩, rfl⟩
    · rintro _ ⟨r, hr, rfl⟩
      refine ⟨r / m, ⟨div_nonneg hr.1 mI.1.le, (div_le_one mI.1).2 hr.2⟩, ?_⟩
      show proj u (m * (r / m)) = proj u r
      rw [mul_div_cancel₀ _ mI.1.ne']
  have Dtr : D.trace = proj u '' Icc M 1 := by
    obtain ⟨φ, k⟩ := N62_7Fin.exists_clocked (piece _ pu M 1 MI.1.le MI.2.le le_rfl)
    rw [En.d, k.trace]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨_, sub_unit M 1 MI.1.le MI.2.le le_rfl r hr, rfl⟩
    · rintro _ ⟨r, hr, rfl⟩
      have d : 0 < 1 - M := by linarith [MI.2]
      refine ⟨(r - M) / (1 - M), ⟨div_nonneg (by linarith [hr.1]) d.le,
        (div_le_one d).2 (by linarith [hr.2])⟩, ?_⟩
      show proj u (M + (1 - M) * ((r - M) / (1 - M))) = proj u r
      rw [mul_div_cancel₀ _ d.ne', add_sub_cancel]
  have Acl : IsClosed A.trace := by
    rw [Atr]
    exact (isCompact_Icc.image_of_continuousOn
      (pu.mono (Icc_subset_Icc le_rfl mI.2.le))).isClosed
  have Dcl : IsClosed D.trace := by
    rw [Dtr]
    exact (isCompact_Icc.image_of_continuousOn
      (pu.mono (Icc_subset_Icc MI.1.le le_rfl))).isClosed
  -- the middle of the first path lies in the two components
  set Mset : Set Sph := proj u '' Ioo m M with hMset
  have Mpre : IsPreconnected Mset :=
    isPreconnected_Ioo.image _ (pu.mono fun t ht => ⟨mI.1.le.trans ht.1.le, ht.2.le.trans MI.2.le⟩)
  have Mmiss : ∀ r ∈ Ioo m M, ∀ r' ∈ Icc (0 : ℝ) 1, r' ∉ Ioo m M → r' ≠ m → r' ≠ M →
      proj u r ≠ proj u r' := by
    intro r hr r' hr' out nm nM c
    have rm := mid r (Ioo_subset_Icc_self hr)
    rw [proj_mem u rm.1] at c
    rcases icc_cases hr' with d | d | d
    · rw [d, proj_zero] at c
      exact Complex.exp_ne_zero _ (OnePoint.coe_injective c)
    · rw [d, proj_one] at c
      exact OnePoint.coe_ne_infty _ c
    rw [proj_mem u d] at c
    obtain ⟨k, hk⟩ := pt_exp_eq c
    have k0 := nice_turn W hn rm.2 hk
    rw [k0, turn_zero, add_zero] at hk
    have := U.inj hk
    have e : r = r' := by
      rw [← logistic_logit rm.1, ← logistic_logit d, this]
    exact out (e ▸ hr)
  have Mend : ∀ r ∈ Ioo m M, proj u r ≠ proj u m ∧ proj u r ≠ proj u M := by
    intro r hr
    have rm := mid r (Ioo_subset_Icc_self hr)
    have key : ∀ b ∈ Icc m M, proj u r = proj u b → r = b := by
      intro b hb c
      have bm := mid b hb
      rw [proj_mem u rm.1, proj_mem u bm.1] at c
      obtain ⟨k, hk⟩ := pt_exp_eq c
      have k0 := nice_turn W hn rm.2 hk
      rw [k0, turn_zero, add_zero] at hk
      have := U.inj hk
      rw [← logistic_logit rm.1, ← logistic_logit bm.1, this]
    exact ⟨fun c => hr.1.ne' (key m (left_mem_Icc.2 mM.le) c),
      fun c => hr.2.ne (key M (right_mem_Icc.2 mM.le) c)⟩
  have MA : Mset ⊆ A.traceᶜ := by
    rintro _ ⟨r, hr, rfl⟩ c
    rw [Atr] at c
    obtain ⟨r', hr', e⟩ := c
    rcases eq_or_lt_of_le hr'.2 with d | d
    · exact (Mend r hr).1 (by rw [← e, d])
    exact Mmiss r hr r' ⟨hr'.1, d.le.trans mI.2.le⟩ (fun c => not_lt.2 d.le c.1) d.ne
      (d.trans mM).ne e.symm
  have MD : Mset ⊆ D.traceᶜ := by
    rintro _ ⟨r, hr, rfl⟩ c
    rw [Dtr] at c
    obtain ⟨r', hr', e⟩ := c
    rcases eq_or_lt_of_le hr'.1 with d | d
    · exact (Mend r hr).2 (by rw [← e, d])
    exact Mmiss r hr r' ⟨MI.1.le.trans d.le, hr'.2⟩ (fun c => not_lt.2 d.le c.2)
      (mM.trans d).ne' d.ne' e.symm
  have Afin : A.finish = proj u m := by
    rw [finish_A U En, proj_mem u mI]
    exact congrArg (fun a => (pt (cexp (u a)) : Sph)) (logit_logistic p).symm
  have Dst : D.start = proj u M := by
    rw [start_D U En, proj_mem u MI]
    exact congrArg (fun a => (pt (cexp (u a)) : Sph)) (logit_logistic q).symm
  have td := stub_disj hdis
  have into : ∀ (T : Set Sph) (z e : Sph), e ∈ closure Mset → e ∈ connectedComponentIn Tᶜ z →
      Mset ⊆ Tᶜ → Mset ⊆ connectedComponentIn Tᶜ z := by
    intro T z e ec ez hM'
    have pre : IsPreconnected (insert e Mset) :=
      Mpre.subset_closure (subset_insert _ _) (insert_subset ec subset_closure)
    have sub : insert e Mset ⊆ Tᶜ := insert_subset (connectedComponentIn_subset _ _ ez) hM'
    have := pre.subset_connectedComponentIn (mem_insert e _) sub
    rw [← connectedComponentIn_eq ez] at this
    exact (subset_insert _ _).trans this
  have endcl : ∀ b : ℝ, b ∈ Icc m M → proj u b ∈ closure Mset := by
    intro b hb
    have c : ContinuousOn (proj u) (closure (Ioo m M)) := by
      rw [closure_Ioo mM.ne]
      exact pu.mono (Icc_subset_Icc mI.1.le MI.2.le)
    exact c.image_closure (mem_image_of_mem _ (by rwa [closure_Ioo mM.ne]))
  have CA : Mset ⊆ connectedComponentIn A.traceᶜ pole := by
    refine into _ _ (proj u M) (endcl M (right_mem_Icc.2 mM.le)) ?_ MA
    by_contra c
    have a : D.start ∈ innerF A := by rw [Dst]; exact c
    have b : D.start ∈ outerF D := by
      apply trace_sub_outer D
      rw [Dst, Dtr]
      exact mem_image_of_mem _ ⟨le_rfl, MI.2.le⟩
    exact Set.disjoint_left.1 hdis a b
  have CD : Mset ⊆ connectedComponentIn D.traceᶜ (pt 0) := by
    refine into _ _ (proj u m) (endcl m (left_mem_Icc.2 mM.le)) ?_ MD
    by_contra c
    have a : A.finish ∈ outerF D := by rw [Afin]; exact c
    have b : A.finish ∈ innerF A := by
      apply trace_sub_inner A
      rw [Afin, Atr]
      exact mem_image_of_mem _ ⟨mI.1.le, le_rfl⟩
    exact Set.disjoint_left.1 hdis b a
  -- the cell lies in the two components
  set O : Set Sph := Φ '' jordanIn J with hO
  have Opre : IsPreconnected O :=
    (isPreconnected_jordanIn hJ).image _ (Φc.mono (JD.trans subset_union_left))
  have meet : ∀ (T : Set Sph) (z : Sph), IsClosed T → Mset ⊆ connectedComponentIn Tᶜ z →
      Disjoint O T → O ⊆ connectedComponentIn Tᶜ z := by
    intro T z cT hM' dis
    obtain ⟨r, hr⟩ := nonempty_Ioo.2 mM
    have rI := mid r (Ioo_subset_Icc_self hr)
    have rJ : N29_5Fin.lineArc u r ∈ J :=
      Or.inl ⟨r, ⟨s0lt.le.trans hr.1.le, hr.2.le.trans s1gt.le⟩, rfl⟩
    have rD : N29_5Fin.lineArc u r ∈ N29_5Fin.Diam := N29_5Fin.lineArc_mem rI.1
    have cl : proj u r ∈ closure O := by
      rw [pΦ u r (Ioo_subset_Icc_self rI.1)]
      have c : ContinuousAt Φ (N29_5Fin.lineArc u r) :=
        (Φc.mono subset_union_left).continuousAt (N29_5Fin.isOpen_Diam.mem_nhds rD)
      exact mem_closure_image c (mem_closure_jordanIn hJ rJ)
    have Co : IsOpen (connectedComponentIn Tᶜ z) := cT.isOpen_compl.connectedComponentIn
    have pC := hM' (mem_image_of_mem _ hr)
    obtain ⟨y, yC, yO⟩ := mem_closure_iff.1 cl _ Co pC
    have un : IsPreconnected (connectedComponentIn Tᶜ z ∪ O) :=
      IsPreconnected.union y yC yO isPreconnected_connectedComponentIn Opre
    have sub : connectedComponentIn Tᶜ z ∪ O ⊆ Tᶜ :=
      union_subset (connectedComponentIn_subset _ _) fun a ha c => Set.disjoint_left.1 dis ha c
    have := un.subset_connectedComponentIn (Or.inl pC) sub
    rw [← connectedComponentIn_eq pC] at this
    exact subset_union_right.trans this
  have OA : Disjoint O A.trace := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ c
    rw [Atr] at c
    obtain ⟨r, hr, e⟩ := c
    exact VJ y hy r ⟨hr.1, hr.2.trans mI.2.le⟩ e
  have OD' : Disjoint O D.trace := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ c
    rw [Dtr] at c
    obtain ⟨r, hr, e⟩ := c
    exact VJ y hy r ⟨MI.1.le.trans hr.1, hr.2⟩ e
  have OCA := meet _ _ Acl CA OA
  have OCD := meet _ _ Dcl CD OD'
  have free_of : ∀ a : Sph, a ∈ connectedComponentIn A.traceᶜ pole →
      a ∈ connectedComponentIn D.traceᶜ (pt 0) → a ∈ (innerF A ∪ outerF D)ᶜ := by
    intro a ha hb c
    rcases c with c | c
    · exact c ha
    · exact c hb
  have βo : β.openTrace ⊆ Mset := by
    refine kβ.openTrace.trans ?_
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, sub_open m M mM r hr, rfl⟩
  have γo : γ.openTrace ⊆ O := by
    refine kγ.openTrace.trans ?_
    rintro _ ⟨r, hr, rfl⟩
    have a := sub_open σ0 σ1 σ01 r hr
    have aI : σ0 + (σ1 - σ0) * r ∈ Icc (0 : ℝ) 1 := ⟨i0.1.trans a.1.le, a.2.le.trans i1.2⟩
    refine ⟨ω (σ0 + (σ1 - σ0) * r), ωJ _ a, ?_⟩
    show _ = proj v' (σ0 + (σ1 - σ0) * r)
    rw [pΦ v' _ aI, av _ aI]
  -- the second path is simple
  have Φi : InjOn Φ (jordanIn J) := by
    have inj := (N29_5Fin.bijOn_gap (f := u) U (Pc ▸ Buw : N29_5Fin.Below u
      (IGBlueprint.deck 1 ∘ u))).injOn
    have eg : IGBlueprint.deck 1 ∘ u = w := Pc.symm
    rw [eg] at inj
    intro a ha b hb e
    obtain ⟨a', ha', rfl⟩ := JG ha
    obtain ⟨b', hb', rfl⟩ := JG hb
    rw [Φp, Φp] at e
    rw [inj ha' hb' (OnePoint.coe_injective e)]
  have s0I : s0 ∈ Icc (0 : ℝ) 1 := h.s0I
  have s1I : s1 ∈ Icc (0 : ℝ) 1 := h.s1I
  have ends : proj u s0 ≠ proj u s1 := by
    intro c
    rcases icc_cases s0I with a | a | a
    · rw [a, proj_zero] at c
      rcases icc_cases s1I with b | b | b
      · exact absurd (b ▸ s1gt) (not_lt.2 MI.1.le)
      · rw [b, proj_one] at c
        exact OnePoint.coe_ne_infty _ c
      · rw [proj_mem u b] at c
        exact Complex.exp_ne_zero _ (OnePoint.coe_injective c).symm
    · exact absurd (a ▸ s0lt) (not_lt.2 mI.2.le)
    rcases icc_cases s1I with b | b | b
    · exact absurd (b ▸ s1gt) (not_lt.2 MI.1.le)
    · rw [b, proj_one, proj_mem u a] at c
      exact OnePoint.coe_ne_infty _ c
    rw [proj_mem u a, proj_mem u b] at c
    obtain ⟨k, hk⟩ := pt_exp_eq c
    have l0 : logit s0 ≤ p := strictMono_logistic.le_iff_le.1
      (by rw [logistic_logit a]; exact s0lt.le)
    have l1 : q ≤ logit s1 := strictMono_logistic.le_iff_le.1
      (by rw [logistic_logit b]; exact s1gt.le)
    exact S.ex _ l0 _ l1 k hk
  have at0 : proj v' σ0 = proj u s0 := by
    rw [pΦ v' σ0 i0, av σ0 i0, ωout σ0 fun c => lt_irrefl _ c.1, e0, ← pΦ u s0 s0I]
  have at1 : proj v' σ1 = proj u s1 := by
    rw [pΦ v' σ1 i1, av σ1 i1, ωout σ1 fun c => lt_irrefl _ c.2, e1, ← pΦ u s1 s1I]
  have inO : ∀ t ∈ Ioo σ0 σ1, proj v' t = Φ (ω t) ∧ ω t ∈ jordanIn J := by
    intro t ht
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨i0.1.trans ht.1.le, ht.2.le.trans i1.2⟩
    exact ⟨by rw [pΦ v' t tI, av t tI], ωJ t ht⟩
  have γsimple : γ.Simple := by
    refine kγ.simple fun a ha b hb e => ?_
    have inj : InjOn (proj v') (Icc σ0 σ1) := by
      have notu : ∀ t ∈ Ioo σ0 σ1, ∀ r ∈ Icc (0 : ℝ) 1, proj v' t ≠ proj u r := by
        intro t ht r hr c
        have i := inO t ht
        exact VJ _ i.2 r hr (c.symm.trans i.1)
      have cases3 : ∀ t ∈ Icc σ0 σ1, t = σ0 ∨ t = σ1 ∨ t ∈ Ioo σ0 σ1 := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with c | c
        · exact Or.inl c.symm
        rcases eq_or_lt_of_le ht.2 with d | d
        · exact Or.inr (Or.inl d)
        exact Or.inr (Or.inr ⟨c, d⟩)
      intro x1 h1 x2 h2 c
      rcases cases3 x1 h1 with a1 | a1 | a1 <;> rcases cases3 x2 h2 with a2 | a2 | a2
      · rw [a1, a2]
      · rw [a1, a2, at0, at1] at c
        exact absurd c ends
      · rw [a1, at0] at c
        exact absurd c.symm (notu x2 a2 s0 s0I)
      · rw [a1, a2, at1, at0] at c
        exact absurd c.symm ends
      · rw [a1, a2]
      · rw [a1, at1] at c
        exact absurd c.symm (notu x2 a2 s1 s1I)
      · rw [a2, at0] at c
        exact absurd c (notu x1 a1 s0 s0I)
      · rw [a2, at1] at c
        exact absurd c (notu x1 a1 s1 s1I)
      · have i := inO x1 a1
        have k := inO x2 a2
        rw [i.1, k.1] at c
        have d := Φi i.2 k.2 c
        exact ωi ⟨i0.1.trans a1.1.le, a1.2.le.trans i1.2⟩
          ⟨i0.1.trans a2.1.le, a2.2.le.trans i1.2⟩ d
    have q' := inj (sub_unit σ0 σ1 i0.1 σ01.le i1.2 a ha) (sub_unit σ0 σ1 i0.1 σ01.le i1.2 b hb) e
    exact mul_left_cancel₀ d0.ne' (by linarith)
  have βsimple : β.Simple := by
    refine kβ.simple fun a ha b hb e => ?_
    have a' := sub_unit m M mI.1.le mM.le MI.2.le a ha
    have b' := sub_unit m M mI.1.le mM.le MI.2.le b hb
    have am := mid _ a'
    have bm := mid _ b'
    dsimp only at e
    rw [proj_mem u am.1, proj_mem u bm.1] at e
    obtain ⟨k, hk⟩ := pt_exp_eq e
    have k0 := nice_turn W hn am.2 hk
    rw [k0, turn_zero, add_zero] at hk
    have c := congrArg logistic (U.inj hk)
    rw [logistic_logit am.1, logistic_logit bm.1] at c
    exact mul_left_cancel₀ (sub_pos.2 mM).ne' (by linarith)
  -- the tails
  have left_cell : ∀ (a0 a1 b0 b1 : ℝ), N29_5Fin.Cell u w a0 a1 b0 b1 → a1 < m → b1 < m →
      Φ '' jordanIn (N29_5Fin.loop u w a0 a1 b0 b1) ⊆ innerF A := by
    intro a0 a1 b0 b1 k am bm
    have kJ := k.jordan U U1
    have kD : jordanIn (N29_5Fin.loop u w a0 a1 b0 b1) ⊆ N29_5Fin.Diam := k.inside_Diam
    have kG := k.inside_gap U U1 Buw
    have miss : ∀ y ∈ jordanIn (N29_5Fin.loop u w a0 a1 b0 b1), ∀ r ∈ Icc (0 : ℝ) 1,
        proj u r ≠ Φ y := by
      intro y hy r hr
      obtain ⟨z, hz, rfl⟩ := kG hy
      rw [Φp]
      exact gapexp z hz r hr
    have sides : Φ '' N29_5Fin.loop u w a0 a1 b0 b1 ⊆ A.trace := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Atr]
      rcases hy with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · have rI := k.sIcc hr
        exact ⟨r, ⟨rI.1, hr.2.trans am.le⟩, pΦ u r rI⟩
      · have rI := k.tIcc hr
        refine ⟨r, ⟨rI.1, hr.2.trans bm.le⟩, ?_⟩
        rw [← pΦ w r rI, hw, proj_ut]
    have cl := k.loop_adm U U1 Buw
    have cld : closure (jordanIn (N29_5Fin.loop u w a0 a1 b0 b1)) ⊆ N29_5Fin.Diam ∪ {1, -1} := by
      rw [closure_jordanIn kJ]
      exact union_subset (kD.trans subset_union_left) k.loop_sub
    have d := cell_hidden kJ cld kD (Φc.mono cld)
      (Φopen _ (isOpen_jordanIn kJ) kD) Acl sides
      (Set.disjoint_left.2 (by
        rintro _ ⟨y, hy, rfl⟩ c
        rw [Atr] at c
        obtain ⟨r, hr, e⟩ := c
        exact miss y hy r ⟨hr.1, hr.2.trans mI.2.le⟩ e))
      (x := pole) (by
        rw [Atr]
        rintro ⟨r, hr, c⟩
        have r1 : r < 1 := hr.2.trans_lt mI.2
        rcases eq_or_lt_of_le hr.1 with d | d
        · rw [← d, proj_zero] at c
          exact OnePoint.coe_ne_infty _ c
        · rw [proj_mem u ⟨d, r1⟩] at c
          exact OnePoint.coe_ne_infty _ c) (by
        rintro ⟨y, hy, c⟩
        obtain ⟨z, -, rfl⟩ := kG hy
        have c' : Φ (N29_5Fin.pk z) = pole := c
        rw [Φp] at c'
        exact OnePoint.coe_ne_infty _ c')
    exact fun a ha c => Set.disjoint_left.1 d ha c
  have right_cell : ∀ (a0 a1 b0 b1 : ℝ), N29_5Fin.Cell u w a0 a1 b0 b1 → M < a0 → M < b0 →
      Φ '' jordanIn (N29_5Fin.loop u w a0 a1 b0 b1) ⊆ outerF D := by
    intro a0 a1 b0 b1 k am bm
    have kJ := k.jordan U U1
    have kD : jordanIn (N29_5Fin.loop u w a0 a1 b0 b1) ⊆ N29_5Fin.Diam := k.inside_Diam
    have kG := k.inside_gap U U1 Buw
    have miss : ∀ y ∈ jordanIn (N29_5Fin.loop u w a0 a1 b0 b1), ∀ r ∈ Icc (0 : ℝ) 1,
        proj u r ≠ Φ y := by
      intro y hy r hr
      obtain ⟨z, hz, rfl⟩ := kG hy
      rw [Φp]
      exact gapexp z hz r hr
    have sides : Φ '' N29_5Fin.loop u w a0 a1 b0 b1 ⊆ D.trace := by
      rintro _ ⟨y, hy, rfl⟩
      rw [Dtr]
      rcases hy with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
      · have rI := k.sIcc hr
        exact ⟨r, ⟨am.le.trans hr.1, rI.2⟩, pΦ u r rI⟩
      · have rI := k.tIcc hr
        refine ⟨r, ⟨bm.le.trans hr.1, rI.2⟩, ?_⟩
        rw [← pΦ w r rI, hw, proj_ut]
    have cld : closure (jordanIn (N29_5Fin.loop u w a0 a1 b0 b1)) ⊆ N29_5Fin.Diam ∪ {1, -1} := by
      rw [closure_jordanIn kJ]
      exact union_subset (kD.trans subset_union_left) k.loop_sub
    have d := cell_hidden kJ cld kD (Φc.mono cld)
      (Φopen _ (isOpen_jordanIn kJ) kD) Dcl sides
      (Set.disjoint_left.2 (by
        rintro _ ⟨y, hy, rfl⟩ c
        rw [Dtr] at c
        obtain ⟨r, hr, e⟩ := c
        exact miss y hy r ⟨MI.1.le.trans hr.1, hr.2⟩ e))
      (x := pt 0) (by
        rw [Dtr]
        rintro ⟨r, hr, c⟩
        have r0 : 0 < r := MI.1.trans_le hr.1
        rcases eq_or_lt_of_le hr.2 with d | d
        · rw [d, proj_one] at c
          exact OnePoint.coe_ne_infty _ c.symm
        · rw [proj_mem u ⟨r0, d⟩] at c
          exact Complex.exp_ne_zero _ (OnePoint.coe_injective c)) (by
        rintro ⟨y, hy, c⟩
        obtain ⟨z, -, rfl⟩ := kG hy
        have c' : Φ (N29_5Fin.pk z) = pt 0 := c
        rw [Φp] at c'
        exact Complex.exp_ne_zero _ (OnePoint.coe_injective c'))
    exact fun a ha c => Set.disjoint_left.1 d ha c
  -- the points of the second path between the walls
  have tail : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ Icc σ0 σ1 →
      (t < σ0 → proj v t ∈ innerF A) ∧ (σ1 < t → proj v t ∈ outerF D) := by
    intro t tI tout
    set y := v (logit t) with hy
    have et : N29_5Fin.lineArc v t = N29_5Fin.pk y := N29_5Fin.lineArc_mid tI
    have pt_t : proj v t = pt (cexp y) := proj_mem v tI
    have tD : N29_5Fin.lineArc v t ∈ N29_5Fin.Diam := N29_5Fin.lineArc_mem tI
    have yu : y ∈ closure (upSet u) := W.uv (mem_range_self _)
    have yd : y ∈ closure (downSet w) := vw (mem_range_self _)
    have tI' := Ioo_subset_Icc_self tI
    by_cases onu : y ∈ range u
    · obtain ⟨a, ha⟩ := onu
      have sI := logistic_mem a
      have es : N29_5Fin.lineArc u (logistic a) = N29_5Fin.lineArc v t := by
        rw [N29_5Fin.lineArc_mid sI, et, ← ha]
        exact congrArg (fun z => N29_5Fin.pk (u z)) (logit_logistic a)
      have pr : proj v t = proj u (logistic a) := by
        rw [pΦ v t tI', pΦ u _ (Ioo_subset_Icc_self sI), es]
      constructor
      · intro c
        have d : logistic a < s0 := (N29_5Fin.contact_lt_iff U V Buv (Ioo_subset_Icc_self sI) tI'
          s0I i0 es e0.symm).2 c
        apply trace_sub_inner A
        rw [pr, Atr]
        exact mem_image_of_mem _ ⟨sI.1.le, d.le.trans s0lt.le⟩
      · intro c
        have d : s1 < logistic a := (N29_5Fin.contact_lt_iff U V Buv s1I i1
          (Ioo_subset_Icc_self sI) tI' e1.symm es).2 c
        apply trace_sub_outer D
        rw [pr, Dtr]
        exact mem_image_of_mem _ ⟨s1gt.le.trans d.le, sI.2.le⟩
    by_cases onw : y ∈ range w
    · obtain ⟨a, ha⟩ := onw
      have rI := logistic_mem a
      have er : N29_5Fin.lineArc v t = N29_5Fin.lineArc w (logistic a) := by
        rw [N29_5Fin.lineArc_mid rI, et, ← ha]
        exact congrArg (fun z => N29_5Fin.pk (w z)) (logit_logistic a).symm
      have pr : proj v t = proj u (logistic a) := by
        rw [pΦ v t tI', er, ← pΦ w _ (Ioo_subset_Icc_self rI), hw, proj_ut]
      have o0 : N29_5Fin.lineArc v σ0 = N29_5Fin.lineArc w t0 := e0.trans et0.symm
      have o1 : N29_5Fin.lineArc v σ1 = N29_5Fin.lineArc w t1 := e1.trans et1.symm
      constructor
      · intro c
        have d : logistic a < t0 := (N29_5Fin.contact_lt_iff V U1 Bv1 tI' (Ioo_subset_Icc_self rI)
          i0 t0I er o0).1 c
        have t0m : t0 ≤ m := by
          rcases icc_cases s0I with z0 | z0 | z0
          · have : N29_5Fin.lineArc w t0 = N29_5Fin.lineArc w 0 := by
              rw [et0, z0, N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]
            rw [N29_5Fin.lineArc_injOn U1 t0I ⟨le_rfl, zero_le_one⟩ this]
            exact mI.1.le
          · exact absurd (z0 ▸ s0lt) (not_lt.2 mI.2.le)
          · have k := con s0 z0 t0 t0I et0.symm
            have l0 : logit s0 < p := strictMono_logistic.lt_iff_lt.1
              (by rw [logistic_logit z0]; exact s0lt)
            have := strictMono_logistic (k.2.2.2.1 l0)
            rw [logistic_logit k.1] at this
            exact this.le
        apply trace_sub_inner A
        rw [pr, Atr]
        exact mem_image_of_mem _ ⟨rI.1.le, d.le.trans t0m⟩
      · intro c
        have d : t1 < logistic a := (N29_5Fin.contact_lt_iff V U1 Bv1 i1 t1I tI'
          (Ioo_subset_Icc_self rI) o1 er).1 c
        have t1m : M ≤ t1 := by
          rcases icc_cases s1I with z1 | z1 | z1
          · exact absurd (z1 ▸ s1gt) (not_lt.2 MI.1.le)
          · have : N29_5Fin.lineArc w t1 = N29_5Fin.lineArc w 1 := by
              rw [et1, z1, N29_5Fin.lineArc_one, N29_5Fin.lineArc_one]
            rw [N29_5Fin.lineArc_injOn U1 t1I ⟨zero_le_one, le_rfl⟩ this]
            exact MI.2.le
          · have k := con s1 z1 t1 t1I et1.symm
            have l1 : q < logit s1 := strictMono_logistic.lt_iff_lt.1
              (by rw [logistic_logit z1]; exact s1gt)
            have := strictMono_logistic (k.2.2.2.2 l1)
            rw [logistic_logit k.1] at this
            exact this.le
        apply trace_sub_outer D
        rw [pr, Dtr]
        exact mem_image_of_mem _ ⟨t1m.trans d.le, rI.2.le⟩
    have gap : y ∈ N29_5Fin.Gap u w :=
      ⟨closure_upSet_sub U yu onu, closure_downSet_sub U1 yd onw⟩
    obtain ⟨a0, a1, b0, b1, k, kin, -⟩ := N29_5Fin.exists_cell U U1 Buw gap
    have kcl : N29_5Fin.lineArc v t ∈ closure (jordanIn (N29_5Fin.loop u w a0 a1 b0 b1)) := by
      rw [et]
      exact subset_closure kin
    obtain ⟨τ0, τ1, j0, j1, τ01, f0, f1⟩ := k.exists_times U V U1 Buv Bv1
    have times := k.mem_times U V U1 Buv Bv1 j0 j1 τ01 f0 f1 tI' kcl
    have apart : a1 ≤ s0 ∨ s1 ≤ a0 := by
      rcases le_or_gt a1 s0 with c | c
      · exact Or.inl c
      rcases le_or_gt s1 a0 with d | d
      · exact Or.inr d
      have e := h.eq_of_overlap U1 k d c
      have : N29_5Fin.pk y ∈ jordanIn J := by
        rw [hJdef, e.1, e.2.1, e.2.2.1, e.2.2.2]
        exact kin
      have c' : N29_5Fin.lineArc v t ∈ closure (jordanIn J) := by
        rw [et]
        exact subset_closure this
      exact absurd (h.mem_times U V U1 Buv Bv1 i0 i1 σ01 e0 e1 tI' c') tout
    have inK : proj v t ∈ Φ '' jordanIn (N29_5Fin.loop u w a0 a1 b0 b1) :=
      ⟨N29_5Fin.pk y, kin, by rw [Φp, pt_t]⟩
    constructor
    · intro c
      have a1s : a1 ≤ s0 := by
        refine apart.resolve_right fun d => ?_
        have : σ1 ≤ τ0 := (N29_5Fin.contact_le_iff U V Buv s1I i1 k.s0I j0 e1.symm f0.symm).1 d
        exact absurd (this.trans times.1) (not_le.2 (c.trans σ01))
      have b1b : b1 ≤ t0 := by
        have o0 : N29_5Fin.lineArc u a1 = N29_5Fin.lineArc w b1 := k.closing
        exact (N29_5Fin.contact_le_iff U U1 Buw k.s1I k.t1I s0I t0I o0 et0.symm).1 a1s
      have t0m : t0 < m := by
        rcases icc_cases s0I with z0 | z0 | z0
        · exact absurd (z0 ▸ a1s) (not_le.2 (k.s0I.1.trans_lt k.slt))
        · exact absurd (z0 ▸ s0lt) (not_lt.2 mI.2.le)
        · have kk := con s0 z0 t0 t0I et0.symm
          have l0 : logit s0 < p := strictMono_logistic.lt_iff_lt.1
            (by rw [logistic_logit z0]; exact s0lt)
          have := strictMono_logistic (kk.2.2.2.1 l0)
          rwa [logistic_logit kk.1] at this
      exact left_cell a0 a1 b0 b1 k (a1s.trans_lt s0lt) (b1b.trans_lt t0m) inK
    · intro c
      have a1s : s1 ≤ a0 := by
        refine apart.resolve_left fun d => ?_
        have : τ1 ≤ σ0 := (N29_5Fin.contact_le_iff U V Buv k.s1I j1 s0I i0 f1.symm e0.symm).1 d
        exact absurd (times.2.trans this) (not_le.2 (σ01.trans c))
      have b1b : t1 ≤ b0 := by
        have o0 : N29_5Fin.lineArc u a0 = N29_5Fin.lineArc w b0 := k.opening
        exact (N29_5Fin.contact_le_iff U U1 Buw s1I t1I k.s0I k.t0I et1.symm o0).1 a1s
      have t1m : M < t1 := by
        rcases icc_cases s1I with z1 | z1 | z1
        · exact absurd (z1 ▸ s1gt) (not_lt.2 MI.1.le)
        · exact absurd (z1 ▸ a1s) (not_le.2 (k.slt.trans_le k.s1I.2))
        · have kk := con s1 z1 t1 t1I et1.symm
          have l1 : q < logit s1 := strictMono_logistic.lt_iff_lt.1
            (by rw [logistic_logit z1]; exact s1gt)
          have := strictMono_logistic (kk.2.2.2.2 l1)
          rwa [logistic_logit kk.1] at this
      exact right_cell a0 a1 b0 b1 k (s1gt.trans_le a1s) (t1m.trans_le b1b) inK
  have Etr : E.trace ⊆ innerF A := by
    rw [kE.trace]
    rintro _ ⟨r, hr, rfl⟩
    have a0 : 0 ≤ σ0 * r := mul_nonneg i0.1 hr.1
    have a1 : σ0 * r ≤ σ0 := mul_le_of_le_one_right i0.1 hr.2
    have aI : σ0 * r ∈ Icc (0 : ℝ) 1 := ⟨a0, a1.trans i0.2⟩
    have pv' : proj v' (σ0 * r) = proj v (σ0 * r) := by
      rw [pΦ v' _ aI, av _ aI, ωout _ (fun c => not_lt.2 a1 c.1), ← pΦ v _ aI]
    show proj v' (σ0 * r) ∈ innerF A
    rcases eq_or_lt_of_le a0 with z | z
    · rw [← z, proj_zero]
      apply trace_sub_inner A
      rw [Atr, ← proj_zero u]
      exact mem_image_of_mem _ ⟨le_rfl, mI.1.le⟩
    rcases eq_or_lt_of_le a1 with z' | z'
    · rw [z', at0]
      apply trace_sub_inner A
      rw [Atr]
      exact mem_image_of_mem _ ⟨s0I.1, s0lt.le⟩
    rw [pv']
    exact (tail _ ⟨z, z'.trans_le i0.2⟩ (fun c => not_le.2 z' c.1)).1 z'
  have Ftr : F.trace ⊆ outerF D := by
    rw [kF.trace]
    rintro _ ⟨r, hr, rfl⟩
    have a := sub_unit σ1 1 i1.1 i1.2 le_rfl r hr
    set b := σ1 + (1 - σ1) * r with hb
    have aI : b ∈ Icc (0 : ℝ) 1 := ⟨i1.1.trans a.1, a.2⟩
    have pv' : proj v' b = proj v b := by
      rw [pΦ v' _ aI, av _ aI, ωout _ (fun c => not_lt.2 a.1 c.2), ← pΦ v _ aI]
    show proj v' b ∈ outerF D
    rcases eq_or_lt_of_le a.2 with z | z
    · rw [z, proj_one]
      apply trace_sub_outer D
      rw [Dtr, ← proj_one u]
      exact mem_image_of_mem _ ⟨MI.2.le, le_rfl⟩
    rcases eq_or_lt_of_le a.1 with z' | z'
    · rw [← z', at1]
      apply trace_sub_outer D
      rw [Dtr]
      exact mem_image_of_mem _ ⟨s1gt.le, s1I.2⟩
    rw [pv']
    exact (tail b ⟨i1.1.trans_lt z', z⟩ (fun c => not_le.2 z' c.2)).2 z'
  refine ⟨β, γ, E, F, βsimple, γsimple, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Etr, Ftr, ?_, ?_⟩
  · intro a ha
    exact free_of a (CA (βo ha)) (CD (βo ha))
  · intro a ha
    exact free_of a (OCA (γo ha)) (OCD (γo ha))
  · refine Set.disjoint_left.2 fun a ha hb => ?_
    obtain ⟨r, hr, e⟩ := βo ha
    obtain ⟨y, hy, e'⟩ := γo hb
    exact VJ y hy r ⟨mI.1.le.trans hr.1.le, hr.2.le.trans MI.2.le⟩ (e.trans e'.symm)
  · rw [kβ.start, Afin]
    show proj u (m + (M - m) * 0) = proj u m
    rw [mul_zero, add_zero]
  · rw [kβ.finish, Dst]
    show proj u (m + (M - m) * 1) = proj u M
    rw [mul_one, add_sub_cancel]
  · rw [kE.finish, kγ.start]
    show proj v' (σ0 * 1) = proj v' (σ0 + (σ1 - σ0) * 0)
    rw [mul_one, mul_zero, add_zero]
  · rw [kF.start, kγ.finish]
    show proj v' (σ1 + (1 - σ1) * 0) = proj v' (σ0 + (σ1 - σ0) * 1)
    rw [mul_zero, add_zero, mul_one, add_sub_cancel]
  · rw [R.X]
    exact mD
  · rw [mD, mY]
    exact K'

end IGBlueprint.Lib.N77_4S
