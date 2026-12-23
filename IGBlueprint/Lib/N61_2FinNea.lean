import IGBlueprint.Lib.N61_2FinSid
import IGBlueprint.Lib.N51_1FinLaw
import IGBlueprint.Lib.N47_2FinOff

/-!
# Node 61.2, `NearStep` and `TendStep`: the last chart near the fusion
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (Whole clk clk_mem continuous_clk)
open IGBlueprint.Lib.RadSew (shiftW)

/-- **A line after a fixed time.** -/
theorem flow_shift {w x w' x' : ℝ → ℝ} {T s : ℝ} (h : Flow w x T) (hs : s ∈ Icc 0 T) (hw : ∀ r ∈ Icc 0 (T - s), w' r = w (s + r))
    (hx : ∀ r ∈ Icc 0 (T - s), x' r = x (s + r)) : Flow w' x' (T - s) := by
  have hTs : 0 ≤ T - s := by linarith [hs.2]
  have hm : MapsTo (fun r => s + r) (Icc 0 (T - s)) (Icc 0 T) := fun r hr => ⟨by linarith [hs.1, hr.1], by linarith [hr.2]⟩
  have hi : ∀ r ∈ Icc 0 (T - s), IntervalIntegrable (fun r => Real.cot ((x' r - w' r) / 2)) volume 0 r := fun r hr => by
    have h1 : IntervalIntegrable (fun u => Real.cot ((x u - w u) / 2)) volume (s + 0) (s + r) := by
      refine h.int.mono_set ?_
      rw [uIcc_of_le (by linarith [hr.1]), uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc (by linarith [hs.1]) (by linarith [hr.2])
    have h2 := h1.comp_add_left (c := s)
    simp only [add_sub_cancel_left] at h2
    refine h2.congr fun u hu => ?_
    rw [uIoc_of_le hr.1] at hu
    have hu' : u ∈ Icc 0 (T - s) := ⟨hu.1.le, hu.2.trans hr.2⟩
    simp only [hw u hu', hx u hu']
  refine ⟨(h.cont.comp (by fun_prop) hm).congr fun r hr => hx r hr, hi _ ⟨hTs, le_rfl⟩, fun r hr => ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Icc 0 (T - s) := ⟨le_rfl, hTs⟩
    have h1 := h.sub hs.1 (by linarith [hr.1] : s ≤ s + r) (by linarith [hr.2])
    have h2 : ∫ u in (0 : ℝ)..r, Real.cot ((x' u - w' u) / 2) = ∫ u in (0 : ℝ)..r, Real.cot ((x (s + u) - w (s + u)) / 2) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hr.1] at hu
      have hu' : u ∈ Icc 0 (T - s) := ⟨hu.1, hu.2.trans hr.2⟩
      simp only [hw u hu', hx u hu']
    rw [h2, intervalIntegral.integral_comp_add_left (fun u => Real.cot ((x u - w u) / 2)), hx r hr, hx 0 h0, add_zero, ← h1]
    ring
  · have h1 := (measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae h.off
    filter_upwards [h1] with r h2 hr
    rw [hw r hr, hx r hr]; exact h2 (hm hr)

section Path
variable {r : Radial}

/-- Before its end a prefix runs through earlier tips. -/
theorem run_before (h : Whole r) {t : ℝ≥0} (ht : 0 < t) {x : Sph} (hx : x ∈ (r.arc t).run '' Ico 0 1) : ∃ v < t, x = pt (r.tip v) := by
  obtain ⟨s, hs, rfl⟩ := hx
  have h0 : clk r t 0 = 0 := by
    have : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    unfold clk
    rw [projIcc_of_mem _ this]
    exact congrArg Subtype.val (N4_3Rep.Phi_zero _ (h.arc_ne ht))
  have h1 := h.clk_one ht
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc zero_le_one (continuous_clk (r := r) t).continuousOn (by rw [h0, h1]; exact ⟨hs.1, hs.2.le⟩ : s ∈ Icc (clk r t 0) (clk r t 1))
  have hy1 : y < 1 := lt_of_le_of_ne hy.2 fun e => by rw [e, h1] at he; exact hs.2.ne he.symm
  have ht' : (0 : ℝ) < t := ht
  obtain ⟨y, rfl⟩ : ∃ y' : ℝ≥0, (y' : ℝ) = y := ⟨⟨y, hy.1⟩, rfl⟩
  have hlt : t * y < t := by rw [← NNReal.coe_lt_coe, NNReal.coe_mul]; nlinarith
  refine ⟨t * y, hlt, ?_⟩
  have := h.arc_run ht hlt.le
  rwa [NNReal.coe_mul, mul_div_cancel_left₀ _ ht'.ne', he] at this

/-- A free point is at the component of the target. -/
theorem tog_of_free (h : Whole r) {t : ℝ≥0} {x : ℝ} (hx : Free r.W t x) : availableTogether disc (pt 0) (cpt x) (r.arc t) 1 := by
  obtain ⟨τ, -, he⟩ := h.arc_path t
  have h1 := h.together t (y := cis x) ⟨cis_mem x, fun ⟨s, hs, e⟩ => hx.1 s hs.2 e⟩ (by
    have := hx.2
    rwa [(h.gen t).2.2.2.2.2] at this) he
  obtain ⟨k1, k2, A, k3, k4, k5⟩ := h1
  unfold availableTogether
  rw [N1_1.part_zero_one, he]
  exact ⟨k2, k1, A, k3, k5, k4⟩

end Path

/-! ### The outermost marks -/

section Marks
variable {a : CircleWord} {r : Radial}

/-- The first and the last mark. -/
theorem ends (hl : a.data ≠ []) (hoff : ∀ i, a.offset i = 0) (hmon : ∀ t, Monotone fun i => r.gap a i t) (hR : Run a r) :
    Marks2 r.W (r.V 0) (r.V (a.data.length - 1)) ∧ ∀ t (k : a.Idx), r.V 0 t ≤ r.V k.val t ∧ r.V k.val t ≤ r.V (a.data.length - 1) t := by
  obtain ⟨i, j, hi, hj, hM, hall⟩ := hR.marks
  have hn : 0 < a.data.length := List.length_pos_iff.2 hl
  have hg : ∀ (k : a.Idx) t, r.gap a k t = r.V k.val t - r.W t := fun k t => by unfold Radial.gap; rw [hoff, add_zero]
  have h0 : ∀ t (k : a.Idx), r.V 0 t ≤ r.V k.val t := fun t k => by
    have := hmon t (show (⟨0, hn⟩ : a.Idx) ≤ k from Nat.zero_le _)
    simp only [hg] at this; linarith
  have h1 : ∀ t (k : a.Idx), r.V k.val t ≤ r.V (a.data.length - 1) t := fun t k => by
    have := hmon t (show k ≤ (⟨a.data.length - 1, Nat.sub_lt hn one_pos⟩ : a.Idx) from Nat.le_sub_one_of_lt k.2)
    simp only [hg] at this; linarith
  have e0 : r.V i.val = r.V 0 := funext fun t => le_antisymm (by
    have := (hall t ⟨0, hn⟩).1; simp only [hg] at this; linarith) (h0 t i)
  have e1 : r.V j.val = r.V (a.data.length - 1) := funext fun t => le_antisymm (h1 t j) (by
    have := (hall t ⟨a.data.length - 1, Nat.sub_lt hn one_pos⟩).2; simp only [hg] at this; linarith)
  rw [e0, e1] at hM
  exact ⟨hM, fun t k => ⟨h0 t k, h1 t k⟩⟩

/-- Before the full fusion the outermost marks are apart. -/
theorem apart (hR : Run a r) (hoff : ∀ i, a.offset i = 0) (hM : Marks2 r.W (r.V 0) (r.V (a.data.length - 1)))
    (hb : ∀ t (k : a.Idx), r.V 0 t ≤ r.V k.val t ∧ r.V k.val t ≤ r.V (a.data.length - 1) t) {t : ℝ≥0} (ht : t < r.firstFull a) :
    r.V 0 t < r.V (a.data.length - 1) t := by
  refine lt_of_le_of_ne (hM.le t) fun he => ?_
  obtain ⟨s, hs, e1, e2⟩ := mergeStep _ _ _ hR.gen.cont hM t he
  have hg : ∀ (k : a.Idx) t, r.gap a k t = r.V k.val t - r.W t := fun k t => by unfold Radial.gap; rw [hoff, add_zero]
  have : r.allFused a s := by
    rcases e2 with e2 | e2
    · exact Or.inl fun k => by rw [hg]; linarith [(hb s k).1, (hb s k).2]
    · exact Or.inr fun k => by rw [hg]; unfold fullTurn; linarith [(hb s k).1, (hb s k).2]
  exact absurd (csInf_le (OrderBot.bddBelow {t | r.allFused a t}) this) (not_le.2 (hs.trans_lt ht))

end Marks

/-- **Near the fusion the last chart exists.** -/
theorem nearStep : NearStep := by
  intro a r q hl hoff hmon hR hC t hN
  obtain ⟨ht0, htT, hgap, n, hTn, hosc, hside⟩ := hN
  obtain ⟨hM, hb⟩ := ends hl hoff hmon hR
  have hpi := Real.pi_gt_three
  have hn0 : 0 < a.data.length := List.length_pos_iff.2 hl
  set T := r.firstFull a with hTdef
  have hPQ : r.V 0 t < r.V (a.data.length - 1) t := apart hR hoff hM hb htT
  have hg : ∀ (k : a.Idx) t, r.gap a k t = r.V k.val t - r.W t := fun k t => by unfold Radial.gap; rw [hoff, add_zero]
  have hne : (r.spanAt a t).Nonempty := nonempty_Ioo.2 hPQ
  have hW₁ := whole_rest hR.whole hR.gen t
  have hA₁ : AllGen (shiftW r.W t) := N28_1Fin.allGen_shift hR.gen t
  set τ := T - t with hτdef
  have hτ : 0 < τ := tsub_pos_of_lt htT
  have hτT : t + τ = T := add_tsub_cancel_of_le htT.le
  have hτn : τ ≤ 1 / ((n : ℝ≥0) + 6) := tsub_le_iff_left.2 hTn
  have hτ1 : (τ : ℝ) ≤ 1 / 6 := by
    have h1 : ((1 / ((n : ℝ≥0) + 6) : ℝ≥0) : ℝ) ≤ 1 / 6 := by
      push_cast
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact (NNReal.coe_le_coe.2 hτn).trans h1
  have e0 : shiftW r.W t 0 = r.W t := by unfold shiftW; rw [add_zero]
  have eτ : shiftW r.W t τ = r.W T := by unfold shiftW; rw [hτT]
  have hosc₁ : ∀ v ≤ τ, |shiftW r.W t v - shiftW r.W t 0| ≤ π / 16 := fun v hv => by rw [e0]; exact hosc v (hv.trans hτn)
  have hcl : ∀ z ∈ closure (cpt '' r.spanAt a t), ∃ x ∈ Icc (r.V 0 t) (r.V (a.data.length - 1) t), z = cpt x := fun z hz => by
    have h1 : closure (cpt '' r.spanAt a t) ⊆ cpt '' Icc (r.V 0 t) (r.V (a.data.length - 1) t) :=
      closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image continuous_cpt).isClosed
    obtain ⟨x, hx, e⟩ := h1 hz
    exact ⟨x, hx, e.symm⟩
  have hfull : r.allFused a T := N51_1Fin.full_at hR
  have hTcoe : (T : ℝ) - t = τ := by rw [← hτT, NNReal.coe_add]; ring
  have htm : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, NNReal.coe_le_coe.2 htT.le⟩
  have hflow : ∀ M : Angle, Flow (fun r' => r.W r'.toNNReal) (fun r' => M r'.toNNReal) T →
      Flow (fun x => shiftW r.W t x.toNNReal) (fun x => M (t + x.toNNReal)) τ := fun M h => by
    rw [← hTcoe]
    exact flow_shift h htm (fun x hx => by rw [RadSew.toNNReal_add hx.1]; rfl) (fun x hx => by rw [RadSew.toNNReal_add hx.1])
  let i0 : a.Idx := ⟨0, hn0⟩
  let jl : a.Idx := ⟨a.data.length - 1, Nat.sub_lt hn0 one_pos⟩
  have hext : ∀ t k, r.gap a i0 t ≤ r.gap a k t ∧ r.gap a k t ≤ r.gap a jl t := fun t k => by
    simp only [hg]; exact ⟨by linarith [(hb t k).1], by linarith [(hb t k).2]⟩
  have hCl := hC i0 jl hext q n (by rw [hg, hg]; linarith)
  have hfin : ∀ ψ, radialTip (shiftW r.W t) τ = cis (shiftW r.W t 0 + ψ) → ((r.rest t).arc τ).finish = cpt (r.W t + ψ) := fun ψ h => by
    rw [hW₁.arc_finish, show (r.rest t).tip τ = radialTip (shiftW r.W t) τ from rfl, h, e0]; rfl
  have hrun : ∀ φ, cpt (r.W t + φ) ∈ ((r.rest t).arc τ).run '' Ico 0 1 → ∃ v < τ, radialTip (shiftW r.W t) v = cis (shiftW r.W t 0 + φ) := fun φ h => by
    obtain ⟨v, hv, e⟩ := run_before hW₁ hτ h
    exact ⟨v, hv, by rw [e0]; exact (OnePoint.coe_injective e).symm⟩
  have hgi := hgap i0
  have hgj := hgap jl
  rw [hg] at hgi hgj
  have hbefore : ∀ x ∈ Ico (0 : ℝ) τ, t + x.toNNReal < T := fun x hx => by
    rw [← hτT]
    exact add_lt_add_right ((Real.toNNReal_lt_iff_lt_coe hx.1).2 hx.2) t
  refine ⟨hne, ?_⟩
  rcases hside with hs | hs
  · have hf : r.V (a.data.length - 1) T = r.W T := by
      rcases hfull with h | h
      · have := h jl; rw [hg] at this; linarith
      · have h1 := hs τ hτn jl; rw [hτT, h jl] at h1; unfold fullTurn at h1; linarith
    obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree, hvis⟩ := right_side hA₁ hτ hτ1 (hflow _ (hM.flowQ hR.gen.cont T))
      (by show r.V _ (t + (τ : ℝ).toNNReal) = _; rw [Real.toNNReal_coe, hτT, eτ, hf])
      (fun x hx => by
        have h1 := apart hR hoff hM hb (hbefore x hx)
        have h2 := hM.low (t + x.toNNReal)
        show 0 < r.V _ (t + x.toNNReal) - r.W (t + x.toNNReal)
        linarith)
      (fun x hx => by
        have := hs x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn) jl
        rwa [hg] at this) hosc₁
      (by
        have := (hCl.1 ⟨by rw [hg]; exact hgj.1, by have := hs 0 zero_le jl; rwa [add_zero] at this⟩) hosc τ hτn
        rw [Real.toNNReal_zero, add_zero]; exact this)
    simp only [Real.toNNReal_zero, add_zero] at hψ1 hvis
    rw [e0] at hψ1 hfree
    refine ⟨g, arc_disc hR.whole hR.gen t τ, ⟨by linarith [hg1.1], by unfold fullTurn; linarith [hg1.2]⟩, tog_of_free hW₁ hfree, ψ, hfin ψ htip,
      Or.inl ⟨⟨by linarith [hgj.1], hψ2⟩, ⟨r.V (a.data.length - 1) t - r.W t, hψ1, fun φ hφ h => ?_⟩, fun z hz => ?_⟩⟩
    · obtain ⟨v, hv, e⟩ := hrun φ h
      have := hvis v hv φ hφ e
      rwa [e0] at this
    · obtain ⟨x, hx, rfl⟩ := hcl z hz
      exact ⟨x - r.W t, ⟨by linarith [hx.1, hgi.1], by linarith [hx.2]⟩, by rw [add_sub_cancel]⟩
  · have hf : r.V 0 T = r.W T + 2 * π := by
      rcases hfull with h | h
      · have h1 := hs τ hτn i0; rw [hτT, h i0] at h1; linarith
      · have := h i0; rw [hg] at this; unfold fullTurn at this; linarith
    obtain ⟨g, ψ, hg1, hψ1, hψ2, htip, hfree, hvis⟩ := left_side hA₁ hτ hτ1 (hflow _ (hM.flowP hR.gen.cont T))
      (by show r.V _ (t + (τ : ℝ).toNNReal) = _; rw [Real.toNNReal_coe, hτT, eτ, hf])
      (fun x hx => by
        have h1 := apart hR hoff hM hb (hbefore x hx)
        have h2 := hM.high (t + x.toNNReal)
        show r.V _ (t + x.toNNReal) - r.W (t + x.toNNReal) < _
        linarith)
      (fun x hx => by
        have := hs x.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hx.2).trans hτn) i0
        rwa [hg] at this) hosc₁
      (by
        have := (hCl.2 ⟨by rw [hg]; exact hgi.2, by have := hs 0 zero_le i0; rwa [add_zero] at this⟩) hosc τ hτn
        rw [Real.toNNReal_zero, add_zero]; exact this)
    simp only [Real.toNNReal_zero, add_zero] at hψ1 hvis
    rw [e0] at hψ1 hfree
    refine ⟨g, arc_disc hR.whole hR.gen t τ, ⟨by linarith [hg1.1], by unfold fullTurn; linarith [hg1.2]⟩, tog_of_free hW₁ hfree, ψ, hfin ψ htip,
      Or.inr ⟨⟨hψ2, by unfold fullTurn at hgi ⊢; linarith [hgi.2]⟩, ⟨r.V 0 t - r.W t, hψ1, fun φ hφ h => ?_⟩, fun z hz => ?_⟩⟩
    · obtain ⟨v, hv, e⟩ := hrun φ h
      have := hvis v hv φ hφ e
      rwa [e0] at this
    · obtain ⟨x, hx, rfl⟩ := hcl z hz
      exact ⟨x - r.W t, ⟨by linarith [hx.1], by linarith [hx.2, hgj.2]⟩, by rw [add_sub_cancel]⟩

/-- **Such times come up to the fusion.** -/
theorem tendStep : TendStep := by
  intro a r hR
  obtain ⟨i, j, hi, hj, hM, hall⟩ := hR.marks
  have hpi := Real.pi_pos
  set T := r.firstFull a with hT
  have hfull : r.allFused a T := N51_1Fin.full_at hR
  have hT0 : 0 < T := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have gi : r.gap a i 0 = 0 := by unfold Radial.gap; rw [hi, add_zero, hM.startP, sub_self]
    have gj : r.gap a j 0 = 2 * π := by unfold Radial.gap; rw [hj, add_zero, hM.startQ]; ring
    rw [h] at hfull
    rcases hfull with h1 | h1
    · have := h1 j; rw [gj] at this; linarith
    · have := h1 i; rw [gi] at this; unfold fullTurn at this; linarith
  -- a neighbourhood of the fusion time
  have hW : ∀ᶠ t in 𝓝 T, |r.W t - r.W T| < π / 32 := by
    have := hR.gen.cont.continuousAt (x := T) (Metric.ball_mem_nhds (r.W T) (show 0 < π / 32 by positivity))
    filter_upwards [this] with t ht
    rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at ht
  have hG : (∀ᶠ t in 𝓝 T, ∀ k, r.gap a k t ≤ 3 * π / 4) ∨ ∀ᶠ t in 𝓝 T, ∀ k, 5 * π / 4 ≤ r.gap a k t := by
    rcases hfull with h | h
    · refine Or.inl (eventually_all.2 fun k => ?_)
      have : Tendsto (r.gap a k) (𝓝 T) (𝓝 0) := by have := (hR.cont k).tendsto T; rwa [h k] at this
      exact (this.eventually (Iio_mem_nhds (show 0 < 3 * π / 4 by positivity))).mono fun t ht => ht.le
    · refine Or.inr (eventually_all.2 fun k => ?_)
      have : Tendsto (r.gap a k) (𝓝 T) (𝓝 fullTurn) := by have := (hR.cont k).tendsto T; rwa [h k] at this
      exact (this.eventually (Ioi_mem_nhds (show 5 * π / 4 < fullTurn by unfold fullTurn; linarith))).mono fun t ht => ht.le
  obtain ⟨δ, hδ, hb1, hb2⟩ : ∃ δ > 0, (∀ t, dist t T < δ → |r.W t - r.W T| < π / 32) ∧
      ((∀ t, dist t T < δ → ∀ k, r.gap a k t ≤ 3 * π / 4) ∨ ∀ t, dist t T < δ → ∀ k, 5 * π / 4 ≤ r.gap a k t) := by
    obtain ⟨δ₁, h1, h2⟩ := Metric.eventually_nhds_iff.1 hW
    rcases hG with h | h
    · obtain ⟨δ₂, h3, h4⟩ := Metric.eventually_nhds_iff.1 h
      exact ⟨min δ₁ δ₂, lt_min h1 h3, fun t ht => h2 (ht.trans_le (min_le_left _ _)), Or.inl fun t ht => h4 (ht.trans_le (min_le_right _ _))⟩
    · obtain ⟨δ₂, h3, h4⟩ := Metric.eventually_nhds_iff.1 h
      exact ⟨min δ₁ δ₂, lt_min h1 h3, fun t ht => h2 (ht.trans_le (min_le_left _ _)), Or.inr fun t ht => h4 (ht.trans_le (min_le_right _ _))⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hlen : (1 / ((n : ℝ) + 6)) < δ := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 6) := by positivity
  set ℓ : ℝ≥0 := 1 / ((n : ℝ≥0) + 6) with hℓ
  have en : (ℓ : ℝ) = 1 / ((n : ℝ) + 6) := by rw [hℓ]; push_cast; rfl
  have hℓ0 : 0 < ℓ := by rw [← NNReal.coe_pos, en]; exact hpos
  refine ⟨T - ℓ, tsub_lt_self hT0 hℓ0, fun t h1 h2 h3 => ?_, fun s' hs' => ?_⟩
  · have hTt : T ≤ t + ℓ := tsub_le_iff_right.1 h1.le
    have hd : ∀ v ≤ ℓ, dist (t + v) T < δ := fun v hv => by
      have a1 := NNReal.coe_le_coe.2 hTt
      have a2 := NNReal.coe_lt_coe.2 h2
      have a3 := NNReal.coe_le_coe.2 hv
      have a4 := v.2
      rw [NNReal.coe_add] at a1
      rw [NNReal.dist_eq, NNReal.coe_add, abs_lt]; constructor <;> linarith
    refine ⟨pos_of_gt (lt_of_le_of_lt zero_le h1), h2, h3, n, hTt, fun v hv => ?_, ?_⟩
    · have a1 := abs_lt.1 (hb1 _ (hd v hv))
      have a2 := abs_lt.1 (hb1 _ (hd 0 zero_le))
      rw [add_zero] at a2
      rw [abs_le]; constructor <;> linarith
    · exact hb2.imp (fun h v hv => h _ (hd v hv)) fun h v hv => h _ (hd v hv)
  · -- the clear times are open and of full measure
    have hnc : ∀ᵐ x ∂volume.restrict (Icc 0 (T : ℝ)), ∀ k, r.gap a k x.toNNReal ∈ Ioo 0 fullTurn := by
      filter_upwards [(hM.ncP T).1, (hM.ncQ T).1] with x h1 h2 k
      have h3 := hall x.toNNReal k
      have gi : ∀ t, r.gap a i t = r.V i.val t - r.W t := fun t => by unfold Radial.gap; rw [hi, add_zero]
      have gj : ∀ t, r.gap a j t = r.V j.val t - r.W t := fun t => by unfold Radial.gap; rw [hj, add_zero]
      rw [gi, gj] at h3
      exact ⟨h1.1.trans_le h3.1, h3.2.trans_lt h2.2⟩
    have hopen : IsOpen {x : ℝ | ∀ k, r.gap a k x.toNNReal ∈ Ioo 0 fullTurn} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage ((hR.cont k).comp continuous_real_toNNReal)
    have hs1 : (s' : ℝ) < T := NNReal.coe_lt_coe.2 hs'
    obtain ⟨x, hx1, hx2⟩ : (Ioo (s' : ℝ) T ∩ {x : ℝ | ∀ k, r.gap a k x.toNNReal ∈ Ioo 0 fullTurn}).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have h1 := (ae_restrict_iff' measurableSet_Icc).1 hnc
      have h2 : volume (Ioo (s' : ℝ) T) = 0 := by
        refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h1)
        intro h
        have : x ∈ (∅ : Set ℝ) := hn ▸ ⟨hx, h ⟨s'.2.trans hx.1.le, hx.2.le⟩⟩
        exact this
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
      linarith
    obtain ⟨y, hy1, hy2⟩ := Rat.denseRange_cast.exists_mem_open ((isOpen_Ioo.inter hopen)) ⟨x, hx1, hx2⟩
    have hq0 : (0 : ℝ) < y := lt_of_le_of_lt s'.2 hy1.1
    exact ⟨y, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0.le]; exact hy1.1, by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0.le]; exact hy1.2, hy2⟩

end IGBlueprint.Lib.N61_2Fin
