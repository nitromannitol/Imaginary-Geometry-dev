import IGBlueprint.Lib.N38_3FinDefs
import IGBlueprint.Lib.ExtMillerWuLink
import InteractingSLE.Spec.Supplement.SBLxFinal

/-!
# Node 38.3: deterministic facts on chordal traces

* `off_real`: a trace leaves the real line in every time interval.
* `hitStep`, `sideStep`, `doubleStep`: the steps with these names.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ExtMillerWu (Pth Hs Eat exists_eat gap_zero)

variable {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}

theorem gen_cont (h : IsGeneratingTrace w ⊤ η) : Continuous η :=
  continuousOn_univ.1 (by simpa using h.2.1)

/-- **A trace leaves the real line in every time interval.** -/
theorem off_real (hW : Continuous w) (hW0 : w 0 = 0) (h : IsGeneratingTrace w ⊤ η) {s t : ℝ≥0} (hst : s < t) :
    ∃ u ∈ Ioo s t, 0 < (η u).im := by
  by_contra! hno
  have hηc := gen_cont h
  have hst' : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
  have hfill : ∀ r : ℝ≥0, QuantumZipper.fwdHull (fun s : ℝ => w s.toNNReal) r = fillH (η '' Icc 0 r) := fun r => by
    have h1 := (GB7a.isLoewnerTraceLT_of_agree h (T := r + 1) le_top (U := fun s : ℝ => w s.toNNReal)
      fun _ _ _ => rfl).2.2 r r.2 (by push_cast; linarith)
    rw [h1]
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hu.2⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨u.2, NNReal.coe_le_coe.2 hu.2⟩, by simp⟩
  refine Supp7.G11.false_of_hull_stable h hW.continuousOn hW0 (bot_le.trans_lt hst) le_top (U := univ) isOpen_univ
    (mem_univ _) (ε := (t : ℝ) - s) (by linarith) fun s₁ s₂ h1 h2 h3 => ?_
  have hs1 : s < s₁ := NNReal.coe_lt_coe.1 (by linarith)
  rw [univ_inter, hfill, hfill]
  have hcl : ∀ r : ℝ≥0, closure (η '' Icc 0 r) = η '' Icc 0 r := fun r =>
    (isCompact_Icc.image hηc).isClosed.closure_eq
  have hin : ∀ z ∈ QuantumZipper.H, z ∈ η '' Icc 0 s₂ → z ∈ η '' Icc 0 s₁ := by
    rintro _ hz ⟨u, hu, rfl⟩
    rcases le_or_gt u s₁ with h4 | h4
    · exact ⟨u, ⟨bot_le, h4⟩, rfl⟩
    · exact absurd hz (not_lt.2 (hno u ⟨hs1.trans h4, hu.2.trans_lt h3⟩))
  have hdiff : QuantumZipper.H \ η '' Icc 0 s₂ = QuantumZipper.H \ η '' Icc 0 s₁ := by
    ext z
    refine ⟨fun hz => ⟨hz.1, fun h4 => hz.2 ?_⟩, fun hz => ⟨hz.1, fun h4 => hz.2 (hin z hz.1 h4)⟩⟩
    exact image_mono (Icc_subset_Icc_right h2.le) h4
  rintro z ⟨hzH, hz⟩
  refine ⟨hzH, ?_⟩
  rw [hcl] at hz ⊢
  rw [hdiff] at hz
  exact hz.imp_left (hin z hzH)

/-- A swallowed point has been overtaken by a real visit. -/
theorem dead_visit (hW : Continuous w) (hW0 : w 0 = 0) (h : IsGeneratingTrace w ⊤ η) {x : ℝ} (hx : 0 < x) {t : ℝ≥0}
    (hd : ¬ Alive (fun s => w s.toNNReal) x t) : ∃ s ≤ t, ∃ b : ℝ, x ≤ b ∧ η s = b := by
  let a : Stage := ⟨⟨w, fun _ _ => 0, ((t + 1 : ℝ≥0) : ℝ≥0∞)⟩, fun s => η (min s (t + 1))⟩
  have hηc := gen_cont h
  have hg : a.generated := by
    refine ⟨⟨?_, (hηc.comp (continuous_id.min continuous_const)).continuousOn, fun r hr => ?_⟩, fun r _ => ?_, fun r hr => ?_,
      fun hl => absurd hl ENNReal.coe_ne_top⟩
    · show η (min 0 (t + 1)) = 0
      rw [min_eq_left (show (0 : ℝ≥0) ≤ t + 1 from bot_le)]; exact h.1
    · have hr' : r < t + 1 := ENNReal.coe_lt_coe.1 hr
      have e : (fun s => η (min s (t + 1))) '' Icc 0 r = η '' Icc 0 r :=
        image_congr fun s hs => by rw [min_eq_left (hs.2.trans hr'.le)]
      show IsFilling _ ((fun s => η (min s (t + 1))) '' Icc 0 r)
      rw [e]
      exact h.2.2 r ENNReal.coe_lt_top
    · exact Theorem14.SB.Lx.im_nonneg_of_isGeneratingTrace_top h hW.continuousOn hW0 _
    · have hr' : t + 1 ≤ r := ENNReal.coe_le_coe.1 hr
      show η (min r (t + 1)) = η (min ((t + 1 : ℝ≥0) : ℝ≥0∞).toNNReal (t + 1))
      rw [min_eq_right hr', ENNReal.toNNReal_coe, min_self]
  have hx' : a.W 0 < x := by show w 0 < x; rw [hW0]; exact hx
  have hlt : t < t + 1 := lt_add_of_pos_right t one_pos
  obtain ⟨s, hs, b, hb, he⟩ := N6_1.exists_visit_of_not_exposed (a := a) hg hW hW0 (t := t)
    (ENNReal.coe_lt_coe.2 hlt) hx (fun h1 => hd ((N2_6.exposed_iff_alive a.toDrive hW hx' t).1 h1))
  refine ⟨s, hs, b, hb, ?_⟩
  have : η (min s (t + 1)) = b := he
  rwa [min_eq_left (hs.trans hlt.le)] at this

/-- A visited real point is swallowed. -/
theorem visit_dead (hW : Continuous w) (hW0 : w 0 = 0) (h : IsGeneratingTrace w ⊤ η) {x : ℝ} (hx : 0 < x) {t : ℝ≥0}
    (ht : η t = x) : 0 < t ∧ ¬ Alive (fun s => w s.toNNReal) x t := by
  have ht0 : 0 < t := pos_iff_ne_zero.2 fun h0 => by
    rw [h0, h.1] at ht
    exact hx.ne (by exact_mod_cast ht)
  exact ⟨ht0, Restart.FCPlumb.not_alive_of_closed_real_visit h hW hW0 ht0 le_top ht⟩

/-- Before the first visit the point is alive. -/
theorem alive_before (hW : Continuous w) (hW0 : w 0 = 0) (h : IsGeneratingTrace w ⊤ η) {x : ℝ} (hx : 0 < x) {t : ℝ≥0}
    (ht : η t = x) (hf : ∀ s < t, η s ≠ x) {s : ℝ≥0} (hs : s < t) : Alive (fun s => w s.toNNReal) x s := by
  by_contra hd
  obtain ⟨r, hr, b, hb, he⟩ := dead_visit hW hW0 h hx hd
  rcases hb.eq_or_lt with rfl | hb
  · exact hf r (hr.trans_lt hs) he
  · exact Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hW0 h he (Or.inr ⟨hx, hb⟩)
      (fun u hu => hf u ((hu.trans hr).trans_lt hs)) t ht

theorem exists_first (h : IsGeneratingTrace w ⊤ η) {z : ℂ} {t : ℝ≥0} (ht : η t = z) :
    ∃ s ≤ t, η s = z ∧ ∀ r < s, η r ≠ z := by
  have hSc : IsClosed {t | η t = z} := isClosed_eq (gen_cont h) continuous_const
  refine ⟨sInf {t | η t = z}, csInf_le (OrderBot.bddBelow _) ht, hSc.csInf_mem ⟨t, ht⟩ (OrderBot.bddBelow _),
    fun r hr he => absurd (csInf_le (OrderBot.bddBelow {t | η t = z}) he) (not_le.2 hr)⟩

theorem hitStep : HitStep := by
  intro w η hW hW0 h
  have hWr : Continuous fun s : ℝ => w s.toNNReal := hW.comp continuous_real_toNNReal
  constructor
  · intro x t hx ht
    obtain ⟨s, -, hs, hf⟩ := exists_first h ht
    refine ⟨hx, fun y hy => ⟨s, ?_, (visit_dead hW hW0 h hx hs).2⟩⟩
    by_contra hd
    obtain ⟨r, hr, b, hb, he⟩ := dead_visit hW hW0 h (hx.trans hy) hd
    have hxb : x < b := hy.trans_le hb
    refine Theorem14.GW4Leaf.trace_ne_of_real_swallowed hW hW0 h he (Or.inr ⟨hx, hxb⟩) (fun u hu he' => ?_) s hs
    rcases (hu.trans hr).lt_or_eq with h1 | h1
    · exact hf u h1 he'
    · have h2 : r = s := le_antisymm hr (h1 ▸ hu)
      rw [h2, hs] at he
      exact hxb.ne (by exact_mod_cast he)
  · intro x e T hx hxe hd
    obtain ⟨t, -, ⟨hdt, hal⟩, -⟩ := exists_eat hWr (by simpa using hW0) hx
    obtain ⟨s, hs, b, hb, he⟩ := dead_visit hW hW0 h hx.1 hdt
    have htT : t ≤ T := by
      by_contra! hlt
      exact hd ((hal e hxe).mono (NNReal.coe_le_coe.2 hlt.le))
    rcases hb.eq_or_lt with rfl | hb
    · exact ⟨s, hs.trans htT, he⟩
    · exact absurd ((hal b hb).mono (NNReal.coe_le_coe.2 hs)) (visit_dead hW hW0 h (hx.1.trans hb) he).2

theorem sideStep : SideStep := by
  intro w T V η hW hW0 h hP t ht x hx hf
  have hWr : Continuous fun s : ℝ => w s.toNNReal := hW.comp continuous_real_toNNReal
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine Or.inr ⟨hx0, fun hT => ?_⟩
    have hx' : 0 < -x := neg_pos.2 hx0
    have h' := LP.isGeneratingTrace_reflect h
    have e : ∀ (s : ℝ≥0) (y : ℝ), LP.reflectC (η s) = ((-y : ℝ) : ℂ) ↔ η s = y := fun s y => by
      rw [← LP.reflectC_ofReal]; exact LP.reflectC_injective.eq_iff
    have hWn : Continuous (-w) := hW.neg
    have hW0' : (-w) 0 = 0 := by simp [hW0]
    have hv := (visit_dead hWn hW0' h' hx' ((e t x).2 hx)).2
    have hal := fun s (hs : s < t) => alive_before hWn hW0' h' hx' ((e t x).2 hx) (fun r hr h1 => hf r hr ((e r x).1 h1)) hs
    have hn : Continuous fun s : ℝ => (-w) s.toNNReal := hWn.comp continuous_real_toNNReal
    -- the gap to the force is small near `t`
    have hTt : (fun s : ℝ => T s.toNNReal) t < -x / 2 := by
      show T (t : ℝ).toNNReal < _
      rw [Real.toNNReal_coe, hT]; linarith
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ((hP.Tc.tendsto (t : ℝ)).eventually_lt_const hTt)
    set s : ℝ := max 0 (t - δ / 2) with hs
    have hs0 : 0 ≤ s := le_max_left _ _
    have hst : s < t := max_lt ht' (by linarith)
    have hals : Alive (fun s : ℝ => (-w) s.toNNReal) (-x) s := by
      have := hal ⟨s, hs0⟩ (NNReal.coe_lt_coe.1 hst)
      exact this
    refine hv (hals.of_forall_le_cflow hn hs0 (c := -x / 2) (by linarith) fun u hu hau => ?_)
    have hu0 : 0 ≤ u := hs0.trans hu.1
    have h1 := (hau.isPosSol hn).2 u ⟨hu0, le_rfl⟩
    have h2 : 0 ≤ ∫ r in (0 : ℝ)..u, 2 / cflow (fun s : ℝ => (-w) s.toNNReal) (-x) r :=
      intervalIntegral.integral_nonneg hu0 fun r hr => div_nonneg zero_le_two ((hau.isPosSol hn).2 r hr).1.le
    have h3 : 0 ≤ V u := by
      rw [hP.V_eq u hu0]
      exact intervalIntegral.integral_nonneg hu0 fun r _ => div_nonneg zero_le_two (hP.Tnn r)
    have h4 : w u.toNNReal = V u - T u.toNNReal := hP.w_eq u hu0
    have h5 : T u.toNNReal < -x / 2 := hb (y := u) (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2)]
      have := (le_max_right 0 ((t : ℝ) - δ / 2)).trans hu.1
      linarith)
    have h6 : (fun s : ℝ => (-w) s.toNNReal) u = -w u.toNNReal := rfl
    rw [h1.2, h6]
    linarith
  · exact absurd (h.1.trans Complex.ofReal_zero.symm) (hf 0 ht)
  · refine Or.inl ⟨hx0, ?_⟩
    have h1 := gap_zero hP hx0 ht' (visit_dead hW hW0 h hx0 hx).2 fun s hs hst =>
      alive_before hW hW0 h hx0 hx hf (s := ⟨s, hs⟩) (NNReal.coe_lt_coe.1 hst)
    simpa using h1

theorem doubleStep : DoubleStep := by
  intro w η hW hW0 h a b T hab hsub
  have hηc := gen_cont h
  by_contra! hno
  -- the times at which the trace is on the segment, before or after a time off the segment
  have key : ∀ m : ℝ≥0, (∀ x ∈ Icc a b, η m ≠ x) → (∃ s ≤ m, ∃ x ∈ Icc a b, η s = x ∧ s ≤ T) →
      (∃ t ≥ m, t ≤ T ∧ ∃ x ∈ Icc a b, η t = x) → False := by
    rintro m hm ⟨s, hs, x, hx, hsx, hsT⟩ ⟨t, ht, htT, y, hy, hty⟩
    have hcl : ∀ F : Set ℝ≥0, IsCompact F → IsClosed {x : ℝ | (x : ℂ) ∈ η '' F} := fun F hF =>
      (hF.image hηc).isClosed.preimage Complex.continuous_ofReal
    obtain ⟨z, hz, ⟨u, hu, hu'⟩, v, hv, hv'⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := a) (b := b))
      _ _ (hcl _ (isCompact_Icc (a := 0) (b := min m T))) (hcl _ (isCompact_Icc (a := m) (b := T)))
      (fun z hz => by
        obtain ⟨u, hu, hu'⟩ := hsub hz
        rcases le_total u m with h1 | h1
        · exact Or.inl ⟨u, ⟨bot_le, le_min h1 hu⟩, hu'⟩
        · exact Or.inr ⟨u, ⟨h1, hu⟩, hu'⟩)
      ⟨x, hx, s, ⟨bot_le, le_min hs hsT⟩, hsx⟩ ⟨y, hy, t, ⟨ht, htT⟩, hty⟩
    have h1 : u < m := lt_of_le_of_ne (hu.2.trans (min_le_left _ _)) fun h2 => hm z hz (h2 ▸ hu')
    exact hno z hz u v (h1.trans_le hv.1) hv.2 hu' hv'
  obtain ⟨s, hs, hsa⟩ := hsub (left_mem_Icc.2 hab.le)
  obtain ⟨t, ht, htb⟩ := hsub (right_mem_Icc.2 hab.le)
  have hoff : ∀ {u : ℝ≥0}, 0 < (η u).im → ∀ x ∈ Icc a b, η u ≠ x := fun hu x _ he => by
    rw [he, Complex.ofReal_im] at hu; exact lt_irrefl _ hu
  rcases lt_trichotomy s t with h1 | h1 | h1
  · obtain ⟨m, hm, hm'⟩ := off_real hW hW0 h h1
    exact key m (hoff hm') ⟨s, hm.1.le, a, left_mem_Icc.2 hab.le, hsa, hs⟩ ⟨t, hm.2.le, ht, b, right_mem_Icc.2 hab.le, htb⟩
  · rw [h1, htb] at hsa
    exact hab.ne' (by exact_mod_cast hsa)
  · obtain ⟨m, hm, hm'⟩ := off_real hW hW0 h h1
    exact key m (hoff hm') ⟨t, hm.1.le, b, right_mem_Icc.2 hab.le, htb, ht⟩ ⟨s, hm.2.le, hs, a, left_mem_Icc.2 hab.le, hsa⟩

end IGBlueprint.Lib.N38_3Fin
