import IGBlueprint.Lib.N43_2FinExt
import IGBlueprint.Lib.N43_2FinLand
import IGBlueprint.Lib.N40_1FinLaw
import IGBlueprint.Lib.N43_1FinStg

/-!
# Node 43.2: the foot of a chord

`exists_up`: a stage is in the half-plane at arbitrarily small times. `foot_of_stage`: the excursion of a stage which ends at such
a time is an arc with a foot near the root, and its pieces are represented by the rays from a list.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N28_2Fin (arc arc_eq Fol LocArc)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N25_1Fin (Rg)
open QuantumZipper (fwdHull)

variable {a : Stage} {w : Word}

theorem exists_up (h : Reg w a) {δ : ℝ≥0} (hδ : 0 < δ) (hl : (δ : ℝ≥0∞) < a.life) : ∃ t ≤ δ, 0 < (a.η t).im := by
  by_contra! hcon
  have hW : Continuous fun s : ℝ => a.W s.toNNReal := h.fr.1.comp continuous_real_toNNReal
  have h0 : (fun s : ℝ => a.W s.toNNReal) 0 = 0 := by simpa using h.zero
  obtain ⟨⟨z, hz, h1⟩, -⟩ := h.gen.1.2.2 δ hl
  have e1 : QuantumZipper.H \ (a.η '' Icc 0 δ) = QuantumZipper.H := by
    refine sdiff_eq_left.2 (disjoint_left.2 ?_)
    rintro _ hw ⟨t, ht, rfl⟩
    exact absurd (show 0 < (a.η t).im from hw) (not_lt.2 (hcon t ht.2))
  have hc : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  rw [e1, hc.connectedComponentIn hz.1] at h1
  have hs := InteractingSLE.isHPHull_fwdHull hW δ.coe_nonneg
  have h2 := InteractingSLE.hcap_fwdHull hW h0 δ.coe_nonneg
  have h3 : fwdHull (fun s : ℝ => a.W s.toNNReal) δ = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    have h4 : v ∈ QuantumZipper.H := hs.1 hv
    rw [h1] at h4
    exact h4.2 hv
  have h5 := (InteractingSLE.HPHull.hcap_eq_zero_iff ⟨_, hs⟩).2 h3
  rw [h5] at h2
  have : (0 : ℝ) < δ := hδ
  linarith

theorem moves {d : Curve} (h : d.Nontrivial) : ∃ x ∈ unitInterval, d.run x ≠ d.run 0 := by
  by_contra! hcon
  obtain ⟨p, hp, q, hq, hpq⟩ := h
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨v, hv, rfl⟩ := hq
  exact hpq ((hcon u hu).trans (hcon v hv).symm)

variable {k θ : ℝ} {b : Steps} {d : ℕ → ℂ} {g : HField}

theorem foot_of_stage (h : Reg w a) (hl : 0 < a.life) (x₀ : ℝ)
    (hf : ∀ i, N28_2Fin.Fine (around hWin (d i)) (halfRay k θ b (d i) g))
    (hr : ∀ i, Rg (N28_4Fin.sd k) (around hWin (d i)) (halfRay k θ b (d i) g))
    (hpc : a.interiorPieces (translate x₀) (geometries hWin d fun i => halfRay k θ b (d i) g)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (β : ℝ → ℂ) (x : ℝ), |x - x₀| < ε ∧ Foot β x ∧ ∀ s ∈ Ioo (0 : ℝ) 1, ∃ i σ, Fol β (Xr k θ b (d i) g) s 1 σ ∧
      σ s ∈ Lv k θ b (d i) g ∧ σ 1 ∈ Lv k θ b (d i) g := by
  have hη : Continuous (tr a) := h.cont.comp continuous_real_toNNReal
  have h00 : tr a 0 = 0 := by unfold tr; rw [Real.toNNReal_zero]; exact h.gen.1.1
  -- a short time in the half-plane
  obtain ⟨T, hT0, hTl, hTε, hTH⟩ : ∃ T : ℝ, 0 < T ∧ ((T.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life ∧ (∀ t ∈ Icc 0 T, ‖tr a t‖ < ε) ∧
      0 < (tr a T).im := by
    obtain ⟨l, hl0, hll⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hl
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖tr a t‖ < ε :=
      hη.norm.continuousAt.eventually (gt_mem_nhds (by show ‖tr a 0‖ < ε; rw [h00, norm_zero]; exact hε))
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
    have hl0' : (0 : ℝ) < l := by exact_mod_cast hl0
    set δ : ℝ≥0 := (min (l : ℝ) (e / 2)).toNNReal
    have hm : 0 < min (l : ℝ) (e / 2) := lt_min hl0' (by linarith)
    have hδ : (δ : ℝ) = min (l : ℝ) (e / 2) := Real.coe_toNNReal _ hm.le
    have hδl : (δ : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by
      rw [← NNReal.coe_le_coe, hδ]; exact min_le_left _ _)) hll
    obtain ⟨t, ht, h3⟩ := exists_up h (by rw [← NNReal.coe_lt_coe, hδ]; exact hm) hδl
    have htδ : (t : ℝ) ≤ e / 2 := (NNReal.coe_le_coe.2 ht).trans (hδ ▸ min_le_right _ _)
    refine ⟨t, lt_of_le_of_ne t.coe_nonneg fun h4 => ?_, ?_, fun s hs => h2 ?_, ?_⟩
    · have : t = 0 := by exact_mod_cast h4.symm
      rw [this, h.gen.1.1] at h3; simp at h3
    · rw [Real.toNNReal_coe]; exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 ht) hδl
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2]
    · unfold tr; rw [Real.toNNReal_coe]; exact h3
  have hlive : ∀ t ≤ T, ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun t ht =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal ht)) hTl
  have hinj : InjOn (tr a) (Icc 0 T) := fun x hx y hy hxy => by
    have h5 := h.inj (hlive x hx.2).le (hlive y hy.2).le hxy
    rwa [Real.toNNReal_eq_toNNReal_iff hx.1 hy.1] at h5
  -- the last real time
  obtain ⟨t₀, ⟨ht₀, hre⟩, hmax⟩ : ∃ t₀, IsGreatest (Icc 0 T ∩ {t | (tr a t).im = 0}) t₀ :=
    (isCompact_Icc.inter_right (isClosed_eq (Complex.continuous_im.comp hη) continuous_const)).exists_isGreatest
      ⟨0, ⟨le_rfl, hT0.le⟩, by show (tr a 0).im = 0; rw [h00]; rfl⟩
  change (tr a t₀).im = 0 at hre
  have hlt : t₀ < T := lt_of_le_of_ne ht₀.2 fun h1 => by rw [h1] at hre; exact hTH.ne' hre
  have hup : ∀ t ∈ Ioc t₀ T, tr a t ∈ H := fun t ht => by
    have h1 : 0 ≤ (tr a t).im := h.gen.2.1 _ (hlive t ht.2).le
    exact lt_of_le_of_ne h1 fun h2 => absurd (hmax ⟨⟨ht₀.1.trans ht.1.le, ht.2⟩, h2.symm⟩) (not_le.2 ht.1)
  set L := T - t₀ with hL
  have hL0 : 0 < L := by linarith
  let α : ℝ → ℂ := fun t => tr a t + x₀
  let β : ℝ → ℂ := fun s => α (t₀ + s * L)
  have hαc : Continuous α := hη.add continuous_const
  have hm : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → t₀ + s * L ∈ Icc t₀ T := fun hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine ⟨β, (tr a t₀).re + x₀, ?_, ⟨(hαc.comp (by fun_prop)).continuousOn, fun p hp q hq he => ?_, ?_, fun s hs => ?_⟩,
    fun s hs => ?_⟩
  · rw [add_sub_cancel_right]
    exact (Complex.abs_re_le_norm _).trans_lt (hTε t₀ ht₀)
  · have h1 := hinj ⟨ht₀.1.trans (hm hp).1, (hm hp).2⟩ ⟨ht₀.1.trans (hm hq).1, (hm hq).2⟩ (add_right_cancel he)
    exact mul_right_cancel₀ hL0.ne' (add_left_cancel h1)
  · show tr a (t₀ + 0 * L) + x₀ = _
    rw [zero_mul, add_zero]
    refine Complex.ext (by simp) (by simp [hre])
  · have h1 : 0 < (tr a (t₀ + s * L)).im := hup _ ⟨by nlinarith [hs.1], (hm ⟨hs.1.le, hs.2⟩).2⟩
    show 0 < (tr a (t₀ + s * L) + x₀).im
    simpa using h1
  -- the representation
  have hsL : 0 < s * L := mul_pos hs.1 hL0
  have hsT : t₀ + s * L < T := by nlinarith [hs.2]
  set r := t₀ + s * L / 2 with hr'
  set u := t₀ + s * L with hu'
  have r0 : 0 < r := by linarith [ht₀.1]
  have ru : r < u := by linarith
  have cr : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ r0.le
  have cu : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ (r0.trans ru).le
  have cT : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT0.le
  obtain ⟨i, n, s', hs', c, c1, -, c3, c4⟩ := hpc r.toNNReal u.toNNReal T.toNNReal
    (by rw [← NNReal.coe_lt_coe, cr, cu]; exact ru) (by rw [← NNReal.coe_lt_coe, cu, cT]; exact hsT) hTl
    (by
      rintro _ ⟨t, ht, rfl⟩
      have h1 : r ≤ t := cr ▸ NNReal.coe_le_coe.2 ht.1
      have h2 : (t : ℝ) ≤ T := cT ▸ NNReal.coe_le_coe.2 ht.2
      have := hup t ⟨by linarith, h2⟩
      unfold tr at this
      rwa [Real.toNNReal_coe] at this) univ univ_mem
  have q1 : r < s' := cr ▸ NNReal.coe_lt_coe.2 hs'.1
  have q2 : (s' : ℝ) < u := cu ▸ NNReal.coe_lt_coe.2 hs'.2
  have q3 : (s' : ℝ) < T := q2.trans hsT
  have eA : ((a.segment T.toNNReal).after (a.segment s')).map (translate x₀) = arc α s' T := by
    have h1 := after_seg h.cont s'.coe_nonneg q3 hinj
    rw [Real.toNNReal_coe] at h1
    rw [h1]
    exact map_arc q3.le hη.continuousOn (F := fun z => z + x₀) (by fun_prop)
  rw [eA] at c4
  have hc4 : Continuous α := hαc
  have eS : (arc α s' T).start = pt (α s') := by
    rw [arc_eq q3.le hαc.continuousOn, N4_3Rep.start_ofRaw]
    show pt (α (s' + (T - s') * ((0 : unitInterval) : ℝ))) = _
    congr 2; simp
  have eF : (arc α s' T).finish = pt (α T) := by
    rw [arc_eq q3.le hαc.continuousOn, N4_3Rep.finish_ofRaw]
    show pt (α (s' + (T - s') * ((1 : unitInterval) : ℝ))) = _
    congr 2; simp
  have hdA : c.finish = (arc α s' T).start := by
    rw [c3, eS]
    show pt (a.η s' + x₀) = pt (a.η (s' : ℝ).toNNReal + x₀)
    rw [Real.toNNReal_coe]
  have hne : (arc α s' T).start ≠ (arc α s' T).finish := by
    rw [eS, eF]
    exact fun h1 => q3.ne (hinj ⟨s'.coe_nonneg, q3.le⟩ ⟨hT0.le, le_rfl⟩ (add_right_cancel (OnePoint.coe_injective h1)))
  obtain ⟨h5, h6⟩ := trk_level (hr i) (d i) (n := n) le_rfl
  have h7 : (geometries hWin d (fun i => halfRay k θ b (d i) g) i n) = h5.crv := h6
  rw [h7] at c4
  obtain ⟨t, v, htv, hv, h8⟩ := exists_arc h5 (moves c1) hdA hne c4
  have hvL : v ∈ Lv k θ b (d i) g := ⟨n, hv⟩
  have hsub : Iic v ⊆ Lv k θ b (d i) g := N28_2Fin.low_alive hvL
  have hLα : ∀ q ∈ Icc (s' : ℝ) T, LocArc α q := by
    intro q hq
    obtain ⟨l, hl1, hl2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hTl
    have hl3 : T < l := cT ▸ NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hl1)
    have hs0 : (0 : ℝ) < s' := r0.trans q1
    refine ⟨min s' (l - T), lt_min hs0 (by linarith), hαc.continuousOn, fun x hx y hy hxy => ?_⟩
    have m1 := min_le_left (s' : ℝ) (l - T)
    have m2 := min_le_right (s' : ℝ) (l - T)
    have hin : ∀ {x : ℝ}, x ∈ Icc (q - min (s' : ℝ) (l - T)) (q + min (s' : ℝ) (l - T)) →
        0 ≤ x ∧ ((x.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun {x} hx => by
      have h0 : 0 ≤ x := by linarith [hx.1, hq.1]
      refine ⟨h0, lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hl2⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]
      linarith [hx.2, hq.2]
    have h5 := h.inj (hin hx).2.le (hin hy).2.le (add_right_cancel hxy)
    rwa [Real.toNNReal_eq_toNNReal_iff (hin hx).1 (hin hy).1] at h5
  obtain ⟨ς, e1, e2, hς⟩ := N28_4Fin.fol_of_piece q3 htv hLα
    (fun q hq => locArc_of_fine (hf i) q (hsub hq.2)) h8
  have hI : ∀ {ρ : ℝ}, ρ ∈ Icc s 1 → t₀ + ρ * L ∈ Icc (s' : ℝ) T := fun hρ =>
    ⟨by nlinarith [hρ.1], by nlinarith [hρ.2]⟩
  have h9 : ς (t₀ + 1 * L) = v := by rw [show t₀ + 1 * L = T by rw [hL]; ring]; exact e2
  refine ⟨i, fun ρ => ς (t₀ + ρ * L), ⟨hς.cont.comp (by fun_prop) fun ρ hρ => hI hρ, fun p hp q hq hpq =>
    hς.mono (hI hp) (hI hq) (by nlinarith), fun ρ hρ => hς.pos _ (hI hρ)⟩, hsub ?_, by show ς (t₀ + 1 * L) ∈ _; rw [h9]; exact hvL⟩
  have := hς.maps (hI ⟨le_rfl, hs.2.le⟩)
  rw [e2] at this
  exact this.2

end IGBlueprint.Lib.N43_2Fin
