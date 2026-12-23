import IGBlueprint.Lib.N72_7FinFdeTip
import IGBlueprint.Lib.N72_7FinFdeCrv
import IGBlueprint.Lib.N72_7FinFtuInd
import IGBlueprint.Lib.N47_3FinOne
import IGBlueprint.Lib.N42_4FinGtp

/-!
# Node 72.7: `EndStep`

**`endStep : EndStep`**: in the new program the strand of the last angle ends at its visit to the line beyond `-m`. There only the left side is dead, and no vertex is ahead,
so the program runs along the line to infinity, which is `m` in the old coordinate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_3Fin (realPt_inj realPt_zero)

local notation "I" => unitInterval

variable {k θ m e κ q : ℝ}

theorem target_real {x : ℝ} (h : m + x ≠ 0) : targetMap m (realPt x) = realPt (m * x / (m + x)) := by
  have h' : (m : ℂ) + (x : ℂ) ≠ 0 := by exact_mod_cast h
  refine (ite_eq_right fun h0 => h' (by rw [h0]; ring)).trans (congrArg pt ?_)
  push_cast; rfl

theorem target_q (hm : 0 < m) (hq : m < q) : m * q / (m - q) < -m ∧ targetMap m (realPt (m * q / (m - q))) = realPt q := by
  have h1 : m - q < 0 := by linarith
  have h0 : m - q ≠ 0 := h1.ne
  have h2 : m + m * q / (m - q) = m ^ 2 / (m - q) := by field_simp; ring
  have h3 : m ^ 2 / (m - q) < 0 := div_neg_of_pos_of_neg (by positivity) h1
  refine ⟨by linarith, ?_⟩
  rw [target_real (by rw [h2]; exact h3.ne), h2]
  congr 1; field_simp

theorem target_seg (hm : 0 < m) (hq : m < q) {t : ℝ} (ht : t ≤ m * q / (m - q)) : targetMap m (realPt t) ∈ realPt '' uIcc q m := by
  have h1 : m - q < 0 := by linarith
  have h2 := (target_q hm hq).1
  have h3 : m + t < 0 := by linarith
  refine ⟨m * t / (m + t), ?_, (target_real h3.ne).symm⟩
  rw [uIcc_of_ge hq.le]
  have h4 : m * t / (m + t) = m - m ^ 2 / (m + t) := by rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff h3.ne]; ring
  have h5 : m ^ 2 / (m + t) < 0 := div_neg_of_pos_of_neg (by positivity) h3
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff_of_neg h3]
  rw [le_div_iff_of_neg h1] at ht
  nlinarith

theorem ray_facts (s : Side) : (alongRay s).trace ⊆ closure half ∧ (alongRay s).start = pt 0 ∧ (alongRay s).finish = pole := by
  refine ⟨?_, N7_4Fin.alongRay_start s, ?_⟩
  · rw [N7_3Fin.alongRay_trace]
    rintro _ (rfl | ⟨x, -, rfl⟩)
    · exact N1_1.pole_mem_closure_half
    · exact N7_3Fin.realPt_mem x
  · rw [N14_1.alongRay_eq, N4_3Rep.finish_ofRaw]
    exact ite_eq_right (lt_irrefl _)

/-- **The walk along the line.** `f` is the chart at the visit, `q₁` the past; to the left of the tip the chart is real and beyond `q''`. -/
theorem turned_of {R q₁ X P : Curve} {f : SphereMap} {q'' : ℝ} (hm : 0 < m) (hq : m < q) (hq'' : q'' = m * q / (m - q)) (hf : Geo f q₁)
    (hend : q₁.finish = realPt q'') (hray : ∀ r ∈ Side.left.ray, ∃ t ≤ q'', f (realPt r) = realPt t) (hR : R = q₁.join ((alongRay .left).map f)) (hT : Tame R)
    (hP : q₁.map (targetMap m) = P) (hX : X.Prefix q₁) (hXe : X.finish ≠ realPt q'') :
    halfChord R ∧ R.Simple ∧ ∃ κ₀ κ₁ κ : ℝ, 0 ≤ κ₀ ∧ κ₀ ≤ κ₁ ∧ κ₁ < κ ∧ κ < 1 ∧ R.part 0 κ₀ = X ∧
      (∃ c ∈ Ico (0 : ℝ) 1, (R.part κ₁ κ).map (targetMap m) = P.part c 1) ∧ (R.part κ 1).map (targetMap m) = linePiece q m := by
  have hq0 : q'' ≠ 0 := by have := (target_q hm hq).1; rw [hq'']; linarith
  obtain ⟨r1, r2, r3⟩ := ray_facts .left
  obtain ⟨m1, m2, m3⟩ := N7_3Fin.map_facts r1 hf.cont
  rw [r2, hf.tip, hend] at m1
  rw [r3, hf.inf] at m2
  have hstart : q₁.start = pt 0 := hf.start
  obtain ⟨κ₁, h1, h2, h3, h4⟩ := N1_1J.join_parts (a := q₁) (b := (alongRay .left).map f) (hend.trans m1.symm)
    ⟨1, N60_4Fin.i1, by
      show q₁.finish ≠ q₁.start
      rw [hend, hstart]
      exact fun h => hq0 (realPt_inj (h.trans realPt_zero.symm))⟩ (by rw [m1, m2]; exact realPt_ne_pole _)
  rw [← hR] at h3 h4
  have hfin : R.finish = pole := by
    have := congrArg Curve.finish h4
    rwa [m2, N1_1J.part_finish] at this
  have hsim : R.Simple := hT.simple ⟨R.start, ⟨0, N60_4Fin.i0, rfl⟩, R.finish, ⟨1, N60_4Fin.i1, rfl⟩, by
    rw [hT.start, hfin]; exact OnePoint.coe_ne_infty _⟩
  refine ⟨⟨hT.start, hfin, hT.sub⟩, hsim, ?_⟩
  obtain ⟨κ₀, a1, a2, a3, t, ht, a4⟩ := cut_pre h1 h3 hX (by rw [hend]; exact hXe)
  have hTm := N33_1Fin.continuous_targetMap hm.ne'
  have hTi := target_inj hm.ne'
  refine ⟨κ₀, κ₀, κ₁, a1, le_rfl, a2, h2, a3, ?_, ?_⟩
  · rw [a4, ← hP]; exact tail_map hTm hTi ht
  · obtain ⟨n1, n2, n3⟩ := N7_4Fin.map_facts' (c := R.part κ₁ 1) (f := targetMap m) hTm.continuousOn
    refine seg_eq (N7_4Fin.simple_map' ?_ hTm.continuousOn hTi.injOn) hq.ne' ?_ ?_ ?_
    · exact N4_5B.simple_part hsim h1.le h2 le_rfl
    · refine n1.trans ?_
      show targetMap m (R.part κ₁ 1).start = _
      rw [h4, m1, hq'']; exact (target_q hm hq).2
    · refine n2.trans ?_
      show targetMap m (R.part κ₁ 1).finish = _
      rw [h4, m2]; rfl
    · rw [n3, h4, m3, image_image]
      rintro _ ⟨z, hz, rfl⟩
      rw [N7_3Fin.alongRay_trace] at hz
      show targetMap m (f z) ∈ _
      rcases hz with rfl | ⟨x, hx, rfl⟩
      · rw [hf.inf]; exact ⟨m, right_mem_uIcc, rfl⟩
      · have hx' : 0 ≤ Side.left.sign * x := hx
        rcases hx'.eq_or_lt with h | h
        · have h0 : x = 0 := (mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne _)
          have h5 : f (realPt x) = realPt q'' := by rw [h0, realPt_zero, hf.tip, hend]
          rw [h5]; exact target_seg hm hq hq''.le
        · obtain ⟨t, ht, h5⟩ := hray x h
          rw [h5]; exact target_seg hm hq (hq'' ▸ ht)

theorem endStep : EndStep := by
  intro k θ m e κ q y s b' v g c N M T T' hk hb hv hP hm hmq hNM hpast C hidx hl hrun hrun' hok hTl hTy hey hq hfirst hT' hM
  have he := hl.pe
  have hκ := hl.pk
  have hC : St k b' (up v θ s) C := hP.st M
  obtain ⟨hfit, -⟩ := hC.live hl.live'
  set i := foreverTurn θ s with hi0
  have hi : (up v θ s)[C.index]? = some i := by rw [hidx]; exact up_last
  have hiU : i ∈ up v θ s := List.mem_of_getElem? hi
  have hlen : (up v θ s).length = v.length + 1 := by unfold up; simp
  have hne : ¬ C.ended (up v θ s) := by
    rintro (h | h)
    · rw [hl.live'] at h; exact Bool.false_ne_true h
    · rw [hidx, hlen] at h; omega
  have hg := hP.launch M i hi hrun'
  set a := c.strand k θ with ha
  set a' := C.state.strand k θ with ha'
  have hreg : Reg (C.state.turn k θ) a' := hg.ok.reg
  have hv' : (C.state.turn k θ).ordered := turnW_ordered hfit.ord _
  have hTl' : (T' : ℝ≥0∞) ≤ a'.life := hT'.le
  -- the visit
  have hx : e + κ * rt e κ y ≠ 0 ∧ mr e κ (rt e κ y) = y := mr_inv he hκ hey.ne'
  have hey' : e - y < 0 := by linarith
  have hx1 : e + κ * rt e κ y < 0 := by
    have h1 : e - y ≠ 0 := hey'.ne
    have h2 : e + κ * rt e κ y = e ^ 2 / (e - y) := by unfold rt; field_simp; ring
    rw [h2]; exact div_neg_of_pos_of_neg (by positivity) hey'
  have hx0 : rt e κ y < 0 := by nlinarith
  have hvis : a'.η T' = ((rt e κ y : ℝ) : ℂ) := by
    obtain ⟨σ, -, -, -, h4, h5⟩ := hM
    have h6 := h5 T' ⟨bot_le, le_rfl⟩
    rw [h4, hTy] at h6
    have h7 : mv e κ (realPt (rt e κ y)) = realPt y := (mv_real hx.1).trans (congrArg realPt hx.2)
    exact OnePoint.coe_injective (mv_inj he hκ (h6.symm.trans h7.symm))
  have hT0 : 0 < T := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hok.reg.gen.1.1] at hTy
    have : (0 : ℝ) = y := by exact_mod_cast hTy
    linarith
  have hT0' : 0 < T' := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, hreg.gen.1.1] at hvis
    have : (0 : ℝ) = rt e κ y := by exact_mod_cast hvis
    linarith
  obtain ⟨hq1, hq2⟩ := target_q hm hmq
  set q'' := m * q / (m - q) with hq''
  have hfx : C.state.chart (realPt (rt e κ y)) = realPt q'' := by
    refine target_inj hm.ne' ((hl.chart _ (N7_3Fin.realPt_mem _)).trans ?_)
    rw [hq2, mv_real hx.1, show mr e κ (rt e κ y) = y from hx.2, hq]
  have hray0 : rt e κ y ∈ Side.left.ray := show 0 < (-1 : ℝ) * rt e κ y by linarith
  have hseen : realPt q'' ∉ C.state.past.trace := by
    rw [← hfx]; exact hfit.exp_strand hk.1 hiU hg.ok hTl' hray0 hvis
  -- the active stage
  have hft : ftime C k i = T' := by
    show min ⊤ a'.life = _
    rw [min_eq_right le_top, hT']
  have hfl : ftime C k i < ⊤ := by rw [hft]; exact ENNReal.coe_lt_top
  have hS1 := atStage_succ (k := k) (b := b') (u := up v θ s) (h := g) M
  rw [show Outward.atStage k b' (up v θ s) g M = C from rfl, step_flow hne hi hrun', flow_fin hfl] at hS1
  simp only [hft, ENNReal.toNNReal_coe] at hS1
  set C₁ := Outward.atStage k b' (up v θ s) g (M + 1) with hC₁
  have hunused : ¬ i.test C.log (C.state.strand k i.θ) ≤ (C.state.strand k i.θ).life := by
    show ¬ (⊤ : ℝ≥0∞) ≤ a'.life
    rw [← hT']; exact not_le.2 ENNReal.coe_lt_top
  have hidx1 : C₁.index = v.length := by rw [hS1]; exact (ite_eq_right hunused).trans hidx
  have hlive1 : C₁.state.done = false := by rw [hS1]
  have hchart1 : C₁.state.chart = C.state.chart ∘ a'.zipChart T' := by rw [hS1]; rfl
  have hpast1 : C₁.state.past = C.state.past.join ((a'.segment T').map C.state.chart) := by rw [hS1]; rfl
  have hturn1 : C₁.state.turn k θ = turnW k (a'.reword (C.state.turn k θ) T') 0 := by
    rw [turn_eq, hS1]; show turnW k _ (θ - θ) = _; rw [sub_self]; rfl
  have hC1 : St k b' (up v θ s) C₁ := hP.st (M + 1)
  obtain ⟨hfit1, -⟩ := hC1.live hlive1
  have hi1 : (up v θ s)[C₁.index]? = some i := by rw [hidx1]; exact up_last
  have hne1 : ¬ C₁.ended (up v θ s) := by
    rintro (h | h)
    · rw [hlive1] at h; exact Bool.false_ne_true h
    · rw [hidx1, hlen] at h; omega
  -- the tip
  have hsites : ∀ u ∈ (C.state.turn k θ).sites .left, rt e κ y ≤ u := fun u hu => by
    rcases eq_or_ne u 0 with h | h
    · rw [h]; exact hx0.le
    · have h1 := hl.none' u ((turn_sites _ _ h).1 hu)
      nlinarith
  have htip := tip_left hk hv' hreg hT0' hTl' hx0 hvis hsites
  obtain ⟨e1, e2, e3⟩ := end_ready (k := k) hv' hreg hT0' hTl' hx0 hvis (cum_end hk.1 hl hfit.ord hx1) (fun r hr => (htip r hr).1) s
  -- the walk
  have hrun1 : ¬ C₁.state.runs k i.θ := fun h => by
    have h1 := (ready_iff.1 h.2).2 .left
    rw [show C₁.state.turn k i.θ = _ from hturn1, e1] at h1
    exact lt_irrefl _ h1
  have hside : wside C₁ k i = .left := by unfold wside; rw [show C₁.state.turn k i.θ = _ from hturn1]; exact e2
  have hwt : wtime C₁ k i = ⊤ := by
    unfold wtime
    rw [hside, show C₁.state.turn k i.θ = _ from hturn1, e3]; exact min_self _
  have hS2 := atStage_succ (k := k) (b := b') (u := up v θ s) (h := g) (M + 1)
  rw [← hC₁, step_walk hne1 hi1 hrun1, walk_top hwt, hside] at hS2
  have hdone : (Outward.atStage k b' (up v θ s) g (M + 1 + 1)).state.done = true := by rw [hS2]
  have hres : Outward.result k b' (up v θ s) g = Outward.atStage k b' (up v θ s) g (M + 1 + 1) :=
    N42_4Fin.result_at (Or.inl hdone) fun j hj h => hne1 (by rw [hC₁, atStage_ended (Nat.lt_succ_iff.1 hj) h]; exact h)
  have hR : cu k b' (up v θ s) g = C₁.state.past.join ((alongRay .left).map C₁.state.chart) := by unfold cu; rw [hres, hS2]
  have htame : Tame (cu k b' (up v θ s) g) := by unfold cu; rw [hres]; exact (hP.st _).tame
  have hZ0 : C₁.state.past.finish = realPt q'' := by
    rw [← hfit1.geo.tip, hchart1]
    show C.state.chart (a'.zipChart T' (pt 0)) = _
    rw [(hreg.geo hT0' hTl').tip, seg_fin hreg, hvis]; exact hfx
  have hpre : (cu k b' v g).Prefix C₁.state.past := by
    rw [← hpast]; exact N47_3Fin.run_pre hk hP (hNM.trans M.le_succ)
  have hpre' : (cu k b' v g).Prefix C.state.past := by rw [← hpast]; exact N47_3Fin.run_pre hk hP hNM
  unfold Turned
  refine turned_of hm hmq hq'' hfit1.geo hZ0 (fun r hr => ?_) hR htame ?_ hpre ?_
  · obtain ⟨-, u, hu, h1⟩ := htip r hr
    rw [hchart1]
    show ∃ t ≤ q'', C.state.chart (a'.zipChart T' (realPt r)) = realPt t
    rw [h1]
    obtain ⟨t, h2, -, h3⟩ := hfit.geo.mono .left _ hray0 u (by simp only [Side.sign]; linarith) q'' hfx hseen
    simp only [Side.sign] at h3
    exact ⟨t, by linarith, h2⟩
  · rw [hpast1]
    exact past_mat hm he hκ hfit.geo hl.chart hl.past hok.reg.cont hreg hTl' hT0 hM
  · intro h
    obtain ⟨τ, hτ, h1⟩ := hpre'
    refine hseen ?_
    rw [← h, ← h1, N1_1J.part_finish]
    exact ⟨τ, hτ, rfl⟩

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
