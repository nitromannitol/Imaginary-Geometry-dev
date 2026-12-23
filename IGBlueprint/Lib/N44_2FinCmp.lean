import IGBlueprint.Lib.N44_2FinCrv
import IGBlueprint.Lib.N44_2FinCov
import IGBlueprint.Lib.N44_2FinOne
import IGBlueprint.Lib.N44_1FinOrd
import IGBlueprint.Lib.N44_1FinFilArc

/-!
# Node 44.2, step `EdgeStep`: the frame at a seed

`Vr l r e`: the component of the target `e` after the past `closure (opening l r)`. `ve_eq`: at the visit of a seed before `e` it is the part which
the moved half path has not swallowed. `feet_out`: the target is not between the feet of the arms. `frame_of`: the frame `Frame` at this seed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N44_1Fin IGBlueprint.Lib.N43_5Fin IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N33_1FinBd (mob_target)
open IGBlueprint.Lib.N36_2Fin (Cell exists_cell)

/-- The component of the target after the past of a pair of arms. -/
def Vr (l r : Curve) (e : ℝ) : Set ℂ := {v | pt v ∈ activeRegion half (realPt e) (closure (opening l r))}

/-- The past of the seed `i`. -/
def Pa (c : Curve) (z : SeedList) (i : ℕ) : Set Sph := c.run '' Icc 0 (vis c z i)

/-- The time of the seed in the clock of the half path. -/
def tm (c : Curve) (z : SeedList) (e : ℝ) (t : ℕ → ℝ) (i : ℕ) : ℝ≥0 := (kc (tc c e) (yq z e) (t i)).toNNReal

/-- The half path to the target. -/
abbrev hz (c : Curve) (z : SeedList) (e : ℝ) : HalfPath := hq (tc c e) (yq z e)

/-! ### The feet -/

theorem ray_side {z : SeedList} {A : Side → ℕ → Curve} (hL : Legs z A) (i : ℕ) :
    ∃ p p' : ℝ, p < 0 ∧ 0 < p' ∧ (A .left i).finish = realPt p ∧ (A .right i).finish = realPt p' := by
  obtain ⟨p, hp, h1⟩ := hL.finish .left i
  obtain ⟨p', hp', h2⟩ := hL.finish .right i
  have h3 : 0 < (-1 : ℝ) * p := hp
  have h4 : 0 < (1 : ℝ) * p' := hp'
  exact ⟨p, p', by linarith, by linarith, h1.symm, h2.symm⟩

theorem ext_real {c : Curve} (hc : c.trace ⊆ closure half) {q x r : ℝ} (hq : c.finish = realPt q) (hr : 1 ≤ r)
    (h : (r : ℂ) * cayley (realPt x) ∈ ext c) : x = q ∨ r = 1 ∧ realPt x ∈ c.trace := by
  have hn : ∀ y : ℝ, ‖cayley (realPt y)‖ = 1 := fun y => N4_5.norm_cayley_ofReal y
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  have hnr : ‖(r : ℂ) * cayley (realPt x)‖ = r := by rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rcases h with ⟨y, hy, h1⟩ | ⟨r', hr', h1⟩
  · right
    have h2 : ‖cayley y‖ ≤ 1 := N5_3Fin.norm_toRound (hc hy)
    have h3 : r = 1 := le_antisymm (by rw [← hnr, ← h1]; exact h2) hr
    refine ⟨h3, ?_⟩
    rw [h3, Complex.ofReal_one, one_mul] at h1
    rwa [cayley_inj (hc hy) (real_cl x) h1] at hy
  · left
    dsimp only at h1
    rw [hq] at h1
    have h2 : r' = r := by
      have := congrArg norm h1
      rwa [hnr, norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr'.1])] at this
    rw [h2] at h1
    have h3 := cayley_inj (real_cl q) (real_cl x) (mul_left_cancel₀ h0 h1)
    exact_mod_cast (OnePoint.coe_injective h3).symm

/-- **A point of the line between the feet is in the past.** -/
theorem feet_in {z : SeedList} {A : Side → ℕ → Curve} (hL : Legs z A) (i : ℕ) {p p' e : ℝ} (h1 : (A .left i).finish = realPt p)
    (h2 : (A .right i).finish = realPt p') (hp : p < 0) (hp' : 0 < p') (he : e ∈ Ioo p p') (hl : realPt e ∉ (A .left i).trace)
    (hr : realPt e ∉ (A .right i).trace) : realPt e ∈ closure (opening (A .left i) (A .right i)) := by
  have hcl : ∀ s, (A s i).trace ⊆ closure half := fun s => hL.trace_cl s i
  have h0 : ∀ s, realPt 0 ∉ (A s i).trace := fun s => by have := hL.rough s i 0; simpa using this
  have hcr : Continuous fun x : ℝ => cayley (realPt x) := by
    refine (OrdAux.cayley_cont.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => real_cl x)
  have hoff : ∀ x ∈ Ioo p p', ∀ r : ℝ, 1 ≤ r → (1 < r ∨ x = 0 ∨ x = e) → (r : ℂ) * cayley (realPt x) ∉ ext (A .left i) ∪ ext (A .right i) := by
    rintro x hx r hr1 hc (h | h)
    · rcases ext_real (hcl _) h1 hr1 h with h3 | ⟨h3, h4⟩
      · exact hx.1.ne' h3
      · rcases hc with h5 | rfl | rfl
        exacts [h5.ne' h3, h0 _ h4, hl h4]
    · rcases ext_real (hcl _) h2 hr1 h with h3 | ⟨h3, h4⟩
      · exact hx.2.ne h3
      · rcases hc with h5 | rfl | rfl
        exacts [h5.ne' h3, h0 _ h4, hr h4]
  have hball : ∀ (x r : ℝ), 1 ≤ r → r ≤ 3/2 → (r : ℂ) * cayley (realPt x) ∈ Metric.ball (0:ℂ) 2 := fun x r h3 h4 => by
    rw [mem_ball_zero_iff, norm_mul, show ‖cayley (realPt x)‖ = 1 from N4_5.norm_cayley_ofReal x, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have h0m : (0:ℝ) ∈ Ioo p p' := ⟨hp, hp'⟩
  have hsub : uIcc 0 e ⊆ Ioo p p' := OrdConnected.uIcc_subset inferInstance h0m he
  -- the join
  set L₁ : Set ℂ := (fun r : ℝ => (r : ℂ) * cayley (realPt e)) '' Icc 1 (3/2) with hL1
  set L₂ : Set ℂ := (fun x : ℝ => ((3/2 : ℝ) : ℂ) * cayley (realPt x)) '' uIcc 0 e with hL2
  set L₃ : Set ℂ := (fun r : ℝ => (r : ℂ) * cayley (realPt 0)) '' Icc 1 (3/2) with hL3
  have c1 : IsPreconnected L₁ := isPreconnected_Icc.image _ (by fun_prop)
  have c2 : IsPreconnected L₂ := isPreconnected_uIcc.image _ (continuous_const.mul hcr).continuousOn
  have c3 : IsPreconnected L₃ := isPreconnected_Icc.image _ (by fun_prop)
  have m1 : ((3/2 : ℝ) : ℂ) * cayley (realPt e) ∈ L₁ := ⟨3/2, by norm_num, rfl⟩
  have m1' : ((3/2 : ℝ) : ℂ) * cayley (realPt e) ∈ L₂ := ⟨e, right_mem_uIcc, rfl⟩
  have m2 : ((3/2 : ℝ) : ℂ) * cayley (realPt 0) ∈ L₂ := ⟨0, left_mem_uIcc, rfl⟩
  have m2' : ((3/2 : ℝ) : ℂ) * cayley (realPt 0) ∈ L₃ := ⟨3/2, by norm_num, rfl⟩
  have hconn : IsPreconnected ((L₁ ∪ L₂) ∪ L₃) := (c1.union _ m1 m1' c2).union _ (.inr m2) m2' c3
  have hin : (L₁ ∪ L₂) ∪ L₃ ⊆ Metric.ball (0:ℂ) 2 \ (ext (A .left i) ∪ ext (A .right i)) := by
    rintro _ ((⟨r, hr', rfl⟩ | ⟨x, hx, rfl⟩) | ⟨r, hr', rfl⟩)
    · exact ⟨hball e r hr'.1 hr'.2, hoff e he r hr'.1 (.inr (.inr rfl))⟩
    · exact ⟨hball x (3/2) (by norm_num) le_rfl, hoff x (hsub hx) (3/2) (by norm_num) (.inl (by norm_num))⟩
    · exact ⟨hball 0 r hr'.1 hr'.2, hoff 0 h0m r hr'.1 (.inr (.inl rfl))⟩
  have hc0 : cayley (realPt 0) = -1 := by
    show (((0:ℝ):ℂ) - Complex.I) / (((0:ℝ):ℂ) + Complex.I) = -1
    rw [Complex.ofReal_zero, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]
  have hem : cayley (realPt e) ∈ early (A .left i) (A .right i) := by
    refine hconn.subset_connectedComponentIn (.inr ⟨1, by norm_num, ?_⟩) hin (.inl (.inl ⟨1, by norm_num, ?_⟩))
    · simp only [Complex.ofReal_one, one_mul, hc0]
    · simp only [Complex.ofReal_one, one_mul]
  have hO : IsOpen (early (A .left i) (A .right i)) :=
    (Metric.isOpen_ball.sdiff ((OrdAux.isClosed_ext (hcl _)).union (OrdAux.isClosed_ext (hcl _)))).connectedComponentIn
  rw [mem_closure_iff]
  intro O hO' heO
  have h3 := (OrdAux.cayley_cont _ (real_cl e)).preimage_mem_nhdsWithin (hO.mem_nhds hem)
  obtain ⟨Q, hQ, heQ, h4⟩ := mem_nhdsWithin.1 h3
  obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := mem_closure_iff.1 (real_cl e) _ (hO'.inter hQ) ⟨heO, heQ⟩
  exact ⟨q, hq1, hq3, h4 ⟨hq2, subset_closure hq3⟩⟩

/-! ### The component of the target -/

section
variable {z : SeedList} {A : Side → ℕ → Curve} {c : Curve} {e : ℝ} (hL : Legs z A) (hF : Fills z A c)

include hF in
theorem pa_eq (i : ℕ) : Pa c z i = closure (opening (A .left i) (A .right i)) := hF.past_eq i

theorem pa_closed (c : Curve) (z : SeedList) (i : ℕ) : IsClosed (Pa c z i) := isClosed_run c _ _

include hF in
theorem e_off (he : e ≠ 0) {i : ℕ} : i ∈ Jq c z e ↔ realPt e ∉ Pa c z i := by
  obtain ⟨a1, a2, a3, a4⟩ := Te_facts hF he
  constructor
  · rintro h ⟨s, hs, h1⟩
    exact a4 s hs.1 (hs.2.trans_lt h) h1
  · intro h
    by_contra h1
    exact h ⟨Te c e, ⟨a1.le, not_lt.1 h1⟩, a3⟩

include hL in
theorem arms_cl (s : Side) (i : ℕ) : (A s i).trace ⊆ closure half := hL.trace_cl s i

/-- A connected set which meets `C` and its complement meets the frontier. -/
theorem meets_frontier {S C : Set Sph} (hS : IsPreconnected S) {u v : Sph} (hu : u ∈ S) (hu' : u ∈ C) (hv : v ∈ S) (hv' : v ∉ C) :
    (S ∩ frontier C).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  have h1 : S ⊆ interior C ∪ (closure C)ᶜ := fun x hx => by
    by_contra h2
    rw [mem_union, not_or] at h2
    have : x ∈ S ∩ frontier C := ⟨hx, not_not.1 h2.2, h2.1⟩
    rw [hn] at this; exact this
  have h3 : u ∈ interior C := (h1 hu).resolve_right fun h => h (subset_closure hu')
  have h4 : v ∈ (closure C)ᶜ := (h1 hv).resolve_left fun h => hv' (interior_subset h)
  obtain ⟨x, -, h5, h6⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl h1 ⟨u, hu, h3⟩ ⟨v, hv, h4⟩
  exact h6 (subset_closure (interior_subset h5))

include hF in
/-- **The component of the target is a component off the arms.** -/
theorem vr_comp {i : ℕ} (hi : realPt e ∉ Pa c z i) : IsComp (off2 (A .left i) (A .right i)) (Vr (A .left i) (A .right i) e) := by
  have hC := pa_closed c z i
  have hcl := exists_cell hC (real_cl e) hi
  have hfr : half ∩ frontier (Pa c z i) = half ∩ ((A .left i).trace ∪ (A .right i).trace) := hF.past_front i
  have hVr : Vr (A .left i) (A .right i) e = pt ⁻¹' activeRegion half (realPt e) (Pa c z i) := by rw [pa_eq hF i]; rfl
  rw [hVr]
  obtain ⟨q, hq⟩ := hcl.nonempty
  obtain ⟨p, hp, rfl⟩ := (hcl.sub hq).1
  have hsub : pt ⁻¹' activeRegion half (realPt e) (Pa c z i) ⊆ off2 (A .left i) (A .right i) := fun v hv => by
    have h1 := hcl.sub hv
    refine ⟨N6_6.mem_of_pt_mem_half h1.1, fun h2 => h1.2 ?_⟩
    have h3 : pt v ∈ half ∩ ((A .left i).trace ∪ (A .right i).trace) := ⟨h1.1, h2⟩
    rw [← hfr] at h3
    exact hC.frontier_subset h3.2
  refine ⟨p, hsub hq, Subset.antisymm ?_ ?_⟩
  · have h1 : IsPreconnected (pt ⁻¹' activeRegion half (realPt e) (Pa c z i)) :=
      hcl.conn.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap fun q hq => by
        obtain ⟨v, -, rfl⟩ := (hcl.sub hq).1; exact ⟨v, rfl⟩
    exact h1.subset_connectedComponentIn hq hsub
  · intro v hv
    set W := connectedComponentIn (off2 (A .left i) (A .right i)) p with hW
    have h1 : IsPreconnected (pt '' W) := isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
    have h2 : W ⊆ off2 (A .left i) (A .right i) := connectedComponentIn_subset _ _
    have h3 : pt p ∈ pt '' W := ⟨p, mem_connectedComponentIn (hsub hq), rfl⟩
    have h4 : pt '' W ⊆ (Pa c z i)ᶜ := by
      by_contra hn
      obtain ⟨u, hu, hu'⟩ := not_subset.1 hn
      obtain ⟨x, hx, hx'⟩ := meets_frontier h1 hu (not_not.1 hu') h3 (hcl.sub hq).2
      obtain ⟨y, hy, rfl⟩ := hx
      have h5 : pt y ∈ half ∩ frontier (Pa c z i) := ⟨⟨y, (h2 hy).1, rfl⟩, hx'⟩
      rw [hfr] at h5
      exact (h2 hy).2 h5.2
    show pt v ∈ activeRegion half (realPt e) (Pa c z i)
    rw [show activeRegion half (realPt e) (Pa c z i) = _ from hcl.comp_eq hq]
    refine h1.subset_connectedComponentIn h3 ?_ ⟨v, hv, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, (h2 hu).1, rfl⟩, h4 ⟨u, hu, rfl⟩⟩

section
variable (he : e ≠ 0) {t : ℕ → ℝ} (hv : Vst (tc c e) (Jq c z e) (yq z e) t)
  (hpart : ∀ i ∈ Jq c z e, ((tc c e).part 0 (t i)).trace = targetMap (-e) '' (c.run '' Icc 0 (vis c z i))) {i : ℕ} (hi : i ∈ Jq c z e)
include hv hpart hi

theorem track_eq : pt '' (hz c z e).track (tm c z e t i) = targetMap (-e) '' Pa c z i := by
  rw [← hv.follows.past, show tq (tc c e) (yq z e) (tm c z e t i) = t i from (hv.at_seed hi).1, hpart i hi]
  rfl

include he hF in
/-- **The component of the target is the part which is not swallowed.** -/
theorem ve_eq : Ve (hz c z e) (tm c z e t i) e = Vr (A .left i) (A .right i) e := by
  have hm := mob_target he
  have h1 := hv.follows.surv (tm c z e t i)
  rw [show tq (tc c e) (yq z e) (tm c z e t i) = t i from (hv.at_seed hi).1] at h1
  have h2 : activeRegion half pole (targetMap (-e) '' Pa c z i) = pt '' (hz c z e).exterior (tm c z e t i) := by
    rw [← h1]
    show _ = activeRegion half pole (((tc c e).part 0 (t i)).trace)
    rw [hpart i hi]; rfl
  have hPcl : targetMap (-e) '' Pa c z i ⊆ closure half := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact (mob_target (neg_ne_zero.2 he)).closed (hF.cross.2.2 ▸ ⟨s, ⟨hs.1, hs.2.trans (vis_spec hF.visits i).1.2⟩, rfl⟩)
  have h3 := N36_2Fin.Phy.active_map hm.cont.continuousOn hm.bij.1.injOn hPcl N17_2Chart.pole_mem
  have h4 : targetMap e '' (targetMap (-e) '' Pa c z i) = Pa c z i := by
    rw [← image_comp, show targetMap e ∘ targetMap (-e) = id from funext fun x => targ_inv' he x, image_id]
  rw [hm.half.image_eq, h4, h2, ext_eq hv.follows.valid] at h3
  have h5 : targetMap e '' (pt '' (QuantumZipper.H \ Kf (hz c z e) (tm c z e t i))) = pt '' Ve (hz c z e) (tm c z e t i) e := by
    unfold Ve
    rw [image_image, image_image]
    refine image_congr fun v hv => ?_
    rw [target_pt (H_ne' hv.1), psi_val (H_ne' hv.1)]
  rw [h5] at h3
  ext v
  show _ ↔ pt v ∈ activeRegion half (realPt e) (closure (opening (A .left i) (A .right i)))
  rw [← pa_eq hF i, show activeRegion half (realPt e) (Pa c z i) = _ from h3]
  exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨u, hu, h⟩ => OnePoint.coe_injective h ▸ hu⟩

include hF he in
theorem track_dense {v : ℂ} (hvt : v ∈ (hz c z e).track (tm c z e t i)) : v ∈ closure ((hz c z e).track (tm c z e t i) ∩ QuantumZipper.H) := by
  have hm := mob_target (neg_ne_zero.2 he)
  have h1 := track_eq hv hpart hi
  have h2 : pt v ∈ targetMap (-e) '' Pa c z i := h1 ▸ ⟨v, hvt, rfl⟩
  obtain ⟨p, hp, h3⟩ := h2
  have h4 : p ∈ closure (Pa c z i ∩ half) := by
    rw [pa_eq hF i] at hp ⊢
    have h9 : opening (A .left i) (A .right i) ⊆ closure (opening (A .left i) (A .right i)) ∩ half := fun q hq => ⟨subset_closure hq, hq.1⟩
    exact closure_mono h9 hp
  have h5 : pt v ∈ closure (pt '' ((hz c z e).track (tm c z e t i) ∩ QuantumZipper.H)) := by
    rw [← h3]
    have h8 : targetMap (-e) '' (Pa c z i ∩ half) ⊆ pt '' ((hz c z e).track (tm c z e t i) ∩ QuantumZipper.H) := ?_
    · exact closure_mono h8 (image_closure_subset_closure_image hm.cont (mem_image_of_mem _ h4))
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    have h6 : targetMap (-e) q ∈ pt '' (hz c z e).track (tm c z e t i) := h1 ▸ ⟨q, hq, rfl⟩
    obtain ⟨u, hu, h7⟩ := h6
    exact ⟨u, ⟨hu, N6_6.mem_of_pt_mem_half (h7 ▸ hm.half.mapsTo hq')⟩, h7⟩
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
  exact h5

include hF hL he in
/-- **The frame at a seed before the target.** -/
theorem frame_of : ∃ p p', Frame (hz c z e) (tm c z e t i) e (z i) (A .left i) (A .right i) p p' := by
  obtain ⟨p, p', hp, hp', h1, h2⟩ := ray_side hL i
  have hoff := (e_off hF he).1 hi
  have hls : ∀ s, realPt e ∉ (A s i).trace := fun s h => hoff ((arm_past hL hF s i).1 h)
  refine ⟨p, p', hv.follows.valid, he, ⟨hL.seeds.1.1 ⟨i, rfl⟩, hL.simple _ i, hL.simple _ i, hL.start _ i, hL.start _ i, hL.finish .left i,
    hL.finish .right i, hL.inside .left i, hL.inside .right i, ?_⟩, h1, h2, hp.trans hp', ?_, hls _, hls _, hL.rough _ i, hL.rough _ i, ?_,
    fun v hv' => track_dense hF he hv hpart hi hv'⟩
  · have := hL.cross .left i i
    rw [ite_eq_left rfl] at this; exact this
  · by_contra hn
    push Not at hn
    have h3 : e ≠ p := fun h => hls .left ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h]; exact h1⟩
    have h4 : e ≠ p' := fun h => hls .right ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h]; exact h2⟩
    refine hoff ?_
    rw [pa_eq hF i]
    exact feet_in hL i h1 h2 hp hp' ⟨lt_of_le_of_ne hn.1 h3.symm, lt_of_le_of_ne hn.2 h4⟩ (hls _) (hls _)
  · rw [ve_eq hF he hv hpart hi]
    exact vr_comp hF hoff

end

end

end IGBlueprint.Lib.N44_2Fin
