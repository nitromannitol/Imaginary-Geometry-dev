import IGBlueprint.Lib.N72_3FinRun
import IGBlueprint.Lib.N72_3FinSgn
import IGBlueprint.Lib.N60_2FinTurn
import IGBlueprint.Lib.N60_2FinSep

/-!
# Node 72.3: the logarithm of the path up to the collision

`ae_run`: the path with its marks is a `Run` in the sense of 49.3. `lg p r s = i · (cover tip at the time T s)`. `lg_same`, `lg_end`: before the end equal points have
equal logarithms; the last point was visited before, with the logarithm smaller by `2π i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N23_1 (radialCoverTip)

variable {p : ConeProfile} {r : Radial} {t : ℝ≥0}

theorem all_offset (i : (markedWord p).Idx) : (markedWord p).offset i = 0 := by
  have h : ∀ d ∈ (markedWord p).data, d.2.2 = 0 := by
    intro d hd
    simp only [markedWord, ConeProfile.circular, List.mem_append, List.mem_singleton, List.mem_map] at hd
    rcases hd with (rfl | (⟨z, -, rfl⟩ | rfl) | ⟨z, -, rfl⟩) | rfl <;> rfl
  unfold CircleWord.offset CircleWord.turns
  rw [h _ (List.get_mem _ _)]; simp

/-- The equation of each mark. -/
theorem ae_marks (hp : Fit p) (h : ∀ᵐ r ∂rad p, r.life = ⊤) : ∀ᵐ r ∂rad p, ∀ (i : (markedWord p).Idx) (t : ℝ≥0),
    noCollisionTime (r.gap (markedWord p) i) t ∧ r.V i.val t = (markedWord p).v i + cotInt (r.gap (markedWord p) i) t := by
  have ho := marked_ordered hp.1
  have hP := prob_rad hp
  have hk : ¬ (markedWord p).killed := fun hk => by
    have h1 := ae_radial_valid_all (μ := -p.b / Real.sqrt p.K) (hK0 hp) ho
    obtain ⟨r, h2, h3⟩ := (h.and h1).exists
    have := h3.2.2 hk
    rw [h2] at this
    exact ENNReal.top_ne_zero this
  have h1 : ∀ᵐ r ∂rad p, ∃ B : Angle, r.solves p.K (-p.b / Real.sqrt p.K) (markedWord p) B := by
    obtain ⟨P, hP, F, X, hX, hXc, hL⟩ := exists_radialCode_experiment (μ := -p.b / Real.sqrt p.K) (hK0 hp) ho hk
    unfold rad
    rw [← hL]
    refine ae_radial_of_experiment hX.2.1 hXc ?_
    filter_upwards [hX.2.2.2.2] with c hc
    exact ⟨_, hc⟩
  filter_upwards [h, h1] with r h2 ⟨B, h4⟩ i t
  exact (h4.2 t (by rw [h2]; exact le_top)).2.2.1 i

/-- What is used of the path from now on. -/
structure Good (p : ConeProfile) (r : Radial) : Prop where
  sound : Sound p r
  run : N49_3Fin.Run (markedWord p) r
  mono : ∀ t, Monotone fun i => r.gap (markedWord p) i t
  first : r.firstFull (markedWord p) = T p r
  full : r.fullFusion (markedWord p) (T p r)

theorem ae_good (h72 : Used72_2) (hp : Fit p) : ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → Good p r := by
  have h0 := ae_all h72 hp
  filter_upwards [h0, ae_marks hp (h0.mono fun r h => h.2.life)] with r ⟨hs, hd⟩ hm hf
  obtain ⟨B, hrun⟩ := hs.run
  obtain ⟨-, b1, b2⟩ := hs.first hd.fuse
  have hg : ∀ i, r.gap (markedWord p) i = fun t => r.V i.val t - r.W t := fun i => funext fun t => by
    unfold Radial.gap; rw [all_offset, add_zero]
  have hfirst : ∀ i, i0 p ≤ i := fun i => Nat.zero_le _
  have hlast : ∀ i, i ≤ i1 p := fun i => Nat.le_sub_one_of_lt i.2
  have hv : ∀ i, r.V i.val 0 = (markedWord p).gap i := fun i => by
    have := hs.gap_init i
    rw [hg] at this; simp only [hs.init.1, sub_zero] at this; exact this
  refine ⟨hd, ⟨⟨hd.life, hd.valid, hd.zero, hd.cont⟩, hd.gen, ⟨i0 p, i1 p, all_offset _, all_offset _, ⟨hs.contV _, hs.contV _, ?_, ?_,
    fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩, fun t k => ⟨hrun.mono _ _ t (hfirst k), hrun.mono _ _ t (hlast k)⟩⟩,
    hrun.cont, ⟨_, hf⟩⟩, fun t i j hij => hrun.mono i j t hij, le_antisymm (csInf_le (OrderBot.bddBelow _) b1) (le_csInf ⟨_, b1⟩ b2), hf⟩
  · rw [hv, gap_i0, hs.init.1]
  · rw [hv, gap_i1, hs.init.1]; unfold fullTurn; ring
  · have := hrun.mono _ _ t (hfirst (i1 p)); rw [hg, hg] at this; linarith
  · have := (hrun.mem (i0 p) t).1; rw [hg] at this; linarith
  · have := (hrun.mem (i1 p) t).2; rw [hg] at this; linarith
  · have := (hm (i0 p) t).1; rwa [hg] at this
  · have := (hm (i1 p) t).1; rwa [hg] at this
  · rw [(hm (i0 p) t).2, hg, hs.init.2]
  · rw [(hm (i1 p) t).2, hg, hs.init.2]

/-! ### The logarithm -/

/-- The logarithm of the tip at the time `T s`. -/
def lg (p : ConeProfile) (r : Radial) (s : ℝ) : ℂ := Complex.I * radialCoverTip r.W ((T p r : ℝ) * s).toNNReal

namespace Good

variable (h : Good p r)
include h

theorem T_pos : (0 : ℝ) < T p r := h.sound.pos

theorem lg_cont : Continuous (lg p r) :=
  continuous_const.mul ((N23_1Fin.continuous_coverTip h.sound.gen).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))

theorem lg_zero : lg p r 0 = 0 := by
  unfold lg
  rw [mul_zero, Real.toNNReal_zero, N23_1.radialCoverTip_zero h.sound.cont (h.sound.gen.gen0 0), h.sound.seed]; simp

theorem lg_exp (s : ℝ) : Complex.exp (lg p r s) = r.tip ((T p r : ℝ) * s).toNNReal := N64_1Fin.exp_path h.sound.gen _

theorem lg_re (s : ℝ) : (lg p r s).re ≤ 0 := by
  have h1 := N49_3Fin.norm_tip h.sound.gen ((T p r : ℝ) * s).toNNReal
  rw [show radialTip r.W _ = r.tip _ from rfl, ← h.lg_exp, Complex.norm_exp] at h1
  exact Real.exp_le_one_iff.1 h1

/-- The turn at the collision. (ADAPTED COPY of `N60_3Fin.turn_run`.) -/
theorem turn : N60_2Fin.Turn (fun t => r.tip ((T p r : ℝ) * t).toNNReal) (lg p r) := by
  obtain ⟨hT, hpre, hend⟩ := N60_2Fin.sepStep (markedWord p) r h.run
  rw [h.first] at hT hpre hend
  have hT' := h.T_pos
  have himg : ∀ v ∈ Icc (0 : ℝ) 1, (fun t : ℝ => r.tip ((T p r : ℝ) * t).toNNReal) '' Icc 0 v = r.tip '' Icc 0 (T p r * v.toNNReal) := fun v hv => by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, ⟨zero_le, ?_⟩, rfl⟩
      rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv.1]
      exact mul_le_mul_of_nonneg_left hx.2 hT'.le
    · rintro _ ⟨s, hs, rfl⟩
      have h2 := NNReal.coe_le_coe.2 hs.2
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hv.1] at h2
      refine ⟨s / T p r, ⟨by positivity, by rw [div_le_iff₀ hT', mul_comm]; exact h2⟩, ?_⟩
      show r.tip ((T p r : ℝ) * (s / T p r)).toNNReal = _
      rw [mul_div_cancel₀ _ hT'.ne', Real.toNNReal_coe]
  refine N60_2Fin.turnStep _ _ h.lg_cont.continuousOn (fun t _ => h.lg_exp t) (fun t _ => N49_3Fin.norm_tip h.sound.gen _) (fun v hv => ?_) ?_
  · rw [himg v ⟨hv.1, hv.2.le⟩]
    refine hpre _ ?_
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hv.1]
    exact mul_lt_of_lt_one_right hT' hv.2
  · rw [himg 1 ⟨zero_le_one, le_rfl⟩, Real.toNNReal_one, mul_one]; exact hend

theorem lg_same {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) (e : Complex.exp (lg p r s) = Complex.exp (lg p r s')) : lg p r s = lg p r s' :=
  h.turn.same s hs s' hs' (by rw [h.lg_exp, h.lg_exp] at e; exact e)

/-- **The last point was visited one turn before.** -/
theorem lg_end : ∃ s ∈ Ico (0 : ℝ) 1, lg p r 1 = lg p r s + 2 * π * Complex.I := by
  obtain ⟨s, hs, e, -⟩ := h.turn.ends
  refine ⟨s, hs, ?_⟩
  have hsT : ((T p r : ℝ) * s).toNNReal < r.firstFull (markedWord p) := by
    rw [h.first, Real.toNNReal_lt_iff_lt_coe (mul_nonneg h.T_pos.le hs.1)]
    exact mul_lt_of_lt_one_right h.T_pos hs.2
  have e1 : ((T p r : ℝ) * 1).toNNReal = r.firstFull (markedWord p) := by rw [mul_one, Real.toNNReal_coe, h.first]
  have hf : ∀ i, r.gap (markedWord p) i (r.firstFull (markedWord p)) = 0 := by rw [h.first]; exact h.full
  have := signRight (by unfold markedWord; simp) all_offset h.mono h.run hf hsT (by simp only [e1] at e; exact e)
  unfold lg
  rw [e1, this]; ring

end Good

end IGBlueprint.Lib.N72_3Fin
