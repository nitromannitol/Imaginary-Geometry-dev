import IGBlueprint.Lib.N65_3FinBiH
import IGBlueprint.Lib.N65_4FinK1
import IGBlueprint.Lib.N65_4FinK3

/-!
# Node 65.3, `MatchStep`: what is used about one fusion

`Lvl d`: the facts of one fusion (`Two`, no bank of the next level runs along the line, the joined banks are the banks of the lifted path, the fronts). `lvl_ae`: they hold almost surely.
`low_trk`: the new part of a bank is the image of the bank of the next level under the chart `Ph` of the time of the fusion.
`Lvl.same`, `Lvl.first`: before the fusion equal tips have equal lifts, and the lifted path comes to `rPlus` only at the fusion. `Lvl.free`: before the fusion a point of the circle is free.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Stp Is Ph ph wp lc liftC wp_ne wc_wp wp_wc wp_inj tip_of)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_zero radialCoverTip_exp)
open IGBlueprint.Lib.N23_1Fin (AllGen continuous_coverTip)
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N64_1Fin (spot)
open IGBlueprint.Lib.N65_4Fin (Facts Two FrontsOk pic_trk bank_split joined_bank)
open IGBlueprint.Fusion (parentArm)

/-- What is used about one fusion. -/
structure Lvl (d : Fusion) : Prop where
  two : Two d
  leave : ∀ (s : Side) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 → ∃ T ∈ Ioo a b, (parentArm (N65_4Fin.low d) s).run T ∈ half
  is : Is (joined d) (liftC (Fusion.r d))
  fronts : FrontsOk d

variable {d : Fusion}

/-- **Before the fusion equal tips have equal lifts.** -/
theorem Lvl.same (h : Lvl d) {u₁ u₂ : ℝ≥0} (h1 : u₁ < Fusion.time d) (h2 : u₂ < Fusion.time d) (e : (Fusion.r d).tip u₁ = (Fusion.r d).tip u₂) :
    radialCoverTip (Fusion.r d).W u₁ = radialCoverTip (Fusion.r d).W u₂ := by
  have hF := h.two.base.good'.fused
  have hA := h.two.base.good.run.gen
  have hT := hF.time
  have hT' : (0 : ℝ) < Fusion.time d := by exact_mod_cast hT
  have hT0 : (Fusion.time d : ℝ) ≠ 0 := hT'.ne'
  have ht : ∀ u : ℝ≥0, ((Fusion.time d : ℝ) * (u / Fusion.time d)).toNNReal = u := fun u => by
    rw [mul_div_cancel₀ _ hT0, Real.toNNReal_coe]
  have hm : ∀ u < Fusion.time d, (u : ℝ) / Fusion.time d ∈ Ico (0 : ℝ) 1 := fun u hu => ⟨by positivity, (div_lt_one hT').2 (by exact_mod_cast hu)⟩
  have h3 := (hF.turn (fun x => Complex.I * radialCoverTip (Fusion.r d).W ((Fusion.time d : ℝ) * x).toNNReal)
    (continuous_const.mul ((continuous_coverTip hA).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
    fun x _ => radialCoverTip_exp hA.cont (hA.gen0 _)).same _ (hm u₁ h1) _ (hm u₂ h2) (by simp only [ht]; exact e)
  simp only [ht] at h3
  exact mul_left_cancel₀ Complex.I_ne_zero h3

/-- The time of the birth: the lift comes to `rMinus`, one turn before `rPlus`. -/
theorem Lvl.birth (h : Lvl d) : ∃ m < Fusion.time d, rPlus d = wp (lc (Fusion.r d) (Fusion.time d)) ∧
    radialCoverTip (Fusion.r d).W (Fusion.time d) = radialCoverTip (Fusion.r d).W m + (Fusion.side d).sign * (2 * π) ∧ (Fusion.r d).tip m = (Fusion.r d).tip (Fusion.time d) := by
  have hG := h.two.base.good
  obtain ⟨m, hm, e1, -, e2, e3⟩ := hG.turn
  refine ⟨m, hm, ?_, e3, e1⟩
  rw [e2, N65_2Fin.spot_wp, hG.start']; rfl

theorem sign_ne (σ : Side) : ((σ.sign : ℂ) * (2 * π)) ≠ 0 := by
  have h1 : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  refine mul_ne_zero ?_ h1
  cases σ <;> simp [Side.sign]

theorem sign_int (σ : Side) : ∃ j : ℤ, (σ.sign : ℂ) * (2 * π) = 2 * π * j := by
  cases σ
  · exact ⟨-1, by simp [Side.sign]⟩
  · exact ⟨1, by simp [Side.sign]⟩

/-- **The lifted path comes to `rPlus` only at the fusion.** -/
theorem Lvl.first (h : Lvl d) : ∀ u < Fusion.time d, lc (Fusion.r d) u ≠ lc (Fusion.r d) (Fusion.time d) := by
  intro u hu e
  obtain ⟨m, hm, -, e3, e1⟩ := h.birth
  have h1 : (Fusion.r d).tip u = (Fusion.r d).tip (Fusion.time d) := tip_of h.two.base.good.run.gen (j := 0) (by rw [e]; simp)
  have h2 := h.same hu hm (h1.trans e1.symm)
  have h3 : radialCoverTip (Fusion.r d).W u = radialCoverTip (Fusion.r d).W (Fusion.time d) := sub_left_injective e
  rw [e3, ← h2] at h3
  exact sign_ne _ (by linear_combination -h3)

theorem Lvl.pre (h : Lvl d) : ∀ u₁ < Fusion.time d, ∀ u₂ < Fusion.time d, ∀ j : ℤ, lc (Fusion.r d) u₁ = lc (Fusion.r d) u₂ + 2 * π * j → lc (Fusion.r d) u₁ = lc (Fusion.r d) u₂ :=
  fun _ h1 _ h2 _ e => congrArg (· - ((Fusion.r d).W 0 : ℂ)) (h.same h1 h2 (tip_of h.two.base.good.run.gen e))

/-- **Before the fusion a point of the circle is free**, and its access is not at the tip. -/
theorem Lvl.free (h : Lvl d) {t : ℝ≥0} (ht : t < Fusion.time d) : ∃ α ξ : ℝ, N49_3Fin.Free (Fusion.r d).W t α ∧ radialInv (Fusion.r d).W t (cis ξ) = cis α ∧
    (Fusion.r d).W t < ξ ∧ ξ < (Fusion.r d).W t + 2 * π := by
  have hR := h.two.base.good.run
  obtain ⟨i, j, hi, hj, hM, hall⟩ := hR.marks
  have hlt : (Fusion.r d).V i.val t < (Fusion.r d).V j.val t := by
    refine lt_of_le_of_ne (hM.le t) fun he => ?_
    obtain ⟨s, hs, e1, e2⟩ := N49_3Fin.mergeStep _ _ _ hR.gen.cont hM t he
    have hgi : (Fusion.r d).gap d.a i s = (Fusion.r d).V i.val s - (Fusion.r d).W s := by unfold Radial.gap; rw [hi, add_zero]
    have hgj : (Fusion.r d).gap d.a j s = (Fusion.r d).V j.val s - (Fusion.r d).W s := by unfold Radial.gap; rw [hj, add_zero]
    have : (Fusion.r d).allFused d.a s := by
      rcases e2 with e2 | e2
      · exact Or.inl fun k => by have := hall s k; rw [hgi, hgj] at this; linarith [this.1, this.2]
      · exact Or.inr fun k => by have := hall s k; rw [hgi, hgj] at this; unfold fullTurn; linarith [this.1, this.2]
    exact absurd (csInf_le (OrderBot.bddBelow {t | (Fusion.r d).allFused d.a t}) this) (not_le.2 (hs.trans_lt ht))
  obtain ⟨α, hα, hξ⟩ := N64_1Fin.line_free hR.gen hM (t := t) (ξ := ((Fusion.r d).V i.val t + (Fusion.r d).V j.val t) / 2) (by linarith) (by linarith)
  exact ⟨α, _, hα, hξ, by linarith [hM.low t], by linarith [hM.high t]⟩

/-- **The new part is the image of the bank of the next level** under the lifted chart of the time of the fusion. -/
theorem low_trk (h : Two d) (s : Side) : ∃ p ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioc (0 : ℝ) 1, ∃ χ ψ, Trk (Ph (Fusion.r d).W (Fusion.time d)) (joined (N65_4Fin.low d) s) 0 b (joined d s) 0 p χ ∧
    Trk id (rest d ((Fusion.side d).orient s)) 0 1 (joined d s) p 1 ψ ∧ (joined d s).run p = spotOf d ((Fusion.side d).orient s) ∧ ((Fusion.side d).orient s = .left → b = 1) := by
  set e := (Fusion.side d).orient s with he
  have hB := h.base
  obtain ⟨p, hp, χ₁, ψ₁, k1, k2, -⟩ := bank_split hB.pos hB.glue hB.rooted hB.inner s
  have hb := before_mem hB.glue e
  have hlo := h.next
  have e1 : rootedArm d e = (joined (N65_4Fin.low d) s).map (Fusion.side d).toRight := by
    show (intrinsic d ((Fusion.side d).orient e)).map _ = _
    rw [h.eq, he, orient_orient]
  obtain ⟨hs, -, -, hcl, -⟩ := joined_bank hlo.pos hlo.glue hlo.rooted s
  obtain ⟨ρ, hρ⟩ := Trk.of_map hs (F := (Fusion.side d).toRight) (N63_6Fin.cont_toRight _).continuousOn fun x _ y _ e' => by
    rw [← N65_4Fin.right_right (Fusion.side d) x, e', N65_4Fin.right_right]
  rw [← e1] at hρ
  obtain ⟨a, ha, ea⟩ := hρ.surj (r := beforeFoot d e) ⟨hb.1.le, hb.2⟩
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 fun e' => hb.1.ne' (by rw [← ea, ← e', hρ.left])
  have hρ' := hρ.sub hρ.mL ha ha0
  rw [hρ.left, ea] at hρ'
  have k3 := (hρ'.comp k1).congr (G := Ph (Fusion.r d).W (Fusion.time d)) fun t ht => by
    show inclusion d ((Fusion.side d).toRight ((Fusion.side d).toRight _)) = _
    rw [N65_4Fin.right_right]
    exact hB.good.incl (hcl ⟨t, ⟨ht.1, ht.2.trans ha.2⟩, rfl⟩)
  refine ⟨p, hp, a, ⟨ha0, ha.2⟩, _, ψ₁, k3, k2, k2.runL.trans (fits hB.pos hB.glue hB.rooted e).start, fun he' => ?_⟩
  refine hρ.mono.injOn ha hρ.mR (ea.trans ?_)
  rw [hρ.right, he']; rfl

/-- The bank of the next level is in the open half-plane at a dense set of times. -/
theorem Lvl.dense (h : Lvl d) (s : Side) : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ τ ∈ Ioo a b, (joined (N65_4Fin.low d) s).run τ ∈ half := by
  intro a b ha hab hb
  have hlo := h.two.next
  obtain ⟨φ, hφ, hφs⟩ := hlo.clock s
  have k := pic_trk hφ hφs ha hab hb
  obtain ⟨T, hT, h1⟩ := h.leave s (φ a) (φ b) k.hu'.1 k.lt' k.hv'.2
  obtain ⟨τ, hτ, rfl⟩ := k.surjO hT
  refine ⟨τ, hτ, ?_⟩
  have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hτ.1.le, hτ.2.le.trans hb⟩
  have h2 : coverOut Complex.I ((joined (N65_4Fin.low d) s).run τ) ∈ half := by
    show coverOut (N65_4Fin.low d).u _ ∈ half
    rw [← hφ.run τ hτI]; exact h1
  exact (N65_2Fin.out_real ((joined_bank hlo.pos hlo.glue hlo.rooted s).2.2.2.1 ⟨τ, hτI, rfl⟩)
    (N65_4Fin.bank_ne hlo.pos hlo.glue hlo.rooted s τ ⟨ha.trans_lt hτ.1, hτI.2⟩)).1 h2

/-- **The facts of one fusion**, almost surely. -/
theorem lvl_ae (hi : N66_3Fin.Inp) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Lvl (fusedAt K w g u) := by
  have hL := N65_4Fin.lowStep hi.h35
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded (N47_2Fin.dual_flowing hK.1).1
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae hi.h47 hK hw hu
  filter_upwards [N65_4Fin.two_ae hi hL hK hw hu, hL K w u hK hw hu (fun s' g => ∀ (s : Side) (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 →
    ∃ T ∈ Ioo a b, (parentArm (fusedAt K (s'.rootWord K) g Complex.I) s).run T ∈ half) (N65_4Fin.leaveStep hi K hK), hi.banks_ae hK hw hu,
    (ae_ball_iff hfam.1).2 fun c hc => ae_all_iff.2 fun s => N65_4Fin.ae_front hK.1 hC hw (hfam.2.1 c hc) s] with g h1 h2 h3 h4
  refine ⟨h1, h2, ?_, fun c hc hav s => ⟨(h4 c hc s hav).1.simple, (h4 c hc s hav).1.finish⟩⟩
  have hG := h1.base.good
  have h5 := h3.1.2.2.2.2
  rw [h3.2] at h5
  have h6 : fullLift K w u g = liftC (Fusion.r (fusedAt K w g u)) := N57_2Fin.trace_eq hG.run.whole hG.run.gen u hG.start
  rw [h6] at h5
  exact ⟨h5.1.1, h5.1.2.2.1, h5.1.2.2.2⟩

end IGBlueprint.Lib.N65_3Fin
