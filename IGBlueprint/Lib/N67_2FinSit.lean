import IGBlueprint.Lib.N67_2FinDefs
import IGBlueprint.Lib.N67_2FinTai
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N4_1PhysicalRecordTrace
import IGBlueprint.Lib.N14_1RecordLimit

/-!
# Node 67.2: the step `TailStep`

`Sit.core`: the chord, the radial path and the banks of a situation. `tailStep`: with the clock of the image of a bank, `Core.tail` gives the arms and the
remainders. A visited point of the shore beyond the stop would give an earlier candidate; its two real curves are the two parts of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N67_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (liftC lc wp)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)

local notation "I" => unitInterval

variable {R : Rooting} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {z : SeedList} {A : Curve}

theorem Sit.lift (h : Sit R K w u g z A) : N56_9Fin.fullLift K w u g = liftC (Fusion.r (fusedAt K w g u)) :=
  N57_2Fin.trace_eq h.good.run.whole h.good.run.gen u h.good.start

theorem Sit.core (h : Sit R K w u g z A) : ∃ t, (graphPath K w g).born (Fusion.cell (fusedAt K w g u)) t ∧
    (graphPath K w g).part 0 t = Fusion.past (fusedAt K w g u) ∧
    Core u (Fusion.r (fusedAt K w g u)) (Fusion.time (fusedAt K w g u)) (graphPath K w g) t (geometricBanks K w u g) := by
  obtain ⟨i, hi⟩ := h.mem
  obtain ⟨-, -, -, -, Θ, -, hins⟩ := h.ins
  obtain ⟨-, t, hb, hp, -⟩ := hins i
  have hf : (fusedAt K w g ∘ z) i = fusedAt K w g u := congrArg _ hi
  rw [hf] at hb hp
  have hv := h.good.marked.1
  obtain ⟨h1, h2, -⟩ := N49_3Fin.halfStep (fusedAt K w g u) h.pos h.good.run
  have ht : t ∈ Ico (0 : ℝ) 1 := ⟨hb.1.1.le, hb.1.2⟩
  have hcut : N51_1Fin.Tre.Cut (graphPath K w g) (Fusion.past (fusedAt K w g u)) u :=
    ⟨h.pos, ⟨t, ⟨ht.1, ht.2.le⟩, hp⟩, h2, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
  have hs := h.shape
  unfold properShape at hs
  simp only [h.lift] at hs
  exact ⟨t, hb, hp, ⟨h.good.run.whole, h.good.run.gen, h.good.start, h.pos, h.good.time, h.chd, ht, by rw [hp]; exact hcut, hp⟩,
    by rw [hp]; exact h.good.inner, hs.2.2.2.2, hs.1.2.1, hs.2.1⟩

theorem Sit.branch (h : Sit R K w u g z A) :
    (targetBranch K w (pt u) g).trace = coverIn u '' (liftC (Fusion.r (fusedAt K w g u))).trace := by
  have hs := h.shape
  unfold properShape at hs
  simp only [h.lift] at hs
  obtain ⟨⟨-, -, -, -, hc, e⟩, -⟩ := hs
  have e1 : targetBranch K w (pt u) g = (radialPath K w u g).map (diskToHalf u) := N51_1Fin.Krn.tb_eq h.pos
  have hD := N59_2Fin.continuous_diskToHalf u h.pos
  have hK := N4_1.isCompact_trace (liftC (Fusion.r (fusedAt K w g u)))
  have e2 := N4_1.trace_map_compact hK subset_rfl hc
  rw [e1, ← e, N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl hD.continuousOn, e2, image_image]
  rfl

/-- The two parts of a ray at a point. -/
theorem ray_parts (σ : Side) {x : ℝ} (hx : 0 < σ.sign * x) : ∃ a b : Curve, a.start = realPt x ∧ a.finish = pt 0 ∧ b.start = realPt x ∧ b.finish = pole ∧
    a.trace ⊆ closure σ.physicalRay ∧ b.trace ⊆ closure σ.physicalRay ∧ a.trace ∩ b.trace = {realPt x} := by
  obtain ⟨R, hR, r0, r1, rO⟩ := N64_5Fin.ray_curve σ
  have h1 : realPt x ∈ R.openTrace := by rw [rO]; exact ⟨x, hx, rfl⟩
  obtain ⟨t, ht, e⟩ := h1
  have htI : t ∈ I := ⟨ht.1.le, ht.2.le⟩
  have hcl : ∀ r ∈ I, R.run r ∈ closure σ.physicalRay := fun r hr => by
    rcases eq_or_lt_of_le hr.1 with h2 | h2
    · rw [← h2, show R.run 0 = pt 0 from r0, ← N7_3Fin.realPt_zero]; exact N14_1.zero_mem_closure_ray σ
    rcases eq_or_lt_of_le hr.2 with h3 | h3
    · rw [h3, show R.run 1 = pole from r1]
      have h4 := N51_3Fin.pole_ray (J := σ.ray) fun M => ⟨σ.sign * (|M| + 1), N47_2Fin.sign_ray (by positivity), by
        rw [abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul]
        exact (lt_of_le_of_lt (le_abs_self M) (lt_add_one _)).trans_le (le_abs_self _)⟩
      exact h4
    · exact subset_closure (rO ▸ ⟨r, ⟨h2, h3⟩, rfl⟩)
  have ta : (R.part 0 t).trace = R.run '' Icc 0 t := N60_4Fin.part_tr R le_rfl htI.1 htI.2
  have tb : (R.part t 1).trace = R.run '' Icc t 1 := N60_4Fin.part_tr R htI.1 htI.2 le_rfl
  refine ⟨(R.part 0 t).rev, R.part t 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N31_6.start_rev, N60_4Fin.part_finish, e]
  · rw [N31_6.finish_rev, N60_4Fin.part_start]; exact r0
  · rw [N60_4Fin.part_start, e]
  · rw [N60_4Fin.part_finish]; exact r1
  · rw [N14_1.trace_rev_eq, ta]; rintro _ ⟨r, hr, rfl⟩; exact hcl r ⟨hr.1, hr.2.trans htI.2⟩
  · rw [tb]; rintro _ ⟨r, hr, rfl⟩; exact hcl r ⟨htI.1.trans hr.1, hr.2⟩
  · rw [N14_1.trace_rev_eq, ta, tb]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨t, ⟨htI.1, le_rfl⟩, e⟩, t, ⟨le_rfl, htI.2⟩, e⟩)
    rintro _ ⟨⟨r, hr, rfl⟩, r', hr', e'⟩
    have h2 := hR ⟨htI.1.trans hr'.1, hr'.2⟩ ⟨hr.1, hr.2.trans htI.2⟩ e'
    have h3 : r = t := le_antisymm hr.2 (h2 ▸ hr'.1)
    rw [h3]; exact e

theorem sheet_left : ((Side.left.select (0 : ℤ) (-1) : ℤ) : ℝ) = 0 := by simp [Side.select]
theorem sheet_right : ((Side.right.select (0 : ℤ) (-1) : ℤ) : ℝ) = -1 := by simp [Side.select]

theorem tailStep : TailStep := by
  intro R K w u g z A h s
  obtain ⟨t₀, -, -, hC⟩ := h.core
  have hbr := h.branch
  have hs := h.stop s
  set Z := geometricBanks K w u g with hZ
  set F := coverIn u with hF
  set a := matchingAccess K w u g s with ha
  obtain ⟨⟨hM, hsh, τ, hτ, hv, hlap, hpre⟩, hleast, -⟩ := hs
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := hM
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  have hFs : ContinuousOn F (Z s).trace := hC.F_cont.mono ((Core.bank_rim s).trans subset_union_right)
  have hF0 : F (Z s).start = pt u := by rw [show (Z s).start = pt 0 from hC.mem0' s]; exact N56_9Fin.coverIn_zero u
  have hF1 : F (Z s).finish = pt 0 := by rw [show (Z s).finish = pole from hC.mem1' s]; exact N56_9Fin.coverIn_pole h.pos
  have hu0 : pt u ≠ pt 0 := fun e => by have := h.pos; rw [OnePoint.coe_injective e] at this; exact lt_irrefl (0 : ℝ) this
  obtain ⟨hL, φ, f1, f2, f3, f4, f5, f6⟩ := map_clock hFs (by rw [hF0, hF1]; exact hu0)
  have hst : stoppedBank K w u g s = (Z s).map F := rfl
  rw [hst] at hpre m3
  have hat : a.time ∈ I := ⟨m2.1.le, m2.2.le⟩
  -- the time of the stop
  have hφ : a.time = φ τ := by
    have h1 := f6 0 τ le_rfl hτI.1 hτI.2
    rw [f3] at h1
    have h2 : ((Z s).map F).part 0 a.time = ((Z s).map F).part 0 (φ τ) := hpre.trans h1.symm
    rcases le_total a.time (φ τ) with h3 | h3
    · exact (N56_9Fin.part_mid hat (f2 τ hτI) h3 le_rfl hL h2).symm
    · exact N56_9Fin.part_mid (f2 τ hτI) hat h3 le_rfl hL h2.symm
  -- the point of the stop
  set x : ℝ := (value a.vertex).re with hx
  have hvc : (Z s).run τ ∈ closure half := hC.rim_cl (Core.bank_rim s (run_mem _ hτI))
  have hx0 : 0 < s.opp.sign * x := m5
  obtain ⟨α, -, eα⟩ := hC.real_of hvc (x := x) (fun h1 => by rw [h1, mul_zero] at hx0; exact lt_irrefl _ hx0) (hv.symm.trans m4)
  have hα : s.opp.sign * α ∈ Ioo 0 (2 * π) := by
    have h1 := hlap
    rw [show (geometricBanks K w u g s).run τ = wp α from eα, lap_wp, hsh] at h1
    have hpi := Real.pi_pos
    have h2 : α = α / (2 * π) * (2 * π) := by field_simp
    rw [h2]
    cases s
    · rw [sheet_left] at h1
      simp only [Side.opp, Side.sign]
      constructor <;> nlinarith [h1.1, h1.2]
    · rw [sheet_right] at h1
      simp only [Side.opp, Side.sign]
      constructor <;> nlinarith [h1.1, h1.2]
  have hFα : F (wp α) = realPt x := by rw [← eα]; exact hv.symm.trans m4
  obtain ⟨t1, t2, t3⟩ := hC.tail s hτI hα hx0 eα hFα
  refine ⟨τ, hτ, hpre, ?_, t1, ?_⟩
  · show ((Z s).map F).after (((Z s).map F).part 0 a.time) = _
    rw [N1_1.after_part _ hat hL, hφ]
    have h1 := f6 τ 1 hτI.1 hτI.2 le_rfl
    rwa [f4] at h1
  rintro _ ⟨hy, y, hy0, rfl⟩
  rw [hbr] at hy
  have hy0 : 0 < s.opp.sign * y := hy0
  rcases le_or_gt (s.opp.sign * y) (s.opp.sign * x) with h1 | h1
  · exact t2 y hy0 h1
  exfalso
  obtain ⟨t₁, ht₁, x₁, α₁, b1, b2, b3, b4, b5, b6⟩ := t3 y h1 hy w.breaks
  have ht₁I : t₁ ∈ I := ⟨ht₁.1.le, ht₁.2.le.trans hτI.2⟩
  have hr1 : ((Z s).map F).run (φ t₁) = realPt x₁ := by rw [f5 t₁ ht₁I]; show F _ = _; rw [b5]; exact b6
  have hφ1 : φ t₁ < a.time := by
    rw [hφ]
    refine lt_of_le_of_ne (f1 ht₁I hτI ht₁.2.le) fun h2 => b2 ?_
    rw [h2, ← hφ, m3, m4] at hr1
    exact (Complex.ofReal_injective (OnePoint.coe_injective hr1)).symm
  have hφ0 : 0 < φ t₁ := (f2 t₁ ht₁I).1.lt_of_ne fun h2 => by
    have h3 := f5 0 mem0
    have h4 : realPt x₁ = pt u := by
      rw [← hr1, ← h2]; rw [f3] at h3; exact h3.trans hF0
    exact N7_3Fin.realPt_not_half x₁ (h4 ▸ ⟨u, h.pos, rfl⟩)
  obtain ⟨p, q, c1, c2, c3, c4, c5, c6, c7⟩ := ray_parts s.opp b3
  have hcand : (⟨φ t₁, s.select 0 (-1), realPt x₁, s.opp, p, q, -(w.cum s.opp |x₁|) * lam K⟩ : StopAccess) ∈ stopCandidates K w u g s (stoppedBank K w u g s) := by
    refine ⟨⟨rfl, ⟨hφ0, hφ1.trans m2.2⟩, hr1, rfl, b3, b1, rfl, c1, c2, c3, c4, c5, c6, c7⟩, rfl, t₁, ⟨ht₁.1, ht₁.2.trans hτ.2⟩, ?_, ?_, ?_⟩
    · show realPt x₁ = F ((Z s).run t₁); rw [b5]; exact b6.symm
    · show lapOf ((Z s).run t₁) ∈ _
      rw [b5, lap_wp]
      have hpi := Real.pi_pos
      cases s
      · rw [sheet_left]; simp only [Side.opp, Side.sign] at b4
        exact ⟨by have := b4.1; apply div_pos <;> linarith, by rw [div_lt_iff₀ (by positivity)]; linarith [b4.2]⟩
      · rw [sheet_right]; simp only [Side.opp, Side.sign] at b4
        exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith [b4.2], by rw [div_lt_iff₀ (by positivity)]; linarith [b4.1]⟩
    · have h2 := f6 0 t₁ le_rfl ht₁I.1 ht₁I.2
      rw [f3] at h2; exact h2
  exact absurd (hleast.2 ⟨_, hcand, rfl⟩) (not_le.2 hφ1)

end IGBlueprint.Lib.N67_2Fin
