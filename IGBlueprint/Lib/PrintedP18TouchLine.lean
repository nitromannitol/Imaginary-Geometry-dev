import IGBlueprint.Lib.PrintedP18DoubleFrom
import IGBlueprint.Lib.PrintedP18TouchOnly
import IGBlueprint.Lib.PrintedP18RayExist

/-!
# IG IV, Theorem 1.8, last sentence, at a tip on another line: the line, upper half plane

The line itself satisfies `FromTouchRay`, which with `rayDoubleOnly_of_touch` gives `RayDoubleOnly`.

* `touch`: near a time before `v` a helper joins the line from the domain which is left. The helper
  and the line are flow lines of the same angle, so they go on together until one of them ends
  (`helper_pairs`). The helper leaves the compact set on which the line has been up to `v`
  (`exists_late`), so it runs along the line past `v`.
* `heights`: near the tip a helper runs along a piece of the line in the domain which is left. The
  same piece is taken twice.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin

/-- A ray leaves every compact part of the half plane before its lifetime ends. -/
theorem exists_late {k θ : ℝ} {z : ℂ} {γ : Ray} (hr : Rg (.flow k 0 0) (around hWin z) γ)
    (hF : N28_2Fin.Fine (around hWin z) γ) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) {u : ℝ}
    (hu : Ray.live (around hWin z) γ u) :
    ∃ M, u ≤ M ∧ Ray.live (around hWin z) γ M ∧ (Passage.ray hWin z γ k θ).pos M ∉ K := by
  set V := around hWin z with hV
  have hmono : Monotone fun n => points (exhauster V n) :=
    monotone_nat_of_le_succ fun n => hF.walks.nested n
  have hend : Monotone (Ray.endTime V γ) :=
    (strictMono_nat_of_lt_succ (N30_4FinCut.endTime_lt hr)).monotone
  have hK' : IsCompact ((fun x => x - z) '' K) := hK.image (continuous_id.sub continuous_const)
  have hcov : (fun x => x - z) '' K ⊆ ⋃ i, points (exhauster V i) := by
    rw [hF.cover]
    rintro _ ⟨x, hx, rfl⟩
    exact N25_6Fin.mem_around_hWin.2 (by simpa using hKH hx)
  obtain ⟨j, hj⟩ := hK'.elim_directed_cover _ (fun i => (exhauster V i).isOpen) hcov
    hmono.directed_le
  obtain ⟨m, hm⟩ := hu
  refine ⟨Ray.endTime V γ (max m j), hm.trans (hend (le_max_left m j)), ⟨_, le_rfl⟩, fun h => ?_⟩
  have h1 := hj ⟨_, h, rfl⟩
  have h2 : (Passage.ray hWin z γ k θ).pos (Ray.endTime V γ (max m j)) =
      (γ (max m j)).η (Ray.endTime V γ (max m j)) + z := N27_5FinHR.ray_pos hF le_rfl le_rfl
  rw [h2] at h1
  simp only [add_sub_cancel_right] at h1
  exact (hF.walks.cons (max m j)).1.1 (hmono (le_max_right m j) h1)

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- **A helper and the line go on together** from every common piece, almost surely. -/
theorem ae_line_pair {Gap : (p : ℕ) → (Fin p → ℝ) → (Fin p → ℝ) → Prop} (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Lines p q N Ω) (hS : S.legal Gap P) :
    ∀ᵐ ω ∂P, ∀ (i : Fin q) (n : ℕ), ∀ r ∈ (S.helper (.inr i) ω n).I, ∀ r' ∈ (S.ray i ω).I,
      ∃ (A A' : Passage) (T T' : ℝ), r < T ∧ r' < T' ∧ ArcsTo A T ∧ ArcsTo A' T' ∧
        EqOn A.pos (S.helper (.inr i) ω n).pos (Iic T) ∧ EqOn A'.pos (S.ray i ω).pos (Iic T') ∧
        Stretched A A' T T' := by
  obtain ⟨h1, h2, -, h4, -, h6, -, -, -, -, -, -, -, -, h15⟩ := hS
  obtain ⟨-, hHt, -, -⟩ := IGBlueprint.Lib.N43_1Fin.half_greenian
  have hlaw : (Background.proper hWin S.b.mean).law = S.b.law := ite_eq_right hHt
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro n
  have hg : SameField (.proper hWin S.b.mean) S.k P ![S.zs n, S.z i] (fun _ => S.θ i) S.h
      (fun ω => ![S.C (.inr i) n ω, S.γ i ω]) := by
    refine ⟨h1, IGBlueprint.Lib.N43_1Fin.half_fits h2, inferInstance, ?_, fun j => ?_⟩
    · rw [hlaw]; exact h4
    · fin_cases j
      exacts [h15 (.inr i) n, h6 i]
  exact helper_pairs (.proper hWin S.b.mean) hHt S.k P ![S.zs n, S.z i] (S.θ i) S.h
    (fun ω => ![S.C (.inr i) n ω, S.γ i ω]) hg

/-- Two passages which go on together from every common piece, read by paths. -/
theorem follow_of_stretched {B C : Passage} {M T₀ : ℝ} (h : ∃ (A A' : Passage) (T T' : ℝ),
      M < T ∧ T₀ < T' ∧ ArcsTo A T ∧ ArcsTo A' T' ∧ EqOn A.pos B.pos (Iic T) ∧
        EqOn A'.pos C.pos (Iic T') ∧ Stretched A A' T T')
    {α β : ℝ → ℂ} (cα : Continuous α) (cβ : Continuous β) (eα : EqOn α B.pos (Iic M))
    (eβ : EqOn β C.pos (Iic T₀)) {u v : ℝ} (hu : u < M) (hv : v < T₀) :
    HelperFollow α β T₀ M u v := by
  obtain ⟨A, A', T, T', hM, hT₀, hA, hA', e, e', hst⟩ := h
  have clk : ∀ {f : ℝ → ℂ} {D E : Passage} {m m' w : ℝ}, m < m' → EqOn f D.pos (Iic m) →
      EqOn E.pos D.pos (Iic m') → Clk2 f E.pos (w - 1) m (w - 1) m id := fun hm h1 h2 =>
    ⟨strictMonoOn_id, continuousOn_id, rfl, rfl, fun x hx =>
      (h2 (mem_Iic.2 (hx.2.trans hm.le))).trans (h1 (mem_Iic.2 hx.2)).symm⟩
  exact ⟨A, A', 0, u - 1, M, v - 1, T₀, T, T', id, id, u - 1, M, v - 1, T₀, α, β, hA, hA',
    by linarith, hu, by linarith, hv, cα, cβ, clk hM eα e, clk hT₀ eβ e',
    fun y _ => (add_zero _).symm, fun y _ => (add_zero _).symm, hM, hT₀, hst⟩

omit [MeasurableSpace Ω] in
/-- **The line is run by a helper at every time after the tip**, touching points included. -/
theorem touch_line (S : Lines p q N Ω) {ω : Ω} (hω : Sound S ω) {i : Fin q} {s t : ℝ}
    (hpair : ∀ n : ℕ, ∀ r ∈ (S.helper (.inr i) ω n).I, ∀ r' ∈ (S.ray i ω).I,
      ∃ (A A' : Passage) (T T' : ℝ), r < T ∧ r' < T' ∧ ArcsTo A T ∧ ArcsTo A' T' ∧
        EqOn A.pos (S.helper (.inr i) ω n).pos (Iic T) ∧ EqOn A'.pos (S.ray i ω).pos (Iic T') ∧
        Stretched A A' T T')
    (hfree : ∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
      (S.ray i ω).pos v ∉ S.stopSet i ω s)
    {v₀ v : ℝ} (hv₀ : v₀ < v) (hvt : v < t)
    (hgo : Goes (S.helper (.inr i) ω) (S.rest ω) (S.ray i ω) (S.others (.inr i) ω) s v₀) :
    Goes (S.helper (.inr i) ω) (S.rest ω) (S.ray i ω) (S.stopSet i ω s) s v := by
  obtain ⟨n, a, c, sa, av₀, v₀c, hI, -, s₁, u₁, su, hA, hrest, e⟩ := hgo
  have av : a < v := av₀.trans hv₀
  have ac : a < c := av₀.trans v₀c
  have neB : ∀ v, Ray.live (around hWin (S.z i)) (S.γ i ω) v →
      (Ray.atClock (around hWin (S.z i)) (S.γ i ω) v).η v ≠ 0 := fun v hv => trace_ne (hω.fine i) hv
  have neA : ∀ v, Ray.live (around hWin (S.zs n)) (S.C (.inr i) n ω) v →
      (Ray.atClock (around hWin (S.zs n)) (S.C (.inr i) n ω) v).η v ≠ 0 :=
    fun v hv => trace_ne (hω.fineA i n) hv
  -- the line, up to a time after `c` and `t`
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = max c t := ⟨_, rfl⟩
  have cT : c ≤ T₀ := hT₀ ▸ le_max_left _ _
  have tT : t ≤ T₀ := hT₀ ▸ le_max_right _ _
  have lB : Ray.live (around hWin (S.z i)) (S.γ i ω) T₀ := by
    rcases max_choice c t with h | h
    · rw [hT₀, h]; exact hI (right_mem_Icc.2 ac.le)
    · rw [hT₀, h]; exact (hfree t ⟨((sa.trans av).trans hvt).le, le_rfl⟩).1
  obtain ⟨β, cβ, mβ, eβ, pβ⟩ := ray_stopped (θ := S.θ i) (hω.reg i) lB neB
  -- the helper, up to a time at which it is off the line's trace up to `v`
  have hK : IsCompact (β '' Icc a v) := isCompact_Icc.image cβ
  have hKH : β '' Icc a v ⊆ H := by
    rintro _ ⟨x, hx, rfl⟩
    rw [eβ (mem_Iic.2 ((hx.2.trans hvt.le).trans tT))]
    exact (hfree x ⟨sa.le.trans hx.1, hx.2.trans hvt.le⟩).2.1
  obtain ⟨M, hM, lA, hoff⟩ := exists_late (θ := S.θ i) (hω.regA i n) (hω.fineA i n) hK hKH
    (hA (right_mem_Icc.2 su.le))
  obtain ⟨α, cα, mα, eα, pα⟩ := ray_stopped (θ := S.θ i) (hω.regA i n) lA neA
  have hp := hpair n M lA T₀ lB
  obtain ⟨u, hu, w, hw, e', hend⟩ := path_same_from cα cβ (s := s₁) (s' := a) (t := T₀) (t₁ := M)
    (ac.trans_le cT) (su.trans_le hM) (mα s₁) (mβ a)
    ⟨u₁, ⟨su, hM⟩, c, ⟨ac, cT⟩, by rw [pα _ _ su.le hM, pβ _ _ ac.le cT]; exact e⟩
    fun u v _ h2 _ h4 => follow_of_stretched hp cα cβ eα eβ h2 h4
  have mα' := moves_mono (mα s₁) le_rfl hu.2
  have mβ' := moves_mono (mβ a) le_rfl hw.2
  have vw : v < w := by
    by_contra hcon
    have wv := not_lt.1 hcon
    have uM : u = M := hend.resolve_right ((wv.trans_lt hvt).trans_le tT).ne
    obtain ⟨ψ, hψ⟩ := clk_of_piece cβ cα hw.1 hu.1 mβ' mα' e'.symm
    obtain ⟨r, hr, er⟩ := clk2_hit hψ hw.1.le (right_mem_Icc.2 hu.1.le)
    refine hoff ⟨r, ⟨hr.1, hr.2.trans wv⟩, ?_⟩
    rw [er, uM]
    exact eα (mem_Iic.2 le_rfl)
  obtain ⟨ψ, hψ⟩ := clk_of_piece cβ cα hw.1 hu.1 mβ' mα' e'.symm
  have hc : v < min w t := lt_min vw hvt
  have ac' : a < min w t := av.trans hc
  have pc := (hψ.restrict le_rfl (min_le_left w t)).piece cβ cα ac'
  have hm : min w t ∈ Icc a w := ⟨ac'.le, min_le_left _ _⟩
  have h1 := hψ.mono (left_mem_Icc.2 hw.1.le) hm ac'
  have h2 := (hψ.maps hw.1.le hm).2.trans hu.2
  rw [hψ.left] at pc h1
  rw [pβ _ _ ac'.le ((min_le_right _ _).trans tT), pα _ _ h1.le h2] at pc
  refine ⟨n, a, min w t, sa, av, hc,
    fun x hx => (hfree x ⟨sa.le.trans hx.1, hx.2.trans (min_le_right _ _)⟩).1,
    fun x hx => (hfree x ⟨sa.le.trans hx.1, hx.2.trans (min_le_right _ _)⟩).2.2,
    s₁, ψ (min w t), h1, fun x hx => lA.imp fun _ h => (hx.2.trans h2).trans h, hrest, pc.symm⟩

omit [MeasurableSpace Ω] in
/-- **The line is linked to itself near the tip.** -/
theorem heights_line (S : Lines p q N Ω) {ω : Ω} (hω : Sound S ω) {i : Fin q} {s t : ℝ}
    (hY : S.FromDoubleRay i ω s (S.γ i ω) t) : S.SharesHelper i ω s (S.γ i ω) := by
  intro ε hε
  let B := S.ray i ω
  have st := hY.lt
  have neB : ∀ v, Ray.live (around hWin (S.z i)) (S.γ i ω) v →
      (Ray.atClock (around hWin (S.z i)) (S.γ i ω) v).η v ≠ 0 := fun v hv => trace_ne (hω.fine i) hv
  have hopen : IsOpen (S.rest ω) :=
    QuantumZipper.isOpen_H.sdiff (isClosed_iUnion_of_finite fun j => S.isClosed_seen j ω)
  have hcont : ∀ v ∈ Icc s t, ContinuousAt B.pos v := fun v hv =>
    N28_2Fin.localArc_cont ((hω.fine i).isPath.arc v (hY.free v hv).1)
  have near : ∀ v ∈ Icc s t, ∀ G : Set ℂ, IsOpen G → B.pos v ∈ G → ∃ δ > 0, ∀ r,
      |r - v| < δ → B.pos r ∈ G := fun v hv G hG hvG => by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ((hcont v hv).eventually (hG.mem_nhds hvG))
    exact ⟨δ, hδ, fun r hr => h (by rwa [Real.dist_eq])⟩
  obtain ⟨δ, hδ, hball⟩ := near s ⟨le_rfl, st.le⟩ _ Metric.isOpen_ball
    (Metric.mem_ball_self (x := B.pos s) hε)
  obtain ⟨v, hv, hvr⟩ := hY.dense s (min t (s + min ε δ)) le_rfl
    (lt_min st (by linarith [lt_min hε hδ])) (min_le_left _ _)
  have vt : v < t := hv.2.trans_le (min_le_left _ _)
  have v1 : v < s + min ε δ := hv.2.trans_le (min_le_right _ _)
  have v2 := min_le_left ε δ
  have v3 := min_le_right ε δ
  have hvb : B.pos v ∈ S.rest ω ∩ Metric.ball (B.pos s) ε :=
    ⟨hvr, hball v (by rw [abs_lt]; constructor <;> linarith [hv.1])⟩
  obtain ⟨δ', hδ', hin⟩ := near v ⟨hv.1.le, vt.le⟩ _ (hopen.inter Metric.isOpen_ball) hvb
  have hoff : B.pos v ∉ S.others (.inr i) ω := fun h => hvr.2 (by
    obtain ⟨j, _, hj⟩ := mem_iUnion₂.1 h
    exact mem_iUnion.2 ⟨j, hj⟩)
  obtain ⟨n, a, c, sa, av, vc, hI, -, s₁, u₁, su, hA, -, e⟩ := hY.goes v hv.1 vt hoff
  have ac : a < c := av.trans vc
  obtain ⟨β, cβ, mβ, eβ, pβ⟩ := ray_stopped (θ := S.θ i) (hω.reg i) (hI (right_mem_Icc.2 ac.le)) neB
  obtain ⟨α, cα, mα, eα, pα⟩ := ray_stopped (θ := S.θ i) (hω.regA i n) (hA (right_mem_Icc.2 su.le))
    fun v hv => trace_ne (hω.fineA i n) hv
  obtain ⟨ψ, hψ⟩ := clk_of_piece cβ cα ac su (mβ a) (mα s₁)
    (by rw [pα _ _ su.le le_rfl, pβ _ _ ac.le le_rfl]; exact e.symm)
  -- a short piece around `v`
  obtain ⟨a', ha', hav⟩ := exists_between (max_lt av (by linarith : v - δ' < v))
  obtain ⟨c', hvc, hc'⟩ := exists_between
    (lt_min vc (lt_min (by linarith : v < v + δ') (by linarith : v < s + ε)))
  have k1 := (le_max_left a (v - δ')).trans_lt ha'
  have k2 := (le_max_right a (v - δ')).trans_lt ha'
  have k3 := hc'.trans_le (min_le_left c _)
  have k4 := (hc'.trans_le (min_le_right c _)).trans_le (min_le_left _ _)
  have k5 := (hc'.trans_le (min_le_right c _)).trans_le (min_le_right _ _)
  have ac' : a' < c' := hav.trans hvc
  have hr := hψ.restrict k1.le k3.le
  have m1 : a' ∈ Icc a c := ⟨k1.le, (ac'.trans k3).le⟩
  have m2 : c' ∈ Icc a c := ⟨(k1.trans ac').le, k3.le⟩
  have su' := hψ.mono m1 m2 ac'
  have l1 := (hψ.maps ac.le m2).2
  have pc := hr.piece cβ cα ac'
  rw [pβ _ _ ac'.le k3.le, pα _ _ su'.le l1] at pc
  refine ⟨n, a', c', a', c', ψ a', ψ c', ψ a', ψ c', sa.trans k1, ac', k5, sa.trans k1, ac', k5,
    su', su', ?_, ?_, pc.symm, pc.symm, ?_⟩
  · exact (Icc_subset_Icc k1.le k3.le).trans hI
  · exact (Icc_subset_Icc k1.le k3.le).trans hI
  · rw [min_self, max_self]
    intro u hu
    obtain ⟨r, hr', er⟩ := clk2_hit hr ac'.le hu
    refine ⟨hA ⟨(hψ.maps ac.le m1).1.trans hu.1, hu.2.trans l1⟩, ?_⟩
    have h1 : (S.helper (.inr i) ω n).pos u =
        (Passage.ray hWin (S.z i) (S.γ i ω) S.k (S.θ i)).pos r := by
      rw [← eβ (mem_Iic.2 (hr'.2.trans k3.le)), er]
      exact (eα (mem_Iic.2 (hu.2.trans l1))).symm
    rw [h1]
    exact hin r (by rw [abs_lt]; constructor <;> linarith [hr'.1, hr'.2])

/-- **The line itself is such a flow line from its tip**, wherever the tip lies. -/
theorem ae_fromTouchRay (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) :
    ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → s ∈ (S.ray i ω).I → ∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∈ H ∧
        (S.ray i ω).pos v ∉ S.stopSet i ω s) → S.FromTouchRay i ω s (S.γ i ω) t := by
  filter_upwards [ae_sound P S hS, ae_fromDoubleRay P S hS, ae_line_pair P S hS,
    ae_fromTip_stop P S hS] with ω hω h1 h2 h3 i s hs hsI t hst hfree
  have hY := h1 i s hs t hst hfree
  refine
    { toFromDoubleRay := hY
      away := fun v hv => trace_ne (hω.fine i) hv
      heights := heights_line S hω hY
      touch := fun v hsv hvt => ?_
      start := fun hoff => ?_ }
  · obtain ⟨v₀, hv₀, hr⟩ := hY.dense s v le_rfl hsv hvt.le
    refine touch_line S hω (h2 i) hfree hv₀.2 hvt (hY.goes v₀ hv₀.1 (hv₀.2.trans hvt) fun h => ?_)
    obtain ⟨j, _, hj⟩ := mem_iUnion₂.1 h
    exact hr.2 (mem_iUnion.2 ⟨j, hj⟩)
  · have hc : ContinuousAt (S.ray i ω).pos s :=
      N28_2Fin.localArc_cont ((hω.fine i).isPath.arc s hsI)
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.1
      (hc.eventually ((S.isClosed_others (.inr i) ω).isOpen_compl.mem_nhds hoff))
    refine (h3 i s hs hsI hoff (min t (s + δ / 2)) (lt_min hst (by linarith)) fun v hv =>
      ⟨(hfree v ⟨hv.1, hv.2.trans (min_le_left _ _)⟩).1, hnear ?_⟩).start
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
    linarith [hv.2.trans (min_le_right t (s + δ / 2))]

/-- **Part (b) in the upper half plane.** -/
theorem rayDoubleOnly (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) : RayDoubleOnly P S :=
  rayDoubleOnly_of_touch P S hS (ae_fromTouchRay P S hS)

end IGBlueprint.PrintedIV.P18
