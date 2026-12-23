import IGBlueprint.Lib.N72_9FinArcDir
import IGBlueprint.Lib.N51_3FinCro

/-!
# Node 72.9, `ArcStep`: the planar part

`A` comes to the axis for the first time at the distance `γ`, on the side `s`. The points of the axis beyond `γ` are on `A` or on `B`, and `B` runs
towards the source where it is alone. Then `A` contains all these points (`cover`), and they are its whole tail (`tail`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinArc
open IGBlueprint IGBlueprint.Lib

theorem far_open (R : ℝ) : IsOpen ((pt '' Metric.closedBall (0 : ℂ) R)ᶜ : Set Sph) :=
  ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl

theorem far_pole (R : ℝ) : (pt '' Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole :=
  (far_open R).mem_nhds (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e)

theorem rp_pole (s : Side) : Tendsto (rp s) atTop (𝓝 pole) := by
  have h : ∀ u : ℝ, |u| = |s.sign * u| := fun u => by rw [abs_mul]; cases s <;> simp [Side.sign]
  exact N8_2Arc.tendsto_realPt_pole (f := fun u : ℝ => s.sign * u) (tendsto_abs_atTop_atTop.congr h)

/-- **Two arcs of one simple curve cannot be interleaved on the axis.** -/
theorem no_cross {A : Curve} (hA : A.Simple) (hf : A.finish = pole) (hc : A.trace ⊆ closure half) {s : Side} {x y z t1 t2 t3 : ℝ}
    (hxy : x < y) (hyz : y < z) (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 < t3) (h3 : t3 < 1) (ex : A.run t1 = rp s x) (ez : A.run t2 = rp s z)
    (ey : A.run t3 = rp s y) : False := by
  have hne : ∀ t ∈ Ico (0 : ℝ) 1, A.run t ≠ pole := fun t ht e =>
    ht.2.ne (hA ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hf.symm))
  have hvc : ContinuousOn (fun t => value (A.run t)) (Ico 0 1) := fun t ht => by
    have h5 : ContinuousAt value (A.run t) := by
      rw [← N17_2Chart.pt_value (hne t ht)]; exact N59_2Fin.continuousAt_value
    exact (h5.comp (f := fun t => A.run t) (N17_2Window.continuous_run A).continuousAt).continuousWithinAt
  have him : ∀ t ∈ Ico (0 : ℝ) 1, 0 ≤ (value (A.run t)).im := fun t ht =>
    N9_4Fin.mem_shut.1 (by
      show pt (value (A.run t)) ∈ closure half
      rw [N17_2Chart.pt_value (hne t ht)]; exact hc ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩)
  have hs1 : Icc t1 t2 ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨h1.trans ht.1, ht.2.trans_lt (h23.trans h3)⟩
  have hs2 : Ico t3 1 ⊆ Ico (0 : ℝ) 1 := fun t ht => ⟨(h1.trans h12).trans (h23.le.trans ht.1), ht.2⟩
  set M := (fun t => value (A.run t)) '' Icc t1 t2 with hM
  set S := (fun t => value (A.run t)) '' Ico t3 1 with hS
  have hMk : IsCompact M := isCompact_Icc.image_of_continuousOn (hvc.mono hs1)
  have hMc : IsPreconnected M := isPreconnected_Icc.image _ (hvc.mono hs1)
  have hSc : IsPreconnected S := isPreconnected_Ico.image _ (hvc.mono hs2)
  have hd : Disjoint S M := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, e⟩
    have e' : A.run u = A.run t := by
      rw [← N17_2Chart.pt_value (hne _ (hs1 hu)), ← N17_2Chart.pt_value (hne _ (hs2 ht))]; exact congrArg pt e
    have := hA ⟨(hs1 hu).1, (hs1 hu).2.le⟩ ⟨(hs2 ht).1, (hs2 ht).2.le⟩ e'
    linarith [hu.2, ht.1]
  obtain ⟨R, hR⟩ := hMk.isBounded.exists_norm_le
  have hx : ((s.sign * x : ℝ) : ℂ) ∈ M := ⟨t1, ⟨le_rfl, h12⟩, by show value (A.run t1) = _; rw [ex]; rfl⟩
  have hz : ((s.sign * z : ℝ) : ℂ) ∈ M := ⟨t2, ⟨h12, le_rfl⟩, by show value (A.run t2) = _; rw [ez]; rfl⟩
  have hy : ((s.sign * y : ℝ) : ℂ) ∈ S := ⟨t3, ⟨le_rfl, h3⟩, by show value (A.run t3) = _; rw [ey]; rfl⟩
  -- a far point of the tail
  have hfar : ∀ᶠ t in 𝓝[<] (1 : ℝ), A.run t ∈ (pt '' Metric.closedBall (0 : ℂ) (R + 1))ᶜ := by
    have h5 : Tendsto A.run (𝓝[<] 1) (𝓝 pole) := by
      rw [← hf]; exact (N17_2Window.continuous_run A).continuousAt.mono_left nhdsWithin_le_nhds
    exact h5 (far_pole _)
  obtain ⟨t, h6, h7⟩ := (hfar.and (Ico_mem_nhdsLT h3)).exists
  have h8 : R + 1 < ‖value (A.run t)‖ := by
    by_contra h9
    exact h6 ⟨_, by rw [mem_closedBall_zero_iff]; exact not_lt.1 h9, N17_2Chart.pt_value (hne _ (hs2 h7))⟩
  have hb : ∀ w ∈ M, ‖w‖ < R + 1 := fun w hw => (hR w hw).trans_lt (by linarith)
  have hM0 : ∀ w ∈ M, 0 ≤ w.im := by rintro _ ⟨u, hu, rfl⟩; exact him u (hs1 hu)
  have hS0 : ∀ w ∈ S, 0 ≤ w.im := by rintro _ ⟨u, hu, rfl⟩; exact him u (hs2 hu)
  have h9 : ‖value (A.run t)‖ < R + 1 := by
    cases s
    · exact N51_3Fin.cross hMk hMc hM0 hz hx (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith) hSc hS0 hy hd hb ⟨t, h7, rfl⟩
    · exact N51_3Fin.cross hMk hMc hM0 hx hz (by simp only [Side.sign]; linarith) (by simp only [Side.sign]; linarith) hSc hS0 hy hd hb ⟨t, h7, rfl⟩
  linarith

structure Set2 (A B : Curve) (s : Side) (τ γ : ℝ) : Prop where
  sA : A.Simple
  a0 : A.start = pt 0
  a1 : A.finish = pole
  hA : A.trace ⊆ closure half
  sB : B.Simple
  b1 : B.finish = pole
  τm : τ ∈ Ioo (0 : ℝ) 1
  γ0 : 0 < γ
  at' : A.run τ = rp s γ
  bef : ∀ t ∈ Ioo (0 : ℝ) τ, A.run t ∈ half
  cov : ∀ u ≥ γ, rp s u ∈ A.trace ∨ rp s u ∈ B.trace
  ord : ∀ x ∈ A.trace ∩ B.trace, ∀ y ∈ A.trace ∩ B.trace, B.precedes x y → A.precedes x y
  dir : ∀ a b, a < b → (∀ u ∈ Ioo a b, rp s u ∈ B.trace ∧ rp s u ∉ A.trace) → StrictAntiOn (fun u => B.firstTime {rp s u}) (Icc a b)

variable {A B : Curve} {s : Side} {τ γ : ℝ}

/-- The curve `A` is not at a real point before `τ`. -/
theorem Set2.late (h : Set2 A B s τ γ) {u : ℝ} (hu : 0 < u) (hm : rp s u ∈ A.trace) :
    A.firstTime {rp s u} ∈ Ico τ 1 ∧ A.run (A.firstTime {rp s u}) = rp s u := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hm
  refine ⟨⟨?_, h1.2.lt_of_ne fun e => rp_ne_pole s u ?_⟩, h2⟩
  · by_contra h3
    have h4 : A.firstTime {rp s u} ≠ 0 := fun e => rp_ne_zero s hu (by rw [← h2, e]; exact h.a0)
    exact rp_not_half s u (h2 ▸ h.bef _ ⟨h1.1.lt_of_ne h4.symm, not_le.1 h3⟩)
  · rw [← h2, e]; exact h.a1

/-- **The curve `A` contains the axis beyond `γ`.** -/
theorem Set2.cover (h : Set2 A B s τ γ) : ∀ u ≥ γ, rp s u ∈ A.trace := by
  intro u hu
  by_contra hno
  have hScl : IsClosed (rp s ⁻¹' A.trace) := (trace_closed A).preimage (rp_cont s)
  have hγA : rp s γ ∈ A.trace := h.at' ▸ ⟨τ, ⟨h.τm.1.le, h.τm.2.le⟩, rfl⟩
  -- the last point of `A` before `u`
  obtain ⟨x1, hx1⟩ := ((isCompact_Icc (a := γ) (b := u)).inter_left hScl).exists_isGreatest ⟨γ, hγA, le_rfl, hu⟩
  have hx1A : rp s x1 ∈ A.trace := hx1.1.1
  have hx1u : x1 < u := hx1.1.2.2.lt_of_ne fun e => hno (e ▸ hx1A)
  have hx10 : 0 < x1 := h.γ0.trans_le hx1.1.2.1
  have hoff1 : ∀ w ∈ Ioc x1 u, rp s w ∉ A.trace := fun w hw hm => absurd (hx1.2 ⟨hm, hx1.1.2.1.trans hw.1.le, hw.2⟩) (not_le.2 hw.1)
  by_cases hup : ∃ w ≥ u, rp s w ∈ A.trace
  · -- the next point of `A` after `u`
    obtain ⟨w, hw, hwA⟩ := hup
    obtain ⟨x2, hx2⟩ := ((isCompact_Icc (a := u) (b := w)).inter_left hScl).exists_isLeast ⟨w, hwA, hw, le_rfl⟩
    have hx2A : rp s x2 ∈ A.trace := hx2.1.1
    have hux2 : u < x2 := hx2.1.2.1.lt_of_ne fun e => hno (e ▸ hx2A)
    have hon : ∀ v ∈ Ioo x1 x2, rp s v ∈ B.trace ∧ rp s v ∉ A.trace := fun v hv => by
      have h1 : rp s v ∉ A.trace := fun hm => by
        rcases le_total v u with h2 | h2
        · exact hoff1 v ⟨hv.1, h2⟩ hm
        · exact absurd (hx2.2 ⟨hm, h2, hv.2.le.trans hx2.1.2.2⟩) (not_le.2 hv.2)
      exact ⟨(h.cov v (hx1.1.2.1.trans hv.1.le)).resolve_left h1, h1⟩
    have h12 : x1 < x2 := hx1u.trans hux2
    have hBin := closed_seg h12 fun v hv => (hon v hv).1
    have hT := h.dir x1 x2 h12 hon ⟨le_rfl, h12.le⟩ ⟨h12.le, le_rfl⟩ h12
    have b1 := hBin x1 ⟨le_rfl, h12.le⟩
    have b2 := hBin x2 ⟨h12.le, le_rfl⟩
    have hP := (h.ord _ ⟨hx2A, b2⟩ _ ⟨hx1A, b1⟩ ⟨b2, b1, hT.le⟩).2.2
    obtain ⟨m1, r1⟩ := h.late hx10 hx1A
    obtain ⟨m2, r2⟩ := h.late (hx10.trans h12) hx2A
    have hlt : A.firstTime {rp s x2} < A.firstTime {rp s x1} := hP.lt_of_ne fun e => h12.ne' (rp_inj s (time_inj hx2A hx1A e))
    have hγ1 : γ < x1 := hx1.1.2.1.lt_of_ne fun e => by
      have h5 : A.firstTime {rp s x1} = τ := by
        rw [← e, ← h.at']; exact N15_1.firstTime_run h.sA ⟨h.τm.1.le, h.τm.2.le⟩
      rw [h5] at hlt; exact absurd m2.1 (not_le.2 hlt)
    exact no_cross h.sA h.a1 h.hA hγ1 h12 h.τm.1.le m2.1 hlt m1.2 h.at' r2 r1
  · -- the bank `B` cannot come from the end
    push Not at hup
    have hon : ∀ v > x1, rp s v ∈ B.trace ∧ rp s v ∉ A.trace := fun v hv => by
      have h1 : rp s v ∉ A.trace := (le_total v u).elim (fun h2 => hoff1 v ⟨hv, h2⟩) fun h2 => hup v h2
      exact ⟨(h.cov v (hx1.1.2.1.trans hv.le)).resolve_left h1, h1⟩
    have hBu := (hon u hx1u).1
    obtain ⟨n1, n2⟩ := N17_2Step.firstTime_spec hBu
    have n3 : B.firstTime {rp s u} < 1 := n1.2.lt_of_ne fun e => rp_ne_pole s u (by rw [← n2, e]; exact h.b1)
    have hle : ∀ v > u, B.firstTime {rp s v} ≤ B.firstTime {rp s u} := fun v hv =>
      (h.dir x1 v (hx1u.trans hv) (fun w hw => hon w hw.1) ⟨hx1u.le, hv.le⟩ ⟨(hx1u.trans hv).le, le_rfl⟩ hv).le
    have hpB : pole ∈ B.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, h.b1⟩
    have hlim : Tendsto (fun v => B.firstTime {rp s v}) atTop (𝓝 (B.firstTime {pole})) := by
      refine ((N67_2Fin.time_cont h.sB) pole hpB).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨rp_pole s, ?_⟩)
      filter_upwards [eventually_gt_atTop x1] with v hv; exact (hon v hv).1
    have h1 : B.firstTime {pole} = 1 := by
      have := N15_1.firstTime_run h.sB (u := 1) ⟨zero_le_one, le_rfl⟩
      rwa [show B.run 1 = pole from h.b1] at this
    rw [h1] at hlim
    exact absurd (le_of_tendsto hlim (by filter_upwards [eventually_gt_atTop u] with v hv; exact hle v hv)) (not_le.2 n3)

/-- **The tail of `A` is the axis beyond `γ`.** -/
theorem Set2.tail (h : Set2 A B s τ γ) : A.run '' Icc τ 1 = insert pole (rp s '' Ici γ) := by
  have hpA : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, h.a1⟩
  have hsub : insert pole (rp s '' Ici γ) ⊆ A.trace := by
    rintro _ (rfl | ⟨u, hu, rfl⟩)
    exacts [hpA, h.cover u hu]
  have h1 : A.firstTime {pole} = 1 := by
    have := N15_1.firstTime_run h.sA (u := 1) ⟨zero_le_one, le_rfl⟩
    rwa [show A.run 1 = pole from h.a1] at this
  have h2 : A.firstTime {rp s γ} = τ := by rw [← h.at']; exact N15_1.firstTime_run h.sA ⟨h.τm.1.le, h.τm.2.le⟩
  have hcon : IsPreconnected (insert pole (rp s '' Ici γ)) :=
    (isPreconnected_Ici.image _ (rp_cont s).continuousOn).subset_closure (subset_insert _ _) (insert_subset
      (mem_closure_of_tendsto (rp_pole s) (by filter_upwards [eventually_ge_atTop γ] with v hv; exact ⟨v, hv, rfl⟩)) subset_closure)
  have himg := (hcon.image _ ((N67_2Fin.time_cont h.sA).mono hsub)).ordConnected
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨q, hq, e⟩ := himg.out ⟨rp s γ, Or.inr ⟨γ, self_mem_Ici, rfl⟩, h2⟩ ⟨pole, mem_insert _ _, h1⟩ ht
    have := (N17_2Step.firstTime_spec (hsub hq)).2
    simp only at e
    rw [e] at this; rw [this]; exact hq
  · rintro _ (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨1, ⟨h.τm.2.le, le_rfl⟩, h.a1⟩
    · obtain ⟨m, r⟩ := h.late (h.γ0.trans_le hu) (h.cover u hu)
      exact ⟨_, ⟨m.1, m.2.le⟩, r⟩

end IGBlueprint.Lib.N72_9FinArc
