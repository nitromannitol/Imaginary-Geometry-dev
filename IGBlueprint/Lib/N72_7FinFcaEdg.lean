import IGBlueprint.Lib.N72_7FinFcaOut

/-!
# Node 72.7, `CarryStepH`: the end of the right wall is an outer side of the bare path

`near_outer`: in the frame of the bare path the end of the right wall is on the edge of the domain which has the line before `q` on its boundary (`Outer`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Fca

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Root filled real_cl)
open IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open QuantumZipper (H)

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision} {g : HField} {φ : SphereMap} {a : ℂ → ℝ} {V : Window} {O : Region} {q v₀ v₁ σ₀ σ₁ : ℝ}

/-- **The outer side.** -/
theorem near_outer (hr : N72_3Fin.Rec4.Rt p d) (hX : (Fot.bp p.K g).trace ⊆ closure half) (h : Fot.Near p x d g φ a V O q v₀ v₁ σ₀ σ₁) :
    ∃ A, Fot.Outer (Fot.bp p.K g) q v₁ A ∧ ∀ y ∈ A.trace, φ y ∈ (d.walls .right).trace := by
  have hc := near_cht h
  set X := Fot.bp p.K g with hXd
  obtain ⟨m1, m2, m3⟩ := h.extr.mem
  obtain ⟨n1, n2, n3⟩ := h.mem
  set Q : Set Sph := (X.part 0 v₁).trace with hQ
  have eQ : Q = X.run '' Icc 0 v₁ := N15_1.trace_part X le_rfl (m1.trans m2).le m3.le
  have Qcl : Q ⊆ closure half := by
    rw [eQ]; exact (image_mono (Icc_subset_Icc le_rfl m3.le)).trans hX
  have eF : φ '' Q = d.future.run '' Icc σ₀ σ₁ := by
    rw [← N15_1.trace_part d.future n1 n2.le n3, ← h.path, map_tr (hc.cont.mono Qcl)]
  have QY : ∀ y ∈ Q, φ y ∈ d.future.trace := fun y hy => by
    have h1 : φ y ∈ φ '' Q := ⟨y, hy, rfl⟩
    rw [eF] at h1
    exact image_mono (Icc_subset_Icc n1 n3) h1
  -- the inverse
  set ψ := InverseOn φ (closure half) with hψ
  obtain ⟨c1, c2⟩ := Inv_spec hc
  have back : ∀ y ∈ closure half, ψ (φ y) = y := fun y hy => by
    obtain ⟨h1, h2⟩ := c2 (φ y) ⟨y, hy, rfl⟩
    exact h.inj h1 hy h2
  have adh : ∀ {M : Set Sph} {y : Sph}, M ⊆ φ '' closure half → y ∈ closure M → y ∈ φ '' closure half → ψ y ∈ closure (ψ '' M) := fun hM h1 h2 =>
    ((c1 _ h2).mono hM).mem_closure_image h1
  -- the window at the foot
  obtain ⟨ε, hε, P, p1, p2, p3, p4⟩ := near_line h
  have hqI : q ∈ Ioo (q - ε) (q + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hnear⟩ := cht_near hc (fun y hy => ⟨_, (p4 y hy).1⟩) hqI h.foot
  obtain ⟨N, hN, alone⟩ := h.alone
  obtain ⟨N', hN', oN, fN⟩ := _root_.mem_nhds_iff.1 hN
  obtain ⟨c₀, hc₀, L, τ, hτ, L1, L2, L3, L4, L5, L6, L7⟩ := beside hr (O := ball (d.foot : ℂ) δ ∩ pt ⁻¹' N') (isOpen_ball.inter (oN.preimage OnePoint.continuous_coe))
    ⟨mem_ball_self hδ, fN⟩
  set W := (d.walls .right) with hW
  have W1 : W.run 1 = realPt d.foot := hr.endR
  have LH : pt '' L ⊆ φ '' half := by rintro _ ⟨z, hz, rfl⟩; exact hnear z (L2 hz).1 (L3 hz)
  have LC : pt '' L ⊆ φ '' closure half := LH.trans (image_mono subset_closure)
  set M : Set Sph := ψ '' (pt '' L) with hM
  have Mh : M ⊆ half := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := LH hy
    rw [back z (subset_closure hz)]; exact hz
  have MQ : Disjoint M Q := disjoint_left.2 fun y hy hyQ => by
    obtain ⟨y', ⟨z, hz, rfl⟩, rfl⟩ := hy
    have h1 := QY _ hyQ
    rw [(c2 _ (LC ⟨z, hz, rfl⟩)).2] at h1
    exact L4 z hz h1
  have Mc : IsPreconnected M := (L1.image _ OnePoint.continuous_coe.continuousOn).image _ (c1.mono LC)
  have MS : M ⊆ half \ Q := fun y hy => ⟨Mh hy, disjoint_left.1 MQ hy⟩
  have ne : L.Nonempty := closure_nonempty_iff.1 ⟨_, L7 d.foot ⟨by linarith, le_rfl⟩⟩
  obtain ⟨z₀, hz₀⟩ := ne
  have hm : ψ (pt z₀) ∈ M := ⟨_, ⟨z₀, hz₀, rfl⟩, rfl⟩
  set D := connectedComponentIn (half \ Q) (ψ (pt z₀)) with hD
  have MD : M ⊆ D := Mc.subset_connectedComponentIn hm MS
  have cQ : IsClosed Q := by rw [eQ]; exact (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have oH : IsOpen (half : Set Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap _ N59_2Fin.isOpen_uh
  have oD : IsOpen D := (oH.sdiff cQ).connectedComponentIn
  -- the points of the wall
  have wall : ∀ t ∈ Icc c₀ 1, W.run t ∈ φ '' closure half ∧ ψ (W.run t) ∈ closure M ∧ ψ (W.run t) ∈ Q := fun t ht => by
    obtain ⟨z, ⟨hz1, hz2⟩, e1⟩ := L5 t ht
    have h1 : W.run t ∈ φ '' closure half := by
      rcases ht.2.eq_or_lt with h2 | h2
      · rw [h2, W1, ← h.foot]; exact ⟨_, real_cl q, rfl⟩
      · have h3 := L6 t ⟨ht.1, h2⟩
        rw [e1] at h3
        rw [e1]; exact image_mono subset_closure (hnear z hz2.1 (N17_2Chart.mem_half.1 h3))
    refine ⟨h1, adh LC ?_ h1, ?_⟩
    · rw [e1]; exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz1, rfl⟩
    · obtain ⟨σ, hσ, e2⟩ := (hr.walls .right).2.2.1 (show W.run t ∈ W.trace from ⟨t, ⟨hc₀.1.le.trans ht.1, ht.2⟩, rfl⟩)
      have h2 := alone σ hσ (hN' (by rw [e2, e1]; exact hz2.2))
      have h3 : W.run t ∈ φ '' Q := by rw [eF, ← e2]; exact ⟨σ, h2, rfl⟩
      obtain ⟨y, hy, e3⟩ := h3
      rw [← e3, back y (Qcl hy)]; exact hy
  -- the curve
  set F : ℝ → Sph := fun u => ψ (W.run (c₀ + u * (1 - c₀))) with hF
  have pos : 0 < 1 - c₀ := by linarith [hc₀.2]
  have km : ∀ u ∈ Icc (0 : ℝ) 1, c₀ + u * (1 - c₀) ∈ Icc c₀ 1 := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have Fc : ContinuousOn F (Icc 0 1) :=
    c1.comp ((N17_2Window.continuous_run W).comp (by fun_prop : Continuous fun u : ℝ => c₀ + u * (1 - c₀))).continuousOn fun u hu => (wall _ (km u hu)).1
  have Fi : InjOn F (Icc 0 1) := fun u hu u' hu' e1 => by
    have h1 : W.run (c₀ + u * (1 - c₀)) = W.run (c₀ + u' * (1 - c₀)) := by
      rw [← (c2 _ (wall _ (km u hu)).1).2, ← (c2 _ (wall _ (km u' hu')).1).2]; exact congrArg φ e1
    have h2 := (hr.walls .right).2.1 ⟨hc₀.1.le.trans (km u hu).1, (km u hu).2⟩ ⟨hc₀.1.le.trans (km u' hu').1, (km u' hu').2⟩ h1
    exact mul_right_cancel₀ pos.ne' (add_left_cancel h2)
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked Fc
  have F1 : F 1 = realPt q := by
    show ψ (W.run (c₀ + 1 * (1 - c₀))) = _
    rw [one_mul, add_sub_cancel, W1, ← h.foot, back _ (real_cl q)]
  refine ⟨Curve.ofFun F, ⟨hκ.simple Fi, hκ.finish.trans F1, ?_, D, ⟨_, MS hm, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro y ⟨hy, hne⟩
    rw [hκ.trace] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hu1 : u < 1 := hu.2.lt_of_ne fun e1 => hne (by rw [e1]; exact F1)
    have h1 : c₀ + u * (1 - c₀) < 1 := by nlinarith
    obtain ⟨z, ⟨-, hz2⟩, e1⟩ := L5 _ (km u hu)
    have h3 := L6 _ ⟨(km u hu).1, h1⟩
    rw [e1] at h3
    obtain ⟨y, hy, e2⟩ := hnear z hz2.1 (N17_2Chart.mem_half.1 h3)
    show ψ (W.run _) ∈ half
    rw [e1, ← e2, back y (subset_closure hy)]; exact hy
  · have h1 : ∀ᶠ y in 𝓝 q, P y ∈ Ioi (d.foot - τ) :=
      (p1.continuousAt (Ioo_mem_nhds hqI.1 hqI.2)).eventually_mem (Ioi_mem_nhds (by rw [p3]; linarith))
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min η ε, lt_min hη hε, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have l1 := min_le_left η ε
    have l2 := min_le_right η ε
    have hyI : y ∈ Ioo (q - ε) (q + ε) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h3 : P y ∈ Icc (d.foot - τ) d.foot :=
      ⟨(h2 (y := y) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])).le, by rw [← p3]; exact (p2 hyI hqI hy.2).le⟩
    have h4 : realPt (P y) ∈ closure (pt '' L) := image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, L7 _ h3, rfl⟩
    have h5 := adh LC h4 (by rw [← (p4 y hyI).1]; exact ⟨_, real_cl y, rfl⟩)
    rw [← (p4 y hyI).1, back _ (real_cl y)] at h5
    exact closure_mono MD h5
  · intro y hy
    rw [hκ.trace] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨-, h1, h2⟩ := wall _ (km u hu)
    rw [oD.frontier_eq]
    exact ⟨closure_mono MD h1, fun h3 => (connectedComponentIn_subset _ _ h3).2 h2⟩
  · intro y hy
    rw [hκ.trace] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [show φ (F u) = W.run (c₀ + u * (1 - c₀)) from (c2 _ (wall _ (km u hu)).1).2]
    exact ⟨_, ⟨hc₀.1.le.trans (km u hu).1, (km u hu).2⟩, rfl⟩

end IGBlueprint.Lib.N72_7Fin.Fca
