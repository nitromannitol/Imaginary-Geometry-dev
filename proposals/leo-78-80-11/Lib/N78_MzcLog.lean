import IGBlueprint.Lib.N78_MzcEdg
import IGBlueprint.Lib.N78_MylGoA
import IGBlueprint.Lib.N78_MyxCht

/-!
# Node 78.1, `cx_mass`, the lens step: the two logarithms

The logarithm read in the lens and the logarithm read in the disk differ on the last chamber by one whole number of turns (`one_shift`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzc

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Mxy (look)
open IGBlueprint.Lib.N79_1Rul (place)
open IGBlueprint.Lib.N29_7Fin (LiftOK)

attribute [-instance] IGBlueprint.curveTopology

variable {e : Exp} {m : Curve × Curve} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {l : Lens} {F : SphereMap}

/-- The limit of the lift of the disk coordinate at the outer edge. -/
theorem edge_lift (hI : I.marked) (y : ℝ) : Tendsto I.diskLift (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 ((I.edgeAngle y : ℂ) * Complex.I)) := by
  have hδ : 0 < min I.modulus 1 := lt_min hI.2.2.2.1 one_pos
  obtain ⟨-, -, g, g1, -, g3, g4, -⟩ := AnnularCut.edge_local I hI y
  set k : ℂ → ℂ := fun w => -Complex.I * (w - I.modulus) with hk
  have hkc : Continuous k := by fun_prop
  have hky : k ((I.modulus : ℂ) + y * Complex.I) = y := by rw [hk]; linear_combination -(y : ℂ) * Complex.I_mul_I
  have hball : ball (y : ℂ) (min I.modulus 1) ∈ 𝓝 (y : ℂ) := isOpen_ball.mem_nhds (mem_ball_self hδ)
  have h1 : Tendsto k (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (y : ℂ)) := by
    have := hkc.tendsto ((I.modulus : ℂ) + y * Complex.I)
    rw [hky] at this; exact this.mono_left nhdsWithin_le_nhds
  have h2 := ((g1.differentiableAt hball).continuousAt.tendsto.comp h1).const_mul Complex.I
  rw [g4 y ⟨by linarith, by linarith⟩, mul_comm Complex.I (I.edgeAngle y : ℂ)] at h2
  refine h2.congr' ?_
  filter_upwards [h1 hball, self_mem_nhdsWithin] with w h3 h4
  have h5 : w.re < I.modulus := h4.2
  have h6 : (I.modulus : ℂ) + Complex.I * k w = w := by rw [hk]; linear_combination -(w - I.modulus) * Complex.I_mul_I
  have := (g3 (k w) h3 (by simp [hk]; exact h5)).1
  rw [h6] at this; exact this.symm

/-- The disk chart takes the disk coordinate back. -/
theorem chart_log (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : I.logPoint w ∈ I.outer.region ∧ ‖I.diskLog w‖ < 1 ∧ I.outer.diskChart (pt (I.diskLog w)) = I.logPoint w := by
  have hmap := hI.2.2.2.2.1
  obtain ⟨-, -, -, hext, -⟩ := id hI.1
  have hp := N78_Member.pole_notMem_region I hI
  have hR : I.logPoint w ∈ I.outer.region := (hmap.1.2.2.1.mapsTo (mem_image_of_mem _ (N78_Member.exp_sub_mem_ring I hw))).1
  have hv : pt (value (I.logPoint w)) = I.logPoint w := N78_Member.value_pt_eq fun h => hp (h ▸ hR)
  obtain ⟨q, hq, e1⟩ := hext.1.2.2.1.surjOn hR
  obtain ⟨⟨u, hu, e2⟩, h2⟩ := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ I.outer.diskChart x = pt (value (I.logPoint w))) ⟨q, hq, by rw [hv, e1]⟩
  have e3 : I.diskLog w = u := by
    show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = u
    unfold InverseOn
    rw [← e2]; rfl
  rw [e3, e2]
  exact ⟨hR, mem_ball_zero_iff.1 hu, h2.trans hv⟩

/-- The lift of the disk coordinate reads the region. -/
theorem lift_dom (hI : I.marked) (hf : Piece.Fit e m) (hc : I.outer.diskChart = (Datum.bare e m).diskChart) {w : ℂ} (hw : w ∈ I.openStrip) :
    I.diskLift w ∈ Datum.logDom e m ∧ Complex.exp (Datum.logChart e m (I.diskLift w)) = value (I.logPoint w) := by
  obtain ⟨-, h2, -⟩ := N78_Member.diskLift_spec I hI
  obtain ⟨h1, h5, h3⟩ := chart_log hI hw
  have h4 : (Datum.bare e m).diskChart (pt (Complex.exp (I.diskLift w))) = I.logPoint w := by rw [h2 w hw, ← hc, h3]
  have h6 : I.diskLift w ∈ Datum.logDom e m := by
    refine ⟨?_, by rw [h4]; exact fun h => N78_Member.pole_notMem_region I hI (h ▸ h1)⟩
    rw [← h2 w hw, Complex.norm_exp] at h5
    exact (Real.exp_lt_one_iff.1 h5).le
  exact ⟨h6, by rw [(Piece.logChart_spec e m hf).2.1 _ h6, h4]⟩

/-- What is used of the lens and of the chart `F`. -/
structure Rdg (I : AnnularCut) (D : Chamber) (l : Lens) (F : SphereMap) : Prop where
  mark : D.marked
  sub : D.U ⊆ I.strip
  valid : l.valid
  ok : LiftOK l
  cont : ContinuousOn F (closure half)
  into : MapsTo F half half
  same : ∀ z ∈ closure half, look l (F z) = I.logPoint (value (D.chart z))

theorem Rdg.close (h : Rdg I D l F) : MapsTo F (closure half) (closure half) := fun z hz => by
  have h1 := h.cont.image_closure ⟨z, hz, rfl⟩
  exact closure_mono h.into.image_subset h1

theorem Rdg.half_pt (h : Rdg I D l F) {z : ℂ} (hz : z ∈ H) : F (pt z) = pt (localCoord F z) ∧ localCoord F z ∈ H := by
  obtain ⟨u, hu, e⟩ := h.into ⟨z, hz, rfl⟩
  have : localCoord F z = u := by show value (F (pt z)) = u; rw [← e]; rfl
  rw [this]; exact ⟨e.symm, hu⟩

/-- **One shift.** -/
theorem one_shift (hI : I.marked) (hf : Piece.Fit e m) (hc : I.outer.diskChart = (Datum.bare e m).diskChart) (h : Rdg I D l F) :
    ∃ N : ℤ, ∀ t : ℝ, D.chart (realPt t) ∈ I.oneEdge → F (realPt t) ≠ pole → localCoord F t ≠ 0 → Datum.edge e m (I.edgeAngle (place D t)) ≠ pole →
      l.liftMap (localCoord F t) = Datum.edgeLog e m (I.edgeAngle (place D t)) + (N : ℂ) * (fullTurn : ℂ) * Complex.I := by
  obtain ⟨d1, d2, d3⟩ := N78_Mua.disk_map h.mark h.sub
  obtain ⟨l1, -, -⟩ := N78_Member.diskLift_spec I hI
  obtain ⟨L1, -, -⟩ := Piece.logChart_spec e m hf
  set g : ℂ → ℂ := fun z => l.liftMap (localCoord F z) - Datum.logChart e m (I.diskLift (localCoord D.chart z)) with hg
  have hφ : ∀ z ∈ closure H, F (pt z) ≠ pole → ContinuousWithinAt (localCoord F) H z := fun z hz hp => by
    have h1 : ContinuousWithinAt (fun z : ℂ => F (pt z)) H z :=
      ((h.cont (pt z) (N59_2Fin.pt_mem_closure (N29_7Fin.mem_clH.1 hz))).mono subset_closure).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => ⟨w, hw, rfl⟩
    exact ContinuousAt.comp_continuousWithinAt (Piece.continuousAt_value' hp) h1
  have hsub : ∀ z ∈ H, localCoord F z ∈ closure H \ {0} := fun z hz => ⟨subset_closure (h.half_pt hz).2, fun h0 => by
    have h1 := (h.half_pt hz).2
    rw [show localCoord F z = 0 from h0] at h1; exact lt_irrefl (0 : ℝ) h1⟩
  have hcg : ContinuousOn g H := by
    refine ContinuousOn.sub (h.ok.cont.comp (fun z hz => hφ z (subset_closure hz) ?_) hsub) ?_
    · rw [(h.half_pt hz).1]; exact OnePoint.coe_ne_infty _
    · exact L1.comp (l1.continuousOn.comp d1.continuousOn fun z hz => (d3 z hz).2.2) fun z hz => (lift_dom hI hf hc (d3 z hz).2.2).1
  have hex : ∀ z ∈ H, Complex.exp (g z) = 1 := fun z hz => by
    have h1 := h.same (pt z) (subset_closure ⟨z, hz, rfl⟩)
    rw [(h.half_pt hz).1, N78_Myx.look_half h.valid (h.half_pt hz).2] at h1
    have h2 : Complex.exp (l.liftMap (localCoord F z)) = value (I.logPoint (localCoord D.chart z)) := congrArg value h1
    rw [hg]
    show Complex.exp (_ - _) = 1
    rw [Complex.exp_sub, h2, ← (lift_dom hI hf hc (d3 z hz).2.2).2, div_self (Complex.exp_ne_zero _)]
  have hH : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hi : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 (hex _ hi)
  refine ⟨N, fun t ht hp h0 hpe => ?_⟩
  have hre : realPt t ∈ closure half := N9_8.realPt_mem_closure_half t
  have htc : (t : ℂ) ∈ closure H := N29_7Fin.mem_clH.2 (by simp)
  have := N78_Mva.bot_real' t
  -- the lens
  have a1 : Tendsto (fun z => l.liftMap (localCoord F z)) (𝓝[H] (t : ℂ)) (𝓝 (l.liftMap (localCoord F t))) := by
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hp
    have h1 : localCoord F t = u := by show value (F (realPt t)) = u; rw [← hu]; rfl
    have h2 : localCoord F t ∈ closure H \ {0} := by
      refine ⟨?_, h0⟩
      have := h.close hre
      rw [← hu] at this
      rw [h1]; exact N29_7Fin.mem_clH.2 (N59_2Fin.closure_half_im this)
    exact (h.ok.cont _ h2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφ t htc hp, eventually_nhdsWithin_of_forall hsub⟩)
  -- the disk
  have a2 : Tendsto (fun z => Datum.logChart e m (I.diskLift (localCoord D.chart z))) (𝓝[H] (t : ℂ)) (𝓝 (Datum.edgeLog e m (I.edgeAngle (place D t)))) := by
    have h1 := N78_Mua.disk_lim h.mark (N79_1Rul.edge_place ht)
    have h2 := (edge_lift hI (place D t)).comp (tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun z hz => (d3 z hz).2.2⟩)
    have h3 : ((I.edgeAngle (place D t) : ℂ) * Complex.I) ∈ Datum.logDom e m := ⟨by simp, hpe⟩
    exact (L1 _ h3).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, eventually_nhdsWithin_of_forall fun z hz => (lift_dom hI hf hc (d3 z hz).2.2).1⟩)
  have a3 : Tendsto g (𝓝[H] (t : ℂ)) (𝓝 (g Complex.I)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => Piece.exp_const hH hcg hex hi hz)
  have a4 := tendsto_nhds_unique a3 (a1.sub a2)
  rw [hN] at a4
  have e1 : (N : ℂ) * (fullTurn : ℂ) * Complex.I = N * (2 * π * Complex.I) := by unfold fullTurn; push_cast; ring
  rw [e1, a4]; ring

end IGBlueprint.Lib.N78_Mzc
