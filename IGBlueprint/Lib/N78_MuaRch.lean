import IGBlueprint.Lib.N78_MuaTrn
import IGBlueprint.Lib.N79_1RulLevCor
import IGBlueprint.Lib.N79_1RulWtrDet
import IGBlueprint.Lib.N79_1RulAptGeo
import IGBlueprint.Lib.N78_MuaSidA

/-!
# Node 78.1, `heldValue_unique`: a chamber at the outer edge has its side reached

`edge_one`: a lift meets the outer edge at one point only. `wall_on`: the wall of a chamber is on the two lifts, on the bank or on the outer edge. `arc_pos`: the
positive side of the last chamber has an arc on a lift. `last_reached`: `SideReached` for the last chamber, so its turn is a `ChartTurn`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.E3 (HeldPath HeldTurn ChartTurn SideReached)
open IGBlueprint.Lib.N79_1Rul (IsLast)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

theorem seat_of (hI : I.marked) (hA : HeldPath I A second) :
    ∃ f g e e' s₀ s₀' H Y Y' ρ σ, N79_1RulPas.Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := exists_seat hI o
  exact ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S.stage⟩

/-- A lift meets the outer edge at one point. -/
theorem edge_one (hI : I.marked) (hA : HeldPath I A second) {E : Curve} (hE : E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) :
    ∃ Y : ℝ, ∀ z : ℂ, pt z ∈ E.trace → z.re = I.modulus → z.im = Y := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := seat_of hI hA
  have X := S.frame.X
  rcases hE with rfl | rfl
  · refine ⟨Y, fun z hz hre => ?_⟩
    obtain ⟨⟨t, rfl⟩, -⟩ := (S.frame.B.mem z).1 hz
    have K := side_dev X.D X.wide X.s1 X.re X.right
    exact K.im_right (K.edge hre).ge
  · refine ⟨Y', fun z hz hre => ?_⟩
    obtain ⟨⟨t, rfl⟩, -⟩ := (S.frame.C.mem z).1 hz
    have K := side_dev X.D' X.wide X.s1' X.re' X.right'
    exact K.im_right (K.edge hre).ge

/-- The wall of a chamber. -/
theorem wall_on (hD : D ∈ I.disks A second) (hp : pole ∉ closure D.U) (x : ℝ) :
    D.chart (realPt x) ∈ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace ∪ I.base ∪ I.oneEdge := by
  by_contra hn
  simp only [mem_union, not_or] at hn
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hn
  have hm := hD.2.1
  have hc := N79_1Rul.wall_mem hm x
  have ho := N79_1RulApt.wall_out hm x
  obtain ⟨z, hz⟩ := exists_pt (fun h => hp (h ▸ hc) : D.chart (realPt x) ≠ pole)
  rw [hz] at h1 h2 h3 h4 hc ho
  have hsub : D.U ⊆ pt '' I.openStrip := by
    obtain ⟨w, -, e⟩ := hD.1
    exact fun y hy => (connectedComponentIn_subset _ _ (e ▸ hy)).1
  have hcl : z ∈ closure I.openStrip := closure_pt.1 (closure_mono hsub hc)
  have hr : 0 ≤ z.re ∧ z.re ≤ I.modulus := by
    have : closure I.openStrip ⊆ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ I.modulus} := closure_minimal (fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩)
      ((isClosed_le continuous_const Complex.continuous_re).inter (isClosed_le Complex.continuous_re continuous_const))
    exact this hcl
  have h0 : z.re ≠ 0 := fun h => h3 ⟨z, h, rfl⟩
  have hM : z.re ≠ I.modulus := fun h => h4 ⟨z, h, rfl⟩
  set O : Set Sph := I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace) with hO
  have hzO : pt z ∈ O := ⟨⟨z, ⟨lt_of_le_of_ne hr.1 h0.symm, lt_of_le_of_ne hr.2 hM⟩, rfl⟩, fun h => h.elim h1 h2⟩
  have hOo : IsOpen O := by
    have : IsOpen I.openStrip := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    exact (pt_emb.isOpenMap _ this).sdiff ((E3.Piece.trace_closed _).union (E3.Piece.trace_closed _))
  obtain ⟨w, hw, e⟩ := hD.1
  have hK : IsOpen (connectedComponentIn O (pt z)) := hOo.connectedComponentIn
  obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 hc _ hK (mem_connectedComponentIn hzO)
  refine ho ?_
  have e : D.U = connectedComponentIn O w := e
  rw [e] at hu2 ⊢
  rw [connectedComponentIn_eq hu2, ← connectedComponentIn_eq hu1]
  exact mem_connectedComponentIn hzO

/-- From a filter which leads to the outer edge along the wall to an arc on a lift. -/
theorem arc_of (hI : I.marked) (hD : D ∈ I.disks A second) (hp : pole ∉ closure D.U) {l : Filter ℝ} [l.NeBot] {q : Sph} (hq : q ∈ I.oneEdge)
    (hl : Tendsto (fun x : ℝ => D.chart (realPt x)) l (𝓝 q)) (he : ∀ᶠ x in l, 0 < x ∧ D.chart (realPt x) ∉ I.oneEdge) :
    ∃ E : Curve, (E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) ∧ ∃ x : ℝ, 0 < x ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace := by
  have hm := hD.2.1
  have hc := N79_1Rul.wall_cont hm
  have hR : IsOpen (pt '' {z : ℂ | 0 < z.re}) := pt_emb.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
  obtain ⟨z, hz, rfl⟩ := hq
  have hz : z.re = I.modulus := hz
  have hz0 : pt z ∈ pt '' {z : ℂ | 0 < z.re} := ⟨z, by show 0 < z.re; rw [hz]; exact hI.2.2.2.1, rfl⟩
  obtain ⟨x, ⟨hx0, hx1⟩, hx2⟩ := (he.and (hl.eventually (hR.mem_nhds hz0))).exists
  have near : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace := by
    filter_upwards [N79_1Rul.off_near hm hp hx1, hc.continuousAt.eventually (hR.mem_nhds hx2)] with ξ h1 h2
    rcases wall_on hD hp ξ with (h | h) | h
    · exact h
    · obtain ⟨u, hu, e⟩ := h
      obtain ⟨v, hv, e'⟩ := h2
      have hu : u.re = 0 := hu
      have hv : 0 < v.re := hv
      rw [pt_emb.injective (e'.trans e.symm), hu] at hv
      exact absurd hv (lt_irrefl _)
    · exact absurd h h1
  have near' := (near.eventually_nhds).and (lt_mem_nhds hx0)
  by_cases h : ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ (I.pieces A second).1.trace
  · exact ⟨_, .inl rfl, x, hx0, h⟩
  · obtain ⟨ξ, h1, h2, h3⟩ := ((not_eventually.1 h).and_eventually near').exists
    refine ⟨_, .inr rfl, ξ, h3, ?_⟩
    filter_upwards [h2, hc.continuousAt.eventually ((E3.Piece.trace_closed _).isOpen_compl.mem_nhds h1)] with t h4 h5
    exact h4.resolve_left h5

/-- **The positive side of the last chamber has an arc on a lift.** -/
theorem arc_pos (hI : I.marked) (hA : HeldPath I A second) (hD : IsLast I A second D) :
    ∃ E : Curve, (E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) ∧ ∃ x : ℝ, 0 < x ∧ ∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := seat_of hI hA
  have hp := (S.last_spec hD).2.1
  have hm := hD.1.2.1
  obtain ⟨c1, c2, c3, -⟩ := N79_1RulWtr.edge_set S hD hm
  set T : Set ℝ := N79_1RulWtr.edgeSet I D ∩ Ici 0 with hT
  rcases T.eq_empty_or_nonempty with h | h
  · refine arc_of hI hD.1 hp (l := atTop) hD.2 ?_ ?_
    · have h2 := ((N79_1Rul.chart_cont hm) pole N1_1.pole_mem_closure_half).tendsto.comp QAbs.tendsto_realPt_atTop
      rwa [(N79_1Rul.chart_strip hm).1.2.2] at h2
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact ⟨hx, fun h1 => (h ▸ (⟨h1, le_of_lt hx⟩ : x ∈ T) : x ∈ (∅ : Set ℝ))⟩
  · have hb : BddBelow T := ⟨0, fun x hx => hx.2⟩
    have hr : sInf T ∈ T := (c1.inter isClosed_Ici).csInf_mem h hb
    have h0 : 0 < sInf T := lt_of_le_of_ne hr.2 fun h => c2 (h ▸ hr.1)
    refine arc_of hI hD.1 hp (l := 𝓝[<] sInf T) hr.1 ((N79_1Rul.wall_cont hm).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT h0] with x hx
    exact ⟨hx.1, fun h1 => absurd (csInf_le hb ⟨h1, hx.1.le⟩) (not_le.2 hx.2)⟩

/-- **The last chamber reaches the outer edge beside each lift.** -/
theorem last_reached (hI : I.marked) (hA : HeldPath I A second) (hD : IsLast I A second D) :
    SideReached I (I.pieces A second).1 (I.pieces A second).2 D := by
  obtain ⟨E, hE, harc⟩ := arc_pos hI hA hD
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := seat_of hI hA
  obtain ⟨V, -, hVo, hV, hU, -⟩ := N79_1RulWtr.last_region S hD
  obtain ⟨y₀, h0⟩ := edge_one hI hA hE
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ Ioo Y Y', y ≠ y₀ := by
    obtain ⟨a, ha⟩ := exists_between S.frame.X.ends
    obtain ⟨b, hb⟩ := exists_between ha.1
    by_cases h : a = y₀
    · exact ⟨b, ⟨hb.1, hb.2.trans ha.2⟩, fun h' => hb.2.ne (h'.trans h.symm)⟩
    · exact ⟨a, ha, h⟩
  set z : ℂ := (I.modulus : ℂ) + y * Complex.I with hz
  have hre : z.re = I.modulus := by simp [hz]
  have him : z.im = y := by simp [hz]
  refine ⟨E, hE, harc, y, fun h => hyn (him.symm.trans (h0 z h hre)), ?_⟩
  set W : Set ℂ := V ∩ {z | z.re < I.modulus} with hW
  have hWs : W ⊆ connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (localCoord D.chart Complex.I) := by
    have hpre : IsPreconnected W := by
      rw [← preconn_pt, ← hU]
      obtain ⟨w, -, e⟩ := hD.1.1
      rw [e]; exact isPreconnected_connectedComponentIn
    have hi : localCoord D.chart Complex.I ∈ W := by
      have h1 : D.chart (pt Complex.I) ∈ D.U :=
        (N79_1Rul.chart_strip hD.1.2.1).1.1.1.2.2.1.mapsTo ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩
      rw [hU] at h1
      obtain ⟨w, hw, e⟩ := h1
      have : localCoord D.chart Complex.I = w := by show value (D.chart (pt Complex.I)) = w; rw [← e]; rfl
      rwa [this]
    refine hpre.subset_connectedComponentIn hi fun w hw => ?_
    have h1 : pt w ∈ D.U := by rw [hU]; exact ⟨w, hw, rfl⟩
    obtain ⟨v, -, e⟩ := hD.1.1
    obtain ⟨⟨u, hu, e1⟩, h2⟩ := connectedComponentIn_subset _ _ (e ▸ h1)
    refine ⟨pt_emb.injective e1 ▸ hu, fun h3 => h2 ?_⟩
    rcases hE with rfl | rfl
    · exact .inl h3
    · exact .inr h3
  refine closure_mono hWs ?_
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hVo.mem_nhds (hV ⟨hre, by rwa [him]⟩)))
  have hub : z - ((δ / 2 : ℝ) : ℂ) ∈ ball z δ := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  refine ⟨_, (hδ' hub).1, (hδ' hub).2, ?_⟩
  show (z - ((δ / 2 : ℝ) : ℂ)).re < I.modulus
  rw [Complex.sub_re, hre, Complex.ofReal_re]; linarith

/-- The turn of the last chamber is read in the side chart. -/
theorem last_turn (hI : I.marked) (hA : HeldPath I A second) (hD : IsLast I A second D) {τ : ℂ → ℝ}
    (h : HeldTurn I (I.pieces A second).1 (I.pieces A second).2 D τ) : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ :=
  h.resolve_right fun h => (h.elim And.left And.left) (last_reached hI hA hD)

end IGBlueprint.Lib.N78_Mua
