import IGBlueprint.Lib.N65_3FinWru
import IGBlueprint.Lib.N65_3FinWnr
import IGBlueprint.Lib.N65_3FinUcl

/-!
# Node 65.3, `WallStep`: the arm of a late comparison along the wall

* `cell_sub`: the cell lies in the domain left at an earlier time.
* `pole_access`: the points of the closed half-plane near the pole are seen by the chart of the cell near the real point `y` of the chart of the cut.
* `wall_side`: near `y` the chart of the cut runs along the arm of the colour of the fusion.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_3Fin (Late arm)
open IGBlueprint.Lib.N60_4Fin (Lifted late_band exists_mod)
open IGBlueprint.Lib.N65_4Fin (Facts Split Two run_cts)
open IGBlueprint.Fusion (parentArm)
open IGBlueprint.Lib.N63_7Fin (Fo)

variable {d d' : Fusion} {t : ℝ≥0} {Φ : SphereMap} {U : Region}

/-- **The cell lies in the domain left at an earlier time.** -/
theorem cell_sub (hF : N60_3Fin.Fused d) (hS : Scut d t Φ U) (ht : t ≤ Fusion.time d) : Fusion.cell d ⊆ U := by
  have hE := hF.marked.2.1
  refine N14_1.subset_of_frontier hE.1.2.1.2.isPreconnected hS.ext.1.2.1.1 (fun x hx hf => ?_) ⟨_, hF.marked.1.2.2.1, hS.mem⟩
  obtain ⟨h1, h2⟩ := N60_3Fin.cell_half d hx
  rw [hS.ext.1.2.1.1.frontier_eq, N77_3Fin.closure_eq hS.ext] at hf
  obtain ⟨⟨y, hy, rfl⟩, h3⟩ := hf
  have h4 : y ∉ half := fun h => h3 (hS.ext.1.2.2.1.mapsTo h)
  obtain ⟨s, hs, e⟩ := hS.bdry y hy h4 h1
  refine h2 ?_
  rw [N60_3Fin.past_trace hF, ← e]
  exact mem_image_of_mem _ (mem_image_of_mem _ ⟨s, ⟨hs.1, hs.2.trans ht⟩, rfl⟩)

/-- The image of the pole under the chart of the cell is the point of the joint. -/
theorem split_pole (h2 : Two d) {p : ℝ} {χ κ ψ : ℝ → ℝ} (hS : Split d (opc d) p 1 χ κ ψ) : (parentArm d (opc d)).run p = exchange (Fusion.chart d pole) := by
  rw [hS.new.runR]
  have := (N65_4Fin.endStep _ h2.next.pos h2.next.glue h2.next.rooted (opc d)).2.1
  rw [show (parentArm (N65_4Fin.low d) (opc d)).run 1 = pole from this]; rfl

/-- **The access of the pole.** -/
theorem pole_access (h2 : Two d) (hleave : ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 → ∃ T ∈ Ioo a b, (parentArm (N65_4Fin.low d) (opc d)).run T ∈ half)
    {p : ℝ} {χ κ ψ : ℝ → ℝ} (hS : Split d (opc d) p 1 χ κ ψ) {c : OneCut} (hC : Scut d t (cch c) c.U) (ht : t ≤ Fusion.time d) (hd' : Facts d') {x y : ℝ}
    (hT : Touch d d' c p x y) {ε : ℝ} (hε : 0 < ε) (hinj : InjOn (fun x : ℝ => cch c (realPt x)) (Ioo (y - ε) (y + ε))) :
    ∃ O, IsOpen O ∧ pole ∈ O ∧ ∀ x ∈ closure half ∩ O, ∃ η ∈ closure H ∩ closedBall (y : ℂ) (ε / 2), cch c (pt η) = Fusion.chart d x := by
  have hF := h2.base.good'.fused'
  have hE := hF.marked.2.1
  have hcell := cell_sub hF hC ht
  obtain ⟨a, b, a', b', ζ, hζ, hx, hxp⟩ := hT.clk
  have hN := hS.new
  have hP := split_pole h2 hS
  have hy : Fo c (realPt y) = exchange (Fusion.chart d pole) := by
    rw [← hP, ← hxp, hζ.run x (Ioo_subset_Icc_self hx), hT.real]
  refine near_access hC.ext hC.sub hE hcell (frontier_subset_closure N17_2Far.pole_mem_frontier) hε hinj (fun O hO hpO O' hO' hyO' => ?_)
    (by rw [cch_Fo, hy, N3_2.exchange_exchange])
  set A := parentArm (N65_4Fin.low d) (opc d) with hA
  set B := parentArm d' (opc d) with hB
  have hA1 : A.run 1 = pole := (N65_4Fin.endStep _ h2.next.pos h2.next.glue h2.next.rooted (opc d)).2.1
  -- times near the end of the lower bank and near `x`
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 ((run_cts A).continuousAt.preimage_mem_nhds (hO.mem_nhds (show A.run 1 ∈ O by rw [hA1]; exact hpO)))
  obtain ⟨δ', hδ', h4⟩ := Metric.mem_nhds_iff.1 ((run_cts B).continuousAt.preimage_mem_nhds (hO'.mem_nhds (show B.run x ∈ O' by rw [hT.real]; exact hyO')))
  obtain ⟨x₁, h5, h6⟩ := exists_between (show max a (x - δ') < x from max_lt hx.1 (by linarith))
  have hx₁ : x₁ ∈ Ioo a b := ⟨(le_max_left _ _).trans_lt h5, h6.trans hx.2⟩
  have h7 : ζ x₁ < p := by rw [← hxp]; exact (hζ.lt_iff (Ioo_subset_Icc_self hx₁) (Ioo_subset_Icc_self hx)).2 h6
  obtain ⟨r, h8, h9⟩ := exists_between (show max 0 (ζ x₁) < p from max_lt hN.lt' h7)
  obtain ⟨τ₁, h10, h11⟩ := hN.surjO (r := r) ⟨(le_max_left _ _).trans_lt h8, h9⟩
  obtain ⟨τ, hτ, hh⟩ := hleave (max τ₁ (1 - δ)) 1 (h10.1.le.trans (le_max_left _ _)) (max_lt h10.2 (by linarith)) le_rfl
  have hτ₁ : τ₁ < τ := (le_max_left _ _).trans_lt hτ.1
  have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨h10.1.trans hτ₁, hτ.2⟩
  have h12 : ζ x₁ < χ τ := ((le_max_right _ _).trans_lt h8).trans (by
    rw [← h11]; exact (hN.lt_iff (Ioo_subset_Icc_self h10) (Ioo_subset_Icc_self hτI)).2 hτ₁)
  have h13 : χ τ < ζ x := by rw [hxp]; exact (hN.mapsO hτI).2
  obtain ⟨x', h14, h15⟩ := hζ.surjO (r := χ τ) ⟨(hζ.mapsO hx₁).1.trans h12, h13.trans (hζ.mapsO hx).2⟩
  have h16 : x₁ < x' := (hζ.lt_iff (Ioo_subset_Icc_self hx₁) (Ioo_subset_Icc_self h14)).1 (h15 ▸ h12)
  have h17 : x' < x := (hζ.lt_iff (Ioo_subset_Icc_self h14) (Ioo_subset_Icc_self hx)).1 (h15 ▸ h13)
  have h18 : cch c (B.run x') = Fusion.chart d (A.run τ) := by
    rw [cch_Fo, ← hζ.run x' (Ioo_subset_Icc_self h14), h15, hN.run τ (Ioo_subset_Icc_self hτI)]
    exact N3_2.exchange_exchange _
  have hBcl : B.run x' ∈ closure half := (N65_4Fin.endStep _ hd'.pos hd'.glue hd'.rooted (opc d)).2.2
    ⟨x', ⟨hζ.hu.1.trans h14.1.le, h14.2.le.trans hζ.hv.2⟩, rfl⟩
  refine ⟨A.run τ, ⟨hh, h3 (by rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right _ _).trans_lt hτ.1, by linarith [hτ.2]⟩)⟩, B.run x', ⟨?_, h4 (by
    rw [Real.ball_eq_Ioo]; exact ⟨((le_max_right _ _).trans_lt h5).trans h16, by linarith⟩)⟩, h18⟩
  exact N49_2Fin.half_of_img hC.ext hC.sub hBcl (by rw [h18]; exact hcell (hE.1.2.2.1.mapsTo hh))

/-- The points of the lifted band are on the past, in the coordinate of the arms. -/
theorem lifted_past (hG : N60_4Fin.Good d) {t₁ : ℝ≥0} (h1 : t₁ < Fusion.time d) {c₀ : Candidate} {W : BankPair} (hW : Lifted d c₀ t₁ W) {s : Side} {z : Sph}
    (hz : z ∈ (W s).trace) : coverIn d.u z ∈ pastIn d t₁ := by
  obtain ⟨χ, σ, M⟩ := exists_mod hG
  have hL := M.stops.lift t₁ h1.le
  have h2 : z ∈ W.rim := by cases s; exacts [Or.inl hz, Or.inr hz]
  have h3 := N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered hW.enc.1) h2
  have h4 : coverDisk d.u z ∈ ((Fusion.r d).arc t₁).trace := by
    rw [← hL.2.2.2.2.2, (N7_4Fin.map_facts' hL.2.2.2.2.1).2.2]; exact mem_image_of_mem _ h3
  rw [hG.fused.whole.arc_trace] at h4
  obtain ⟨w, ⟨s', hs', rfl⟩, e⟩ := h4
  exact ⟨s', hs', by show diskToHalf d.u _ = diskToHalf d.u (coverDisk d.u z); rw [← e]⟩

/-- **The lap near its end is near the pole.** -/
theorem lap_pole (h : glue d) {O : Set Sph} (hO : IsOpen O) (hp : pole ∈ O) : ∃ w₀ ∈ Ioo (-1 : ℝ) 0, ∀ w ∈ Icc (-1) w₀, ∃ x ∈ closure half ∩ O,
    coverIn d.u (upp d (lapAt w)) = Fusion.chart d x := by
  have hI := N65_2Fin.I_mem
  set σ := Fusion.side d with hσ
  have h1 : coverOut Complex.I (σ.toRight (lapAt (-1))) = pole := by
    have e : ∀ q : ℝ, q = 2 * π ∨ q = -(2 * π) → coverOut Complex.I (N57_2Fin.wp ((q : ℝ) : ℂ)) = pole := by
      have h0 : coverOut Complex.I (N57_2Fin.wp ((0 : ℝ) : ℂ)) = pole := by rw [Complex.ofReal_zero, N57_2Fin.wp_zero, N65_4Fin.out_pole hI]
      rintro q (rfl | rfl)
      · rw [← out_period, sub_self, h0]
      · rw [show -(2 * π) = 0 - 2 * π by ring, out_period, h0]
    rw [N65_2Fin.right_lap]
    refine e _ ?_
    cases σ <;> simp [Side.sign]
  have hz : σ.toRight (lapAt (-1)) ≠ pt 0 := by rw [N65_2Fin.right_lap]; exact N57_2Fin.wp_ne _
  have h2 : ContinuousAt (fun w => coverOut Complex.I (σ.toRight (lapAt w))) (-1) :=
    ContinuousAt.comp (g := coverOut Complex.I) (N59_2Fin.continuousAt_coverOut hI hz) ((N63_6Fin.cont_toRight σ).comp lapAt_cont).continuousAt
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 (h2.preimage_mem_nhds (hO.mem_nhds (by rw [h1]; exact hp)))
  refine ⟨-1 + min (δ / 2) (1 / 2), ⟨by linarith [lt_min (half_pos hδ) (one_half_pos (α := ℝ))], by linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]⟩, fun w hw => ?_⟩
  have hcl := N63_6Fin.toRight_cl σ (lapAt_cl w)
  refine ⟨_, ⟨N63_7Fin.cover_out hI hcl, h3 (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hw.1], by linarith [hw.2, min_le_left (δ / 2) (1 / 2 : ℝ)]⟩)⟩, ?_⟩
  exact (emb h).2.2.2.2.2.2.2.2 hcl

/-- **A late comparison for the wall**: after its time the path does not return to the point of the fusion, and the bank `σ` from the time `θ` on is on its lifted band. -/
structure Wit (d : Fusion) (θ : ℝ) (c₀ : Candidate) (t₁ : ℝ≥0) (W : BankPair) : Prop where
  mem : c₀ ∈ radialComparisons d.K d.w d.u
  rep : represents c₀ d.K d.w d.u d.g t₁
  late : Late d c₀ t₁
  ret : ∀ s, t₁ ≤ s → s < Fusion.time d → (Fusion.r d).tip s ≠ (Fusion.r d).tip (Fusion.time d)
  lift : Lifted d c₀ t₁ W
  suf : ((oldBanks d (Fusion.side d)).part θ 1).suffixOf (W (Fusion.side d))

theorem exists_wit (h : Facts d) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) : ∃ c₀ t₁ W, Wit d θ c₀ t₁ W := by
  obtain ⟨a, ha, h1⟩ := no_return h.good'.fused
  obtain ⟨b, hb, h2⟩ := late_band h.good' h.glue.2.2.1.1 (Fusion.side d) hθ
  obtain ⟨t₁, ht, c₀, hc, hr, hL⟩ := h.dense (max a b) (max_lt ha hb)
  obtain ⟨W, hW⟩ := N60_4Fin.lifted h.good'.fused hL
  exact ⟨c₀, t₁, W, hc, hr, hL, fun s hs => h1 s (((le_max_left _ _).trans_lt ht.1).trans_le hs), hW,
    (h2 t₁ ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩ c₀ W hr hW).1⟩

/-- **The chart of the cut runs along the arm of the colour of the fusion.** -/
theorem wall_side (h2 : Two d) (hleave : ∀ (a b : ℝ), 0 ≤ a → a < b → b ≤ 1 → ∃ T ∈ Ioo a b, (parentArm (N65_4Fin.low d) (opc d)).run T ∈ half)
    {ξ : ℝ → ℝ} (c1 : ContinuousOn ξ (Icc (-1) 0)) (c2 : StrictAntiOn ξ (Icc (-1) 0))
    (c3 : ∀ w ∈ Icc (-1 : ℝ) 0, ξ w ∈ Icc (0 : ℝ) 1 ∧ (oldBanks d (Fusion.side d)).run (ξ w) = upp d (lapAt w))
    {c₀ : Candidate} {t₁ : ℝ≥0} {W : BankPair} (hW : Wit d (ξ (-1) / 2) c₀ t₁ W) {c : OneCut} {O : Set ℂ} (hC : Cutting d t d' c O) (ht : t₁ < t) (hd' : Facts d')
    {p : ℝ} {χ κ ψ : ℝ → ℝ} (hS : Split d (opc d) p 1 χ κ ψ) {x y : ℝ} (hT : Touch d d' c p x y) (hin : (parentArm d (opc d)).run p ∈ half) :
    ∃ ε > 0, N60_3Fin.Runs (arm d c₀ (Fusion.side d)) (Fusion.side d) (cch c) (Ioo (y - ε) (y + ε)) := by
  have hb := h2.base
  have hu := hb.pos
  have hF := hb.good'.fused'
  have hSc := scut_of hu hb.good.run.gen hb.good.start hb.good'.fused.ne hC
  -- the point of the wall
  have hP := split_pole h2 hS
  have hyP : cch c (realPt y) = Fusion.chart d pole := by
    obtain ⟨a, b, a', b', ζ, hζ, hx, hxp⟩ := hT.clk
    rw [cch_Fo, ← hT.real, ← hζ.run x (Ioo_subset_Icc_self hx), hxp, hP]; exact N3_2.exchange_exchange _
  have hyh : cch c (realPt y) ∈ half := by
    rw [hyP, ← N3_2.exchange_exchange (Fusion.chart d pole), ← hP]; exact N47_2Fin.turn_exchange.maps hin
  have hyb : cch c (realPt y) ∉ between d t₁ t := by
    rintro ⟨s, hs, e⟩
    rw [hyP, hF.marked.2.2.1, ← N60_3Fin.past_fin hF] at e
    exact hW.ret s hs.1 (hs.2.trans_lt hC.lt) (OnePoint.coe_injective (N36_2Fin.inj_toHalf hu e))
  obtain ⟨s, ε, hε, τ, h3, h4⟩ := access_cut hu hF.whole hW.late hSc ht hyh hyb
  have hs : (arm d c₀ s).Simple := N60_3Fin.arm_simple hW.late s
  have hinj : InjOn (fun x : ℝ => cch c (realPt x)) (Ioo (y - ε) (y + ε)) := fun a ha b hb' e => by
    have h5 : τ a = τ b := hs (Ioo_subset_Icc_self (h3 a ha).1) (Ioo_subset_Icc_self (h3 b hb').1) (by rw [(h3 a ha).2, (h3 b hb').2]; exact e)
    exact h4.injOn ha hb' (by simp only [h5])
  obtain ⟨V, hV, hpV, h6⟩ := pole_access h2 hleave hS hSc hC.lt.le hd' hT hε hinj
  -- an interval of the old bank which is seen near `y`
  obtain ⟨w₁, hw₁, h7⟩ := lap_pole hb.glue hV hpV
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have m1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
  have hpos : 0 < ξ (-1) := (c3 _ m0).1.1.trans_lt (c2 m1 m0 (by norm_num))
  have h8 : ∀ᶠ w in 𝓝[Icc (-1) 0] (-1 : ℝ), ξ (-1) / 2 < ξ w := (c1 _ m1).eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, h9⟩ := Metric.mem_nhdsWithin_iff.1 h8
  set w₀ := min w₁ (-1 + δ / 2) with hw₀
  have a1 : -1 < w₀ := lt_min hw₁.1 (by linarith)
  have a2 : w₀ < 0 := (min_le_left _ _).trans_lt hw₁.2
  have hJ : ∀ w ∈ Icc (-1) w₀, w ∈ Icc (-1 : ℝ) 0 := fun w hw => ⟨hw.1, hw.2.trans a2.le⟩
  have h10 : ξ (-1) / 2 < ξ w₀ := h9 ⟨by rw [Real.ball_eq_Ioo]; exact ⟨by linarith, by linarith [min_le_right w₁ (-1 + δ / 2)]⟩, a1.le, a2.le⟩
  have h11 : ξ w₀ < ξ (-1) := c2 m1 ⟨a1.le, a2.le⟩ a1
  have hsurj : ∀ r ∈ Icc (ξ w₀) (ξ (-1)), ∃ w ∈ Icc (-1) w₀, ξ w = r := fun r hr => intermediate_value_Icc' a1.le (c1.mono hJ) hr
  have hsub : ∀ r ∈ Icc (ξ w₀) (ξ (-1)), (oldBanks d (Fusion.side d)).run r ∈ (W (Fusion.side d)).trace := fun r hr => by
    refine N65_2Fin.suffix_sub hW.suf ?_
    rw [N60_4Fin.part_tr _ (by linarith) (by linarith [(c3 _ m1).1.2]) le_rfl]
    exact ⟨r, ⟨by linarith [hr.1], hr.2.trans (c3 _ m1).1.2⟩, rfl⟩
  have harc : ∀ r ∈ Icc (ξ w₀) (ξ (-1)), coverIn d.u ((oldBanks d (Fusion.side d)).run r) ∈ (arm d c₀ s).trace := fun r hr => by
    have h12 := lifted_past hb.good' hW.late.lt hW.lift (hsub r hr)
    obtain ⟨w, hw, rfl⟩ := hsurj r hr
    obtain ⟨z, hz, e⟩ := h7 w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩
    obtain ⟨η, ⟨hη, hη'⟩, e'⟩ := h6 z hz
    rw [(c3 w (hJ w hw)).2, e, ← e'] at h12 ⊢
    have h13 : η ∉ H := fun h => by
      obtain ⟨s', hs', e2⟩ := h12
      exact disjoint_left.1 hSc.off (hSc.ext.1.2.2.1.mapsTo ⟨η, h, rfl⟩) ⟨s', ⟨hs'.1, hs'.2.trans ht.le⟩, e2⟩
    have h14 : 0 ≤ η.im := N9_4Fin.mem_shut.1 (N47_2Fin.mem_closure_pt.2 hη)
    have h15 : η.im = 0 := le_antisymm (not_lt.1 h13) h14
    have h16 : ((η.re : ℝ) : ℂ) = η := Complex.ext (by simp) (by simpa using h15.symm)
    rw [← h16, mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hη'
    obtain ⟨h17, h18⟩ := h3 η.re ⟨by linarith [hη'.1], by linarith [hη'.2]⟩
    refine ⟨τ η.re, Ioo_subset_Icc_self h17, h18.trans ?_⟩
    show cch c (pt ((η.re : ℝ) : ℂ)) = _
    rw [h16]
  obtain rfl := same_colour hb.good' hW.late.lt hW.lift (s := s) (σ := Fusion.side d) (hb.glue.2.2.1.1.2.1.1.1 _).1 (c3 _ ⟨a1.le, a2.le⟩).1.1 h11 (c3 _ m1).1.2 hsub harc
  exact ⟨ε, hε, τ, h3, h4⟩

end IGBlueprint.Lib.N65_3Fin
