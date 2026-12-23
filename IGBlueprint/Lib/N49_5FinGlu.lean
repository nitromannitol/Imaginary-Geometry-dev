import IGBlueprint.Lib.N49_5FinCon

/-!
# Node 49.5: the glued band is a band

`Cof.band`: if the good contacts near the target give parts in the half-plane with connected complements, then `Z` is a band of `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (band_closed comp_adh jan_all south_out lower_conn open_half disk_conn disk_open of_rim rim_of prec_trans)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve} {c w : Sph}

/-- The part behind the good contact `c` is a band in the half-plane. -/
structure Fine (Z : BankPair) (X : Curve) (c : Sph) : Prop where
  good : Good Z X c
  conn : IsPreconnected (Zo Z c).closedᶜ
  sub : (Zo Z c).closed ⊆ closure half
  disk : ∀ C ∈ (Zo Z c).disks, C.U ⊆ half

/-- Fine contacts tend to the start of the banks. -/
structure Fof (Z : BankPair) (X : Curve) : Prop where
  walk : ∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start
  last : X.times X.finish = {1}
  end' : X.finish = pt 0
  cof : ∀ ε > 0, ∃ c, Fine Z X c ∧ (∀ s, (Z s).firstTime {c} < ε) ∧ 1 - ε < X.firstTime {c}

theorem Fof.toCof (h : Fof Z X) : Cof Z X := ⟨h.walk, h.last, fun ε hε => (h.cof ε hε).imp fun _ hc => ⟨hc.1.good, hc.2⟩⟩

theorem Fine.ord (f : Fine Z X c) : (Zo Z c).ordered (Xo X c) :=
  ordered_of f.good.pre (band_closed _) ⟨⟨_, fun h => south_out (f.sub h)⟩, f.conn⟩

theorem zero_nhalf : pt 0 ∉ half := by rw [← N7_3Fin.realPt_zero]; exact N7_3Fin.realPt_not_half 0

namespace Fof

variable (h : Fof Z X)
include h

theorem fine_disk {C : Chamber} (hC : C ∈ Z.disks) : ∃ c, Fine Z X c ∧ C ∈ (Zo Z c).disks := by
  have p := h.toCof.time_pos (s := .left) hC.1.1 (h.toCof.leave_ne hC)
  obtain ⟨c, hc, h1, -⟩ := h.cof _ p
  have h2 : (Z .left).precedes c C.enter := ⟨hc.good.mem.1, hC.1.1, (h1 .left).le⟩
  refine ⟨c, hc, (h.toCof.two.disk_out hc.good.mem (h.toCof.hd hc.good).fin).2 ⟨hC, ?_⟩⟩
  refine (h.toCof.two.dich hc.good.mem hC).resolve_right fun h3 => ?_
  have h4 := (h3 .left).2.2
  exact absurd (h1 .left) (not_lt.2 h4)

theorem fine_rim (hw : w ∈ Z.rim) (h0 : w ≠ X.finish) {t : ℝ} (ht : 0 < t) :
    ∃ c, Fine Z X c ∧ w ∈ (Zo Z c).rim ∧ ∀ s, (Z s).firstTime {c} < t := by
  obtain ⟨s, hs⟩ := of_rim hw
  obtain ⟨c, hc, h1, -⟩ := h.cof _ (lt_min (h.toCof.time_pos hs h0) ht)
  exact ⟨c, hc, (out_rim h.toCof.two hc.good.mem (h.toCof.hd hc.good).fin).2 ⟨s, contact_on s hc.good.mem, hs, ((h1 s).trans_le (min_le_left _ _)).le⟩,
    fun s => (h1 s).trans_le (min_le_right _ _)⟩

theorem disk_half {C : Chamber} (hC : C ∈ Z.disks) : C.U ⊆ half := by
  obtain ⟨c, f, h1⟩ := h.fine_disk hC; exact f.disk C h1

theorem sub : Z.closed ⊆ closure half := by
  refine union_subset (iUnion₂_subset fun C hC => (h.disk_half hC).trans subset_closure) fun w hw => ?_
  by_cases h0 : w = X.finish
  · rw [h0, h.end']; exact N17_2Chart.pt_zero_mem
  · obtain ⟨c, f, h1, -⟩ := h.fine_rim hw h0 one_pos; exact f.sub (Or.inr h1)

/-- The disks miss the rim. -/
theorem off {C : Chamber} (hC : C ∈ Z.disks) : Disjoint C.U Z.rim := by
  refine disjoint_left.2 fun w hwC hw => ?_
  by_cases h0 : w = X.finish
  · rw [h0, h.end'] at hwC; exact zero_nhalf (h.disk_half hC hwC)
  obtain ⟨s, hs⟩ := of_rim hw
  have p := h.toCof.time_pos (s := .left) hC.1.1 (h.toCof.leave_ne hC)
  obtain ⟨c, f, h1, h2⟩ := h.fine_rim hw h0 p
  have hC' : C ∈ (Zo Z c).disks := by
    refine (h.toCof.two.disk_out f.good.mem (h.toCof.hd f.good).fin).2 ⟨hC, ?_⟩
    exact (h.toCof.two.dich f.good.mem hC).resolve_right fun h3 => absurd (h2 .left) (not_lt.2 (h3 .left).2.2)
  exact disjoint_left.1 (N57_2Fin.disk_rim f.ord hC') hwC h1

/-- **The glued band is a band.** -/
theorem band : Z.ordered X := by
  have hP := h.toCof.glue
  have T := h.toCof.two
  have hq : north (-1) ∉ closure half := south_out
  refine ordered_of hP (band_closed Z) ⟨⟨_, fun h' => hq (h.sub h')⟩, isPreconnected_of_forall (north (-1)) fun p hpZ => ?_⟩
  suffices hqp : north (-1) ∈ connectedComponentIn Z.closedᶜ p from
    ⟨_, connectedComponentIn_subset _ _, hqp, mem_connectedComponentIn hpZ, isPreconnected_connectedComponentIn⟩
  have h0Z : pt 0 ∈ Z.closed := walk_closed .left (by rw [← h.end']; exact h.toCof.seed_mem .left)
  have hp0 : p ≠ pt 0 := fun e => hpZ (e ▸ h0Z)
  -- the outside of a small disc
  obtain ⟨ρ, hρ, hρ1, hpρ⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ p ∉ pt '' ball (0 : ℂ) ρ := by
    induction p using OnePoint.rec with
    | infty => exact ⟨1, one_pos, le_rfl, fun ⟨z, _, e⟩ => OnePoint.coe_ne_infty z e⟩
    | coe z =>
      have hz : 0 < ‖z‖ := norm_pos_iff.2 fun e => hp0 (congrArg pt e)
      refine ⟨min ‖z‖ 1, lt_min hz one_pos, min_le_right _ _, ?_⟩
      rintro ⟨y, hy, e⟩
      rw [OnePoint.coe_injective e, mem_ball_zero_iff] at hy
      exact absurd hy (not_lt.2 (min_le_left _ _))
  set K : Set Sph := (pt '' ball (0 : ℂ) ρ)ᶜ with hK
  have hBo : IsOpen (pt '' ball (0 : ℂ) ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hKn : IsPreconnected K := by
    have e : K = exchange '' (pt '' closedBall (0 : ℂ) ρ⁻¹) := by
      ext x
      constructor
      · intro hx
        refine ⟨exchange x, ?_, N3_2.exchange_exchange x⟩
        induction x using OnePoint.rec with
        | infty => exact ⟨0, by simp [inv_nonneg.2 hρ.le], (N59_2Fin.exchange_pole).symm⟩
        | coe z =>
          have hz : ρ ≤ ‖z‖ := not_lt.1 fun h' => hx ⟨z, mem_ball_zero_iff.2 h', rfl⟩
          have hz0 : z ≠ 0 := norm_pos_iff.1 (hρ.trans_le hz)
          refine ⟨-z⁻¹, ?_, (N59_2Fin.exchange_of_ne hz0).symm⟩
          rw [mem_closedBall_zero_iff, norm_neg, norm_inv]; exact inv_anti₀ hρ hz
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨y, hy, e⟩
        by_cases hz0 : z = 0
        · rw [hz0, N59_2Fin.exchange_zero] at e; exact OnePoint.coe_ne_infty y e
        · rw [N59_2Fin.exchange_of_ne hz0] at e
          rw [OnePoint.coe_injective e, mem_ball_zero_iff, norm_neg, norm_inv] at hy
          rw [mem_closedBall_zero_iff] at hz
          exact absurd hy (not_lt.2 (by rw [← inv_inv ρ]; exact inv_anti₀ (norm_pos_iff.2 hz0) hz))
    rw [e]
    exact ((convex_closedBall (0:ℂ) ρ⁻¹).isPreconnected.image _ OnePoint.continuous_coe.continuousOn).image _ N17_2Rev.continuous_exchange.continuousOn
  have pK : p ∈ K := hpρ
  have qK : north (-1) ∈ K := by
    rintro ⟨y, hy, e⟩
    rw [mem_ball_zero_iff, OnePoint.coe_injective e] at hy
    have : ‖((-1 : ℝ) : ℂ) * Complex.I‖ = 1 := by simp
    simp at hy; linarith
  -- early times
  have hst : ∀ s, (Z s).run 0 ∈ pt '' ball (0 : ℂ) ρ := fun s => by
    rw [show (Z s).run 0 = X.finish from (h.walk s).2.1, h.end']; exact ⟨0, mem_ball_self hρ, rfl⟩
  have hδ : ∀ s, ∃ δ > 0, ∀ t ∈ Icc 0 δ, (Z s).run t ∈ pt '' ball (0 : ℂ) ρ := fun s => by
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (hBo.preimage (N17_2Window.continuous_run (Z s))) 0 (hst s)
    exact ⟨δ / 2, half_pos hδ, fun t ht => h1 (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])⟩
  choose δ hδ0 hδ1 using hδ
  obtain ⟨c, f, hc, -⟩ := h.cof _ (lt_min (hδ0 .left) (hδ0 .right))
  have hc' : ∀ s, (Z s).firstTime {c} ≤ δ s := by
    rintro (_ | _); exacts [((hc _).trans_le (min_le_left _ _)).le, ((hc _).trans_le (min_le_right _ _)).le]
  have hcm := f.good.mem
  have hfin := (h.toCof.hd f.good).fin
  -- the near part
  have hs : ∀ s, (Z s).Simple := fun s => (h.walk s).1
  set A : Set Chamber := {C ∈ Z.disks | ∀ s, (Z s).precedes C.enter c} with hA
  set T' : Set Sph := {w | (Z .left).precedes w c} ∪ {w | (Z .right).precedes w c} with hT'
  have inT : ∀ {s w}, (Z s).precedes w c → w ∈ T' := fun {s w} hw => by cases s; exacts [Or.inl hw, Or.inr hw]
  have ofT : ∀ {w}, w ∈ T' → ∃ s, (Z s).precedes w c := fun hw => hw.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have hTK : ∀ w ∈ T', w ∉ K := fun w hw hwK => by
    obtain ⟨s, h1⟩ := ofT hw
    refine hwK ?_
    rw [← first_run h1.1]
    exact hδ1 s _ ⟨(first_mem _ _).1, h1.2.2.trans (hc' s)⟩
  have hTc : IsClosed T' := by
    have : ∀ s, IsClosed {w | (Z s).precedes w c} := fun s => by
      rw [(N57_2Fin.prec_run (hs s) (first_mem (Z s) c) (first_run (contact_on s hcm))).1]
      exact (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
    exact (this _).union (this _)
  have hfA : ∀ C ∈ A, frontier C.U ⊆ T' := by
    rintro C ⟨hC, hl⟩ w hw
    rcases front_cases hC hw with rfl | rfl | ⟨s, h1⟩
    · exact inT (s := .left) (prec_trans (hC.2.2.1 _) (hl _))
    · exact inT (s := .left) (hl _)
    · exact inT (s := s) (prec_trans ((mem_arc (hs s) (hC.2.2.1 s)).1 (open_sub _ h1)).2 (hl s))
  have hFc := N57_2Fin.family_closed (Z := Z) (A := A) (fun C hC => hC.1) hTc hfA
  set F := (⋃ C ∈ A, C.U) ∪ T' with hF
  have hFK : ∀ w ∈ K, w ∉ F := by
    rintro w hw (h1 | h1)
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
      have h2 := N14_1.subset_of_frontier hKn (disk_open hC.1) (fun v hv h3 => hTK v (hfA C hC h3) hv) ⟨w, hw, hwC⟩ qK
      exact hq (subset_closure (h.disk_half hC.1 h2))
    · exact hTK w h1 hw
  have hdo : ∀ {C}, C ∈ (Zo Z c).disks ↔ C ∈ Z.disks ∧ ∀ s, (Z s).precedes c C.leave := T.disk_out hcm hfin
  have hro : ∀ {w}, w ∈ (Zo Z c).rim ↔ ∃ s, (Z s).precedes c w := out_rim T hcm hfin
  have hun : Z.closed = (Zo Z c).closed ∪ F := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro w (hw | hw)
      · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
        rcases T.dich hcm hC with h1 | h1
        · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨C, hdo.2 ⟨hC, h1⟩, hwC⟩))
        · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨C, ⟨hC, h1⟩, hwC⟩))
      · obtain ⟨s, h1⟩ := of_rim hw
        rcases prec_total (contact_on s hcm) h1 with h2 | h2
        · exact Or.inl (Or.inr (hro.2 ⟨s, h2⟩))
        · exact Or.inr (Or.inr (inT h2))
    · rintro w (hw | hw)
      · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
        exact Or.inl (mem_iUnion₂.2 ⟨C, (hdo.1 hC).1, hwC⟩)
      · obtain ⟨s, h1⟩ := hro.1 hw; exact Or.inr (rim_of h1.2.1)
    · rintro w (hw | hw)
      · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
        exact Or.inl (mem_iUnion₂.2 ⟨C, hC.1, hwC⟩)
      · obtain ⟨s, h1⟩ := ofT hw; exact Or.inr (rim_of h1.1)
  have hint : (Zo Z c).closed ∩ F = {c} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr (hro.2 ⟨.left, hcm.1, hcm.1, le_rfl⟩), Or.inr (inT (s := .left) ⟨hcm.1, hcm.1, le_rfl⟩)⟩)
    rintro w ⟨h1, h2⟩
    rcases h1 with h1 | h1
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
      have hC := hdo.1 hC
      exfalso
      rcases h2 with h2 | h2
      · obtain ⟨B, hB, hwB⟩ := mem_iUnion₂.1 h2
        refine disjoint_left.1 (hP.apart C hC.1 B hB.1 fun e => ?_) hwC hwB
        subst e
        exact disk_ne hC.1 (prec_eq (hC.1.2.2.1 .left) (prec_trans (hB.2 .left) (hC.2 .left)))
      · obtain ⟨s, h3⟩ := ofT h2
        exact disjoint_left.1 (h.off hC.1) hwC (rim_of h3.1)
    · obtain ⟨s, h3⟩ := hro.1 h1
      rcases h2 with h2 | h2
      · obtain ⟨B, hB, hwB⟩ := mem_iUnion₂.1 h2
        exact absurd (rim_of h3.2.1) (disjoint_left.1 (h.off hB.1) hwB)
      · obtain ⟨r, h4⟩ := ofT h2
        by_cases e : s = r
        · subst e; exact prec_eq h4 h3
        · exact prec_eq h4 (T.side hcm (contact_of h3.2.1 h4.1 e) h3)
  rw [hun]
  have hpZ' : p ∉ (Zo Z c).closed ∪ F := hun ▸ hpZ
  have hqZ' : north (-1) ∉ (Zo Z c).closed ∪ F := hun ▸ fun h' => hq (h.sub h')
  refine jan_all (band_closed _) hFc (by rw [hint]; exact isPreconnected_singleton) hqZ' hpZ' hqZ' ?_ ?_
  · exact f.conn.subset_connectedComponentIn (fun h => hpZ' (Or.inl h)) Subset.rfl fun h => hqZ' (Or.inl h)
  · exact hKn.subset_connectedComponentIn pK (fun w hw => hFK w hw) qK

end Fof

end IGBlueprint.Lib.N49_5Fin
