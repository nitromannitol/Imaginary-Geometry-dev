import IGBlueprint.Lib.N49_5FinLnk
import IGBlueprint.Lib.N57_2FinPrj
import IGBlueprint.Lib.N57_2FinEar

/-!
# Node 49.5: `GeoStep`

The hypotheses of the step are turned into `Seq` (`lift_side` for each side, `follow` for the paths); the band, its cover clauses, the limits and the
links are the theorems on `Seq`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField}

theorem lift_eq (hw : Whole (radialTarget K w u g)) (hA : N23_1Fin.AllGen (radialTarget K w u g).W) (h0 : (radialTarget K w u g).W 0 = 2 * u.arg) :
    fullLift K w u g = N57_2Fin.liftC (radialTarget K w u g) := N57_2Fin.trace_eq hw hA u h0

/-- The lift of the path to `u`. -/
theorem up_of_path (hu : u ∈ H) (hw : Whole (radialTarget K w u g)) (hA : N23_1Fin.AllGen (radialTarget K w u g).W)
    (h0 : (radialTarget K w u g).W 0 = 2 * u.arg) : Up u (fullLift K w u g) ∧ (fullLift K w u g).map (coverIn u) = interiorTarget K w u g ∧
      ∀ Z : BankPair, Z.occupiedAt u (fullLift K w u g) → properShape K w u g Z := by
  have h1 := N57_2Fin.lift_ok hw hA u h0
  have e := lift_eq hw hA h0
  rw [← e] at h1
  refine ⟨⟨hu, h1.2.2.2.1, h1.2.1, h1.2.2.1, h1.2.2.2.2, (N59_2Fin.continuous_diskToHalf u hu).comp_continuousOn h1.1.2.2.2.2.1⟩, ?_, fun Z hZ =>
    ⟨h1.1, h1.2.1, h1.2.2.1, fun Y hY => ?_, hZ⟩⟩
  · rw [e]; exact N57_2Fin.lift_in hw hA hu h0
  · rw [e]; exact (N57_2Fin.lift_unique hw hA u h0 hY).symm

theorem side_of {v : ℕ → ℂ} {ε : ℕ → ℝ} {A : BankPair} (hu : u ∈ H) (hv : ∀ n, v n ∈ H ∧ v n ≠ u) (hl : Tendsto v atTop (𝓝 u)) (hL : ∀ n, Lab K w (v n) g)
    (hP : Paths K w u v g) (hε : Tendsto ε atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, ∀ s, markedMerge K w u (v n) g (A s) s (pt '' Metric.ball u (ε n))) (s : Side) :
    Side1 u v ε (A s) (fun n => geometricBanks K w (v n) g s) := by
  obtain ⟨n₀, hn₀⟩ := hm.exists
  have tr : ∀ {c : Curve} {p : ℝ} {O : Set Sph}, p ∈ Ioo (0 : ℝ) 1 → ((c.part 0 p).map exchange).trace ⊆ O → ∀ t ∈ Icc 0 p, exchange (c.run t) ∈ O := fun {c p O} hp h t ht => by
    have h2 := (N59_2Fin.map_facts' (N19_2.isCompact_trace (c.part 0 p)) subset_rfl N17_2Rev.continuous_exchange.continuousOn).2.2
    refine h (h2 ▸ mem_image_of_mem _ ?_)
    rw [N15_1.trace_part c le_rfl hp.1.le hp.2.le]; exact ⟨t, ht, rfl⟩
  refine ⟨hu, fun n => (hv n).1, hl, hε, (hn₀ s).1, (hn₀ s).2.1, fun n => ((hL n).ord.1 s).1, fun n => ((hL n).ord.1 s).2.1.trans (hL n).shape.2.1,
    fun n => ((hL n).ord.1 s).2.2.trans (hL n).shape.1.2.1, fun n => (walk_closed s).trans (hL n).shape.2.2.2.2.1.2.2.1, fun n => ?_, fun n r hr e => ?_, ?_⟩
  · exact (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf _ (hv n).1)).comp_continuousOn
      ((hL n).shape.2.2.2.2.2.1.mono (walk_closed s))
  · obtain ⟨U, e2, -⟩ := up_of_path (hv n).1 (hP.wholes n) (hP.gens n) (hP.starts n)
    refine hP.miss n ?_
    rw [← e2, (N59_2Fin.map_facts' (N19_2.isCompact_trace _) subset_rfl U.cont).2.2]
    refine ⟨(geometricBanks K w (v n) g s).run r, rim_trace (pre_of_ordered (hL n).ord) (N57_2Fin.rim_of (s := s) ⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩), ?_⟩
    have h3 := congrArg exchange e
    rw [N59_2Fin.exchange_of_ne (neg_ne_zero.2 (inv_ne_zero (N59_2Fin.ne_zero_of_H hu))), (N62_7Fin.dual_seed hu).2] at h3
    rw [← h3]; exact (N3_2.exchange_exchange _).symm
  · filter_upwards [hm] with n hn
    obtain ⟨-, -, -, -, -, p, hp, q, hq, -, -, h1, h2, -, h3, -⟩ := hn s
    exact ⟨p, hp, q, hq, tr hp h1, tr hq h2, h3⟩

/-- The arm starts in the half-plane, so does its lift. -/
theorem start_of {Z A : Curve} (hu : u ∈ H) (hZ : ∀ t ∈ Ioc (0 : ℝ) 1, Z.run t ∈ closure half ∧ Z.run t ≠ pt 0) (hc : ContinuousOn (coverOut u) Z.trace)
    (he : Z.map (coverOut u) = A) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hA : (A.part 0 p).trace ⊆ half) : Z.interiorStart := by
  have hF : ContinuousOn (coverOut u ∘ Z.run) (Icc 0 1) := hc.comp (N17_2Window.continuous_run _).continuousOn fun t ht => ⟨t, ht, rfl⟩
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF
  have h1 := Metric.continuousOn_iff.1 hφ.toClk.cont 0 ⟨le_rfl, zero_le_one⟩ p hp.1
  obtain ⟨δ, hδ, h2⟩ := h1
  refine ⟨min (δ / 2) (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans ((min_le_right _ _).trans (by norm_num))⟩
  have h3 := h2 t ht1 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  rw [hφ.toClk.zero, Real.dist_eq, sub_zero, abs_of_nonneg (hφ.maps ht1).1] at h3
  have h4 : A.run (φ t) = coverOut u (Z.run t) := by rw [← he]; exact hφ.run t ht1
  obtain ⟨m1, m2⟩ := hZ t ⟨ht.1, ht1.2⟩
  refine (cover_half hu m1 m2).1 ?_
  rw [← h4]
  refine hA ?_
  rw [N15_1.trace_part A le_rfl hp.1.le hp.2.le]; exact ⟨_, ⟨(hφ.maps ht1).1, h3.le⟩, rfl⟩

/-- **The limit band.** -/
theorem geoStep : GeoStep := by
  intro K w u v g A hu hv hl hL hP hW ⟨ε, hε, hm⟩
  have hS := fun s => side_of hu hv hl hL hP hε hm s
  choose Z z1 z2 z3 z4 z5 z6 z7 z8 using fun s => (hS s).lift_side
  obtain ⟨U, eU, hshape⟩ := up_of_path hu hP.whole hP.gen hP.start
  have hU' := fun n => up_of_path (hv n).1 (hP.wholes n) (hP.gens n) (hP.starts n)
  have h : Seq u v Z (fullLift K w u g) (fun n => geometricBanks K w (v n) g) (fun n => fullLift K w (v n) g) :=
    { hu := hu, hv := fun n => (hv n).1, lim := hl, simple := z1, start := z2, finish := z3, up := U, ups := fun n => (hU' n).1,
      bd := fun n => ⟨(hL n).ord, (hL n).shape.2.2.2.2.1.2.2.1, (hL n).shape.2.2.2.2.1.2.2.2, (hU' n).1.start, (hU' n).1.finish⟩,
      split := fun n => by rw [eU, (hU' n).2.1]; exact hP.split n
      near := z7, far := z8 }
  have hF := h.fof hW
  obtain ⟨n₀, hn₀⟩ := hm.exists
  have hocc := h.occ hF (fun n => (hL n).shape.2.2.2.2) fun s => by
    obtain ⟨-, -, -, -, -, p, hp, q, hq, h1, -⟩ := hn₀ s
    exact start_of hu (z4 s) (z5 s) (z6 s) hp h1
  exact ⟨Z, z6, hshape Z hocc, hF.band, fun C hC s => N57_2Fin.back_across hF.band hC s, fun s => h.bank_lim s, h.path_lim hF, fun C hC => h.link hF hC⟩

end IGBlueprint.Lib.N49_5Fin
