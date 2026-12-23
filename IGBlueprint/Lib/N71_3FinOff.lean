import IGBlueprint.Lib.N71_3FinAsm

/-!
# Node 71.3: `OffStep`

A disk of the band which closes before an early contact is a cell between `a` and `c` on one sheet. The boundary of each other disk stays away from the target, so
the disk does too. The sheets of `a`, of `c` and of the region between them do not meet the region between `c` and the next sheet of `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N71_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (Grm Pr Fi Om trn ctr over_mm Lc Ecn Before)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below deck_zero_comp)

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {ζ : ℂ}

section Sheets
variable (H : Pr a c) (hζ : ζ ∈ c.gapRegion (trn 1 a))
include H hζ

theorem off_c (n : ℤ) (x : ℝ) : ζ ≠ deck n (c.pos x) := fun e => by
  have g1 : deck n (c.pos x) ∈ upSet c.pos := by rw [← e]; exact hζ.1
  have g2 : deck n (c.pos x) ∈ downSet (deck 1 ∘ a.pos) := by rw [← e]; exact hζ.2
  rcases le_or_gt n 0 with h | h
  · have h1 := (H.cc h).down (N29_2.properLine_deck H.lc n) x
    rw [deck_zero_comp] at h1
    exact h1 g1
  · have h1 := ((N40_4Fin.below_shift H.la H.lc H.h1 1).trans (H.cc (show 1 ≤ n by omega))).up (N29_2.properLine_deck H.lc n) x
    exact h1 g2

theorem off_a (n : ℤ) (x : ℝ) : ζ ≠ deck n (a.pos x) := fun e => by
  have g1 : deck n (a.pos x) ∈ upSet c.pos := by rw [← e]; exact hζ.1
  have g2 : deck n (a.pos x) ∈ downSet (deck 1 ∘ a.pos) := by rw [← e]; exact hζ.2
  rcases le_or_gt n 0 with h | h
  · have h0 := H.aa h
    rw [deck_zero_comp] at h0
    exact (h0.trans H.h1).down (N29_2.properLine_deck H.la n) x g1
  · exact (H.aa (show 1 ≤ n by omega)).up (N29_2.properLine_deck H.la n) x g2

theorem off_gap (n : ℤ) {w : ℂ} (hw : w ∈ a.gapRegion c) : ζ ≠ deck n w := fun e => by
  have h1 : deck n w ∈ upSet (deck n ∘ a.pos) := N54_2Fin.up_deck H.la n hw.1
  have h2 : deck n w ∈ downSet (deck n ∘ c.pos) := N54_2Fin.down_deck H.lc n hw.2
  rcases le_or_gt n 0 with h | h
  · have h0 := H.cc h
    rw [deck_zero_comp] at h0
    exact disjoint_left.1 H.lc.sides'.2.2.1 (e ▸ hζ.1 : deck n w ∈ upSet c.pos) (h0.1 h2)
  · exact disjoint_left.1 (N29_2.properLine_deck H.la 1).sides'.2.2.1 ((H.aa (show 1 ≤ n by omega)).2 h1) (e ▸ hζ.2 : deck n w ∈ downSet (deck 1 ∘ a.pos))

end Sheets

theorem out_zero {y : Sph} (hu : u ∈ H) (h : coverOut u y = pt (ctr u)) : y = pt 0 := by
  by_contra h0
  rw [← N69_4Fin.cov_ctr hu] at h
  have h1 := N66_1Fin.out_inj hu h
  rw [N57_2Fin.cov_zero] at h1
  unfold coverDisk at h1
  rw [ite_eq_right h0] at h1
  have h2 := OnePoint.coe_injective h1
  have h3 : cis (2*u.arg) ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
  exact mul_ne_zero h3 (Complex.exp_ne_zero _) h2

/-- **`OffStep`.** -/
theorem offStep : OffStep := by
  intro u Z X a c b T T' κ G hX
  have hu := G.hu
  have W := G.wk
  have H := G.pr
  obtain ⟨x, τ, hx, -⟩ := G.early hX 0
  have τI : ∀ s, τ s ∈ Icc (0:ℝ) 1 := fun s => G.II (hx.mem s)
  have r0 : ∀ s, (Z s).run 0 = pt 0 := fun s => ((G.occ.1.1.1 s).2.1).trans hX
  have hrim : ∀ s, (Z s).trace ⊆ Z.closed := fun s z hz => N66_1Fin.rim_closed Z (by cases s; exacts [Or.inl hz, Or.inr hz])
  have hoc : ContinuousOn (coverOut u) Z.closed := (N66_1Fin.out_cont hu).comp_continuousOn G.occ.2.1
  -- the late parts of the banks stay away from the target
  have hfar : ∀ s, ∃ ρ > 0, ∀ t ∈ Icc (τ s) 1, coverOut u ((Z s).run t) ∉ pt '' ball (ctr u) ρ := fun s => by
    have hk : IsClosed ((fun t => coverOut u ((Z s).run t)) '' Icc (τ s) 1) := by
      refine (isCompact_Icc.image_of_continuousOn (hoc.comp (N60_4Fin.run_cont (Z s)).continuousOn fun t ht => hrim s ?_)).isClosed
      exact N47_2Fin.run_mem _ ⟨(τI s).1.trans ht.1, ht.2⟩
    have hn : pt (ctr u) ∉ (fun t => coverOut u ((Z s).run t)) '' Icc (τ s) 1 := by
      rintro ⟨t, ht, e⟩
      have h1 := W.simple s ⟨(τI s).1.trans ht.1, ht.2⟩ N47_2Fin.mem0 ((out_zero hu e).trans (r0 s).symm)
      linarith [ht.1, (hx.mem s).1]
    have h2 : pt ⁻¹' ((fun t => coverOut u ((Z s).run t)) '' Icc (τ s) 1)ᶜ ∈ 𝓝 (ctr u) :=
      OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (hk.isOpen_compl.mem_nhds hn)
    obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhds_iff.1 h2
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    rintro ⟨w, hw, e⟩
    exact h3 hw ⟨t, ht, e.symm⟩
  choose ρ hρ hfar using hfar
  set δ := min (ρ .left) (ρ .right) with hδ
  have δ0 : 0 < δ := lt_min (hρ _) (hρ _)
  have δs : ∀ s, δ ≤ ρ s := fun s => by cases s; exacts [min_le_left _ _, min_le_right _ _]
  have hfar' : ∀ s, ∀ t ∈ Icc (τ s) 1, coverOut u ((Z s).run t) ∉ pt '' ball (ctr u) δ := fun s t ht h =>
    hfar s t ht (image_mono (ball_subset_ball (δs s)) h)
  refine ⟨min b (Real.log δ), fun ζ hζ hre y hy e => ?_⟩
  have hO : ζ ∈ Om u := G.om ζ (hre.trans_le (min_le_left _ _))
  have hball : pt (ctr u + Complex.exp ζ) ∈ pt '' ball (ctr u) δ := by
    refine ⟨_, ?_, rfl⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.lt_log_iff_exp_lt δ0).1 (hre.trans_le (min_le_right _ _))
  have e1 : coverOut u y = pt (ctr u + Complex.exp ζ) := (congrArg (toOut u) e).trans (over_mm hu hO)
  have key : ∀ w : ℂ, coverOut u y = pt (ctr u + Complex.exp w) → ∃ n : ℤ, ζ = deck n w := fun w h =>
    N29_5Fin.exp_eq_deck (add_left_cancel (OnePoint.coe_injective (e1.symm.trans h)))
  rcases hy with hy | hy
  · -- a disk of the band
    simp only [BankPair.occupied, mem_iUnion] at hy
    obtain ⟨C, hC, hyC⟩ := hy
    obtain ⟨f, hf⟩ := hC.2.2.2
    by_cases hB : Before Z C x
    · obtain ⟨l, r, E, -⟩ := G.erl hx hB
      obtain ⟨j, hj, hd⟩ := G.lens E hf
      rw [(N38_1Fin.frontier_strip hf.1).2.2] at hyC
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hyC
      obtain ⟨-, -, -, h1⟩ := G.chr hC hf hz
      obtain ⟨n, hn⟩ := key _ h1
      exact off_gap H hζ n (N69_1Fin.dom_gap hj (by rw [hd]; exact ⟨z, hz, rfl⟩)) hn
    · -- the edges are late
      choose l hl r hr hlr e2 e3 e4 using fun s => N47_2Fin.edge_times (W.simple s) hC
      have hlate : ∀ s, τ s ≤ l s := fun s => by
        by_contra hn
        have hn := not_le.1 hn
        rcases le_or_gt (r s) (τ s) with h | h
        · refine hB ⟨hC, W.side hC.1 hx.con (s := s) ?_⟩
          rw [← e3 s, ← hx.run s]
          exact (N47_2Fin.prec_iff (W.simple s) (hr s) (τI s)).2 h
        · exact N47_2Fin.edge_free W.simple W.order hC (s := s) (by rw [e4]; exact ⟨τ s, ⟨hn, h⟩, rfl⟩) (by rw [hx.run]; exact hx.con)
      set d : RoundCell := ⟨f, fun _ _ => 0, ⟨0, ∅⟩⟩ with hd
      have hp : pt '' N66_1Fin.cel d u = coverOut u '' C.U := N66_1Fin.cel_pt (d := d) hu G.occ hC hf
      have ho : IsOpen (coverOut u '' C.U) := by
        rw [← hp]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (N66_1Fin.cel_open (d := d) hu G.occ hC hf)
      have hcon : IsPreconnected (pt '' ball (ctr u) δ) :=
        ((convex_ball (ctr u) δ).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
      have hsub := N14_1.subset_of_frontier hcon ho (fun q hq hq' => ?_) ⟨_, hball, ⟨y, hyC, e1⟩⟩
      · obtain ⟨y', hy', e5⟩ := hsub ⟨ctr u, mem_ball_self δ0, rfl⟩
        have h1 := out_zero hu e5
        have h2 := G.occ.1.2.2.2 C hC hy'
        rw [h1] at h2
        obtain ⟨w, hw, ew⟩ := h2
        rw [OnePoint.coe_injective ew] at hw
        exact lt_irrefl (0:ℝ) hw
      · have h1 : IsClosed (coverOut u '' closure C.U) := (isClosed_closure.isCompact.image_of_continuousOn (G.outc hC)).isClosed
        obtain ⟨v, hv, rfl⟩ := closure_minimal (image_mono subset_closure) h1 hq'.1
        have hvU : v ∉ C.U := fun h => hq'.2 (by rw [ho.interior_eq]; exact ⟨v, h, rfl⟩)
        have hfr : v ∈ frontier C.U := ⟨hv, fun h => hvU (interior_subset h)⟩
        obtain ⟨s, t, ht, rfl⟩ : ∃ s, ∃ t ∈ Icc (l s) (r s), v = (Z s).run t := by
          rcases N47_2Fin.front_cases hC hfr with rfl | rfl | ⟨s, h⟩
          · exact ⟨.left, _, ⟨le_rfl, (hlr _).le⟩, (e2 _).symm⟩
          · exact ⟨.left, _, ⟨(hlr _).le, le_rfl⟩, (e3 _).symm⟩
          · rw [e4 s] at h
            obtain ⟨t, ht, rfl⟩ := h
            exact ⟨s, t, Ioo_subset_Icc_self ht, rfl⟩
        exact hfar' s t ⟨(hlate s).trans ht.1, ht.2.trans (hr s).2⟩ hq
  · -- a bank
    obtain ⟨s, t, ht, rfl⟩ := N57_2Fin.of_rim hy
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, r0, N69_4Fin.cov_ctr hu] at e1
      exact Complex.exp_ne_zero ζ (by simpa using OnePoint.coe_injective e1)
    rcases lt_or_ge t (τ s) with h1 | h1
    · obtain ⟨n, hn⟩ := key _ (G.out ⟨h0, h1.trans ((hx.mem s).2.trans_le G.TT)⟩)
      cases s
      · refine off_c H hζ n (κ .left t) (hn.trans ?_)
        show deck n (deck 0 _) = _
        rw [N69_1Fin.dk0]
      · exact off_a H hζ n _ hn
    · exact hfar' s t ⟨h1, ht.2⟩ (e1 ▸ hball)

end IGBlueprint.Lib.N71_3Fin
