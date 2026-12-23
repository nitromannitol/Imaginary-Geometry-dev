import IGBlueprint.Lib.N72_4FinFstTyp

/-!
# Node 72.4, part 5 of `Merge`

`fstAStep`: at the first contact of a gate pair the second line is, until the contact, the chord of the pocket of the first line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts HB_le hb_mono)
open IGBlueprint.Lib.N65_1Fin (MarkSet exists_markSet)
open QuantumZipper (Hbar)

/-- **Part 5 of `Merge`.** -/
theorem fstAStep : FstAStep := by
  intro k hk U' hU'
  have hχ : 0 < chi k := InteractingSLE.Sec4.chiC_pos hk.1 hk.2
  have hlam : 0 < lam k := N9_5Fin.lam_pos hk.1
  obtain ⟨S, hS⟩ := exists_markSet hk
  have hSf : Full k S := ⟨hS.car.1, hS.car.2.2⟩
  obtain ⟨U, hU, hUU', hUM⟩ : ∃ U, Full k U ∧ U ⊆ U' ∧ MarkSet k U :=
    ⟨U' ∩ S, hU'.inter hSf, inter_subset_left, ⟨⟨hU'.1.inter hS.car.1, fun p hp => hS.car.2.1 p hp.2, (hU'.inter hSf).2⟩, fun p hp => hS.good p hp.2,
      fun p hp q hq => hS.same p hp.2 q hq.2⟩⟩
  obtain ⟨T', hT', hseen⟩ := exists_typ5 hk hU
  refine ⟨T', hT', fun g G x r f A t φ α u v ρ τ hg hh hG M hR _ _ hmin ε hε => ?_⟩
  have hfh : lam k - g.height k = fh k (g.height k / lam k - 2) := by unfold fh; field_simp; ring
  rw [hfh] at hR
  have hxy : g.x ≠ g.y := ((N27_4Fin.side_cases hk hg).2 rfl).1.ne
  have hp := M.con
  have hr := M.pos
  obtain ⟨O, Γ, Δ, σ₁, σ₂, hO, s₁, hs, t₁, ht, R, R', o1, -, hD⟩ := hseen g G hg hh hG u v hp.1 hp.2.1
  have hu : u ∈ Ioo 0 s₁ := ⟨hp.1.1, hs⟩
  have hv : v ∈ Ioo 0 t₁ := ⟨hp.2.1.1, ht⟩
  have hvI := Ioo_subset_Icc_self hv
  obtain ⟨hmeet, hfirst⟩ := first_all R R' hxy hp hs ht hmin hD.first
  have hz2 : (0:ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, R'.pos₁.le⟩
  have h0 : 0 < σ₂ v := by rw [← R'.zero]; exact R'.mono hz2 hvI hv.1
  obtain ⟨T, W, αW, e, κ, hW, hT, hmem, hin, hrim, κ1, κ2, κ3, κ4, κ5⟩ := exists_strand hUM R R' hD h0 ⟨_, hmeet⟩
    (fun s hs => R'.upΓ hs.1 (hs.2.trans (R'.mono.monotoneOn hvI ⟨R'.pos₁.le, le_rfl⟩ hvI.2))) (fun s hs ⟨s', h⟩ => (hfirst s' s h).not_gt hs)
  have hF : boundaryValue (coordField hWin W αW (chi k) (shift (G + T) (g.β * chi k))) (Iio (-1)) (fh k (g.height k / lam k - 2)) := by
    have h5 := (hUM.good _ hmem).2 .left (Iio (-1)) (g.height k / lam k - 2) ⟨isOpen_Iio, isConnected_Iio, fun x hx => by
      have : x < -1 := hx
      show 0 < (-1:ℝ) * x
      linarith, fun x hx => by
      have : x < -1 := hx
      rw [one1_left, ite_eq_left (by rw [abs_of_neg (by linarith)]; linarith)]⟩
    have e : Side.left.sign * lam k * (1 + (g.height k / lam k - 2)) = fh k (g.height k / lam k - 2) := by unfold fh; simp [Side.sign]
    rwa [e] at h5
  -- the size of the half disc
  obtain ⟨δ₁, hδ₁, d1, d2⟩ := off_first M R hu
  obtain ⟨e', he, e1⟩ := small_height hR (lt_min hε hr) (min_le_right _ _)
  have hxb : (x : ℂ) ∈ hbc x r := real_hbc.2 (by rw [sub_self, abs_zero]; exact hr)
  obtain ⟨δ₂, hδ₂, d3⟩ := Metric.mem_nhdsWithin_iff.1 (M.cont _ hxb (hO.mem_nhds (by rw [M.at_]; exact o1 u ⟨hu.1, le_rfl⟩)))
  set δ := min (min δ₁ e') δ₂ with hδd
  have hδ : 0 < δ := lt_min (lt_min hδ₁.1 he.1) hδ₂
  have i1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have i2 : δ ≤ e' := (min_le_left _ _).trans (min_le_right _ _)
  have i3 : δ ≤ δ₂ := min_le_right _ _
  have i4 : δ ≤ r := i1.trans hδ₁.2
  have i5 : δ ≤ ε := i2.trans (he.2.trans (min_le_left _ _))
  have i6 : e' ≤ r := he.2.trans (min_le_right _ _)
  have hV : points (hb x δ) ⊆ points (hb x r) := hb_pts_mono i4
  have hrg : ∀ y ∈ Ioo (x-δ) (x+δ), φ y ∈ range Γ := fun y hy => d1 y (Ioo_subset_Ioo (by linarith) (by linarith) hy)
  -- the wall
  obtain ⟨η, hη, w1, w2, w3, w4⟩ := wall_near M hδ (d := min v (t₁ - v)) (lt_min hv.1 (sub_pos.2 hv.2))
  have hmaps : ∀ q ∈ Icc (t-η) (t+η), τ q ∈ Ioo 0 t₁ := fun q hq => by
    have h1 := abs_lt.1 (w4 q hq).1
    constructor
    · linarith [h1.1, min_le_left v (t₁ - v)]
    · linarith [h1.2, min_le_right v (t₁ - v)]
  have hsI : Ioc (t-η) t ⊆ Icc (t-η) (t+η) := fun q hq => ⟨hq.1.le, by linarith [hq.2]⟩
  have htI : t ∈ Icc (t-η) (t+η) := ⟨by linarith, by linarith⟩
  have hlI : t-η ∈ Icc (t-η) (t+η) := ⟨le_rfl, by linarith⟩
  have hτt : τ t = v := M.time.2.2
  have hst : ∀ q ∈ Ioc (t-η) t, σ₂ (τ q) ∈ Ioc 0 (σ₂ v) := fun q hq => by
    have h1 := hmaps q (hsI hq)
    refine ⟨by rw [← R'.zero]; exact R'.mono hz2 (Ioo_subset_Icc_self h1) h1.1, R'.mono.monotoneOn (Ioo_subset_Icc_self h1) hvI ?_⟩
    rw [← hτt]; exact w3.monotoneOn (hsI hq) htI hq.2
  have hlt : ∀ q ∈ Ioo (t-η) t, σ₂ (τ q) < σ₂ v := fun q hq => by
    refine R'.mono (Ioo_subset_Icc_self (hmaps q (hsI ⟨hq.1, hq.2.le⟩))) hvI ?_
    rw [← hτt]; exact w3 (hsI ⟨hq.1, hq.2.le⟩) htI hq.2
  have hwall : ∀ q ∈ Ioc (t-η) t, ∃ z ∈ hbc x δ, A.run q = pt z ∧ φ z = Δ (σ₂ (τ q)) := fun q hq => by
    obtain ⟨-, z, hz, h5, h6⟩ := w4 q (hsI hq)
    exact ⟨z, hz, h5, by rw [h6, R'.pos _ (Ioo_subset_Icc_self (hmaps q (hsI hq)))]⟩
  have hopen : ∀ q ∈ Ioo (t-η) t, ∃ z ∈ points (hb x δ), A.run q = pt z ∧ φ z = Δ (σ₂ (τ q)) := fun q hq => by
    obtain ⟨z, hz, h5, h6⟩ := hwall q ⟨hq.1, hq.2.le⟩
    rcases hbc_cases hz with h | ⟨y, hy, rfl⟩
    · exact ⟨z, h, h5, h6⟩
    · obtain ⟨s', h7⟩ := hrg y hy
      exact absurd (hlt q hq) (hfirst _ _ (h7.trans h6)).not_gt
  -- the half disc goes into the pocket
  have hφH : ∀ z ∈ hbc x δ, φ z ∈ H := fun z hz => M.maps (hb_hbc_mono i4 hz)
  have hcov : φ '' points (hb x δ) ⊆ W '' H := by
    have hcon : IsPreconnected (points (hb x δ)) := by
      have h5 : points (hb x δ) = QuantumZipper.H ∩ ball (x : ℂ) δ := by
        ext z; rw [mem_hb, mem_inter_iff, mem_ball, dist_eq_norm]; exact Iff.rfl
      rw [h5]; exact ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
    refine hin _ (hcon.image φ (M.cont.mono (hb_sub.trans (hb_hbc_mono i4)))) ?_ ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hφH z (hb_sub hz)
    · rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact d2 z (hb_pts_mono i1 hz)
    · have hq : t - η/2 ∈ Ioo (t-η) t := ⟨by linarith, by linarith⟩
      obtain ⟨z, hz, -, h6⟩ := hopen _ hq
      obtain ⟨ζ, -, -, h7, h8⟩ := κ5 _ (hst _ ⟨hq.1, hq.2.le⟩)
      exact ⟨φ z, ⟨z, hz, rfl⟩, ζ, h8 (hlt _ hq), h7.trans h6.symm⟩
  have hre : ∀ y ∈ Ioo (x-δ) (x+δ), ∃ ξ : ℝ, ξ < -1 ∧ W ξ = φ y := fun y hy => by
    have hyb : (y : ℂ) ∈ hbc x δ := real_hbc.2 (abs_Ioo.2 hy)
    refine hrim _ (hφH _ hyb) (closure_mono hcov ?_) (hrg y hy)
    refine ((M.cont _ (hb_hbc_mono i4 hyb)).mono (hb_sub.trans (hb_hbc_mono i4))).mem_closure_image ?_
    -- a real point is a limit of points of the half disc
    have h5 : Tendsto (fun s : ℝ => (y : ℂ) + (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
      have : Continuous fun s : ℝ => (y : ℂ) + (s : ℂ) * Complex.I := by fun_prop
      have h6 := this.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h6
      exact h6.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h5 ?_
    have h7 : ball (x : ℂ) δ ∈ 𝓝 (y : ℂ) := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; exact hyb.2)
    filter_upwards [h5.eventually h7, self_mem_nhdsWithin] with s h8 h9
    exact mem_hb.2 ⟨by show (0:ℝ) < _; simpa using h9, by rw [← dist_eq_norm]; exact h8⟩
  have hcrd := crd_emb hχ hδ i2 i6 M.cont M.inj M.diff M.maps M.lift M.field hW hT (O := O)
    (fun z hz => d3 ⟨by rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans_le i3, hb_sub (hV hz)⟩) (fun z hz => hcov ⟨z, hz, rfl⟩) hre hF e1
  have hIcc : ∀ q ∈ Ioc (t-η) t, σ₂ (τ q) ∈ Icc 0 (σ₂ v) := fun q hq => ⟨(hst q hq).1.le, (hst q hq).2⟩
  have hvv : σ₂ v ∈ Icc 0 (σ₂ v) := ⟨h0.le, le_rfl⟩
  have h00 : (0:ℝ≥0) ∈ Icc 0 (σ₂ v) := ⟨le_rfl, h0.le⟩
  refine ⟨t-η, 1, fun q hq => ?_, hb x δ, Ioo (x-δ) (x+δ), e, _, _, _, fun q => κ (σ₂ (τ q)), hV, fun z hz => ?_, Ioo_subset_Ioo (by linarith) (by linarith),
    ⟨by linarith, by linarith⟩, ⟨Or.inr rfl, hUU' hmem, hcrd, fun y hy => ?_, (w1 hlI).1.le, by linarith, M.time.1.2, ?_, fun q hq q' hq' h => ?_, fun q hq => ?_⟩⟩
  · obtain ⟨z, hz, h5, -⟩ := hopen q hq
    rw [h5]; exact ⟨z, (mem_hb.1 hz).1, rfl⟩
  · rw [mem_ball, dist_eq_norm]; exact (mem_hb.1 hz).2.trans_le i5
  · obtain ⟨ξ, h5, h6⟩ := hre y hy
    rw [pm_of hW (show (ξ:ℂ) ∈ Hbar from (Complex.ofReal_im ξ).ge) h6]; exact h5
  · exact κ1.comp (R'.cont.comp (w2.mono hsI) fun q hq => Ioo_subset_Icc_self (hmaps q (hsI hq))) hIcc
  · exact κ2 (hIcc q hq) (hIcc q' hq') (R'.mono (Ioo_subset_Icc_self (hmaps q (hsI hq))) (Ioo_subset_Icc_self (hmaps q' (hsI hq'))) (w3 (hsI hq) (hsI hq') h))
  · obtain ⟨z, hz, h5, h6⟩ := hwall q hq
    obtain ⟨ζ, hζ, h7, h8, -⟩ := κ5 _ (hst q hq)
    refine ⟨⟨by rw [← κ3]; exact κ2 h00 (hIcc q hq) (hst q hq).1, (κ2.monotoneOn (hIcc q hq) hvv (hIcc q hq).2).trans_lt κ4⟩, z, ?_, h5, ?_⟩
    · rcases hbc_cases hz with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, hy, h⟩
    · rw [pm_of hW hζ (h8.trans h6.symm)]; exact h7

end IGBlueprint.Lib.N72_4Fin.Mg
