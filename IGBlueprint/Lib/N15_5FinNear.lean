import IGBlueprint.Lib.N15_5FinDisk
import IGBlueprint.S15Shore

/-!
# Node 15.5: from infinitely many contacts to a visit near a rational root

**`exists_follow`**: let a good chord `y` visit infinitely many points of a compact set `E` of positive
reals. Two visits at close times give a rational point `x` between them, a small rational radius `r`
and a margin `n` such that every curve from `x` that joins `y` at the first contact, or does not meet
it, visits `E` in `[x + 1/(n+1), x + r - 1/(n+1)]` before it leaves the closed disk of radius `r`
about `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N5_3Fin
open IGBlueprint.Lib.N4_5D (Tsph)

local notation "I" => unitInterval

theorem realPt_inj {a b : ℝ} (h : realPt a = realPt b) : a = b :=
  Complex.ofReal_injective (OnePoint.coe_injective h)

theorem continuous_realPt' : Continuous realPt :=
  OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- Small disks in the bounded coordinate give small disks about a real point. -/
theorem small_tsph (v : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0, ∀ w ∈ closure half,
    dist (Tsph w) (Tsph (realPt v)) < ρ → w ∈ pt '' Metric.ball (v : ℂ) δ := by
  have hO : IsOpen (pt '' Metric.ball (v : ℂ) δ) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hc : Continuous fun z : ℂ => N4_5E.Θ (pt z) :=
    N4_5E.Θ.continuous.comp OnePoint.continuous_coe
  have hv : N4_5E.Θ (pt (Tsph (realPt v))) ∈ pt '' Metric.ball (v : ℂ) δ := by
    rw [N4_5H.ΘT (N9_8.realPt_mem_closure_half v)]
    exact ⟨v, Metric.mem_ball_self hδ, rfl⟩
  obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 (hO.preimage hc) _ hv
  refine ⟨ρ, hρ, fun w hw hd => ?_⟩
  have := h (Metric.mem_ball.2 hd)
  rwa [mem_preimage, N4_5H.ΘT hw] at this

variable {y : Curve} {E : Set ℝ}

/-- Two visits of `E` at close times. -/
theorem exists_pair (hE : IsCompact E)
    (hinf : {x : ℝ | x ∈ E ∧ realPt x ∈ y.trace}.Infinite) :
    ∃ t₀ ∈ I, ∃ v₀ ∈ E, y.run t₀ = realPt v₀ ∧ ∀ ε > 0, ∃ t ∈ I, t ≠ t₀ ∧ |t - t₀| < ε ∧
      ∃ v ∈ E, y.run t = realPt v := by
  have hT : {t : ℝ | t ∈ I ∧ y.run t ∈ realPt '' E}.Infinite := by
    intro hf
    refine hinf ((hf.image fun t => (value (y.run t)).re).subset ?_)
    rintro x ⟨hx, t, ht, hte⟩
    refine ⟨t, ⟨ht, x, hx, hte.symm⟩, ?_⟩
    show (value (y.run t)).re = x
    rw [hte]
    rfl
  obtain ⟨t₀, ht₀, hacc⟩ := hT.exists_accPt_of_subset_isCompact isCompact_Icc fun t ht => ht.1
  have hclosed : IsClosed {t : ℝ | t ∈ I ∧ y.run t ∈ realPt '' E} :=
    (continuousOn_run y).preimage_isClosed_of_isClosed isClosed_Icc
      (hE.image continuous_realPt').isClosed
  obtain ⟨-, v₀, hv₀, hv₀e⟩ := hclosed.closure_eq ▸ hacc.clusterPt.mem_closure
  refine ⟨t₀, ht₀, v₀, hv₀, hv₀e.symm, fun ε hε => ?_⟩
  obtain ⟨t, ⟨h1, h2, v, hv, hve⟩, h3⟩ := accPt_iff_nhds.1 hacc _ (Metric.ball_mem_nhds t₀ hε)
  exact ⟨t, h2, h3, by simpa [Real.dist_eq] using h1, v, hv, hve.symm⟩

theorem exists_follow (hy : Good y) (hE : IsCompact E) (hE0 : ∀ x ∈ E, 0 < x)
    (hinf : {x : ℝ | x ∈ E ∧ realPt x ∈ y.trace}.Infinite) :
    ∃ (x r : ℚ) (n : ℕ), 0 < (r : ℝ) ∧ 6 * (r : ℝ) ≤ x ∧ (realPt x ∉ y.trace →
      ∀ B : Curve, B.Simple → B.run 0 = realPt x → B.run 1 = pole → B.trace ⊆ closure half →
        NoMeeting y B ∨ FirstJoin y B →
        hitsWithin (E ∩ Icc ((x : ℝ) + 1 / ((n : ℝ) + 1)) ((x : ℝ) + r - 1 / ((n : ℝ) + 1)))
          (Metric.closedBall ((x : ℝ) : ℂ) r) B) := by
  obtain ⟨t₀, ht₀, v₀, hv₀, hv₀e, hclose⟩ := exists_pair hE hinf
  have hv0 := hE0 v₀ hv₀
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show (0 : ℝ) < v₀ / 8 by linarith)
  obtain ⟨ρ, hρ, hsmall⟩ := small_tsph v₀ (show (0 : ℝ) < r / 4 by linarith)
  -- the real points and the times near the limit
  have hcT : Continuous fun v : ℝ => Tsph (realPt v) :=
    continuous_iff_continuousAt.2 fun v =>
      (N4_5D.continuousAt_Tsph (N9_8.realPt_mem_closure_half v)).comp
        continuous_realPt'.continuousAt
  obtain ⟨ζ, hζ, hζb⟩ := Metric.continuousAt_iff.1 (hcT.continuousAt (x := v₀)) ρ hρ
  have hrunT : ContinuousWithinAt (fun t => Tsph (y.run t)) I t₀ :=
    (N4_5D.continuousAt_Tsph (hy.2.2.2 ⟨t₀, ht₀, rfl⟩)).comp_continuousWithinAt
      (continuousOn_run y t₀ ht₀)
  obtain ⟨η₁, hη₁, h1⟩ := Metric.continuousWithinAt_iff.1 hrunT ρ hρ
  have hnb : pt '' Metric.ball (v₀ : ℂ) ζ ∈ 𝓝 (y.run t₀) := by
    rw [hv₀e]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨v₀, Metric.mem_ball_self hζ, rfl⟩
  obtain ⟨η₂, hη₂, h2⟩ := Metric.mem_nhdsWithin_iff.1 (continuousOn_run y t₀ ht₀ hnb)
  obtain ⟨t, htI, hne, hlt, v, hv, hve⟩ := hclose (min η₁ η₂) (lt_min hη₁ hη₂)
  have hvζ : |v - v₀| < ζ := by
    obtain ⟨z, hz, hze⟩ := h2 ⟨by
      rw [Metric.mem_ball, Real.dist_eq]; exact hlt.trans_le (min_le_right _ _), htI⟩
    have e : z = (v : ℂ) := OnePoint.coe_injective (hze.trans hve)
    rw [e, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz
    exact hz
  -- the general step for ordered times
  have key : ∀ t₁ t₂ v₁ v₂ : ℝ, t₁ ∈ I → t₂ ∈ I → t₁ < t₂ → y.run t₁ = realPt v₁ →
      y.run t₂ = realPt v₂ → v₁ ∈ E → v₂ ∈ E → |t₁ - t₀| < η₁ → |t₂ - t₀| < η₁ →
      |v₁ - v₀| < ζ → |v₂ - v₀| < ζ →
      ∃ (x r : ℚ) (n : ℕ), 0 < (r : ℝ) ∧ 6 * (r : ℝ) ≤ x ∧ (realPt x ∉ y.trace →
      ∀ B : Curve, B.Simple → B.run 0 = realPt x → B.run 1 = pole → B.trace ⊆ closure half →
        NoMeeting y B ∨ FirstJoin y B →
        hitsWithin (E ∩ Icc ((x : ℝ) + 1 / ((n : ℝ) + 1)) ((x : ℝ) + r - 1 / ((n : ℝ) + 1)))
          (Metric.closedBall ((x : ℝ) : ℂ) r) B) := by
    intro t₁ t₂ v₁ v₂ k1 k2 k12 e1 e2 hv1 hv2 c1 c2 d1 d2
    have p1 := hE0 v₁ hv1
    have p2 := hE0 v₂ hv2
    have hshore : ∀ u : ℝ, 0 < u → realPt u ∈ shore .right := fun u hu =>
      subset_closure ⟨u, by show 0 < (1 : ℝ) * u; linarith, rfl⟩
    have hord := contact_order (σ := .right) hy
      (show t₁ ∈ contacts .right y from ⟨k1, by rw [mem_preimage, e1]; exact hshore _ p1⟩)
      (show t₂ ∈ contacts .right y from ⟨k2, by rw [mem_preimage, e2]; exact hshore _ p2⟩) k12
    simp only [Function.comp_apply, e1, e2] at hord
    have hv12 := (height_lt_iff p1.le p2.le).1 hord
    obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hv12
    have hseg : ∀ u ∈ Icc v₁ v₂, dist (Tsph (realPt u)) (Tsph (realPt v₀)) < ρ := fun u hu => by
      refine hζb ?_
      rw [Real.dist_eq, abs_lt]
      have a1 := abs_lt.1 d1
      have a2 := abs_lt.1 d2
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hball : ∀ u ∈ Icc v₁ v₂, |u - v₀| < r / 4 := fun u hu => by
      obtain ⟨z, hz, hze⟩ := hsmall _ (N9_8.realPt_mem_closure_half u) (hseg u hu)
      have e : z = (u : ℂ) := OnePoint.coe_injective hze
      rw [e, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz
      exact hz
    have b1 := abs_lt.1 (hball x ⟨hx1.le, hx2.le⟩)
    have b2 := abs_lt.1 (hball v₂ ⟨hv12.le, le_rfl⟩)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hx2) (show (0 : ℝ) < r / 4 by linarith))
    have n1 := hn.trans_le (min_le_left _ _)
    have n2 := hn.trans_le (min_le_right _ _)
    refine ⟨x, r, n, hr0, by linarith, fun hxy B hB hB0 hB1 hBt hJ => ?_⟩
    obtain ⟨t, ht, hte, htb⟩ := follow_disk hy k1 k2 e1 e2 p1 hx1 hx2 hxy (B := B)
      (z := Tsph (realPt v₀)) (ρ := ρ) (fun s hs => h1 ⟨k1.1.trans hs.1, hs.2.trans k2.2⟩ (by
        rw [Real.dist_eq, abs_lt]
        have a1 := abs_lt.1 c1
        have a2 := abs_lt.1 c2
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩ : dist s t₀ < η₁) |>.trans_eq' (by
          rw [hv₀e])) hseg (fun h => by
        obtain ⟨z, -, hz⟩ := hsmall _ N4_5.pole_mem_closure_half h
        exact OnePoint.coe_ne_infty z hz) hB hB0 hB1 hBt hJ
    refine ⟨t, ht, ⟨v₂, ⟨hv2, by linarith, by linarith⟩, hte.symm⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, hz, hze⟩ := hsmall _ (hBt ⟨u, ⟨hu.1, hu.2.trans ht.2⟩, rfl⟩) (htb u hu)
    refine ⟨z, ?_, hze⟩
    rw [Metric.mem_ball] at hz
    rw [Metric.mem_closedBall]
    refine (dist_triangle z (v₀ : ℂ) _).trans ?_
    rw [dist_eq_norm (v₀ : ℂ), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
    linarith [abs_lt.2 b1]
  have z0 : |t₀ - t₀| < η₁ := by rw [sub_self, abs_zero]; exact hη₁
  have z1 : |v₀ - v₀| < ζ := by rw [sub_self, abs_zero]; exact hζ
  have hlt1 := hlt.trans_le (min_le_left _ _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key t t₀ v v₀ htI ht₀ h hve hv₀e hv hv₀ hlt1 z0 hvζ z1
  · exact key t₀ t v₀ v ht₀ htI h hv₀e hve hv₀ hv z0 hlt1 z1 hvζ

end IGBlueprint.Lib.N15_5Fin
