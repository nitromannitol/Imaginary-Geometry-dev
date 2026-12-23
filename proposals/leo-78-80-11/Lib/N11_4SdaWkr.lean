import IGBlueprint.Lib.N11_4SdaWkd
import IGBlueprint.Lib.N11_4RrdRoot

/-! # Node 11.4, the arrival of a walk: the room lemma for the chords `OKW`

`roomW`: `N11_4RrdRoot.roomStmt` for the chords which may have a mark between the levels `15L` and `20L`. The proofs are those of the library, with the geometry
of `bare x`; the word enters by its readings only. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex ComplexConjugate

namespace IGBlueprint.Lib.N11_4Sda

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rot IGBlueprint.R11w.Rom IGBlueprint.Lib.N11_4Fix IGBlueprint.Lib.N11_4FrW
open IGBlueprint.Lib.N11_3Fin (I0 I1)
open IGBlueprint.Lib.N11_4F (turn_zero arrShift arrCut arrBase isComp_arrCut isClosed_arrBase arrChord_localAt_launch)

variable {J : Junction} {κ : Shape} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {x : ArrChord}

/-- `N11_4Rot.tip_read`, its proof: where a boundary value is not bad, the reading is zero. -/
theorem tip_readW (hs : R11w.Rom.Site J κ) (ok : OKW J κ x r N₀ B₀) (hlong : LongFlanks J κ x)
    {ε : ℝ} (hε : 0 < ε) (hb : ∀ p ∈ closure half, ‖mob I ((x.zoomed J κ).f (pt 0)) - mob I p‖ ≤ ε → ¬ Bad J κ p) (s : Side) (y : ℝ)
    (hy : 0 ≤ y) (h : ‖mob I ((x.zoomed J κ).f (pt 0)) - mob I ((x.zoomed J κ).f (realPt (s.sign * y)))‖ ≤ ε) :
    (x.zoomed J κ).w.cum s y = 0 := by
  have hL := hs.ok.pos
  have hline : ∀ y : ℝ, realPt y ∈ closure half := N2_9.realPt_mem_closure_half
  have key : ∀ y : ℝ, 0 < y → ‖mob I ((x.zoomed J κ).f (pt 0)) - mob I ((x.zoomed J κ).f (realPt (s.sign * y)))‖ ≤ ε →
      (x.zoomed J κ).w.cum s y = 0 := by
    intro y hy h
    have h1 := hb _ (f_closure ok.good (hline _)) h
    have h2 : (x.zoomed J κ).f (realPt (s.sign * y)) ∈ J.e.near (-(20 * J.L)) := by
      by_contra h3
      exact h1 (Or.inr (Or.inl fun h4 => h3 (near_sub J.e (by linarith) h4)))
    have hray : s.sign * y ∈ s.ray := by
      show 0 < s.sign * (s.sign * y)
      cases s <;> simpa [Side.sign] using hy
    have h3 := (ok.readings s _ hray h2).2 fun h4 => by
      obtain ⟨t, h4⟩ := mem_iUnion.1 h4
      exact h1 (flank_bad (x := bare x) hs ok.bare hlong t ⟨_, h4, rfl⟩)
    have h4 : |s.sign * y| = y := by cases s <;> simp [Side.sign, abs_of_pos hy]
    rw [h4] at h3
    exact h3
  rcases hy.eq_or_lt with rfl | hy
  swap
  · exact key y hy h
  have h1 : ContinuousWithinAt (fun y : ℝ => mob I ((x.zoomed J κ).f (realPt (s.sign * y)))) (Ioi 0) 0 := by
    have hc : ContinuousOn (fun p => mob I ((x.zoomed J κ).f p)) (closure half) :=
      dsc_cont.comp ok.good.2.1.2 fun p hp => f_closure ok.good hp
    have h2 : Continuous fun y : ℝ => realPt (s.sign * y) := by
      show Continuous fun y : ℝ => pt ((s.sign * y : ℝ) : ℂ)
      exact OnePoint.continuous_coe.comp (by fun_prop)
    exact (hc.comp_continuous h2 fun y => hline _).continuousWithinAt
  have h2 : (fun y : ℝ => mob I ((x.zoomed J κ).f (realPt (s.sign * y)))) 0 = mob I ((x.zoomed J κ).f (pt 0)) := by
    show mob I ((x.zoomed J κ).f (pt ((s.sign * 0 : ℝ) : ℂ))) = _
    rw [mul_zero, Complex.ofReal_zero]
  have h3 := Metric.tendsto_nhdsWithin_nhds.1 h1 ε hε
  obtain ⟨δ, hδ, h3⟩ := h3
  have h4 : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨y, h5, h6⟩ := (h4.and (N10_7.eventually_cum_right (x.zoomed J κ).w s 0)).exists
  rw [← h6]
  refine key y h5.1 ?_
  have h7 := h3 (x := y) h5.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos h5.1]; exact h5.2)
  rw [h2, dist_eq_norm, norm_sub_rev] at h7
  exact h7.le

/-- `N11_4Rot.trackStep`, its proof, with the geometry of `bare x`. -/
theorem trackW (hs : R11w.Rom.Site J κ) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ c₀ ℓ ε' ε : ℝ, 0 < ℓ ∧ 0 < ε ∧ ℓ ≤ ε' ∧ 2 * ε' ≤ ε ∧ ε' ≤ 1 / 2 ∧ ℓ < c₀ / 2 ∧ ε' < c₀ / 2 ∧
      ∀ x : ArrChord, OKW J κ x r N₀ B₀ → R11w.Rom.LongFlanks J κ x →
        ∃ (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ), R11w.Rom.Track c₀ ℓ ε' ε (J.box κ).X.broad (x.zoomed J κ) lam u₀ al := by
  have hv := (site_box hs).1.valid
  obtain ⟨c₀, ε, m, hc₀, hε, hm, H⟩ := pre_all hs
  set ε' := min (min (ε / 2) (m / 2)) (min (1 / 2) (c₀ / 4)) with hε'
  have hε'0 : 0 < ε' := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by norm_num) (by positivity))
  have a1 : ε' ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have a4 : ε' ≤ m / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have a2 : ε' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : ε' ≤ c₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ, hmod⟩ := N74_1Mod.arc_modulus' (K_compact hv.2.2.2.2.2.2.1) (fun A hA => (hv.2.2.2.2.2.2.2.1 A hA).1)
    (show (0:ℝ) < ε' / 72 by positivity)
  obtain ⟨ℓ1, hℓ1, L1⟩ := ez_unif hρ
  set ℓ := min (ε' / 2) (ℓ1 / 2) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (by positivity) (by positivity)
  have b1 : ℓ ≤ ε' / 2 := min_le_left _ _
  have b2 : ℓ ≤ ℓ1 / 2 := min_le_right _ _
  set ε₂ := min ε m with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε hm
  have c1 : 2 * ε' ≤ ε₂ := le_min (by linarith) (by linarith)
  refine ⟨c₀, ℓ, ε', ε₂, hℓ0, hε₂0, by linarith, c1, a2, by linarith, by linarith, fun x okw hlong => ?_⟩
  have ok := okw.bare
  obtain ⟨lam, u₀, al, P⟩ := H 0 N₀ B₀ (bare x) ok hlong
  have hpole : pole ∈ closure half := by
    have := Ez_mem (ζ := I) I_im_pos.le (x := 1) (by simp)
    rwa [Ez_one] at this
  refine ⟨lam, u₀, al, ⟨okw.good, (site_tube hs).1, P.path, P.inj, P.start, tip_inj (x := bare x) ok, P.inside, fun u hu => ?_, P.time, P.base,
    fun u hu => ?_, P.first, P.last, P.mono, fun i hi u hu z hz h => P.patches i hi u hu z hz (h.trans (min_le_left _ _)),
    fun s y hy h => ?_⟩⟩
  · exact joined_near (x := bare x) hs ok hlong (hmod _ ok.crossing) L1 hℓ0 b1 b2 (by linarith)
      (P.bad u (Ioo_subset_Icc_self hu)) (P.inside u ⟨hu.1, hu.2.le⟩)
  · rw [norm_sub_rev]
    exact (min_le_right _ _).trans_lt (P.bad u hu _ (f_closure ok.good hpole) (goal_bad (x := bare x) ok))
  · rw [P.start] at h
    refine tip_readW hs okw hlong hε₂0 (fun p hp hpq hb => ?_) s y hy h
    have h1 := P.bad 0 ⟨le_rfl, zero_le_one⟩ p hp hb
    rw [P.start, norm_sub_rev] at h1
    exact not_lt.2 (hpq.trans (min_le_right _ _)) h1

/-- The central arcs of a box go through the levels in order. -/
theorem hst (κ : Shape) (hs : R11w.Rom.Site J κ) : ∀ y ∈ (J.box κ).K, Staged J.e J.L y := by
  cases κ with
  | free => exact (hs.shape rfl).elim
  | redraw => exact fun y hy => ((hs.ok.central.midCompact J.i).2 y hy).2.2.2.2.1
  | walk s => exact fun y hy => ((hs.ok.central.edgeCompact J.h s hs.allows).2 y hy).2.2.2.1

/-! ### The room -/

/-- **The room lemma for these chords**: the proof of `room_of_steps`, with the geometry of `bare x`. -/
theorem roomW (hL : 64 ≤ J.L) (hs : R11w.Rom.Site J κ) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ δ > 0, ∀ x : ArrChord, OKW J κ x r N₀ B₀ → LongFlanks J κ x → (J.box κ).X.broad.room (x.zoomed J κ) r δ := by
  obtain ⟨c₀, ℓ, ε', ε, a1, a2, a3, a4, a5, a6, a7, htrack⟩ := trackW hs r N₀ B₀
  obtain ⟨Hi, Lo, b1, b2, b3, hread⟩ := R11w.Rrd.readStep J κ hL hs 0 N₀ B₀
  obtain ⟨t1, t2, t3, t4⟩ := site_tube hs
  obtain ⟨η, K, hη, hK, hlane⟩ := lane_of_track a1 a2 a3 a4 a5 a6 a7
  obtain ⟨δ, hδ, hroom⟩ := chart_room hL t2 t4 b1 b2 b3 hη hK
  refine ⟨δ, hδ, fun x hx hlong => ?_⟩
  obtain ⟨lam, u₀, al, hT⟩ := htrack x hx hlong
  obtain ⟨y, z, hR⟩ := hread (bare x) hx.bare hlong
  obtain ⟨γ, al', hl⟩ := hlane _ _ lam u₀ al hT
  have hR' : Reads J.e J.L (lev κ) Hi Lo (x.zoomed J κ) r y z :=
    ⟨hR.pos, hR.below, hR.above, hR.low, hR.high, fun s v hv => ?_⟩
  swap
  · have hv0 : 0 < v := (hR.pos s).1.trans hv
    have hf := hR.above s v hv
    have hray : s.sign * v ∈ s.ray := by
      show 0 < s.sign * (s.sign * v)
      cases s <;> simpa [Side.sign] using hv0
    have ha : |s.sign * v| = v := by cases s <;> simp [Side.sign, abs_of_pos hv0]
    have hlv : 8 ≤ lev κ := by cases κ <;> norm_num [lev]
    have h := (hx.readings s _ hray (N10_9Fin.near_mono (by nlinarith) hf)).1 fun h5 =>
      R11w.Rrd.path_far (x := bare x) (by linarith) hx.bare (hst κ hs) _ (mem_image_of_mem _ h5) (N10_9Fin.near_mono (by nlinarith) hf)
    rwa [ha] at h
  refine hroom (x.zoomed J κ) r γ al' y z hx.good hl hR' (t3 ?_) ?_
  · have e : (J.box κ).X.broad.n - 2 + 1 = (J.box κ).X.broad.n - 1 := by omega
    refine hl.patch _ (by omega) 1 ⟨?_, ?_⟩ _ (hl.up 1 ⟨one_pos, le_rfl⟩).le ?_
    · have := hl.mono ((J.box κ).X.broad.n - 2) (by omega)
      rwa [e, hl.last] at this
    · rw [e, hl.last]
    · rw [sub_self, norm_zero]; positivity
  · have h3 : (x.zoomed J κ).f pole = J.e.turn (pt 0) := hx.goal
    rw [h3]
    show low _ (J.e.turn (J.e.turn (pt 0)))
    have : J.e.turn (J.e.turn (pt 0)) = pt 0 := by
      cases J.e
      · rfl
      · exact N3_2.exchange_exchange _
    rw [this]; exact Or.inl rfl

end IGBlueprint.Lib.N11_4Sda
