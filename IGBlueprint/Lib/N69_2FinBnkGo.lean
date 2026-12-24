import IGBlueprint.Lib.N69_2FinBnkRgt
import IGBlueprint.Lib.N69_2FinGapInt
import IGBlueprint.Lib.N69_2FinResF

/-!
# Node 69.2, `BankStep`: the step at interior points, and the start of the right bank

`right_read`: the reading of the right walk of the first copy on the right bank is `-2`. `go_right`: at a point of the right bank the right bank and the right walk of the first copy go on
along the stem. **`goIn`**: `GoStep` at the interior points. **`startRight`**: `StartStep` for the right bank and the first copy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_3Fin (toO)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead ev Track clean clean_valid)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N67_1Fin (Pic)
open IGBlueprint.Lib.N47_2Fin (side_valid side_sub permits_mono)

variable {K : ℝ} {w : Word} {u : ℂ} {a : Arrival} {i : ℕ} {Ψ : SphereMap} {S Z : Curve} {l t v y : ℝ} {s : Side} {z : ℕ → ℂ} {g : HField}
  {E : Set (Word × (Stage × HField))} {C : Set Sample}

/-- **The reading of the right walk of the first copy on the right bank** is `-2`. -/
theorem right_read (hk : flowing a.k) (hθ : a.θ = Side.right.θ) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (h : fin a 0 y)
    (hσ : imR a 0 y ∈ Ioo a.seam (a.port .right)) (ht : turnN a 0 y = turnV a 0) : (stp a 0).reading a.k Side.right.θ .right y = -2 := by
  have hl : 0 < lam a.k := N62_7Fin.lam_pos hk
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hv : (stp a 0).value y = a.slitData.value (imR a 0 y) - turnN a 0 y * period a.k - a.θ * chi a.k := stp_val (gap_ne hz.mid) h
  have hin : a.slitData.value (imR a 0 y) = arriveHeight a.k a.index (if imR a 0 y < a.seam then .left else .right) :=
    ite_eq_right (not_or.2 ⟨not_lt.2 (hm.1.trans hσ.1).le, not_lt.2 hσ.2.le⟩)
  have htv : (turnV a 0 : ℝ) = a.index := by unfold turnV; split_ifs <;> simp
  unfold Steps.reading
  rw [hv, ht, hθ, hin, htv, ite_eq_right (not_lt.2 hσ.1.le), show arriveHeight a.k a.index .right = -lam a.k + a.index * period a.k from rfl,
    show Side.right.sign = (1:ℝ) from rfl]
  field_simp; ring

/-- The points of the right bank next to a point of it. -/
theorem right_near (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hf : FarAt a 0 y) (hy : 0 < y) : imR a 0 y ∈ Ioo a.seam (a.port .right) ∧ turnN a 0 y = turnV a 0 ∧
    ∃ δ > 0, ∀ x ∈ Icc y (y + δ), fin a 0 x ∧ imR a 0 x ∈ Icc a.seam (a.port .right) := by
  obtain ⟨σ, h2, h3, -, h5, δ, hδ, h6, -⟩ := far_loc hz (Nat.zero_le _) hf
  obtain rfl : σ = .right := N59_1Fin.side_unique h2 (by show 0 < (1:ℝ) * y; linarith)
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  rw [uIoo_of_lt hm.2] at h3
  refine ⟨h3, h5, δ / 2, by linarith, fun x hx => ?_⟩
  obtain ⟨h7, h8⟩ := h6 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [uIoo_of_lt hm.2] at h8
  exact ⟨h7, Ioo_subset_Icc_self h8⟩

/-- **On the right bank the walk follows the stem.** -/
theorem LowGood.go_right (h : LowGood E K w z a g) (hS : StemGood u a S l) (hU : Unfold u a S l Ψ) (hZ : Z.Simple) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0:ℝ) 1)
    (hZS : Z.part 0 t₀ = S) (hT : Track C (dual K) Side.right.θ (clean (stp a 0)) (shift (ofV a 0) (Side.right.θ * chi (dual K))) 0 (Curve.const (realPt 0)) (wlkV K a 0 .right))
    {κ : ℝ → ℝ} (p : Pic (outF a 0 Ψ) (wlkV K a 0 .right) κ) (hs : StrictMonoOn κ (Icc 0 1)) (ht : t ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hy : (wlkV K a 0 .right).run v = realPt y) (hy0 : 0 < y) (hh : toO a 0 (realPt y) ∈ half) (hr : Z.run t = (mtV K a 0 Ψ .right).run (κ v)) :
    Ahead Z (mtV K a 0 Ψ .right) t (κ v) := by
  have hi : 0 ≤ a.index.natAbs := Nat.zero_le _
  have hvI := Ioo_subset_Icc_self hv
  have hF := h.far hi hy0.ne' ⟨v, hvI, hy⟩ hh
  obtain ⟨h1, h2, δ, hδ, h3⟩ := right_near h.slit hF hy0
  have hb := h.eb ▸ N47_2Fin.outerSteps_valid K w
  have h4 := right_read (h.ek ▸ N47_2Fin.dual_flowing h.narrow.1) h.eθ h.slit hF.fin h1 h2
  obtain ⟨h5, h6⟩ := far_clean h.slit hb hi hF
  have h7 : (clean (stp a 0)).reading (dual K) Side.right.θ .right y = -2 := by
    rw [← h4, h.ek]; unfold Steps.reading; rw [h6]
  have hσ : 0 < Side.right.sign * (y - 0) := by show 0 < (1:ℝ) * (y - 0); linarith
  have hbv := clean_valid (stp_valid (i := 0) h.slit hb (gap_ne h.slit.mid))
  rcases hT.go v hv y hy .right hσ with ⟨-, y', h8, h9⟩ | ⟨h8, -⟩
  swap
  · have := near_iff hbv h5 h8; rw [h7] at this; exact absurd this (lt_irrefl _)
  have h8 : 0 < (1:ℝ) * (y' - y) := h8
  set x := min y' (y + δ) with hx
  have hyx : y < x := lt_min (by linarith) (by linarith)
  obtain ⟨q, hq, h10⟩ := h9 x (by show 0 < (1:ℝ) * _; linarith) (by show 0 ≤ (1:ℝ) * _; linarith [min_le_left y' (y + δ)])
  obtain ⟨t₁, t₂, k0, k1, k2, k3, k4⟩ := right_ahead hS hU ht₀ hZS p hv.1.le hq hy0.le hyx (fun x' hx' => h3 x' ⟨hx'.1, hx'.2.trans (min_le_right _ _)⟩) h10
  obtain rfl : t₁ = t := hZ ⟨k0, k1.le.trans k2⟩ ⟨ht.1.le, ht.2.le⟩ (k3.trans hr.symm)
  have hqI : q ∈ Icc (0:ℝ) 1 := ⟨hv.1.le.trans hq.1.le, hq.2⟩
  exact ⟨t₂, ⟨k1, k2⟩, κ q, ⟨hs hvI hqI hq.1, p.one ▸ p.mono hqI ⟨zero_le_one, le_rfl⟩ hq.2⟩, k4⟩

/-- The paths of the walks of the copies. -/
theorem low_path (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, (low K w u g).regularHit → ∀ i ≤ (low K w u g).index.natAbs, ∀ s : Side,
    N42_1Fin.Path (dual K) (stp (low K w u g) i) [ev s] (ofV (low K w u g) i) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hk := N47_2Fin.dual_flowing hK.1
  have key : ∀ (i : ℕ) (s : Side), ∀ᵐ g ∂w.field K, g ∈ Reg K w u →
      N42_1Fin.Path (dual K) (stp (low K w u g) (cpyN (low K w u g) i)) [ev s] (ofV (low K w u g) (cpyN (low K w u g) i)) := fun i s => by
    obtain ⟨h1, h2, κ, h⟩ := low_rdm (w := w) hK hu i
    refine (ae_restrict_iff'₀ h1).1 ?_
    exact h.path hk (side_valid s) (h2.mono fun g h =>
      permits_mono (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)) (side_sub s))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with g h hr i hi s
  have h1 := h i s hr
  rwa [show cpyN (low K w u g) i = i from min_eq_left hi] at h1

/-- What is used about one bank `Z`, the lift. -/
structure BankCtx (K : ℝ) (w : Word) (u : ℂ) (g : HField) (z : ℕ → ℂ) (s : Side) (S Z : Curve) (φ : ℝ → ℝ) : Prop where
  simple : Z.Simple
  start : Z.start = pt 0
  finish : Z.finish = pole
  sub : Z.trace ⊆ closure half
  pic : Pic (coverOut u) Z φ
  strict : StrictMonoOn φ (Icc 0 1)
  ride : ∀ t ∈ Ioo (0:ℝ) 1, Z.run t ∈ half → N65_4Fin.Rides K w z s g (Z.map (coverOut u)) (φ t)
  stem : s = .right → ∃ t₀ ∈ Ioo (0:ℝ) 1, Z.part 0 t₀ = S

theorem bank_ctx (I : N68_1Fin.Inps) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hz : denseList hWin z) : ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g → ∀ s,
    geometricBanks K w u g s = N65_4Fin.joined (fusedAt K w g u) s ∧ ∃ φ, BankCtx K w u g z s (stm K w u g) (geometricBanks K w u g s) φ := by
  filter_upwards [I.inp.banks_ae hK hw hu, I.inp.fact_ae hK hw hu, N65_4Fin.rooted_ae I.inp K w u hK hw hu, I.ride K w u hK hw hu z hz] with g g1 g2 g3 g4 hgen s
  have hgl : N65_3Fin.glue (fusedAt K w g u) := g2.1.glue
  obtain ⟨b1, b2, b3, b4, b5⟩ := N65_4Fin.joined_bank (d := fusedAt K w g u) hu hgl g3 s
  have hcO := N65_4Fin.out_joined (d := fusedAt K w g u) hu hgl g3 s
  have hZ : geometricBanks K w u g s = N65_4Fin.joined (fusedAt K w g u) s := congrFun g1.2 s
  obtain ⟨φ, p, sp⟩ := N67_1Fin.cover_pic hu b1 (N67_1Fin.ne_of_start b1 b2) hcO
  refine ⟨hZ, φ, ?_⟩
  rw [hZ]
  refine ⟨b1, b2, b3, b4, p, sp, fun t ht hh => ?_, fun hs => ?_⟩
  · refine g4 s (φ t) (p.inner sp ht) ?_
    show ((N65_4Fin.joined (fusedAt K w g u) s).map (coverOut u)).run (φ t) ∈ half
    rw [p.run t ⟨ht.1.le, ht.2.le⟩]; exact N67_1Fin.cover_half hu hh
  · subst hs
    unfold lowerFirstGenuine at hgen
    change ((geometricBanks K w u g .right).through (frontier half \ {pt 0})).finish ≠ pole at hgen
    rw [hZ] at hgen
    obtain ⟨t₀, ht₀, l, -, -, h1, -⟩ := first_lift hu b1 b2 b3 b4 p sp hgen
    exact ⟨t₀, ht₀, by rw [← h1, ← hZ]⟩

/-- **`GoStep` at the interior points.** -/
def GoIn : Prop := Every fun K _ _ a _ Ψ Z i s => ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
  Meet (Z s) (mtV K a i Ψ s) t v → (Z s).run t ∈ half → Ahead (Z s) (mtV K a i Ψ s) t v

theorem goIn (I : N68_1Fin.Inps) : GoIn := by
  intro K w u hK hw hu
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  obtain ⟨E, -, hE⟩ := low_good (w := w) hK hw hu hz
  obtain ⟨C, hC, -⟩ := N62_8Fin.exists_read_carrier (N47_2Fin.dual_flowing hK.1).1
  filter_upwards [hE, bank_ctx I hK hw hu hz, low_track hK hw hu hC] with g g1 g2 g3 hgen l Ψ hS hU i hi s t ht v hv hm hh
  have G := g1 _ _ hS
  obtain ⟨-, φ, B⟩ := g2 hgen s
  have hti := G.tri i hi
  obtain ⟨κ, p, hs⟩ := mt_clock (Ψ := Ψ) hS hU hti s
  obtain ⟨m1, -, -, -, -, -⟩ := mt_facts (Ψ := Ψ) hS hU hti s
  obtain ⟨v', hv', rfl⟩ : v ∈ κ '' Icc 0 1 := by
    have := intermediate_value_Icc zero_le_one p.cts
    rw [p.zero, p.one] at this; exact this ⟨hv.1.le, hv.2.le⟩
  have hv'' : v' ∈ Ioo (0:ℝ) 1 := ⟨hv'.1.lt_of_ne fun e => hv.1.ne' (e ▸ p.zero), hv'.2.lt_of_ne fun e => hv.2.ne (e ▸ p.one)⟩
  have hrun : (geometricBanks K w u g s).run t = (mtV K (low K w u g) i Ψ s).run (κ v') := by obtain ⟨a, -, b, -, e⟩ := hm; exact (N59_1Fin.arc_run e).2
  by_cases hex : ∃ y : ℝ, (wlkV K (low K w u g) i s).run v' = realPt y ∧ i = 0 ∧ s = .right ∧ 0 < y
  · obtain ⟨y, hy, rfl, rfl, hy0⟩ := hex
    obtain ⟨t₀, ht₀, hZS⟩ := B.stem rfl
    refine G.go_right hS hU B.simple ht₀ hZS (g3 hS.hit 0 (Nat.zero_le _) .right) p hs ht hv'' hy hy0 ?_ hrun
    have h1 := mt_out (i := 0) hS hU (N7_3Fin.realPt_mem y)
    rw [← h1, ← hy, ← p.run v' hv']
    exact N67_1Fin.cover_half hu (hrun ▸ hh)
  · push Not at hex
    exact inner_gen hu G.ray B.simple m1 ht hv hh hm (bank_rid B.pic B.strict ht hh (B.ride t ht hh))
      (G.mt_rides hS hU hu hi p hs hv'' (hrun ▸ hh) fun y hy ⟨h1, h2, h3⟩ => absurd h3 (not_lt.2 (hex y hy h1 h2)))

/-- **The start of the right bank in the first copy.** -/
theorem startRight (I : N68_1Fin.Inps) : Every fun K _ _ a _ Ψ Z i s => i = 0 → s = .right → StartAt K a i Ψ Z s := by
  intro K w u hK hw hu
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  obtain ⟨E, -, hE⟩ := low_good (w := w) hK hw hu hz
  filter_upwards [hE, bank_ctx I hK hw hu hz, low_path hK hw hu] with g g1 g2 g3 hgen l Ψ hS hU i hi s hi0 hs0
  subst hi0; subst hs0
  have G := g1 _ _ hS
  set a := low K w u g with ha
  obtain ⟨-, φ, B⟩ := g2 hgen .right
  obtain ⟨t₀, ht₀, hZS⟩ := B.stem rfl
  have hti := G.tri 0 hi
  have hz' := hS.slit
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz'.mid
  have hg : gapV a 0 ≠ 0 := gap_ne hz'.mid
  obtain ⟨κ, p, hs⟩ := mt_clock (Ψ := Ψ) hS hU hti .right
  have hk : flowing (dual K) := N47_2Fin.dual_flowing hK.1
  have hsrc : srcV a 0 = a.seam := ite_eq_left rfl
  -- the points just after the seam are on the right bank
  have h0 : fin a 0 0 := by
    by_cases h : 0 = a.index.natAbs
    · exact Or.inl h
    · exact Or.inr fun e => hg (by linarith)
  have hc := im_cont (a := a) (i := 0) (y := 0) (h0.imp id fun h h' => h (by linarith))
  have he0 : imR a 0 0 = a.seam := (imR_zero).trans hsrc
  have hev : ∀ᶠ y in 𝓝 (0:ℝ), |y| < |gapV a 0| ∧ imR a 0 y < a.port .right :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hg)).and (hc.eventually_lt continuousAt_const (by rw [he0]; exact hm.2))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 hev
  have h2 : ∀ y, 0 ≤ y → y < δ → fin a 0 y ∧ imR a 0 y ∈ Icc a.seam (a.port .right) ∧ (0 < y → a.seam < imR a 0 y) := fun y hy hyδ => by
    obtain ⟨h3, h4⟩ := h1 (y := y) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hy]; exact hyδ)
    have hf : fin a 0 y := by
      by_cases h : 0 = a.index.natAbs
      · exact Or.inl h
      · exact Or.inr fun e => by rw [e, abs_neg] at h3; exact lt_irrefl _ h3
    have h5 : 0 < y → a.seam < imR a 0 y := fun h => hsrc ▸ imR_sign h3 h
    refine ⟨hf, ⟨?_, h4.le⟩, h5⟩
    rcases hy.eq_or_lt with h | h
    · rw [← h, he0]
    · exact (h5 h).le
  have hnear : N59_1Fin.Near (stp a 0) (dual K) Side.right.θ .right 0 fun v => v ≤ -2 := by
    unfold N59_1Fin.Near
    have h3 : ∀ᶠ y in 𝓝[{x : ℝ | 0 < Side.right.sign * (x - 0)}] (0:ℝ), dist y 0 < δ := mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)
    filter_upwards [h3, self_mem_nhdsWithin] with y h4 h5
    have h5 : 0 < (1:ℝ) * (y - 0) := h5
    have h6 : 0 < y := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos h6] at h4
    obtain ⟨k1, k2, k3⟩ := h2 y h6.le h4
    have hF : FarAt a 0 y := ⟨k1, ⟨hm.1.trans (k3 h6), (h1 (y := y) (by rw [Real.dist_eq, sub_zero, abs_of_pos h6]; exact h4)).2⟩, fun h => absurd h (lt_irrefl _), (k3 h6).ne'⟩
    obtain ⟨e1, e2, -⟩ := right_near hz' hF h6
    exact (right_read hk G.eθ hz' k1 e1 e2).le
  obtain ⟨q, hq, x₀, hx₀, h3⟩ := ray_begin hk (stp_valid (i := 0) hz' (N47_2Fin.outerSteps_valid K w) hg) (g3 hS.hit 0 hi .right) hnear
  have hx₀ : 0 < (1:ℝ) * x₀ := hx₀
  -- shorten the piece
  set x := min x₀ (δ / 2) with hx
  have hx0 : 0 < x := lt_min (by linarith) (by linarith)
  obtain ⟨r, r', k1, k2, k3, k4, -, k5⟩ := line_piece (p := 0) (q := x₀) (v := 0) (v' := x) le_rfl hx0 (min_le_left _ _)
  rw [k5 rfl] at k2 k4
  have h4 : (wlkV K a 0 .right).part 0 (q * r') = linePiece 0 x := by
    rw [← k4, ← h3, N64_6Fin.part_prefix _ ⟨hq.1.le, hq.2⟩ ⟨le_rfl, zero_le_one⟩ ⟨k2.le, k3⟩, mul_zero]; rfl
  have hqr : q * r' ∈ Ioc (0:ℝ) 1 := ⟨mul_pos hq.1 k2, by nlinarith [hq.1, hq.2]⟩
  obtain ⟨T, T', e1, e2, e3, e4, e5⟩ := right_ahead hS hU ht₀ hZS p le_rfl hqr le_rfl hx0 (fun y hy => by
    obtain ⟨j1, j2, -⟩ := h2 y hy.1 (hy.2.trans_lt ((min_le_right _ _).trans_lt (by linarith))); exact ⟨j1, j2⟩) h4
  obtain ⟨m1, m2, -⟩ := mt_facts (Ψ := Ψ) hS hU hti .right
  rw [p.zero] at e4 e5
  have hκ : κ (q * r') ∈ Ioc (0:ℝ) 1 := ⟨p.zero ▸ hs ⟨le_rfl, zero_le_one⟩ ⟨hqr.1.le, hqr.2⟩ hqr.1, p.one ▸ p.mono ⟨hqr.1.le, hqr.2⟩ ⟨zero_le_one, le_rfl⟩ hqr.2⟩
  refine ⟨T, ⟨e1, e2.trans_le e3⟩, e4.trans m2, (geometricBanks K w u g .right).part T T', ?_, part_pre _ e2.le e3 (e2.trans_le e3), κ (q * r'), ⟨hκ.1.le, hκ.2⟩, e5.symm⟩
  refine ⟨_, N7_3Fin.start_mem _, _, N7_3Fin.finish_mem _, fun e => ?_⟩
  rw [N31_6.start_part, N31_6.finish_part] at e
  exact e2.ne (B.simple ⟨e1, e2.le.trans e3⟩ ⟨e1.trans e2.le, e3⟩ e)

end IGBlueprint.Lib.N69_2Fin
