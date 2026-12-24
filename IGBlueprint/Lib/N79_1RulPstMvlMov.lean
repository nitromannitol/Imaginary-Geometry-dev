import IGBlueprint.Lib.N79_1RulPstMvlStr

/-!
# `MoveLevel`: other centres, and uniqueness of the boundary value

`shore_move`, `fit_move`: the same chart around another real point. `seen_turn`: the boundary value of a field fixes the turn, so there is at most one
whole number.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1RulPstMvl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1RulPstVal
open IGBlueprint.Lib.N79_1Rul.Rai (look Fit real_mem)
open IGBlueprint.Lib.N79_1RulMet (corr_cont)
open IGBlueprint.Lib.N79_1Pos (corr)
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)
open IGBlueprint.Lib.N46_3Fin.RdX (Tr tr_odd)
open IGBlueprint.Lib.N26_2 (isOpen_halfDisk halfDisk_mono chartBound)

variable {p : PairParameters} {I : AnnularCut} {s : Bool} {A : Curve} {h : Fld I.window} {e : Side} {r r' x : ℝ} {f : ℂ → ℂ}
  {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {S S' : Set ℂ}

theorem move_half (hx : |x| + r' ≤ r) : MapsTo (fun w : ℂ => w + (x : ℂ)) (halfDisk r') (halfDisk r) := fun w hw => by
  refine ⟨?_, mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)⟩
  · show 0 < (w + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw.1
  · rw [Complex.norm_real, Real.norm_eq_abs]; linarith [mem_ball_zero_iff.1 hw.2]

theorem move_cl (hx : |x| + r' ≤ r) : MapsTo (fun w : ℂ => w + (x : ℂ)) (closure (halfDisk r')) (closure (halfDisk r)) :=
  (move_half hx).closure (by fun_prop)

theorem move_real (hx : |x| + r' ≤ r) {y : ℝ} (hy : y ∈ Icc (-r') r') : y + x ∈ Icc (-r) r :=
  ⟨by linarith [neg_abs_le x, hy.1], by linarith [le_abs_self x, hy.2]⟩

/-- The chart around another real point, or in a smaller half disc. -/
theorem shore_move (b : Shore A S e 1 r f) (h0 : 0 < r') (hx : |x| + r' ≤ r) (hm : MapsTo (fun w => f (w + (x : ℂ))) (halfDisk r') S') :
    Shore A S' e 1 r' fun w => f (w + (x : ℂ)) := by
  obtain ⟨-, h2, h3, h4, -, h6, h7⟩ := b
  have ha : Continuous fun w : ℂ => w + (x : ℂ) := by fun_prop
  have hc : ∀ y : ℝ, (y : ℂ) + (x : ℂ) = ((y + x : ℝ) : ℂ) := fun y => by push_cast; ring
  refine ⟨h0, h2.comp ha.continuousOn (move_cl hx), fun z hz w hw hzw => add_right_cancel (h3 (move_cl hx hz) (move_cl hx hw) hzw),
    h4.comp (by fun_prop) (move_half hx), hm, fun y hy => ?_, fun y hy z hz hyz s hs t ht e1 e2 => ?_⟩
  · simp only [hc]; exact h6 _ (move_real hx hy)
  · simp only [hc] at e1 e2
    exact h7 _ (move_real hx hy) _ (move_real hx hz) (by linarith) s hs t ht e1 e2

theorem fit_move (F : Fit I A e r f T a) (hx : |x| + r' ≤ r) :
    Fit I A e r' (fun w => f (w + (x : ℂ))) (fun z w => T (z + (x : ℂ)) (w + (x : ℂ))) fun z => a (z + (x : ℂ)) := by
  have hc : ∀ y : ℝ, (y : ℂ) + (x : ℂ) = ((y + x : ℝ) : ℂ) := fun y => by push_cast; ring
  refine ⟨⟨?_, fun z hz w hw hzw => ⟨?_, ?_⟩⟩, fun z hz => ?_, fun y hy z hz s hs t ht e1 e2 hst => ?_⟩
  · refine F.1.1.comp (f := fun z : ℂ × ℂ => (z.1 + (x : ℂ), z.2 + (x : ℂ))) (by fun_prop) fun z hz => ?_
    exact ⟨move_cl hx hz.1, move_cl hx hz.2.1, fun h => hz.2.2 (add_right_cancel h)⟩
  · have h1 := (F.1.2 _ (move_cl hx hz) _ (move_cl hx hw) fun h => hzw (add_right_cancel h)).1
    rwa [add_sub_add_right_eq_sub] at h1
  · exact (F.1.2 _ (move_cl hx hz) _ (move_cl hx hw) fun h => hzw (add_right_cancel h)).2
  · refine (F.2.1 _ (move_half hx hz)).comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨((show Continuous fun w : ℂ => w + (x : ℂ) by fun_prop).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw h
    exact hw (add_right_cancel h)
  · simp only [hc] at e1 e2 ⊢
    exact F.2.2 _ (move_real hx hy) _ (move_real hx hz) s hs t ht e1 e2 hst

theorem Seen.small {c : ℝ} (H : Seen p I h r f a c) (h0 : 0 < r') : Seen p I h r' f a c := by
  obtain ⟨u, hu, H⟩ := H
  exact ⟨min u r', ⟨lt_min hu.1 h0, min_le_right _ _⟩, fun v hv => H v ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩⟩

theorem Seen.large {c : ℝ} (H : Seen p I h r' f a c) (h0 : r' ≤ r) : Seen p I h r f a c := by
  obtain ⟨u, hu, H⟩ := H
  exact ⟨u, ⟨hu.1, hu.2.trans h0⟩, H⟩

/-- **The boundary value of a field fixes the turn.** -/
theorem seen_turn (hI : I.marked) (h0 : 0 < r) (hd : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn (fun w => look I (f w)) (halfDisk r))
    (hm : MapsTo f (halfDisk r) I.openStrip) (ha : ContinuousOn a (halfDisk r)) {c d : ℝ} (K : Seen p I h r f a c)
    (K' : Seen p I h r f (fun z => a z - d) c) : chi p.q * d = 0 := by
  obtain ⟨u₁, hu₁, K⟩ := K
  obtain ⟨u₂, hu₂, K'⟩ := K'
  have h1 : 0 < min u₁ u₂ := lt_min hu₁.1 hu₂.1
  set u := min u₁ u₂ / 2 with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have k1 := K u ⟨hu0, by rw [hu]; linarith [min_le_left u₁ u₂]⟩
  have k2 := K' u ⟨hu0, by rw [hu]; linarith [min_le_right u₁ u₂]⟩
  have hsub : halfDisk u ⊆ halfDisk r := halfDisk_mono (by rw [hu]; linarith [min_le_left u₁ u₂, hu₁.2])
  have hpt : points (hCap u) = halfDisk u := N27_1Q3.points_hCap _
  have hco := corr_cont p hI
  have l := N21_2Fin.pullAdd_shift (U := I.window) (V := hCap u) (f := fun z => look I (f z))
    (by rw [hpt]; exact (map_facts hI).1.comp (hd.mono hsub) (hm.mono_left hsub)) (by rw [hpt]; exact hi.mono hsub)
    (by rw [hpt]; exact fun z hz => maps_window hI (hm (hsub hz)))
    (g := fun z => -1 * (chi p.q * a z - corr p I (f z)))
    (by rw [hpt]; exact continuousOn_const.mul ((continuousOn_const.mul (ha.mono hsub)).sub (hco.comp (hd.mono hsub).continuousOn (hm.mono_left hsub))))
    0 (-(chi p.q * d)) (g' := fun z => -1 * (chi p.q * (a z - d) - corr p I (f z))) (fun z _ => by dsimp only; ring) h
  rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at l
  have k3 : Tr u (fun _ => c + chi p.q * d) (coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * (a w - d) - corr p I (f w)) 1 h) := fun j => by
    refine (k1 j).congr fun n => ?_
    show _ = (pullAdd (hCap u) (fun z => look I (f z)) (fun z => -1 * (chi p.q * (a z - d) - corr p I (f z))) h) _ - _
    rw [l, N25_2Pin.shift_apply]
    show (coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * a w - corr p I (f w)) 1 h) _ - ∫ z, c * _ =
      (coordField (hCap u) (fun w => look I (f w)) (fun w => chi p.q * a w - corr p I (f w)) 1 h) _ + _ - ∫ z, (c + chi p.q * d) * _
    rw [integral_const_mul, integral_const_mul]
    show _ = _ + chi p.q * d * (∫ z, _) - _
    ring
  have hodd := tr_odd hu0 k3 k2 (fun _ _ => InnerProductSpace.harmonicAt_const _) (fun _ _ => InnerProductSpace.harmonicAt_const _)
    (N26_2.locallyIntegrableOn_oddExt (fun _ _ => InnerProductSpace.harmonicAt_const _) fun v _ => ⟨|c + chi p.q * d - c| + 1, by positivity, fun z _ => by
      nlinarith [abs_nonneg (c + chi p.q * d - c), le_max_left 0 (-Real.log z.im)]⟩)
  have h5 := N27_3.odd_zero_limit hodd (t := 0) ⟨by linarith, hu0⟩
  have : (𝓝[H] ((0 : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (N29_7Fin.H_mem_closure (by simp))
  have h6 := tendsto_nhds_unique h5 tendsto_const_nhds
  linarith

end IGBlueprint.Lib.N79_1RulPstMvl
