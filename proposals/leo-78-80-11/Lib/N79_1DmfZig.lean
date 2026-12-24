import IGBlueprint.Lib.N79_1RulPasFrm
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 79.1, line 2 of a grown cut: the clock of a joined piece

The piece is the segment of the inner edge from the force mark `f` to the driver `d`, followed by the line `B`. `zig f d B` runs through it from time `-1` to time `1`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmf

open IGBlueprint N79_1Rul N79_1RulHld Set Filter Topology
open scoped Real Classical

/-- The segment from `f` to `d`, then `B`. -/
def zig (f d : ℝ) (B : Curve) (s : ℝ) : ℂ := if s ≤ 0 then ((d - s * (f - d) : ℝ) : ℂ) * Complex.I else value (B.run s)

/-- The joined piece. -/
def bow (f d : ℝ) (B : Curve) : Curve := ((linePiece f d).map (atInfinity (fun z => z * Complex.I))).join B

theorem bow_clock {f d : ℝ} {B : Curve} (hfd : f ≠ d) (hB : B.Simple) (h0 : B.start = pt ((d : ℂ) * Complex.I)) (hf : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t)))
    (hd : ∀ t ∈ uIcc d f, pt ((t : ℂ) * Complex.I) ∈ B.trace → t = d) :
    (∀ s ∈ Icc (-1 : ℝ) 1, (bow f d B).run ((bow f d B).firstTime {pt (zig f d B s)}) = pt (zig f d B s)) ∧
      MonotoneOn (fun s => (bow f d B).firstTime {pt (zig f d B s)}) (Icc (-1) 1) := by
  have Zs : (bow f d B).Simple := (N79_1RulPas.seg_join hfd hB h0 hd).1
  set F : ℝ → Sph := fun t => pt (((f + t * (d - f) : ℝ) : ℂ) * Complex.I) with hF
  have Fc : ContinuousOn F (Icc 0 1) := (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn
  have hX : (linePiece f d).map (atInfinity (fun z => z * Complex.I)) = Curve.ofFun F := by
    have h1 : ContinuousOn (fun t : ℝ => realPt (f + t * (d - f))) (Icc 0 1) :=
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
    exact N62_7Fin.map_ofFun h1 (cont_timesI.continuousOn.comp h1 (mapsTo_univ _ _))
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked Fc
  have hj : ((linePiece f d).map (atInfinity (fun z => z * Complex.I))).finish = B.start := (line_spec f d).2.1.trans h0.symm
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (N1_1J.continuous_joinF hj).continuousOn
  have run : ∀ t ∈ Icc (0 : ℝ) 1, (bow f d B).run (κ t) = N1_1J.joinF ((linePiece f d).map (atInfinity (fun z => z * Complex.I))) B t := hκ.run
  have time : ∀ t ∈ Icc (0 : ℝ) 1, (bow f d B).firstTime {(bow f d B).run (κ t)} = κ t := fun t ht => N29_5Fin.firstTime_run Zs (hκ.maps ht)
  have lo : ∀ s ∈ Icc (-1 : ℝ) 0, φ (s + 1) / 2 ∈ Icc (0 : ℝ) (1 / 2) ∧ (bow f d B).run (κ (φ (s + 1) / 2)) = pt (zig f d B s) := by
    intro s hs
    have h1 : s + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := hφ.maps h1
    have h3 : φ (s + 1) / 2 ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [h2.1], by linarith [h2.2]⟩
    refine ⟨h3, ?_⟩
    rw [run _ ⟨h3.1, by linarith [h3.2]⟩, N15_6P.joinF_lo h3.2, mul_div_cancel₀ _ two_ne_zero, hX, hφ.run _ h1]
    unfold zig
    rw [ite_eq_left hs.2]
    show pt _ = pt _
    congr 3; ring
  have hi : ∀ s ∈ Ioc (0 : ℝ) 1, (s + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1 ∧ (bow f d B).run (κ ((s + 1) / 2)) = pt (zig f d B s) := by
    intro s hs
    have h3 : (s + 1) / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨h3, ?_⟩
    rw [run _ ⟨by linarith [h3.1], h3.2⟩, N15_6P.joinF_hi (by linarith [hs.1] : ¬ (s + 1) / 2 ≤ 1 / 2)]
    unfold zig
    rw [ite_eq_right (not_le.2 hs.1), ← hf s ⟨hs.1.le, hs.2⟩]
    congr 1; ring
  have km : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → κ x ≤ κ y := fun x hx y hy h => hκ.mono hx hy h
  have w : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) (1 / 2) → x ∈ Icc (0 : ℝ) 1 := fun h => ⟨h.1, by linarith [h.2]⟩
  have w' : ∀ {x : ℝ}, x ∈ Icc (1 / 2 : ℝ) 1 → x ∈ Icc (0 : ℝ) 1 := fun h => ⟨by linarith [h.1], h.2⟩
  constructor
  · intro s hs
    rcases le_or_gt s 0 with h | h
    · obtain ⟨h1, h2⟩ := lo s ⟨hs.1, h⟩
      rw [← h2, time _ (w h1)]
    · obtain ⟨h1, h2⟩ := hi s ⟨h, hs.2⟩
      rw [← h2, time _ (w' h1)]
  · intro s hs s' hs' h
    show (bow f d B).firstTime {pt (zig f d B s)} ≤ (bow f d B).firstTime {pt (zig f d B s')}
    rcases le_or_gt s 0 with a | a <;> rcases le_or_gt s' 0 with b | b
    · obtain ⟨h1, h2⟩ := lo s ⟨hs.1, a⟩
      obtain ⟨h3, h4⟩ := lo s' ⟨hs'.1, b⟩
      rw [← h2, ← h4, time _ (w h1), time _ (w h3)]
      refine km _ (w h1) _ (w h3) ?_
      have := hφ.mono (⟨by linarith [hs.1], by linarith⟩ : s + 1 ∈ Icc (0 : ℝ) 1) (⟨by linarith [hs'.1], by linarith⟩ : s' + 1 ∈ Icc (0 : ℝ) 1) (by linarith)
      linarith
    · obtain ⟨h1, h2⟩ := lo s ⟨hs.1, a⟩
      obtain ⟨h3, h4⟩ := hi s' ⟨b, hs'.2⟩
      rw [← h2, ← h4, time _ (w h1), time _ (w' h3)]
      exact km _ (w h1) _ (w' h3) (h1.2.trans h3.1)
    · linarith
    · obtain ⟨h1, h2⟩ := hi s ⟨a, hs.2⟩
      obtain ⟨h3, h4⟩ := hi s' ⟨b, hs'.2⟩
      rw [← h2, ← h4, time _ (w' h1), time _ (w' h3)]
      exact km _ (w' h1) _ (w' h3) (by linarith)

/-- The points of the joined piece. -/
theorem bow_trace {f d : ℝ} {B : Curve} (hfd : d < f) (h0 : B.start = pt ((d : ℂ) * Complex.I)) (hf : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t))) {x : Sph}
    (hx : x ∈ (bow f d B).trace) : ∃ s ∈ Icc (-1 : ℝ) 1, x = pt (zig f d B s) := by
  have hj : ((linePiece f d).map (atInfinity (fun z => z * Complex.I))).finish = B.start := (line_spec f d).2.1.trans h0.symm
  unfold bow at hx
  rw [N7_3Fin.trace_join hj] at hx
  rcases hx with h | ⟨t, ht, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := (line_trace f d).1 h
    rw [uIcc_of_le hfd.le] at ht
    have hp : 0 < f - d := sub_pos.2 hfd
    refine ⟨-((t - d) / (f - d)), ⟨?_, ?_⟩, ?_⟩
    · have : (t - d) / (f - d) ≤ 1 := (div_le_one hp).2 (by linarith [ht.2])
      linarith
    · have : 0 ≤ (t - d) / (f - d) := div_nonneg (by linarith [ht.1]) hp.le
      linarith
    · have h1 : 0 ≤ (t - d) / (f - d) := div_nonneg (by linarith [ht.1]) hp.le
      unfold zig
      rw [ite_eq_left (by linarith)]
      congr 3
      field_simp; ring
  · rcases ht.1.lt_or_eq with h | h
    · refine ⟨t, ⟨by linarith, ht.2⟩, ?_⟩
      unfold zig
      rw [ite_eq_right (not_le.2 h)]; exact hf t ht
    · subst h
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold zig
      rw [ite_eq_left le_rfl]
      refine Eq.trans (show B.run 0 = B.start from rfl) (h0.trans ?_)
      congr 3; ring

end IGBlueprint.Lib.N79_1Dmf
