import IGBlueprint.Lib.N79_1RulCalEdg
import IGBlueprint.Lib.N56_8FinRid

/-!
# `MergeStep` of node 79.1: a line of a half-plane field with its turns and heights

`Turns k G L y S`: the line `L` from the real point `y` is a simple curve of the closed half-plane, `S` is the lift of its secants which is read from the start,
and with it the field `G` has the flow line heights of `L` at each time in the open half-plane. `ae_turns`: this holds for the lines of the field.
`ae_rides`: near each such time the line runs along a ray of the same field from a point of a dense list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1FedMrg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Banked Carries fromRoot banked_carry)
open IGBlueprint.Lib.N79_1RulCal (Held ae_held image_clock)
open IGBlueprint.Lib.N79_1RulBas (add_diff add_inj)

variable {k y : ℝ} {b : Steps} {G : HField}

/-- The line as a passage. -/
def linePass (L : Curve) (S : ℝ → ℝ → ℝ) : Passage := ⟨Ioo 0 1, fun s => value (L.run s), S, 0⟩

/-- What is used of a line. -/
structure Turns (k : ℝ) (G : HField) (L : Curve) (y : ℝ) (S : ℝ → ℝ → ℝ) : Prop where
  simple : L.Simple
  start : L.run 0 = pt y
  finite : ∀ t ∈ Ico (0:ℝ) 1, L.run t ≠ pole
  upper : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ (value (L.run t)).im
  cont : ContinuousOn (fun s => value (L.run s)) (Ico 0 1)
  secants : liftedSecants (Ico 0 1) (fun s => value (L.run s)) S
  norm : ∀ t ∈ Ioo (0:ℝ) 1, S 0 t = (value (L.run t) - y).arg
  banked : ∀ r ∈ Ioo (0:ℝ) 1, 0 < (value (L.run r)).im → Banked k G (linePass L S) r

theorem turns_of {Y : Stage} (hY : Held k y 0 G Y) : ∃ S, Turns k G (Y.path.map (translate (y : ℂ))) y S := by
  have hT := N5_2.continuous_translate (y : ℂ)
  have hi := HalfDiscLine.translate_injective (y : ℂ)
  obtain ⟨g, g0, g1, gc, gm, gt, gr⟩ := image_clock hY.simple hT hi
  set L := Y.path.map (translate (y : ℂ)) with hL
  have gI : ∀ t ∈ Ico (0:ℝ) 1, g t ∈ Ico (0:ℝ) 1 := fun t ht => ⟨(gt ⟨ht.1, ht.2.le⟩).1, g1 ▸ gm ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2⟩
  have gJ : ∀ t ∈ Ioo (0:ℝ) 1, g t ∈ Ioo (0:ℝ) 1 := fun t ht => ⟨g0 ▸ gm ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1, (gI t ⟨ht.1.le, ht.2⟩).2⟩
  have hrun : ∀ t ∈ Ico (0:ℝ) 1, L.run t = pt (value (Y.path.run (g t)) + y) := fun t ht => by
    rw [gr t ⟨ht.1, ht.2.le⟩]
    conv_lhs => rw [← N79_1Cross.pt_value (hY.finite _ (gI t ht))]
    rfl
  have hval : ∀ t ∈ Ico (0:ℝ) 1, value (L.run t) = value (Y.path.run (g t)) + y := fun t ht => by rw [hrun t ht, N79_1Cross.value_pt]
  have hY0 : value (Y.path.run (g 0)) = 0 := by rw [g0, hY.start, N79_1Cross.value_pt]
  obtain ⟨s1, s2⟩ := hY.secants
  have gcI : ContinuousOn g (Ico 0 1) := gc.mono Ico_subset_Icc_self
  have hcont : ContinuousOn (fun s => value (L.run s)) (Ico 0 1) := fun t ht => by
    have h1 : ContinuousAt value (L.run t) := by
      rw [hrun t ht]
      exact OnePoint.continuousAt_coe.2 (continuousAt_id (x := value (Y.path.run (g t)) + (y:ℂ)))
    exact (h1.comp (N17_2Window.continuous_run L).continuousAt).continuousWithinAt
  have hsec : liftedSecants (Ico 0 1) (fun s => value (L.run s)) fun p q => (boundaryPassage k 0 Y.path).arg (g p) (g q) := by
    have hm : ∀ q ∈ secantDomain (Ico (0:ℝ) 1), (g q.1, g q.2) ∈ secantDomain (Ico (0:ℝ) 1) := fun q hq =>
      ⟨gI _ hq.1, gI _ hq.2.1, gm ⟨hq.1.1, hq.1.2.le⟩ ⟨hq.2.1.1, hq.2.1.2.le⟩ hq.2.2⟩
    refine ⟨s1.1.comp (f := fun q : ℝ × ℝ => (g q.1, g q.2)) ((gcI.comp continuousOn_fst fun q hq => hq.1).prodMk
      (gcI.comp continuousOn_snd fun q hq => hq.2.1)) hm, fun q hq => ?_⟩
    have := s1.2 _ (hm q hq)
    dsimp only
    rw [hval _ hq.1, hval _ hq.2.1, add_sub_add_right_eq_sub]
    exact this
  have him : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ (value (L.run t)).im := fun t ht => by
    have h1 : 0 ≤ (value (Y.path.run (g t))).im := N10_8Fin.mem_closed.1 (by
      rw [N79_1Cross.pt_value (hY.finite _ (gI t ht))]; exact hY.upper ⟨g t, gt ⟨ht.1, ht.2.le⟩, rfl⟩)
    rw [hval t ht, Complex.add_im, Complex.ofReal_im, add_zero]; exact h1
  refine ⟨fun p q => (boundaryPassage k 0 Y.path).arg (g p) (g q), (ExtWangWuLevel.map_simple hY.simple hT hi).1, ?_, fun t ht h => ?_, him, hcont,
    hsec, fun t ht => ?_, fun r hr hr0 => ?_⟩
  · rw [hrun 0 ⟨le_rfl, one_pos⟩, hY0, zero_add]
  · rw [hrun t ht] at h; exact OnePoint.coe_ne_infty _ h
  · have h1 := s2 _ (gJ t ht)
    show (boundaryPassage k 0 Y.path).arg (g 0) (g t) = _
    rw [g0, h1, hval t ⟨ht.1.le, ht.2⟩, hY.start, N79_1Cross.value_pt, sub_zero, add_sub_cancel_right]
  -- the heights
  have hW : MapsTo (fun z : ℂ => z + y) (points hWin) (points hWin) := fun z hz => by
    have h1 : 0 < z.im := hz
    show 0 < (z + (y : ℂ)).im
    simpa using h1
  have hd : DifferentiableOn ℂ (fun z : ℂ => z + y) (points hWin) := by fun_prop
  have hij : InjOn (fun z : ℂ => z + y) (points hWin) := fun z _ w _ hzw => add_right_cancel hzw
  set J : Set ℝ := Ioo 0 1 ∩ {s | 0 < (value (L.run s)).im} with hJ
  have hJr : J ∈ 𝓝 r := by
    refine inter_mem (Ioo_mem_nhds hr.1 hr.2) ?_
    have h1 := (hcont r ⟨hr.1.le, hr.2⟩).continuousAt (Ico_mem_nhds hr.1 hr.2)
    exact (Complex.continuous_im.continuousAt.comp h1).eventually (lt_mem_nhds hr0)
  have hJ' : ∀ s ∈ J, s ∈ Ico (0:ℝ) 1 := fun s hs => ⟨hs.1.1.le, hs.1.2⟩
  have hup : ∀ s ∈ J, 0 < (value (Y.path.run (g s))).im := fun s hs => by
    have h1 : 0 < (value (L.run s)).im := hs.2
    rw [hval s (hJ' s hs), Complex.add_im, Complex.ofReal_im, add_zero] at h1; exact h1
  have hrJ := mem_of_mem_nhds hJr
  have hhalf : Y.path.run (g r) ∈ half := ⟨_, hup r hrJ, N79_1Cross.pt_value (hY.finite _ (gI r (hJ' r hrJ)))⟩
  refine banked_carry (V := hWin) (W := hWin) (f := fun z => z + y) (T := fun _ _ => 0) (β := fun _ => 0) (c := 0)
    (v := boundaryPassage k 0 Y.path) (h' := fromRoot k y 0 G) (I := J) (t := g) le_rfl hd hij hW continuousOn_const ?_ (fun z _ => tendsto_const_nhds) ?_ ?_
    hJr rfl (hY.banked _ (gJ r hr) hhalf)
  · refine ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩
    rw [add_sub_add_right_eq_sub, div_self (sub_ne_zero.2 hzw.symm)]
    exact ⟨one_ne_zero, by simp [cis]⟩
  · have h1 : restrictField hWin (fromRoot k y 0 G) = fromRoot k y 0 G := N21_2.restrictField_self _
    rw [h1, N25_2Pin.shift_zero]
    unfold fromRoot coordField
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by dsimp only; ring) G
  · refine ⟨fun s hs => hs.1, fun s hs => gJ s hs.1, fun s hs s' hs' h => gm ⟨hs.1.1.le, hs.1.2.le⟩ ⟨hs'.1.1.le, hs'.1.2.le⟩ h,
      gcI.mono fun s hs => hJ' s hs, fun s hs => ⟨hup s hs, (hval s (hJ' s hs)).symm⟩, fun s _ s' _ _ => ?_⟩
    show (0:ℝ) + 0 + chi k * (boundaryPassage k 0 Y.path).arg (g s) (g s') = -0 * chi k + chi k * ((boundaryPassage k 0 Y.path).arg (g s) (g s') + 0)
    ring

/-- **The lines of the field.** -/
theorem ae_turns (hk : flowing k) (hb : b.valid) (hr : (b.word k y 0).ready) : ∀ᵐ G ∂b.law, ∃ S, Turns k G (b.line k y 0 G) y S := by
  filter_upwards [ae_held hk hb hr] with G ⟨Y, h1, h2⟩
  rw [h2]; exact turns_of h1

/-- **A line runs along the rays of its field.** -/
theorem ae_rides (hk : flowing k) (hb : b.valid) (hr : (b.word k y 0).ready) {d : ℕ → ℂ} (hd : denseList hWin d) :
    ∀ᵐ G ∂b.law, ∀ t ∈ Ioo (0:ℝ) 1, (b.line k y 0 G).run t ∈ half → ∃ j τ, N62_6Fin.Ride (fun s => value ((b.line k y 0 G).run s))
      (N43_2Fin.Xr k 0 b (d j) G) (N43_2Fin.Lv k 0 b (d j) G) t τ := by
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  filter_upwards [N56_8Fin.chord_stage' hk hb hd hr, N62_6Fin.ae_fine hk hb hdH 0] with G ⟨v, a, h1, h2, h3, h4, h5⟩ h6 t ht hh
  have hT := N5_2.continuous_translate (y : ℂ)
  have hs : (b.line k y 0 G).Simple := by rw [h3]; exact N62_6Fin.simple_trn (N59_1Fin.reg_simple h1 h2) _
  have hu : (b.line k y 0 G).trace ⊆ closure half := by
    rw [h3, N30_2Trace.trace_map _ hT]
    rintro _ ⟨p, hp, rfl⟩
    exact N5_2L.translate_closure (Complex.ofReal_im y) (N4_1.trace_path_subset h1.gen hp)
  have hF : N47_2Fin.Pie.Fol half (b.line k y 0 G).run (N62_6Fin.QC.rays k 0 b d G) := by
    rw [h3]; exact N62_6Fin.stage_fol h1 h2 h5 fun i n => ⟨(i, n), rfl⟩
  exact N62_6Fin.rides hdH h6 hs hu hF ht hh

end IGBlueprint.Lib.N79_1FedMrg
