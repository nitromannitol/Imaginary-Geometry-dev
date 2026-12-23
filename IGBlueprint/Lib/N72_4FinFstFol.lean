import IGBlueprint.Lib.N72_4FinFstMea
import IGBlueprint.Lib.N65_1FinSam
import IGBlueprint.Lib.N65_1FinFol

/-!
# Node 72.4, part 5: the second line follows the chord of the pocket

`fst_follows`: a sample `(e, E)` of the chord word, `E` the turned field of the pocket of `c` over `r`, and a sample `(d, D)`, `D` the field of the second line, seen from its root
over `r`: as long as `e` stays in the domain of the Koebe coordinate, `d` runs along the image of `e` under the chart of the pocket (65.1, `MarkSet.same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (koe sym_koe koe_mem openSide pocket_finite Follows)
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd)
open IGBlueprint.Lib.N65_1Fin (MarkSet)

variable {k b r μ ρ : ℝ} {q : Pocket} {c : Curve}

/-- The field of the second line, seen from its root over `r`. -/
def snf (k r b : ℝ) (h : HField) : HField := coordField hWin (fun z => z + (r : ℂ)) (fun _ => 0) (chi k) (shift h (-b))

theorem real_lim {f : ℂ → ℝ} (hf : ContinuousOn f (ball (0:ℂ) 1)) (h0 : f 0 = 0) : Tendsto f (𝓝[halfDisk 1] (0:ℂ)) (𝓝 0) := by
  have h1 := (hf.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto
  rw [h0] at h1; exact h1.mono_left nhdsWithin_le_nhds

/-- **The two fields agree in the Koebe coordinate.** -/
theorem fst_fields (hS : Sees r μ c q ρ) : ∃ F θ θ', Sym (koe 1 ρ) θ ∧ Sym F θ' ∧ (∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → localCoord q.chart (koe 1 ρ z + (ρ:ℂ)) = F z + (r:ℂ)) ∧
    ∀ h, coordField (hCap 1) (koe 1 ρ) (fun u => (θ u).im) (chi k) (frd k q ρ b h) = coordField (hCap 1) F (fun u => (θ' u).im) (chi k) (snf k r b h) := by
  have hρ : 0 < ρ := one_pos.trans_le hS.one
  have hσ : (1:ℝ) * 1 = 1 := one_mul 1
  have e1 : q.side.sign = 1 := by rw [hS.side]; rfl
  obtain ⟨F, hF, hrel⟩ := N5_2Fin.pocket_sym hS.pock hρ
  rw [e1, one_mul, hS.root] at hrel
  obtain ⟨θ, hθ⟩ := N63_6Fin.to_sym (sym_koe hσ hρ)
  obtain ⟨θ', hθ'⟩ := N63_6Fin.to_sym hF
  refine ⟨F, θ, θ', hθ, hθ', hrel, fun h => ?_⟩
  obtain ⟨g1, g2, g3, g4, -⟩ := frd_pull (k := k) (b := b) (ρ := ρ) hS.pock h
  have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  have hsub : halfDisk 1 ⊆ ball (0:ℂ) 1 := inter_subset_right
  have hK := hθ.lift
  have hF' := hθ'.lift
  have hj : EqOn (qch q ρ ∘ koe 1 ρ) (fun z => F z + (r:ℂ)) (halfDisk 1) := fun z hz => hrel z (hsub hz) (show (0:ℝ) < z.im from hz.1).le
  -- the two lifts
  have hc1 : ContinuousOn (fun z => qar q ρ (koe 1 ρ z) + (θ z).im) (halfDisk 1) := (g4.comp (hθ.hol.continuousOn.mono hsub) hθ.maps).add hK.1
  have hopen : IsOpen (halfDisk 1) := QuantumZipper.isOpen_H.inter isOpen_ball
  have ha : ∀ z ∈ halfDisk 1, ArgOf (qar q ρ (koe 1 ρ z) + (θ z).im) (deriv F z) := fun z hz => by
    have d1 := (g1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hθ.maps hz))).hasDerivAt
    have d2 := (hθ.hol.differentiableAt (isOpen_ball.mem_nhds hz.2)).hasDerivAt
    have h1 : deriv F z = deriv (qch q ρ) (koe 1 ρ z) * deriv (koe 1 ρ) z := by
      rw [← (d1.comp z d2).deriv, (hj.eventuallyEq_of_mem (hopen.mem_nhds hz)).deriv_eq, deriv_add_const]
    rw [h1]
    refine N4_5X.argOf_mul ?_ (hK.2 z hz)
    have h2 : deriv (qch q ρ) (koe 1 ρ z) = deriv (localCoord q.chart) (koe 1 ρ z + (ρ:ℂ)) := deriv_comp_add_const _ _ _
    rw [h2]
    refine hS.pock.2.2.2.2.2.2.2.2.2.1.2 _ ?_
    have := hθ.maps hz
    show (0:ℝ) < (koe 1 ρ z + (ρ:ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact this
  have h0b : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hz0 : ∀ {θ₀ L : ℂ → ℂ}, Sym L θ₀ → (θ₀ 0).im = 0 := fun h => by simpa using h.treal 0
  have hne : (𝓝[halfDisk 1] (0:ℂ)).NeBot := by
    have := N65_1Fin.disk_bot (t := 0) (by simp); simpa using this
  have hpre : IsPreconnected (halfDisk 1) := (((convex_halfSpace_gt Complex.imLm.isLinear 0)).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have heq : EqOn (fun z => qar q ρ (koe 1 ρ z) + (θ z).im) (fun z => (θ' z).im) (halfDisk 1) := fun z hz => by
    have t1 : Tendsto (fun z => qar q ρ (koe 1 ρ z)) (𝓝[halfDisk 1] (0:ℂ)) (𝓝 0) := by
      have h1 := hS.pock.2.2.2.2.2.2.2.2.2.2 ρ (hS.ray hρ)
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h2 := ((hθ.hol.continuousOn.continuousAt (isOpen_ball.mem_nhds h0b)).tendsto.mono_left (nhdsWithin_le_nhds (s := halfDisk 1))).add_const (ρ:ℂ)
        rwa [hθ.zero, zero_add] at h2
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h2 : (0:ℝ) < (koe 1 ρ y).im := hθ.maps hy
        show (0:ℝ) < (koe 1 ρ y + (ρ:ℂ)).im
        rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact h2
    have t2 := real_lim (Complex.continuous_im.comp_continuousOn hθ.thol.continuousOn) (hz0 hθ)
    have t3 := real_lim (Complex.continuous_im.comp_continuousOn hθ'.thol.continuousOn) (hz0 hθ')
    have t4 := (t1.add t2).sub t3
    rw [add_zero, sub_zero] at t4
    have t5 : Tendsto (fun y => qar q ρ (koe 1 ρ y) + (θ y).im - (θ' y).im) (𝓝[halfDisk 1] (0:ℂ)) (𝓝 (qar q ρ (koe 1 ρ z) + (θ z).im - (θ' z).im)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact N29_1.arg_lifts_sub_const hpre hc1 hF'.1 (fun t ht => ⟨ha t ht, hF'.2 t ht⟩) hz hy
    have := tendsto_nhds_unique t5 t4
    show qar q ρ (koe 1 ρ z) + (θ z).im = (θ' z).im
    linarith
  have c1 : coordField (hCap 1) (koe 1 ρ) (fun u => (θ u).im) (chi k) (frd k q ρ b h) =
      coordField (hCap 1) (fun z => F z + (r:ℂ)) (fun z => (θ' z).im) (chi k) (shift h (-b)) :=
    N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) (chi k) g1 g2 g3 g4 (by rw [hcap]; exact hθ.hol.mono hsub) (by rw [hcap]; exact hθ.inj.mono hsub)
      (by rw [hcap]; exact hθ.maps) (by rw [hcap]; exact hK.1) (by rw [hcap]; exact hj) (by rw [hcap]; exact heq) _
  have c2 : coordField (hCap 1) F (fun u => (θ' u).im) (chi k) (snf k r b h) =
      coordField (hCap 1) (fun z => F z + (r:ℂ)) (fun z => (θ' z).im) (chi k) (shift h (-b)) :=
    N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) (chi k) (f := fun z => z + (r:ℂ)) (a := fun _ => 0) (by fun_prop) (fun _ _ _ _ h => add_right_cancel h)
      (N5_2Fin.shift_mapsTo r) continuousOn_const (by rw [hcap]; exact hθ'.hol.mono hsub) (by rw [hcap]; exact hθ'.inj.mono hsub)
      (by rw [hcap]; exact hθ'.maps) (by rw [hcap]; exact hF'.1) (fun _ _ => rfl) (fun _ _ => zero_add _) _
  rw [c1, c2]

/-- **`Follow` in the words of the pocket.** -/
theorem follows_of (hS : Sees r μ c q ρ) {F θ θ' : ℂ → ℂ} (hθ : Sym (koe 1 ρ) θ) (hθ' : Sym F θ')
    (hrel : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → localCoord q.chart (koe 1 ρ z + (ρ:ℂ)) = F z + (r:ℂ)) {e d : Curve} (he : e.trace ⊆ closure half) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (h : Follow (koe 1 ρ) F e d s) :
    Follows q ρ r e d s := by
  have hρ : 0 < ρ := one_pos.trans_le hS.one
  have e1 : q.side.sign = 1 := by rw [hS.side]; rfl
  have hsub := N63_6Fin.hd_ball hs.2
  -- the chart on the image of the disk
  have key : ∀ z ∈ hd s, translate (r:ℂ) (lft F (pt z)) = q.chart (translate ((q.side.sign * ρ : ℝ):ℂ) (lft (koe 1 ρ) (pt z))) := fun z hz => by
    have h1 := hrel z (hsub hz) hz.1
    have h2 := pocket_finite hS.pock (koe_mem (s := q.side) hρ (hsub hz) hz.1)
    rw [e1] at h2 ⊢
    rw [one_mul] at h2 ⊢
    show pt (F z + (r:ℂ)) = q.chart (pt (koe 1 ρ z + (ρ:ℂ)))
    rw [h2, h1]
  intro T hT hin
  obtain ⟨D, hD, hDc, h1, t', ht', h2⟩ := h T hT (by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, h3⟩ := hin t ht
    rw [e1] at h3
    have h4 := N1_1.mem_closure_half (h3 ▸ he ⟨t, ⟨ht.1, ht.2.trans hT.2⟩, rfl⟩ : pt (koe 1 ρ z) ∈ closure half)
    exact ⟨z, ⟨N63_6Fin.im_of (sym_koe (one_mul 1) hρ) (closedBall_subset_ball hs.2 hz) h4, mem_closedBall_zero_iff.1 hz⟩, h3.symm⟩)
  have g1 := N7_4Fin.map_facts' (c := D) (f := lft (koe 1 ρ)) ((N63_6Fin.lft_cont hθ.hol.continuousOn hs.2).mono hD)
  have g2 := N7_4Fin.map_facts' (c := D) (f := lft F) ((N63_6Fin.lft_cont hθ'.hol.continuousOn hs.2).mono hD)
  rw [h1, N15_1.trace_part e le_rfl hT.1 hT.2, N17_1Fin.part_run e hT ⟨zero_le_one, le_rfl⟩, mul_one] at g1
  rw [h2, N15_1.trace_part d le_rfl ht'.1 ht'.2, N17_1Fin.part_run d ht' ⟨zero_le_one, le_rfl⟩, mul_one] at g2
  have h1D : D.run 1 ∈ D.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨t', ht', ?_, fun u hu => ?_⟩
  · obtain ⟨z, hz, he⟩ := hD h1D
    rw [g1.2.1, g2.2.1, ← he]; exact key z hz
  · obtain ⟨x, hx, he⟩ : d.run u ∈ lft F '' D.trace := g2.2.2 ▸ ⟨u, hu, rfl⟩
    obtain ⟨u', hu', he'⟩ : lft (koe 1 ρ) x ∈ e.run '' Icc 0 T := g1.2.2 ▸ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hx'⟩ := hD hx
    refine ⟨u', hu', ?_⟩
    rw [he', ← he, ← hx']; exact key z hz

/-- The time change of the second line. -/
structure Rides (r ρ : ℝ) (q : Pocket) (e d : Curve) (t₀ : ℝ) (ω : ℝ → ℝ) : Prop where
  cont : ContinuousOn ω (Icc 0 t₀)
  mono : StrictMonoOn ω (Icc 0 t₀)
  zero : ω 0 = 0
  lt : ω t₀ < 1
  run : ∀ s ∈ Icc 0 t₀, translate (r:ℂ) (d.run s) = q.chart (translate (ρ:ℂ) (e.run (ω s)))
  mem : ∀ s ∈ Ico 0 t₀, translate (r:ℂ) (d.run s) ∈ half → e.run (ω s) ∈ half
  hit : ∃ y < -ρ, e.run (ω t₀) = realPt y

theorem isClosed_reals : IsClosed (insert pole (range realPt)) := by
  have h := N5_2Fin.isClosed_insert_pole (C := {z : ℂ | z.im = 0}) (isClosed_eq Complex.continuous_im continuous_const)
  refine (congrArg IsClosed ?_).mp h
  congr 1
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z.re, congrArg pt (Complex.ext rfl (by simpa using (show z.im = 0 from hz).symm))⟩
  · rintro ⟨y, rfl⟩; exact ⟨(y:ℂ), Complex.ofReal_im y, rfl⟩

/-- The two ends of the pocket are on the line. -/
theorem ends_real (hS : Sees r μ c q ρ) : c.run q.first ∈ insert pole (range realPt) ∧ c.run q.last ∈ insert pole (range realPt) := by
  obtain ⟨hcont, -, -, -, hreal⟩ := N5_2L.pocket_chart hS.pock
  have hr : ∀ y : ℝ, 0 < y → q.chart (realPt y) ∈ insert pole (range realPt) := fun y hy => Or.inr ⟨_, (hreal y (hS.ray hy)).symm⟩
  have hrc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  constructor
  · rw [← N5_3Fin.chart_zero hS.pock]
    have h1 : Tendsto (fun y : ℝ => q.chart (realPt y)) (𝓝[>] 0) (𝓝 (q.chart (pt 0))) := by
      refine (hcont (pt 0) (by simpa [realPt] using N9_8.realPt_mem_closure_half 0)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y => N9_8.realPt_mem_closure_half y⟩)
      have := (hrc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
      simpa [realPt] using this
    exact isClosed_reals.mem_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with y hy using hr y hy)
  · rw [← N5_3Fin.chart_pole hS.pock]
    have h1 : Tendsto (fun y : ℝ => q.chart (realPt y)) atTop (𝓝 (q.chart pole)) := by
      refine (hcont pole N4_5.pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y => N9_8.realPt_mem_closure_half y⟩)
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have e : (fun x : ℝ => ‖(x : ℂ)‖) = fun x : ℝ => |x| := by
        funext x; rw [Complex.norm_real, Real.norm_eq_abs]
      rw [e]; exact tendsto_abs_atTop_atTop
    exact isClosed_reals.mem_of_tendsto h1 (by filter_upwards [eventually_gt_atTop 0] with y hy using hr y hy)

theorem notMem_half {x : Sph} (h : x ∈ insert pole (range realPt)) : x ∉ half := by
  rintro ⟨z, hz, rfl⟩
  rcases h with h | ⟨y, h⟩
  · exact OnePoint.coe_ne_infty _ h
  · have h1 : ((y:ℝ):ℂ) = z := OnePoint.coe_injective h
    have h2 : (0:ℝ) < z.im := hz
    rw [← h1, Complex.ofReal_im] at h2; exact lt_irrefl _ h2

/-- The points of the closed half plane off the closed ray are in the Koebe disk, and the chart sends them off the first line. -/
theorem off_ray (hS : Sees r μ c q ρ) {x : Sph} (hx : x ∈ closure half) (hn : x ∉ N5_2Fin.flk .left ρ) :
    (∃ z ∈ ball (0:ℂ) 1, 0 ≤ z.im ∧ x = pt (koe q.side.sign ρ z)) ∧ q.chart (translate (ρ:ℂ) x) ∉ c.trace ∧ (x ∈ half ∨ q.chart (translate (ρ:ℂ) x) ∉ half) := by
  have hρ : 0 < ρ := one_pos.trans_le hS.one
  have e1 : q.side.sign = 1 := by rw [hS.side]; rfl
  obtain ⟨-, -, hmaps, -, hreal⟩ := N5_2L.pocket_chart hS.pock
  rcases N5_2Fin.closure_half_cases hx with rfl | ⟨ζ, hζ, rfl⟩
  · exact absurd (Or.inl rfl) hn
  have hcase : 0 < ζ.im ∨ ζ.im = 0 ∧ 0 < ζ.re + ρ := by
    rcases hζ.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, ?_⟩
      have e : ζ = ((ζ.re:ℝ):ℂ) := Complex.ext rfl h.symm
      by_contra h1
      refine hn ?_
      rw [e]
      refine N5_2Fin.realPt_mem_flk.2 ?_
      show ρ ≤ -1 * ζ.re
      linarith
  have hz := N5_2Fin.koe_surj (σ := q.side.sign) (by rw [e1]; exact one_mul 1) hρ (ζ := ζ + ((q.side.sign * ρ : ℝ):ℂ)) (by
    rw [e1]
    rcases hcase with h | ⟨h, h'⟩
    · left; simpa using h
    · right; exact ⟨by simp [h], by simpa using h'⟩)
  obtain ⟨z, hz, hz0, hz1⟩ := hz
  refine ⟨⟨z, hz, hz0, by rw [add_right_cancel hz1]⟩, ?_⟩
  rcases hcase with h | ⟨h, h'⟩
  · refine ⟨?_, Or.inl ⟨ζ, h, rfl⟩⟩
    have h2 : translate (ρ:ℂ) (pt ζ) ∈ half := N5_2L.translate_half (Complex.ofReal_im _) ⟨ζ, h, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hS.pock.2.2.2.2.1.1.1.1.2.2.1.mapsTo h2
    obtain ⟨x, -, hx⟩ := hS.pock.2.2.2.1
    rw [hx] at hw
    have h3 := (connectedComponentIn_subset _ _ hw).2
    intro h4
    exact h3 (by show pt w ∈ c.trace; rw [hwe]; exact h4)
  · have e : translate (ρ:ℂ) (pt ζ) = realPt (ζ.re + ρ) := by
      show pt (ζ + (ρ:ℂ)) = pt ((ζ.re + ρ : ℝ):ℂ)
      congr 1; exact Complex.ext (by simp) (by simp [h])
    rw [e]
    have h2 := hS.ray h'
    refine ⟨disjoint_left.1 hS.pock.2.2.2.2.2.2.1 ⟨_, ⟨_, h2, rfl⟩, rfl⟩, Or.inr ?_⟩
    rw [hreal _ h2]
    exact notMem_half (Or.inr ⟨_, rfl⟩)

end IGBlueprint.Lib.N72_4Fin.Mg
