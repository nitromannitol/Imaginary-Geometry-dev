import IGBlueprint.Lib.N72_8FinGmxSid
import IGBlueprint.Lib.N72_8FinGor

/-!
# Node 72.8, `GoMixed`: the walk of a corner at its corner

`Edge.hit`: the description `Hit` of the walk of a corner at the point `-1`. `Edge.lineAt`: it arrives there along the wall. `corner_height`: the heights on the circle to the left of
the corner. `Edge.along`: where the walk goes on along the line, the bank does so too. `corner_lands`: a simple curve with the same past lands at the corner.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Gmx

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (LandsAt LineAt Near clean clean_value landsAt_iff arc_run realAt realAt_cont realAt_of)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin
open QuantumZipper (Hbar)

variable {C : Set Sample} {T : WalkTests} {k h : ℝ} {Φ : SphereMap} {X R Y : Curve} {t v v₀ w t₀ : ℝ} {G G' : HField} {κ : ℝ → ℝ}
  {p : ConeProfile} {S : WalkTests} {x : DiskPair} {U : Region} {a : ℂ → ℝ}

/-- **The description of the walk at the corner.** -/
theorem Edge.hit (E : Edge (hitWalk C k) k h Φ X t G G' R v₀ w κ) :
    Hit C k (π / 2) (clean (edgeSteps k h)) (shift G' (π / 2 * chi k)) R .left v₀ (-1) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨A, T, c, hT, hc, q1, q2, hA, hA0, hA1, hAs, hit⟩ := E.mem 0 (by simp [edgePlan]) (π / 2) fun i hi => edge_angle i (by simpa using hi)
  rw [← E.res] at q1
  have eT : T = 1 := hA hT i1 (by rw [show A.run 1 = pole from hA1, ← N60_4Fin.part_finish A 0 T, ← q1]; exact E.half.2.1)
  subst eT
  have eA : A = R := by rw [q1, part_all]
  have ec : c = 0 := by
    have h1 : A.run c = A.run 0 := by
      have h2 : A.part 0 c = A.part 0 0 := by rw [← q2, List.take_zero, nil_past, part_nil]; exact congrArg _ hA0.symm
      rw [← N60_4Fin.part_finish A 0 c, h2, N60_4Fin.part_finish]
    exact hA hc i0 h1
  subst ec
  rw [eA] at hit
  exact hit v₀ E.hv .left (-1) E.corner (by simp [Side.sign])

/-- The walk arrives along the wall. -/
theorem Edge.lineAt (E : Edge T k h Φ X t G G' R v₀ w κ) : LineAt R 0 v₀ (-1) := by
  refine ⟨0, ⟨le_rfl, E.hv.1⟩, fun u hu => ?_⟩
  obtain ⟨y, hy, h1⟩ := E.past.2 u (Ioo_subset_Icc_self hu)
  have h2 : -1 < y := hy.1.lt_of_ne fun e => hu.2.ne (E.simple ⟨hu.1.le, hu.2.le.trans E.hv.2.le⟩ (Ioo_subset_Icc_self E.hv) (by rw [h1, E.corner, e]))
  refine ⟨y, h1, fun σ hσ => ?_⟩
  cases σ <;> simp only [Side.sign] at hσ ⊢ <;> linarith

/-- The reading to the left of the corner. -/
theorem edge_near {θ : ℝ} {P : ℝ → Prop} (hP : Near (clean (edgeSteps k h)) k θ .left (-1) P) : P (-1 + Side.left.sign * (h + θ * chi k) / lam k) := by
  have e0 : {x : ℝ | 0 < Side.left.sign * (x - -1)} = Iio (-1) := by
    ext x; simp only [Side.sign, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith
  unfold Near at hP
  rw [e0] at hP
  obtain ⟨x, h1, h2⟩ := (hP.and (show ∀ᶠ x : ℝ in 𝓝[<] (-1), x < -1 from self_mem_nhdsWithin)).exists
  unfold Steps.reading at h1
  rw [clean_value edge_valid (fun h3 => h2.ne (Finset.mem_singleton.1 h3)), show (edgeSteps k h).value x = h from ite_eq_left h2] at h1
  exact h1

theorem corner_zero (hC : Corner p S x X t t₀ Φ U a h G) : localCoord Φ ((0 : ℝ) : ℂ) = t₀ := by
  show value (Φ (realPt 0)) = _
  rw [hC.at_zero]; rfl

theorem corner_re (hC : Corner p S x X t t₀ Φ U a h G) : ContinuousOn (fun y : ℝ => (localCoord Φ y).re) univ :=
  Complex.continuous_re.comp_continuousOn ((corner_flat hC).cont.comp Complex.continuous_ofReal.continuousOn fun y _ => by show (0 : ℝ) ≤ (y : ℂ).im; simp)

/-- **The heights to the left of the corner.** -/
theorem corner_height (hC : Corner p S x X t t₀ Φ U a h G) : ∀ᶠ q in 𝓝[<] t₀, p.coverHeight q = h := by
  have h1 : (localCoord Φ ((-1 : ℝ) : ℂ)).re < t₀ := by
    have := corner_mono hC (show (-1 : ℝ) ∈ Iic 0 by simp) (show (0 : ℝ) ∈ Iic 0 from le_refl (0 : ℝ)) (by norm_num : (-1 : ℝ) < 0)
    simpa only [corner_zero hC, Complex.ofReal_re] using this
  filter_upwards [Ioo_mem_nhdsLT h1] with q hq
  obtain ⟨y, hy, e⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 0 by norm_num) ((corner_re hC).mono (subset_univ _)) (show q ∈ Ioo ((localCoord Φ ((-1 : ℝ) : ℂ)).re) ((localCoord Φ ((0 : ℝ) : ℂ)).re) by
    rw [corner_zero hC, Complex.ofReal_re]; exact hq)
  obtain ⟨q', h2, -, h3⟩ := hC.arc y hy.2
  have e2 : q' = q := by
    rw [← e]; show q' = (value (Φ (realPt y))).re
    rw [h2]; rfl
  rw [← e2]; exact h3

/-- **Where the walk goes on along the line, the bank does so too.** -/
theorem Edge.along (E : Edge T k h Φ X t G G' R v₀ w κ) (hC : Corner p S x X t t₀ Φ U a h G) (hX : X.Simple) (et : X.run t = realPt t₀) {y' q : ℝ} (hy : y' < -1)
    (hq : q ∈ Ioc v₀ 1) (hR : R.part v₀ q = linePiece (-1) y') : ∃ x₀ < t₀, ∀ z ∈ Ico x₀ t₀, ∃ r ∈ Ioc t 1, X.part t r = linePiece t₀ z := by
  have hF := corner_flat hC
  set s₁ := min q w with hs₁
  have h1 : v₀ < s₁ := lt_min hq.1 E.hw.1
  have h2 : s₁ ≤ w := min_le_right _ _
  have m1 : ∀ s ∈ Icc v₀ s₁, s ∈ Icc v₀ w := fun s hs => ⟨hs.1, hs.2.trans h2⟩
  -- the walk is on the line
  have hr : ∀ s ∈ Icc v₀ s₁, ∃ u ≤ (0 : ℝ), R.run s = realPt (u - 1) ∧ X.run (κ s) = realPt (localCoord Φ u).re := fun s hs => by
    have h3 : R.run s ∈ (linePiece (-1) y').trace := by
      rw [← hR, N15_1.trace_part R E.hv.1.le hq.1.le hq.2]; exact ⟨s, ⟨hs.1, hs.2.trans (min_le_left _ _)⟩, rfl⟩
    rw [N62_7Fin.Slit.line_trace, uIcc_of_ge hy.le] at h3
    obtain ⟨u, hu, e⟩ := h3
    have hu0 : u + 1 ≤ 0 := by linarith [hu.2]
    refine ⟨u + 1, hu0, by rw [add_sub_cancel_right]; exact e.symm, ?_⟩
    rw [E.run s (m1 s hs), ← e]
    show pt (localCoord Φ ((u : ℂ) + 1)) = pt _
    have e1 : (u : ℂ) + 1 = ((u + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [e1]
    exact congrArg pt (Complex.ext (by simp) (by rw [hF.real _ hu0]; simp))
  have n1 : s₁ ∈ Icc v₀ s₁ := ⟨h1.le, le_rfl⟩
  have n0 : v₀ ∈ Icc v₀ w := ⟨le_rfl, E.hw.1.le⟩
  have ht : t ∈ Ioo (0 : ℝ) 1 := E.at_ ▸ E.maps n0
  have k1 : t < κ s₁ := by have := E.mono n0 (m1 _ n1) h1; rwa [E.at_] at this
  have k2 := E.maps (m1 _ n1)
  have hreal : ∀ τ ∈ Icc t (κ s₁), ∃ y, X.run τ = realPt y := fun τ hτ => by
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h1.le (E.cont.mono (Icc_subset_Icc le_rfl h2)) (show τ ∈ Icc (κ v₀) (κ s₁) by rw [E.at_]; exact hτ)
    obtain ⟨u, -, -, h4⟩ := hr s hs
    exact ⟨_, h4⟩
  obtain ⟨u, hu, e1, e2⟩ := hr s₁ n1
  have hu0 : u < 0 := hu.lt_of_ne fun e => h1.ne' (E.simple ⟨E.hv.1.le.trans h1.le, h2.trans E.hw.2.le⟩ (Ioo_subset_Icc_self E.hv) (by
    rw [e1, E.corner, e, zero_sub]))
  refine ⟨(localCoord Φ u).re, ?_, fun z hz => ?_⟩
  · have := corner_mono hC (show u ∈ Iic 0 from hu) (show (0 : ℝ) ∈ Iic 0 from le_refl (0 : ℝ)) hu0
    simpa only [corner_zero hC, Complex.ofReal_re] using this
  · obtain ⟨r, hr1, hr2⟩ := intermediate_value_Icc' k1.le (realAt_cont hreal) (show z ∈ Icc (realAt X (κ s₁)) (realAt X t) by
      rw [realAt_of e2, realAt_of et]; exact ⟨hz.1, hz.2.le⟩)
    obtain ⟨z', h5⟩ := hreal r hr1
    rw [realAt_of h5] at hr2
    subst hr2
    have h6 : t < r := hr1.1.lt_of_ne fun e => hz.2.ne (real_inj (by rw [← h5, ← e, et]))
    exact ⟨r, ⟨h6, hr1.2.trans k2.2.le⟩, line_part hX ht.1.le h6 (hr1.2.trans k2.2.le) (fun s hs => hreal s ⟨hs.1, hs.2.trans hr1.2⟩) et h5⟩

/-- **A curve with the past of a corner lands there.** -/
theorem corner_lands (hC : Corner p S x X t t₀ Φ U a h G) (hX : X.Simple) (hXh : halfChord X) (ht : t ∈ Ioo (0 : ℝ) 1) (et : X.run t = realPt t₀)
    (hY : Y.Simple) (hv : v ∈ Ioo (0 : ℝ) 1) (hm : X.part 0 t = Y.part 0 v) : LandsAt Y v := by
  obtain ⟨l, hl, hd⟩ := hC.down
  have eXY : X.run '' Icc 0 t = Y.run '' Icc 0 v := by
    rw [← N15_1.trace_part X le_rfl ht.1.le ht.2.le, hm, N15_1.trace_part Y le_rfl hv.1.le hv.2.le]
  have eq := (arc_run hm).2
  have cl : IsClosed (X.run '' Icc 0 l) := (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have h1 : Y.run v ∉ X.run '' Icc 0 l := by
    rintro ⟨u, hu, e⟩
    have := hX ⟨hu.1, hu.2.trans (hl.2.le.trans ht.2.le)⟩ (Ioo_subset_Icc_self ht) (e.trans eq.symm)
    linarith [hu.2, hl.2]
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((N17_2Window.continuous_run Y).continuousAt.eventually (cl.isOpen_compl.mem_nhds h1))
  rw [landsAt_iff hY hv.2.le]
  refine ⟨max 0 (v - δ), ⟨le_max_left _ _, max_lt hv.1 (by linarith)⟩, fun u hu => ?_⟩
  have u0 : 0 < u := (le_max_left _ _).trans_lt hu.1
  have uδ : v - δ < u := (le_max_right _ _).trans_lt hu.1
  have h3 : Y.run u ∉ X.run '' Icc 0 l := h2 u (by rw [Real.ball_eq_Ioo]; exact ⟨uδ, by linarith [hu.2]⟩)
  obtain ⟨u', hu', e⟩ : Y.run u ∈ X.run '' Icc 0 t := by rw [eXY]; exact mem_image_of_mem _ ⟨u0.le, hu.2.le⟩
  have n1 : l < u' := by
    by_contra h4; exact h3 ⟨u', ⟨hu'.1, not_lt.1 h4⟩, e⟩
  have n2 : X.run u' ≠ realPt t₀ := fun h4 => hu.2.ne (hY ⟨u0.le, hu.2.le.trans hv.2.le⟩ (Ioo_subset_Icc_self hv) (by rw [← e, h4, ← et, eq]))
  have hcl : (linePiece 1 0).trace ⊆ closure half := by
    rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨y, -, rfl⟩; exact N57_2Fin.clH_half (N47_2FinLaw.cl_iff.2 (by simp))
  have h5 : X.run u' ∈ Φ '' (realPt '' uIcc 1 0) := by
    rw [← N62_7Fin.Slit.line_trace, ← N67_1Fin.trace_map' (hC.cont.mono hcl), hd, N15_1.trace_part X hl.1.le hl.2.le ht.2.le]
    exact mem_image_of_mem _ ⟨n1.le, hu'.2⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, e3⟩ := h5
  rw [uIcc_of_ge zero_le_one] at hy
  have hy0 : 0 < y := hy.1.lt_of_ne fun h6 => n2 (by rw [← e3, ← h6]; exact hC.at_zero)
  have h6 := hC.wall y hy0
  rw [e3] at h6
  rw [← e]
  have u1 : u' < 1 := hu'.2.trans_lt ht.2
  rcases N7_3Fin.closed_cases (hXh.2.2 ⟨u', ⟨hu'.1, u1.le⟩, rfl⟩) with h7 | h7 | ⟨y', h7⟩
  · exact h7
  · exact absurd h7 (chord_fin hX hXh ⟨hu'.1, u1⟩)
  · exact absurd ⟨y', h7.symm⟩ h6

end IGBlueprint.Lib.N72_8Fin.Gmx
