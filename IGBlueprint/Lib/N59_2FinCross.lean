import IGBlueprint.Lib.N59_2FinFree
import IGBlueprint.S59Deck
import IGBlueprint.Lib.N5_4FinRight

/-!
# Node 59.2: the outgoing half-interval at the end of a crosscut

A crosscut `C` of the half-plane from `0` to `x ≠ 0` has one face with `∞` in its closure. The real
points beyond `x` are in the closure of that face, those between `0` and `x` are not (Jordan curve
theorem, `N5_4FinArc`). `landing`: hence every curve satisfies `firstLandingDirection` as soon as it
starts from `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE InteractingSLE.HalfPlaneSep
open InteractingSLE.WangWu (jordanIn jordanOut)

/-- The identity (`σ = 1`) or the mirror (`σ = -1`). -/
def mir (σ : ℝ) (z : ℂ) : ℂ := ⟨σ * z.re, z.im⟩

theorem continuous_mir (σ : ℝ) : Continuous (mir σ) := by
  have h : mir σ = fun z : ℂ => ((σ * z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I := by
    funext z; exact Complex.ext (by simp [mir]) (by simp [mir])
  rw [h]; fun_prop

theorem mir_mir {σ : ℝ} (hσ : σ * σ = 1) (z : ℂ) : mir σ (mir σ z) = z :=
  Complex.ext (by show σ * (σ * z.re) = z.re; rw [← mul_assoc, hσ, one_mul]) rfl

theorem mir_real (σ y : ℝ) : mir σ (y : ℂ) = ((σ * y : ℝ) : ℂ) := Complex.ext (by simp [mir]) (by simp [mir])

theorem norm_mir {σ : ℝ} (hσ : σ * σ = 1) (z : ℂ) : ‖mir σ z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp only [Complex.normSq_apply, mir]
  linear_combination z.re * z.re * hσ

variable {C : Curve} {x : ℝ}

theorem crosscut_trace (hC : Crosscut half C) (h0 : C.start = pt 0) (h1 : C.finish = realPt x) :
    C.trace ⊆ closure half \ {pole} := by
  intro p hp
  refine ⟨?_, fun h => N5_4.pole_notMem_trace hC h0 h1 (h ▸ hp)⟩
  obtain ⟨t, ht, rfl⟩ := hp
  rcases ht.1.eq_or_lt with h2 | h2
  · rw [← h2]; exact hC.2.2.1.1
  rcases ht.2.eq_or_lt with h3 | h3
  · rw [h3]; exact hC.2.2.2.1
  · exact subset_closure (hC.2.1 ⟨t, ⟨h2, h3⟩, rfl⟩)

/-- Points between `0` and `x` are not limits of an unbounded connected set off the crosscut. -/
theorem trapped (hC : Crosscut half C) (h0 : C.start = pt 0) (h1 : C.finish = realPt x) {σ : ℝ}
    (hσ : σ * σ = 1) (hx : 0 < σ * x) {W : Set ℂ} (hW : IsPreconnected W)
    (hWu : ¬ Bornology.IsBounded W) (hWs : W ⊆ H \ C.finiteTrace) {y : ℝ} (hy : 0 < σ * y)
    (hyx : σ * y < σ * x) : (y : ℂ) ∉ closure W := by
  have htr := crosscut_trace hC h0 h1
  have hv : ∀ t, pt (value (C.run t)) = C.run t := fun t => pt_value (run_ne_pole htr t)
  set γ : ℝ → ℂ := fun t => mir σ (value (C.run t)) with hγ
  have hA : N5_4Fin.Arc γ (σ * x) := by
    refine ⟨?_, ?_, ?_, ?_, hx, ?_⟩
    · exact fun t _ => ((continuous_mir σ).continuousAt.comp ((continuousAt_value' (run_ne_pole htr t)).comp
        (continuous_run C).continuousAt)).continuousWithinAt
    · intro t ht t' ht' e
      refine hC.1 ht ht' ?_
      rw [← hv t, ← hv t', ← mir_mir hσ (value (C.run t)), ← mir_mir hσ (value (C.run t'))]
      exact congrArg (fun z => pt (mir σ z)) e
    · show mir σ (value C.start) = 0
      rw [h0, value_pt]; exact Complex.ext (by simp [mir]) (by simp [mir])
    · show mir σ (value C.finish) = _
      rw [h1]; exact mir_real σ x
    · intro t ht
      obtain ⟨w, hw, hw'⟩ := hC.2.1 ⟨t, ht, rfl⟩
      show 0 < (value (C.run t)).im
      rw [← hw']; exact hw
  have hWm : mir σ '' W ⊆ jordanOut (N5_4Fin.dbl γ) := by
    refine InteractingSLE.Foundations.ThetaCurve.subset_jordanOut_of_not_isBounded
      (hW.image _ (continuous_mir σ).continuousOn) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩ hd
      have h2 : 0 < (mir σ w).im := (hWs hw).1
      obtain ⟨t, ht, ht'⟩ := (hA.mem_dbl_of_im_pos h2).1 hd
      have h3 : value (C.run t) = w := by
        rw [← mir_mir hσ (value (C.run t)), show mir σ (value (C.run t)) = mir σ w from ht', mir_mir hσ]
      refine (hWs hw).2 ?_
      show pt w ∈ C.trace
      rw [← h3, hv]; exact ⟨t, ht, rfl⟩
    · intro hb
      refine hWu ?_
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      refine (isBounded_closedBall (x := (0:ℂ)) (r := R)).subset fun w hw => ?_
      have := hR ⟨w, hw, rfl⟩
      rwa [mem_closedBall_zero_iff, norm_mir hσ, ← mem_closedBall_zero_iff] at this
  intro hcl
  have h2 : ((σ * y : ℝ) : ℂ) ∈ N5_4Fin.pocket γ := hA.real_mem_pocket.2 ⟨hy, hyx⟩
  have h3 : ((σ * y : ℝ) : ℂ) ∈ closure (mir σ '' W) := by
    rw [← mir_real]; exact image_closure_subset_closure_image (continuous_mir σ) ⟨_, hcl, rfl⟩
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h3 _ hA.isOpen_pocket h2
  exact Set.disjoint_left.1 (InteractingSLE.WangWu.disjoint_jordanIn_jordanOut _) hw1 (hWm hw2)

theorem half_diff (h : C.trace ⊆ closure half \ {pole}) : half \ C.trace = pt '' (H \ C.finiteTrace) := by
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, h2⟩; exact ⟨z, ⟨hz, h2⟩, rfl⟩
  · rintro ⟨z, ⟨hz, h2⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, h2⟩

theorem pole_closure {W : Set ℂ} (h : ¬ Bornology.IsBounded W) : pole ∈ closure (pt '' W) := by
  by_contra h1
  have h2 : (closure (pt '' W))ᶜ ∈ 𝓝 pole := isClosed_closure.isOpen_compl.mem_nhds h1
  have h3 : ∀ᶠ z in cocompact ℂ, pt z ∈ (closure (pt '' W))ᶜ := by
    have := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact] at this
    exact this.eventually h2
  rw [← Metric.cobounded_eq_cocompact] at h3
  refine h ?_
  have h4 : Bornology.IsBounded {z : ℂ | pt z ∈ (closure (pt '' W))ᶜ}ᶜ :=
    Bornology.isBounded_def.2 (by rw [compl_compl]; exact h3)
  exact h4.subset fun z hz h5 => h5 (subset_closure ⟨z, hz, rfl⟩)

theorem not_isBounded_of_pole {W : Set ℂ} (h : pole ∈ closure (pt '' W)) : ¬ Bornology.IsBounded W := by
  intro hb
  have hK : IsCompact (pt '' closure W) :=
    (isCompact_of_isClosed_isBounded isClosed_closure hb.closure).image OnePoint.continuous_coe
  obtain ⟨w, -, hw⟩ := closure_minimal (image_mono subset_closure) hK.isClosed h
  exact OnePoint.coe_ne_infty _ hw

/-- The unbounded face. -/
theorem outer_face (h : C.trace ⊆ closure half \ {pole}) : pt '' (ext C) ∈ C.faces := by
  have hS := isCompact_slit h
  obtain ⟨R, hR, hFR, hEq⟩ := exists_H_diff_fillH_eq hS.isClosed hS.isBounded
  have hne : (ext C).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    refine not_isBounded_H_diff_fillH hS.isClosed hS.isBounded ?_
    rw [show QuantumZipper.H \ fillH C.finiteTrace = ∅ from hne]; exact Bornology.isBounded_empty
  set z₀ : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I
  have hz₀ : z₀ ∈ H \ C.finiteTrace := by
    by_contra h2
    have h3 : ext C = ∅ := by
      rw [show ext C = QuantumZipper.H \ fillH C.finiteTrace from rfl, hEq]
      exact connectedComponentIn_eq_empty h2
    rw [h3] at hne; exact not_nonempty_empty hne
  refine ⟨pt z₀, ?_, ?_⟩
  · rw [half_diff h]; exact ⟨z₀, hz₀, rfl⟩
  · rw [half_diff h, ← HydroTrack.pt_image_connectedComponentIn]
    exact congrArg (image pt) hEq

theorem pole_outer (h : C.trace ⊆ closure half \ {pole}) : pole ∈ closure (pt '' (ext C)) :=
  pole_closure (not_isBounded_H_diff_fillH (isCompact_slit h).isClosed (isCompact_slit h).isBounded)

theorem outer_of_free (h : C.trace ⊆ closure half \ {pole}) {z : ℂ} (hz : 0 ≤ z.im)
    (hf : IsFreeAt C.finiteTrace z) : pt z ∈ closure (pt '' (ext C)) :=
  image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, IsFreeAt.mem_closure hf hz, rfl⟩

/-- **The outgoing side.** -/
theorem outgoing_iff (hC : Crosscut half C) (h0 : C.start = pt 0) (h1 : C.finish = realPt x)
    (hx : x ≠ 0) (s : Side) : C.outGoing x s ↔ x ∈ s.ray := by
  have htr := crosscut_trace hC h0 h1
  have hs : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hs1 : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  constructor
  · rintro ⟨V, ⟨p, hp, rfl⟩, hpole, ε, hε, hV⟩
    show 0 < s.sign * x
    by_contra hneg
    have hsx : s.sign * x ≠ 0 := mul_ne_zero (fun h => by rw [h] at hs; simp at hs) hx
    have hneg' : 0 < -(s.sign * x) := by
      have := lt_of_le_of_ne (not_lt.1 hneg) hsx
      linarith
    rw [half_diff htr] at hp hpole hV
    obtain ⟨z, hz, rfl⟩ := hp
    rw [← HydroTrack.pt_image_connectedComponentIn] at hpole hV
    set t := min (ε / 2) (-(s.sign * x) / 2)
    have ht0 : 0 < t := lt_min (by positivity) (by positivity)
    have h2 := hV t ⟨ht0, (min_le_left _ _).trans_lt (by linarith)⟩
    have h3 : ((x + s.sign * t : ℝ) : ℂ) ∈ closure (connectedComponentIn (H \ C.finiteTrace) z) :=
      by rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact h2
    have ht1 : t ≤ -(s.sign * x) / 2 := min_le_right _ _
    refine trapped hC h0 h1 (σ := -s.sign) (by linarith [hs]) (by linarith)
      isPreconnected_connectedComponentIn (not_isBounded_of_pole hpole) (connectedComponentIn_subset _ _)
      (y := x + s.sign * t) ?_ ?_ h3
    · have : -s.sign * (x + s.sign * t) = -(s.sign * x) - t := by linear_combination -t * hs
      rw [this]; linarith
    · have : -s.sign * (x + s.sign * t) = -(s.sign * x) - t := by linear_combination -t * hs
      rw [this]; linarith
  · intro hxs
    have hxs' : 0 < s.sign * x := hxs
    refine ⟨pt '' ext C, outer_face htr, pole_outer htr, 1, one_pos, fun t ht => ?_⟩
    refine outer_of_free htr (z := ((x + s.sign * t : ℝ) : ℂ)) (by simp) ?_
    set X : Set ℂ := (fun r : ℝ => ((x + s.sign * r : ℝ) : ℂ)) '' Ioi 0
    have hXc : IsPreconnected X := isPreconnected_Ioi.image _ (by fun_prop)
    have hXu : ¬ Bornology.IsBounded X := by
      intro hb
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have h2 := hR ⟨|x| + |R| + 1, by show (0:ℝ) < _; positivity, rfl⟩
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 := abs_sub_abs_le_abs_sub (s.sign * (|x| + |R| + 1)) (-x)
      rw [abs_mul, hs1, one_mul, abs_neg, sub_neg_eq_add, add_comm _ x, abs_of_pos (by positivity)] at h3
      linarith [le_abs_self R]
    have hS := isCompact_slit htr
    refine isFreeAt_of_not_isBounded hS.isClosed hS.isBounded hXc hXu ?_ _ ⟨t, ht.1, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨by simp, ?_⟩
    rintro ⟨τ, hτ, hτ'⟩
    have hr0 : (0:ℝ) < r := hr
    have hpos : 0 < s.sign * (x + s.sign * r) := by
      have : s.sign * (x + s.sign * r) = s.sign * x + r := by linear_combination r * hs
      rw [this]; linarith
    rcases hτ.1.eq_or_lt with h2 | h2
    · have h3 : C.run 0 = pt ((x + s.sign * r : ℝ) : ℂ) := by rw [h2]; exact hτ'
      have h4 : ((0:ℝ):ℂ) = ((x + s.sign * r : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero]; exact pt_inj (h0.symm.trans h3)
      rw [← Complex.ofReal_inj.1 h4] at hpos
      simp at hpos
    rcases hτ.2.eq_or_lt with h3 | h3
    · have h4 : C.run 1 = pt ((x + s.sign * r : ℝ) : ℂ) := by rw [← h3]; exact hτ'
      have h5 : ((x:ℝ):ℂ) = ((x + s.sign * r : ℝ) : ℂ) := pt_inj (h1.symm.trans h4)
      have h6 := Complex.ofReal_inj.1 h5
      have h7 : s.sign * r = 0 := by linarith
      have h8 : r = 0 := by
        have : s.sign * (s.sign * r) = r := by rw [← mul_assoc, hs, one_mul]
        rw [← this, h7, mul_zero]
      exact hr0.ne' h8
    · obtain ⟨w, hw, hw'⟩ := hC.2.1 ⟨τ, ⟨h2, h3⟩, rfl⟩
      have h4 : w = ((x + s.sign * r : ℝ) : ℂ) := pt_inj (hw'.trans hτ')
      have h5 : (0:ℝ) < w.im := hw
      rw [h4] at h5; simp at h5

/-- **59.2, part 1, third clause.** -/
theorem landing {A : Curve} (hA : A.start = pt 0) : firstLandingDirection A := by
  intro C hAC hC x hx
  have h0 : C.start = pt 0 := by
    obtain ⟨t, -, rfl⟩ := hAC
    rw [← hA]
    unfold Curve.part
    rw [N4_3Rep.start_ofFun]
    · simp [Curve.start]
    · exact ((continuous_run C).comp (by fun_prop)).continuousOn
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h2 : C.run 0 = C.run 1 := by
      refine h0.trans (Eq.trans ?_ hx.symm)
      show pt 0 = pt ((0:ℝ):ℂ)
      rw [Complex.ofReal_zero]
    exact zero_ne_one (hC.1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h2)
  have htr := crosscut_trace hC h0 hx
  refine ⟨outgoing_iff hC h0 hx hx0, fun Y hY hY0 hY1 hYh hd => ?_⟩
  refine ⟨pt '' ext C, outer_face htr, pole_outer htr, ?_⟩
  have hfree := free_of_curve (isCompact_slit htr) hY hY1 hYh fun z hz hz' => by
    have : pt z ∈ C.trace ∩ Y.trace := ⟨hz, hz'⟩
    rw [hd] at this
    rw [hY0]; exact this
  have h2 : Y.run '' Ioo 0 1 ⊆ closure (pt '' ext C) := by
    rintro _ ⟨t, ht, rfl⟩
    have hne := run_ne_finish hY hY1 ⟨ht.1.le, ht.2⟩
    have h3 : 0 ≤ (value (Y.run t)).im := by
      refine closure_half_im ?_
      rw [pt_value hne]; exact hYh ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    rw [← pt_value hne]
    exact outer_of_free htr h3 (hfree t ht)
  have h3 : Y.trace ⊆ closure (Y.run '' Ioo 0 1) := by
    rintro _ ⟨t, ht, rfl⟩
    refine image_closure_subset_closure_image (continuous_run Y) ⟨t, ?_, rfl⟩
    rw [closure_Ioo zero_ne_one]; exact ht
  exact h3.trans (closure_minimal h2 isClosed_closure)

end IGBlueprint.Lib.N59_2Fin
