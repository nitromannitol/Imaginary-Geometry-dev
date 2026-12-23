import IGBlueprint.Lib.N5_3FinTransfer
import IGBlueprint.Lib.N5_3FinWord
import IGBlueprint.Lib.N4_5PointMean

/-! The mean of the field off two curves: on the pockets of the first curve on the far side it is
the pocket mean of the first curve, on the pockets of the second curve on the near side it is
the pocket mean of the second curve, and on the gaps between them it is explicit. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region N4_5J

variable {σ : Side} {c y : Curve} {p q r p' q' : Pocket} {k e b : ℝ} {w₁ w₂ v : Word}

theorem ext_mono {g : ℝ → ℝ} {S S' : Set ℝ} {u : ℂ → ℝ}
    (hu : InteractingSLE.IsBoundedHarmonicExtension g S u) (h : S ⊆ S') :
    InteractingSLE.IsBoundedHarmonicExtension g S' u :=
  ⟨hu.1, hu.2.1, fun x hx => hu.2.2 x fun h' => hx (h h')⟩

theorem pointMean_of (hp : p.ofChord c) (w : Word) {S : Set ℝ} (hS : S.Finite) {g : ℝ → ℝ}
    {u m : ℂ → ℝ} (hu : InteractingSLE.IsBoundedHarmonicExtension g S u)
    (hg : ∀ x ∉ S, g x = p.pocketHeights w k x)
    (hm : ∀ z ∈ QuantumZipper.H, m (localCoord p.chart z) = u z + chi k * p.arg z) :
    PointMean k w p m := by
  obtain ⟨u', hu', -⟩ := InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension
    (N4_5PointMean.piecewiseConstant_heights hp k w)
  rw [Set.Finite.coe_toFinset] at hu'
  have hfin := hS.union (changes_finite hp w)
  have h1 : InteractingSLE.IsBoundedHarmonicExtension g (S ∪ p.changes w) u :=
    ⟨hu.1, hu.2.1, fun x hx => hu.2.2 x fun h => hx (Or.inl h)⟩
  have h2 : InteractingSLE.IsBoundedHarmonicExtension g (S ∪ p.changes w) u' :=
    ⟨hu'.1, hu'.2.1, fun x hx => by
      rw [hg x fun h => hx (Or.inl h)]; exact hu'.2.2 x fun h => hx (Or.inr h)⟩
  have h3 := InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hfin h1 h2
  exact ⟨u', hu', fun z hz => by rw [hm z hz, h3 hz]⟩

/-- Heights on the two sides of a gap. -/
def gapV (k e : ℝ) (σ s : Side) : ℝ := if s = σ then -(σ.sign * lam k) - e else σ.sign * lam k

/-- The harmonic function of a gap. -/
def gapH (k e : ℝ) (σ : Side) (ζ : ℂ) : ℝ :=
  gapV k e σ .left + (gapV k e σ .right - gapV k e σ .left) * InteractingSLE.Impl.jumpExt 0 ζ

theorem gapH_scale {s : ℝ} (hs : 0 < s) (ζ : ℂ) : gapH k e σ (s * ζ) = gapH k e σ ζ := by
  unfold gapH
  rw [InteractingSLE.Impl.jumpExt_eq, InteractingSLE.Impl.jumpExt_eq, Complex.ofReal_zero, sub_zero,
    sub_zero, Complex.arg_real_mul _ hs]

theorem gapV_flip (s : Side) : gapV k (-e) σ.opp s = gapV k e σ s + e := by
  unfold gapV
  rw [N6_6.opp_sign]
  cases σ <;> cases s <;> simp [Side.opp]

theorem gapH_flip (ζ : ℂ) : gapH k (-e) σ.opp ζ = gapH k e σ ζ + e := by
  unfold gapH
  rw [gapV_flip, gapV_flip]
  ring

theorem gapH_ext (a : ℝ) : InteractingSLE.IsBoundedHarmonicExtension
    (fun x => if 0 < x then gapV k e σ .right + a else gapV k e σ .left + a) {0}
    (fun ζ => gapH k e σ ζ + a) := by
  have h := N4_5Y.isBoundedHarmonicExtension_jlimSum (J := Fin 1) (gapV k e σ .left + a)
    (fun _ => gapV k e σ .right - gapV k e σ .left) (fun _ => ((0:ℝ) : EReal))
  have h1 : N4_5Y.jset (fun _ : Fin 1 => ((0:ℝ) : EReal)) = {0} := by
    ext x
    simp only [N4_5Y.jset, mem_ofPred_eq, mem_range, exists_const, mem_singleton_iff, EReal.coe_eq_coe_iff]
    exact eq_comm
  have h2 : N4_5Y.jlimSum (gapV k e σ .left + a) (fun _ : Fin 1 => gapV k e σ .right - gapV k e σ .left)
      (fun _ => ((0:ℝ) : EReal)) = fun ζ => gapH k e σ ζ + a := by
    funext ζ
    simp only [N4_5Y.jlimSum, N4_5Y.jlim, EReal.coe_ne_bot, EReal.coe_ne_top, ite_false,
      EReal.toReal_coe, Finset.univ_unique, Finset.sum_singleton, gapH]
    ring
  rw [h1, h2] at h
  refine ⟨h.1, h.2.1, fun x hx => ?_⟩
  have h3 := h.2.2 x hx
  convert h3 using 2
  have hx0 : x ≠ 0 := hx
  simp only [N4_5Y.jstepSum, N4_5Y.jstep, Finset.univ_unique, Finset.sum_singleton,
    EReal.coe_le_coe_iff]
  rcases hx0.lt_or_gt with h4 | h4
  · rw [ite_eq_right h4.not_gt, ite_eq_right h4.not_ge]; ring
  · rw [ite_eq_left h4, ite_eq_left h4.le]; ring

/-- The two-curve mean. -/
structure Joint (k : ℝ) (w₁ w₂ : Word) (e : ℝ) (c y : Curve) (σ : Side) (m : ℂ → ℝ) : Prop where
  near : ∀ p : Pocket, p.ofChord c → p.side = σ.opp → PointMean k w₁ p m
  far : ∀ q : Pocket, q.ofChord y → q.side = σ → PointMean k w₂ q fun z => m z + e
  gap : ∀ p q : Pocket, p.ofChord c → p.side = σ → q.ofChord (p.branch y) → q.side = σ.opp →
    ∀ ζ ∈ QuantumZipper.H, m (localCoord p.chart (localCoord q.chart ζ)) =
      gapH k e σ ζ + chi k * (p.arg (localCoord q.chart ζ) + q.arg ζ)

/-- The two-curve mean does not distinguish the curves. -/
theorem Joint.flip {m : ℂ → ℝ} (h : Joint k w₁ w₂ e c y σ m) (D : Duo c y σ) :
    Joint k w₂ w₁ (-e) y c σ.opp fun z => m z + e := by
  refine ⟨fun q hq hs => h.far q hq (hs.trans (opp_opp σ)), fun p hp hs => ?_, ?_⟩
  · simpa only [add_neg_cancel_right] using h.near p hp hs
  · intro p' q' hp' hs' hq' hqs' ζ hζ
    rw [opp_opp] at hqs'
    obtain ⟨p, q, hp, hs, hq, hqs, hE⟩ := gap_match D hp' hs' hq' hqs'
    have h1 := h.gap p q hp hs hq hqs ζ hζ
    have h2 := gap_args D hp hs hq hqs hp' hs' hq' hE hζ
    have h3 : localCoord p'.chart (localCoord q'.chart ζ) =
        localCoord p.chart (localCoord q.chart ζ) := by
      rw [← local_comp hq hζ, ← local_comp hq' hζ]
      exact congrArg value (hE (N6_1.pt_mem_closure_half' (le_of_lt hζ)))
    show m (localCoord p'.chart (localCoord q'.chart ζ)) + e = _
    rw [h3, h1, h2, gapH_flip]
    ring

theorem gapV_opp : gapV k e σ σ.opp = σ.sign * lam k := by
  cases σ <;> simp [gapV, Side.opp]

theorem gapV_self : gapV k e σ σ = -(σ.sign * lam k) - e := by simp [gapV]

theorem gap_step {x : ℝ} (hx : x ∈ σ.ray) (a : ℝ) :
    (if 0 < x then gapV k e σ .right + a else gapV k e σ .left + a) = gapV k e σ σ + a := by
  cases σ
  · have : ¬ 0 < x := by have : 0 < (-1:ℝ) * x := hx; linarith
    rw [ite_eq_right this]
  · have : 0 < x := by have : 0 < (1:ℝ) * x := hx; linarith
    rw [ite_eq_left this]

theorem gap_step_opp {x : ℝ} (hx : x ∈ σ.opp.ray) (a : ℝ) :
    (if 0 < x then gapV k e σ .right + a else gapV k e σ .left + a) = gapV k e σ σ.opp + a := by
  cases σ
  · have : 0 < x := by have : 0 < (1:ℝ) * x := hx; linarith
    rw [ite_eq_left this]; rfl
  · have : ¬ 0 < x := by have : 0 < (-1:ℝ) * x := hx; linarith
    rw [ite_eq_right this]; rfl

/-- **The two-curve mean seen in a pocket of the first curve** is the pocket mean of the branch. -/
theorem Joint.restrict {m : ℂ → ℝ} (h : Joint k w₁ w₂ e c y σ m) (D : Duo c y σ)
    (hw : w₂.ordered) (he : e = -(σ.sign * lam k * (2 + b))) (hp : p.ofChord c) (hs : p.side = σ)
    (hv : p.readsWord w₂ v b) (hq : q.ofChord (p.branch y)) :
    PointMean k v q fun z => m (localCoord p.chart z) + e - chi k * p.arg z := by
  have hmk : (v.marks).Finite := N5_3.marks_finite v
  have hfin := (changes_finite hq v)
  by_cases hqs : q.side = σ.opp
  · refine pointMean_of hq v (S := {0} ∪ (q.changes v ∪ q.atReal ⁻¹' (p.changes w₂) ∩ q.side.ray))
      ?_ (ext_mono (gapH_ext (k := k) (e := e) (σ := σ) e) subset_union_left) (fun x hx => ?_) (fun ζ hζ => ?_)
    · refine (Set.finite_singleton 0).union (hfin.union ?_)
      refine Set.Finite.of_finite_image ((changes_finite hp w₂).subset ?_) (f := q.atReal) ?_
      · rintro _ ⟨x, hx, rfl⟩; exact hx.1
      · exact fun a ha b hb hab => N4_5D.realPt_inj (chart_inj hq (N9_8.realPt_mem_closure_half _)
          (N9_8.realPt_mem_closure_half _) (by
            rw [(coord_base hq ha.2).1, (coord_base hq hb.2).1, hab]))
    · have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
      unfold Pocket.pocketHeights
      rcases N4_5H.ray_cases σ hx0 with h1 | h1
      · rw [gap_step h1, gapV_self, ite_eq_right (by rw [hqs]; exact ray_disjoint h1), hqs,
          N6_6.opp_sign]
        ring
      · have h2 : x ∈ q.side.ray := by rw [hqs]; exact h1
        have h3 := (coord_base hq h2).2.2
        rw [gap_step_opp h1, gapV_opp, ite_eq_left h2, read_heights hp hw hv
          (fun hm => hx (Or.inr (Or.inl (Or.inr ⟨h2, hm⟩)))) (fun hm => hx (Or.inr (Or.inr ⟨hm, h2⟩))),
          ite_eq_right (by rw [hs]; intro h4; rw [hqs] at h3; exact ray_disjoint h4 h3), hs, he]
        ring
    · show m (localCoord p.chart (localCoord q.chart ζ)) + e - chi k * p.arg (localCoord q.chart ζ) = _
      rw [h.gap p q hp hs hq hqs ζ hζ]
      ring
  · have hqs' : q.side = σ := by
      cases hσ : σ <;> cases hps : q.side <;> simp_all [Side.opp]
    obtain ⟨r, hr, hrs, -, hrE⟩ := exists_composite D.good D.fwd hp hs hq hqs'
    obtain ⟨u, hu, hmu⟩ := h.far r hr hrs
    have hat : ∀ x ∈ σ.ray, r.atReal x = p.atReal (q.atReal x) := by
      intro x hx
      have h1 := (coord_base hq (hqs'.symm ▸ hx)).1
      show (value (r.chart (realPt x))).re = (value (p.chart (realPt (q.atReal x)))).re
      rw [hrE (N9_8.realPt_mem_closure_half _), ← h1]
      rfl
    refine pointMean_of hq v (S := r.changes w₂ ∪ (q.changes v ∪ q.atReal ⁻¹' (p.changes w₂) ∩ q.side.ray))
      ?_ (ext_mono hu subset_union_left)
      (fun x hx => ?_) (fun ζ hζ => ?_)
    · refine (changes_finite hr w₂).union (hfin.union ?_)
      refine Set.Finite.of_finite_image ((changes_finite hp w₂).subset ?_) (f := q.atReal) ?_
      · rintro _ ⟨x, hx, rfl⟩; exact hx.1
      · exact fun a ha b hb hab => N4_5D.realPt_inj (chart_inj hq (N9_8.realPt_mem_closure_half _)
          (N9_8.realPt_mem_closure_half _) (by
            rw [(coord_base hq ha.2).1, (coord_base hq hb.2).1, hab]))
    · unfold Pocket.pocketHeights
      rw [hrs, hqs']
      split_ifs with h1
      · have h2 : x ∈ q.side.ray := by rw [hqs']; exact h1
        have h3 := (coord_base hq h2).2.2
        rw [read_heights hp hw hv
          (fun hm => hx (Or.inr (Or.inl (Or.inr ⟨h2, hm⟩)))) (fun hm => hx (Or.inr (Or.inr ⟨hm, h2⟩))),
          ite_eq_left (by rw [hs, ← hqs']; exact h3), hat x h1]
      · rfl
    · have h1 := hmu ζ hζ
      have h2 : localCoord r.chart ζ = localCoord p.chart (localCoord q.chart ζ) := by
        rw [← local_comp hq hζ]
        exact congrArg value (hrE (N6_1.pt_mem_closure_half' (le_of_lt hζ)))
      rw [h2, composite_arg hp hq (hqs'.trans hs.symm) hr (hrs.trans hs.symm) hrE hζ] at h1
      show m (localCoord p.chart (localCoord q.chart ζ)) + e - chi k * p.arg (localCoord q.chart ζ) = _
      have h1' : m (localCoord p.chart (localCoord q.chart ζ)) + e = _ := h1
      rw [h1']
      ring

end IGBlueprint.Lib.N5_3Fin
