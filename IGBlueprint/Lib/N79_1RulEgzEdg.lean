import IGBlueprint.Lib.N79_1RulEgzRng
import IGBlueprint.Lib.N79_1RulNeaCmp
import IGBlueprint.Lib.N79_1RulHldEnd

/-!
# Node 79.1, `EdgeZero`: at the edges the held line does not change the mean

At a point of an edge which is on no lift of the line, a half disc in the strip is off the line (`clear_near`). There zero and the mean `rest` are two
traces of the ring field, so `rest` is odd across the edge (`edge_zero`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1Rul.Egz

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul IGBlueprint.Lib.N79_1Rul.Law IGBlueprint.Lib.N79_1Rul.Rai
open IGBlueprint.Lib.N79_1RulHld (Arm arm_of held_graph exists_pt)
open IGBlueprint.Lib.N79_1Rul.Edg
open IGBlueprint.Lib.N46_3Fin.RdX (Tr tr_of_bank tr_odd)

variable {p : PairParameters} {I : AnnularCut} {A : Curve}

/-- Near a point which is on no lift of the line the strip is off the line. -/
theorem clear_near (hI : I.marked) {e Y : ℝ} (P : Arm A e I.modulus Y) {w₀ : ℂ} (h : ∀ j : ℤ, pt (deck j w₀) ∉ A.trace) :
    ∃ ε > 0, ∀ w ∈ ball w₀ ε, w ∈ I.openStrip → w ∈ clear I A := by
  have hpt : ∀ x ∈ A.trace, ∃ v : ℂ, x = pt v := fun x hx => exists_pt fun h => P.pole (h ▸ hx)
  have hT : IsCompact (value '' A.trace) := (isClosed_trace A).isCompact.image_of_continuousOn fun x hx => by
    obtain ⟨v, rfl⟩ := hpt x hx
    exact (SphereRiemann.continuousAt_value v).continuousWithinAt
  have hS : IsClosed (Complex.exp ⁻¹' (Complex.exp '' (value '' A.trace))) :=
    (hT.image Complex.continuous_exp).isClosed.preimage Complex.continuous_exp
  have hiff : ∀ w : ℂ, w ∈ Complex.exp ⁻¹' (Complex.exp '' (value '' A.trace)) → ∃ j : ℤ, pt (deck j w) ∈ A.trace := by
    rintro w ⟨_, ⟨x, hx, rfl⟩, e⟩
    obtain ⟨v, rfl⟩ := hpt x hx
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    refine ⟨n, ?_⟩
    have e1 : deck n w = v := by
      have h1 : v = w + n * (2 * Real.pi * Complex.I) := hn
      rw [h1]; unfold deck fullTurn; push_cast; ring
    rw [e1]; exact hx
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hS.isOpen_compl w₀ fun h1 => (hiff w₀ h1).elim fun j hj => h j hj
  refine ⟨ε, hε, fun w hw hs => ⟨hs, ((Nea.off_spec hI P).2.2 w hs).2 ⟨hs, ?_⟩⟩⟩
  rintro n ⟨t, ht⟩
  have ht : deck n (N79_1Cross.ext A t) = w := ht
  have hre : (N79_1Cross.ext A t).re = w.re := by rw [← ht]; simp [deck]
  rcases P.range_iff.1 ⟨t, rfl⟩ with h1 | h1 | h1
  · linarith [hs.1, h1.1]
  · refine hb hw ⟨_, ⟨_, h1, rfl⟩, ?_⟩
    show Complex.exp (N79_1Cross.ext A t) = Complex.exp w
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
    rw [← ht]; unfold deck fullTurn; push_cast; ring
  · linarith [hs.2, h1.1]

/-- **The mean without the mean of the cut tends to 0 at the edge.** -/
theorem edge_zero (hI : I.marked) {g : ℂ → ℝ} (hD : Data p I A g) {b σ : ℝ} (he : IsEdge I.modulus b σ) {w₀ : ℂ} (h0 : w₀.re = b)
    {ε : ℝ} (hε : 0 < ε) (hcl : ∀ w ∈ ball w₀ ε, w ∈ I.openStrip → w ∈ clear I A) :
    Tendsto (fun w => g (look I w) - I.physicalMean p (look I w)) (𝓝[I.openStrip] w₀) (𝓝 0) := by
  obtain ⟨hg, hlog, κ, hκ, hlaw, htr⟩ := hD
  have hσ := edge_sq he
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hσ1 : |σ| = 1 := by rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
  set y := w₀.im with hy
  have hw₀ : w₀ = (b : ℂ) + y * Complex.I := by rw [← h0]; exact (Complex.re_add_im w₀).symm
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show 0 < min (ε / 2) (min Real.pi I.modulus) from lt_min (by linarith) (lt_min Real.pi_pos hM))
  have hr2 : (r : ℝ) < ε / 2 := hr1.trans_le (min_le_left _ _)
  have hr3 : (r : ℝ) < Real.pi := hr1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : (r : ℝ) < I.modulus := hr1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show y - r < y + r by linarith)
  have hcy : |(c : ℝ) - y| < r := abs_lt.2 ⟨by linarith, by linarith⟩
  set V := ringOf I (off I A) with hV
  have hVR : V ≤ Gro.ringW I := ringOf_le I _
  set f := edgeMap I.modulus b c σ with hf
  have hch : bankChart (points (Gro.ringW I)) r f := edge_chart he hr0 hr3 hr4
  have hmaps : MapsTo f (halfDisk r) (points V) := fun ζ hζ => by
    have h1 : ‖ζ‖ < r := mem_ball_zero_iff.1 hζ.2
    have h2 : flat b c σ ζ ∈ I.openStrip := by
      show (flat b c σ ζ).re ∈ Ioo 0 I.modulus
      rw [flat_re]
      exact edge_re he hζ.1 (((le_abs_self _).trans (Complex.abs_im_le_norm ζ)).trans_lt (h1.trans hr4))
    have h3 : flat b c σ ζ ∈ ball w₀ ε := by
      have e : flat b c σ ζ - w₀ = (((c : ℝ) - y : ℝ) : ℂ) * Complex.I - σ * Complex.I * ζ := by
        rw [hw₀]; unfold flat; push_cast; ring
      rw [mem_ball, dist_eq_norm, e]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hσ1]
      linarith
    have h4 := hcl _ h3 h2
    rw [hV, points_ringOf hI]
    exact ⟨hch.2.2.2.1 hζ, h4.2⟩
  have hchV : bankChart (points V) r f := ⟨hch.1, hch.2.1, hch.2.2.1, hmaps, fun t ht L hL hLc => hch.2.2.2.2 t ht L (hL.trans hVR) hLc⟩
  have hnh : Harmonic (points V) (rest p I g) := rest_harm hI (off_le I A) hg
  have hbd : N26_2.chartBound (rest p I g ∘ f) r :=
    N26_2.chartBound_of_logBound' hlog hch.2.1 hch.2.2.1 fun z hz => ⟨hmaps hz, fun h => h (hmaps hz)⟩
  have hnf : Harmonic (halfDisk r) (rest p I g ∘ f) := fun w hw =>
    N4_1.harmonicAt_comp (hnh _ (hmaps hw)) (hch.2.1.analyticAt ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds hw))
  have t1 : ∀ᵐ h ∂κ, Tr r (fun z => rest p I g (f z) - 0 * 0) (coordField (hCap r) f (fun _ => 0) 0 (Gro.ringField p I h)) :=
    ae_of_ae_map (Gro.ring_meas p hI).aemeasurable (tr_of_bank hVR (ringOf_adm I _) hnh hlaw hchV continuousOn_const 0)
  obtain ⟨h, h1, h2⟩ := (t1.and (htr b σ he)).exists
  have e : (fun z => rest p I g (f z) - 0 * 0 - ((0 : ℝ) - 0 * 0)) = rest p I g ∘ f := funext fun z => by simp
  have hodd : oddAcross r (rest p I g ∘ f) := by
    rw [← e]
    refine tr_odd hr0 h1 (h2 c r hr0 hr3 hr4) (fun w hw => (hnf w hw).sub (InnerProductSpace.harmonicAt_const _))
      (fun _ _ => InnerProductSpace.harmonicAt_const _) ?_
    rw [e]
    exact N26_2.locallyIntegrableOn_oddExt hnf hbd
  have hxr : σ * (c - y) ∈ Ioo (-(r : ℝ)) r := abs_lt.1 (by rwa [abs_mul, hσ1, one_mul])
  have h3 := N27_3.odd_zero_limit hodd hxr
  set ζ : ℂ → ℂ := fun w => σ * Complex.I * (w - b) + σ * c with hζ
  have hread : ∀ w, f (ζ w) = Complex.exp (w - (I.modulus : ℂ)) := fun w => by
    show Complex.exp (flat b c σ (ζ w) - (I.modulus : ℂ)) = _
    congr 2
    simp only [flat, hζ]
    linear_combination (-(w - b) * Complex.I * Complex.I - c * Complex.I) * hσ' - (w - b) * Complex.I_mul_I
  have h4 : Tendsto ζ (𝓝[I.openStrip] w₀) (𝓝[H] ((σ * (c - y) : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => ?_⟩
    · have e2 : ζ w₀ = ((σ * (c - y) : ℝ) : ℂ) := by
        simp only [hζ, hw₀]; push_cast
        linear_combination (σ * y : ℂ) * Complex.I_mul_I
      have h5 : Continuous ζ := by simp only [hζ]; fun_prop
      rw [← e2]
      exact h5.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · show 0 < (ζ w).im
      have h6 := edge_im he hw
      simpa [hζ] using h6
  refine (h3.comp h4).congr fun w => ?_
  show rest p I g (f (ζ w)) = _
  rw [hread w]
  rfl

/-- **Edges.** -/
theorem edgeZero : EdgeZero := by
  intro p hp hL I hI hs hma second E hE M hM
  have hg : ∀ᵐ h ∂I.gaussian p, line p I second h ∈ Law.lands I second → I.graphAt p h (!second) (line p I second h) :=
    (ae_restrict_iff'₀ ((aemeasurable_line (hL I hI hs)).nullMeasurableSet_preimage
      (N1_1.measurable_finish (receiveStep I hI (!second))))).1 (held_graph hI (hL I hI hs) (receiveStep I hI _))
  filter_upwards [ring_data p hp hL I hI hs hma second E hE M hM, hg] with h h1 h2 hE' hl w₀ hw₀ hj
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := h2 hl
  obtain ⟨ε, hε, hcl⟩ := clear_near hI (arm_of hI.2.2.2.1 a1 a2 a3 a4 a5) hj
  rcases hw₀ with h0 | h0
  · exact edge_zero hI (h1 hE' hl) (Or.inl ⟨rfl, rfl⟩) h0 hε hcl
  · exact edge_zero hI (h1 hE' hl) (Or.inr ⟨rfl, rfl⟩) h0 hε hcl

end IGBlueprint.Lib.N79_1Rul.Egz
