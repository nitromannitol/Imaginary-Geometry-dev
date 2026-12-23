import IGBlueprint.Lib.N72_7FinCcnLau
import IGBlueprint.Lib.N72_7FinCrtMov
import IGBlueprint.Lib.N47_3FinHat
import IGBlueprint.Lib.N62_7FinGeo

/-!
# Node 72.7, `CcpNear`: the second case, both walks begin along the negative line

`dead_line`: if the reading just left of `0` is at most `-2` and there is no change on `(y, 0)`, the walk begins with the segment from `0` to `y`. `dead_beg`, `dead_start`: so if
the reading of `h` is at most `-2`, the constant curve from `0` to `-1` begins both walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Ccn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N69_4Fin (ini_turn')

variable {p : ConeProfile} {h ρ τ k θ : ℝ} {w : Word} {b : Steps} {s : Side}

/-- **A sum from the readings just beyond** (the other bound; after `Acn.cum_gt`). -/
theorem cum_le (hk : 0 < k) {w : Word} (hw : w.ordered) {S : Set ℝ} (hS : S.Finite) (hh : ∀ y ∉ S, b.value y + θ * chi k = w.heights k y)
    (h : ∀ᶠ z in 𝓝[>] (0:ℝ), b.reading k θ s (s.sign * z) ≤ -2) : w.cum s 0 ≤ -2 := by
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' (S ∪ w.marks)).Finite := by
    refine (hS.union ?_).preimage fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
    rw [← N7_1H.coe_marksF]; exact Finset.finite_toSet _
  obtain ⟨z, h1, h2, h3, h4⟩ := ((N7_3Fin.cum_right_cont hw s 0).and ((N8_2Fin.ne_of_finite hfin 0).and
    ((show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioi (0:ℝ) from self_mem_nhdsWithin).and h))).exists
  have hz : 0 < z := h3
  have hray : s.sign * z ∈ s.ray := by
    show 0 < s.sign * (s.sign * z)
    rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hz
  have e1 := N42_1Fin.heights_cum (k := k) hw hray fun h => h2 (Or.inr h)
  have hab : |s.sign * z| = z := by cases s <;> simp [Side.sign, abs_of_pos hz]
  rw [hab, h1, ← hh _ fun h => h2 (Or.inl h)] at e1
  have hl := lam_pos hk
  unfold Steps.reading at h4
  rw [e1, ← mul_assoc, ← mul_assoc, N7_3Fin.sign_sq, one_mul, mul_div_cancel_left₀ _ hl.ne'] at h4
  linarith

/-- **The walk begins along the negative line.** -/
theorem dead_line (hk : flowing k) (hb : b.valid) (hV : BoundaryPlan.valid [foreverTurn θ .left]) (hp : b.permits k [foreverTurn θ .left])
    (h : ∀ᶠ z in 𝓝[>] (0:ℝ), b.reading k θ .left (Side.left.sign * z) ≤ -2) {y : ℝ} (hy : y < 0) (hc : ∀ x ∈ Ioo y 0, x ∉ b.changes) :
    ∀ᵐ g ∂b.law, (linePiece 0 y).Prefix (Outward.result k b [foreverTurn θ .left] g).state.past := by
  filter_upwards [ae_path hk hb hV hp] with g hP
  set c := Outward.initial k b g with hcd
  set i := foreverTurn θ .left with hi
  have ho := turnW_ordered (k := k) (N5_2.word_ordered b k 0 0) θ
  have hcum : (c.state.turn k i.θ).cum .left 0 ≤ -2 := by
    rw [ini_turn']
    obtain ⟨S, hS, h2⟩ := N33_1FinBd.word_heights hk.1 hb
    refine cum_le hk.1 ho (hS.insert 0) (fun y hy => ?_) h
    rw [mem_insert_iff, not_or] at hy
    rw [show (foreverTurn θ .left).θ = θ from rfl, turnW_heights hk.1 _ _ hy.1, h2 y hy.2]
  have hne : ¬ c.ended [i] := by
    rintro (h | h)
    · exact Bool.false_ne_true h
    · exact absurd (show 1 ≤ 0 from h) (by norm_num)
  have hr : ¬ c.state.runs k i.θ := fun h3 => absurd ((ready_iff.1 h3.2).2 .left) (not_lt.2 hcum)
  have hs1 : Outward.atStage k b [i] g 1 = c.goAlong k i := (atStage_succ 0).trans (step_walk hne rfl hr)
  have hsd : wside c k i = .left := N47_2Fin.Wal.side_of_dead hcum
  have hlen : ENNReal.ofReal (-y) ≤ wtime c k i := by
    refine le_min le_top (le_sInf ?_)
    rw [hsd]
    rintro _ ⟨x, ⟨⟨q, hq⟩, hx⟩, rfl⟩
    have hx0 : x < 0 := by have : 0 < Side.left.sign * x := hx; simp only [Side.sign] at this; linarith
    have hs : x ∈ (b.word k 0 0).sites .left := by
      rw [ini_turn'] at hq
      rcases List.mem_cons.1 (show (x, q) ∈ (0, _) :: (b.word k 0 0).left from hq) with e | e
      · exact absurd (Prod.mk.inj e).1 hx0.ne
      · exact ⟨q, e⟩
    rcases N5_2Fin.mem_sites_word.1 hs with e | ⟨-, -, e⟩
    · exact absurd e hx0.ne
    · rw [add_zero] at e
      have h5 : x ≤ y := by by_contra! h6; exact hc x ⟨h6, hx0⟩ e
      show ENNReal.ofReal (-y) ≤ ENNReal.ofReal |x|
      rw [abs_of_neg hx0]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have htr : c.state.chart = id := N42_1Fin.translate_zero
  have hpast : c.state.past = Curve.const (realPt 0) := rfl
  have h3 : (linePiece 0 y).Prefix (c.goAlong k i).state.past := by
    rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
    · rw [walk_fin ht]
      show (linePiece 0 y).Prefix (c.state.past.join ((linePiece 0 (wend c k i)).map c.state.chart))
      rw [htr, N1_1.map_id, hpast, ← line_start 0 (wend c k i), N7_4Fin.const_join_all]
      refine N47_3Fin.line_mono (s := .left) (by simp only [Side.sign]; linarith) ?_
      have h6 : -y ≤ (wtime c k i).toReal := (ENNReal.ofReal_le_iff_le_toReal ht.ne).1 hlen
      unfold wend; rw [hsd]; simp only [Side.sign]; linarith
    · rw [walk_top ht]
      show (linePiece 0 y).Prefix (c.state.past.join ((alongRay (wside c k i)).map c.state.chart))
      have e : (alongRay .left).start = realPt 0 := (N14_1.alongRay_start _).trans N7_3Fin.realPt_zero.symm
      rw [htr, N1_1.map_id, hpast, hsd, ← e, N7_4Fin.const_join_all]
      exact N47_3Fin.line_pre (by simp only [Side.sign]; linarith)
  rw [← hs1] at h3
  rw [result_eq hk hV.2.2 hP]
  exact StrongMarkov.prefix_trans h3 (N47_3Fin.run_pre hk hP (by unfold bound; omega))

/-! ### The segment in the chart -/

/-- The constant map to the segment. -/
def seg (_ : Fld mw) : Curve := linePiece 0 (-1)

theorem seg_sub : (linePiece 0 (-1)).trace ⊆ pt '' cdisk 1 := by
  rw [N62_7Fin.Slit.line_trace]
  rintro _ ⟨x, hx, rfl⟩
  rw [uIcc_of_ge (by norm_num : (-1:ℝ) ≤ 0)] at hx
  exact ⟨(x : ℂ), ⟨(Complex.ofReal_im x).ge, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.2 ⟨hx.1, by linarith [hx.2]⟩⟩, rfl⟩

theorem seg_out : ¬ (linePiece 0 (-1)).trace ⊆ pt '' ball 0 1 := fun h => by
  have h1 : realPt (-1) ∈ (linePiece 0 (-1)).trace := by rw [N62_7Fin.Slit.line_trace]; exact ⟨-1, right_mem_uIcc, rfl⟩
  obtain ⟨z, hz, e⟩ := h h1
  rw [OnePoint.coe_injective e, mem_ball_zero_iff] at hz
  norm_num at hz

/-- The end of the segment in the coordinate of the chord. -/
def u1 (ρ τ : ℝ) : ℝ := (ct4 ρ τ ((-1 : ℝ) : ℂ)).re

theorem ct_mono (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : StrictMonoOn (fun x : ℝ => (ct4 ρ τ x).re) (Icc (-1) 0) :=
  (ct4_sym h0 h1 hτ).strictMono.mono fun x hx => (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩ : |x| < 4)

theorem ct_contR (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : ContinuousOn (fun x : ℝ => (ct4 ρ τ x).re) (Icc (-1) 0) :=
  Complex.continuous_re.comp_continuousOn ((ct4_sym h0 h1 hτ).diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx =>
    (Sym.mem_ball_real (R := 4)).2 (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))

theorem ct_re0 (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : (ct4 ρ τ ((0:ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, (ct4_sym h0 h1 hτ).zero, Complex.zero_re]

theorem u1_neg (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : u1 ρ τ < 0 := (sym_sign (ct4_sym h0 h1 hτ) (by norm_num)).2 (by norm_num)

theorem seg_map (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : (linePiece 0 (-1)).map (kc ρ τ) = linePiece 0 (u1 ρ τ) := by
  have hI : uIcc (0:ℝ) (-1) = Icc (-1) 0 := uIcc_of_ge (by norm_num)
  have h := N63_6Fin.line_map (Φ := kc ρ τ) (Ψ := id) (n := fun x : ℝ => (ct4 ρ τ x).re) (P := 0) (σ := 1) (x := 0) (y := -1) (by norm_num)
    (by rw [hI]; exact ct_mono h0 h1 hτ) (by rw [hI]; exact ct_contR h0 h1 hτ)
    ((kc_cont h0 h1 hτ).mono (by rintro _ ⟨x, -, rfl⟩; exact N4_5.pt_mem_closure_half (Complex.ofReal_im x).ge)) continuousOn_id
    (fun u hu => by
      rw [hI] at hu
      have h4 : |u| < 4 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h3 : kc ρ τ (pt (u : ℂ)) = pt (ct4 ρ τ u) := kc_ct (Complex.ofReal_im u).ge (by rw [Complex.norm_real]; exact h4)
      rw [zero_add, one_mul]
      exact h3.trans (congrArg pt ((ct4_sym h0 h1 hτ).real_eq h4)))
  rw [h, N1_1.map_id]
  simp only [zero_add, one_mul]
  rw [ct_re0 h0 h1 hτ]; rfl

/-! ### The two walks -/

/-- The reading of `h` for the left bank is at most `-2`. -/
def Dead (k h : ℝ) : Prop := -1 + Side.left.sign * (h + π / 2 * chi k) / lam k ≤ -2

theorem dead_read (hD : Dead k h) {z : ℝ} (hz : 0 < z) : (cornerSteps k h).reading k Side.left.θ .left (Side.left.sign * z) ≤ -2 := by
  unfold Steps.reading
  rw [left_θ, show (cornerSteps k h).value (Side.left.sign * z) = h from ite_eq_left (by simp only [Side.sign]; linarith)]; exact hD

theorem dead_beg (hK : 4 < p.K) (hD : Dead (dual p.K) h) (h0 : 0 < ρ) (h1 : ρ < 1) (hw : w.legal) (hC : CorClean p h w ρ τ) (c₀ : ℝ) :
    ∀ᵐ g ∂w.field p.K, ((w, τ), g) ∈ Beg p.K c₀ ρ seg := by
  have hk := N47_2Fin.dual_flowing hK
  have hpm : (w.outerSteps p.K).permits (dual p.K) [foreverTurn Side.left.θ .left] := N47_2Fin.permits_mono (outer_permits' hK hw) (N47_2Fin.side_sub .left)
  have a1 := dead_line hk (N47_2Fin.outerSteps_valid p.K w) (N47_2Fin.side_valid .left) hpm (y := u1 ρ τ) (by
      filter_upwards [near_zero h0 h1 hC .left, self_mem_nhdsWithin] with z h2 h3
      have := dead_read hD h3
      unfold Steps.reading at this ⊢
      rwa [h2]) (u1_neg h0 h1 hC.1) (fun x hx => by
      have h3 := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 0) (ct_contR h0 h1 hC.1)
      obtain ⟨s, hs, e⟩ := h3 (show x ∈ Ioo (ct4 ρ τ ((-1:ℝ) : ℂ)).re (ct4 ρ τ ((0:ℝ) : ℂ)).re by rw [ct_re0 h0 h1 hC.1]; exact hx)
      rw [← e]
      exact (near_value h0 h1 hC (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) hs.2.ne).1)
  rw [← N56_9Fin.out_law] at a1
  filter_upwards [ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable a1] with g hg hτ
  refine ⟨?_, ?_⟩
  · refine (seg_sub.trans ?_ : (linePiece 0 (-1)).trace ⊆ _)
    rintro _ ⟨z, hz, rfl⟩
    exact N4_5.pt_mem_closure_half hz.1
  · show ((linePiece 0 (-1)).map (kc ρ τ)).Prefix _
    rw [seg_map h0 h1 hτ]; exact hg

theorem dead_start (hk : flowing k) (hD : Dead k h) (hP : (cornerSteps k h).permits k [foreverTurn Side.left.θ .left]) :
    ∀ᵐ g ∂(cornerSteps k h).law, Start (linePiece 0 (-1)) (cornerWalk k h g) := by
  filter_upwards [dead_line hk corner_valid (N47_2Fin.side_valid .left) hP (by filter_upwards [self_mem_nhdsWithin] with z hz using dead_read hD hz) (y := -1) (by norm_num)
    (fun x hx e => hx.2.ne (Finset.mem_singleton.1 e))] with g hg
  have ew : (Outward.result k (cornerSteps k h) [foreverTurn Side.left.θ .left] g).state.past = cornerWalk k h g := by rw [left_θ]; rfl
  rw [ew] at hg
  exact ⟨seg_sub, hg, seg_out, (N43_4Fin.prefix_start hg).symm.trans (N47_3Fin.line_beg _)⟩

end IGBlueprint.Lib.N72_7Fin.Ccn
