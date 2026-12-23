import IGBlueprint.Lib.N47_2FinSliOff
import IGBlueprint.Lib.N7_4FinYCG
import IGBlueprint.Lib.N7_4FinZSB
import IGBlueprint.Lib.N8_4FinRel

/-!
# Node 72.5, one program and its restart: walks along the boundary

The run of a turn which is held for ever, from any state. `walk_far`: from a state whose word is not ready the run walks along the boundary up to the
first point where the partial sum is above the threshold, however many marks without a jump it meets. The result depends on the heights only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_4Fin (Aeq sgn_fin line_join)

variable {k : ℝ} {w w' : Word} {σ s : Side}

/-- The partial sums are read from the heights. -/
theorem cum_near (hk : 0 < k) (hw : w.ordered) {f : ℝ → ℝ} (h : Aeq (w.heights k) f) (σ : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ z in 𝓝[>] r, w.cum σ r = -1 + σ.sign * f (σ.sign * z) / lam k := by
  obtain ⟨S, hS, h⟩ := h
  filter_upwards [sgn_fin σ 0 r (hS.union (N5_2Fin.finite_marks w)), N7_3Fin.cum_right_cont hw σ r, self_mem_nhdsWithin] with z hz hc hzr
  rw [add_zero, mem_union, not_or] at hz
  have hz0 : 0 < z := lt_of_le_of_lt hr hzr
  have hx : σ.sign * z ∈ σ.ray := by
    show 0 < σ.sign * (σ.sign * z); rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hz0
  have h1 := cum_heights hk hw hx hz.2
  have h2 : |σ.sign * z| = z := by cases σ <;> simp [Side.sign, abs_of_pos hz0]
  rw [h2] at h1
  rw [← hc, h1, h _ hz.1]

theorem cum_aeq (hk : 0 < k) (hw : w.ordered) (hw' : w'.ordered) (h : Aeq (w.heights k) (w'.heights k)) (σ : Side) {r : ℝ} (hr : 0 ≤ r) :
    w.cum σ r = w'.cum σ r := by
  obtain ⟨z, h1, h2⟩ := ((cum_near hk hw h σ hr).and (cum_near hk hw' (Aeq.refl _) σ hr)).exists
  rw [h1, h2]

theorem root_aeq (hk : 0 < k) (w : Word) (y : ℝ) : Aeq ((w.atNewRoot k y).heights k) fun x => w.heights k (x + y) := N8_4Fin.heights_root hk w y

theorem root_ordered (w : Word) (y : ℝ) : (w.atNewRoot k y).ordered := N5_2.word_ordered _ _ _ _

theorem turn_aeq (hk : 0 < k) (w : Word) (δ : ℝ) : Aeq ((turnW k w δ).heights k) fun x => w.heights k x + δ * chi k :=
  ⟨{0}, finite_singleton 0, fun _ hx => turnW_heights hk w δ hx⟩

/-- Partial sums seen from a new root on the side `s`: beyond the root, and behind it. -/
theorem root_sums (hk : 0 < k) (hw : w.ordered) (hw' : w'.ordered) {y : ℝ} (hy : 0 < s.sign * y)
    (h : Aeq (w'.heights k) fun x => w.heights k (x + y)) {R : ℝ} (hR : R < s.sign * y) (hR0 : 0 ≤ R)
    (hf : ∀ r, R ≤ r → r < s.sign * y → w.cum s r ≤ -2) :
    (∀ r, 0 ≤ r → w'.cum s r = w.cum s (r + s.sign * y)) ∧ 0 ≤ w'.cum s.opp 0 := by
  constructor
  · intro r hr
    have h1 := cum_near hk hw' h s hr
    have h2 := cum_near hk hw (Aeq.refl _) s (add_nonneg hr hy.le)
    have t0 : Tendsto (fun z : ℝ => z + s.sign * y) (𝓝[>] r) (𝓝[>] (r + s.sign * y)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto r).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz
        have : r < z := hz
        show r + s.sign * y < z + s.sign * y
        linarith⟩
    obtain ⟨z, h3, h4⟩ := (h1.and (t0.eventually h2)).exists
    rw [h3, h4]
    congr 4
    rw [mul_add, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  · have h1 := cum_near hk hw' h s.opp le_rfl
    obtain ⟨S, hS, -⟩ := h
    have h2 := sgn_fin s.opp y 0 (N5_2Fin.finite_marks w)
    have h3 : ∀ᶠ z in 𝓝[>] (0 : ℝ), z < s.sign * y - R := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    obtain ⟨z, h4, h5, h6, h7⟩ := (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
    have hz0 : 0 < z := h7
    have e1 : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]
    have e2 : s.sign * (s.opp.sign * z + y) = s.sign * y - z := by
      rw [e1]; have := N7_3Fin.sign_sq s; linear_combination (-z) * this
    have hx : s.opp.sign * z + y ∈ s.ray := by show 0 < s.sign * _; rw [e2]; linarith
    have h8 := cum_heights hk hw hx h5
    have h9 : |s.opp.sign * z + y| = s.sign * y - z := by rw [abs_ray hx, e2]
    rw [h9] at h8
    have h10 := hf (s.sign * y - z) (by linarith) (by linarith)
    rw [h8] at h10
    rw [h4]
    generalize w.heights k (s.opp.sign * z + y) = G at h10 ⊢
    rw [e1, neg_mul, neg_div]
    linarith

/-- The number of marks in front of a word. -/
def frt (s : Side) (w : Word) : ℕ := (w.breaks.filter fun x => 0 < s.sign * x).card

theorem root_breaks (w : Word) (y : ℝ) {x : ℝ} (hx : x ∈ (w.atNewRoot k y).breaks) (h0 : x ≠ 0) : x + y ∈ w.breaks := by
  rw [N8_2Fin.breaks_eq, ← Finset.mem_coe, N7_1H.coe_marksF] at hx
  have h1 := (N5_2Fin.word_marks (b := ⟨w.heights k, w.breaks⟩) (N7_3Fin.breaks_valid w k) k y 0 x).1 hx
  by_contra hn
  have h2 := N5_2Fin.lim_eq_of_notMem (b := ⟨w.heights k, w.breaks⟩) (N7_3Fin.breaks_valid w k) hn
  exact h1.resolve_left h0 (h2.1.trans h2.2.symm)

theorem frt_lt {y : ℝ} (hy : 0 < s.sign * y) (hm : y ∈ w.breaks) : frt s (w.atNewRoot k y) < frt s w := by
  unfold frt
  refine lt_of_le_of_lt (Finset.card_le_card_of_injOn (t := (w.breaks.filter fun x => 0 < s.sign * x).erase y) (fun x => x + y) (fun x hx => ?_)
    fun a _ b _ h => add_right_cancel h) (Finset.card_erase_lt_of_mem (Finset.mem_filter.2 ⟨hm, hy⟩))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
  have h0 : x ≠ 0 := fun e => by rw [e, mul_zero] at h2; exact lt_irrefl _ h2
  refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => h0 (by linarith), Finset.mem_filter.2 ⟨root_breaks w y h1 h0, ?_⟩⟩)
  rw [mul_add]; linarith

theorem sites_breaks {x : ℝ} (hx : x ∈ w.sites s) : x ∈ w.breaks := by
  obtain ⟨b, hb⟩ := hx
  refine Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨(x, b), List.mem_append.2 ?_, rfl⟩))
  cases s
  · exact Or.inl hb
  · exact Or.inr hb

/-- Another turn does not add a mark in front. -/
theorem frt_turn (w : Word) (δ : ℝ) : frt s (turnW k w δ) = frt s w := by
  have h1 : (turnW k w δ).breaks = w.breaks := by
    refine Finset.coe_injective ?_
    rw [N8_2Fin.breaks_eq, N8_2Fin.breaks_eq, N7_1H.coe_marksF, N7_1H.coe_marksF, turnW_marks]
  unfold frt; rw [h1]

/-- Moves of the half-plane compose. -/
theorem move_move (y z : ℝ) (h : HField) : pullAdd hWin (fun u => u + (z : ℂ)) (fun _ => 0) (pullAdd hWin (fun u => u + (y : ℂ)) (fun _ => 0) h) =
    pullAdd hWin (fun u => u + ((y + z : ℝ) : ℂ)) (fun _ => 0) h := by
  have hd : ∀ y : ℝ, DifferentiableOn ℂ (fun u : ℂ => u + (y : ℂ)) (points hWin) := fun y => (differentiable_id.add_const _).differentiableOn
  have hi : ∀ y : ℝ, InjOn (fun u : ℂ => u + (y : ℂ)) (points hWin) := fun y => (add_left_injective _).injOn
  have hm : ∀ y : ℝ, MapsTo (fun u : ℂ => u + (y : ℂ)) (points hWin) (points hWin) := fun y u hu => by
    have hu' : 0 < u.im := hu
    show 0 < (u + (y : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hu'
  rw [N4_6FieldCompose.pullAdd_comp (hd y) (hi y) (hm y) continuousOn_const (hd z) (hi z) (hm z) continuousOn_const]
  refine N14_1.pullAdd_congrOn (fun u _ => ?_) (fun u _ => add_zero _) h
  show u + (z : ℂ) + (y : ℂ) = u + ((y + z : ℝ) : ℂ)
  push_cast; ring

theorem trans_trans (y z : ℝ) : translate (y : ℂ) ∘ translate (z : ℂ) = translate ((y + z : ℝ) : ℂ) := by
  funext p
  induction p using OnePoint.rec with
  | infty => rfl
  | coe u => exact congrArg pt (show u + (z : ℂ) + (y : ℂ) = u + ((y + z : ℝ) : ℂ) by push_cast; ring)

/-- A ray is a segment and the ray from its end. -/
theorem ray_line {y : ℝ} (hy : 0 < s.sign * y) : (linePiece 0 y).join ((alongRay s).map (translate (y : ℂ))) = alongRay s := by
  obtain ⟨h1, h2, h3, h4⟩ := N7_4Fin.ray_join (s := s) hy (N7_3Fin.alongRay_simple s) (N7_4Fin.alongRay_start s) (by
    rw [N7_3Fin.alongRay_trace])
  refine N9_4Fin.simple_eq h1 (N7_3Fin.alongRay_simple s) ?_ (h2.trans (N7_4Fin.alongRay_start s).symm) ?_
  · rw [h4, N7_3Fin.alongRay_trace]
    ext p
    constructor
    · rintro (⟨x, ⟨a, -⟩, rfl⟩ | ⟨q, hq | ⟨x, hx, rfl⟩, rfl⟩)
      · exact Or.inr ⟨x, a, rfl⟩
      · rw [hq]; exact Or.inl rfl
      · refine Or.inr ⟨x + y, ?_, (N7_3Fin.translate_realPt y x).symm⟩
        have hx' : 0 ≤ s.sign * x := hx
        show 0 ≤ s.sign * (x + y); rw [mul_add]; linarith
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inr ⟨pole, Or.inl rfl, rfl⟩
      · have hx' : 0 ≤ s.sign * x := hx
        rcases le_total (s.sign * x) (s.sign * y) with h | h
        · exact Or.inl ⟨x, ⟨hx', h⟩, rfl⟩
        · refine Or.inr ⟨realPt (x - y), Or.inr ⟨x - y, ?_, rfl⟩, by rw [N7_3Fin.translate_realPt, sub_add_cancel]⟩
          show 0 ≤ s.sign * (x - y); rw [mul_sub]; linarith
  · rw [h3, (N7_3Fin.last_alongRay s).fin]; rfl

end IGBlueprint.Lib.N72_5Fin
