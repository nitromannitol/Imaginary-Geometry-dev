import IGBlueprint.Lib.N42_2FinChart
import IGBlueprint.Lib.N42_2_Centered
import IGBlueprint.Lib.N42_2_Kernel
import IGBlueprint.Lib.N5_2FinC

/-!
# Node 42.2: the words of the two launches have the same marks and heights

`match_steps`: two families of piecewise constant data that agree off a finite set in a common real
coordinate give words with the same genuine marks and the same heights in this coordinate.
`tip_match`: the word of the old path and the word of the tip chord, over the seen interval.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N42_1Fin

theorem withHeight_valid {b : Steps} (hb : b.valid) (u : ℝ) : (b.withHeight u).valid := by
  intro x hx
  filter_upwards [hb x hx] with z hz
  show b.value z + u = b.value x + u
  rw [hz]

section Match

variable {R : ℝ} {Q E : ℂ → ℂ}

theorem sym_tendsto (hQ : Sym R Q) {x : ℝ} (hx : |x| < R) :
    Tendsto (fun z : ℝ => (Q z).re) (𝓝[<] x) (𝓝[<] (Q x).re) ∧
      Tendsto (fun z : ℝ => (Q z).re) (𝓝[>] x) (𝓝[>] (Q x).re) := by
  have hO : IsOpen {x : ℝ | |x| < R} := isOpen_lt continuous_abs continuous_const
  have hc : ContinuousAt (fun z : ℝ => (Q z).re) x := by
    have h1 : ContinuousAt Q (x : ℂ) :=
      hQ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (Sym.mem_ball_real.2 hx))
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (f := fun z : ℝ => (z : ℂ)) h1 Complex.continuous_ofReal.continuousAt)
  constructor
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hx), self_mem_nhdsWithin] with z hz hzx
    exact hQ.strictMono hz hx hzx
  · refine tendsto_nhdsWithin_iff.2 ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hx), self_mem_nhdsWithin] with z hz hzx
    exact hQ.strictMono hx hz hzx

theorem sym_re_zero (hQ : Sym R Q) {x : ℝ} (hx : |x| < R) (h : (Q x).re = 0) : x = 0 := by
  have h1 : Q x = Q 0 := by rw [hQ.real_eq hx, h, hQ.zero, Complex.ofReal_zero]
  exact Complex.ofReal_eq_zero.1 (hQ.inj (Sym.mem_ball_real.2 hx) (mem_ball_self hQ.pos) h1)

theorem finite_near {F : Set ℝ} (hF : F.Finite) (x : ℝ) : ∀ᶠ z in 𝓝[≠] x, z ∉ F := by
  have h1 : IsClosed (F \ {x}) := (hF.subset sdiff_subset).isClosed
  filter_upwards [nhdsWithin_le_nhds (h1.isOpen_compl.mem_nhds fun h => h.2 rfl),
    self_mem_nhdsWithin] with z hz hzx hzF
  exact hz ⟨hzF, hzx⟩

/-- **Words over a common real coordinate.** -/
theorem match_steps {b' e : Steps} (hb : b'.valid) (he : e.valid) (hQ : Sym R Q) (hE : Sym R E)
    {F : Set ℝ} (hF : F.Finite)
    (h : ∀ x : ℝ, |x| < R → x ≠ 0 → x ∉ F → b'.value (Q x).re = e.value (E x).re) {K : ℝ}
    (hK : 0 < K) {x : ℝ} (hx : |x| < R) :
    ((Q x).re ∈ (b'.word K 0 0).marks ↔ (E x).re ∈ (e.word K 0 0).marks) ∧
      ((Q x).re ∉ (b'.word K 0 0).marks →
        (b'.word K 0 0).heights K (Q x).re = (e.word K 0 0).heights K (E x).re) := by
  rw [word_marks hb, word_marks he]
  have hO : IsOpen {x : ℝ | |x| < R} := isOpen_lt continuous_abs continuous_const
  rcases eq_or_ne x 0 with h0 | h0
  · have e1 : (Q x).re = 0 := by rw [h0, Complex.ofReal_zero, hQ.zero, Complex.zero_re]
    have e2 : (E x).re = 0 := by rw [h0, Complex.ofReal_zero, hE.zero, Complex.zero_re]
    exact ⟨iff_of_true (Or.inl e1) (Or.inl e2), fun h' => absurd (Or.inl e1) h'⟩
  have q0 : (Q x).re ≠ 0 := fun h' => h0 (sym_re_zero hQ hx h')
  have e0 : (E x).re ≠ 0 := fun h' => h0 (sym_re_zero hE hx h')
  have hgood : ∀ᶠ z : ℝ in 𝓝[≠] x, b'.value (Q z).re = e.value (E z).re := by
    filter_upwards [finite_near hF x, nhdsWithin_le_nhds (hO.mem_nhds hx),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with z hz1 hz2 hz3
    exact h z hz2 hz3 hz1
  have hL : limL b'.value (Q x).re = limL e.value (E x).re := by
    obtain ⟨z, h1, h2, h3⟩ := (((sym_tendsto hQ hx).1.eventually (eventually_limL hb _)).and
      (((sym_tendsto hE hx).1.eventually (eventually_limL he _)).and
        (hgood.filter_mono (nhdsWithin_mono x fun z hz => ne_of_lt hz)))).exists
    rw [← h1.2, ← h2.2, h3]
  have hR : limR b'.value (Q x).re = limR e.value (E x).re := by
    obtain ⟨z, h1, h2, h3⟩ := (((sym_tendsto hQ hx).2.eventually (eventually_limR hb _)).and
      (((sym_tendsto hE hx).2.eventually (eventually_limR he _)).and
        (hgood.filter_mono (nhdsWithin_mono x fun z hz => ne_of_gt hz)))).exists
    rw [← h1.2, ← h2.2, h3]
  simp only [add_zero, hL, hR]
  have hiff : ((Q x).re = 0 ∨ limL e.value (E x).re ≠ limR e.value (E x).re) ↔
      ((E x).re = 0 ∨ limL e.value (E x).re ≠ limR e.value (E x).re) := by simp [q0, e0]
  refine ⟨hiff, fun hn => ?_⟩
  have hn' := fun h' => hn (hiff.2 h')
  rw [word_heights hK hb 0 0 (by rw [word_marks hb]; simpa only [add_zero, hL, hR] using hn),
    word_heights hK he 0 0 (by rw [word_marks he]; simpa only [add_zero] using hn')]
  simp only [add_zero, hR]

end Match

variable {K : ℝ} {b : Steps} {u : BoundaryPlan} {f : SphereMap} {q : Curve} {w : Word} {l : ℝ}

/-- **The word of the old path and the word of the tip chord, over the seen interval.** -/
theorem tip_match (hFit : Fit (dual K) b u f q w l) (hb : b.valid) (hK : 0 < K) {R : ℝ}
    {Q E : ℂ → ℂ} (hQ : Sym R Q) (hE : Sym R E)
    (hinv : ∀ x : ℝ, |x| < R → inv422 f (pt (E x)) = pt (Q x))
    (hvis : ∀ x : ℝ, |x| < R → x ≠ 0 → Vis422 f q (E x).re) {x : ℝ} (hx : |x| < R) :
    ((Q x).re ∈ (b.innerWord K).marks ↔ (E x).re ∈ (innerOf K (l, w)).marks) ∧
      ((Q x).re ∉ (b.innerWord K).marks →
        (b.innerWord K).heights K (Q x).re = (innerOf K (l, w)).heights K (E x).re) := by
  obtain ⟨S, hS, hSv⟩ := hFit.vis
  have hinj : InjOn (fun x : ℝ => -(E x).re⁻¹) {x : ℝ | |x| < R} := fun x hx y hy he =>
    hE.strictMono.injOn hx hy (inv_injective (neg_injective he))
  refine match_steps (exchange_valid422 _ _ hb)
    (exchange_valid422 _ _ (withHeight_valid (wallData_valid422 (dual K) w) _)) hQ hE
    (F := {x : ℝ | |x| < R} ∩ (fun x : ℝ => -(E x).re⁻¹) ⁻¹' S) ?_ (fun x hx hx0 hxF => ?_) hK hx
  · refine Set.Finite.of_finite_image (hS.subset ?_) (hinj.mono inter_subset_left)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · have hv := hvis x hx hx0
    obtain ⟨s, hs⟩ := exists_side hv.1
    obtain ⟨y, hy, h1, h2, h3, h4⟩ := hv.value hFit.geo hs
    have e1 : (Q x).re = -y⁻¹ := by
      have h5 := hinv x hx
      rw [hE.real_eq hx, hQ.real_eq hx] at h5
      exact Complex.ofReal_injective (OnePoint.coe_injective (h5.symm.trans h3))
    have h6 := hSv s.opp _ (ray_inv hs) (fun h => hxF ⟨hx, h⟩) y h1 h2
    show -b.value (-(Q x).re⁻¹) + (if (Q x).re < 0 then -(π * chi (dual K)) else π * chi (dual K)) =
      -(w.heights (dual K) (-(E x).re⁻¹) + -l * chi (dual K)) +
        (if (E x).re < 0 then -(π * chi (dual K)) else π * chi (dual K))
    have h7 : (-y⁻¹ < 0) ↔ ((E x).re < 0) := by
      cases s
      · have a1 : 0 < (-1 : ℝ) * (E x).re := hs
        have a2 : 0 < (-1 : ℝ) * -y⁻¹ := h4
        exact iff_of_true (by linarith) (by linarith)
      · have a1 : 0 < (1 : ℝ) * (E x).re := hs
        have a2 : 0 < (1 : ℝ) * -y⁻¹ := h4
        exact iff_of_false (by linarith) (by linarith)
    rw [e1, inv_neg_inv, ← h6]
    simp only [h7]
    ring

end IGBlueprint.Lib.N42_2
