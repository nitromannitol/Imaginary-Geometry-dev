import IGBlueprint.Lib.N79_1FedPckStp
import IGBlueprint.Lib.N79_1CloTwo
import IGBlueprint.Lib.N79_1CovEqv
import IGBlueprint.Lib.N79_1Edges

/-!
# Node 79.1, the pocket theorem: from constant data to data constant near a point

`loc_equiv`: two half-plane fields whose data agree on an interval have equivalent laws in a smaller half disc. `ae_loc`: when the data are a constant between the critical
heights on an interval, the lines stopped at the exit from a smaller half disc have gates, as for constant data; both are read from the field in the half disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1Edge (halfBall)
open IGBlueprint.Lib.N62_6Fin.Qk (legal_two)

variable {k θ C₁ v r ρ c ε : ℝ} {b b' : Steps}

/-- The half disc as a window. -/
def hdW (c ε : ℝ) : Window := win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}

theorem hdW_open (c ε : ℝ) : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)

theorem hdW_points (c ε : ℝ) : points (hdW c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} := (hdW_open c ε).interior_eq

theorem hdW_le (c ε : ℝ) : hdW c ε ≤ hWin := fun z hz => by
  have h : z ∈ points (hdW c ε) := hz
  rw [hdW_points] at h; exact h.1

theorem hdW_eq (c ε : ℝ) : hdW c ε = halfBall (-c) ε := by
  refine TopologicalSpace.Opens.ext ?_
  show points (hdW c ε) = ball ((-c : ℝ) : ℂ) ε ∩ H
  rw [hdW_points]
  ext ζ
  rw [mem_inter_iff, mem_ball, dist_eq_norm, Complex.ofReal_neg, sub_neg_eq_add, and_comm]
  rfl

/-- **Local equivalence of two half-plane fields.** -/
theorem loc_equiv (hb : b.valid) (hb' : b'.valid) (hε : 0 < ε) (hερ : ε < ρ)
    (h : ∀ y : ℝ, |y + c| < ρ → y ∉ b.changes → y ∉ b'.changes → b.value y = b'.value y) :
    Equivalent (b.law.map (restrictField (hdW c ε))) (b'.law.map (restrictField (hdW c ε))) := by
  obtain ⟨hA, ⟨B, hB⟩, hAl⟩ := N25_6Fin.mean_spec hb
  obtain ⟨hA', ⟨B', hB'⟩, hAl'⟩ := N25_6Fin.mean_spec hb'
  have hin : ∀ z ∈ points (halfBall (-c) ρ), 0 < z.im := fun z hz => hz.2
  have key := N79_1Edge.equivalent_halfBall (x := -c) (ρ := ρ) (ε := ε) (σ := 0) (U := hWin) (m := b.mean) (M := b'.mean) (a := fun _ => 0) (f := id)
    hε hερ (b.changes.finite_toSet.union b'.changes.finite_toSet) N6_4Fin.greenian_hWin hA differentiableOn_id (injOn_id _) (fun z hz => hin z hz)
    (fun z _ => InnerProductSpace.harmonicAt_const _) hA' ?_ ?_ ?_
  · rw [hdW_eq]
    have e : (coordField (U := hWin) (halfBall (-c) ε) id (fun _ => 0) 0) = restrictField (halfBall (-c) ε) := by
      funext h
      rw [← N21_2.pullAdd_id_restrict (hdW_eq c ε ▸ hdW_le c ε)]
      unfold coordField
      congr 1
      funext z; simp
    rw [e] at key
    exact key
  · intro t _ K hK hKc
    have h2 : (t:ℂ) ∉ K := fun h => by
      have : 0 < ((t:ℂ)).im := hK h
      rw [Complex.ofReal_im] at this; exact lt_irrefl _ this
    exact mem_nhdsWithin_of_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds h2)
  · refine ⟨B + B', fun z hz => ?_⟩
    rw [zero_mul, sub_zero]
    exact (abs_sub _ _).trans (add_le_add (hB _ (hin z hz)) (hB' _ (hin z hz)))
  · intro t ht htF
    rw [mem_union, not_or] at htF
    have h3 := (hAl _ htF.1).sub (hAl' _ htF.2)
    rw [h t (by rwa [sub_neg_eq_add] at ht) htF.1 htF.2, sub_self] at h3
    refine h3.congr fun z => ?_
    simp

/-- `two_readers` in the notation of this file. -/
theorem readers (hk : flowing k) (hb : b.valid) (hb' : b'.valid) (x : ℝ) (hr : (b.word k x θ).ready) (hr' : (b'.word k x θ).ready) (hx : |x + c| < ε)
    (h : ∀ y : ℝ, |y + c| < ε → y ∉ b.changes → y ∉ b'.changes → b.value y = b'.value y) :
    ∃ F : Fld (hdW c ε) → Curve, (∀ᵐ g ∂b.law, F (restrictField (hdW c ε) g) = (b.line k x θ g).through (outD c ε)) ∧
      ∀ᵐ g ∂b'.law, F (restrictField (hdW c ε) g) = (b'.line k x θ g).through (outD c ε) := by
  obtain ⟨F, -, h1, h2⟩ := N79_1Clo.two_readers hk hb hb' x θ c ε hr hr' hx h
  exact ⟨F, h1, h2⟩

/-- The property as a property of the field in the half disc. -/
def LocF {ι : Type} {W : Window} (F₀ : Fld W → Curve) (F : ι → Fld W → Curve) (N : Set ℝ) (X : Fld W) : Prop := Loc (F₀ X) (fun i => F i X) N

/-- The limits at a point where the data are constant nearby. -/
theorem lims_const (hv : ∀ y : ℝ, |y - v| < ρ → y ∉ b.changes → b.value y = C₁) {x : ℝ} (hx : |x - v| < ρ) :
    ∀ᶠ y in 𝓝[≠] x, b.value y = C₁ := by
  have h1 : ∀ᶠ y in 𝓝 x, |y - v| < ρ := ((continuous_id.sub continuous_const).abs.tendsto x).eventually_lt_const hx
  have h2 : ∀ᶠ y in 𝓝[≠] x, y ∉ b.changes := by
    have := (b.changes.finite_toSet.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (x := x) (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with y h3 h4 h5
    exact h3 ⟨h5, h4⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, h2] with y h3 h4 using hv y h3 h4

/-- Words read where the data are a constant between the critical heights are ready. -/
theorem ready_near (hk : 0 < k) (hb : b.valid) {x : ℝ} (hC : |C₁ + θ * chi k| < lam k) (h : ∀ᶠ y in 𝓝[≠] x, b.value y = C₁) : (b.word k x θ).ready := by
  have h1 : N5_2Fin.limL b.value x = C₁ := N5_2Fin.limL_eq (nhdsWithin_mono _ (fun z hz => ne_of_lt hz) h)
  have h2 : N5_2Fin.limR b.value x = C₁ := N5_2Fin.limR_eq (nhdsWithin_mono _ (fun z hz => ne_of_gt hz) h)
  have hl : 0 < lam k := (abs_nonneg _).trans_lt hC
  refine N5_2Fin.ready_of_cum (N5_2.word_ordered b k x θ) fun s => ?_
  have h3 := N5_2Fin.cum_out hk hb x θ s le_rfl
  have h4 : N5_2Fin.outL b.value s (s.sign * 0 + x) = C₁ := by
    rw [mul_zero, zero_add]; cases s <;> simp [N5_2Fin.outL, Side.select, h1, h2]
  rw [h4] at h3
  obtain ⟨h5, h6⟩ := abs_lt.1 hC
  cases s <;> simp only [Side.sign] at h3 <;> by_contra hn <;> rw [not_lt] at hn <;> nlinarith

/-- **Gates of the stopped lines**, for data constant near `v`. -/
theorem ae_loc {ι : Type} [Countable ι] {e : ι → ℝ} (he : DenseRange e) (hk : flowing k) (hb : b.valid) (hC : |C₁ + θ * chi k| < lam k) (hr : 0 < r) (hrρ : r < ρ)
    (hv : ∀ y : ℝ, |y - v| < ρ → y ∉ b.changes → b.value y = C₁) {N : Set ℝ} (hN : volume N = 0) (heN : ∀ i, e i ∉ N) :
    ∀ᵐ h ∂b.law, Loc ((b.line k v θ h).through (outD (-v) r)) (fun i : {i // |e i + -v| < r} => (b.line k (e i) θ h).through (outD (-v) r)) N := by
  have hd := N62_6Fin.two_valid C₁ C₁
  have hP := HalfDiscLine.prob_steps hb
  have hP' := HalfDiscLine.prob_steps hd
  have hval : ∀ y : ℝ, |y + -v| < ρ → y ∉ (N62_6Fin.two C₁ C₁).changes → y ∉ b.changes → (N62_6Fin.two C₁ C₁).value y = b.value y := fun y h1 h2 h3 => by
    rw [hv y (by rwa [sub_eq_add_neg]) h3]
    show (if _ then _ else _) = _
    split_ifs <;> rfl
  have hrd : ∀ x : ℝ, |x + -v| < r → (b.word k x θ).ready := fun x hx => ready_near hk.1 hb hC (lims_const hv (by rw [sub_eq_add_neg]; exact hx.trans hrρ))
  have hrd' : ∀ x : ℝ, ((N62_6Fin.two C₁ C₁).word k x θ).ready := fun x => N5_2.ready_of_legal (legal_two hk.1 hC x)
  have hval' : ∀ y : ℝ, |y + -v| < r → y ∉ (N62_6Fin.two C₁ C₁).changes → y ∉ b.changes → (N62_6Fin.two C₁ C₁).value y = b.value y := fun y h1 => hval y (h1.trans hrρ)
  have hv0 : |v + -v| < r := by rw [add_neg_cancel, abs_zero]; exact hr
  obtain ⟨F₀, a1, a2⟩ := readers hk hd hb v (hrd' v) (hrd v hv0) hv0 hval'
  choose F b1 b2 using fun i : {i // |e i + -v| < r} => readers hk hd hb (e i) (hrd' _) (hrd _ i.2) i.2 hval'
  have h1 : ∀ᵐ g ∂(N62_6Fin.two C₁ C₁).law, LocF F₀ F N (restrictField (hdW (-v) r) g) := by
    filter_upwards [a1, ae_all_iff.2 b1, const_gates he hk hC v hN heN, ae_all_iff.2 fun i => N79Edges.ae_start_trace hk.1 hd (e i) θ] with g g1 g2 g3 g5
    have hM : ∀ i, ((N62_6Fin.two C₁ C₁).line k (e i) θ g).trace ⊆ closure half ∧ ((N62_6Fin.two C₁ C₁).line k (e i) θ g).run 0 = realPt (e i) :=
      fun i => ⟨(g5 i).2, (g5 i).1⟩
    unfold LocF
    rw [g1, show (fun i => F i (restrictField (hdW (-v) r) g)) = _ from funext g2]
    exact loc_stop (L := (N62_6Fin.two C₁ C₁).line k v θ g) (e := e) (M := fun i => (N62_6Fin.two C₁ C₁).line k (e i) θ g) (v := v) hM g3
  have hrm : Measurable (restrictField (hdW (-v) r) : HField → Fld (hdW (-v) r)) := N2_3R.measurable_restrictField (hdW_le _ _)
  have h2 : ∀ᵐ X ∂(N62_6Fin.two C₁ C₁).law.map (restrictField (hdW (-v) r)), LocF F₀ F N X := N79_1Angle.ae_map_of_ae hrm h1
  have h3 : ∀ᵐ g ∂b.law, LocF F₀ F N (restrictField (hdW (-v) r) g) := ae_of_ae_map hrm.aemeasurable ((loc_equiv hd hb hr hrρ hval).2.ae_le h2)
  filter_upwards [h3, a2, ae_all_iff.2 b2] with g g3 g1 g2
  unfold LocF at g3
  rw [g1, show (fun i => F i (restrictField (hdW (-v) r) g)) = _ from funext g2] at g3
  exact g3

end IGBlueprint.Lib.N79_1Fed
