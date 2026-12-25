import IGBlueprint.Laws
import IGBlueprint.Lib.N28_2FinCast

/-!
# Two functions which differ by a constant near a point

`Differs U x K K' V V' c` says with rational numbers only that `V - V'` tends to `c` at `x`, off two sets `K`, `K'`. It is a
measurable condition (`measurableSet_lineRel`). It follows from the limit (`differs_of_tendsto`). If it holds at the point
`x t` of a path, and `V - V'` tends to `d` at points `x m` with `m` as near to `t` as one likes, then `c = d` (`Differs.eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin

/-- Near `x`, at rational points of `U` off the two sets, the two functions differ by nearly `c`. -/
def Differs (U : Set ℂ) (x : ℂ) (K K' : Set (ℚ × ℚ)) (V V' : ℚ × ℚ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ z : ℚ × ℚ, ratC z ∈ U → z ∉ K → z ∉ K' → dist (ratC z) x < δ →
    |V z - V' z - c| ≤ ε

theorem exists_rat_mem {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) : ∃ z : ℚ × ℚ, ratC z ∈ O := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨q, ρ, h1, h2, -⟩ := exists_ratball hO hx (z := x + 1) (by simp)
  exact ⟨q, h2 (mem_ball_self h1)⟩

theorem Differs.congr {U : Set ℂ} {x : ℂ} {K K' : Set (ℚ × ℚ)} {V V' W W' : ℚ × ℚ → ℝ} {c : ℝ}
    (h : Differs U x K K' V V' c) (h1 : ∀ z, ratC z ∈ U → z ∉ K → V z = W z)
    (h2 : ∀ z, ratC z ∈ U → z ∉ K' → V' z = W' z) : Differs U x K K' W W' c := fun ε hε => by
  obtain ⟨δ, hδ, h3⟩ := h ε hε
  refine ⟨δ, hδ, fun z hz hK hK' hd => ?_⟩
  rw [← h1 z hz hK, ← h2 z hz hK']
  exact h3 z hz hK hK' hd

theorem differs_of_tendsto {U : Set ℂ} {x : ℂ} {K K' : Set ℂ} {V V' : ℂ → ℝ} {c : ℝ}
    (h : Tendsto (fun z => V z - V' z) (𝓝[(K ∪ K')ᶜ] x) (𝓝 c)) :
    Differs U x (ratC ⁻¹' K) (ratC ⁻¹' K') (V ∘ ratC) (V' ∘ ratC) c := fun ε hε => by
  have hε' : (0 : ℝ) < ε := Rat.cast_pos.2 hε
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 (h (closedBall_mem_nhds c hε'))
  obtain ⟨δ, h2, h3⟩ := exists_rat_btwn hr
  refine ⟨δ, Rat.cast_pos.1 h2, fun z _ hK hK' hd => ?_⟩
  have h4 := h1 ⟨mem_ball.2 (hd.trans h3), fun h5 => h5.elim hK hK'⟩
  have h5 : dist (V (ratC z) - V' (ratC z)) c ≤ ε := h4
  rwa [Real.dist_eq] at h5

/-- What is wanted at a point: it lies in `U`, there are points off the two sets near it, and the limit exists. -/
def FreeAt (U : Set ℂ) (x : ℂ) (K K' : Set ℂ) (V V' : ℂ → ℝ) (d : ℝ) : Prop :=
  x ∈ U ∧ (𝓝[(K ∪ K')ᶜ] x).NeBot ∧ Tendsto (fun z => V z - V' z) (𝓝[(K ∪ K')ᶜ] x) (𝓝 d)

theorem Differs.eq {U : Set ℂ} {x : ℝ → ℂ} {t : ℝ} {K K' : Set ℂ} {V V' : ℂ → ℝ} {c d : ℝ} (hU : IsOpen U)
    (hK : IsClosed K) (hK' : IsClosed K') (hx : ContinuousAt x t)
    (h : Differs U (x t) (ratC ⁻¹' K) (ratC ⁻¹' K') (V ∘ ratC) (V' ∘ ratC) c)
    (hf : ∃ᶠ m in 𝓝 t, FreeAt U (x m) K K' V V' d) : c = d := by
  by_contra hcd
  have h0 : 0 < |c - d| := abs_pos.2 (sub_ne_zero.2 hcd)
  obtain ⟨ε, hε, hε2⟩ := exists_rat_btwn (half_pos h0)
  obtain ⟨δ, hδ, h1⟩ := h ε (Rat.cast_pos.1 hε)
  have hδ' : (0 : ℝ) < δ := Rat.cast_pos.2 hδ
  obtain ⟨m, ⟨hmU, hne, hm⟩, hmd⟩ := (hf.and_eventually (hx.eventually (ball_mem_nhds (x t) hδ'))).exists
  obtain ⟨O, hO, hxO, hOs⟩ := mem_nhdsWithin.1 (hm (ball_mem_nhds d hε))
  have hs : (O ∩ (ball (x t) δ ∩ U)) ∩ (K ∪ K')ᶜ ∈ 𝓝[(K ∪ K')ᶜ] (x m) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem (hO.mem_nhds hxO)
      (inter_mem (isOpen_ball.mem_nhds hmd) (hU.mem_nhds hmU)))) self_mem_nhdsWithin
  obtain ⟨z, hz⟩ := exists_rat_mem ((hO.inter (isOpen_ball.inter hU)).inter (hK.union hK').isOpen_compl)
    (hne.nonempty_of_mem hs)
  have h2 := h1 z hz.1.2.2 (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h)) (mem_ball.1 hz.1.2.1)
  have h3 : dist (V (ratC z) - V' (ratC z)) d < ε := hOs ⟨hz.1.1, hz.2⟩
  rw [Real.dist_eq] at h3
  have h4 : |V (ratC z) - V' (ratC z) - c| ≤ ε := h2
  have h5 : |c - d| ≤ |V (ratC z) - V' (ratC z) - c| + |V (ratC z) - V' (ratC z) - d| := by
    have := abs_sub_le c (V (ratC z) - V' (ratC z)) d
    rwa [abs_sub_comm c (V (ratC z) - V' (ratC z))] at this
  linarith

section Meas

variable {X : Type*} [MeasurableSpace X]

/-- The pairs of samples whose functions differ by nearly `c` at some point of the first path: the point at a rational time
`t` at which the size of the first path is below both bounds. -/
def lineRel (U : Set ℂ) (sz : ℚ → X → ℝ) (P : ℚ → X → ℂ) (T : X → ℝ) (K : X → Set (ℚ × ℚ)) (V : X → ℚ × ℚ → ℝ) (c : ℝ) :
    Set (X × X) :=
  {z | ∃ t : ℚ, 0 < t ∧ sz t z.1 < T z.1 ∧ sz t z.1 < T z.2 ∧ Differs U (P t z.1) (K z.1) (K z.2) (V z.1) (V z.2) c}

theorem measurableSet_lineRel {U : Set ℂ} {sz : ℚ → X → ℝ} (hsz : ∀ t, Measurable (sz t)) {P : ℚ → X → ℂ}
    (hP : ∀ t, Measurable (P t)) {T : X → ℝ} (hT : Measurable T) {K : X → Set (ℚ × ℚ)}
    (hK : ∀ z, MeasurableSet {x | z ∈ K x}) {V : X → ℚ × ℚ → ℝ} (hV : ∀ z, Measurable fun x => V x z) (c : ℝ) :
    MeasurableSet (lineRel U sz P T K V c) := by
  have k1 : ∀ z, Measurable fun x : X × X => z ∈ K x.1 := fun z =>
    measurableSet_setOfPred.1 (measurable_fst (hK z))
  have k2 : ∀ z, Measurable fun x : X × X => z ∈ K x.2 := fun z =>
    measurableSet_setOfPred.1 (measurable_snd (hK z))
  refine measurableSet_setOfPred.2 (Measurable.exists fun t => measurable_const.and (Measurable.and ?_
    (Measurable.and ?_ (Measurable.forall fun ε => measurable_const.imp (Measurable.exists fun δ =>
      measurable_const.and (Measurable.forall fun z => measurable_const.imp ((k1 z).not.imp ((k2 z).not.imp
        (Measurable.imp ?_ ?_)))))))))
  · exact measurableSet_setOfPred.1 (measurableSet_lt ((hsz t).comp measurable_fst) (hT.comp measurable_fst))
  · exact measurableSet_setOfPred.1 (measurableSet_lt ((hsz t).comp measurable_fst) (hT.comp measurable_snd))
  · exact measurableSet_setOfPred.1 (measurableSet_lt (measurable_const.dist ((hP t).comp measurable_fst)) measurable_const)
  · have h1 : Measurable fun x : X × X => V x.1 z - V x.2 z - c :=
      (((hV z).comp measurable_fst).sub ((hV z).comp measurable_snd)).sub_const c
    exact measurableSet_setOfPred.1 (measurableSet_le (continuous_abs.measurable.comp h1) measurable_const)

end Meas

end IGBlueprint.PrintedP5
