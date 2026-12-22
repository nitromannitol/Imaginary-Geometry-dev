import IGBlueprint.Lib.N27_3BoundsDefs
import IGBlueprint.Lib.N2_4GapStage
import IGBlueprint.Lib.N2_4Land
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N15_5Accumulate
import IGBlueprint.Lib.N27_4_CutRestart

/-! Node 27.3: a force point of weight at most the critical weight is the last real point of
the flow line. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N15_3

/-- Curves which do not visit the real points beyond `x` on the side `s`. -/
def endSet (s : Side) (x : ℝ) : Set Curve :=
  {c | ∀ y : ℝ, s.sign * x < s.sign * y → realPt y ∉ c.trace}

theorem measurableSet_endSet (s : Side) (x : ℝ) : MeasurableSet (endSet s x) := by
  have key : ∀ (I : ℕ → ℕ → Set ℝ) (a b : ℕ → ℕ → ℝ), (∀ n N, I n N = Icc (a n N) (b n N)) →
      (∀ y : ℝ, s.sign * x < s.sign * y ↔ ∃ n N, y ∈ I n N) → MeasurableSet (endSet s x) := by
    intro I a b hI h
    have he : endSet s x = (⋃ n, ⋃ N, {c : Curve | ∃ y ∈ Icc (a n N) (b n N), y ∈ c.realTrace})ᶜ := by
      ext c
      simp only [endSet, mem_setOf_eq, mem_compl_iff, mem_iUnion, not_exists, not_and]
      constructor
      · intro hc n N y hy
        exact hc y ((h y).2 ⟨n, N, (hI n N).symm ▸ hy⟩)
      · intro hc y hy
        obtain ⟨n, N, hm⟩ := (h y).1 hy
        exact hc n N y (hI n N ▸ hm)
    rw [he]
    exact (MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun N =>
      N15_5.measurableSet_hits_Icc _ _).compl
  cases s
  · refine key (fun n N => Icc (x - N) (x - 1 / (n + 1))) _ _ (fun _ _ => rfl) fun y => ?_
    simp only [Side.sign, neg_one_mul, neg_lt_neg_iff, mem_Icc]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      obtain ⟨N, hN⟩ := exists_nat_ge (x - y)
      exact ⟨n, N, by linarith, by linarith⟩
    · rintro ⟨n, N, -, h2⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
  · refine key (fun n N => Icc (x + 1 / (n + 1)) (x + N)) _ _ (fun _ _ => rfl) fun y => ?_
    simp only [Side.sign, one_mul, mem_Icc]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      obtain ⟨N, hN⟩ := exists_nat_ge (y - x)
      exact ⟨n, N, by linarith, by linarith⟩
    · rintro ⟨n, N, h1, -⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith

theorem right_end {k m x : ℝ} (hk : flowing k) (hm : m ≤ crit k) (hx : 0 < x) :
    ∀ᵐ c ∂chordal k (Word.one .right x m), c ∈ endSet .right x := by
  have hord : (N2_4.w1 x m).ordered := N2_4.ordered_one hx.le
  have hmk : m < avoid k := hm.trans_lt (N2_7.crit_lt_avoid k)
  have hm2 : m ≤ -2 := by
    have := hk.2
    unfold crit at hm
    linarith
  have h1 := N2_4Swallow.conj2 k m x hk.1 hx hmk
  have h2 := N2_4Land.conj3_of_rat_exposed hk.1 hx hm fun _ _ hR =>
    N2_4.ae_rat_exposed_general hk.1 hm hx hR
  rw [N2_4.one_right] at h1 h2 ⊢
  have hμ : IsStageLaw k (N2_4.w1 x m) (stageLaw k (N2_4.w1 x m)) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hord)
  obtain ⟨e, X, hR, hXae, hmap⟩ := hμ
  have hpath : AEMeasurable Stage.path (stageLaw k (N2_4.w1 x m)) :=
    PathMeasurable.aemeasurable_path hk.1 hord
  rw [← hmap] at h1 h2 hpath
  have h1' := ae_of_ae_map hXae h1
  have h2' := ae_of_ae_map hXae h2
  rw [chordal, ← hmap, AEMeasurable.map_map_of_aemeasurable hpath hXae,
    ae_map_iff (p := fun c => c ∈ endSet .right x) (hpath.comp_aemeasurable hXae)
      (measurableSet_endSet _ _)]
  obtain ⟨-, ⟨F, B, hE⟩, hae⟩ := hR
  filter_upwards [h1', h2', hE.2.2.2.2.2, hae] with ω hτ hland hp hfg
  obtain ⟨τ, hc, hs, him⟩ := hτ
  obtain ⟨hfr, hgen⟩ := hfg
  show (X ω).path ∈ endSet .right x
  set a := X ω with ha
  have hW0 : a.W 0 = 0 := hp.1
  have hητ : a.η τ = (x : ℂ) := by
    have h3 : (a.η τ).re = x := by rw [← N2_4Swallow.landing_eq hc]; exact hland
    exact Complex.ext (by simpa using h3) (by simpa using him)
  have hlife : a.life = τ := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hc.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnt, -, -⟩ := hp
    refine hnt τ hlt (Or.inr ?_)
    have hV : ∀ i : Fin (N2_4.w1 x m).right.length, (X ω).toDrive.right (N2_4.w1 x m) i τ = a.W τ := by
      intro i
      have h0 : i.val = 0 := by
        have : i.val < 1 := i.isLt
        omega
      show a.V .right i.val τ = a.W τ
      rw [h0]
      exact hc.2.1
    change (∑ i ∈ Finset.univ.filter
      (fun i => (X ω).toDrive.right (N2_4.w1 x m) i τ = a.W τ), (N2_4.w1 x m).ρR i) ≤ -2
    rw [Finset.filter_true_of_mem fun i _ => hV i]
    show (∑ i : Fin 1, m) ≤ -2
    simpa using hm2
  have htop : a.life ≠ ⊤ := by
    rw [hlife]
    exact ENNReal.coe_ne_top
  have hr : N5_2.Regular a.η a.life := ⟨hgen.1.2.1, fun h => absurd h htop⟩
  have hpe : a.path = completedTrace a.η a.life := by
    rw [N5_2.completedTrace_eq]
    refine congrArg Curve.ofFun (funext fun u => ?_)
    unfold Stage.fromTime N5_2.ctFun
    by_cases hu : u < 1
    · rw [if_pos hu, if_pos hu]
      set t := (u / (1 - u)).toNNReal
      rcases le_total (t : ℝ≥0∞) a.life with h | h
      · rw [min_eq_right h, ENNReal.toNNReal_coe]
      · rw [min_eq_left h, hgen.2.2.1 t h]
    · rw [if_neg hu, if_neg hu]
      rfl
  intro y hy hmem
  have hy' : (y : ℂ) ∈ (completedTrace a.η a.life).finiteTrace := by
    show pt (y : ℂ) ∈ (completedTrace a.η a.life).trace
    rw [← hpe]
    exact hmem
  rw [N5_2.finiteTrace_completed hr] at hy'
  obtain ⟨t, ht, htz⟩ := hy'
  have htτ : t ≤ τ := by
    have : (t : ℝ≥0∞) ≤ τ := hlife ▸ ht
    exact ENNReal.coe_le_coe.1 this
  have hle : y ≤ x := by
    rcases htτ.lt_or_eq with hlt | heq
    · obtain ⟨u, hu⟩ := hs.2.2.2 t hlt
      have hL : IsLoewnerTraceLT a.toDrive.realDriver τ (fun s => a.η s.toNNReal) :=
        GB7a.isLoewnerTraceLT_of_agree hgen.1 hc.1 (fun _ _ _ => rfl)
      refine (N2_7Run.lt_of_exposed (hfr.1.comp continuous_real_toNNReal) ?_ hL t.coe_nonneg
        (NNReal.coe_lt_coe.2 hlt) ?_ hx hu).le
      · show a.W (0 : ℝ).toNNReal = 0
        rw [Real.toNNReal_zero, hW0]
      · show a.η (t : ℝ).toNNReal = (y : ℂ)
        rw [Real.toNNReal_coe, htz]
    · rw [heq, hητ] at htz
      exact (Complex.ofReal_injective htz).symm.le
  have hxy : x < y := by simpa [Side.sign] using hy
  exact absurd hxy (not_lt.2 hle)

theorem chord_end {k m x : ℝ} (hk : flowing k) (hm : m ≤ crit k) (s : Side)
    (hx : 0 < s.sign * x) : ∀ᵐ c ∂chordal k (Word.one s x m), c ∈ endSet s x := by
  cases s
  · have hx' : 0 < -x := by simpa [Side.sign] using hx
    have hsw : (Word.one .right (-x) m).swap = Word.one .left x m := by
      simp [Word.one, Word.swap, Side.select]
    have hord : (Word.one .right (-x) m).ordered :=
      (N27_4.word_one_ordered_iff .right (-x) m).2 (by simpa [Side.sign] using hx'.le)
    rw [← hsw, N15_3.chordal_swap hk.1 hord,
      ae_map_iff (p := fun c => c ∈ endSet .left x)
        (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable (measurableSet_endSet _ _)]
    filter_upwards [right_end hk hm hx'] with c hc y hy hmem
    have hyx : y < x := by simpa [Side.sign] using hy
    refine hc (-y) (by simpa [Side.sign] using hyx) ?_
    obtain ⟨t, ht, h⟩ := hmem
    refine ⟨t, ht, ?_⟩
    rw [N1_3.run_cmap] at h
    generalize c.run t = z at h ⊢
    induction z using OnePoint.rec with
    | infty => exact absurd h (OnePoint.infty_ne_coe _)
    | coe z =>
      have h' : -(star z) = (y : ℂ) := OnePoint.coe_injective h
      show pt z = pt ((-y : ℝ) : ℂ)
      have hz : z = ((-y : ℝ) : ℂ) := by
        have := congrArg (fun w : ℂ => -(star w)) h'
        simpa using this
      rw [hz]
  · exact right_end hk hm (by simpa [Side.sign] using hx)

theorem forceEnd {k : ℝ} (hk : flowing k) {m : ℝ} (hm : m ≤ crit k) (p : Shore) :
    ∀ᵐ f ∂(p.word m).field k, ∀ y : ℝ, p.side.sign * p.x < p.side.sign * y →
      realPt y ∉ (graphPath k (p.word m) f).trace := by
  have hord : (p.word m).ordered :=
    (N27_4.word_one_ordered_iff p.side p.x m).2 (le_of_lt p.hx)
  have h : ∀ᵐ c ∂chordal k (p.word m), c ∈ endSet p.side p.x := chord_end hk hm p.side p.hx
  have hG := N5_4.hasLawOn_graphPath hk.1 hord
  exact ae_of_ae_map hG.1 (by rw [hG.2]; exact h)

end IGBlueprint.Lib.N27_3
