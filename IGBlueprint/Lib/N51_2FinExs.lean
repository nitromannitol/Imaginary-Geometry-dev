import IGBlueprint.Lib.N51_2FinExd

/-!
# Node 51.2: one more level costs a factor `1/4`

`exit_step`: given a cut at level `k` which meets both sides of the target, the branch reaches level `k + 1` with probability at most `1/4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_4Fin
open IGBlueprint.Lib.N16_1Fin (Mob)

local notation "I" => unitInterval

theorem measurable_branch {K : ℝ} (hK : narrow K) {w : Word} (hw : w.branching K) {x : ℝ} (hx : x ≠ 0) :
    Measurable (targetBranch K w (realPt x)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have e : targetBranch K w (realPt x) = fun g => (graphPath K (w.retarget K x) (targetField K x g)).map (targetMap x) :=
    funext fun g => branch_real K w hx g
  rw [e]
  exact (N61_1.measurable_cmap (N33_1FinBd.mob_target hx).cont).comp
    ((N7_4Fin.meas_graph hK0 (N35_3.sums35 K w hK.1 hw x hx).1).comp (N33_1FinBd.measurable_targetField hx))

theorem real_front (x : ℝ) : realPt x ∈ frontier half := by
  rw [N1_1.isOpen_half.frontier_eq]
  exact N4_5B.realPt_mem_frontier x

/-- The part of the family to the left of the target. -/
def lft {α : Type} (Q : α → Set Sph) (P : Set α) (χ : SphereMap) (l p : ℝ) (N : ℕ) : Set Sph := (⋃ a ∈ P, Q a) ∩ arc χ l (p - 1 / ((N : ℝ) + 1))

/-- The part of the family to the right of the target. -/
def rgt {α : Type} (Q : α → Set Sph) (P : Set α) (χ : SphereMap) (p u : ℝ) (N : ℕ) : Set Sph := (⋃ a ∈ P, Q a) ∩ arc χ (p + 1 / ((N : ℝ) + 1)) u

theorem arc_coord {χ : SphereMap} {x y z : ℝ} {q : Sph} (h : q ∈ arc χ x y) (hz : χ q = realPt z) : z ∈ Icc x y := by
  obtain ⟨z', hz', h1⟩ := h
  rwa [show z = z' from Complex.ofReal_injective (OnePoint.coe_injective (hz.symm.trans h1.symm))]

/-- One value of the set of the missed labels. -/
theorem exit_miss (h35 : Open35_3) {K : ℝ} (hK : narrow K) : ∃ M : ℝ, 1 < M ∧ ∀ (w : Word) (χ : SphereMap) (l u r p x₀ : ℝ) (α : Type) (_ : Finite α)
    (Q : α → Set Sph) (P : Set α) (A : Set Curve) (k : ℕ), w.branching K → Coord χ → 0 < r → -r ≤ l → u ≤ r → p ∈ Ioo l u →
    χ (realPt x₀) = realPt p → (∀ q ∈ special w, χ q ∉ realPt '' Ioo l u) → (∀ a, IsClosed (Q a)) → (∀ a, Q a ⊆ χ ⁻¹' (realPt '' Ioo l u)) →
    (∀ a, Disjoint (Q a) (exitSet χ (M * r))) → MeasurableSet A →
    (∀ q ∈ A, ¬ Disjoint q.trace (arc χ l p) ∧ ¬ Disjoint q.trace (arc χ p u)) →
    w.field K {g | reach (exitSet χ (M * r)) Q (k + 1) (targetBranch K w (realPt x₀) g) ∧
        cut (exitSet χ (M * r)) Q k (targetBranch K w (realPt x₀) g) ∈ missP Q P A} ≤
      ENNReal.ofReal (1 / 4) * w.field K {g | reach (exitSet χ (M * r)) Q k (targetBranch K w (realPt x₀) g) ∧
        cut (exitSet χ (M * r)) Q k (targetBranch K w (realPt x₀) g) ∈ missP Q P A} := by
  obtain ⟨M, hM1, hM⟩ := exit_side h35 hK
  refine ⟨M, hM1, ?_⟩
  intro w χ l u r p x₀ α _ Q P A k hw hχ hr hl hu hp hxp hsp hQ hQs hd hA hAb
  set F := exitSet χ (M * r) with hFdef
  have hF : IsClosed F := isClosed_exit hχ.mob.cont _
  have hreal : realPt p ∈ realPt '' Ioo l u := ⟨p, hp, rfl⟩
  have hx0 : x₀ ≠ 0 := by
    rintro rfl
    refine hsp (pt 0) (Or.inl (Or.inl rfl)) ?_
    have : pt 0 = realPt 0 := by simp [realPt]
    rw [this, hxp]; exact hreal
  have hxF : realPt x₀ ∉ F := fun h => h (by
    rw [hxp]
    refine ⟨(p : ℂ), ?_, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h1 : r < M * r := by nlinarith
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩)
  set T := targetBranch K w (realPt x₀) with hT
  have hTm : Measurable T := measurable_branch hK hw hx0
  have hEP : IsClosed (⋃ a ∈ P, Q a) := P.toFinite.isClosed_biUnion fun a _ => hQ a
  have hcl : ∀ N, IsClosed (lft Q P χ l p N) := fun N => hEP.inter (isClosed_arc hχ.mob.cont _ _)
  have hcr : ∀ N, IsClosed (rgt Q P χ p u N) := fun N => hEP.inter (isClosed_arc hχ.mob.cont _ _)
  have hN0 : ∀ N : ℕ, (0 : ℝ) < 1 / ((N : ℝ) + 1) := fun N => by positivity
  have hlr : ∀ N, Disjoint (lft Q P χ l p N) (rgt Q P χ p u N) := fun N => by
    rw [disjoint_left]
    rintro q ⟨_, y, hy, h1⟩ ⟨_, h2⟩
    have h3 := arc_coord h2 h1.symm
    linarith [hy.2, h3.1, hN0 N]
  have h0P : ∀ E, E ⊆ ⋃ a ∈ P, Q a → pt 0 ∉ E := fun E hE h => by
    obtain ⟨a, _, h1⟩ := mem_iUnion₂.1 (hE h)
    exact hsp (pt 0) (Or.inl (Or.inl rfl)) (hQs a h1)
  set Cl : ℕ → Set Curve := fun N => pre F Q k P A (rgt Q P χ p u N) (realPt x₀) with hCl
  set Cr : ℕ → Set Curve := fun N => pre F Q k P A (lft Q P χ l p N) (realPt x₀) with hCr
  have hmeet : ∀ E' q, q ∈ pre F Q k P A E' (realPt x₀) → ¬ Disjoint q.trace (arc χ l p) ∧ ¬ Disjoint q.trace (arc χ p u) := by
    rintro E' q ⟨⟨h1, h2, _⟩, _⟩
    have h3 : (cut F Q k q).trace ⊆ q.trace := N49_3Fin.trace_prefix ⟨_, lev_mem k q, rfl⟩
    exact ⟨fun h => (hAb _ h2).1 (h.mono_left h3), fun h => (hAb _ h2).2 (h.mono_left h3)⟩
  have hnot : ∀ E' q, q ∈ pre F Q k P A E' (realPt x₀) → realPt x₀ ∉ q.trace := fun E' q hq => disjoint_singleton_right.1 hq.2.2
  have bl : ∀ N, w.field K {g | T g ∈ exitIn (lft Q P χ l p N) (Cl N) F} ≤ ENNReal.ofReal (1 / 4) * w.field K {g | T g ∈ cutIn (lft Q P χ l p N) (Cl N)} :=
    fun N => hM w χ l u r p x₀ _ _ hw hχ hr hl hu hp hxp hsp (hcl N) (h0P _ inter_subset_left)
      (fun h => by have := arc_coord h.2 hxp; linarith [this.2, hN0 N]) (measurable_pre hF hQ k P hA (hcr N) _)
      (Or.inr ⟨fun q hq => arc_mono le_rfl (by linarith [hN0 N]) hq.2, fun q hq => (hmeet _ q hq).2⟩) (hnot _)
  have br : ∀ N, w.field K {g | T g ∈ exitIn (rgt Q P χ p u N) (Cr N) F} ≤ ENNReal.ofReal (1 / 4) * w.field K {g | T g ∈ cutIn (rgt Q P χ p u N) (Cr N)} :=
    fun N => hM w χ l u r p x₀ _ _ hw hχ hr hl hu hp hxp hsp (hcr N) (h0P _ inter_subset_left)
      (fun h => by have := arc_coord h.2 hxp; linarith [this.1, hN0 N]) (measurable_pre hF hQ k P hA (hcl N) _)
      (Or.inl ⟨fun q hq => arc_mono (by linarith [hN0 N]) le_rfl hq.2, fun q hq => (hmeet _ q hq).1⟩) (hnot _)
  -- both sides together
  have both : ∀ N, w.field K {g | T g ∈ exitIn (lft Q P χ l p N) (Cl N) F ∨ T g ∈ exitIn (rgt Q P χ p u N) (Cr N) F} ≤
      ENNReal.ofReal (1 / 4) * w.field K {g | reach F Q k (T g) ∧ cut F Q k (T g) ∈ missP Q P A} := by
    intro N
    have hm : MeasurableSet {g | T g ∈ cutIn (rgt Q P χ p u N) (Cr N)} :=
      hTm ((setStop_valid (hcr N)).1.inter ((setStop_valid (hcr N)).2.1 (measurable_pre hF hQ k P hA (hcl N) _)))
    have hdj : Disjoint {g | T g ∈ cutIn (lft Q P χ l p N) (Cl N)} {g | T g ∈ cutIn (rgt Q P χ p u N) (Cr N)} :=
      disjoint_left.2 fun g h1 h2 => disjoint_left.1 (pre_disj (hcl N) (hcr N)) h1 h2
    calc _ ≤ w.field K {g | T g ∈ exitIn (lft Q P χ l p N) (Cl N) F} + w.field K {g | T g ∈ exitIn (rgt Q P χ p u N) (Cr N) F} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 4) * w.field K {g | T g ∈ cutIn (lft Q P χ l p N) (Cl N)} +
          ENNReal.ofReal (1 / 4) * w.field K {g | T g ∈ cutIn (rgt Q P χ p u N) (Cr N)} := add_le_add (bl N) (br N)
      _ = ENNReal.ofReal (1 / 4) * w.field K ({g | T g ∈ cutIn (lft Q P χ l p N) (Cl N)} ∪ {g | T g ∈ cutIn (rgt Q P χ p u N) (Cr N)}) := by
          rw [measure_union hdj hm, mul_add]
      _ ≤ _ := by
          refine mul_le_mul_right (measure_mono ?_) _
          rintro g (h | h)
          · exact pre_level hF hQ hd h
          · exact pre_level hF hQ hd h
  -- the limit
  set Z : ℕ → Set HField := fun N₀ => {g | ∀ N ≥ N₀, T g ∈ exitIn (lft Q P χ l p N) (Cl N) F ∨ T g ∈ exitIn (rgt Q P χ p u N) (Cr N) F} with hZ
  have hZm : Monotone Z := fun a b hab g hg N hN => hg N (hab.trans hN)
  have hruns := N51_1Fin.Tre.branch_runs hK hw (real_front x₀) (by
    intro h
    have h1 : pt 0 = realPt 0 := by simp [realPt]
    exact hx0 (Complex.ofReal_injective (OnePoint.coe_injective (h.trans h1))))
  have hsub : w.field K {g | reach F Q (k + 1) (T g) ∧ cut F Q k (T g) ∈ missP Q P A} ≤ w.field K (⋃ N, Z N) := by
    refine measure_mono_ae ?_
    filter_upwards [hruns] with g hg h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨y, hy, hyx, h3⟩ := exit_two hF hQ hd hg.1.2 hxF h1 h2
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
    obtain ⟨z, hz, hzy⟩ := hQs a hya
    have hzp : z ≠ p := fun h => hyx (hχ.mob.bij.1 (by rw [← hzy, h, hxp]))
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hzp))
    refine mem_iUnion.2 ⟨N₀, fun N hN => h3 _ _ (hcl N) (hcr N) (hlr N) inter_subset_left inter_subset_left ?_⟩
    have h4 : 1 / ((N : ℝ) + 1) < |z - p| := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by
      have : (N₀ : ℝ) ≤ N := Nat.cast_le.2 hN
      linarith)) hN₀
    rcases lt_or_gt_of_ne hzp with h5 | h5
    · rw [abs_of_neg (sub_neg.2 h5)] at h4
      exact Or.inl ⟨hy, z, ⟨hz.1.le, by linarith⟩, hzy⟩
    · rw [abs_of_pos (sub_pos.2 h5)] at h4
      exact Or.inr ⟨hy, z, ⟨by linarith, hz.2.le⟩, hzy⟩
  refine hsub.trans ?_
  rw [hZm.measure_iUnion]
  refine iSup_le fun N => (measure_mono ?_).trans (both N)
  intro g hg
  exact hg N le_rfl

/-- **One more level.** -/
theorem exit_step (h35 : Open35_3) {K : ℝ} (hK : narrow K) : ∃ M : ℝ, 1 < M ∧ ∀ (w : Word) (χ : SphereMap) (l u r p x₀ : ℝ) (α : Type) (_ : Finite α)
    (Q : α → Set Sph) (A : Set Curve) (k : ℕ), w.branching K → Coord χ → 0 < r → -r ≤ l → u ≤ r → p ∈ Ioo l u →
    χ (realPt x₀) = realPt p → (∀ q ∈ special w, χ q ∉ realPt '' Ioo l u) → (∀ a, IsClosed (Q a)) → (∀ a, Q a ⊆ χ ⁻¹' (realPt '' Ioo l u)) →
    (∀ a, Disjoint (Q a) (exitSet χ (M * r))) → MeasurableSet A →
    (∀ q ∈ A, ¬ Disjoint q.trace (arc χ l p) ∧ ¬ Disjoint q.trace (arc χ p u)) →
    w.field K {g | reach (exitSet χ (M * r)) Q (k + 1) (targetBranch K w (realPt x₀) g) ∧
        cut (exitSet χ (M * r)) Q k (targetBranch K w (realPt x₀) g) ∈ A} ≤
      ENNReal.ofReal (1 / 4) * w.field K {g | reach (exitSet χ (M * r)) Q k (targetBranch K w (realPt x₀) g) ∧
        cut (exitSet χ (M * r)) Q k (targetBranch K w (realPt x₀) g) ∈ A} := by
  obtain ⟨M, hM1, hM⟩ := exit_miss h35 hK
  refine ⟨M, hM1, ?_⟩
  intro w χ l u r p x₀ α _ Q A k hw hχ hr hl hu hp hxp hsp hQ hQs hd hA hAb
  have hreal : realPt p ∈ realPt '' Ioo l u := ⟨p, hp, rfl⟩
  have hx0 : x₀ ≠ 0 := by
    rintro rfl
    refine hsp (pt 0) (Or.inl (Or.inl rfl)) ?_
    have : pt 0 = realPt 0 := by simp [realPt]
    rw [this, hxp]; exact hreal
  have hF : IsClosed (exitSet χ (M * r)) := isClosed_exit hχ.mob.cont _
  have hTm := measurable_branch hK hw hx0
  set T := targetBranch K w (realPt x₀) with hT
  set Y : Set α → Set HField := fun P => {g | reach (exitSet χ (M * r)) Q k (T g) ∧ cut (exitSet χ (M * r)) Q k (T g) ∈ missP Q P A} with hY
  have hYm : ∀ P, MeasurableSet (Y P) := fun P => hTm (measurable_lvl hF hQ k (measurable_missP hQ P hA))
  have hYd : Pairwise fun P P' => Disjoint (Y P) (Y P') := fun P P' hne => disjoint_left.2 fun g h1 h2 =>
    hne (Set.ext fun a => (h1.2.2 a).trans (h2.2.2 a).symm)
  calc _ ≤ w.field K (⋃ P : Set α, {g | reach (exitSet χ (M * r)) Q (k + 1) (T g) ∧ cut (exitSet χ (M * r)) Q k (T g) ∈ missP Q P A}) := by
        refine measure_mono ?_
        rintro g ⟨h1, h2⟩
        exact mem_iUnion.2 ⟨{a | Disjoint (cut (exitSet χ (M * r)) Q k (T g)).trace (Q a)}, h1, h2, fun a => Iff.rfl⟩
    _ ≤ ∑' P : Set α, w.field K {g | reach (exitSet χ (M * r)) Q (k + 1) (T g) ∧ cut (exitSet χ (M * r)) Q k (T g) ∈ missP Q P A} :=
        measure_iUnion_le _
    _ ≤ ∑' P : Set α, ENNReal.ofReal (1 / 4) * w.field K (Y P) :=
        ENNReal.tsum_le_tsum fun P => hM w χ l u r p x₀ α inferInstance Q P A k hw hχ hr hl hu hp hxp hsp hQ hQs hd hA hAb
    _ = ENNReal.ofReal (1 / 4) * w.field K (⋃ P, Y P) := by rw [ENNReal.tsum_mul_left, measure_iUnion hYd hYm]
    _ ≤ _ := by
        refine mul_le_mul_right (measure_mono ?_) _
        refine iUnion_subset fun P => ?_
        rintro g ⟨h1, h2, _⟩
        exact ⟨h1, h2⟩

end IGBlueprint.Lib.N51_2Fin
