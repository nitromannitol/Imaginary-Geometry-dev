import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N14_1Det
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Node 7.4, Module 23 (board draft): Canonical physical remaining wall `physRemaining`
# and exact `A.remaining.flip = ((physRemaining s u U).flip.inSide q').dil a⁻¹` bridge

Proves strictly (standard axioms only, zero `sorry`):
1. **`physOriginal`, `physExposed`, `physDescribes`, `physRemaining`**: canonical physical
   remaining wall along `U` on side `s` of `incident U s.opp.sign`.
2. **`wall_eq_of_ae_val`**: two valid walls with nonzero step increments whose `.val` functions
   agree a.e. on `Ioi 0` are EQUAL (`v₁ = v₂`).
3. **`Wall.flip_diff_ne_zero`, `Wall.inSide_diff_ne_zero`, `Wall.dil_diff_ne_zero`**: all three
   wall operations preserve nonzero step increments (`∀ i, diff i ≠ 0`) and validity.
4. **`atReal_abs_hasDerivAt_pos`**: via `N15_4.chart_reflection`, for any pocket `q` with
   `q.ofChord c`, `q.side = s'`, `q.base = s'.physicalRay`, the boundary map
   `x ↦ |q.atReal (s'.sign * x)|` is `StrictMonoOn` on `Ioi 0`, maps `Ioi 0` onto `Ioi 0`, and
   has a strictly positive real derivative at every `x > 0` (hence both it and its inverse
   preserve Lebesgue-null subsets of `Ioi 0` via `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`).
5. **`remaining_flip_eq_physRemaining_inSide_dil`**: under `retained_stripChart_eq_incident_dil`,
   `physDescribes s u U (physRemaining s u U)` holds AND
   `A.remaining.flip = ((physRemaining s u U).flip.inSide (incident M₁' s.opp.sign)).dil a⁻¹`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### 1. Canonical physical remaining wall `physRemaining` -/

def physOriginal (s : Side) (U : Curve) (r : ℝ) : Prop :=
  ∀ᶠ a in 𝓝 r, (incident U s.opp.sign).chart (realPt (s.sign * a)) ∈ s.physicalRay

def physExposed (s : Side) (u : Wall) (U : Curve) (r : ℝ) : ℝ :=
  if physOriginal s U r then u.val |(incident U s.opp.sign).atReal (s.sign * r)| else 0

def physDescribes (s : Side) (u : Wall) (U : Curve) (v : Wall) : Prop :=
  v.valid ∧ (∀ i, v.diff i ≠ 0) ∧
  ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = physExposed s u U r

def physRemaining (s : Side) (u : Wall) (U : Curve) : Wall :=
  Classical.epsilon (physDescribes s u U)

/-! ### 2. Uniqueness of reduced valid `Wall` from a.e. `.val` on `Ioi 0` -/

theorem wall_val_eventually_eq_right {u : Wall} (hu : u.valid) (r : ℝ) :
    ∀ᶠ t in 𝓝[≥] r, u.val t = u.val r := by
  let S : Finset ℝ := (Finset.univ.image u.pos).filter (r < ·)
  by_cases hS : S.Nonempty
  · set m := S.min' hS
    have hm : r < m := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
    have hmem : Ico r m ∈ 𝓝[≥] r := Ico_mem_nhdsGE hm
    filter_upwards [hmem] with t ⟨hrt, htm⟩
    unfold Wall.val
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : u.pos i ≤ t ↔ u.pos i ≤ r := by
      constructor
      · intro hle
        by_contra hgt; push_neg at hgt
        have hiS : u.pos i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hgt⟩
        have hmi : m ≤ u.pos i := Finset.min'_le S _ hiS
        linarith
      · intro hle; exact hle.trans hrt
    simp only [hiff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    filter_upwards [self_mem_nhdsWithin] with t (hrt : r ≤ t)
    unfold Wall.val
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle_r : u.pos i ≤ r := by
      by_contra hgt; push_neg at hgt
      have hiS : u.pos i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hgt⟩
      rw [hS] at hiS; exact Finset.notMem_empty _ hiS
    have hle_t : u.pos i ≤ t := hle_r.trans hrt
    simp only [hle_r, hle_t, ↓reduceIte]

theorem wall_val_eventually_eq_left {u : Wall} (hu : u.valid) (r : ℝ) :
    ∀ᶠ t in 𝓝[<] r, u.val t = u.prior r := by
  let S : Finset ℝ := (Finset.univ.image u.pos).filter (· < r)
  by_cases hS : S.Nonempty
  · set m := S.max' hS
    have hm : m < r := (Finset.mem_filter.1 (Finset.max'_mem S hS)).2
    have hmem : Ioo m r ∈ 𝓝[<] r := Ioo_mem_nhdsLT hm
    filter_upwards [hmem] with t ⟨hmt, htr⟩
    unfold Wall.val Wall.prior
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : u.pos i ≤ t ↔ u.pos i < r := by
      constructor
      · intro hle; exact lt_of_le_of_lt hle htr
      · intro hlt
        have hiS : u.pos i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hlt⟩
        have him : u.pos i ≤ m := Finset.le_max' S _ hiS
        linarith
    simp only [hiff]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    filter_upwards [self_mem_nhdsWithin] with t (htr : t < r)
    unfold Wall.val Wall.prior
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge_r : r ≤ u.pos i := by
      by_contra hlt; push_neg at hlt
      have hiS : u.pos i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hlt⟩
      rw [hS] at hiS; exact Finset.notMem_empty _ hiS
    have hgt_t : ¬ u.pos i ≤ t := by linarith
    have hlt_r : ¬ u.pos i < r := by linarith
    simp only [hgt_t, hlt_r, ↓reduceIte]

theorem wall_val_sub_prior {u : Wall} (hu : u.valid) (r : ℝ) :
    u.val r - u.prior r = ∑ i : u.Idx, if u.pos i = r then u.diff i else 0 := by
  unfold Wall.val Wall.prior
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hlt : u.pos i < r
  · have hle : u.pos i ≤ r := hlt.le
    have hne : u.pos i ≠ r := hlt.ne
    simp [hlt, hle, hne]
  · by_cases heq : u.pos i = r
    · simp [heq]
    · have hnle : ¬ u.pos i ≤ r := fun h => hlt (lt_of_le_of_ne h heq)
      simp [hlt, heq, hnle]

theorem wall_val_sub_prior_at_pos {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.val (u.pos i) - u.prior (u.pos i) = u.diff i := by
  rw [wall_val_sub_prior hu, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [if_neg (fun h => hji (hu.1.injective h))]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem wall_val_sub_prior_of_not_mem {u : Wall} (hu : u.valid) {r : ℝ}
    (hr : ∀ i : u.Idx, u.pos i ≠ r) : u.val r - u.prior r = 0 := by
  rw [wall_val_sub_prior hu]
  exact Finset.sum_eq_zero fun i _ => if_neg (hr i)

theorem wall_eq_of_ae_val {v₁ v₂ : Wall} (hv₁ : v₁.valid) (hv₂ : v₂.valid)
    (hd₁ : ∀ i, v₁.diff i ≠ 0) (hd₂ : ∀ i, v₂.diff i ≠ 0)
    (hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v₁.val r = v₂.val r) :
    v₁ = v₂ := by
  -- Step 1: By right-continuity, `v₁.val r = v₂.val r` for EVERY `r > 0`!
  have hval_eq : ∀ r : ℝ, 0 < r → v₁.val r = v₂.val r := by
    intro r hr
    have hev1 := wall_val_eventually_eq_right hv₁ r
    have hev2 := wall_val_eventually_eq_right hv₂ r
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.eventually_iff.1 hev1)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.eventually_iff.1 hev2)
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hpos_vol : volume.restrict (Ioi (0 : ℝ)) (Ioo r (r + δ)) ≠ 0 := by
      have hsubI : Ioo r (r + δ) ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans hr hx.1
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsubI, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have hnonempty : (Ioo r (r + δ) ∩ {t | v₁.val t = v₂.val t}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : Ioo r (r + δ) ⊆ {t | ¬ v₁.val t = v₂.val t} := fun t ht heq => by
        have : t ∈ (∅ : Set ℝ) := hemp ▸ ⟨ht, heq⟩
        exact this
      exact hpos_vol (measure_mono_null hsub (ae_iff.1 hae))
    obtain ⟨t, ⟨hrt, htrd⟩, hteq⟩ := hnonempty
    have hdist : dist t r < δ := by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hrt)]; linarith
    have e1 : v₁.val t = v₁.val r :=
      h1 ⟨Metric.mem_ball.2 (hdist.trans_le (min_le_left _ _)), hrt.le⟩
    have e2 : v₂.val t = v₂.val r :=
      h2 ⟨Metric.mem_ball.2 (hdist.trans_le (min_le_right _ _)), hrt.le⟩
    rw [← e1, ← e2, hteq]
  -- Step 2: By left-continuity, `v₁.prior r = v₂.prior r` for EVERY `r > 0`!
  have hprior_eq : ∀ r : ℝ, 0 < r → v₁.prior r = v₂.prior r := by
    intro r hr
    have hev1 := wall_val_eventually_eq_left hv₁ r
    have hev2 := wall_val_eventually_eq_left hv₂ r
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.eventually_iff.1 hev1)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.eventually_iff.1 hev2)
    set δ := min (min δ₁ δ₂) r
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hr
    set t := r - δ / 2
    have htr : t < r := by dsimp only [t]; linarith
    have ht0 : 0 < t := by dsimp only [t]; linarith [min_le_right (min δ₁ δ₂) r]
    have hdist : dist t r < min δ₁ δ₂ := by
      rw [Real.dist_eq, show t - r = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
      linarith [min_le_left (min δ₁ δ₂) r]
    have e1 : v₁.val t = v₁.prior r :=
      h1 ⟨Metric.mem_ball.2 (hdist.trans_le (min_le_left _ _)), htr⟩
    have e2 : v₂.val t = v₂.prior r :=
      h2 ⟨Metric.mem_ball.2 (hdist.trans_le (min_le_right _ _)), htr⟩
    rw [← e1, ← e2, hval_eq t ht0]
  -- Step 3: `v₁.bottom = v₂.bottom`!
  have hbot : v₁.bottom = v₂.bottom := by
    let S : Finset ℝ := Finset.univ.image v₁.pos ∪ Finset.univ.image v₂.pos
    have hex : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, r < x := by
      by_cases hS : S.Nonempty
      · set m := S.min' hS
        have hm : 0 < m := by
          have := Finset.min'_mem S hS
          simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at this
          rcases this with ⟨i, hi⟩ | ⟨j, hj⟩
          · exact (hv₁.2 i).trans_eq hi
          · exact (hv₂.2 j).trans_eq hj
        exact ⟨m / 2, half_pos hm, fun x hx => lt_of_lt_of_le (half_lt_self hm) (Finset.min'_le S x hx)⟩
      · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hS⟩
    obtain ⟨r, hr, hlt⟩ := hex
    have h1 : v₁.val r = v₁.bottom := by
      unfold Wall.val
      have : ∑ i : v₁.Idx, (if v₁.pos i ≤ r then v₁.diff i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hlt _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))))
      rw [this, add_zero]
    have h2 : v₂.val r = v₂.bottom := by
      unfold Wall.val
      have : ∑ i : v₂.Idx, (if v₂.pos i ≤ r then v₂.diff i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hlt _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))))
      rw [this, add_zero]
    rw [← h1, ← h2, hval_eq r hr]
  -- Step 4: `range v₁.pos = range v₂.pos` as Finsets, hence `v₁.steps = v₂.steps`!
  have hS_eq : Finset.univ.image v₁.pos = Finset.univ.image v₂.pos := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_contra hno; push_neg at hno
      have h1 := wall_val_sub_prior_at_pos hv₁ i
      have h2 := wall_val_sub_prior_of_not_mem hv₂ hno
      rw [hval_eq (v₁.pos i) (hv₁.2 i), hprior_eq (v₁.pos i) (hv₁.2 i)] at h1
      exact hd₁ i (h1.symm.trans h2)
    · rintro ⟨j, rfl⟩
      by_contra hno; push_neg at hno
      have h2 := wall_val_sub_prior_at_pos hv₂ j
      have h1 := wall_val_sub_prior_of_not_mem hv₁ hno
      rw [← hval_eq (v₂.pos j) (hv₂.2 j), ← hprior_eq (v₂.pos j) (hv₂.2 j)] at h2
      exact hd₂ j (h2.symm.trans h1)
  have hlen : v₁.steps.length = v₂.steps.length := by
    have hc1 := Finset.card_image_of_injective Finset.univ hv₁.1.injective
    have hc2 := Finset.card_image_of_injective Finset.univ hv₂.1.injective
    rw [Finset.card_univ, Fintype.card_fin] at hc1 hc2
    rw [← hc1, hS_eq, hc2]
  have hpos_eq : ∀ i : v₁.Idx, v₁.pos i = v₂.pos (Fin.cast hlen i) := by
    let e₁ : Fin v₁.steps.length ↪o ℝ := OrderEmbedding.ofStrictMono v₁.pos hv₁.1
    let e₂ : Fin v₁.steps.length ↪o ℝ :=
      OrderEmbedding.ofStrictMono (fun i => v₂.pos (Fin.cast hlen i)) (fun i j hij => hv₂.1 hij)
    have hr : Set.range e₁ = Set.range e₂ := by
      ext r; simp only [Set.mem_range, e₁, e₂, OrderEmbedding.coe_ofStrictMono]
      have hmem : r ∈ Finset.univ.image v₁.pos ↔ r ∈ Finset.univ.image v₂.pos := by rw [hS_eq]
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
      constructor
      · intro h; obtain ⟨j, rfl⟩ := hmem.1 h; exact ⟨Fin.cast hlen.symm j, congrArg v₂.pos (Fin.ext rfl)⟩
      · rintro ⟨i, rfl⟩; exact hmem.2 ⟨Fin.cast hlen i, rfl⟩
    have he := OrderEmbedding.eq_of_range_eq hr
    intro i; exact congrFun (congrArg DFunLike.coe he) i
  have hdiff_eq : ∀ i : v₁.Idx, v₁.diff i = v₂.diff (Fin.cast hlen i) := fun i => by
    rw [← wall_val_sub_prior_at_pos hv₁ i, ← wall_val_sub_prior_at_pos hv₂ (Fin.cast hlen i),
      ← hpos_eq i, hval_eq (v₁.pos i) (hv₁.2 i), hprior_eq (v₁.pos i) (hv₁.2 i)]
  cases v₁ with | mk b₁ s₁ =>
  cases v₂ with | mk b₂ s₂ =>
  simp only at hbot hlen hpos_eq hdiff_eq
  congr 1
  refine List.ext_getElem hlen fun n hn1 hn2 => ?_
  have hp := hpos_eq ⟨n, hn1⟩
  have hd := hdiff_eq ⟨n, hn1⟩
  simp only [Wall.pos, Wall.diff, List.get_eq_getElem, Fin.cast_mk] at hp hd
  exact Prod.ext hp hd

/-! ### 3. Preservation of `diff ≠ 0` under `flip`, `inSide`, and `dil` -/

private theorem sum_get (l : List (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  simpa only [List.get_eq_getElem] using Fin.sum_univ_fun_getElem l f

private theorem diff_ne_zero_iff {u : Wall} :
    (∀ i, u.diff i ≠ 0) ↔ ∀ m ∈ u.steps, m.2 ≠ 0 := by
  constructor
  · intro h m hm
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
    exact h ⟨n, hn⟩
  · intro h i
    exact h _ (List.get_mem _ i)

private theorem pos_ne_iff {u : Wall} {r : ℝ} :
    (∀ i, u.pos i ≠ r) ↔ ∀ m ∈ u.steps, m.1 ≠ r := by
  constructor
  · intro h m hm
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
    exact h ⟨n, hn⟩
  · intro h i
    exact h _ (List.get_mem _ i)

private theorem pos_of_mem_steps {u : Wall} (hu : u.valid) {m : ℝ × ℝ} (hm : m ∈ u.steps) :
    0 < m.1 := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
  exact hu.2 ⟨n, hn⟩

theorem Wall.flip_eq {u : Wall} (hu : u.valid) :
    u.flip = ⟨-u.top, u.steps.reverse.map fun m => (m.1⁻¹, m.2)⟩ := by
  have hrev_v : u.reverse.valid := Wall.valid_reverse hu
  have hsteps : (u.steps.reverse.map fun x => ((x.1)⁻¹, -x.2)).map
      (fun x => (x.1, -(u.reverse.val x.1) - -(u.reverse.prior x.1))) =
      u.steps.reverse.map fun m => (m.1⁻¹, m.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun m hm => ?_
    have hm' : ((m.1)⁻¹, -m.2) ∈ u.reverse.steps :=
      List.mem_map.2 ⟨m, hm, rfl⟩
    obtain ⟨n, hn, he⟩ := List.getElem_of_mem hm'
    have h1 := wall_val_sub_prior_at_pos hrev_v ⟨n, hn⟩
    have h2 : u.reverse.pos ⟨n, hn⟩ = (m.1)⁻¹ := congrArg Prod.fst he
    have h3 : u.reverse.diff ⟨n, hn⟩ = -m.2 := congrArg Prod.snd he
    rw [h2, h3] at h1
    refine Prod.ext rfl ?_
    show -(u.reverse.val (m.1)⁻¹) - -(u.reverse.prior (m.1)⁻¹) = m.2
    linarith
  exact congrArg (Wall.mk (-u.top)) hsteps

theorem Wall.flip_diff_ne_zero {u : Wall} (hu : u.valid) (hd : ∀ i, u.diff i ≠ 0) :
    ∀ i, u.flip.diff i ≠ 0 := by
  rw [Wall.flip_eq hu]
  refine diff_ne_zero_iff.2 fun m hm => ?_
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  exact diff_ne_zero_iff.1 hd m' (List.mem_reverse.1 hm')

theorem Wall.inSide_diff_ne_zero (u : Wall) (p : Pocket) (hd : ∀ i, u.diff i ≠ 0) :
    ∀ i, (u.inSide p).diff i ≠ 0 := by
  refine diff_ne_zero_iff.2 fun m hm => ?_
  have hm1 : m ∈ u.steps.map (fun m => (|p.realInv (p.side.sign * m.1)|, m.2)) := hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm1
  exact diff_ne_zero_iff.1 hd m' hm'

theorem Wall.dil_diff_ne_zero (a : ℝ) (u : Wall) (hd : ∀ i, u.diff i ≠ 0) :
    ∀ i, (u.dil a).diff i ≠ 0 := by
  refine diff_ne_zero_iff.2 fun m hm => ?_
  have hm1 : m ∈ u.steps.map (fun m => (a * m.1, m.2)) := hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm1
  exact diff_ne_zero_iff.1 hd m' hm'

/-! ### 4. Smoothness and null-preservation of `x ↦ |q.atReal (s'.sign * x)|` on `Ioi 0` -/

theorem atReal_abs_hasDerivAt_pos {c : Curve} {q : Pocket} {s' : Side}
    (hq : q.ofChord c) (hside : q.side = s') (hbase : q.base = s'.physicalRay)
    (hq_pole : q.chart pole = pole) :
    ∀ x : ℝ, 0 < x → ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun t : ℝ => |q.atReal (s'.sign * t)|) d x := by
  intro x hx
  have hFd : DifferentiableOn ℂ (localCoord q.chart) QuantumZipper.H := (N4_5J.pocket_facts hq).1
  have hFc : ContinuousOn (localCoord q.chart) QuantumZipper.Hbar := by
    intro z hz
    have hzcl : pt z ∈ closure half := N1_1.pt_mem_cl hz
    have hqz_ne : q.chart (pt z) ≠ pole := fun hpol =>
      OnePoint.coe_ne_infty z (hq.2.2.2.2.1.2 hzcl N17_2Chart.pole_mem (hpol.trans hq_pole.symm))
    have hcont_c : ContinuousWithinAt q.chart (closure half) (pt z) :=
      hq.2.2.2.2.1.1.1.2 (pt z) hzcl
    have hmaps_cl : MapsTo pt QuantumZipper.Hbar (closure half) := fun w hw => N1_1.pt_mem_cl hw
    have hcont_pt : ContinuousWithinAt (q.chart ∘ pt) QuantumZipper.Hbar z :=
      hcont_c.comp OnePoint.continuous_coe.continuousWithinAt hmaps_cl
    have hval_c : ContinuousAt value (q.chart (pt z)) := by
      rw [← N17_2Chart.pt_value hqz_ne]; exact SphereRiemann.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w : ℂ => q.chart (pt w))
      hval_c hcont_pt
  have hFi : InjOn (localCoord q.chart) QuantumZipper.H := fun z hz w hw he => by
    have hzH : q.chart (pt z) ∈ half := by
      obtain ⟨u, hu, hue⟩ := hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
      exact hue ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq hu).1
    have hwH : q.chart (pt w) ∈ half := by
      obtain ⟨v, hv, hve⟩ := hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
      exact hve ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hq hv).1
    obtain ⟨u, _, hu⟩ := hzH
    obtain ⟨v, _, hv⟩ := hwH
    have hzu : localCoord q.chart z = u := by
      show value (q.chart (pt z)) = u
      rw [← hu]; rfl
    have hwv : localCoord q.chart w = v := by
      show value (q.chart (pt w)) = v
      rw [← hv]; rfl
    have huv : u = v := hzu.symm.trans (he.trans hwv)
    have hqeq : q.chart (pt z) = q.chart (pt w) := by rw [← hu, ← hv, huv]
    exact OnePoint.coe_injective (hq.2.2.2.2.1.2 (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨w, hw, rfl⟩) hqeq)
  have hFH : MapsTo (localCoord q.chart) QuantumZipper.H QuantumZipper.H := fun z hz => by
    obtain ⟨w, hw, hwe⟩ := hq.2.2.2.2.1.1.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
    change 0 < (value (q.chart (pt z))).im
    rw [← hwe]; exact (N9_8.dom_subset hq hw).1
  -- Choose an open interval `Ioo l r ⊆ s'.ray` containing `s'.sign * x`!
  let l : ℝ := s'.sign * x - x / 2
  let r : ℝ := s'.sign * x + x / 2
  have hmem_Ioo : s'.sign * x ∈ Ioo l r := ⟨by dsimp [l]; linarith, by dsimp [r]; linarith⟩
  have hIoo_ray : ∀ y ∈ Ioo l r, y ∈ s'.ray := fun y hy => by
    show 0 < s'.sign * y
    cases s' with
    | left => simp only [Side.sign, l, r] at hy ⊢; linarith [hy.2]
    | right => simp only [Side.sign, l, r] at hy ⊢; linarith [hy.1]
  have hreal : ∀ y ∈ Ioo l r, (localCoord q.chart (y : ℂ)).im = 0 := fun y hy => by
    have hmem : q.chart (realPt y) ∈ s'.physicalRay := by
      have hb : q.chart '' s'.physicalRay = s'.physicalRay := by
        have := hbase; unfold Pocket.base bank at this; rwa [hside] at this
      rw [← hb]; exact mem_image_of_mem _ ⟨y, hIoo_ray y hy, rfl⟩
    obtain ⟨w, _, hw⟩ := hmem
    change (value (q.chart (realPt y))).im = 0
    rw [← hw]; exact Complex.ofReal_im w
  obtain ⟨U, hU, hgd, hsub, _, _, hder, hEq⟩ := N15_4.chart_reflection hFd hFc hFi hFH hreal
  obtain ⟨d, hdpos, hdg⟩ := hder (s'.sign * x) hmem_Ioo
  have hd_re : HasDerivAt (fun y : ℝ => (QuantumZipper.CA.schwarzReflect (localCoord q.chart) (y : ℂ)).re)
      d (s'.sign * x) := by
    have h1 := ((hgd.differentiableAt (hU.mem_nhds (hsub _ (Or.inr ⟨by simp, by simpa using hmem_Ioo⟩)))).hasDerivAt).real_of_complex
    rwa [hdg, Complex.ofReal_re] at h1
  have hev_eq : (fun t : ℝ => |q.atReal (s'.sign * t)|) =ᶠ[𝓝 x]
      fun t : ℝ => s'.sign * (QuantumZipper.CA.schwarzReflect (localCoord q.chart) ((s'.sign * t : ℝ) : ℂ)).re := by
    have hnhd : Ioo (x / 2) (3 * x / 2) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnhd] with t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hst_ray : s'.sign * t ∈ s'.ray := by
      show 0 < s'.sign * (s'.sign * t); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht_pos
    have hmem : q.chart (realPt (s'.sign * t)) ∈ s'.physicalRay := by
      have hb : q.chart '' s'.physicalRay = s'.physicalRay := by
        have := hbase; unfold Pocket.base bank at this; rwa [hside] at this
      rw [← hb]; exact mem_image_of_mem _ ⟨s'.sign * t, hst_ray, rfl⟩
    obtain ⟨w, hwr, hw⟩ := hmem
    have hat_eq : q.atReal (s'.sign * t) = w := by
      unfold Pocket.atReal; rw [← hw]; exact Complex.ofReal_re w
    have hsr : QuantumZipper.CA.schwarzReflect (localCoord q.chart) ((s'.sign * t : ℝ) : ℂ) =
        localCoord q.chart ((s'.sign * t : ℝ) : ℂ) := hEq (by simp [QuantumZipper.Hbar])
    rw [hsr]
    change |q.atReal (s'.sign * t)| = s'.sign * q.atReal (s'.sign * t)
    rw [hat_eq]
    exact N14_1.abs_of_ray hwr
  have hcomp : HasDerivAt (fun t : ℝ => s'.sign * (QuantumZipper.CA.schwarzReflect (localCoord q.chart) ((s'.sign * t : ℝ) : ℂ)).re)
      (s'.sign * (d * s'.sign)) x := by
    have hlin : HasDerivAt (fun t : ℝ => s'.sign * t) s'.sign x := by
      simpa using (hasDerivAt_id x).const_mul s'.sign
    exact (hd_re.comp x hlin).const_mul s'.sign
  have hd_eq : s'.sign * (d * s'.sign) = d := by
    rw [mul_comm d s'.sign, ← mul_assoc, N4_5G.sign_sq, one_mul]
  rw [hd_eq] at hcomp
  exact ⟨d, hdpos, hcomp.congr_of_eventuallyEq hev_eq⟩

/-- A `C¹` bijection `f : Ioi 0 → Ioi 0` with strictly positive derivative at every `x > 0`
preserves Lebesgue-null subsets of `Ioi 0` in both directions. -/
theorem ae_Ioi_comp_iff_of_hasDerivAt_pos {f g : ℝ → ℝ}
    (hf_maps : MapsTo f (Ioi (0 : ℝ)) (Ioi (0 : ℝ)))
    (hg_maps : MapsTo g (Ioi (0 : ℝ)) (Ioi (0 : ℝ)))
    (hfg : ∀ x ∈ Ioi (0 : ℝ), g (f x) = x)
    (hgf : ∀ y ∈ Ioi (0 : ℝ), f (g y) = y)
    (hf_deriv : ∀ x ∈ Ioi (0 : ℝ), ∃ d : ℝ, 0 < d ∧ HasDerivAt f d x)
    (P : ℝ → Prop) :
    (∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), P y) ↔
      ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P (f x) := by
  have hf_diff : DifferentiableOn ℝ f (Ioi (0 : ℝ)) := fun x hx =>
    let ⟨_, _, hd⟩ := hf_deriv x hx
    hd.differentiableAt.differentiableWithinAt
  have hf_cont : ContinuousOn f (Ioi (0 : ℝ)) := hf_diff.continuousOn
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) := by
    -- `f` is strictly increasing on `Ioi 0` (`strictMonoOn_of_deriv_pos`), hence open map on `Ioi 0`, so `g` is continuous!
    have hsm : StrictMonoOn f (Ioi (0 : ℝ)) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0) hf_cont fun x hx => by
        obtain ⟨d, hd, hdx⟩ := hf_deriv x (interior_subset hx)
        rwa [hdx.deriv]
    intro y hy
    have hcont_at : ContinuousAt g y := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      set x := g y
      have hx : 0 < x := hg_maps hy
      set a := max (x / 2) (x - ε / 2)
      set b := x + ε / 2
      have ha0 : 0 < a := lt_of_lt_of_le (half_pos hx) (le_max_left _ _)
      have hax : a < x := max_lt (half_lt_self hx) (by linarith)
      have hxb : x < b := by dsimp [b]; linarith
      have hfa : f a < y := by rw [← hgf y hy]; exact hsm ha0 hx hax
      have hfb : y < f b := by rw [← hgf y hy]; exact hsm hx (hx.trans hxb) hxb
      refine ⟨min (y - f a) (f b - y), lt_min (sub_pos.2 hfa) (sub_pos.2 hfb), fun y' hy' => ?_⟩
      have hy'0 : 0 < y' := by
        rw [Real.dist_eq, abs_lt] at hy'
        have hfa0 : 0 < f a := hf_maps ha0
        linarith [min_le_left (y - f a) (f b - y)]
      have hgt_a : a < g y' := by
        by_contra hle; push_neg at hle
        have hfle : f (g y') ≤ f a := hsm.monotoneOn (hg_maps hy'0) ha0 hle
        rw [hgf y' hy'0] at hfle
        rw [Real.dist_eq, abs_lt] at hy'
        linarith [min_le_left (y - f a) (f b - y)]
      have hlt_b : g y' < b := by
        by_contra hge; push_neg at hge
        have hfge : f b ≤ f (g y') := hsm.monotoneOn (hx.trans hxb) (hg_maps hy'0) hge
        rw [hgf y' hy'0] at hfge
        rw [Real.dist_eq, abs_lt] at hy'
        linarith [min_le_right (y - f a) (f b - y)]
      rw [Real.dist_eq, abs_lt]
      have hax' : x - ε / 2 ≤ a := le_max_right _ _
      have hbx : b = x + ε / 2 := rfl
      exact ⟨by linarith, by linarith⟩
    exact hcont_at.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (Ioi (0 : ℝ)) := by
    intro y hy
    obtain ⟨d, hdpos, hdx⟩ := hf_deriv (g y) (hg_maps hy)
    have hcont_at : ContinuousAt g y := hg_cont.continuousAt (isOpen_Ioi.mem_nhds hy)
    have hinv_ev : ∀ᶠ y' in 𝓝 y, f (g y') = y' := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with y' hy'
      exact hgf y' hy'
    have hdg : HasDerivAt g d⁻¹ y :=
      HasDerivAt.of_local_left_inverse hcont_at hdx hdpos.ne' hinv_ev
    exact hdg.differentiableAt.differentiableWithinAt
  have hnull_f : ∀ S ⊆ Ioi (0 : ℝ), volume S = 0 → volume (f '' S) = 0 := fun S hS h0 =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hf_diff.mono hS) h0
  have hnull_g : ∀ T ⊆ Ioi (0 : ℝ), volume T = 0 → volume (g '' T) = 0 := fun T hT h0 =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (hg_diff.mono hT) h0
  simp only [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  constructor
  · intro h0
    set T := {y : ℝ | y ∈ Ioi (0 : ℝ) ∧ ¬ P y}
    have hT0 : volume T = 0 := by
      convert h0 using 2; ext y; simp [T]
    have hsub : {x : ℝ | ¬ (x ∈ Ioi (0 : ℝ) → P (f x))} ⊆ g '' T := fun x hx => by
      simp only [mem_setOf_eq, not_imp] at hx
      exact ⟨f x, ⟨hf_maps hx.1, hx.2⟩, hfg x hx.1⟩
    exact measure_mono_null hsub (hnull_g T (fun _ hy => hy.1) hT0)
  · intro h0
    set S := {x : ℝ | x ∈ Ioi (0 : ℝ) ∧ ¬ P (f x)}
    have hS0 : volume S = 0 := by
      convert h0 using 2; ext x; simp [S]
    have hsub : {y : ℝ | ¬ (y ∈ Ioi (0 : ℝ) → P y)} ⊆ f '' S := fun y hy => by
      simp only [mem_setOf_eq, not_imp] at hy
      exact ⟨g y, ⟨hg_maps hy.1, by rw [hgf y hy.1]; exact hy.2⟩, hgf y hy.1⟩
    exact measure_mono_null hsub (hnull_f S (fun _ hx => hx.1) hS0)

/-! ### 5. Exact bridge `A.remaining.flip = ((physRemaining s u U).flip.inSide q').dil a⁻¹` -/

theorem Wall.top_eq_sum (u : Wall) : u.top = u.bottom + (u.steps.map Prod.snd).sum :=
  congrArg (u.bottom + ·) (sum_get u.steps Prod.snd)

theorem Wall.val_eq_sum (u : Wall) (r : ℝ) :
    u.val r = u.bottom + (u.steps.map fun m => if m.1 ≤ r then m.2 else 0).sum :=
  congrArg (u.bottom + ·) (sum_get u.steps fun m => if m.1 ≤ r then m.2 else 0)

theorem Wall.flip_top {u : Wall} (hu : u.valid) : u.flip.top = -u.bottom := by
  rw [Wall.flip_eq hu, Wall.top_eq_sum]
  show -u.top + ((u.steps.reverse.map fun m => (m.1⁻¹, m.2)).map Prod.snd).sum = -u.bottom
  rw [List.map_map, List.map_reverse, List.sum_reverse, Wall.top_eq_sum u]
  have h : (Prod.snd ∘ fun m : ℝ × ℝ => (m.1⁻¹, m.2)) = Prod.snd := rfl
  rw [h]; ring

theorem Wall.flip_flip {u : Wall} (hu : u.valid) : u.flip.flip = u := by
  have h1 : u.flip.valid := Wall.valid_flip hu
  rw [Wall.flip_eq h1, Wall.flip_top hu, neg_neg, Wall.flip_eq hu]
  have hid : ((fun m : ℝ × ℝ => (m.1⁻¹, m.2)) ∘ fun m : ℝ × ℝ => (m.1⁻¹, m.2)) = id :=
    funext fun m => Prod.ext (inv_inv _) rfl
  have hsteps : (u.steps.reverse.map fun m : ℝ × ℝ => (m.1⁻¹, m.2)).reverse.map
      (fun m : ℝ × ℝ => (m.1⁻¹, m.2)) = u.steps := by
    rw [List.map_reverse, List.map_map, hid, List.map_id, List.reverse_reverse]
  exact congrArg (Wall.mk u.bottom) hsteps

theorem Wall.flip_val_of_ne {u : Wall} (hu : u.valid) {r : ℝ} (hr : 0 < r)
    (hne : ∀ i : u.Idx, u.pos i ≠ r) : u.flip.val r⁻¹ = -u.val r := by
  rw [Wall.flip_eq hu, Wall.val_eq_sum, Wall.val_eq_sum u, Wall.top_eq_sum u]
  show -(u.bottom + (u.steps.map Prod.snd).sum) +
    ((u.steps.reverse.map fun m : ℝ × ℝ => (m.1⁻¹, m.2)).map
      fun m => if m.1 ≤ r⁻¹ then m.2 else 0).sum = _
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  have h1 : (u.steps.map ((fun m : ℝ × ℝ => if m.1 ≤ r⁻¹ then m.2 else 0) ∘
      fun m : ℝ × ℝ => (m.1⁻¹, m.2))).sum + (u.steps.map fun m => if m.1 ≤ r then m.2 else 0).sum =
      (u.steps.map Prod.snd).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    have hm0 : 0 < m.1 := pos_of_mem_steps hu hm
    have hmr : m.1 ≠ r := pos_ne_iff.1 hne m hm
    show (if m.1⁻¹ ≤ r⁻¹ then m.2 else 0) + (if m.1 ≤ r then m.2 else 0) = m.2
    have hiff : m.1⁻¹ ≤ r⁻¹ ↔ r ≤ m.1 := inv_le_inv₀ hm0 hr
    rcases lt_or_gt_of_ne hmr with hlt | hgt
    · rw [if_neg (fun h => absurd (hiff.1 h) (not_le.2 hlt)), if_pos hlt.le, zero_add]
    · rw [if_pos (hiff.2 hgt.le), if_neg (not_le.2 hgt), add_zero]
  linarith

/-- Reading the steps of a wall through a pocket and back recovers the wall. -/
private theorem inSide_dil_cancel {v : Wall} {q : Pocket} {s' : Side} {a : ℝ} (ha : 0 < a)
    (hv : v.valid) (hside : q.side = s') (hmem : ∀ x ∈ s'.ray, q.atReal x ∈ s'.ray)
    (hinv : ∀ x ∈ s'.ray, q.realInv (q.atReal x) = x) :
    ((⟨v.bottom, (v.dil a).steps.map fun m => (|q.atReal (s'.sign * m.1)|, m.2)⟩ : Wall).inSide
      q).dil a⁻¹ = v := by
  subst hside
  have hl : (((v.steps.map fun m : ℝ × ℝ => (a * m.1, m.2)).map
      fun m : ℝ × ℝ => (|q.atReal (q.side.sign * m.1)|, m.2)).map
      fun m : ℝ × ℝ => (|q.realInv (q.side.sign * m.1)|, m.2)).map
      (fun m : ℝ × ℝ => (a⁻¹ * m.1, m.2)) = v.steps := by
    rw [List.map_map, List.map_map, List.map_map]
    refine (List.map_congr_left (g := id) fun m hm => ?_).trans (List.map_id _)
    have hm0 : 0 < a * m.1 := mul_pos ha (pos_of_mem_steps hv hm)
    have htr : q.side.sign * (a * m.1) ∈ q.side.ray := by
      show 0 < q.side.sign * (q.side.sign * (a * m.1))
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hm0
    have hm1 : 0 < q.side.sign * q.atReal (q.side.sign * (a * m.1)) := hmem _ htr
    refine Prod.ext ?_ rfl
    show a⁻¹ * |q.realInv (q.side.sign * |q.atReal (q.side.sign * (a * m.1))|)| = m.1
    rw [N14_1.abs_of_ray hm1, ← mul_assoc q.side.sign q.side.sign, N4_5G.sign_sq, one_mul,
      hinv _ htr, abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hm0, inv_mul_cancel_left₀ ha.ne']
  exact congrArg (Wall.mk v.bottom) hl

private theorem exchange_realPt {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  show exchange (pt (x : ℂ)) = pt ((-x⁻¹ : ℝ) : ℂ)
  rw [N17_2Raw.exchange_pt (Complex.ofReal_ne_zero.2 hx)]
  congr 1
  push_cast
  ring

/-! ### Facts on a free incident pocket and on a chord read through it -/

section FreePocket

variable {s : Side} {M : Curve}

theorem incident_chart_zero (hMs : M.Simple) (hMh : halfChord M)
    (hMfree : Disjoint M.realTrace s.ray) : (incident M s.sign).chart (pt 0) = pt 0 := by
  obtain ⟨-, hq, -, hf, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMfree
  have h := hq.2.2.2.2.1.1.2.1
  rw [hf] at h
  exact h.trans hMh.1

theorem incident_chart_pole (hMs : M.Simple) (hMh : halfChord M)
    (hMfree : Disjoint M.realTrace s.ray) : (incident M s.sign).chart pole = pole := by
  obtain ⟨-, hq, -, -, hl, -, -, -, -⟩ := incident_side_of_free hMs hMh hMfree
  have h := hq.2.2.2.2.1.1.2.2
  rw [hl] at h
  exact h.trans hMh.2.1

theorem incident_stripChart_free (hMs : M.Simple) (hMh : halfChord M)
    (hMfree : Disjoint M.realTrace s.ray) :
    StripChart (incident M s.sign).chart (onSphere (incident M s.sign).dom) (pt 0) pole := by
  obtain ⟨-, hq, -, hf, hl, -, -, -, -⟩ := incident_side_of_free hMs hMh hMfree
  have h1 := hq.2.2.2.2.1
  rw [hf, hl] at h1
  exact ⟨⟨h1.1.1, h1.1.2.1.trans hMh.1, h1.1.2.2.trans hMh.2.1⟩, h1.2⟩

theorem incident_image_base (hMs : M.Simple) (hMh : halfChord M)
    (hMfree : Disjoint M.realTrace s.ray) :
    (incident M s.sign).chart '' s.physicalRay = s.physicalRay := by
  obtain ⟨-, -, hside, -, -, -, -, hbase, -⟩ := incident_side_of_free hMs hMh hMfree
  have hb := hbase
  unfold Pocket.base bank at hb
  rwa [hside] at hb

/-- The inverse of a free incident chart on the closed pocket. -/
theorem incident_inverse_free (hMs : M.Simple) (hMh : halfChord M)
    (hMfree : Disjoint M.realTrace s.ray) :
    let q := incident M s.sign
    let g := InverseOn q.chart (closure half)
    let D := closure (onSphere q.dom)
    IsCompact D ∧ q.chart '' closure half = D ∧ ContinuousOn g D ∧ InjOn g D ∧
      MapsTo g D (closure half) ∧ (∀ x ∈ D, q.chart (g x) = x) ∧ g (pt 0) = pt 0 ∧ g pole = pole := by
  intro q g D
  obtain ⟨-, hq, -, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMfree
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hcl : q.chart '' closure half = D := N6_6Branch.closed_image hq
  have hpc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hpi : InjOn q.chart (closure half) := hq.2.2.2.2.1.2
  have hat : ∀ y ∈ closure half, g (q.chart y) = y := fun y hy => N6_6Branch.inverse_at hq hy
  refine ⟨isClosed_closure.isCompact, hcl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcl]; exact N14_1.continuousOn_inverseOn hK hpc hpi
  · rw [← hcl]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hat a ha, hat b hb] at hab; rw [hab]
  · rw [← hcl]; rintro _ ⟨a, ha, rfl⟩; rw [hat a ha]; exact ha
  · rw [← hcl]; rintro _ ⟨a, ha, rfl⟩; rw [hat a ha]
  · have h := hat (pt 0) N6_6.pt_zero_mem_closure_half
    rwa [show q.chart (pt 0) = pt 0 from incident_chart_zero hMs hMh hMfree] at h
  · have h := hat pole N17_2Chart.pole_mem
    rwa [show q.chart pole = pole from incident_chart_pole hMs hMh hMfree] at h

/-- A simple chord of the pocket of `U` opposite to `s`, read through the pocket chart. -/
theorem pocketPullback_free {U C : Curve}
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s.opp.ray)
    (hCs : C.Simple) (hC0 : C.start = pt 0) (hC1 : C.finish = pole)
    (hCsub : C.trace ⊆ closure (onSphere (incident U s.opp.sign).dom)) :
    pocketPullback s U C = C.map (InverseOn (incident U s.opp.sign).chart (closure half)) ∧
      (pocketPullback s U C).Simple ∧ halfChord (pocketPullback s U C) ∧
      (pocketPullback s U C).openTrace =
        InverseOn (incident U s.opp.sign).chart (closure half) '' C.openTrace ∧
      (pocketPullback s U C).map (incident U s.opp.sign).chart = C := by
  obtain ⟨hspec, hqU, -, -, -, -, -, -, -⟩ := incident_side_of_free hUs hUh hUfree
  obtain ⟨hKD, -, hgc, hgi, hgm, hgr, hg0, hg1⟩ := incident_inverse_free hUs hUh hUfree
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hpc : ContinuousOn (incident U s.opp.sign).chart (closure half) := hqU.2.2.2.2.1.1.1.2
  obtain ⟨hs, hst, hfn, hop⟩ := map_ends_and_openTrace hKD hCsub hgc hgi hCs
  have htr : (C.map (InverseOn (incident U s.opp.sign).chart (closure half))).trace ⊆
      closure half := by
    rw [N4_1.trace_map_compact hKD hCsub hgc]
    rintro _ ⟨x, hx, rfl⟩; exact hgm (hCsub hx)
  have hh : halfChord (C.map (InverseOn (incident U s.opp.sign).chart (closure half))) :=
    ⟨hst.trans (by rw [hC0]; exact hg0), hfn.trans (by rw [hC1]; exact hg1), htr⟩
  have hmap : (C.map (InverseOn (incident U s.opp.sign).chart (closure half))).map
      (incident U s.opp.sign).chart = C := by
    rw [N17_2Chart.map_map hKD hK hCsub hgc hgm hpc]
    have h : EqOn ((incident U s.opp.sign).chart ∘
        InverseOn (incident U s.opp.sign).chart (closure half)) id
        (closure (onSphere (incident U s.opp.sign).dom)) := fun x hx => hgr x hx
    rw [N17_2Chart.map_congr hCsub h, N1_1.map_id]
  have him : (incident U s.opp.sign).chart ''
      (C.map (InverseOn (incident U s.opp.sign).chart (closure half))).trace ⊆ C.trace := by
    rw [← N4_1.trace_map_compact hK htr hpc, hmap]
  have he : pocketPullback s U C =
      C.map (InverseOn (incident U s.opp.sign).chart (closure half)) := by
    unfold pocketPullback
    cases s with
    | left => exact readRight_eq hspec hCs ⟨hs, hh, him⟩
    | right => exact N3_2.readLeft_eq hspec hCs ⟨hs, hh, him⟩
  rw [he]
  exact ⟨rfl, hs, hh, hop, hmap⟩

theorem exchange_injOn : InjOn exchange (closure half) := fun x _ y _ hxy => by
  have := congrArg exchange hxy; rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this

/-- `M` read through the retained pocket of a good pass is again a free chord on the other side. -/
theorem revEx_pullback_free {A : Pass} (hMs : M.Simple) (hMh : halfChord M)
    (hMfree : Disjoint M.realTrace s.ray) (hAs : A.side = s) (hAg : A.good) :
    (revEx (pocketPullback s (A.arc.map (incident M s.sign).chart) M)).Simple ∧
      halfChord (revEx (pocketPullback s (A.arc.map (incident M s.sign).chart) M)) ∧
      Disjoint (revEx (pocketPullback s (A.arc.map (incident M s.sign).chart) M)).realTrace
        s.opp.ray := by
  have hsopp : s.opp.opp = s := by cases s <;> rfl
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have hqM_sc := incident_stripChart_free hMs hMh hMfree
  obtain ⟨-, -, -, -, -, -, -, -, hqM_bank⟩ := incident_side_of_free hMs hMh hMfree
  obtain ⟨hUs, hUh, hUfree⟩ := upArc_free_opp hMs hMh hMfree hAs hAg
  have hMsub := (retained_dom_and_M_subset hMs hMh hMfree hAs hAg).2
  obtain ⟨-, -, -, -, -, -, -, -, hqU_bank⟩ := incident_side_of_free hUs hUh hUfree
  obtain ⟨-, -, -, -, -, hgr, -, -⟩ := incident_inverse_free hUs hUh hUfree
  obtain ⟨-, hM₁s, hM₁h, hM₁op, -⟩ := pocketPullback_free hUs hUh hUfree hMs hMh.1 hMh.2.1 hMsub
  generalize pocketPullback s (A.arc.map (incident M s.sign).chart) M = M₁ at *
  have hM₁r_tr := N3_2.trace_rev_subset isClosed_closure hM₁h.2.2
  obtain ⟨hs', hst', hfn', hop'⟩ := map_ends_and_openTrace hK hM₁r_tr
    N17_2Rev.continuous_exchange.continuousOn exchange_injOn (simple_rev_curve hM₁s)
  have hh' : halfChord (revEx M₁) :=
    ⟨hst'.trans (by rw [start_rev_curve, hM₁h.2.1, exchange_pole]),
     hfn'.trans (by rw [finish_rev_curve, hM₁h.1, exchange_pt_zero]), by
       show (M₁.rev.map exchange).trace ⊆ closure half
       rw [N4_1.trace_map_compact hK hM₁r_tr N17_2Rev.continuous_exchange.continuousOn]
       rintro _ ⟨x, hx, rfl⟩; exact N3_2.mapsTo_exchange (hM₁r_tr hx)⟩
  refine ⟨hs', hh', disjoint_left.2 fun x hx hxr => ?_⟩
  have hx1 : realPt x ∈ (revEx M₁).trace := hx
  have hx_ne0 : realPt x ≠ pt 0 := fun h0 => by
    have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using h0)
    rw [this] at hxr; simp [Side.ray] at hxr
  have hx_open : realPt x ∈ (M₁.rev.map exchange).openTrace := by
    rw [trace_eq_ends_union_openTrace, hh'.1, hh'.2.1] at hx1
    rcases hx1 with (h0 | h1) | ho
    · exact absurd h0 hx_ne0
    · exact absurd h1 (OnePoint.coe_ne_infty _)
    · exact ho
  rw [hop', openTrace_rev_curve hM₁s, hM₁op] at hx_open
  obtain ⟨w, ⟨m, hmM, hwm⟩, hwx⟩ := hx_open
  have hw_eq : w = exchange (realPt x) := by rw [← hwx, N3_2.exchange_exchange]
  have hw_s : w ∈ s.physicalRay := by
    have he : exchange '' s.opp.physicalRay = s.physicalRay := by
      rw [exchange_physicalRay s.opp, hsopp]
    rw [hw_eq, ← he]; exact mem_image_of_mem _ ⟨x, hxr, rfl⟩
  rw [hsopp] at hqU_bank
  have hm_in_U : m ∈ (A.arc.map (incident M s.sign).chart).openTrace := by
    have h1 := hgr m (hMsub (N14_1.openTrace_subset_trace M hmM))
    rw [← hqU_bank, ← h1, hwm]
    exact mem_image_of_mem _ hw_s
  rw [(map_ends_and_openTrace hK hAg.2.1.2.2 hqM_sc.1.1.2 hqM_sc.2 hAg.2.2.1).2.2.2] at hm_in_U
  obtain ⟨z, hzA, hzm⟩ := hm_in_U
  rw [← hqM_bank] at hmM
  obtain ⟨z', hz'opp, hz'm⟩ := hmM
  have hzz' : z = z' := hqM_sc.2 (hAg.2.1.2.2 (N14_1.openTrace_subset_trace A.arc hzA))
    (by obtain ⟨t, -, rfl⟩ := hz'opp; exact N9_8.realPt_mem_closure_half t) (hzm.trans hz'm.symm)
  have hdis := hAg.2.2.2.1
  rw [hAs] at hdis
  exact disjoint_left.1 hdis (N14_1.openTrace_subset_trace A.arc hzA) (hzz' ▸ hz'opp)

end FreePocket

/-- Exact wall identity: if `qM.chart ∘ A.retained.chart` matches `qU.chart ∘ exchange ∘ q'.chart ∘ dilation a ∘ exchange`
on `closure half` (`a > 0`), then `physDescribes s u U (physRemaining s u U)` holds AND
`A.remaining.flip = ((physRemaining s u U).flip.inSide q').dil a⁻¹`! -/
theorem remaining_flip_eq_physRemaining_inSide_dil {k : ℝ} {s : Side} {u : Wall}
    {M : Curve} {h : HField} {a : ℝ}
    (hu : u.valid) (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (ha : 0 < a)
    (hgood : (upPass k s (u.inSide (incident M s.sign)) h).good)
    (hdil_eq : let qM := incident M s.sign
      let A := upPass k s (u.inSide qM) h
      let U := A.arc.map qM.chart
      let qU := incident U s.opp.sign
      let M₁' := revEx (pocketPullback s U M)
      let q' := incident M₁' s.opp.sign
      EqOn (exchange ∘ InverseOn qU.chart (closure half) ∘ qM.chart ∘ A.retained.chart ∘ exchange)
        (q'.chart ∘ dilation a) (closure half)) :
    let qM := incident M s.sign
    let A := upPass k s (u.inSide qM) h
    let U := A.arc.map qM.chart
    let M₁' := revEx (pocketPullback s U M)
    let q' := incident M₁' s.opp.sign
    physDescribes s u U (physRemaining s u U) ∧
      A.remaining.flip = ((physRemaining s u U).flip.inSide q').dil a⁻¹ := by
  set qM := incident M s.sign
  set A := upPass k s (u.inSide qM) h
  set U := A.arc.map qM.chart
  set qU := incident U s.opp.sign
  set M₁ := pocketPullback s U M
  set M₁' := revEx M₁
  set q' := incident M₁' s.opp.sign
  have hsopp : s.opp.opp = s := by cases s <;> rfl
  obtain ⟨-, hqM, hqM_side, hqM_f, hqM_l, hqM0, hqM1, hqM_base, hqM_bank⟩ :
      N9_8.ispec M s.sign qM ∧ qM.ofChord M ∧ qM.side = s ∧ qM.first = 0 ∧ qM.last = 1 ∧
      qM.entry = pt 0 ∧ qM.exit = pole ∧ qM.base = s.physicalRay ∧
      bank qM.chart s.opp = M.openTrace := incident_side_of_free hMs hMh hMfree
  have hqM_sc : StripChart qM.chart (onSphere qM.dom) (pt 0) pole :=
    incident_stripChart_free hMs hMh hMfree
  have hqM_cl : qM.chart '' closure half = closure (onSphere qM.dom) :=
    N6_6Branch.closed_image hqM
  have hqM_base_eq : qM.chart '' s.physicalRay = s.physicalRay := by
    have hb := hqM_base; unfold Pocket.base bank at hb; rwa [hqM_side] at hb
  obtain ⟨hUs, hUh, hUfree⟩ : U.Simple ∧ halfChord U ∧ Disjoint U.realTrace s.opp.ray :=
    upArc_free_opp hMs hMh hMfree rfl hgood
  have hMsub : M.trace ⊆ closure (onSphere qU.dom) :=
    (retained_dom_and_M_subset hMs hMh hMfree rfl hgood).2
  obtain ⟨hU_spec, hqU, hqU_side, hqU_f, hqU_l, -, -, hqU_base, hqU_bank⟩ :
      N9_8.ispec U s.opp.sign qU ∧ qU.ofChord U ∧ qU.side = s.opp ∧ qU.first = 0 ∧ qU.last = 1 ∧
      qU.entry = pt 0 ∧ qU.exit = pole ∧ qU.base = s.opp.physicalRay ∧
      bank qU.chart s.opp.opp = U.openTrace := incident_side_of_free hUs hUh hUfree
  have hqU_cl : qU.chart '' closure half = closure (onSphere qU.dom) :=
    N6_6Branch.closed_image hqU
  have hA_desc : A.describes A.remaining := hgood.2.2.2.2.2.2.1
  obtain ⟨hv_val, hv_dne, hv_ae⟩ := hA_desc
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  obtain ⟨hM₁'s, hM₁'h, hM₁'_free⟩ : M₁'.Simple ∧ halfChord M₁' ∧
      Disjoint M₁'.realTrace s.opp.ray := revEx_pullback_free hMs hMh hMfree rfl hgood
  obtain ⟨-, hq', hq'_side, hq'_f, hq'_l, hq'0, hq'1, hq'_base, -⟩ :
      N9_8.ispec M₁' s.opp.sign q' ∧ q'.ofChord M₁' ∧ q'.side = s.opp ∧ q'.first = 0 ∧
      q'.last = 1 ∧ q'.entry = pt 0 ∧ q'.exit = pole ∧ q'.base = s.opp.physicalRay ∧
      bank q'.chart s.opp.opp = M₁'.openTrace := incident_side_of_free hM₁'s hM₁'h hM₁'_free
  have hq'_pole : q'.chart pole = pole := by
    have h1 := hq'.2.2.2.2.1.1.2.2
    rw [hq'_l] at h1
    exact h1.trans hM₁'h.2.1
  obtain ⟨hq'_at_mem', hq'_at_mono, hq'_ri_spec, hq'_inv_at⟩ :=
    atReal_realInv_props hq' hq'_side hq'_base hq'0 hq'1
  have hq'_at_mem : ∀ x ∈ s.opp.ray, q'.atReal x ∈ s.opp.ray := fun x hx => (hq'_at_mem' x hx).1
  have hq'_inv_mem : ∀ y ∈ s.opp.ray, q'.realInv y ∈ s.opp.ray := fun y hy => (hq'_ri_spec y hy).1
  have hq'_at_inv : ∀ y ∈ s.opp.ray, q'.atReal (q'.realInv y) = y := fun y hy => (hq'_ri_spec y hy).2
  -- Define `ψ r := |q'.atReal (s.opp.sign * (a * r⁻¹))|⁻¹` and `ψ_inv y := a * |q'.realInv (s.opp.sign * y⁻¹)|⁻¹`!
  let ψ : ℝ → ℝ := fun r => |q'.atReal (s.opp.sign * (a * r⁻¹))|⁻¹
  let ψ_inv : ℝ → ℝ := fun y => a * |q'.realInv (s.opp.sign * y⁻¹)|⁻¹
  have hψ_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < ψ r := fun r hr => by
    have htr : s.opp.sign * (a * r⁻¹) ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * (a * r⁻¹))
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact mul_pos ha (inv_pos.2 hr)
    have hmem := hq'_at_mem _ htr
    exact inv_pos.2 (abs_pos.2 fun h0 => by rw [h0] at hmem; simp [Side.ray] at hmem)
  have hψi_pos : ∀ y ∈ Ioi (0 : ℝ), 0 < ψ_inv y := fun y hy => by
    have hyr : s.opp.sign * y⁻¹ ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * y⁻¹)
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact inv_pos.2 hy
    have hmem := hq'_inv_mem _ hyr
    exact mul_pos ha (inv_pos.2 (abs_pos.2 fun h0 => by rw [h0] at hmem; simp [Side.ray] at hmem))
  have hψ_left : ∀ r ∈ Ioi (0 : ℝ), ψ_inv (ψ r) = r := fun r hr => by
    have htr : s.opp.sign * (a * r⁻¹) ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * (a * r⁻¹))
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact mul_pos ha (inv_pos.2 hr)
    have hmem : 0 < s.opp.sign * q'.atReal (s.opp.sign * (a * r⁻¹)) := hq'_at_mem _ htr
    dsimp only [ψ_inv, ψ]
    rw [inv_inv, N14_1.abs_of_ray hmem, ← mul_assoc, N4_5G.sign_sq, one_mul, hq'_inv_at _ htr,
      abs_mul, abs_of_pos (mul_pos ha (inv_pos.2 hr))]
    have hsg : |s.opp.sign| = 1 := N14_1.abs_sign s.opp
    rw [hsg, one_mul, mul_inv, inv_inv, mul_inv_cancel_left₀ ha.ne']
  have hψ_right : ∀ y ∈ Ioi (0 : ℝ), ψ (ψ_inv y) = y := fun y hy => by
    have hyr : s.opp.sign * y⁻¹ ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * y⁻¹)
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact inv_pos.2 hy
    have hmem : 0 < s.opp.sign * q'.realInv (s.opp.sign * y⁻¹) := hq'_inv_mem _ hyr
    dsimp only [ψ, ψ_inv]
    rw [mul_inv, inv_inv, mul_inv_cancel_left₀ ha.ne', N14_1.abs_of_ray hmem,
      ← mul_assoc, N4_5G.sign_sq, one_mul, hq'_at_inv _ hyr, abs_mul, N14_1.abs_sign, one_mul,
      abs_of_pos (inv_pos.2 hy), inv_inv]
  have hψ_deriv : ∀ r ∈ Ioi (0 : ℝ), ∃ d : ℝ, 0 < d ∧ HasDerivAt ψ d r := fun r hr => by
    have ht0 : 0 < a * r⁻¹ := mul_pos ha (inv_pos.2 hr)
    obtain ⟨d₁, hd₁, hda⟩ := atReal_abs_hasDerivAt_pos hq' hq'_side hq'_base hq'_pole (a * r⁻¹) ht0
    have hd_inv : HasDerivAt (fun x : ℝ => a * x⁻¹) (a * (-(r ^ 2)⁻¹)) r :=
      (hasDerivAt_inv hr.ne').const_mul a
    have hcomp1 : HasDerivAt (fun x : ℝ => |q'.atReal (s.opp.sign * (a * x⁻¹))|)
        (d₁ * (a * (-(r ^ 2)⁻¹))) r :=
      HasDerivAt.comp (h₂ := fun t : ℝ => |q'.atReal (s.opp.sign * t)|) (h := fun x : ℝ => a * x⁻¹) r
        hda hd_inv
    have hne : |q'.atReal (s.opp.sign * (a * r⁻¹))| ≠ 0 := (inv_pos.1 (hψ_pos r hr)).ne'
    have hcomp2 : HasDerivAt ψ (-(d₁ * (a * (-(r ^ 2)⁻¹))) / |q'.atReal (s.opp.sign * (a * r⁻¹))| ^ 2) r :=
      hcomp1.inv hne
    refine ⟨-(d₁ * (a * (-(r ^ 2)⁻¹))) / |q'.atReal (s.opp.sign * (a * r⁻¹))| ^ 2, ?_, hcomp2⟩
    have hnum : -(d₁ * (a * (-(r ^ 2)⁻¹))) = d₁ * a * (r ^ 2)⁻¹ := by ring
    have hr0 : 0 < r := hr
    have hab : 0 < |q'.atReal (s.opp.sign * (a * r⁻¹))| := lt_of_le_of_ne (abs_nonneg _) hne.symm
    rw [hnum]
    exact div_pos (mul_pos (mul_pos hd₁ ha) (inv_pos.2 (pow_pos hr0 2))) (pow_pos hab 2)
  -- Key chart identity on `s.physicalRay`: `qM.chart (A.retained.chart (realPt (s.sign * r))) = qU.chart (realPt (s.sign * ψ r))`!
  have hchart_ray : ∀ r : ℝ, 0 < r →
      qM.chart (A.retained.chart (realPt (s.sign * r))) = qU.chart (realPt (s.sign * ψ r)) := fun r hr => by
    have hmem_cl : realPt (s.opp.sign * r⁻¹) ∈ closure half := N9_8.realPt_mem_closure_half _
    have hd := hdil_eq hmem_cl
    simp only [Function.comp_apply] at hd
    have hex_sr : exchange (realPt (s.opp.sign * r⁻¹)) = realPt (s.sign * r) := by
      have hne : (s.opp.sign * r⁻¹ : ℝ) ≠ 0 := mul_ne_zero (N4_5G.sign_ne s.opp) (inv_ne_zero hr.ne')
      rw [exchange_realPt hne]
      have hsi : s.sign⁻¹ = s.sign := by cases s <;> norm_num [Side.sign]
      congr 1
      rw [N6_6.opp_sign, mul_inv, inv_inv, inv_neg, hsi]; ring
    have hdil_sr : dilation a (realPt (s.opp.sign * r⁻¹)) = realPt (s.opp.sign * (a * r⁻¹)) := by
      rw [N61_1.dilation_realPt]; congr 1; ring
    rw [hex_sr, hdil_sr] at hd
    have htr : s.opp.sign * (a * r⁻¹) ∈ s.opp.ray := by
      show 0 < s.opp.sign * (s.opp.sign * (a * r⁻¹))
      rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact mul_pos ha (inv_pos.2 hr)
    have hq'_val : q'.chart (realPt (s.opp.sign * (a * r⁻¹))) =
        realPt (q'.atReal (s.opp.sign * (a * r⁻¹))) := by
      have hb : q'.chart '' s.opp.physicalRay = s.opp.physicalRay := by
        have := hq'_base; unfold Pocket.base bank at this; rwa [hq'_side] at this
      have hm : q'.chart (realPt (s.opp.sign * (a * r⁻¹))) ∈ s.opp.physicalRay :=
        hb ▸ mem_image_of_mem _ ⟨_, htr, rfl⟩
      obtain ⟨w, -, hw⟩ := hm
      have hat : q'.atReal (s.opp.sign * (a * r⁻¹)) = w := by
        unfold Pocket.atReal; rw [← hw]; exact Complex.ofReal_re w
      rw [hat]; exact hw.symm
    rw [hq'_val] at hd
    have hinv_eq : InverseOn qU.chart (closure half) (qM.chart (A.retained.chart (realPt (s.sign * r)))) =
        realPt (s.sign * ψ r) := by
      have h1 := congrArg exchange hd
      rw [N3_2.exchange_exchange] at h1
      rw [h1]
      have hmem := hq'_at_mem _ htr
      have hne : q'.atReal (s.opp.sign * (a * r⁻¹)) ≠ 0 := fun h0 => by rw [h0] at hmem; simp [Side.ray] at hmem
      rw [exchange_realPt hne]
      congr 1
      dsimp only [ψ]
      generalize q'.atReal (s.opp.sign * (a * r⁻¹)) = X at hmem ⊢
      have hsi : s.sign⁻¹ = s.sign := by cases s <;> norm_num [Side.sign]
      rw [N14_1.abs_of_ray hmem, N6_6.opp_sign, mul_inv, inv_neg, hsi]
      linear_combination X⁻¹ * N4_5G.sign_sq s
    -- Apply `qU.chart` to both sides using `qM.chart (A.retained.chart (realPt (s.sign * r))) ∈ U.openTrace ⊆ closure (onSphere qU.dom)`!
    have hret_mem : A.retained.chart (realPt (s.sign * r)) ∈ A.arc.openTrace := by
      obtain ⟨-, -, -, -, -, -, -, -, hret_bank⟩ :=
        incident_side_of_free hgood.2.2.1 hgood.2.1 (disjoint_left.2 fun x hx hxr =>
          disjoint_left.1 hgood.2.2.2.1 hx ⟨x, hxr, rfl⟩)
      have hso : A.side.opp.opp = s := hsopp
      rw [hso] at hret_bank
      rw [← hret_bank]
      exact mem_image_of_mem _ ⟨s.sign * r, by
        show 0 < s.sign * (s.sign * r); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hr, rfl⟩
    have hqMU : qM.chart (A.retained.chart (realPt (s.sign * r))) ∈ U.openTrace := by
      have hUop := (map_ends_and_openTrace hK hgood.2.1.2.2 hqM_sc.1.1.2 hqM_sc.2 hgood.2.2.1).2.2.2
      rw [hUop]; exact mem_image_of_mem _ hret_mem
    have hcl_mem : qM.chart (A.retained.chart (realPt (s.sign * r))) ∈ closure (onSphere qU.dom) := by
      rw [← hqU_cl]
      have hb := hqU_bank; rw [hsopp] at hb; rw [← hb] at hqMU
      obtain ⟨z, ⟨x, -, rfl⟩, hze⟩ := hqMU
      exact ⟨realPt x, N9_8.realPt_mem_closure_half x, hze⟩
    obtain ⟨y, hycl, hy⟩ := hqU_cl.symm ▸ hcl_mem
    rw [← hy, N6_6Branch.inverse_at hqU hycl] at hinv_eq
    rw [← hy, hinv_eq]
  -- Deduce `A.exposed r = physExposed s u U (ψ r)` for EVERY `r > 0`!
  have hexp_eq : ∀ r : ℝ, 0 < r → A.exposed r = physExposed s u U (ψ r) := fun r hr => by
    have hray_iff : ∀ t : ℝ, 0 < t →
        (A.retained.chart (realPt (s.sign * t)) ∈ s.physicalRay ↔
          qU.chart (realPt (s.sign * ψ t)) ∈ s.physicalRay) := fun t ht => by
      rw [← hchart_ray t ht]
      constructor
      · intro hm; rw [← hqM_base_eq]; exact mem_image_of_mem _ hm
      · intro hm
        rw [← hqM_base_eq] at hm
        obtain ⟨z, hz_s, hze⟩ := hm
        have hret_cl : A.retained.chart (realPt (s.sign * t)) ∈ closure half := by
          have hA_tr : A.arc.trace ⊆ closure half := hgood.2.1.2.2
          obtain ⟨-, -, -, -, -, -, -, -, hret_bank⟩ :=
            incident_side_of_free hgood.2.2.1 hgood.2.1 (disjoint_left.2 fun x hx hxr =>
              disjoint_left.1 hgood.2.2.2.1 hx ⟨x, hxr, rfl⟩)
          have hso : A.side.opp.opp = s := hsopp
          rw [hso] at hret_bank
          have hmA : A.retained.chart (realPt (s.sign * t)) ∈ A.arc.openTrace :=
            hret_bank ▸ mem_image_of_mem _ ⟨s.sign * t, by
              show 0 < s.sign * (s.sign * t); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht, rfl⟩
          exact hA_tr (N14_1.openTrace_subset_trace A.arc hmA)
        have hz_cl : z ∈ closure half := by obtain ⟨x, -, rfl⟩ := hz_s; exact N9_8.realPt_mem_closure_half x
        have heq := hqM_sc.2 hz_cl hret_cl hze
        rwa [← heq]
    have horig_iff : A.original r ↔ physOriginal s U (ψ r) := by
      have hψ_cont : ContinuousAt ψ r := (hψ_deriv r hr).choose_spec.2.continuousAt
      have hψi_cont : ContinuousAt ψ_inv (ψ r) := by
        -- From `StrictMonoOn ψ` + inverse continuity: reuse `HasDerivAt.of_local_left_inverse`? Wait: simpler,
        -- `ψ` is continuous on `Ioi 0` and strictly increasing (`hψ_deriv`), so `ψ '' Ioo (r/2) (2*r)` is an open nhd of `ψ r`!
        have hsm : StrictMonoOn ψ (Ioi (0 : ℝ)) :=
          strictMonoOn_of_deriv_pos (convex_Ioi 0)
            (fun x hx => (hψ_deriv x hx).choose_spec.2.continuousAt.continuousWithinAt)
            fun x hx => by obtain ⟨d, hd, hdx⟩ := hψ_deriv x (interior_subset hx); rwa [hdx.deriv]
        rw [Metric.continuousAt_iff]
        intro ε hε
        set a₀ := max (r / 2) (r - ε / 2)
        set b₀ := r + ε / 2
        have ha₀ : 0 < a₀ := lt_of_lt_of_le (half_pos hr) (le_max_left _ _)
        have har : a₀ < r := max_lt (half_lt_self hr) (by linarith)
        have hrb : r < b₀ := by dsimp [b₀]; linarith
        have hfa : ψ a₀ < ψ r := hsm ha₀ hr har
        have hfb : ψ r < ψ b₀ := hsm hr (hr.trans hrb) hrb
        refine ⟨min (ψ r - ψ a₀) (ψ b₀ - ψ r), lt_min (sub_pos.2 hfa) (sub_pos.2 hfb), fun y hy => ?_⟩
        rw [Real.dist_eq, abs_lt] at hy
        have hy0 : 0 < y := by
          have : 0 < ψ a₀ := hψ_pos a₀ ha₀
          linarith [min_le_left (ψ r - ψ a₀) (ψ b₀ - ψ r)]
        have h1 : a₀ < ψ_inv y := by
          by_contra hle; push_neg at hle
          have := hsm.monotoneOn (hψi_pos y hy0) ha₀ hle
          rw [hψ_right y hy0] at this; linarith [min_le_left (ψ r - ψ a₀) (ψ b₀ - ψ r)]
        have h2 : ψ_inv y < b₀ := by
          by_contra hge; push_neg at hge
          have := hsm.monotoneOn (hr.trans hrb) (hψi_pos y hy0) hge
          rw [hψ_right y hy0] at this; linarith [min_le_right (ψ r - ψ a₀) (ψ b₀ - ψ r)]
        rw [hψ_left r hr, Real.dist_eq, abs_lt]
        have : r - ε / 2 ≤ a₀ := le_max_right _ _
        have hb₀ : b₀ = r + ε / 2 := rfl
        exact ⟨by linarith, by linarith⟩
      constructor
      · intro ho
        unfold physOriginal
        have h1 : ∀ᶠ y in 𝓝 (ψ r), 0 < y ∧ 0 < ψ_inv y ∧ A.retained.chart (realPt (s.sign * ψ_inv y)) ∈ s.physicalRay := by
          have hev1 : ∀ᶠ y in 𝓝 (ψ r), 0 < y := isOpen_Ioi.mem_nhds (hψ_pos r hr)
          have hev2 : ∀ᶠ y in 𝓝 (ψ r), 0 < ψ_inv y :=
            hψi_cont.eventually (by rw [hψ_left r hr]; exact isOpen_Ioi.mem_nhds hr)
          have hev3 : ∀ᶠ y in 𝓝 (ψ r), A.retained.chart (realPt (s.sign * ψ_inv y)) ∈ s.physicalRay :=
            hψi_cont.eventually (by rw [hψ_left r hr]; exact ho)
          exact hev1.and (hev2.and hev3)
        filter_upwards [h1] with y ⟨hy0, hyi0, hret⟩
        have := (hray_iff (ψ_inv y) hyi0).1 hret
        rwa [hψ_right y hy0] at this
      · intro ho
        unfold Pass.original
        have h0 : ∀ᶠ t in 𝓝 r, 0 < t := isOpen_Ioi.mem_nhds hr
        have h2 : ∀ᶠ t in 𝓝 r, qU.chart (realPt (s.sign * ψ t)) ∈ s.physicalRay :=
          hψ_cont.eventually ho
        have h1 := h0.and h2
        filter_upwards [h1] with t ⟨ht0, hqUt⟩
        exact (hray_iff t ht0).2 hqUt
    unfold Pass.exposed physExposed
    simp only [horig_iff]
    split_ifs with ho
    · have hqU_ray : qU.chart (realPt (s.sign * ψ r)) ∈ s.physicalRay := ho.self_of_nhds
      have hret_ray : A.retained.chart (realPt (s.sign * r)) ∈ s.physicalRay :=
        (hray_iff r hr).2 hqU_ray
      obtain ⟨x₁, hx₁r, hx₁⟩ := hret_ray
      obtain ⟨x₂, hx₂r, hx₂⟩ := hqU_ray
      have hat_ret : A.retained.atReal (s.sign * r) = x₁ := by
        unfold Pocket.atReal; rw [← hx₁]; exact Complex.ofReal_re x₁
      have hat_qU : qU.atReal (s.sign * ψ r) = x₂ := by
        unfold Pocket.atReal; rw [← hx₂]; exact Complex.ofReal_re x₂
      have hqM_x1 : qM.chart (realPt x₁) = realPt x₂ := by
        rw [hx₁, hchart_ray r hr, ← hx₂]
      have hat_qM : qM.atReal x₁ = x₂ := by
        unfold Pocket.atReal; rw [hqM_x1]; exact Complex.ofReal_re x₂
      have hval := (inSide_valid_and_val hu hqM hqM_side hqM_base hqM0 hqM1).2 x₁ hx₁r
      show A.data.val |A.retained.atReal (s.sign * r)| = u.val |qU.atReal (s.sign * ψ r)|
      rw [hat_ret, hat_qU]
      show (u.inSide qM).val |x₁| = u.val |x₂|
      rw [hval, hat_qM]
    · rfl
  -- Construct the exact witness `v_phys := w₀.flip`!
  let w₀ : Wall :=
    ⟨A.remaining.flip.bottom, (A.remaining.flip.dil a).steps.map fun m => (|q'.atReal (s.opp.sign * m.1)|, m.2)⟩
  let v_phys : Wall := w₀.flip
  have hw0_valid : w₀.valid := by
    have hfd_v : (A.remaining.flip.dil a).valid := Wall.valid_dil ha (Wall.valid_flip hv_val)
    have hat_pos : ∀ t : ℝ, 0 < t → 0 < |q'.atReal (s.opp.sign * t)| := fun t ht => by
      have htr : s.opp.sign * t ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * t); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht
      have hmem := hq'_at_mem _ htr
      exact abs_pos.2 fun h0 => by rw [h0] at hmem; simp [Side.ray] at hmem
    have hat_sm : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
        |q'.atReal (s.opp.sign * t₁)| < |q'.atReal (s.opp.sign * t₂)| := fun t₁ t₂ ht₁ ht12 => by
      have h1 : s.opp.sign * t₁ ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * t₁); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact ht₁
      have h2 : s.opp.sign * t₂ ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * t₂); rw [← mul_assoc, N4_5G.sign_sq, one_mul]; linarith
      have hm1 := hq'_at_mem _ h1; have hm2 := hq'_at_mem _ h2
      rw [N14_1.abs_of_ray hm1, N14_1.abs_of_ray hm2]
      have hsg : s.opp.sign = 1 ∨ s.opp.sign = -1 := by cases s <;> simp [Side.opp, Side.sign]
      rcases hsg with hsg | hsg
      · have h := hq'_at_mono h1 h2 (by rw [hsg]; linarith)
        rw [hsg] at h ⊢; linarith
      · have h := hq'_at_mono h2 h1 (by rw [hsg]; linarith)
        rw [hsg] at h ⊢; linarith
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp only [w₀, Wall.pos, List.get_eq_getElem, List.getElem_map]
      exact hat_sm _ _ (hfd_v.2 ⟨i.1, by simpa [w₀] using i.2⟩)
        (hfd_v.1 (show (⟨i.1, _⟩ : (A.remaining.flip.dil a).Idx) < ⟨j.1, _⟩ from hij))
    · simp only [w₀, Wall.pos, List.get_eq_getElem, List.getElem_map]
      exact hat_pos _ (hfd_v.2 ⟨i.1, by simpa [w₀] using i.2⟩)
  have hw0_dne : ∀ i, w₀.diff i ≠ 0 := fun i => by
    simp only [w₀, Wall.diff, List.get_eq_getElem, List.getElem_map]
    exact Wall.dil_diff_ne_zero a A.remaining.flip (Wall.flip_diff_ne_zero hv_val hv_dne)
      ⟨i.1, by simpa [w₀] using i.2⟩
  have hv_phys_v : v_phys.valid := Wall.valid_flip hw0_valid
  have hv_phys_dne : ∀ i, v_phys.diff i ≠ 0 := Wall.flip_diff_ne_zero hw0_valid hw0_dne
  -- Algebraically, `((v_phys.flip.inSide q').dil a⁻¹) = A.remaining.flip`!
  have halg : ((v_phys.flip.inSide q').dil a⁻¹) = A.remaining.flip := by
    rw [show v_phys.flip = w₀ from Wall.flip_flip hw0_valid]
    exact inSide_dil_cancel ha (Wall.valid_flip hv_val) hq'_side hq'_at_mem hq'_inv_at
  -- Check `v_phys.val (ψ r) = A.remaining.val r` for all `r > 0` off the finite jump set `Set.range A.remaining.pos`!
  have hval_off : ∀ r : ℝ, 0 < r → (∀ i : A.remaining.Idx, A.remaining.pos i ≠ r) →
      v_phys.val (ψ r) = A.remaining.val r := fun r hr hne => by
    have hne_phys : ∀ j : v_phys.Idx, v_phys.pos j ≠ ψ r := by
      refine pos_ne_iff.2 fun m hm hmr => ?_
      have hst : v_phys.steps = w₀.steps.reverse.map fun m => (m.1⁻¹, m.2) :=
        congrArg Wall.steps (Wall.flip_eq hw0_valid)
      rw [hst] at hm
      obtain ⟨m₁, hm₁, rfl⟩ := List.mem_map.1 hm
      have hm₁' : m₁ ∈ (A.remaining.flip.steps.map fun m : ℝ × ℝ => (a * m.1, m.2)).map
          fun m : ℝ × ℝ => (|q'.atReal (s.opp.sign * m.1)|, m.2) := List.mem_reverse.1 hm₁
      rw [List.map_map] at hm₁'
      obtain ⟨m₂, hm₂, rfl⟩ := List.mem_map.1 hm₁'
      have hst2 : A.remaining.flip.steps = A.remaining.steps.reverse.map fun m => (m.1⁻¹, m.2) :=
        congrArg Wall.steps (Wall.flip_eq hv_val)
      rw [hst2] at hm₂
      obtain ⟨m₃, hm₃, rfl⟩ := List.mem_map.1 hm₂
      have hm₃' := List.mem_reverse.1 hm₃
      have h1 : ψ m₃.1 = ψ r := hmr
      have h2 := congrArg ψ_inv h1
      rw [hψ_left _ (pos_of_mem_steps hv_val hm₃'), hψ_left _ hr] at h2
      exact pos_ne_iff.1 hne _ hm₃' h2
    have h1 := Wall.flip_val_of_ne hv_val hr hne
    have h2 := Wall.flip_val_of_ne hv_phys_v (hψ_pos r hr) hne_phys
    have h3 : A.remaining.flip.val r⁻¹ = v_phys.flip.val (ψ r)⁻¹ := by
      rw [← halg, Wall.val_dil (inv_pos.2 ha), show r⁻¹ / a⁻¹ = a * r⁻¹ by field_simp [ha.ne', hr.ne']]
      have hpos : 0 < a * r⁻¹ := mul_pos ha (inv_pos.2 hr)
      have htr : s.opp.sign * (a * r⁻¹) ∈ s.opp.ray := by
        show 0 < s.opp.sign * (s.opp.sign * (a * r⁻¹))
        rw [← mul_assoc, N4_5G.sign_sq, one_mul]; exact hpos
      have h4 := (inSide_valid_and_val (Wall.valid_flip hv_phys_v) hq' hq'_side hq'_base
        hq'0 hq'1).2 _ htr
      have habs : |s.opp.sign * (a * r⁻¹)| = a * r⁻¹ := by
        rw [abs_mul, N14_1.abs_sign, one_mul, abs_of_pos hpos]
      rw [habs] at h4
      rw [h4]
      show _ = v_phys.flip.val (|q'.atReal (s.opp.sign * (a * r⁻¹))|⁻¹)⁻¹
      rw [inv_inv]
    linarith
  have hfinite_null : volume.restrict (Ioi (0 : ℝ)) (Set.range A.remaining.pos) = 0 :=
    (Set.toFinite _).measure_zero _
  have hv_phys_ae_r : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      v_phys.val (ψ r) = physExposed s u U (ψ r) := by
    have hnot_jump : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∉ Set.range A.remaining.pos :=
      compl_mem_ae_iff.2 hfinite_null
    have hr_pos : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 < r :=
      ae_restrict_mem measurableSet_Ioi
    filter_upwards [hv_ae, hnot_jump, hr_pos] with r hrv hnj hr
    rw [hval_off r hr (fun i hi => hnj ⟨i, hi⟩), hrv, hexp_eq r hr]
  have hv_phys_ae : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      v_phys.val y = physExposed s u U y :=
    (ae_Ioi_comp_iff_of_hasDerivAt_pos hψ_pos hψi_pos hψ_left hψ_right hψ_deriv
      (fun y => v_phys.val y = physExposed s u U y)).2 hv_phys_ae_r
  have hdesc_phys : physDescribes s u U v_phys := ⟨hv_phys_v, hv_phys_dne, hv_phys_ae⟩
  have hdesc_eps : physDescribes s u U (physRemaining s u U) :=
    Classical.epsilon_spec ⟨v_phys, hdesc_phys⟩
  have heq_phys : physRemaining s u U = v_phys :=
    wall_eq_of_ae_val hdesc_eps.1 hv_phys_v hdesc_eps.2.1 hv_phys_dne
      (by filter_upwards [hdesc_eps.2.2, hv_phys_ae] with y h1 h2; exact h1.trans h2.symm)
  exact ⟨hdesc_eps, by rw [heq_phys, halg]⟩

theorem inSide_valid_of_free {s : Side} {u : Wall} {M : Curve} (hu : u.valid)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    (u.inSide (incident M s.sign)).valid := by
  obtain ⟨-, hq, hside, -, -, h0, h1, hbase, -⟩ := incident_side_of_free hMs hMh hMfree
  exact (inSide_valid_and_val hu hq hside hbase h0 h1).1

theorem inSide_val_of_free {s : Side} {u : Wall} {M : Curve} (hu : u.valid)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    ∀ x ∈ s.ray, (u.inSide (incident M s.sign)).val |x| = u.val |(incident M s.sign).atReal x| := by
  obtain ⟨-, hq, hside, -, -, h0, h1, hbase, -⟩ := incident_side_of_free hMs hMh hMfree
  exact (inSide_valid_and_val hu hq hside hbase h0 h1).2

end IGBlueprint.Lib.N7_4