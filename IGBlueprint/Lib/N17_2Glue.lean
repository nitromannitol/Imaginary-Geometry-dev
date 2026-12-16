import IGBlueprint.Lib.N17_2Window

/-!
# Node 17.2: gluing close pieces into close curves

Step (e) of the chamber induction (answer `017-2`, §3). Two curves traverse the same countable
family of time intervals in the same order (`Data`, `hord`). The intervals are dense in `[0,1]`.
If the pieces on corresponding intervals are within `ε` in `fd`, so are the curves
(`fd_le_of_pieces`).

The common clock: `S A g u v s = ∑' j ∈ A, 2^{-j} λ_j(s)`, where `λ_j` runs from `0` to `1` across
`[u j, v j]` through the order isomorphism `g j`. It is continuous and strictly increasing
(density). It takes the same value at corresponding points of the two curves (`S_affine`), so it
yields an order isomorphism of `[0,1]` carrying each interval onto its partner along the
matching of the pieces (`exists_iso`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_2Glue

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.N17_2Moves IGBlueprint.Lib.N17_2Window

attribute [local irreducible] sdist

abbrev UI := unitInterval

theorem iso_zero (g : UI ≃o UI) : g 0 = 0 :=
  le_antisymm (calc g 0 ≤ g (g.symm 0) := g.monotone unitInterval.nonneg'
    _ = 0 := g.apply_symm_apply 0) unitInterval.nonneg'

theorem iso_one (g : UI ≃o UI) : g 1 = 1 :=
  le_antisymm unitInterval.le_one' (calc (1 : UI) = g (g.symm 1) := (g.apply_symm_apply 1).symm
    _ ≤ g 1 := g.monotone unitInterval.le_one')

/-! ### Position inside an interval -/

def clamp (a b s : ℝ) : UI := projIcc 0 1 zero_le_one ((s - a) / (b - a))

def lam (g : UI ≃o UI) (a b s : ℝ) : ℝ := (g (clamp a b s) : ℝ)

theorem lam_nonneg (g : UI ≃o UI) (a b s : ℝ) : 0 ≤ lam g a b s := (g (clamp a b s)).2.1

theorem lam_le_one (g : UI ≃o UI) (a b s : ℝ) : lam g a b s ≤ 1 := (g (clamp a b s)).2.2

theorem lam_mono (g : UI ≃o UI) {a b : ℝ} (hab : a < b) : Monotone (lam g a b) := fun s t hst =>
  Subtype.coe_le_coe.2 (g.monotone (monotone_projIcc zero_le_one
    (div_le_div_of_nonneg_right (sub_le_sub_right hst a) (sub_pos.2 hab).le)))

theorem continuous_lam (g : UI ≃o UI) (a b : ℝ) : Continuous (lam g a b) :=
  continuous_subtype_val.comp (g.continuous.comp (continuous_projIcc.comp
    ((continuous_id.sub continuous_const).div_const _)))

theorem lam_of_le (g : UI ≃o UI) {a b s : ℝ} (hab : a < b) (hs : s ≤ a) : lam g a b s = 0 := by
  have h : clamp a b s = 0 := by
    unfold clamp
    rw [projIcc_of_le_left]
    · rfl
    · rw [div_le_iff₀ (sub_pos.2 hab)]
      linarith
  simp [lam, h, iso_zero]

theorem lam_of_ge (g : UI ≃o UI) {a b s : ℝ} (hab : a < b) (hs : b ≤ s) : lam g a b s = 1 := by
  have h : clamp a b s = 1 := by
    unfold clamp
    rw [projIcc_of_right_le]
    · rfl
    · rw [le_div_iff₀ (sub_pos.2 hab)]
      linarith
  simp [lam, h, iso_one]

theorem clamp_affine {a b : ℝ} (hab : a < b) (σ : UI) : clamp a b (a + (b - a) * σ) = σ := by
  have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
  unfold clamp
  rw [show (a + (b - a) * σ - a) / (b - a) = (σ : ℝ) by field_simp; ring]
  exact projIcc_val zero_le_one σ

theorem lam_affine (g : UI ≃o UI) {a b : ℝ} (hab : a < b) (σ : UI) :
    lam g a b (a + (b - a) * σ) = g σ := by
  simp only [lam, clamp_affine hab]

theorem clamp_lt {a b s t : ℝ} (hab : a < b) (hst : s < t) (hs : s < b) (ht : a < t) :
    clamp a b s < clamp a b t := by
  rw [← Subtype.coe_lt_coe]
  simp only [clamp, coe_projIcc]
  have hba := sub_pos.2 hab
  have h1 : (s - a) / (b - a) < (t - a) / (b - a) := div_lt_div_of_pos_right (by linarith) hba
  have h2 : (s - a) / (b - a) < 1 := by rw [div_lt_one hba]; linarith
  have h3 : 0 < (t - a) / (b - a) := div_pos (by linarith) hba
  generalize (s - a) / (b - a) = α at h1 h2 h3 ⊢
  generalize (t - a) / (b - a) = β at h1 h2 h3 ⊢
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-! ### The common clock -/

def wt (A : Set ℕ) (j : ℕ) : ℝ := A.indicator (fun j => (1 / 2 : ℝ) ^ j) j

theorem wt_nonneg (A : Set ℕ) (j : ℕ) : 0 ≤ wt A j :=
  indicator_nonneg (fun _ _ => by positivity) j

theorem wt_le (A : Set ℕ) (j : ℕ) : wt A j ≤ (1 / 2 : ℝ) ^ j :=
  indicator_le_self' (fun _ _ => by positivity) j

theorem wt_of_mem {A : Set ℕ} {j : ℕ} (h : j ∈ A) : wt A j = (1 / 2 : ℝ) ^ j :=
  indicator_of_mem h _

theorem wt_of_not_mem {A : Set ℕ} {j : ℕ} (h : j ∉ A) : wt A j = 0 := by
  simp [wt, h]

def S (A : Set ℕ) (g : ℕ → UI ≃o UI) (u v : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' j, wt A j * lam (g j) (u j) (v j) s

theorem term_nonneg (A : Set ℕ) (g : ℕ → UI ≃o UI) (u v : ℕ → ℝ) (s : ℝ) (j : ℕ) :
    0 ≤ wt A j * lam (g j) (u j) (v j) s :=
  mul_nonneg (wt_nonneg A j) (lam_nonneg _ _ _ _)

theorem term_le (A : Set ℕ) (g : ℕ → UI ≃o UI) (u v : ℕ → ℝ) (s : ℝ) (j : ℕ) :
    wt A j * lam (g j) (u j) (v j) s ≤ (1 / 2 : ℝ) ^ j :=
  (mul_le_of_le_one_right (wt_nonneg A j) (lam_le_one _ _ _ _)).trans (wt_le A j)

theorem continuous_S (A : Set ℕ) (g : ℕ → UI ≃o UI) (u v : ℕ → ℝ) : Continuous (S A g u v) :=
  continuous_tsum (fun j => continuous_const.mul (continuous_lam _ _ _)) summable_geometric_two
    (fun j s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg A g u v s j)]
      exact term_le A g u v s j)

/-- Intervals inside `[0,1]`, pairwise non-overlapping, dense. -/
def Data (A : Set ℕ) (u v : ℕ → ℝ) : Prop :=
  (∀ i ∈ A, 0 ≤ u i ∧ u i < v i ∧ v i ≤ 1) ∧
  (∀ i ∈ A, ∀ j ∈ A, i ≠ j → v i ≤ u j ∨ v j ≤ u i) ∧
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ i ∈ A, (Ioo a b ∩ Ioo (u i) (v i)).Nonempty

theorem S_strictMono {A : Set ℕ} {u v : ℕ → ℝ} (hD : Data A u v) (g : ℕ → UI ≃o UI)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s < t) (h1 : t ≤ 1) : S A g u v s < S A g u v t := by
  obtain ⟨i, hi, x, ⟨hxs, hxt⟩, ⟨hxu, hxv⟩⟩ := hD.2.2 s t h0 hst h1
  obtain ⟨-, hlt, -⟩ := hD.1 i hi
  refine Summable.tsum_lt_tsum_of_nonneg (i := i) (term_nonneg A g u v s) (fun j => ?_) ?_
    (Summable.of_nonneg_of_le (term_nonneg A g u v t) (term_le A g u v t) summable_geometric_two)
  · by_cases hj : j ∈ A
    · exact mul_le_mul_of_nonneg_left (lam_mono _ (hD.1 j hj).2.1 hst.le) (wt_nonneg A j)
    · simp [wt_of_not_mem hj]
  · rw [wt_of_mem hi]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact Subtype.coe_lt_coe.2 ((g i).strictMono (clamp_lt hlt hst (by linarith) (by linarith)))

theorem S_le {A : Set ℕ} {u v : ℕ → ℝ} (hD : Data A u v) (g : ℕ → UI ≃o UI)
    {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) : S A g u v s ≤ S A g u v t := by
  rcases hst.eq_or_lt with h | h
  · rw [h]
  · exact (S_strictMono hD g h0 h h1).le

theorem S_zero {A : Set ℕ} {u v : ℕ → ℝ} (hD : Data A u v) (g : ℕ → UI ≃o UI) :
    S A g u v 0 = 0 := by
  have e : (fun j => wt A j * lam (g j) (u j) (v j) 0) = fun _ => 0 := by
    funext j
    by_cases hj : j ∈ A
    · rw [lam_of_le _ (hD.1 j hj).2.1 (hD.1 j hj).1, mul_zero]
    · rw [wt_of_not_mem hj, zero_mul]
  simp only [S, e, tsum_zero]

theorem S_one {A : Set ℕ} {u v : ℕ → ℝ} (hD : Data A u v) (g : ℕ → UI ≃o UI) :
    S A g u v 1 = ∑' j, wt A j := by
  have e : (fun j => wt A j * lam (g j) (u j) (v j) 1) = fun j => wt A j := by
    funext j
    by_cases hj : j ∈ A
    · rw [lam_of_ge _ (hD.1 j hj).2.1 (hD.1 j hj).2.2, mul_one]
    · rw [wt_of_not_mem hj, zero_mul]
  simp only [S, e]

/-- Corresponding points have the same clock value. -/
theorem S_affine {A : Set ℕ} {u v u' v' : ℕ → ℝ} (hD : Data A u v) (hD' : Data A u' v')
    (hord : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (v i ≤ u j ↔ v' i ≤ u' j))
    (g g' : ℕ → UI ≃o UI) {i : ℕ} (hi : i ∈ A) (σ τ : UI) (hστ : g i σ = g' i τ) :
    S A g u v (u i + (v i - u i) * σ) = S A g' u' v' (u' i + (v' i - u' i) * τ) := by
  obtain ⟨-, hlt, -⟩ := hD.1 i hi
  obtain ⟨-, hlt', -⟩ := hD'.1 i hi
  have hσ0 : (0 : ℝ) ≤ σ := σ.2.1
  have hσ1 : (σ : ℝ) ≤ 1 := σ.2.2
  have hτ0 : (0 : ℝ) ≤ τ := τ.2.1
  have hτ1 : (τ : ℝ) ≤ 1 := τ.2.2
  have hp1 : u i ≤ u i + (v i - u i) * σ := le_add_of_nonneg_right (mul_nonneg (by linarith) hσ0)
  have hp2 : u i + (v i - u i) * σ ≤ v i := by nlinarith
  have hq1 : u' i ≤ u' i + (v' i - u' i) * τ := le_add_of_nonneg_right (mul_nonneg (by linarith) hτ0)
  have hq2 : u' i + (v' i - u' i) * τ ≤ v' i := by nlinarith
  unfold S
  congr 1
  funext j
  by_cases hj : j ∈ A
  · congr 1
    by_cases hji : j = i
    · subst hji
      rw [lam_affine _ hlt, lam_affine _ hlt', hστ]
    · obtain ⟨-, hj1, -⟩ := hD.1 j hj
      obtain ⟨-, hj1', -⟩ := hD'.1 j hj
      rcases hD.2.1 j hj i hi hji with h | h
      · have h' := (hord j hj i hi hji).1 h
        rw [lam_of_ge _ hj1 (by linarith), lam_of_ge _ hj1' (by linarith)]
      · have h' := (hord i hi j hj (Ne.symm hji)).1 h
        rw [lam_of_le _ hj1 (by linarith), lam_of_le _ hj1' (by linarith)]
  · rw [wt_of_not_mem hj, zero_mul, zero_mul]

/-- **The common time change.** -/
theorem exists_iso {A : Set ℕ} {u v u' v' : ℕ → ℝ} (hD : Data A u v) (hD' : Data A u' v')
    (hord : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (v i ≤ u j ↔ v' i ≤ u' j)) (E : ℕ → UI ≃o UI) :
    ∃ e : UI ≃o UI, ∀ i ∈ A, ∀ σ s : UI, (s : ℝ) = u i + (v i - u i) * σ →
      (e s : ℝ) = u' i + (v' i - u' i) * E i σ := by
  let T := S A (fun _ => OrderIso.refl UI) u v
  let T' := S A (fun j => (E j).symm) u' v'
  have hT0 : T 0 = 0 := S_zero hD _
  have hT'0 : T' 0 = 0 := S_zero hD' _
  have hT1 : T 1 = ∑' j, wt A j := S_one hD _
  have hT'1 : T' 1 = ∑' j, wt A j := S_one hD' _
  have hcT : Continuous T := continuous_S _ _ _ _
  have hcT' : Continuous T' := continuous_S _ _ _ _
  have hex : ∀ s : UI, ∃ s' : UI, T' s' = T s := by
    intro s
    have hmem : T s ∈ Icc (T' 0) (T' 1) := by
      rw [hT'0, hT'1, ← hT0, ← hT1]
      exact ⟨S_le hD _ le_rfl s.2.1 s.2.2, S_le hD _ s.2.1 s.2.2 le_rfl⟩
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc zero_le_one hcT'.continuousOn hmem
    exact ⟨⟨x, hx⟩, hxe⟩
  choose F hF using hex
  have hinj' : ∀ a b : UI, T' a = T' b → a = b := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (S_strictMono hD' _ a.2.1 h b.2.2).ne
    · exact h
    · exact absurd hab (S_strictMono hD' _ b.2.1 h a.2.2).ne'
  have hFmono : StrictMono F := by
    intro a b hab
    have h1 : T' (F a) < T' (F b) := by rw [hF, hF]; exact S_strictMono hD _ a.2.1 hab b.2.2
    by_contra hc
    exact absurd h1 (not_lt.2 (S_le hD' _ (F b).2.1 (not_lt.1 hc) (F a).2.2))
  have hFsurj : Function.Surjective F := by
    intro b
    have hmem : T' b ∈ Icc (T 0) (T 1) := by
      rw [hT0, hT1, ← hT'0, ← hT'1]
      exact ⟨S_le hD' _ le_rfl b.2.1 b.2.2, S_le hD' _ b.2.1 b.2.2 le_rfl⟩
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc zero_le_one hcT.continuousOn hmem
    exact ⟨⟨x, hx⟩, hinj' _ _ (by rw [hF]; exact hxe)⟩
  refine ⟨StrictMono.orderIsoOfSurjective F hFmono hFsurj, fun i hi σ s hs => ?_⟩
  obtain ⟨h0', hlt', h1'⟩ := hD'.1 i hi
  have hq0 : (0 : ℝ) ≤ E i σ := (E i σ).2.1
  have hq1 : ((E i σ : UI) : ℝ) ≤ 1 := (E i σ).2.2
  have hmem : u' i + (v' i - u' i) * E i σ ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith, by nlinarith⟩
  have key : T s = T' (u' i + (v' i - u' i) * E i σ) := by
    rw [hs]
    exact S_affine hD hD' hord _ _ hi σ (E i σ) (by simp)
  have h2 : F s = ⟨_, hmem⟩ := hinj' _ _ (by rw [hF]; exact key)
  show ((F s : UI) : ℝ) = _
  rw [h2]

/-! ### Curves -/

def partRaw (c : Curve) (a b : ℝ) : RawCurve :=
  Classical.epsilon fun q : RawCurve => ∀ s : UI, q s = (fun x : ℝ => c.run (a + (b - a) * x)) s

theorem part_eq (c : Curve) (a b : ℝ) : c.part a b = Curve.ofRaw (partRaw c a b) := rfl

theorem partRaw_apply (c : Curve) (a b : ℝ) (s : UI) : partRaw c a b s = c.run (a + (b - a) * s) :=
  Classical.epsilon_spec (p := fun q : RawCurve =>
      ∀ s : UI, q s = (fun x : ℝ => c.run (a + (b - a) * x)) s)
    ⟨⟨fun s => c.run (a + (b - a) * s), (continuous_run c).comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))⟩, fun _ => rfl⟩ s

/-- **Step (e).** Close pieces on corresponding dense interval families give close curves. -/
theorem fd_le_of_pieces {c c' : Curve} {A : Set ℕ} {u v u' v' : ℕ → ℝ} {ε : ℝ}
    (hD : Data A u v) (hD' : Data A u' v')
    (hord : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (v i ≤ u j ↔ v' i ≤ u' j))
    (h : ∀ i ∈ A, (c.part (u i) (v i)).fd (c'.part (u' i) (v' i)) ≤ ε) : c.fd c' ≤ ε := by
  refine le_of_forall_pos_le_add fun ξ hξ => ?_
  have hE : ∀ i, ∃ E : UI ≃o UI, i ∈ A →
      mc (partRaw c (u i) (v i)) (partRaw c' (u' i) (v' i)) E < ε + ξ := by
    intro i
    by_cases hi : i ∈ A
    · have h1 : matchCost (partRaw c (u i) (v i)) (partRaw c' (u' i) (v' i)) < ε + ξ := by
        have := h i hi
        rw [part_eq, part_eq, fd_ofRaw] at this
        linarith
      obtain ⟨E, hE⟩ := exists_mc_lt h1
      exact ⟨E, fun _ => hE⟩
    · exact ⟨OrderIso.refl _, fun h => absurd h hi⟩
  choose E hE using hE
  obtain ⟨e, he⟩ := exists_iso hD hD' hord E
  have hrun : ∀ (d : Curve) (s : UI), d.run s = d.rep s := fun d s => by
    rw [run_eq, projIcc_val]
  have hG : IsClosed {s : UI | sdist (c.rep s) (c'.rep (e s)) ≤ ε + ξ} :=
    isClosed_le (continuous_sdist.comp (c.rep.continuous.prodMk (c'.rep.continuous.comp e.continuous)))
      continuous_const
  have hin : ∀ i ∈ A, ∀ s : UI, (s : ℝ) ∈ Icc (u i) (v i) →
      sdist (c.rep s) (c'.rep (e s)) ≤ ε + ξ := by
    intro i hi s hs
    obtain ⟨-, hlt, -⟩ := hD.1 i hi
    have hba := sub_pos.2 hlt
    let σ : UI := clamp (u i) (v i) s
    have hσ : (s : ℝ) = u i + (v i - u i) * σ := by
      have h1 : 0 ≤ (s - u i) / (v i - u i) := div_nonneg (by linarith [hs.1]) hba.le
      have h2 : (s - u i) / (v i - u i) ≤ 1 := by rw [div_le_one hba]; linarith [hs.2]
      simp only [σ, clamp, coe_projIcc, min_eq_right h2, max_eq_right h1]
      field_simp
      ring
    have hes := he i hi σ s hσ
    have h1' := le_mc (partRaw c (u i) (v i)) (partRaw c' (u' i) (v' i)) (E i) σ
    rw [partRaw_apply, partRaw_apply, ← hσ, ← hes, hrun c s, hrun c' (e s)] at h1'
    linarith [hE i hi]
  have hall : ∀ s : UI, sdist (c.rep s) (c'.rep (e s)) ≤ ε + ξ := by
    intro s
    have hcl : s ∈ closure {s : UI | ∃ i ∈ A, (s : ℝ) ∈ Icc (u i) (v i)} := by
      rw [Metric.mem_closure_iff]
      intro r hr
      have hs0 := s.2.1
      have hs1 := s.2.2
      obtain ⟨i, hi, x, ⟨hxa, hxb⟩, ⟨hxu, hxv⟩⟩ := hD.2.2 (max 0 (s - r / 2)) (min 1 (s + r / 2))
        (le_max_left _ _) (by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩) (min_le_left _ _)
      obtain ⟨hu0, -, hv1⟩ := hD.1 i hi
      refine ⟨⟨x, by linarith, by linarith⟩, ⟨i, hi, hxu.le, hxv.le⟩, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have := lt_of_le_of_lt (le_max_right _ _) hxa
      have := lt_of_lt_of_le hxb (min_le_right _ _)
      constructor <;> simp only <;> linarith
    refine (closure_minimal ?_ hG) hcl
    intro s' hs'
    obtain ⟨i, hi, hs''⟩ := hs'
    exact hin i hi s' hs''
  have hrep : ∀ d : Curve, Curve.ofRaw d.rep = d := fun d => N1_2.ofRaw_rep (N4_3Rep.hasRep d)
  calc c.fd c' = (Curve.ofRaw c.rep).fd (Curve.ofRaw c'.rep) := by rw [hrep, hrep]
    _ = matchCost c.rep c'.rep := fd_ofRaw _ _
    _ ≤ mc c.rep c'.rep e := matchCost_le_mc _ _ _
    _ ≤ ε + ξ := mc_le _ _ _ hall

/-- **Step (c).** Two curves with traces in a set of bounded diameter are within that diameter. -/
theorem fd_le_sDiam {c c' : Curve} {K : Set Sph} (hc : c.trace ⊆ K) (hc' : c'.trace ⊆ K)
    (hK : BddAbove {d | ∃ x ∈ K, ∃ y ∈ K, d = sdist x y}) : c.fd c' ≤ sDiam K := by
  have hrun : ∀ (d : Curve) (s : UI), d.run s = d.rep s := fun d s => by
    rw [run_eq, projIcc_val]
  have hmem : ∀ (d : Curve), d.trace ⊆ K → ∀ s : UI, d.rep s ∈ K := fun d hd s => by
    rw [← hrun]
    exact hd ⟨s, s.2, rfl⟩
  have hrep : ∀ d : Curve, Curve.ofRaw d.rep = d := fun d => N1_2.ofRaw_rep (N4_3Rep.hasRep d)
  calc c.fd c' = (Curve.ofRaw c.rep).fd (Curve.ofRaw c'.rep) := by rw [hrep, hrep]
    _ = matchCost c.rep c'.rep := fd_ofRaw _ _
    _ ≤ mc c.rep c'.rep (OrderIso.refl _) := matchCost_le_mc _ _ _
    _ ≤ sDiam K := mc_le _ _ _ fun s =>
        le_csSup hK ⟨c.rep s, hmem c hc s, c'.rep s, hmem c' hc' s, rfl⟩

end IGBlueprint.Lib.N17_2Glue
