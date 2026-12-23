import IGBlueprint.Lib.N30_1FinKoebeDecayWords

/-!
# Node 30.1, Koebe's circle domain theorem: neighbouring copies are reflected copies

`cp_reflect`: for a word `w ++ [j]` which is reached after `i` steps, there is one holomorphic map on
the annulus `Ann q⁻¹ q` which is (up to conjugation) the copy `w` of the ring `j` outside the unit
circle, and the copy `w ++ [j]` of the same ring, reflected, inside the unit circle.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N30_1FinKoebe

open IGBlueprint

theorem ann_isOpen (a b : ℝ) : IsOpen (Ann a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem ann_sub {q : ℝ} (hq : 1 < q) : Ann 1 q ⊆ Ann q⁻¹ q := fun _ h =>
  ⟨(inv_lt_one_of_one_lt₀ hq).trans h.1, h.2⟩

theorem norm_conj_inv (ζ : ℂ) : ‖(starRingEnd ℂ ζ)⁻¹‖ = ‖ζ‖⁻¹ := by simp

theorem conj_inv_mem {q : ℝ} (hq : 1 < q) {ζ : ℂ} (h : ζ ∈ Ann q⁻¹ 1) :
    (starRingEnd ℂ ζ)⁻¹ ∈ Ann 1 q := by
  have h0 : 0 < ‖ζ‖ := (inv_pos.2 (by linarith)).trans h.1
  refine ⟨?_, ?_⟩
  · rw [norm_conj_inv]; exact (one_lt_inv₀ h0).2 h.2
  · rw [norm_conj_inv]; exact inv_lt_of_inv_lt₀ (by linarith) h.1

theorem conj_inv_inv (ζ : ℂ) : (starRingEnd ℂ (starRingEnd ℂ ζ)⁻¹)⁻¹ = ζ := by simp

/-- A ring around a closed disc comes close to the disc at its inner end. -/
theorem ring_near {c : ℂ} {r q : ℝ} {u : ℂ → ℂ} (hq : 1 < q) (hu : Ring (closedBall c r) q u) :
    ∀ ε > 0, ∃ s > 1, ∀ ζ ∈ Ann 1 s, ‖u ζ - c‖ < r + ε := by
  intro ε hε
  let s : ℕ → ℝ := fun k => 1 + (q - 1) / (k + 2)
  have hs1 : ∀ k, 1 < s k := fun k => by
    have : 0 < (q - 1) / (k + 2) := div_pos (by linarith) (by positivity)
    simp only [s]; linarith
  have hsq : ∀ k, s k < q := fun k => by
    have : (q - 1) / (k + 2) < q - 1 := div_lt_self (by linarith) (by
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith)
    simp only [s]; linarith
  have hsa : ∀ k, s (k + 1) ≤ s k := fun k => by
    simp only [s]
    have : (q - 1) / ((k + 1 : ℕ) + 2) ≤ (q - 1) / (k + 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by push_cast; linarith)
    linarith
  have hsl : Tendsto s atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (q - 1) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using h1.const_add 1
  let T : ℕ → Set ℂ := fun k =>
    (closedBall c r ∪ u '' {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s k}) \ ball c (r + ε)
  have hTc : ∀ k, IsCompact (T k) := fun k => (hu.cpt _ (hs1 k) (hsq k)).diff isOpen_ball
  by_contra hcon
  push Not at hcon
  have hne : ∀ k, (T k).Nonempty := fun k => by
    obtain ⟨ζ, h1, h2⟩ := hcon (s k) (hs1 k)
    refine ⟨u ζ, Or.inr ⟨ζ, ⟨h1.1, h1.2.le⟩, rfl⟩, ?_⟩
    rw [mem_ball, dist_eq_norm]
    exact not_lt.2 h2
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun k => by
      refine sdiff_subset_sdiff_left (union_subset_union_right _ (image_mono ?_))
      exact fun ζ h => ⟨h.1, h.2.trans (hsa k)⟩) hne (hTc 0) (fun k => (hTc k).isClosed)
  rw [mem_iInter] at hx
  have hex : ∀ k, ∃ ζ, (1 < ‖ζ‖ ∧ ‖ζ‖ ≤ s k) ∧ u ζ = x := fun k => by
    rcases (hx k).1 with h1 | h1
    · refine absurd (closedBall_subset_ball (by linarith) h1) (hx k).2
    · exact h1
  obtain ⟨ζ₀, h0, hx0⟩ := hex 0
  have hall : ∀ k, ‖ζ₀‖ ≤ s k := fun k => by
    obtain ⟨ζ, h1, h2⟩ := hex k
    have : ζ = ζ₀ := hu.inj ⟨h1.1, h1.2.trans_lt (hsq k)⟩ ⟨h0.1, h0.2.trans_lt (hsq 0)⟩
      (h2.trans hx0.symm)
    rw [← this]; exact h1.2
  exact absurd (ge_of_tendsto' hsl hall) (not_le.2 h0.1)

variable {n : ℕ} [NeZero n] {c : ℕ → ℂ} {r : ℕ → ℝ} {h : ℕ → ℂ → ℂ}
  {K : ℕ → Fin n → Set ℂ} {q R : ℝ} {ψ : Fin n → ℂ → ℂ}

theorem rings_zero (hs : Setup K q R ψ c r h) : Rings (K 0) q ψ := hs.rings 0

theorem ring_dom (hs : Setup K q R ψ c r h) (j : Fin n) : MapsTo (ψ j) (Ann 1 q) (dom (K 0)) := by
  intro ζ hζ hx
  obtain ⟨l, hl⟩ := mem_iUnion.1 hx
  by_cases hjl : j = l
  · subst hjl
    exact (((rings_zero hs).ring j).disj.le_bot ⟨mem_image_of_mem _ hζ, hl⟩).elim
  · exact (((rings_zero hs).off j l hjl).le_bot ⟨mem_image_of_mem _ hζ, hl⟩).elim

/-- `v` glues the copies `w` and `w ++ [j]` of the ring `j` along the unit circle. -/
structure Glue (K : ℕ → Fin n → Set ℂ) (q : ℝ) (ψ : Fin n → ℂ → ℂ) (c : ℕ → ℂ) (r : ℕ → ℝ)
    (h : ℕ → ℂ → ℂ) (i : ℕ) (w : List (Fin n)) (j : Fin n) (v : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ v (Ann q⁻¹ q)
  out : ∀ ζ ∈ Ann 1 q, v ζ = tw w.length (cp c r h i w (ψ j ζ))
  inn : ∀ ζ ∈ Ann 1 q, v (starRingEnd ℂ ζ)⁻¹ = tw w.length (cp c r h i (w ++ [j]) (ψ j ζ))

/-- The inner half, with the unit circle, lies in the hole of the first letter of `w ++ [j]`. -/
theorem Glue.inner (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} {j k : Fin n} {v : ℂ → ℂ}
    (hv : Glue K q ψ c r h i w j v) (hj : Val i (w ++ [j])) (hk : (w ++ [j]).head? = some k)
    {ζ : ℂ} (hζ : ζ ∈ Ann q⁻¹ q) (h1 : ‖ζ‖ ≤ 1) : tw w.length (v ζ) ∈ K i k := by
  have hq : 1 < q := (rings_zero hs).one_lt
  have hq0 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hlt : ∀ η ∈ Ann q⁻¹ 1, tw w.length (v η) ∈ K i k := by
    intro η hη
    have h2 := conj_inv_mem hq hη
    have h3 := hv.inn _ h2
    rw [conj_inv_inv] at h3
    rw [h3, tw_tw]
    have h4 := cp_maps hs hj (ring_dom hs j h2)
    cases hwj : w ++ [j] with
    | nil => simp at hwj
    | cons l u =>
      rw [hwj] at h4 hk
      have : l = k := by simpa using hk
      subst this
      exact h4
  rcases h1.lt_or_eq with h1 | h1
  · exact hlt ζ ⟨hζ.1, h1⟩
  · have hcl : IsClosed (K i k) := ((hs.cfg i).comp k).isClosed
    have hvc : ContinuousAt v ζ := (hv.diff.differentiableAt ((ann_isOpen _ _).mem_nhds hζ)).continuousAt
    have hc : ContinuousAt (fun η => tw w.length (v η)) ζ := (continuous_tw _).continuousAt.comp hvc
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
      have : Continuous (fun t : ℝ => (t : ℂ) * ζ) := by fun_prop
      have h2 := this.tendsto 1
      simp only [ofReal_one, one_mul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine hcl.mem_of_tendsto (hc.tendsto.comp ht) ?_
    have h3 : Ioo q⁻¹ (1 : ℝ) ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT hq0
    filter_upwards [h3] with t ht
    apply hlt
    have h0 : 0 < t := (inv_pos.2 (by linarith)).trans ht.1
    have : ‖(t : ℂ) * ζ‖ = t := by rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact ⟨by rw [this]; exact ht.1, by rw [this]; exact ht.2⟩

theorem Glue.outside (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} {j k : Fin n} {v : ℂ → ℂ}
    (hv : Glue K q ψ c r h i w j v) (hw : Val i w) (hj : Val i (w ++ [j]))
    (hk : (w ++ [j]).head? ≠ some k) {ζ : ℂ} (hζ : ζ ∈ Ann q⁻¹ q) :
    tw w.length (v ζ) ∈ (K i k)ᶜ := by
  rcases le_or_gt ‖ζ‖ 1 with h1 | h1
  · obtain ⟨l, hl⟩ : ∃ l, (w ++ [j]).head? = some l := by
      cases w with
      | nil => exact ⟨j, rfl⟩
      | cons a w => exact ⟨a, rfl⟩
    have h2 := hv.inner hs hj hl hζ h1
    have hlk : l ≠ k := fun e => hk (by rw [hl, e])
    exact ((hs.cfg i).disj l k hlk).subset_compl_right h2
  · have h2 : ζ ∈ Ann 1 q := ⟨h1, hζ.2⟩
    rw [hv.out ζ h2, tw_tw]
    refine cp_off hs hw ?_ (ring_dom hs j h2)
    cases w with
    | nil => simp
    | cons a w => simpa using hk

theorem Glue.bound (hs : Setup K q R ψ c r h) {i : ℕ} {w : List (Fin n)} {j : Fin n} {v : ℂ → ℂ}
    (hv : Glue K q ψ c r h i w j v) (hw : Val i w) (hj : Val i (w ++ [j])) {ζ : ℂ}
    (hζ : ζ ∈ Ann q⁻¹ q) : ‖v ζ‖ < R := by
  have key : tw w.length (v ζ) ∈ ball (0 : ℂ) R := by
    rcases le_or_gt ‖ζ‖ 1 with h1 | h1
    · obtain ⟨l, hl⟩ : ∃ l, (w ++ [j]).head? = some l := by
        cases w with
        | nil => exact ⟨j, rfl⟩
        | cons a w => exact ⟨a, rfl⟩
      exact hs.far i l (Or.inl (hv.inner hs hj hl hζ h1))
    · have h2 : ζ ∈ Ann 1 q := ⟨h1, hζ.2⟩
      rw [hv.out ζ h2, tw_tw]
      cases w with
      | nil => rw [cp_nil]; exact hs.far i j (Or.inr ⟨ζ, h2, rfl⟩)
      | cons a w => exact hs.far i a (Or.inl (cp_maps hs hw (ring_dom hs j h2)))
  rwa [mem_ball_zero_iff, norm_tw] at key

/-- **Reflection**: neighbouring copies are glued. -/
theorem cp_reflect (hR : GoalReflect) (hs : Setup K q R ψ c r h) (i : ℕ) :
    ∀ (w : List (Fin n)) (j : Fin n), Val i w → Val i (w ++ [j]) →
      ∃ v, Glue K q ψ c r h i w j v := by
  have hq : 1 < q := (rings_zero hs).one_lt
  have hd : ∀ i, ∀ y ∈ (K i (sg n i))ᶜ, DifferentiableAt ℂ (h i) y := fun i y hy =>
    (hs.uni i).diff.differentiableAt (((hs.cfg i).comp _).isClosed.isOpen_compl.mem_nhds hy)
  induction i with
  | zero =>
    intro w j _ hj
    cases w <;> cases hj
  | succ i ih =>
    -- one more step which does not concern the first letter
    have stepA : ∀ (w : List (Fin n)) (j : Fin n), Val i w → Val i (w ++ [j]) →
        (w ++ [j]).head? ≠ some (sg n i) → cp c r h (i + 1) w = h i ∘ cp c r h i w →
        cp c r h (i + 1) (w ++ [j]) = h i ∘ cp c r h i (w ++ [j]) →
        ∃ v, Glue K q ψ c r h (i + 1) w j v := by
      intro w j hw hj hk e1 e2
      obtain ⟨v, hv⟩ := ih w j hw hj
      refine ⟨(tw w.length ∘ h i ∘ tw w.length) ∘ v, ?_, ?_, ?_⟩
      · intro ζ hζ
        have h1 := hv.outside hs hw hj hk hζ
        have h2 := tw_conj_diff w.length (hd i _ h1)
        rw [tw_tw] at h2
        exact (DifferentiableAt.comp ζ h2
          (hv.diff.differentiableAt ((ann_isOpen _ _).mem_nhds hζ))).differentiableWithinAt
      · intro ζ hζ
        simp only [Function.comp_apply, hv.out ζ hζ, tw_tw, e1]
      · intro ζ hζ
        simp only [Function.comp_apply, hv.inn ζ hζ, tw_tw, e2]
    intro w j hw hj
    cases w with
    | nil =>
      by_cases hji : j = sg n i
      · subst hji
        have hring := (hs.rings (i + 1)).ring (sg n i)
        rw [hs.hole i] at hring
        have hout : ∀ ζ ∈ Ann 1 q, h i (it h i (ψ (sg n i) ζ)) ∈ (closedBall (c i) (r i))ᶜ :=
          fun ζ hζ => (hs.img i).mapsTo (by
            have := cp_off hs (Val.nil i) (k := sg n i) (by simp) (ring_dom hs (sg n i) hζ)
            rwa [cp_nil] at this)
        obtain ⟨v, h1, -, h3, h4⟩ := hR q (it h (i + 1) ∘ ψ (sg n i)) (c i) (r i) hq (hs.pos i)
          hring.diff hring.inj (fun ζ hζ => by
            have := hout ζ hζ
            change r i < ‖h i (it h i (ψ (sg n i) ζ)) - c i‖
            simpa [mem_closedBall, dist_eq_norm] using this) (ring_near hq hring)
        refine ⟨v, h1, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
        · rw [h3 hζ, cp_nil]; rfl
        · rw [h4 ζ hζ]
          change _ = cp c r h (i + 1) [sg n i] _
          rw [cp_new, cp_nil]; rfl
      · cases hj with
        | new => exact absurd rfl hji
        | old _ _ _ hj' _ =>
          exact stepA [] j (Val.nil i) hj' (by simpa using hji) (by rw [cp]) (cp_old i [] hji)
    | cons k w =>
      cases hw with
      | new _ _ hw' hk =>
        have hj' : Val i (w ++ [j]) ∧ (w ++ [j]).head? ≠ some (sg n i) := by
          cases hj with
          | new _ _ h1 h2 => exact ⟨h1, h2⟩
          | old _ _ _ _ h2 => exact absurd rfl h2
        obtain ⟨v, hv⟩ := ih w j hw' hj'.1
        refine ⟨(tw (w.length + 1) ∘ rf (c i) (r i) ∘ h i ∘ tw w.length) ∘ v, ?_, ?_, ?_⟩
        · intro ζ hζ
          have h1 := hv.outside hs hw' hj'.1 hj'.2 hζ
          have hne : h i (tw w.length (v ζ)) ≠ c i := by
            intro he
            have := (hs.img i).mapsTo h1
            rw [he] at this
            exact this (mem_closedBall_self (hs.pos i).le)
          have h2 := tw_rf_diff w.length (r := r i) (hd i _ h1) hne
          rw [tw_tw] at h2
          exact (DifferentiableAt.comp ζ h2
            (hv.diff.differentiableAt ((ann_isOpen _ _).mem_nhds hζ))).differentiableWithinAt
        · intro ζ hζ
          simp only [Function.comp_apply, hv.out ζ hζ, tw_tw, cp_new, List.length_cons]
        · intro ζ hζ
          simp only [Function.comp_apply, hv.inn ζ hζ, tw_tw, cp_new, List.length_cons,
            List.cons_append]
      | old _ _ _ hw' hk =>
        have hj' : Val i (k :: (w ++ [j])) := by
          cases hj with
          | new => exact absurd rfl hk
          | old _ _ _ h1 _ => exact h1
        exact stepA (k :: w) j hw' hj' (by simpa using hk) (cp_old i w hk) (cp_old i (w ++ [j]) hk)

end IGBlueprint.Lib.N30_1FinKoebe
