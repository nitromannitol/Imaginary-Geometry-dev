import IGBlueprint.Lib.N11_4RnoSid
import IGBlueprint.Lib.N11_3FinOrd

/-! # Node 11.4, `NearOrd`: a side of the path goes to the same side, the end -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Rno

open IGBlueprint
open IGBlueprint.Lib.N11_1FinGeo (value_pt pt_inj pt_open)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinCyc

variable {k cL cR : ℝ} {w : Word} {a : Stage} {T : ℝ≥0∞} {S : Set ℂ} {m : ℂ → ℝ} {Y : ℂ → ℂ} {b l : ℂ → ℝ} {Bad : Finset ℝ}
  {h : ℝ → ℝ} {G : ℝ → Sph} {θ : ℝ → ℝ≥0} {L R : Set ℝ}
variable {w' : Word} {a' : Stage} {T' : ℝ≥0∞} {S' : Set ℂ} {m' : ℂ → ℝ} {Y' : ℂ → ℂ} {b' l' : ℂ → ℝ} {Bad' : Finset ℝ}
  {h' : ℝ → ℝ} {G' : ℝ → Sph} {θ' : ℝ → ℝ≥0} {L' R' : Set ℝ}

/-- A set which meets every small interval is infinite. -/
theorem inf_of_dense {lo hi : ℝ} (h : lo < hi) {E : Set ℝ}
    (hd : ∀ x y : ℝ, x < y → x ∈ Icc lo hi → y ∈ Icc lo hi → ∃ u ∈ Ioo x y, u ∉ E) : (Ioo lo hi \ E).Infinite := by
  intro hf
  have h1 : IsOpen (Ioo lo hi \ (Ioo lo hi \ E)) := isOpen_Ioo.sdiff hf.isClosed
  obtain ⟨x, hx⟩ := ((Ioo_infinite h).sdiff hf).nonempty
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 h1 x hx
  obtain ⟨u, hu, hu'⟩ := hd x (min hi (x + ρ)) (lt_min hx.1.2 (by linarith)) ⟨hx.1.1.le, hx.1.2.le⟩
    ⟨(hx.1.1.trans (lt_min hx.1.2 (by linarith))).le, min_le_left _ _⟩
  have h2 : u ∈ ball x ρ := by
    rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hu.1])]
    linarith [hu.2, min_le_right hi (x + ρ)]
  exact (hb h2).2 ⟨(hb h2).1, hu'⟩

/-- Two charts `Y ∘ M`, `Y' ∘ M'` of a common part `O` near the boundary point `x₀` of the first one. The points on the path near `x₀` have the
partner times `σ x`, in the same order; the points in `E` are left out. The point `(xq, yq)` is free and accessible in both charts. -/
structure Tie (O : Set ℂ) (M M' Y Y' : ℂ → ℂ) (S' : Set ℂ) (a' : Stage) (T' : ℝ≥0∞) (E : Set ℝ) (θ : ℝ → ℝ≥0) (L R : Set ℝ)
    (Bad' : Finset ℝ) (L' R' : Set ℝ) (x₀ r : ℝ) (σ : ℝ → ℝ≥0) (z₀ : ℂ) (γ : ℝ → ℂ) (xq yq : ℝ) : Prop where
  duo : Duo O (Y ∘ M) (Y' ∘ M')
  conn : IsPreconnected O
  base : z₀ ∈ O
  acc : Acc O (Y ∘ M) (Y' ∘ M') z₀ γ xq yq
  side : ((∀ x ∉ E, x ∈ L ∪ R → x < xq) ∧ ∀ y ∉ Bad', y ∈ L' ∪ R' → y < yq) ∨
    ((∀ x ∉ E, x ∈ L ∪ R → xq < x) ∧ ∀ y ∉ Bad', y ∈ L' ∪ R' → yq < y)
  maps : ∀ z ∈ O, M' z ∈ S'
  cont : ContinuousOn M' O
  off : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ T' → a'.η s ∉ S'
  rpos : 0 < r
  fill : ball (x₀ : ℂ) r ∩ H ⊆ (Y ∘ M) '' O
  time : ∀ x ∉ E, x ∈ L ∪ R → |x - x₀| < r → (σ x : ℝ≥0∞) ≤ T' ∧ 0 < (a'.η (σ x)).im ∧
    Tendsto (fun ζ => M' (invFunOn (Y ∘ M) O ζ)) (𝓝[H] (x : ℂ)) (𝓝 (a'.η (σ x)))
  mono : ∀ x ∉ E, x ∈ L ∪ R → |x - x₀| < r → ∀ y ∉ E, y ∈ L ∪ R → |y - x₀| < r → θ x < θ y → σ x < σ y

variable {E : Set ℝ} {O : Set ℂ} {M M' : ℂ → ℂ} {x₀ r : ℝ} {σ : ℝ → ℝ≥0} {z₀ : ℂ} {γ : ℝ → ℂ} {xq yq : ℝ}

namespace Tie

variable (t : Tie O M M' Y Y' S' a' T' E θ L R Bad' L' R' x₀ r σ z₀ γ xq yq)

include t

theorem inv_mem {ζ : ℂ} (hζ : ζ ∈ ball (x₀ : ℂ) r ∩ H) : invFunOn (Y ∘ M) O ζ ∈ O ∧ (Y ∘ M) (invFunOn (Y ∘ M) O ζ) = ζ :=
  ⟨invFunOn_mem (t.fill hζ), invFunOn_eq (t.fill hζ)⟩

omit t in
/-- Small half balls at the points near `x₀`. -/
theorem ball_sub {x : ℝ} (_hx : |x - x₀| < r) : ball (x : ℂ) (r - |x - x₀|) ⊆ ball (x₀ : ℂ) r := by
  refine ball_subset_ball' ?_
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

omit t in
theorem ev {x : ℝ} (hx : |x - x₀| < r) : ∀ᶠ ζ in 𝓝[H] (x : ℂ), ζ ∈ ball (x₀ : ℂ) r ∩ H :=
  inter_mem (mem_nhdsWithin_of_mem_nhds (mem_of_superset (ball_mem_nhds _ (sub_pos.2 hx)) (ball_sub hx))) self_mem_nhdsWithin

theorem inv_cont : ContinuousOn (invFunOn (Y ∘ M) O) (ball (x₀ : ℂ) r ∩ H) :=
  (N11_1FinGeo.inv_diff t.duo.op t.duo.d t.duo.i).continuousOn.mono t.fill

variable (hF' : Fine w' a') (hT' : T' ≤ a'.life) (hR' : Rim k cL cR w' a' T' S' m' Y' b' l' Bad' h' G' θ' L' R') (hS' : IsOpen S')

include hF' hT' hR' hS'

/-- The change of charts has a limit at the points of the path. -/
theorem lim {x : ℝ} (hx : |x - x₀| < r) (hB : x ∉ E) (hs : x ∈ L ∪ R) :
    ∃ y : Sph, Tendsto (fun ζ => pt (Y' (M' (invFunOn (Y ∘ M) O ζ)))) (𝓝[H] (x : ℂ)) (𝓝 y) ∧
      (y = pole ∨ ∃ y₀ : ℝ, y = realPt y₀ ∧ G' y₀ = pt (a'.η (σ x))) := by
  obtain ⟨h1, h2, h3⟩ := t.time x hB hs hx
  have hfin := (hR'.finite hF' hT' h1 h2).image realPt
  have key : ∀ 𝒱 : Ultrafilter ℂ, (𝒱 : Filter ℂ) ≤ 𝓝[H] (x : ℂ) → ∀ y : Sph,
      Tendsto (fun ζ => pt (Y' (M' (invFunOn (Y ∘ M) O ζ)))) 𝒱 (𝓝 y) → y ∈ insert pole (realPt '' {y₀ | G' y₀ = pt (a'.η (σ x))}) := fun 𝒱 h𝒱 y hy => by
    rcases hR'.cluster hS' (t.off _ h1) 𝒱 (φ := fun ζ => M' (invFunOn (Y ∘ M) O ζ))
      (h𝒱 (by filter_upwards [ev hx] with ζ hζ using t.maps _ (t.inv_mem hζ).1)) (h3.mono_left h𝒱) hy with h | ⟨y₀, h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨y₀, h', h.symm⟩
  obtain ⟨y, hy, hl⟩ := lim_of_finite (ψ := fun ζ => Y' (M' (invFunOn (Y ∘ M) O ζ))) (sub_pos.2 hx) (by
      refine (t.duo.d'.continuousOn.comp t.inv_cont fun ζ hζ => (t.inv_mem hζ).1).mono ?_
      exact inter_subset_inter_left _ (ball_sub hx)) (hfin.insert pole) key
  refine ⟨y, hl, ?_⟩
  rcases hy with h | ⟨y₀, h, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨y₀, rfl, h⟩

omit hF' hT' hR' hS' in
/-- An access at a point of the path. -/
theorem access {x : ℝ} (hx : |x - x₀| < r) {y : ℝ}
    (hl : Tendsto (fun ζ => pt (Y' (M' (invFunOn (Y ∘ M) O ζ)))) (𝓝[H] (x : ℂ)) (𝓝 (realPt y))) :
    ∃ γ', Acc O (Y ∘ M) (Y' ∘ M') z₀ γ' x y := by
  set ρ := r - |x - x₀| with hρ
  have hρ0 : 0 < ρ := sub_pos.2 hx
  set c : ℝ → ℂ := fun u => x + ρ / 2 * (1 - u) * Complex.I with hc
  have hin : ∀ u ∈ Ico (0 : ℝ) 1, c u ∈ ball (x₀ : ℂ) r ∩ H := fun u hu => by
    have h1 := hu.1; have h2 := hu.2
    refine ⟨ball_sub hx ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hc]
      simp only [add_sub_cancel_left]
      rw [norm_mul, Complex.norm_I, mul_one]
      have : (ρ / 2 * (1 - u) : ℂ) = ((ρ / 2 * (1 - u) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by apply mul_nonneg <;> linarith)]
      nlinarith
    · show 0 < (c u).im
      have : (c u).im = ρ / 2 * (1 - u) := by simp [hc]
      rw [this]
      apply mul_pos <;> linarith
  have hev : ∀ᶠ u : ℝ in 𝓝[<] 1, u ∈ Ico (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with u hu hu'
    exact ⟨le_of_lt hu', hu⟩
  have hlx : Tendsto c (𝓝[<] 1) (𝓝[H] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hev] with u hu using (hin u hu).2⟩
    have : ContinuousAt c 1 := by simp only [hc]; fun_prop
    have h := this.tendsto
    simp only [hc] at h
    norm_num at h
    exact h.mono_left nhdsWithin_le_nhds
  have hj : JoinedIn O z₀ (invFunOn (Y ∘ M) O (c 0)) := by
    have h1 := (t.duo.op.isConnected_iff_isPathConnected).1 ⟨⟨_, t.base⟩, t.conn⟩
    exact h1.joinedIn _ t.base _ (t.inv_mem (hin 0 ⟨le_rfl, zero_lt_one⟩)).1
  refine N11_3Fin.acc_pre hj (γ := fun u => invFunOn (Y ∘ M) O (c u)) ⟨?_, rfl, fun u hu => (t.inv_mem (hin u hu)).1, ?_, ?_⟩
  · exact t.inv_cont.comp (by simp only [hc]; fun_prop) hin
  · refine (tendsto_nhds_of_tendsto_nhdsWithin hlx).congr' ?_
    filter_upwards [hev] with u hu using (t.inv_mem (hin u hu)).2.symm
  · have h1 : ContinuousAt value (realPt y) := N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
    exact h1.tendsto.comp (hl.comp hlx)

/-- **Order near `x₀`.** Among infinitely many points of the path near `x₀` there is one whose partner is good; both pairs have the same order. -/
theorem second {y₀ : ℝ} (hx₀ : x₀ ∉ E) (hs₀ : x₀ ∈ L ∪ R) (hy₀ : y₀ ∉ Bad')
    (hl₀ : Tendsto (fun ζ => pt (Y' (M' (invFunOn (Y ∘ M) O ζ)))) (𝓝[H] (x₀ : ℂ)) (𝓝 (realPt y₀)))
    {X : Set ℝ} (hX : X.Infinite) (hXr : ∀ x ∈ X, |x - x₀| < r ∧ x ∉ E ∧ x ∈ L ∪ R)
    (hθ : ∀ x ∈ X, ∀ y ∈ X, θ x = θ y → x = y) (hθ0 : ∀ x ∈ X, θ x ≠ θ x₀) :
    (y₀ ∈ L' ∪ R' ∧ θ' y₀ = σ x₀) ∧ ∃ x ∈ X, ∃ y : ℝ, y ∉ Bad' ∧ y ∈ L' ∪ R' ∧ θ' y = σ x ∧ (x₀ < x ↔ y₀ < y) ∧ y₀ ≠ y := by
  have h00 : |x₀ - x₀| < r := by simpa using t.rpos
  -- the partner times are different
  have hσ : ∀ x, |x - x₀| < r → x ∉ E → x ∈ L ∪ R → ∀ y, |y - x₀| < r → y ∉ E → y ∈ L ∪ R → θ x ≠ θ y → σ x ≠ σ y :=
    fun x a1 a2 a3 y b1 b2 b3 hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact (t.mono x a2 a3 a1 y b2 b3 b1 h).ne
      · exact (t.mono y b2 b3 b1 x a2 a3 a1 h).ne'
  have hη : ∀ {s s' : ℝ≥0}, (s : ℝ≥0∞) < T' → (s' : ℝ≥0∞) < T' → a'.η s = a'.η s' → s = s' := fun h1 h2 e =>
    hF'.simple.1 (show _ < a'.life from h1.trans_le hT') (show _ < a'.life from h2.trans_le hT') e
  have hy0 : y₀ ∈ L' ∪ R' ∧ θ' y₀ = σ x₀ := by
    obtain ⟨y, h1, h2⟩ := t.lim hF' hT' hR' hS' h00 hx₀ hs₀
    have : (𝓝[H] (x₀ : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x₀
    have e := tendsto_nhds_unique hl₀ h1
    obtain ⟨h3, h4, -⟩ := t.time x₀ hx₀ hs₀ h00
    rcases h2 with h | ⟨y₁, h, h'⟩
    · exact absurd (e.trans h) (OnePoint.coe_ne_infty _)
    · have : y₀ = y₁ := by
        have := pt_inj (show pt _ = pt _ from e.trans h); exact_mod_cast this
      subst this
      exact hR'.time hF' hT' hy₀ h3 h4 h'
  refine ⟨hy0, ?_⟩
  -- the points without the end of the path
  set X' : Set ℝ := X \ {x | (σ x : ℝ≥0∞) = T'} with hX'
  have hX'i : X'.Infinite := by
    refine (hX.sdiff (t := X ∩ {x | (σ x : ℝ≥0∞) = T'}) (Subsingleton.finite fun x hx y hy => ?_)).mono fun x hx =>
      ⟨hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩
    by_contra hne
    obtain ⟨a1, a2, a3⟩ := hXr x hx.1
    obtain ⟨b1, b2, b3⟩ := hXr y hy.1
    exact hσ x a1 a2 a3 y b1 b2 b3 (fun e => hne (hθ x hx.1 y hy.1 e))
      (ENNReal.coe_injective ((show (σ x : ℝ≥0∞) = T' from hx.2).trans (show (σ y : ℝ≥0∞) = T' from hy.2).symm))
  have hX'l : ∀ x ∈ X', (σ x : ℝ≥0∞) < T' := fun x hx => by
    obtain ⟨a1, a2, a3⟩ := hXr x hx.1
    exact lt_of_le_of_ne (t.time x a2 a3 a1).1 hx.2
  choose! Λ hΛ hΛ' using fun x (hx : x ∈ X') => t.lim hF' hT' hR' hS' (hXr x hx.1).1 (hXr x hx.1).2.1 (hXr x hx.1).2.2
  have hinj : InjOn Λ X' := fun x hx y hy e => by
    obtain ⟨a1, a2, a3⟩ := hXr x hx.1
    obtain ⟨b1, b2, b3⟩ := hXr y hy.1
    by_contra hne
    have : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
    have : (𝓝[H] (y : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot y
    have h1 := hΛ y hy
    have h2 := hΛ' y hy
    rw [← e] at h1 h2
    have h3 := hR'.sep_lim (φ := fun ζ => M' (invFunOn (Y ∘ M) O ζ)) (φ' := fun ζ => M' (invFunOn (Y ∘ M) O ζ))
      (by filter_upwards [ev a1] with ζ hζ using t.maps _ (t.inv_mem hζ).1)
      (by filter_upwards [ev b1] with ζ hζ using t.maps _ (t.inv_mem hζ).1)
      (t.time x a2 a3 a1).2.2 (t.time y b2 b3 b1).2.2 (y := Λ x) (by
        rcases hΛ' x hx with h | h
        · exact Or.inl h
        · rcases h2 with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨h, h'⟩) (hΛ x hx) h1
    exact hσ x a1 a2 a3 y b1 b2 b3 (fun e => hne (hθ x hx.1 y hy.1 e)) (hη (hX'l x hx) (hX'l y hy) h3)
  obtain ⟨x, hx, hxg⟩ : ∃ x ∈ X', Λ x ∉ insert pole (realPt '' (Bad' : Set ℝ)) := by
    by_contra hn
    push Not at hn
    exact hX'i.image hinj (((Bad'.finite_toSet.image realPt).insert pole).subset (by rintro _ ⟨x, hx, rfl⟩; exact hn x hx))
  obtain ⟨a1, a2, a3⟩ := hXr x hx.1
  obtain ⟨y, e1, e2⟩ := (hΛ' x hx).resolve_left fun h => hxg (Or.inl h)
  have hyB : y ∉ Bad' := fun h => hxg (Or.inr ⟨y, h, e1.symm⟩)
  obtain ⟨h3, h4, -⟩ := t.time x a2 a3 a1
  obtain ⟨h5, h6⟩ := hR'.time hF' hT' hyB h3 h4 e2
  have hne : y₀ ≠ y := fun e => hσ x a1 a2 a3 x₀ h00 hx₀ hs₀ (hθ0 x hx.1) (by rw [← h6, ← e, hy0.2])
  have hnx : x₀ ≠ x := fun e => hθ0 x hx.1 (by rw [e])
  refine ⟨x, hx.1, y, hyB, h5, h6, ?_, hne⟩
  obtain ⟨γ₁, A₁⟩ := t.access h00 hl₀
  obtain ⟨γ₂, A₂⟩ := t.access a1 (e1 ▸ hΛ x hx)
  rcases t.side with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · have p1 := s1 x₀ hx₀ hs₀; have p2 := s1 x a2 a3; have p3 := s2 y₀ hy₀ hy0.1; have p4 := s2 y hyB h5
    have key := cyc t.duo t.acc A₁ A₂ p1.ne' hnx p2.ne p3.ne' hne p4.ne
    constructor
    · intro h
      rcases key.1 (Or.inr (Or.inl ⟨h, p2⟩)) with h | h | h
      · linarith [h.1]
      · exact h.1
      · linarith [h.2]
    · intro h
      rcases key.2 (Or.inr (Or.inl ⟨h, p4⟩)) with h | h | h
      · linarith [h.1]
      · exact h.1
      · linarith [h.2]
  · have p1 := s1 x₀ hx₀ hs₀; have p2 := s1 x a2 a3; have p3 := s2 y₀ hy₀ hy0.1; have p4 := s2 y hyB h5
    have key := cyc t.duo t.acc A₁ A₂ p1.ne hnx p2.ne' p3.ne hne p4.ne'
    constructor
    · intro h
      rcases key.1 (Or.inl ⟨p1, h⟩) with h | h | h
      · exact h.2
      · linarith [h.2]
      · linarith [h.1]
    · intro h
      rcases key.2 (Or.inl ⟨p3, h⟩) with h | h | h
      · exact h.2
      · linarith [h.2]
      · linarith [h.1]

variable (hR : Rim k cL cR w a T S m Y b l Bad h G θ L R)

include hR

/-- **Left goes to left, right to right.** -/
theorem keep {y₀ : ℝ} (hE : ∀ x ∉ E, x ∉ Bad) (hd : ∀ x y : ℝ, x < y → Ioo x y ⊆ L ∨ Ioo x y ⊆ R → ∃ u ∈ Ioo x y, u ∉ E) (hx₀ : x₀ ∉ E) (hs₀ : x₀ ∈ L ∪ R) (hy₀ : y₀ ∉ Bad')
    (hl₀ : Tendsto (fun ζ => pt (Y' (M' (invFunOn (Y ∘ M) O ζ)))) (𝓝[H] (x₀ : ℂ)) (𝓝 (realPt y₀))) :
    (x₀ ∈ L ∧ y₀ ∈ L') ∨ (x₀ ∈ R ∧ y₀ ∈ R') := by
  have h00 : |x₀ - x₀| < r := by simpa using t.rpos
  rcases hs₀ with hs | hs
  · obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hR.opL x₀ hs
    set X : Set ℝ := Ioo x₀ (x₀ + min r ρ) \ E with hX
    have hm : 0 < min r ρ := lt_min t.rpos hρ
    have hXi : X.Infinite := inf_of_dense (by linarith) fun x y h1 h2 h3 => hd x y h1 (Or.inl fun u hu => hb (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, h2.1, h2.2, h3.1, h3.2, min_le_right r ρ]))
    have hXL : ∀ x ∈ X, x ∈ L := fun x hx => hb (by
      rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith [hx.1.1])]
      linarith [hx.1.2, min_le_right r ρ])
    have hinc : ∀ x ∈ X, ∀ y ∈ X, x < y → θ x < θ y := fun x hx y hy h => hR.incL x (hE _ hx.2) y (hE _ hy.2) (hXL x hx) (hXL y hy) h
    have hin0 : ∀ x ∈ X, θ x₀ < θ x := fun x hx => hR.incL x₀ (hE _ hx₀) x (hE _ hx.2) hs (hXL x hx) hx.1.1
    have hXr : ∀ x ∈ X, |x - x₀| < r ∧ x ∉ E ∧ x ∈ L ∪ R := fun x hx => ⟨by
      rw [abs_of_pos (by linarith [hx.1.1])]
      linarith [hx.1.2, min_le_left r ρ], hx.2, Or.inl (hXL x hx)⟩
    obtain ⟨⟨h1, h2⟩, x, hx, y, h3, h4, h5, h6, -⟩ := t.second hF' hT' hR' hS' hx₀ (Or.inl hs) hy₀ hl₀ hXi hXr
      (fun x hx y hy e => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact (hinc x hx y hy h).ne e
        · exact (hinc y hy x hx h).ne' e) fun x hx => (hin0 x hx).ne'
    refine Or.inl ⟨hs, h1.resolve_right fun h7 => ?_⟩
    have h8 := h6.1 hx.1.1
    have h9 : y ∈ R' := h4.resolve_left fun h => absurd (hR'.sep y h y₀ h7) (not_lt.2 h8.le)
    have h10 := hR'.decR y₀ hy₀ y h3 h7 h9 h8
    rw [h5, h2] at h10
    exact absurd h10 (not_lt.2 (t.mono x₀ hx₀ (Or.inl hs) h00 x hx.2 (Or.inl (hXL x hx)) (hXr x hx).1 (hin0 x hx)).le)
  · obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hR.opR x₀ hs
    set X : Set ℝ := Ioo (x₀ - min r ρ) x₀ \ E with hX
    have hm : 0 < min r ρ := lt_min t.rpos hρ
    have hXi : X.Infinite := inf_of_dense (by linarith) fun x y h1 h2 h3 => hd x y h1 (Or.inr fun u hu => hb (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2, h2.1, h2.2, h3.1, h3.2, min_le_right r ρ]))
    have hXL : ∀ x ∈ X, x ∈ R := fun x hx => hb (by
      rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith [hx.1.2])]
      linarith [hx.1.1, min_le_right r ρ])
    have hinc : ∀ x ∈ X, ∀ y ∈ X, x < y → θ y < θ x := fun x hx y hy h => hR.decR x (hE _ hx.2) y (hE _ hy.2) (hXL x hx) (hXL y hy) h
    have hin0 : ∀ x ∈ X, θ x₀ < θ x := fun x hx => hR.decR x (hE _ hx.2) x₀ (hE _ hx₀) (hXL x hx) hs hx.1.2
    have hXr : ∀ x ∈ X, |x - x₀| < r ∧ x ∉ E ∧ x ∈ L ∪ R := fun x hx => ⟨by
      rw [abs_of_neg (by linarith [hx.1.2])]
      linarith [hx.1.1, min_le_left r ρ], hx.2, Or.inr (hXL x hx)⟩
    obtain ⟨⟨h1, h2⟩, x, hx, y, h3, h4, h5, h6, h6'⟩ := t.second hF' hT' hR' hS' hx₀ (Or.inr hs) hy₀ hl₀ hXi hXr
      (fun x hx y hy e => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact (hinc x hx y hy h).ne' e
        · exact (hinc y hy x hx h).ne e) fun x hx => (hin0 x hx).ne'
    refine Or.inr ⟨hs, h1.resolve_left fun h7 => ?_⟩
    have h8 : y < y₀ := lt_of_le_of_ne (not_lt.1 fun h => absurd (h6.2 h) (not_lt.2 hx.1.2.le)) h6'.symm
    have h9 : y ∈ L' := h4.resolve_right fun h => absurd (hR'.sep y₀ h7 y h) (not_lt.2 h8.le)
    have h10 := hR'.incL y h3 y₀ hy₀ h9 h7 h8
    rw [h5, h2] at h10
    exact absurd h10 (not_lt.2 (t.mono x₀ hx₀ (Or.inr hs) h00 x hx.2 (Or.inr (hXL x hx)) (hXr x hx).1 (hin0 x hx)).le)

end Tie

end IGBlueprint.Lib.N11_4Rno
