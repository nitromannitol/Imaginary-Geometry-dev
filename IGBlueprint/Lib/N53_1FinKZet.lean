import IGBlueprint.Lib.N53_1FinKPas

/-!
# Node 53.1, `HostStep`: the ray of a mark as a path in the closed half-plane

`Zet`: the ray of the mark, seen in the half-plane, up to a time `T₁` shortly after the time `T` at which it merges with its own wall. `zet` gives it from `land`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Ridge Mat)

/-- A path in a compact set is continuous if its image under an injective map is. -/
theorem inj_cont {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K) (hi : InjOn f K) {ζ : ℝ → ℂ} {J : Set ℝ} (hm : MapsTo ζ J K)
    (hc : ContinuousOn (fun r => f (ζ r)) J) : ContinuousOn ζ J := by
  rw [continuousOn_iff_continuous_domRestrict] at hf hc ⊢
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : IsClosedEmbedding (K.domRestrict f) := hf.isClosedEmbedding fun x y e => Subtype.ext (hi x.2 y.2 e)
  have h2 : Continuous fun r : J => (⟨ζ r, hm r.2⟩ : K) := he.isInducing.continuous_iff.2 hc
  exact continuous_subtype_val.comp h2

namespace Pln
variable {k : ℝ} {E E' : ℂ → PlaneRay} {S : Set ℂ} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {z u : ℂ} {q : ℕ → ℂ} {i m : ℕ}

/-- The ray of the mark in the closed half-plane. -/
structure Zet (_ : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u) (s : Side) (b : ℝ → ℂ) (M : Set ℂ) (T T₁ : ℝ) (ζ : ℝ → ℂ) : Prop where
  lt : T < T₁
  cont : ContinuousOn ζ (Iic T₁)
  cl : ∀ r ≤ T₁, ζ r ∈ closure H
  ne : ∀ r ≤ T₁, ζ r ≠ 0
  val : ∀ r ≤ T₁, l.liftMap (ζ r) = b r
  mem : ∀ r ≤ T, ζ r ∈ M
  last : (ζ T).im = 0 ∧ 0 < s.sign * (ζ T).re
  aft : ∀ r ∈ Icc T T₁, (ζ r).im = 0
  mono : StrictMonoOn (fun r => s.sign * (ζ r).re) (Icc T T₁)

variable (G : Pln k E E' S δ A P s₀ s₁ t₀ t₁ l z u)

theorem sgn_cl (y : ℝ) : (y : ℂ) ∈ closure H := by
  rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; exact (Complex.ofReal_im y).ge

/-- **The ray in the closed half-plane.** -/
theorem zet {G : Pln k E E' (range q) δ A P s₀ s₁ t₀ t₁ l (q i) (q m)} {s : Side} {b : ℝ → ℂ} (h : G.Lft s b) {M : Set ℂ} (hM : IsCompact M) (hMH : M ⊆ closure H) (h0 : (0 : ℂ) ∉ M)
    (hin : ∀ r, b r ∈ points l.dom → ∃ ζ ∈ M, l.liftMap ζ = b r) {T t : ℝ} (hT : Mat (G.ray s) (G.wall s) T t)
    (hl : ∀ s' t', Mat (G.ray s) (G.wall s) s' t' → T ≤ s' ∧ t ≤ t') : ∃ T₁ ζ, G.Zet s b M T T₁ ζ := by
  obtain ⟨h1, p, hp, hpM, hpT⟩ := G.land h hM hMH h0 hin hT hl
  obtain ⟨τ, τc, τm, τv⟩ := G.clock s
  obtain ⟨F, hF⟩ := h.fol T t hT
  have ss : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
  set y₀ := s.sign * p with hy₀
  have hy : ((s.sign * y₀ : ℝ) : ℂ) = p := by rw [hy₀, ← mul_assoc, ss, one_mul]
  set φ : ℝ → ℝ := fun r => (F ⟨max T r, mem_Ici.2 (le_max_left _ _)⟩ : ℝ) with hφ
  have φc : Continuous φ := continuous_subtype_val.comp (F.continuous.comp (continuous_const.max continuous_id |>.subtype_mk _))
  have φv : ∀ r, T ≤ r → G.own s (φ r) = b r := fun r hr => by
    have := hF ⟨max T r, mem_Ici.2 (le_max_left _ _)⟩
    rw [hφ]; simp only at this ⊢
    rw [← this, max_eq_right hr]
  have φm : ∀ r, T ≤ r → φ T ≤ φ r := fun r hr => F.monotone (Subtype.mk_le_mk.2 (by rw [max_self]; exact le_max_left _ _))
  have e0 : τ y₀ = φ T := (G.line_own s).inj (by rw [← τv y₀ hp, hy, hpT, φv T le_rfl])
  have hy1 : τ y₀ < τ (y₀ + 1) := τm hp (show (0 : ℝ) < y₀ + 1 by linarith) (by linarith)
  obtain ⟨T₁, hT₁, hT'⟩ : ∃ T₁ > T, ∀ r ∈ Icc T T₁, φ r < τ (y₀ + 1) := by
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff_ball.1 (φc.continuousAt.eventually_lt_const (e0 ▸ hy1))
    refine ⟨T + e / 2, by linarith, fun r hr => h2 r ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
  set K : Set ℂ := M ∪ (fun y : ℝ => ((s.sign * y : ℝ) : ℂ)) '' Icc y₀ (y₀ + 1) with hK
  have hKc : IsCompact K := hM.union (isCompact_Icc.image (by fun_prop))
  have hKH : K ⊆ closure H := union_subset hMH (by rintro _ ⟨y, -, rfl⟩; exact sgn_cl _)
  have hK0 : ∀ w ∈ K, w ≠ 0 := by
    rintro w (hw | ⟨y, hy, rfl⟩) e
    · exact h0 (e ▸ hw)
    · have h3 : s.sign * y = 0 := by simpa using e
      have h4 : y = 0 := by rw [← one_mul y, ← ss, mul_assoc, h3, mul_zero]
      linarith [hy.1]
  have key : ∀ r, ∃ w, r ≤ T₁ → w ∈ K ∧ l.liftMap w = b r ∧ (r ≤ T → w ∈ M) := fun r => by
    by_cases hr : r ≤ T₁
    · rcases le_or_gt r T with h2 | h2
      · obtain ⟨w, hw, e⟩ := h1 r h2; exact ⟨w, fun _ => ⟨.inl hw, e, fun _ => hw⟩⟩
      · obtain ⟨y, hy, e⟩ := intermediate_value_Icc (show y₀ ≤ y₀ + 1 by linarith) (τc.mono fun y hy => hp.trans_le hy.1)
          ⟨e0 ▸ φm r h2.le, (hT' r ⟨h2.le, hr⟩).le⟩
        exact ⟨_, fun _ => ⟨.inr ⟨y, hy, rfl⟩, by rw [τv y (hp.trans_le hy.1), e, φv r h2.le], fun h3 => absurd h2 h3.not_gt⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose ζ hζ using key
  have hv : ∀ r ≤ T₁, l.liftMap (ζ r) = b r := fun r hr => (hζ r hr).2.1
  have eT : ζ T = p := G.lm_inj (hKH (hζ T hT₁.le).1) (sgn_cl p) ((hv T hT₁.le).trans hpT.symm)
  have φs : ∀ r r', T ≤ r → r < r' → φ r < φ r' := fun r r' hr hrr => F.strictMono (Subtype.mk_lt_mk.2 (by rw [max_eq_right hr, max_eq_right (hr.trans hrr.le)]; exact hrr))
  have after : ∀ r ∈ Icc T T₁, ∃ y > 0, τ y = φ r ∧ ζ r = ((s.sign * y : ℝ) : ℂ) := fun r hr => by
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc (show y₀ ≤ y₀ + 1 by linarith) (τc.mono fun y hy => hp.trans_le hy.1) ⟨e0 ▸ φm r hr.1, (hT' r hr).le⟩
    have hy' := hp.trans_le hy.1
    exact ⟨y, hy', e, G.lm_inj (hKH (hζ r hr.2).1) (sgn_cl _) ((hv r hr.2).trans (by rw [τv y hy', e, φv r hr.1]))⟩
  refine ⟨T₁, ζ, hT₁, inj_cont hKc (G.lm_cont.mono hKH) (G.lm_inj.mono hKH) (fun r hr => (hζ r hr).1) (h.cont.continuousOn.congr hv), fun r hr => hKH (hζ r hr).1,
    fun r hr => hK0 _ (hζ r hr).1, hv, fun r hr => (hζ r (hr.trans hT₁.le)).2.2 hr, ?_, fun r hr => ?_, fun r hr r' hr' hrr => ?_⟩
  · rw [eT]; exact ⟨Complex.ofReal_im p, by rwa [Complex.ofReal_re]⟩
  · obtain ⟨y, -, -, e⟩ := after r hr
    rw [e]; exact Complex.ofReal_im _
  · obtain ⟨y, hy, e1, e⟩ := after r hr
    obtain ⟨y', hy', e1', e'⟩ := after r' hr'
    simp only [e, e', Complex.ofReal_re, ← mul_assoc, ss, one_mul]
    by_contra hc
    have h2 := τm.monotoneOn hy' hy (not_lt.1 hc)
    rw [e1, e1'] at h2
    exact absurd (φs r r' hr.1 hrr) (not_lt.2 h2)

end Pln
end IGBlueprint.Lib.N53_1Fin
