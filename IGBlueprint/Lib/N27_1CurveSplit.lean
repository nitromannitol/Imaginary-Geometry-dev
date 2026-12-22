import IGBlueprint.Lib.N1_1Pass
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N1_1LiftCut

/-! Node 27.1 (board draft, igc-c2): curve algebra for the stop-to-stop recursion (P4).

The cap chain's decoded prefixes satisfy `cut_{n+1} = joinC (cut_n, segment_n)`. This file has the
generic pieces:
- `ofFun_congr_I`: `Curve.ofFun` depends only on the values on `[0,1]`;
- `run_part0`: the clock of a prefix is the scaled clock;
- `part_suffix_prefix`: a suffix of a prefix is a part;
- `joinC_prefix_split`: a prefix splits as the join of two consecutive parts (`N1_1J.joinC_part`
  applied to the longer prefix);
- `suffixRaw`, `part_suffix_eq`, `firstTime_ofRaw_set`, `part_ofRaw_Phi`, `through_suffix`,
  `firstTime_eq_suffix`: first hits and cuts of a suffix through the clock reparametrisation `Phi`;
- `through_join`: the stop-to-stop recursion `c.through E₂ = joinC (c.through E₁, tail.through E₂)`. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace CurveSplit

local notation "I" => unitInterval

theorem ofFun_congr_I {f g : ℝ → Sph} (h : ∀ u : I, f u = g u) :
    Curve.ofFun f = Curve.ofFun g := by
  have e : (fun p : RawCurve => ∀ u : I, p u = f u) = (fun p => ∀ u : I, p u = g u) := by
    funext p
    apply propext
    exact forall_congr' fun u => by rw [h u]
  show Curve.ofRaw (Classical.epsilon (fun p : RawCurve => ∀ u : I, p u = f u)) =
    Curve.ofRaw (Classical.epsilon (fun p : RawCurve => ∀ u : I, p u = g u))
  exact congrArg (fun P => Curve.ofRaw (Classical.epsilon P)) e

theorem run_of_mem (c : Curve) {x : ℝ} (hx : x ∈ I) : c.run x = c.rep ⟨x, hx⟩ := by
  unfold Curve.run
  rw [dif_pos hx]

theorem run_part0 (c : Curve) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ I) :
    (c.part 0 t).run x = c.run (t * x) := by
  rw [run_of_mem _ hx, run_of_mem c (unitInterval.mul_mem ht hx), N1_1.rep_part c ht]
  try rfl

/-- **A suffix of a prefix is a part.** -/
theorem part_suffix_prefix (c : Curve) {t v : ℝ} (ht : t ∈ I) (hv : v ∈ I) :
    (c.part 0 t).part v 1 = c.part (t * v) t := by
  show Curve.ofFun (fun s => (c.part 0 t).run (v + (1 - v) * s)) =
    Curve.ofFun (fun s => c.run (t * v + (t - t * v) * s))
  apply ofFun_congr_I
  intro u
  show (c.part 0 t).run (v + (1 - v) * (u : ℝ)) = c.run (t * v + (t - t * v) * u)
  have hw : v + (1 - v) * (u : ℝ) ∈ I :=
    Set.mem_Icc.2 ⟨by nlinarith [u.2.1, u.2.2, hv.1, hv.2], by nlinarith [u.2.1, u.2.2, hv.1, hv.2]⟩
  have he : t * v + (t - t * v) * (u : ℝ) = t * (v + (1 - v) * u) := by ring
  rw [he, run_part0 c ht hw]

/-- **A prefix splits as the join of two consecutive parts.** -/
theorem joinC_prefix_split (c : Curve) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    (hL : 0 < N1_1.Lc (c.part 0 t)) (h1 : c.run s ≠ c.run t) :
    N1_1J.joinC (c.part 0 s, c.part s t) = c.part 0 t := by
  have ht0 : 0 < t := hs.trans hst
  have htI : t ∈ I := ⟨ht0.le, ht⟩
  have hq : s / t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hs ht0, (div_lt_one ht0).2 hst⟩
  have hqI : s / t ∈ I := ⟨hq.1.le, hq.2.le⟩
  have hts : t * (s / t) = s := by field_simp [ht0.ne']
  have e1 : (c.part 0 t).part 0 (s / t) = c.part 0 s := by
    rw [N1_1.part_part c htI hqI, hts]
  have e2 : (c.part 0 t).part (s / t) 1 = c.part s t := by
    rw [part_suffix_prefix c htI hqI, hts]
  have hrun : (c.part 0 t).run (s / t) ≠ (c.part 0 t).run 1 := by
    rw [run_part0 c htI hqI, run_part0 c htI unitInterval.one_mem, hts, mul_one]
    exact h1
  have h := N1_1J.joinC_part (c.part 0 t) hq hL hrun
  rwa [e1, e2] at h

/-- **First hit of a set through the clock reparametrisation** (`N15_1.firstTime_ofRaw` for a
general target set `E` instead of a point). -/
theorem firstTime_ofRaw_set {p : RawCurve} (hL : 0 < Curve.clock p 1) {E : Set Sph} {t₀ : I}
    (hx : p t₀ ∈ E) (hmin : ∀ t : I, p t ∈ E → t₀ ≤ t) :
    (Curve.ofRaw p).firstTime E = N4_3Rep.Phi p t₀ := by
  unfold Curve.firstTime
  have hmem : (N4_3Rep.Phi p t₀ : ℝ) ∈
      insert (1 : ℝ) {y ∈ unitInterval | (Curve.ofRaw p).run y ∈ E} :=
    Or.inr ⟨(N4_3Rep.Phi p t₀).2, by rw [N15_1.run_ofRaw_Phi hL]; exact hx⟩
  have hlb : BddBelow (insert (1 : ℝ) {y ∈ unitInterval | (Curve.ofRaw p).run y ∈ E}) := by
    refine ⟨0, ?_⟩
    rintro y (rfl | ⟨hy, -⟩)
    · exact zero_le_one
    · exact hy.1
  apply le_antisymm (csInf_le hlb hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro y (rfl | ⟨hy, hyx⟩)
  · exact (N4_3Rep.Phi p t₀).2.2
  · obtain ⟨w, hw⟩ := N4_3Rep.Phi_surj p hL ⟨y, hy⟩
    have hpw : p w ∈ E := by rw [← N15_1.run_ofRaw_Phi hL, hw]; exact hyx
    have h := N4_3Rep.Phi_mono p (hmin w hpw)
    rw [hw] at h
    exact h

theorem continuous_Phi (p : RawCurve) : Continuous (N4_3Rep.Phi p) := by
  unfold N4_3Rep.Phi
  exact continuous_projIcc.comp ((N4_3Rep.continuous_clock p).div_const _)

/-- **The prefix of a reparametrised curve.** Cutting `ofRaw p` at the clock time `Phi p t₀` gives
the raw restriction of `p` to `[0, t₀]` (through `N6_3.ofRaw_comp_mono`). -/
theorem part_ofRaw_Phi {p : RawCurve} (hL : 0 < Curve.clock p 1) {t₀ : I}
    (ht : 0 < Curve.clock p t₀) :
    (Curve.ofRaw p).part 0 (N4_3Rep.Phi p t₀) = Curve.ofRaw (N1_1.scaleRaw p t₀) := by
  have hΦ : (0 : ℝ) < N4_3Rep.Phi p t₀ := by
    rw [N4_3Rep.Phi_coe p hL]
    exact div_pos ht hL
  have hle : ∀ u : I, N4_3Rep.Phi p (N1_1.scaleI t₀ u) ≤ N4_3Rep.Phi p t₀ := fun u =>
    N4_3Rep.Phi_mono p (show N1_1.scaleI t₀ u ≤ t₀ from mul_le_of_le_one_right t₀.2.1 u.2.2)
  let ψ : I → I := fun u =>
    ⟨(N4_3Rep.Phi p (N1_1.scaleI t₀ u) : ℝ) / N4_3Rep.Phi p t₀,
      div_nonneg (N4_3Rep.Phi p (N1_1.scaleI t₀ u)).2.1 hΦ.le, (div_le_one hΦ).2 (hle u)⟩
  have hsc : Continuous (N1_1.scaleI t₀) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hc : Continuous ψ :=
    ((continuous_subtype_val.comp ((continuous_Phi p).comp hsc)).div_const _).subtype_mk _
  have hm : Monotone ψ := fun u v huv => by
    show (N4_3Rep.Phi p (N1_1.scaleI t₀ u) : ℝ) / N4_3Rep.Phi p t₀ ≤
      (N4_3Rep.Phi p (N1_1.scaleI t₀ v) : ℝ) / N4_3Rep.Phi p t₀
    have h := N4_3Rep.Phi_mono p
      (show N1_1.scaleI t₀ u ≤ N1_1.scaleI t₀ v from mul_le_mul_of_nonneg_left huv t₀.2.1)
    exact div_le_div_of_nonneg_right h hΦ.le
  have hs0 : N1_1.scaleI t₀ 0 = 0 := Subtype.ext (mul_zero _)
  have hs1 : N1_1.scaleI t₀ 1 = t₀ := Subtype.ext (mul_one _)
  have hψ0 : ψ 0 = 0 := Subtype.ext (by
    show (N4_3Rep.Phi p (N1_1.scaleI t₀ 0) : ℝ) / N4_3Rep.Phi p t₀ = 0
    rw [hs0, N4_3Rep.Phi_zero p hL]
    exact zero_div _)
  have hψ1 : ψ 1 = 1 := Subtype.ext (by
    show (N4_3Rep.Phi p (N1_1.scaleI t₀ 1) : ℝ) / N4_3Rep.Phi p t₀ = 1
    rw [hs1]
    exact div_self hΦ.ne')
  rw [N1_1.part_eq_scale (Curve.ofRaw p) (N4_3Rep.Phi p t₀).2]
  symm
  refine N6_3.ofRaw_comp_mono hc hm hψ0 hψ1 fun u => ?_
  have e : N1_1.scaleI ⟨(N4_3Rep.Phi p t₀ : ℝ), (N4_3Rep.Phi p t₀).2⟩ (ψ u) =
      N4_3Rep.Phi p (N1_1.scaleI t₀ u) := by
    apply Subtype.ext
    show (N4_3Rep.Phi p t₀ : ℝ) * ((N4_3Rep.Phi p (N1_1.scaleI t₀ u) : ℝ) / N4_3Rep.Phi p t₀) =
      N4_3Rep.Phi p (N1_1.scaleI t₀ u)
    field_simp [hΦ.ne']
    try ring
  show p (N1_1.scaleI t₀ u) =
    (Curve.ofRaw p).rep (N1_1.scaleI ⟨(N4_3Rep.Phi p t₀ : ℝ), (N4_3Rep.Phi p t₀).2⟩ (ψ u))
  rw [e, N1_1.rep_ofRaw_Phi hL]

theorem mem_suffix (τ u : I) : (τ : ℝ) + (1 - τ) * u ∈ I :=
  Set.mem_Icc.2 ⟨by nlinarith [τ.2.1, τ.2.2, u.2.1, u.2.2],
    by nlinarith [τ.2.1, τ.2.2, u.2.1, u.2.2]⟩

/-- The raw suffix `u ↦ c (τ + (1 − τ) u)` of the representative. -/
def suffixRaw (c : Curve) (τ : I) : RawCurve :=
  ⟨fun u => c.rep ⟨(τ : ℝ) + (1 - τ) * u, mem_suffix τ u⟩,
    c.rep.continuous.comp ((continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _)⟩

theorem part_suffix_eq (c : Curve) (τ : I) : c.part τ 1 = Curve.ofRaw (suffixRaw c τ) := by
  show Curve.ofFun (fun s => c.run ((τ : ℝ) + (1 - τ) * s)) = _
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  show c.rep ⟨(τ : ℝ) + (1 - τ) * u, mem_suffix τ u⟩ = c.run ((τ : ℝ) + (1 - τ) * u)
  rw [run_of_mem c (mem_suffix τ u)]

/-- A closed target hit by a raw curve has a first raw hitting time. -/
theorem exists_first_raw {q : RawCurve} {E : Set Sph} (hE : IsClosed E) (hne : ∃ u, q u ∈ E) :
    ∃ σ₀ : I, q σ₀ ∈ E ∧ ∀ t : I, q t ∈ E → σ₀ ≤ t := by
  have hk : IsCompact {u : I | q u ∈ E} := (hE.preimage q.continuous).isCompact
  obtain ⟨σ₀, hσ, hmin⟩ := hk.exists_isLeast hne
  exact ⟨σ₀, hσ, fun t ht => hmin ht⟩

/-- **The first-hit cut of a suffix is a part of the curve.** -/
theorem through_suffix (c : Curve) (τ : I) {E : Set Sph} {σ₀ : I}
    (hx : suffixRaw c τ σ₀ ∈ E) (hmin : ∀ t : I, suffixRaw c τ t ∈ E → σ₀ ≤ t)
    (hL : 0 < Curve.clock (suffixRaw c τ) 1) (hσ : 0 < Curve.clock (suffixRaw c τ) σ₀) :
    (c.part τ 1).through E = c.part τ ((τ : ℝ) + (1 - τ) * σ₀) := by
  rw [part_suffix_eq]
  show (Curve.ofRaw (suffixRaw c τ)).part 0 ((Curve.ofRaw (suffixRaw c τ)).firstTime E) = _
  rw [firstTime_ofRaw_set hL hx hmin, part_ofRaw_Phi hL hσ]
  symm
  show Curve.ofFun (fun s => c.run ((τ : ℝ) + ((τ + (1 - τ) * σ₀) - τ) * s)) = _
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  have hm : (τ : ℝ) + (1 - τ) * ((σ₀ : ℝ) * u) ∈ I := mem_suffix τ (N1_1.scaleI σ₀ u)
  have he : (τ : ℝ) + ((τ + (1 - τ) * σ₀) - τ) * u = τ + (1 - τ) * ((σ₀ : ℝ) * u) := by ring
  show c.rep ⟨(τ : ℝ) + (1 - τ) * ((σ₀ : ℝ) * u), hm⟩ =
    c.run ((τ : ℝ) + ((τ + (1 - τ) * σ₀) - τ) * u)
  rw [he, run_of_mem c hm]

/-- **The first hit after a time with no earlier hit** is read off the suffix. -/
theorem firstTime_eq_suffix (c : Curve) (τ : I) {E : Set Sph} {σ₀ : I}
    (hx : suffixRaw c τ σ₀ ∈ E) (hmin : ∀ t : I, suffixRaw c τ t ∈ E → σ₀ ≤ t)
    (hbefore : ∀ t : I, (t : ℝ) ≤ τ → c.rep t ∉ E) :
    c.firstTime E = (τ : ℝ) + (1 - τ) * σ₀ := by
  have hT := mem_suffix τ σ₀
  have hmem : (τ : ℝ) + (1 - τ) * σ₀ ∈ insert (1 : ℝ) {y ∈ unitInterval | c.run y ∈ E} := by
    refine Or.inr ⟨hT, ?_⟩
    rw [run_of_mem c hT]
    exact hx
  have hlb : BddBelow (insert (1 : ℝ) {y ∈ unitInterval | c.run y ∈ E}) := by
    refine ⟨0, ?_⟩
    rintro y (rfl | ⟨hy, -⟩)
    · exact zero_le_one
    · exact hy.1
  unfold Curve.firstTime
  apply le_antisymm (csInf_le hlb hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro y (rfl | ⟨hy, hyE⟩)
  · exact hT.2
  · rw [run_of_mem c hy] at hyE
    by_cases hyτ : y ≤ τ
    · exact absurd hyE (hbefore ⟨y, hy⟩ hyτ)
    · have hτy : (τ : ℝ) < y := not_le.1 hyτ
      have h1τ : (0 : ℝ) < 1 - τ := by linarith [hy.2]
      have hsI : (y - τ) / (1 - τ) ∈ I :=
        ⟨div_nonneg (by linarith) h1τ.le, (div_le_one h1τ).2 (by linarith [hy.2])⟩
      have hys : (τ : ℝ) + (1 - τ) * ((y - τ) / (1 - τ)) = y := by
        rw [mul_div_assoc', mul_div_right_comm, div_self h1τ.ne', one_mul]
        ring
      have hq : suffixRaw c τ ⟨(y - τ) / (1 - τ), hsI⟩ ∈ E := by
        show c.rep ⟨(τ : ℝ) + (1 - τ) * ((y - τ) / (1 - τ)), _⟩ ∈ E
        have e : (⟨(τ : ℝ) + (1 - τ) * ((y - τ) / (1 - τ)), mem_suffix τ ⟨_, hsI⟩⟩ : I) = ⟨y, hy⟩ :=
          Subtype.ext hys
        rw [e]
        exact hyE
      have hσs : (σ₀ : ℝ) ≤ (y - τ) / (1 - τ) := hmin _ hq
      calc (τ : ℝ) + (1 - τ) * σ₀ ≤ τ + (1 - τ) * ((y - τ) / (1 - τ)) := by
            have := mul_le_mul_of_nonneg_left hσs h1τ.le
            linarith
        _ = y := hys

/-- **Stop-to-stop recursion.** If `E₂` is not met up to the first hit `τ` of `E₁`, the cut at
`E₂` is the join of the cut at `E₁` and the first-hit cut at `E₂` of the tail. The tail is the
`PrefixStop` tail `c.after (c.through E₁)` (`N1_1.after_part`). -/
theorem through_join (c : Curve) (τ : I) {E₁ E₂ : Set Sph} {σ₀ : I}
    (hτ : c.firstTime E₁ = τ) (hLc : 0 < N1_1.Lc c)
    (hx : suffixRaw c τ σ₀ ∈ E₂) (hmin : ∀ t : I, suffixRaw c τ t ∈ E₂ → σ₀ ≤ t)
    (hbefore : ∀ t : I, (t : ℝ) ≤ τ → c.rep t ∉ E₂)
    (hL : 0 < Curve.clock (suffixRaw c τ) 1) (hσ : 0 < Curve.clock (suffixRaw c τ) σ₀)
    (hτ0 : 0 < (τ : ℝ)) (hlt : (τ : ℝ) < τ + (1 - τ) * σ₀)
    (hLT : 0 < N1_1.Lc (c.part 0 ((τ : ℝ) + (1 - τ) * σ₀)))
    (hrun : c.run τ ≠ c.run ((τ : ℝ) + (1 - τ) * σ₀)) :
    c.through E₂ = N1_1J.joinC (c.through E₁, (c.after (c.through E₁)).through E₂) := by
  have h1 : c.through E₁ = c.part 0 τ := by
    show c.part 0 (c.firstTime E₁) = _
    rw [hτ]
  have h2 : c.through E₂ = c.part 0 ((τ : ℝ) + (1 - τ) * σ₀) := by
    show c.part 0 (c.firstTime E₂) = _
    rw [firstTime_eq_suffix c τ hx hmin hbefore]
  rw [h1, N1_1.after_part c τ.2 hLc, through_suffix c τ hx hmin hL hσ, h2]
  exact (joinC_prefix_split c hτ0 hlt (mem_suffix τ σ₀).2 hLT hrun).symm

end CurveSplit

end IGBlueprint.Lib.N27_1
