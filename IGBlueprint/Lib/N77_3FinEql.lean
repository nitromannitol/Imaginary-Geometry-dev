import IGBlueprint.Lib.N77_3FinDen
import IGBlueprint.Lib.N77_3FinTbf

/-!
# Node 77.3: the points at which the two words agree

`Zs φ w v`: the open set of the points of the line at which the factor `φ` is good and the partial sums of `w` before `φ` are those
of `v` after `φ`. It contains the points near `0` and near `∞`. The flank points outside `Zs` are finitely many, and the two chords
do not visit them (`avoid_w`, `avoid_v`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Emb closed_cases realPt_not_half realPt_mem realPt_inj finish_mem)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)
open IGBlueprint.Lib.N6_4Fin (rl)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {φ f : SphereMap} {G : Region} {B : Ribbon} {w v : Word} {q : ℝ}

/-- The hypothesis of the clause at the flank points. -/
def FlkEq (B : Ribbon) (φ : SphereMap) (q : ℝ) (w v : Word) : Prop :=
  ∀ (s : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → realPt (s.sign * r) ∈ Flk B → φ (realPt (s.sign * r)) = realPt (s.sign * t) →
    crit q < w.cum s r ∧ w.cum s r = v.cum s t

/-- The good points at which the partial sums agree. -/
def EQ (φ : SphereMap) (w v : Word) : Set ℝ := {x | x ∈ QQ φ ∧ ∀ (e : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → x = e.sign * r →
  φ (realPt x) = realPt (e.sign * t) → w.cum e r = v.cum e t}

def Zs (φ : SphereMap) (w v : Word) : Set ℝ := interior (EQ φ w v)

theorem sgn_abs (x : ℝ) : ∃ e : Side, x = e.sign * |x| := by
  rcases le_total 0 x with h | h
  · exact ⟨.right, by simp [Side.sign, abs_of_nonneg h]⟩
  · exact ⟨.left, by simp [Side.sign, abs_of_nonpos h]⟩

theorem abs_sgn (e : Side) {r : ℝ} (hr : 0 ≤ r) : |e.sign * r| = r := by
  cases e <;> simp [Side.sign, abs_of_nonneg hr]

theorem sgn_inj {e e' : Side} {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r') (h : e.sign * r = e'.sign * r') : e = e' ∧ r = r' := by
  have h1 : r = r' := by rw [← abs_sgn e hr.le, h, abs_sgn e' hr']
  subst h1
  refine ⟨?_, rfl⟩
  cases e <;> cases e' <;> simp [Side.sign] at h ⊢ <;> linarith

namespace Hold

/-- Flank points are in the set of equality. -/
theorem flk_EQ (H : Hold B f G φ) (hF : FlkEq B φ q w v) {x : ℝ} (hx : realPt x ∈ Flk B) : x ∈ EQ φ w v :=
  ⟨H.flk_QQ hx, fun e r t hr ht h1 h2 => (hF e r t hr ht (h1 ▸ hx) (h1 ▸ h2)).2⟩

theorem zero_Zs (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) : (0 : ℝ) ∈ Zs φ w v := by
  have h1 := flk_near H.val (eventually_sup.1 he.2.1).1
  rw [← N7_3Fin.realPt_zero] at h1
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [cont_real.continuousAt.eventually h1] with x hx
  exact H.flk_EQ hF (hx (realPt_mem x) (realPt_not_half x))

theorem far_Zs (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) : ∃ R : ℝ, ∀ x : ℝ, R < |x| → x ∈ Zs φ w v := by
  obtain ⟨O, hO1, hO, hpO⟩ := _root_.eventually_nhds_iff.1 (flk_near H.val (eventually_sup.1 he.2.1).2)
  obtain ⟨ρ, -, h1⟩ := far_small hO hpO
  have h2 : IsOpen {x : ℝ | ρ < |x|} := isOpen_lt continuous_const continuous_abs
  refine ⟨ρ, fun x hx => mem_interior.2 ⟨{x : ℝ | ρ < |x|}, fun y hy => ?_, h2, hx⟩⟩
  refine H.flk_EQ hF (hO1 _ (h1 ?_) (realPt_mem y) (realPt_not_half y))
  refine pt_far.2 ?_
  rw [Complex.norm_real, Real.norm_eq_abs]; exact hy

/-- The points of the line outside the good set. -/
theorem J_compact (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) :
    IsCompact (Zs φ w v)ᶜ ∧ (0 : ℝ) ∉ (Zs φ w v)ᶜ := by
  refine ⟨?_, fun h => h (H.zero_Zs he hF)⟩
  obtain ⟨R, hR⟩ := H.far_Zs he hF
  refine (isCompact_closedBall (0 : ℝ) R).of_isClosed_subset isOpen_interior.isClosed_compl fun x hx => ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  exact not_lt.1 fun h => hx (hR x h)

theorem Zs_QQ {x : ℝ} (hx : x ∈ Zs φ w v) : x ∈ QQ φ := (interior_subset hx).1

/-- **A tube off the bad points** followed by the factor is an embedding. -/
theorem tube_emb (H : Hold B f G φ) {t : SphereMap × Set ℝ} {J : Set ℝ} (hJ : Jᶜ ⊆ QQ φ) {K : Set Sph} {c d : ℝ}
    (T : TK t J K c d) : Emb (φ ∘ t.1) ∧ ∀ x y : ℝ, t.1 (realPt x) = realPt y → y ∉ J := by
  have h1 : ∀ x y : ℝ, t.1 (realPt x) = realPt y → y ∉ J := fun x y e h => T.miss y h ⟨_, realPt_mem x, e⟩
  exact ⟨H.emb T.emb fun x y e => hJ (h1 x y e), h1⟩

/-- **The factor preserves the sides** at the good points. -/
theorem side (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) {x t : ℝ} (hx : x ∈ QQ φ) {e : Side} {r : ℝ}
    (hr : 0 ≤ r) (hxr : x = e.sign * r) (ht : φ (realPt x) = realPt t) : t = e.sign * |t| := by
  obtain ⟨hJ, h0⟩ := H.J_compact he hF
  have hJ' : IsCompact (QQ φ)ᶜ := hJ.of_isClosed_subset H.QQ_open.isClosed_compl
    (compl_subset_compl.2 fun x hx => Zs_QQ hx)
  obtain ⟨l, l', c, d, T⟩ := tube_exists hJ' (fun h => h (Zs_QQ (H.zero_Zs he hF))) (isCompact_singleton (x := realPt x))
    (singleton_subset_iff.2 (realPt_mem x)) fun y hy hy' => hy (realPt_inj hy' ▸ hx)
  obtain ⟨z, hz, e1⟩ := T.cov rfl
  obtain ⟨z', rfl⟩ := Emb.real_back T.emb hz.1 e1
  obtain ⟨e', he'⟩ := sgn_abs z'
  rw [he'] at e1
  have h1 := Emb.side T.emb T.zero (abs_nonneg z') e1
  have h2 := Emb.side (H.tube_emb (compl_compl _).subset T).1 (by show φ _ = _; rw [T.zero, H.zero]) (abs_nonneg z')
    (e := e') (t := t) (by show φ _ = _; rw [e1, ht])
  rcases hr.eq_or_lt with h3 | h3
  · rw [← h3, mul_zero] at hxr
    rw [hxr, N7_3Fin.realPt_zero, H.zero, ← N7_3Fin.realPt_zero] at ht
    rw [← realPt_inj ht]; simp
  · have h4 := (sgn_inj h3 (abs_nonneg x) (hxr.symm.trans h1)).1
    rw [h4]; exact h2

/-- **The two words after a tube.** -/
theorem tube_words (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) (hw : w.ready) (hv : v.ready)
    {t : SphereMap × Set ℝ} {K : Set Sph} {c d : ℝ} (T : TK t (Zs φ w v)ᶜ K c d) :
    ∃ u : Word, Md t.1 (dp t.1) t.2 u w ∧ Md (φ ∘ t.1) (dp t.1) t.2 u v := by
  obtain ⟨hE, hZ'⟩ := H.tube_emb (by rw [compl_compl]; exact fun x hx => Zs_QQ hx) T
  have hZ : ∀ x y : ℝ, t.1 (realPt x) = realPt y → y ∈ Zs φ w v := fun x y e => not_not.1 (hZ' x y e)
  obtain ⟨u, hu, hfit⟩ := T.wrd w hw
  have hreal : ∀ x ∉ t.2, ∃ y y', t.1 (realPt x) = realPt y ∧ φ (realPt y) = realPt y' ∧ y ∈ Zs φ w v := fun x hx => by
    obtain ⟨y, hy⟩ := T.real x hx
    obtain ⟨y', hy'⟩ := H.QQ_real (Zs_QQ (hZ x y hy))
    exact ⟨y, y', hy, hy', hZ x y hy⟩
  refine ⟨u, ⟨T.emb, T.zero, T.real, fun z hz => hz, hu, hw, hfit⟩, ⟨hE, by show φ _ = _; rw [T.zero, H.zero], fun x hx => ?_,
    fun z hz => H.sem.up hz, hu, hv, fun e r hr hx => ?_⟩⟩
  · obtain ⟨y, y', h1, h2, -⟩ := hreal x hx
    exact ⟨y', by show φ _ = _; rw [h1, h2]⟩
  · obtain ⟨y, y', h1, h2, h3⟩ := hreal _ hx
    rw [← hfit e r hr hx, rl_of h1, rl_of (h := φ ∘ t.1) (y := y') (by show φ _ = _; rw [h1, h2])]
    have h4 := Emb.side T.emb T.zero hr h1
    have h5 := H.side he hF (Zs_QQ h3) (abs_nonneg y) h4 h2
    exact ((interior_subset h3).2 e |y| |y'| (abs_nonneg _) (abs_nonneg _) h4 (h2.trans (congrArg realPt h5))).symm

/-- The real value of the factor is continuous at the good points. -/
theorem rl_at (H : Hold B f G φ) {x : ℝ} (hx : x ∈ QQ φ) : ContinuousAt (rl φ) x := by
  have h1 : ContinuousAt (fun x : ℝ => φ (realPt x)) x := (H.sem.cont.comp_continuous cont_real realPt_mem).continuousAt
  obtain ⟨t, ht⟩ := H.QQ_real hx
  refine Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := value) (f := fun x : ℝ => φ (realPt x)) ?_ h1)
  exact N4_5.continuousAt_value (by rw [ht]; exact OnePoint.coe_ne_infty _)

theorem rl_inj (H : Hold B f G φ) : InjOn (rl φ) (QQ φ) := by
  intro x hx y hy e
  have h1 := real_rl (H.QQ_real hx)
  have h2 := real_rl (H.QQ_real hy)
  exact realPt_inj (H.fibre hy (realPt_mem y) (realPt_mem x) (by rw [h1, h2, e]))

end Hold

/-- Partial sums are constant near a point which is not a mark. -/
theorem FS.near {c : ℝ → ℝ} {P : Set ℝ} (hP : P.Finite)
    (h : ∀ r ∈ Ici (0 : ℝ), ∀ r' ∈ Ici (0 : ℝ), r ≤ r' → (∀ p ∈ P, p ∉ Ioc r r') → c r = c r') {r : ℝ} (hr : 0 < r) (hrP : r ∉ P) :
    ∀ᶠ r' in 𝓝 r, c r' = c r := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hP.isClosed.isOpen_compl r hrP
  filter_upwards [ball_mem_nhds r hε, isOpen_Ioi.mem_nhds hr] with r' h2 h3
  rw [mem_ball, Real.dist_eq, abs_lt] at h2
  rcases le_total r r' with h4 | h4
  · refine (h r hr.le r' (mem_Ici.2 (le_of_lt h3)) h4 fun p hp hp' => h1 ?_ hp).symm
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hp'.1, hp'.2, h2.2]
  · refine h r' (mem_Ici.2 (le_of_lt h3)) r hr.le h4 fun p hp hp' => h1 ?_ hp
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hp'.1, hp'.2, h2.1]

/-- The flank points outside the good set. -/
def Bd (B : Ribbon) (φ : SphereMap) (w v : Word) : Set ℝ := {x | realPt x ∈ Flk B ∧ x ∉ Zs φ w v}

namespace Hold

/-- A flank point outside the good set, and its image. -/
theorem bd_data (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) {x : ℝ} (hx : x ∈ Bd B φ w v) :
    ∃ (e : Side) (r t : ℝ), 0 < r ∧ 0 < t ∧ x = e.sign * r ∧ φ (realPt x) = realPt (e.sign * t) ∧ rl φ x = e.sign * t ∧
      crit q < w.cum e r ∧ w.cum e r = v.cum e t := by
  have hq := H.flk_QQ hx.1
  have hx0 : x ≠ 0 := fun h => hx.2 (h ▸ H.zero_Zs he hF)
  obtain ⟨e, h1⟩ := sgn_abs x
  obtain ⟨y, hy⟩ := H.QQ_real hq
  have h2 := H.side he hF hq (abs_nonneg x) h1 hy
  have hy0 : y ≠ 0 := fun h => hx0 (by
    rw [h, N7_3Fin.realPt_zero, ← H.zero] at hy
    have := H.fibre (H.good H.fl0) pt_zero_mem (realPt_mem x) hy
    rw [← N7_3Fin.realPt_zero] at this
    exact realPt_inj this)
  have h3 : φ (realPt x) = realPt (e.sign * |y|) := hy.trans (congrArg realPt h2)
  exact ⟨e, |x|, |y|, abs_pos.2 hx0, abs_pos.2 hy0, h1, h3, (rl_of hy).trans h2,
    hF e _ _ (abs_nonneg _) (abs_nonneg _) (h1 ▸ hx.1) (h1 ▸ h3)⟩

theorem bd_countable (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) (hw : w.ready) (hv : v.ready) :
    (Bd B φ w v).Countable := by
  choose P hP hPc using fun e => fs_cum hw.1 e
  choose P' hP' hPc' using fun e => fs_cum hv.1 e
  refine (Finite.subset (s := (⋃ e : Side, (fun r => e.sign * r) '' P e) ∪
    ⋃ e : Side, {x | x ∈ QQ φ ∧ rl φ x ∈ (fun r => e.sign * r) '' P' e}) ?_ ?_).countable
  · have hs : ∀ S : Side → Set ℝ, (∀ e, (S e).Finite) → (⋃ e, S e).Finite := fun S hS =>
      ((hS .left).union (hS .right)).subset (iUnion_subset fun e => by
        cases e
        · exact subset_union_left
        · exact subset_union_right)
    refine (hs _ fun e => (hP e).image _).union (hs _ fun e => ?_)
    refine Finite.of_finite_image (f := rl φ) (((hP' e).image fun r => e.sign * r).subset ?_) (H.rl_inj.mono fun x hx => hx.1)
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  · intro x hx
    obtain ⟨e, r, t, hr, ht, h1, h2, h3, h4, h5⟩ := H.bd_data he hF hx
    have hq := H.flk_QQ hx.1
    by_cases hrP : r ∈ P e
    · exact .inl (mem_iUnion.2 ⟨e, r, hrP, h1.symm⟩)
    by_cases htP : t ∈ P' e
    · exact .inr (mem_iUnion.2 ⟨e, hq, t, htP, h3.symm⟩)
    refine absurd ?_ hx.2
    refine mem_interior_iff_mem_nhds.2 ?_
    have hrx : |x| = r := by rw [h1, abs_sgn e hr.le]
    have htx : |rl φ x| = t := by rw [h3, abs_sgn e ht.le]
    have a1 : ∀ᶠ x' in 𝓝 x, w.cum e |x'| = w.cum e r :=
      (continuous_abs.continuousAt (x := x)).eventually (by rw [hrx]; exact FS.near (hP e) (hPc e) hr hrP)
    have a2 : ∀ᶠ x' in 𝓝 x, v.cum e |rl φ x'| = v.cum e t :=
      (continuous_abs.continuousAt.comp (H.rl_at hq)).eventually (p := fun s => v.cum e s = v.cum e t) (by
        show ∀ᶠ s in 𝓝 |rl φ x|, _
        rw [htx]; exact FS.near (hP' e) (hPc' e) ht htP)
    have a3 : ∀ᶠ x' in 𝓝 x, 0 < e.sign * x' := by
      refine (isOpen_Ioi.preimage (continuous_const.mul continuous_id)).mem_nhds ?_
      show 0 < e.sign * x
      rw [h1]; cases e <;> simp [Side.sign] <;> exact hr
    filter_upwards [a1, a2, a3, H.QQ_open.mem_nhds hq] with x' b1 b2 b3 b4
    refine ⟨b4, fun e₁ r₁ t₁ c1 c2 c3 c4 => ?_⟩
    have hx0 : x' ≠ 0 := fun h => by rw [h, mul_zero] at b3; exact lt_irrefl _ b3
    have h6 : |x'| = r₁ := by rw [c3, abs_sgn e₁ c1]
    have h7 : |rl φ x'| = t₁ := by rw [rl_of c4, abs_sgn e₁ c2]
    have h8 : e₁ = e := by
      rw [c3] at b3
      have : 0 < r₁ := h6 ▸ abs_pos.2 hx0
      cases e <;> cases e₁ <;> simp [Side.sign] at b3 ⊢ <;> linarith
    rw [h8, ← h6, ← h7, b1, b2, h5]

/-- **The first chord does not visit these points.** -/
theorem avoid_w (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) (hq : ordinary q) (hw : w.ready) (hv : v.ready) :
    ∀ᵐ X ∂chordal q w, ∀ x ∈ Bd B φ w v, realPt x ∉ X.trace := by
  refine (ae_ball_iff (H.bd_countable he hF hw hv)).2 fun x hx => ?_
  obtain ⟨e, r, t, hr, -, h1, -, -, h4, -⟩ := H.bd_data he hF hx
  rw [h1]; exact ae_miss hq hw hr h4

/-- **The second chord does not visit their images.** -/
theorem avoid_v (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) (hq : ordinary q) (hw : w.ready) (hv : v.ready) :
    ∀ᵐ Y ∂chordal q v, ∀ x ∈ Bd B φ w v, φ (realPt x) ∉ Y.trace := by
  refine (ae_ball_iff (H.bd_countable he hF hw hv)).2 fun x hx => ?_
  obtain ⟨e, r, t, -, ht, -, h2, -, h4, h5⟩ := H.bd_data he hF hx
  rw [h2]; exact ae_miss hq hv ht (h5 ▸ h4)

/-- **A path on the ribbon is contained in one of the countably many tubes.** -/
theorem tube_of (H : Hold B f G φ) (he : endsFull B) (hF : FlkEq B φ q w v) {U : Region} (hU : Disjoint U G) {c : Curve}
    (hW : Way f U c) (hh : Hop B (frontier B.outer) f c) (ha : ∀ x ∈ Bd B φ w v, φ (realPt x) ∉ c.trace) :
    ∃ l l' K a b, TK (tub l l') (Zs φ w v)ᶜ K a b ∧ c.trace ⊆ φ '' ((tub l l').1 '' OffS (tub l l').2) := by
  obtain ⟨hJ, h0⟩ := H.J_compact he hF
  have hcl : IsClosed (closure half ∩ φ ⁻¹' c.trace) := H.sem.cont.preimage_isClosed_of_isClosed isClosed_closure
    (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  obtain ⟨l, l', a, b, T⟩ := tube_exists hJ h0 hcl.isCompact inter_subset_left fun x hx hxK => by
    rcases H.cover_pre hU hW hh hxK with h | h
    · exact realPt_not_half x h
    · exact ha x ⟨h, hx⟩ hxK.2
  refine ⟨l, l', _, a, b, T, fun p hp => ?_⟩
  obtain ⟨y, hy, e⟩ := H.cover hU hW hh p hp
  exact ⟨y, T.cov ⟨hy.elim (fun h => subset_closure h) fun h => h.1, by rw [mem_preimage, e]; exact hp⟩, e⟩

end Hold

end IGBlueprint.Lib.N77_3Fin.Sup
