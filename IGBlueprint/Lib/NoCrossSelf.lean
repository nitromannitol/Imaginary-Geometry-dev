import IGBlueprint.Lib.NoCrossLocal
import IGBlueprint.Lib.NoCrossPatch
import IGBlueprint.Lib.NoCrossRow
import IGBlueprint.Lib.NoCrossThree

/-!
# A line with its own lifts, and the initial values of the lifts
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross
variable {P β c : ℝ} {x y : ℝ → ℂ} {S Sx Sy : ℝ → ℝ → ℝ}

/-! ## Turns and arguments -/

private theorem self_turn_pos : (0 : ℝ) < fullTurn := by
  have := Real.pi_pos
  unfold fullTurn
  linarith

private theorem self_deck_re (m : ℤ) (w : ℂ) : (deck m w).re = w.re := by
  simp [deck, Complex.mul_re, Complex.mul_im]

private theorem self_deck_inj (m : ℤ) {w z : ℂ} : deck m w = deck m z ↔ w = z := by
  unfold deck
  exact add_left_inj _

private theorem self_deck_deck (m n : ℤ) (w : ℂ) : deck m (deck n w) = deck (n + m) w := by
  simp only [deck]
  push_cast
  ring

private theorem self_deck_zero (w : ℂ) : deck 0 w = w := by
  simp [deck]

private theorem self_deck_sub (m : ℤ) (w : ℂ) : deck m w - w = ((fullTurn * m : ℝ) : ℂ) * Complex.I := by
  simp only [deck]
  push_cast
  ring

private theorem self_deck_ne {m : ℤ} (hm : m ≠ 0) (w : ℂ) : deck m w ≠ w := by
  intro h
  have h1 : ((fullTurn * m : ℝ) : ℂ) * Complex.I = 0 := by
    rw [← self_deck_sub m w, h, sub_self]
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rcases mul_eq_zero.1 (Complex.ofReal_eq_zero.1 h2) with h3 | h3
    · exact self_turn_pos.ne' h3
    · exact hm (by exact_mod_cast h3)
  · exact Complex.I_ne_zero h2

private theorem self_adm_neg {m : ℤ} (h : Adm β m) : Adm β (-m) := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

private theorem self_argOf_turns {x1 x2 : ℝ} {z : ℂ} (h1 : ArgOf x1 z) (h2 : ArgOf x2 z) :
    ∃ k : ℤ, x1 - x2 = k * fullTurn := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h1.1)
  have h : cis x1 = cis x2 := mul_left_cancel₀ hn (h1.2.symm.trans h2.2)
  unfold cis at h
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn'
  simp [Complex.mul_im, Complex.mul_re] at this
  unfold fullTurn
  linarith

private theorem self_argOf_add {x1 : ℝ} {z : ℂ} (h : ArgOf x1 z) (k : ℤ) : ArgOf (x1 + k * fullTurn) z := by
  refine ⟨h.1, ?_⟩
  have h2 : cis (x1 + k * fullTurn) = cis x1 := by
    unfold cis fullTurn
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
    push_cast
    ring
  rw [h2]
  exact h.2

private theorem self_argOf_neg {x1 : ℝ} {z : ℂ} (h : ArgOf x1 z) : ArgOf (x1 + π) (-z) := by
  refine ⟨neg_ne_zero.2 h.1, ?_⟩
  have h2 : cis (x1 + π) = -cis x1 := by
    unfold cis
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [h2, norm_neg, mul_neg, ← h.2]

private theorem self_argOf_arg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z :=
  ⟨h, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

private theorem self_argOf_nrm {z : ℂ} (h : z.re ≠ 0) : ArgOf (nrm z) z := by
  have hz : z ≠ 0 := fun h0 => h (by simp [h0])
  unfold nrm
  split_ifs with h1
  · exact self_argOf_arg hz
  · have h2 := self_argOf_neg (self_argOf_arg (neg_ne_zero.2 hz))
    rw [neg_neg] at h2
    rwa [add_comm]

/-- A continuous function with values in the multiples of `c` is constant on a preconnected set. -/
private theorem self_const {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsPreconnected s) {f : α → ℝ}
    (hf : ContinuousOn f s) {c : ℝ} (hc : 0 < c) (h : ∀ z ∈ s, ∃ k : ℤ, f z = k * c)
    {z z' : α} (hz : z ∈ s) (hz' : z' ∈ s) : f z = f z' := by
  have key : ∀ z ∈ s, ∀ z' ∈ s, ¬f z < f z' := by
    intro z hz z' hz' hlt
    obtain ⟨k, hk⟩ := h z hz
    obtain ⟨k', hk'⟩ := h z' hz'
    have h1 : k < k' := by
      have : (k : ℝ) < (k' : ℝ) := lt_of_mul_lt_mul_right (by rw [← hk, ← hk']; exact hlt) hc.le
      exact_mod_cast this
    have h2 : f z + c ≤ f z' := by
      have : (k : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast h1
      have := mul_le_mul_of_nonneg_right this hc.le
      rw [hk, hk']
      linarith
    obtain ⟨y1, hy1, hy2⟩ := hs.intermediate_value hz hz' hf
      (show f z + c / 2 ∈ Icc (f z) (f z') from ⟨by linarith, by linarith⟩)
    obtain ⟨j, hj⟩ := h y1 hy1
    have h3 : ((j : ℝ) - k) * c = (1 / 2) * c := by
      rw [sub_mul, ← hj, ← hk, hy2]
      ring
    have h4 := mul_right_cancel₀ hc.ne' h3
    have h5 : ((2 * (j - k) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h6 : 2 * (j - k) = 1 := by exact_mod_cast h5
    omega
  exact le_antisymm (not_lt.1 (key z' hz' z hz)) (not_lt.1 (key z hz z' hz'))

/-! ## Following a common arc -/

/-- Two parameters of the same arc of a locally injective curve which agree once agree everywhere. -/
private theorem self_agree {a : ℝ → ℂ} (hloc : ∀ s, 0 < s → ∃ w : ℝ, 0 < w ∧ InjOn a (Icc (s - w) (s + w)))
    {I : Set ℝ} (hI : IsPreconnected I) {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hpos : ∀ u ∈ I, 0 < f u) (heq : ∀ u ∈ I, a (f u) = a (g u)) {u0 : ℝ} (h0 : u0 ∈ I) (h00 : f u0 = g u0) :
    ∀ u ∈ I, f u = g u := by
  intro u1 hu1
  have : PreconnectedSpace I := Subtype.preconnectedSpace hI
  have hF : Continuous fun u : I => f u := continuousOn_iff_continuous_domRestrict.1 hf
  have hG : Continuous fun u : I => g u := continuousOn_iff_continuous_domRestrict.1 hg
  have hcl : IsClopen {u : I | f u = g u} := by
    refine ⟨isClosed_eq hF hG, isOpen_iff_mem_nhds.2 fun u hu => ?_⟩
    have hu' : f u = g u := hu
    obtain ⟨w, hw, hinj⟩ := hloc (f u) (hpos u u.2)
    have h1 : ∀ᶠ v : I in 𝓝 u, f v ∈ Ioo (f u - w) (f u + w) :=
      hF.continuousAt.eventually (Ioo_mem_nhds (show f u - w < f u by linarith) (show f u < f u + w by linarith))
    have h2 : ∀ᶠ v : I in 𝓝 u, g v ∈ Ioo (f u - w) (f u + w) :=
      hG.continuousAt.eventually (Ioo_mem_nhds (show f u - w < g u by linarith) (show g u < f u + w by linarith))
    filter_upwards [h1, h2] with v hv1 hv2
    exact hinj (Ioo_subset_Icc_self hv1) (Ioo_subset_Icc_self hv2) (heq v v.2)
  have h := hcl.eq_univ ⟨⟨u0, h0⟩, h00⟩
  have h3 : (⟨u1, hu1⟩ : I) ∈ {u : I | f u = g u} := by
    rw [h]
    trivial
  exact h3

/-- The inverse of a continuous strictly increasing function on an interval. -/
private theorem self_inv {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc (f a) (f b)) ∧ StrictMonoOn g (Icc (f a) (f b)) ∧ g (f a) = a ∧
      ∀ v ∈ Icc (f a) (f b), g v ∈ Icc a b ∧ f (g v) = v := by
  have hex : ∀ v, ∃ u, v ∈ Icc (f a) (f b) → u ∈ Icc a b ∧ f u = v := by
    intro v
    by_cases hv : v ∈ Icc (f a) (f b)
    · obtain ⟨u, hu, h⟩ := intermediate_value_Icc hab.le hc hv
      exact ⟨u, fun _ => ⟨hu, h⟩⟩
    · exact ⟨a, fun h => absurd h hv⟩
  choose g hg using hex
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hfa : f a ∈ Icc (f a) (f b) := left_mem_Icc.2 (hm.monotoneOn ha (right_mem_Icc.2 hab.le) hab.le)
  have hmono : StrictMonoOn g (Icc (f a) (f b)) := by
    intro v hv v' hv' hlt
    by_contra h
    have := hm.monotoneOn (hg v' hv').1 (hg v hv).1 (not_lt.1 h)
    rw [(hg v' hv').2, (hg v hv).2] at this
    exact absurd hlt (not_lt.2 this)
  refine ⟨g, ?_, hmono, hm.injOn (hg _ hfa).1 ha (hg _ hfa).2, hg⟩
  intro v hv
  refine tendsto_order.2 ⟨fun l hl => ?_, fun r hr => ?_⟩
  · rcases lt_or_ge l a with h | h
    · filter_upwards [self_mem_nhdsWithin] with z hz using h.trans_le (hg z hz).1.1
    · have hlb : l ∈ Icc a b := ⟨h, hl.le.trans (hg v hv).1.2⟩
      have h1 : f l < v := by
        have := hm hlb (hg v hv).1 hl
        rwa [(hg v hv).2] at this
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with z hz hz'
      by_contra hcon
      have := hm.monotoneOn (hg z hz).1 hlb (not_lt.1 hcon)
      rw [(hg z hz).2] at this
      exact absurd (show f l < z from hz') (not_lt.2 this)
  · rcases lt_or_ge b r with h | h
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hg z hz).1.2.trans_lt h
    · have hrb : r ∈ Icc a b := ⟨(hg v hv).1.1.trans hr.le, h⟩
      have h1 : v < f r := by
        have := hm (hg v hv).1 hrb hr
        rwa [(hg v hv).2] at this
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with z hz hz'
      by_contra hcon
      have := hm.monotoneOn hrb (hg z hz).1 (not_lt.1 hcon)
      rw [(hg z hz).2] at this
      exact absurd (show z < f r from hz') (not_lt.2 this)

/-- `b` runs on `a` on `[v0, M]`, with the parameter `τ`. -/
private def SelfFollow (a b : ℝ → ℂ) (v0 t0 M : ℝ) (τ : ℝ → ℝ) : Prop :=
  ContinuousOn τ (Icc v0 M) ∧ StrictMonoOn τ (Icc v0 M) ∧ τ v0 = t0 ∧ ∀ u ∈ Icc v0 M, b u = a (τ u)

private theorem self_follow_pos {a b : ℝ → ℂ} {v0 t0 M : ℝ} {τ : ℝ → ℝ} (h : SelfFollow a b v0 t0 M τ)
    (ht0 : 0 < t0) {u : ℝ} (hu : u ∈ Icc v0 M) : 0 < τ u := by
  have h0 : v0 ∈ Icc v0 M := left_mem_Icc.2 (hu.1.trans hu.2)
  have := h.2.1.monotoneOn h0 hu hu.1
  rw [h.2.2.1] at this
  exact ht0.trans_le this

private theorem self_follow_eq {a b : ℝ → ℂ} {v0 t0 M M' : ℝ} {τ τ' : ℝ → ℝ}
    (hloc : ∀ s, 0 < s → ∃ w : ℝ, 0 < w ∧ InjOn a (Icc (s - w) (s + w))) (ht0 : 0 < t0)
    (h : SelfFollow a b v0 t0 M τ) (h' : SelfFollow a b v0 t0 M' τ') {u : ℝ} (hu : u ∈ Icc v0 M) (hu' : u ≤ M') :
    τ u = τ' u := by
  have s1 : Icc v0 u ⊆ Icc v0 M := Icc_subset_Icc_right hu.2
  have s2 : Icc v0 u ⊆ Icc v0 M' := Icc_subset_Icc_right hu'
  exact self_agree hloc isPreconnected_Icc (h.1.mono s1) (h'.1.mono s2)
    (fun z hz => self_follow_pos h ht0 (s1 hz))
    (fun z hz => (h.2.2.2 z (s1 hz)).symm.trans (h'.2.2.2 z (s2 hz))) (left_mem_Icc.2 hu.1)
    (h.2.2.1.trans h'.2.2.1.symm) u (right_mem_Icc.2 hu.1)

/-- A common arc goes on for ever, because the curve leaves every strip and after a common arc the two go on together. -/
private theorem self_arc {a b : ℝ → ℂ} (hloc : ∀ s, 0 < s → ∃ w : ℝ, 0 < w ∧ InjOn a (Icc (s - w) (s + w)))
    (ha : Continuous a) (hesc : Tendsto (fun s => |(a s).re|) atTop atTop) (hb : Continuous b)
    (hO : ∀ s t, 0 < s → 0 < t → a s = b t → Bef a b s t → Aft a b s t)
    {v0 v1 t0 : ℝ} {τ0 : ℝ → ℝ} (hv0 : 0 < v0) (h01 : v0 < v1) (ht0 : 0 < t0) (h0 : SelfFollow a b v0 t0 v1 τ0) :
    ∃ τ : ℝ → ℝ, ∀ M, v0 ≤ M → SelfFollow a b v0 t0 M τ := by
  let A : Set ℝ := {M | v0 < M ∧ ∃ τ, SelfFollow a b v0 t0 M τ}
  have h1A : v1 ∈ A := ⟨h01, τ0, h0⟩
  by_cases hbd : BddAbove A
  · exfalso
    obtain ⟨M0, hM0⟩ : ∃ M0, M0 = sSup A := ⟨_, rfl⟩
    have h01' : v0 < M0 := h01.trans_le (hM0 ▸ le_csSup hbd h1A)
    have hex : ∀ u, ∃ M τ, u < M0 → u < M ∧ v0 < M ∧ SelfFollow a b v0 t0 M τ := by
      intro u
      by_cases hu : u < M0
      · obtain ⟨M, ⟨hM, τ, hτ⟩, huM⟩ := exists_lt_of_lt_csSup (s := A) ⟨v1, h1A⟩ (hM0 ▸ hu)
        exact ⟨M, τ, fun _ => ⟨huM, hM, hτ⟩⟩
      · exact ⟨0, id, fun h => absurd h hu⟩
    choose Mu Tu hTu using hex
    let σ : ℝ → ℝ := fun u => Tu u u
    have hσ : ∀ (M : ℝ) (τ : ℝ → ℝ), SelfFollow a b v0 t0 M τ → ∀ u ∈ Icc v0 M, u < M0 → σ u = τ u := by
      intro M τ h u hu huM
      exact self_follow_eq hloc ht0 (hTu u huM).2.2 h ⟨hu.1, (hTu u huM).1.le⟩ hu.2
    have hmono : StrictMonoOn σ (Ico v0 M0) := by
      intro u hu u' hu' hlt
      obtain ⟨h1, _, h3⟩ := hTu u' hu'.2
      rw [hσ _ _ h3 u ⟨hu.1, (hlt.trans h1).le⟩ hu.2, hσ _ _ h3 u' ⟨hu'.1, h1.le⟩ hu'.2]
      exact h3.2.1 ⟨hu.1, (hlt.trans h1).le⟩ ⟨hu'.1, h1.le⟩ hlt
    have hbσ : ∀ u ∈ Ico v0 M0, b u = a (σ u) := by
      intro u hu
      obtain ⟨h1, _, h3⟩ := hTu u hu.2
      exact h3.2.2.2 u ⟨hu.1, h1.le⟩
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := v0) (b := M0)).exists_bound_of_continuousOn
      (Complex.continuous_re.comp hb).continuousOn
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hesc.eventually_gt_atTop K)
    have hbdd : BddAbove (σ '' Ico v0 M0) := by
      refine ⟨R, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      by_contra hcon
      have h1 := hR (σ u) (not_le.1 hcon).le
      have h2 := hK u (Ico_subset_Icc_self hu)
      simp only [Function.comp_apply, Real.norm_eq_abs] at h2
      rw [hbσ u hu] at h2
      exact absurd h2 (not_le.2 h1)
    have hne : (σ '' Ico v0 M0).Nonempty := ⟨σ v0, v0, left_mem_Ico.2 h01', rfl⟩
    obtain ⟨L, hL⟩ : ∃ L, L = sSup (σ '' Ico v0 M0) := ⟨_, rfl⟩
    let τ : ℝ → ℝ := fun u => if u < M0 then σ u else L
    have hτσ : ∀ u, u < M0 → τ u = σ u := fun u hu => ite_eq_left hu
    have hτM : τ M0 = L := ite_eq_right (lt_irrefl _)
    have hlt_L : ∀ u ∈ Ico v0 M0, σ u < L := by
      intro u hu
      obtain ⟨u', h1, h2⟩ := exists_between hu.2
      have hu' : u' ∈ Ico v0 M0 := ⟨hu.1.trans h1.le, h2⟩
      exact (hmono hu hu' h1).trans_le (hL ▸ le_csSup hbdd ⟨u', hu', rfl⟩)
    have hτmono : StrictMonoOn τ (Icc v0 M0) := by
      intro u hu u' hu' hlt
      have huM : u < M0 := hlt.trans_le hu'.2
      rw [hτσ u huM]
      rcases lt_or_ge u' M0 with h | h
      · rw [hτσ u' h]
        exact hmono ⟨hu.1, huM⟩ ⟨hu'.1, h⟩ hlt
      · rw [le_antisymm hu'.2 h, hτM]
        exact hlt_L u ⟨hu.1, huM⟩
    have hτc : ContinuousOn τ (Icc v0 M0) := by
      intro u hu
      rcases lt_or_ge u M0 with h | h
      · obtain ⟨h1, _, h3⟩ := hTu u h
        have hm : Iio (min (Mu u) M0) ∈ 𝓝 u := Iio_mem_nhds (lt_min h1 h)
        have heq : ∀ z ∈ Icc v0 M0, z < min (Mu u) M0 → τ z = Tu u z := by
          intro z hz hz'
          have hzM : z < M0 := hz'.trans_le (min_le_right _ _)
          rw [hτσ z hzM]
          exact hσ _ _ h3 z ⟨hz.1, (hz'.trans_le (min_le_left _ _)).le⟩ hzM
        have h4 : ContinuousWithinAt (Tu u) (Icc v0 M0) u := by
          refine (h3.1 u ⟨hu.1, h1.le⟩).mono_of_mem_nhdsWithin ?_
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with z hz hz'
          exact ⟨hz.1, (lt_of_lt_of_le hz' (min_le_left _ _)).le⟩
        refine h4.congr_of_eventuallyEq ?_ (heq u hu (lt_min h1 h))
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hm] with z hz hz'
        exact heq z hz hz'
      · rw [le_antisymm hu.2 h]
        refine tendsto_order.2 ⟨fun l hl => ?_, fun r hr => ?_⟩
        · rw [hτM, hL] at hl
          obtain ⟨_, ⟨u1, hu1, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne hl
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu1.2)] with z hz hz'
          have h2 : τ u1 ≤ τ z := hτmono.monotoneOn ⟨hu1.1, hu1.2.le⟩ hz (le_of_lt hz')
          rw [hτσ u1 hu1.2] at h2
          exact h1.trans_le h2
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact (hτmono.monotoneOn hz (right_mem_Icc.2 h01'.le) hz.2).trans_lt hr
    have hbτ : EqOn b (a ∘ τ) (Icc v0 M0) := by
      have h1 : EqOn b (a ∘ τ) (Ico v0 M0) := fun u hu => by
        rw [Function.comp_apply, hτσ u hu.2]
        exact hbσ u hu
      exact h1.of_subset_closure hb.continuousOn (ha.comp_continuousOn hτc) Ico_subset_Icc_self
        (closure_Ico h01'.ne).ge
    have hτv0 : τ v0 = t0 := by
      rw [hτσ v0 h01', hσ _ _ h0 v0 (left_mem_Icc.2 h01.le) h01', h0.2.2.1]
    have hfol : SelfFollow a b v0 t0 M0 τ := ⟨hτc, hτmono, hτv0, hbτ⟩
    have hLpos : 0 < τ M0 := self_follow_pos hfol ht0 (right_mem_Icc.2 h01'.le)
    have hM0pos : 0 < M0 := hv0.trans h01'
    have hmeet : a (τ M0) = b M0 := (hbτ (right_mem_Icc.2 h01'.le)).symm
    have hbef : Bef a b (τ M0) M0 := by
      have e : M0 - (M0 - v0) = v0 := sub_sub_cancel _ _
      refine ⟨M0 - v0, τ, by linarith, ?_, ?_, rfl, ?_⟩
      · rw [e]; exact hτc
      · rw [e]; exact hτmono
      · rw [e]; exact hbτ
    obtain ⟨w, τ1, hw, c1, m1, e1, b1⟩ := hO _ _ hLpos hM0pos hmeet hbef
    let τ2 : ℝ → ℝ := fun u => if u ≤ M0 then τ u else τ1 u
    have hl : EqOn τ2 τ (Icc v0 M0) := fun u hu => ite_eq_left hu.2
    have hr : EqOn τ2 τ1 (Icc M0 (M0 + w)) := by
      intro u hu
      by_cases h : u ≤ M0
      · have hu0 : u = M0 := le_antisymm h hu.1
        show (if u ≤ M0 then τ u else τ1 u) = τ1 u
        rw [ite_eq_left h, hu0, e1]
      · exact ite_eq_right h
    have hU : Icc v0 M0 ∪ Icc M0 (M0 + w) = Icc v0 (M0 + w) := Icc_union_Icc_eq_Icc h01'.le (by linarith)
    have hnew : SelfFollow a b v0 t0 (M0 + w) τ2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hU]
        exact (hτc.congr hl).union_of_isClosed (c1.congr hr) isClosed_Icc isClosed_Icc
      · rw [← hU]
        exact (hτmono.congr hl.symm).union (m1.congr hr.symm) (isGreatest_Icc h01'.le) (isLeast_Icc (by linarith))
      · exact (hl (left_mem_Icc.2 h01'.le)).trans hτv0
      · intro u hu
        rw [← hU] at hu
        rcases hu with h | h
        · rw [hl h]; exact hbτ h
        · rw [hr h]; exact b1 u h
    have hmem : M0 + w ∈ A := ⟨by linarith, τ2, hnew⟩
    have h9 : M0 + w ≤ sSup A := le_csSup hbd hmem
    have h10 : sSup A = M0 := by rw [hM0]
    rw [h10] at h9
    linarith
  · have hex : ∀ u, ∃ M τ, u < M ∧ v0 < M ∧ SelfFollow a b v0 t0 M τ := by
      intro u
      obtain ⟨M, ⟨hM, τ, hτ⟩, huM⟩ := not_bddAbove_iff.1 hbd u
      exact ⟨M, τ, huM, hM, hτ⟩
    choose Mu Tu hTu using hex
    refine ⟨fun u => Tu u u, fun M hM => ?_⟩
    obtain ⟨h1, _, h3⟩ := hTu M
    have heq : EqOn (fun u => Tu u u) (Tu M) (Icc v0 M) := by
      intro u hu
      obtain ⟨k1, _, k3⟩ := hTu u
      exact self_follow_eq hloc ht0 k3 h3 ⟨hu.1, k1.le⟩ (hu.2.trans h1.le)
    have sub : Icc v0 M ⊆ Icc v0 (Mu M) := Icc_subset_Icc_right h1.le
    exact ⟨(h3.1.mono sub).congr heq, (h3.2.1.mono sub).congr heq.symm, (heq (left_mem_Icc.2 hM)).trans h3.2.2.1,
      fun u hu => (h3.2.2.2 u (sub hu)).trans (congrArg a (heq hu).symm)⟩

/-- No increasing sequence of times moved into one another by a map without fixed points, with constant real part. -/
private theorem self_no_orbit {z : ℝ → ℂ} (_hz : Continuous z) (hesc : Tendsto (fun s => |(z s).re|) atTop atTop)
    {t : ℝ} {τ : ℝ → ℝ} (hc : ContinuousOn τ (Ici t)) (hne : ∀ v, t ≤ v → τ v ≠ v) (v : ℕ → ℝ) (hv : StrictMono v)
    (h0 : t ≤ v 0) (hre : ∀ n, (z (v n)).re = (z (v 0)).re)
    (hτ : (∀ n, τ (v n) = v (n + 1)) ∨ ∀ n, τ (v (n + 1)) = v n) : False := by
  by_cases hb : BddAbove (range v)
  · have hl := tendsto_atTop_ciSup hv.monotone hb
    obtain ⟨l, hldef⟩ : ∃ l, l = ⨆ n, v n := ⟨_, rfl⟩
    rw [← hldef] at hl
    have hvt : ∀ n, t ≤ v n := fun n => h0.trans (hv.monotone (Nat.zero_le n))
    have hlt : t ≤ l := ge_of_tendsto' hl hvt
    have h1 : Tendsto (fun n => τ (v n)) atTop (𝓝 (τ l)) :=
      (hc l hlt).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall hvt⟩)
    have hs := hl.comp (tendsto_add_atTop_nat 1)
    rcases hτ with hτ | hτ
    · have h2 : Tendsto (fun n => τ (v n)) atTop (𝓝 l) := hs.congr fun n => (hτ n).symm
      exact hne l hlt (tendsto_nhds_unique h1 h2)
    · have h2 : Tendsto (fun n => τ (v (n + 1))) atTop (𝓝 (τ l)) := h1.comp (tendsto_add_atTop_nat 1)
      have h3 : Tendsto (fun n => τ (v (n + 1))) atTop (𝓝 l) := hl.congr fun n => (hτ n).symm
      exact hne l hlt (tendsto_nhds_unique h2 h3)
  · have h := hesc.comp (tendsto_atTop_atTop_of_monotone' hv.monotone hb)
    obtain ⟨n, hn⟩ := (h.eventually_gt_atTop |(z (v 0)).re|).exists
    simp only [Function.comp_apply, hre n] at hn
    exact lt_irrefl _ hn

/-! ## The strands of one line -/

private theorem self_up_loc (h : Line P β x S) (k : ℤ) :
    ∀ s, 0 < s → ∃ w : ℝ, 0 < w ∧ InjOn (up k x) (Icc (s - w) (s + w)) := by
  intro s hs
  obtain ⟨w, hw, _, hi, _⟩ := sec_up k (h.sec s hs)
  exact ⟨w, hw, hi⟩

private theorem self_up_cont (h : Line P β x S) (k : ℤ) : Continuous (up k x) := by
  show Continuous fun s => x s + (fullTurn : ℂ) * (k : ℂ) * Complex.I
  exact h.cont.add continuous_const

private theorem self_up_esc (h : Line P β x S) (k : ℤ) : Tendsto (fun s => |(up k x s).re|) atTop atTop := by
  simpa only [up, self_deck_re] using h.esc

private theorem self_bef_up {a b : ℝ → ℂ} {s t : ℝ} (n : ℤ) : Bef (up n a) (up n b) s t ↔ Bef a b s t := by
  simp only [Bef, up, self_deck_inj]

private theorem self_aft_up {a b : ℝ → ℂ} {s t : ℝ} (n : ℤ) : Aft (up n a) (up n b) s t ↔ Aft a b s t := by
  simp only [Aft, up, self_deck_inj]

/-- A line has no common arc with its own lift after a meeting. -/
private theorem self_no_aft (h : Line P β x S) {m : ℤ} (hm : Adm β m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hne : m ≠ 0 ∨ s ≠ t) : ¬Aft (up m x) x s t := by
  rintro ⟨w, τ0, hw, hc0, hm0, he, hb0⟩
  have h0 : SelfFollow (up m x) x t s (t + w) τ0 := ⟨hc0, hm0, he, hb0⟩
  obtain ⟨τ, hτ⟩ := self_arc (self_up_loc h m) (self_up_cont h m) (self_up_esc h m) h.cont
    (fun s' t' hs' ht' he' hb' => (((h.rule m hm) s' t' hs' ht' he').1 hb').1) ht (by linarith) hs h0
  have hτt : τ t = s := (hτ t le_rfl).2.2.1
  have hτc : ContinuousOn τ (Ici t) := by
    intro u hu
    have hu' : t ≤ u := hu
    refine ((hτ (u + 1) (by linarith)).1 u ⟨hu', by linarith⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one u))] with z hz hz'
    exact ⟨hz, (show z < u + 1 from hz').le⟩
  have hτx : ∀ v, t ≤ v → x v = deck m (x (τ v)) := fun v hv => (hτ v hv).2.2.2 v ⟨hv, le_rfl⟩
  have hτpos : ∀ v, t ≤ v → 0 < τ v := fun v hv => self_follow_pos (hτ v hv) hs ⟨hv, le_rfl⟩
  have hne' : ∀ v, t ≤ v → τ v ≠ v := by
    intro v hv hfix
    by_cases hm0 : m = 0
    · have hst : s ≠ t := hne.resolve_left fun h1 => h1 hm0
      have hinj := self_up_loc h 0
      rw [up_zero] at hinj
      have h2 := self_agree hinj isPreconnected_Icc (hτ v hv).1 continuousOn_id
        (fun z hz => self_follow_pos (hτ v hv) hs hz)
        (fun z hz => by
          have h1 := hτx z hz.1
          rw [hm0, self_deck_zero] at h1
          exact h1.symm)
        (right_mem_Icc.2 hv) hfix t (left_mem_Icc.2 hv)
      exact hst (hτt.symm.trans h2)
    · have h1 := hτx v hv
      rw [hfix] at h1
      exact self_deck_ne hm0 _ h1.symm
  have hre : ∀ v, t ≤ v → (x v).re = (x (τ v)).re := fun v hv => by rw [hτx v hv, self_deck_re]
  have hg : ∀ v, t ≤ v → ContinuousOn (fun u => τ u - u) (Icc t v) := fun v _ =>
    (hτc.mono Icc_subset_Ici_self).sub continuousOn_id
  rcases lt_or_gt_of_ne (hne' t le_rfl) with hlt | hlt
  · have hbelow : ∀ v, t ≤ v → τ v < v := by
      intro v hv
      by_contra hcon
      obtain ⟨z, hz, h0z⟩ := intermediate_value_Icc hv (hg v hv)
        (show (0 : ℝ) ∈ Icc (τ t - t) (τ v - v) from ⟨by linarith, by linarith [not_lt.1 hcon]⟩)
      exact hne' z hz.1 (sub_eq_zero.1 h0z)
    have hpre : ∀ w, ∃ v, t ≤ w → t ≤ v ∧ τ v = w := by
      intro w
      by_cases hw : t ≤ w
      · have hbig : ∃ V, t ≤ V ∧ w ≤ τ V := by
          by_contra hcon
          have hcon' : ∀ V, t ≤ V → τ V < w := fun V hV => not_le.1 fun h1 => hcon ⟨V, hV, h1⟩
          obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := w)).exists_bound_of_continuousOn
            (Complex.continuous_re.comp h.cont).continuousOn
          obtain ⟨V, hV1, hV2⟩ := ((h.esc.eventually_gt_atTop K).and (eventually_ge_atTop t)).exists
          have h1 := hK (τ V) ⟨(hτpos V hV2).le, (hcon' V hV2).le⟩
          simp only [Function.comp_apply, Real.norm_eq_abs] at h1
          rw [← hre V hV2] at h1
          exact absurd h1 (not_le.2 hV1)
        obtain ⟨V, hV1, hV2⟩ := hbig
        obtain ⟨z, hz, hzw⟩ := intermediate_value_Icc hV1 (hτc.mono Icc_subset_Ici_self)
          (show w ∈ Icc (τ t) (τ V) from ⟨by linarith, hV2⟩)
        exact ⟨z, fun _ => ⟨hz.1, hzw⟩⟩
      · exact ⟨0, fun h1 => absurd h1 hw⟩
    choose p hp using hpre
    have hstep : ∀ n, p^[n + 1] t = p (p^[n] t) := fun n => Function.iterate_succ_apply' p n t
    have hit : ∀ n, t ≤ p^[n] t := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [hstep]
        exact (hp _ ih).1
    have hback : ∀ n, τ (p^[n + 1] t) = p^[n] t := fun n => by
      rw [hstep]
      exact (hp _ (hit n)).2
    refine self_no_orbit h.cont h.esc hτc hne' (fun n => p^[n] t) (strictMono_nat_of_lt_succ fun n => ?_) le_rfl ?_
      (Or.inr hback)
    · show p^[n] t < p^[n + 1] t
      have h1 := hbelow _ (hit (n + 1))
      rwa [hback] at h1
    · intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show (x (p^[n + 1] t)).re = (x (p^[0] t)).re
        rw [hre _ (hit (n + 1)), hback]
        exact ih
  · have habove : ∀ v, t ≤ v → v < τ v := by
      intro v hv
      by_contra hcon
      obtain ⟨z, hz, h0z⟩ := intermediate_value_Icc' hv (hg v hv)
        (show (0 : ℝ) ∈ Icc (τ v - v) (τ t - t) from ⟨by linarith [not_lt.1 hcon], by linarith⟩)
      exact hne' z hz.1 (sub_eq_zero.1 h0z)
    have hstep : ∀ n, τ^[n + 1] t = τ (τ^[n] t) := fun n => Function.iterate_succ_apply' τ n t
    have hit : ∀ n, t ≤ τ^[n] t := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [hstep]
        exact ih.trans (habove _ ih).le
    refine self_no_orbit h.cont h.esc hτc hne' (fun n => τ^[n] t) (strictMono_nat_of_lt_succ fun n => ?_) le_rfl ?_
      (Or.inl fun n => (hstep n).symm)
    · show τ^[n] t < τ^[n + 1] t
      rw [hstep]
      exact habove _ (hit n)
    · intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show (x (τ^[n + 1] t)).re = (x (τ^[0] t)).re
        rw [hstep, ← hre _ (hit n)]
        exact ih

/-- 2.2: a line has no common arc with another strand of itself. -/
theorem self_free (_hP : 0 < P) (h : Line P β x S) {m : ℤ} (hm : Adm β m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hne : m ≠ 0 ∨ s ≠ t) (hst : deck m (x s) = x t) : ¬Bef (up m x) x s t := by
  intro hb
  exact self_no_aft h hm hs ht hne (((h.rule m hm) s t hs ht hst).1 hb).1

private theorem self_strand_obeys (h : Line P β x S) {k l : ℤ} (hkl : Adm β (k - l)) :
    Obeys P (up k x) (up l x) S S (((k - l : ℤ) : ℝ) * (P + β)) := by
  have h1 := obeys_up l (h.rule (k - l) hkl)
  rwa [up_up, sub_add_cancel] at h1

private theorem self_meet_sub {k l : ℤ} {s t : ℝ} (hst : up k x s = up l x t) : deck (k - l) (x s) = x t := by
  apply (self_deck_inj l).1
  rw [self_deck_deck, sub_add_cancel]
  exact hst

private theorem self_strand_free (hP : 0 < P) (h : Line P β x S) {k l : ℤ} (hkl : Adm β (k - l)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : k ≠ l ∨ s ≠ t) (hst : up k x s = up l x t) :
    ¬Bef (up k x) (up l x) s t := by
  have hne' : k - l ≠ 0 ∨ s ≠ t := hne.imp_left sub_ne_zero.2
  have h1 := self_free hP h hkl hs ht hne' (self_meet_sub hst)
  rwa [← self_bef_up l, up_up, sub_add_cancel] at h1

private theorem self_strand_low (hP : 0 < P) (h : Line P β x S) {k l : ℤ} (hkl : Adm β (k - l)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) : Low (up k x) (up l x) s t := by
  have h1 : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨w, hw, h2, h3, h4⟩ : ∃ w : ℝ, 0 < w ∧ w < s ∧ w < t ∧ 3 * w ≤ |s - t| := by
    have a0 : 0 < min s t := lt_min hs ht
    have a1 := min_le_left (min s t / 2) (|s - t| / 3)
    have a2 := min_le_right (min s t / 2) (|s - t| / 3)
    have a3 := min_le_left s t
    have a4 := min_le_right s t
    exact ⟨min (min s t / 2) (|s - t| / 3), lt_min (by linarith) (by linarith), by linarith, by linarith,
      by linarith⟩
  refine ⟨w, hw, fun u v hu hv _ huv => ?_⟩
  have hu0 : 0 < u := by
    have := (abs_le.1 hu).1
    linarith
  have hv0 : 0 < v := by
    have := (abs_le.1 hv).1
    linarith
  have huv' : u ≠ v := by
    intro e
    rw [e] at hu
    have h5 : |s - t| ≤ |v - t| + |v - s| := by
      have h6 : s - t = (v - t) - (v - s) := by ring
      rw [h6]
      exact abs_sub _ _
    linarith
  exact self_strand_free hP h hkl hu0 hv0 (Or.inr huv') huv

/-- Every arrival between two strands of one line has a positive gap on its side. -/
private theorem self_strand_pos (hP : 0 < P) (h : Line P β x S) {k l : ℤ} (hkl : Adm β (k - l)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : k ≠ l ∨ s ≠ t) (hst : up k x s = up l x t) {e : Side} {D : ℤ}
    (hA : Arr (up k x) (up l x) S S s t e D) : 0 < e.sign * (((k - l : ℤ) : ℝ) * (P + β) + P * D) := by
  have hO := self_strand_obeys h hkl
  have hn := self_strand_free hP h hkl hs ht hne hst
  have R := ((hO s t hs ht hst).2 hn).1
  have hne' : s ≠ t := by
    intro e'
    have h1 : k = l := by
      by_contra hk
      have h2 := self_meet_sub hst
      rw [← e'] at h2
      exact self_deck_ne (sub_ne_zero.2 hk) _ h2
    rcases hne with h2 | h2
    · exact h2 h1
    · exact h2 e'
  rcases lt_trichotomy (e.sign * (((k - l : ℤ) : ℝ) * (P + β) + P * D)) 0 with hlt | heq | hgt'
  · exfalso
    have hC := R.neg e D hA hlt
    rcases lt_or_gt_of_ne hne' with hts | hts
    · have hC' := (crs_up (-l)).2 hC
      rw [up_up, up_up, ← sub_eq_add_neg, add_neg_cancel, up_zero] at hC'
      exact h.nocross (k - l) hkl s t e hs hts (self_meet_sub hst) hC'
    · have hk : Adm β (l - k) := by
        have := self_adm_neg hkl
        rwa [neg_sub] at this
      have hC2 := crs_swap hP hs ht (sec_up k (h.sec s hs)) (sec_up l (h.sec t ht)) hO hst hn
        (self_strand_low hP h hkl hs ht hne') hC
      have hC' := (crs_up (-k)).2 hC2
      rw [up_up, up_up, ← sub_eq_add_neg, add_neg_cancel, up_zero] at hC'
      exact h.nocross (l - k) hk t s e.opp ht hts (self_meet_sub hst.symm) hC'
  · exfalso
    have hZ := R.zero e D hA heq
    rw [← self_aft_up (-l), up_up, up_up, ← sub_eq_add_neg, add_neg_cancel, up_zero] at hZ
    exact self_no_aft h hkl hs ht (Or.inr hne') hZ
  · exact hgt'

private theorem self_strand_touch (hP : 0 < P) (h : Line P β x S) {k l : ℤ} (hkl : Adm β (k - l)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : k ≠ l ∨ s ≠ t) (hst : up k x s = up l x t) {e : Side} {D : ℤ}
    (hA : Arr (up k x) (up l x) S S s t e D) : Touch (up k x) (up l x) S S s t e D :=
  touch_of hP hs ht (sec_up k (h.sec s hs)) (sec_up l (h.sec t ht)) (self_strand_obeys h hkl) hst
    (self_strand_free hP h hkl hs ht hne hst) hA (self_strand_pos hP h hkl hs ht hne hst hA)

private theorem self_strand_arr (hP : 0 < P) (h : Line P β x S) {k l : ℤ} (hkl : Adm β (k - l)) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : k ≠ l ∨ s ≠ t) (hst : up k x s = up l x t) :
    ∃ (e : Side) (D : ℤ), Arr (up k x) (up l x) S S s t e D :=
  (((self_strand_obeys h hkl) s t hs ht hst).2 (self_strand_free hP h hkl hs ht hne hst)).1.ex

/-- 2.2: every meeting of two different strands of a line is a contact. -/
theorem self_touch (hP : 0 < P) (h : Line P β x S) {m : ℤ} (hm : Adm β m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hne : m ≠ 0 ∨ s ≠ t) (hst : deck m (x s) = x t) :
    ∃ e D, Touch (up m x) x S S s t e D ∧ 0 < e.sign * (m * (P + β) + P * D) := by
  have hm' : Adm β (m - 0) := by rwa [sub_zero]
  have hst' : up m x s = up 0 x t := by
    rw [up_zero]
    exact hst
  obtain ⟨e, D, hA⟩ := self_strand_arr hP h hm' hs ht hne hst'
  have h1 := self_strand_touch hP h hm' hs ht hne hst' hA
  have h2 := self_strand_pos hP h hm' hs ht hne hst' hA
  rw [up_zero] at h1
  rw [sub_zero] at h2
  exact ⟨e, D, h1, h2⟩

private theorem self_lam_deck (f : Flattening) (j : ℤ) (z w : ℂ) :
    Lam f (deck j z) (deck j w) = Lam f z w + fullTurn * j := by
  have h1 : deck j w - deck j z = w - z := by
    simp only [deck]
    ring
  have h2 : (deck j z).im = z.im + fullTurn * j := by
    simp [deck, Complex.mul_re, Complex.mul_im]
  unfold Lam expTurn
  rw [exp_deck, exp_deck, h1, h2]
  by_cases h : z = w
  · rw [ite_eq_left h, ite_eq_left (congrArg (deck j) h)]
    ring
  · rw [ite_eq_right h, ite_eq_right fun e => h ((self_deck_inj j).1 e)]
    ring

/-- An arrival does not change when both strands are moved by the same number of turns. -/
private theorem self_arr_up {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {s t : ℝ} {e : Side} {D : ℤ} (j : ℤ)
    (h : Arr a b Sa Sb s t e D) : Arr (up j a) (up j b) Sa Sb s t e D := by
  obtain ⟨f, h1, h2, h3, m, n, hD, h4, h5⟩ := h
  refine ⟨f, ?_, ?_, ?_, m + j, n + j, by omega, ?_, ?_⟩
  · simpa only [Str, up, exp_deck] using h1
  · simpa only [ht, up, exp_deck] using h2
  · simpa only [ht, up, exp_deck] using h3
  · refine h4.mono fun u hu => ?_
    show Sa s u + Lam f (deck j (a s)) (deck j (a u)) = fullTurn * ((m + j : ℤ) : ℝ)
    rw [self_lam_deck]
    push_cast
    linear_combination hu
  · refine h5.mono fun u hu => ?_
    show Sb u t + Lam f (deck j (b u)) (deck j (b t)) =
      Flattening.halfArg e (-f.F (Complex.exp (deck j (b u)))) + fullTurn * ((n + j : ℤ) : ℝ)
    rw [self_lam_deck, exp_deck]
    push_cast
    linear_combination hu

/-! ## The initial values of the lifts -/

/-- Two curves which go on together after a common arc, the first without a common arc with a later copy of itself:
no common arc ends in a small box below the time of the second. -/
private theorem self_box {a b : ℝ → ℂ} (hloc : ∀ s, 0 < s → ∃ w : ℝ, 0 < w ∧ InjOn a (Icc (s - w) (s + w)))
    (ha : Continuous a) (hesc : Tendsto (fun s => |(a s).re|) atTop atTop) (hb : Continuous b)
    (hO : ∀ s t, 0 < s → 0 < t → a s = b t → Bef a b s t → Aft a b s t)
    (hself : ∀ s t, 0 < s → 0 < t → s ≠ t → ¬Aft a a s t) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hn : ¬Bef a b s t) :
    ∃ w : ℝ, 0 < w ∧ ∀ u v, |u - s| ≤ w → |v - t| ≤ w → v ≤ t → a u = b v → ¬Bef a b u v := by
  by_contra hcon
  have key : ∀ n : ℕ, ∃ u v : ℝ, |u - s| ≤ min (min s t / 2) (1 / ((n : ℝ) + 1)) ∧
      |v - t| ≤ min (min s t / 2) (1 / ((n : ℝ) + 1)) ∧ v ≤ t ∧ a u = b v ∧ Bef a b u v := by
    intro n
    by_contra h
    exact hcon ⟨min (min s t / 2) (1 / ((n : ℝ) + 1)),
      lt_min (half_pos (lt_min hs ht)) Nat.one_div_pos_of_nat,
      fun u v h1 h2 h3 h4 h5 => h ⟨u, v, h1, h2, h3, h4, h5⟩⟩
  choose U V hU hV hVt hab hbef using key
  have hU0 : ∀ n, 0 < U n := by
    intro n
    have h1 := (abs_le.1 (hU n)).1
    have h2 := min_le_left (min s t / 2) (1 / ((n : ℝ) + 1))
    have h3 := min_le_left s t
    linarith
  have hV0 : ∀ n, 0 < V n := by
    intro n
    have h1 := (abs_le.1 (hV n)).1
    have h2 := min_le_left (min s t / 2) (1 / ((n : ℝ) + 1))
    have h3 := min_le_right s t
    linarith
  have htend : ∀ (W : ℕ → ℝ) (l : ℝ), (∀ n, |W n - l| ≤ min (min s t / 2) (1 / ((n : ℝ) + 1))) →
      Tendsto W atTop (𝓝 l) := by
    intro W l hW
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [Real.dist_eq]
    exact (hW n).trans (min_le_right _ _)
  have hUs := htend U s hU
  have hVt' := htend V t hV
  have key2 : ∀ n, ∃ (p : ℝ) (σ : ℝ → ℝ), 0 < p ∧ p < V n ∧ 0 < σ p ∧
      (∀ M, p ≤ M → SelfFollow a b p (σ p) M σ) ∧ σ (V n) = U n := by
    intro n
    obtain ⟨w, τ, hw, hc, hm, he, hbτ⟩ := hbef n
    have hv : V n ∈ Icc (V n - w) (V n) := right_mem_Icc.2 (by linarith)
    have h1 : ∀ᶠ z in 𝓝[Icc (V n - w) (V n)] (V n), 0 < τ z :=
      (hc (V n) hv).eventually (Ioi_mem_nhds (by rw [he]; exact hU0 n))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
    obtain ⟨d, hd0, hd1, hd2, hd3⟩ : ∃ d : ℝ, 0 < d ∧ d < δ ∧ d ≤ w ∧ d < V n := by
      have a1 := min_le_left (min (δ / 2) w) (V n / 2)
      have a2 := min_le_right (min (δ / 2) w) (V n / 2)
      have a3 := min_le_left (δ / 2) w
      have a4 := min_le_right (δ / 2) w
      have a5 := hV0 n
      exact ⟨min (min (δ / 2) w) (V n / 2), lt_min (lt_min (by linarith) hw) (by linarith), by linarith,
        by linarith, by linarith⟩
    have hp : V n - d ∈ Icc (V n - w) (V n) := ⟨by linarith, by linarith⟩
    have hτp : 0 < τ (V n - d) := by
      refine hball ⟨?_, hp⟩
      rw [Metric.mem_ball, Real.dist_eq, show V n - d - V n = -d by ring, abs_neg, abs_of_pos hd0]
      exact hd1
    have sub : Icc (V n - d) (V n) ⊆ Icc (V n - w) (V n) := Icc_subset_Icc_left hp.1
    have h0 : SelfFollow a b (V n - d) (τ (V n - d)) (V n) τ :=
      ⟨hc.mono sub, hm.mono sub, rfl, fun u hu => hbτ u (sub hu)⟩
    obtain ⟨σ, hσ⟩ := self_arc hloc ha hesc hb hO (show 0 < V n - d by linarith) (show V n - d < V n by linarith)
      hτp h0
    have h2 := hσ (V n) (by linarith)
    have h3 : σ (V n - d) = τ (V n - d) := h2.2.2.1
    refine ⟨V n - d, σ, by linarith, by linarith, h3.symm ▸ hτp, fun M hM => h3.symm ▸ hσ M hM, ?_⟩
    have h4 := self_follow_eq hloc hτp h2 h0 (right_mem_Icc.2 (show V n - d ≤ V n by linarith)) le_rfl
    exact h4.trans he
  choose p σ hp0 hpV hσp hfol hσU using key2
  have hev : ∀ᶠ n in atTop, U n = σ 0 (V n) := by
    filter_upwards [hVt'.eventually (Ioi_mem_nhds (show p 0 < t from (hpV 0).trans_le (hVt 0)))] with n hn0
    have hn0' : p 0 < V n := hn0
    obtain ⟨q, hq⟩ : ∃ q, q = max (p 0) (p n) := ⟨_, rfl⟩
    have hq0 : p 0 ≤ q := hq ▸ le_max_left _ _
    have hqn : p n ≤ q := hq ▸ le_max_right _ _
    have hqV : q ≤ V n := hq ▸ max_le hn0'.le (hpV n).le
    have hqpos : 0 < q := (hp0 0).trans_le hq0
    have H : ∀ M, q ≤ M → (ContinuousOn (σ 0) (Icc q M) ∧ ContinuousOn (σ n) (Icc q M)) ∧
        (∀ u ∈ Icc q M, 0 < σ 0 u ∧ 0 < σ n u ∧ a (σ 0 u) = b u ∧ a (σ n u) = b u) ∧
        StrictMonoOn (σ n) (Icc q M) := by
      intro M hM
      have f0 := hfol 0 M (hq0.trans hM)
      have fn := hfol n M (hqn.trans hM)
      have s0 : Icc q M ⊆ Icc (p 0) M := Icc_subset_Icc_left hq0
      have sn : Icc q M ⊆ Icc (p n) M := Icc_subset_Icc_left hqn
      exact ⟨⟨f0.1.mono s0, fn.1.mono sn⟩, fun u hu => ⟨self_follow_pos f0 (hσp 0) (s0 hu),
        self_follow_pos fn (hσp n) (sn hu), (f0.2.2.2 u (s0 hu)).symm, (fn.2.2.2 u (sn hu)).symm⟩, fn.2.1.mono sn⟩
    by_cases hex : ∃ z, q ≤ z ∧ σ 0 z = σ n z
    · obtain ⟨z, hz, hz'⟩ := hex
      have h1 := H (max z (V n)) (le_trans hz (le_max_left _ _))
      have h2 := self_agree hloc isPreconnected_Icc h1.1.1 h1.1.2 (fun u hu => (h1.2.1 u hu).1)
        (fun u hu => (h1.2.1 u hu).2.2.1.trans (h1.2.1 u hu).2.2.2.symm) ⟨hz, le_max_left _ _⟩ hz'
        (V n) ⟨hqV, le_max_right _ _⟩
      exact (hσU n).symm.trans h2.symm
    · exfalso
      have h1 := H (q + 1) (by linarith)
      have hq1 : q < q + 1 := lt_add_one q
      have mq : q ∈ Icc q (q + 1) := left_mem_Icc.2 hq1.le
      obtain ⟨g, gc, gm, ge, gv⟩ := self_inv hq1 h1.1.2 h1.2.2
      have hw : σ n q < σ n (q + 1) := h1.2.2 mq (right_mem_Icc.2 hq1.le) hq1
      have e : σ n q + (σ n (q + 1) - σ n q) = σ n (q + 1) := by ring
      refine hself (σ 0 q) (σ n q) (h1.2.1 q mq).1 (h1.2.1 q mq).2.1 (fun h => hex ⟨q, le_rfl, h⟩)
        ⟨σ n (q + 1) - σ n q, σ 0 ∘ g, sub_pos.2 hw, ?_, ?_, ?_, ?_⟩
      · rw [e]
        exact h1.1.1.comp gc fun v hv => (gv v hv).1
      · rw [e]
        have h01 : StrictMonoOn (σ 0) (Icc q (q + 1)) :=
          (hfol 0 (q + 1) (by linarith)).2.1.mono (Icc_subset_Icc_left hq0)
        exact h01.comp gm fun v hv => (gv v hv).1
      · rw [Function.comp_apply, ge]
      · rw [e]
        intro v hv
        have h2 := gv v hv
        have h3 := h1.2.1 (g v) h2.1
        show a v = a (σ 0 (g v))
        rw [h3.2.2.1, ← h3.2.2.2, h2.2]
  have hlim : σ 0 t = s := by
    have h1 := hfol 0 (t + 1) (by have := (hpV 0).trans_le (hVt 0); linarith)
    have hmem : Icc (p 0) (t + 1) ∈ 𝓝 t :=
      Icc_mem_nhds ((hpV 0).trans_le (hVt 0)) (lt_add_one t)
    have h2 : ContinuousAt (σ 0) t := h1.1.continuousAt hmem
    have h3 : Tendsto (fun n => σ 0 (V n)) atTop (𝓝 (σ 0 t)) := h2.tendsto.comp hVt'
    exact tendsto_nhds_unique (h3.congr' (hev.mono fun n hn => hn.symm)) hUs
  have hp0t : p 0 < t := (hpV 0).trans_le (hVt 0)
  have h1 := hfol 0 t hp0t.le
  have e : t - (t - p 0) = p 0 := sub_sub_cancel _ _
  refine hn ⟨t - p 0, σ 0, sub_pos.2 hp0t, ?_, ?_, hlim, ?_⟩
  · rw [e]; exact h1.1
  · rw [e]; exact h1.2.1
  · rw [e]; exact h1.2.2.2

/-- No common arc ends near a meeting without a common arc before it, unless both times are later. -/
theorem low_of (h : Lines P β c x y Sx Sy) {i j : Bool × ℤ} (hij : Adm β (i.2 - j.2)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : cv x y i s = cv x y j t) (hn : ¬Bef (cv x y i) (cv x y j) s t) : Low (cv x y i) (cv x y j) s t := by
  have hline : ∀ k : Bool × ℤ, ∃ (z : ℝ → ℂ) (Sz : ℝ → ℝ → ℝ), Line P β z Sz ∧ cv x y k = up k.2 z ∧
      (k.1 = false → z = x) ∧ (k.1 = true → z = y) := by
    rintro ⟨_ | _, k⟩
    · exact ⟨x, Sx, h.lx, rfl, fun _ => rfl, fun e => (Bool.false_ne_true e).elim⟩
    · exact ⟨y, Sy, h.ly, rfl, fun e => (Bool.false_ne_true e.symm).elim, fun _ => rfl⟩
  obtain ⟨z, Sz, hz, ei, zx, zy⟩ := hline i
  obtain ⟨z', Sz', hz', ej, zx', zy'⟩ := hline j
  by_cases h1 : i.1 = j.1
  · have hzz : z' = z := by
      cases hi : i.1
      · rw [zx hi, zx' (h1.symm.trans hi)]
      · rw [zy hi, zy' (h1.symm.trans hi)]
    rw [hzz] at ej
    have hne : s ≠ t := by
      intro e
      have h2 : up i.2 z s = up j.2 z s := by
        rw [ei, ej, ← e] at hst
        exact hst
      have h3 : i.2 = j.2 := by
        by_contra hk
        exact self_deck_ne (sub_ne_zero.2 hk) _ (self_meet_sub h2)
      apply hn
      rw [ei, ej, ← h3, ← e]
      exact ⟨1, id, one_pos, continuousOn_id, strictMono_id.strictMonoOn _, rfl, fun _ _ => rfl⟩
    rw [ei, ej]
    exact self_strand_low h.pos hz hij hs ht hne
  · have hji : Adm β (j.2 - i.2) := by
      have := self_adm_neg hij
      rwa [neg_sub] at this
    have hself : ∀ (w : ℝ → ℂ) (Sw : ℝ → ℝ → ℝ), Line P β w Sw → ∀ k : ℤ, ∀ u v, 0 < u → 0 < v → u ≠ v →
        ¬Aft (up k w) (up k w) u v := by
      intro w Sw hw k u v hu hv huv haft
      rw [self_aft_up] at haft
      have h2 := self_no_aft hw (m := 0) (Or.inl rfl) hu hv (Or.inr huv)
      rw [up_zero] at h2
      exact h2 haft
    have hab : ∀ u v, 0 < u → 0 < v → cv x y i u = cv x y j v → Bef (cv x y i) (cv x y j) u v →
        Aft (cv x y i) (cv x y j) u v := fun u v hu hv e hb => (((obeys_all h i j hij) u v hu hv e).1 hb).1
    have hba : ∀ u v, 0 < u → 0 < v → cv x y j u = cv x y i v → Bef (cv x y j) (cv x y i) u v →
        Aft (cv x y j) (cv x y i) u v := fun u v hu hv e hb => (((obeys_all h j i hji) u v hu hv e).1 hb).1
    have hci : Continuous (cv x y i) := ei ▸ self_up_cont hz i.2
    have hcj : Continuous (cv x y j) := ej ▸ self_up_cont hz' j.2
    obtain ⟨w1, hw1, H1⟩ := self_box (a := cv x y i) (b := cv x y j) (ei ▸ self_up_loc hz i.2) hci
      (ei ▸ self_up_esc hz i.2) hcj hab (ei ▸ hself z Sz hz i.2) hs ht hn
    obtain ⟨w2, hw2, H2⟩ := self_box (a := cv x y j) (b := cv x y i) (ej ▸ self_up_loc hz' j.2) hcj
      (ej ▸ self_up_esc hz' j.2) hci hba (ej ▸ hself z' Sz' hz' j.2) ht hs (fun hb => hn (bef_symm.2 hb))
    refine ⟨min w1 w2, lt_min hw1 hw2, fun u v hu hv hlow huv => ?_⟩
    rcases hlow with hlow | hlow
    · intro hb
      exact H2 v u (hv.trans (min_le_right _ _)) (hu.trans (min_le_right _ _)) hlow huv.symm (bef_symm.1 hb)
    · exact H1 u v (hu.trans (min_le_left _ _)) (hv.trans (min_le_left _ _)) hlow huv

/-! ## Patching the lifts -/

private def selfSquare (p : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := Icc (p.1 - r) (p.1 + r) ×ˢ Icc (p.2 - r) (p.2 + r)

private theorem self_square_nhds (p : ℝ × ℝ) {r : ℝ} (hr : 0 < r) : selfSquare p r ∈ 𝓝 p :=
  prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by linarith) (by linarith))

private theorem self_square_dist {p q : ℝ × ℝ} {r ε : ℝ} (h : q ∈ selfSquare p r) (hr : r < ε) : dist q p < ε := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  rw [Prod.dist_eq]
  refine max_lt ?_ ?_
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- The local form which the patching needs at a point `p`. -/
private def SelfLocal (Q : Set (ℝ × ℝ)) (w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Prop :=
  ∃ r0 : ℝ, 0 < r0 ∧ (∀ r, 0 < r → r ≤ r0 → IsConnected {q | q ∈ Q ∩ selfSquare p r ∧ w q ≠ 0}) ∧
    ∃ f : ℝ × ℝ → ℝ, ContinuousOn f {q | q ∈ Q ∩ selfSquare p r0 ∧ w q ≠ 0} ∧
      ∀ q ∈ Q ∩ selfSquare p r0, w q ≠ 0 → ArgOf (f q) (w q)

private theorem self_patch {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q) (hc : IsCompact Q) {w : ℝ × ℝ → ℂ}
    (hw : ContinuousOn w Q) (h : ∀ p ∈ Q, SelfLocal Q w p) :
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F {q | q ∈ Q ∧ w q ≠ 0} ∧ ∀ q ∈ Q, w q ≠ 0 → ArgOf (F q) (w q) := by
  have hloc : ∀ p ∈ Q, ∀ U ∈ 𝓝 p, ∃ V, V ⊆ U ∩ Q ∧ V ∈ 𝓝[Q] p ∧ IsConnected {q | q ∈ V ∧ w q ≠ 0} := by
    intro p hp U hU
    obtain ⟨r0, hr0, hcon, _⟩ := h p hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hr : 0 < min r0 (ε / 2) := lt_min hr0 (by linarith)
    refine ⟨Q ∩ selfSquare p (min r0 (ε / 2)), fun q hq => ⟨hball ?_, hq.1⟩,
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (self_square_nhds p hr)),
      hcon _ hr (min_le_left _ _)⟩
    exact self_square_dist hq.2 ((min_le_right _ _).trans_lt (by linarith))
  have hlift : ∀ p ∈ Q, ∃ V, V ⊆ Q ∧ V ∈ 𝓝[Q] p ∧ ∃ f : ℝ × ℝ → ℝ, ContinuousOn f {q | q ∈ V ∧ w q ≠ 0} ∧
      ∀ q ∈ V, w q ≠ 0 → w q = ‖w q‖ * Complex.exp (f q * Complex.I) := by
    intro p hp
    obtain ⟨r0, hr0, _, f, hf, hfa⟩ := h p hp
    exact ⟨Q ∩ selfSquare p r0, inter_subset_left,
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (self_square_nhds p hr0)), f, hf,
      fun q hq hne => (hfa q hq hne).2⟩
  obtain ⟨_, F, hF, hFa⟩ := PatchLift.patch_lift hQ hc hw hloc hlift
  exact ⟨F, hF, fun q hq hne => ⟨hne, hFa q hq hne⟩⟩

private theorem self_argOf_mul {z v : ℂ} (hz : z ≠ 0) (hv : v ≠ 0) : ArgOf (z.arg + v.arg) (z * v) := by
  refine ⟨mul_ne_zero hz hv, ?_⟩
  show z * v = (‖z * v‖ : ℂ) * Complex.exp (((z.arg + v.arg : ℝ) : ℂ) * Complex.I)
  rw [norm_mul]
  push_cast
  rw [add_mul, Complex.exp_add, mul_mul_mul_comm, Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]

private theorem self_regular {Q : Set (ℝ × ℝ)} (hQ : Convex ℝ Q) {w : ℝ × ℝ → ℂ} (hw : ContinuousOn w Q)
    {p : ℝ × ℝ} (hp : p ∈ Q) (h0 : w p ≠ 0) : SelfLocal Q w p := by
  have h1 : ∀ᶠ q in 𝓝[Q] p, w q ∈ Metric.ball (w p) ‖w p‖ :=
    (hw p hp).eventually (Metric.ball_mem_nhds _ (norm_pos_iff.2 h0))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hnear : ∀ r, r ≤ ε / 2 → ∀ q ∈ Q ∩ selfSquare p r, ‖w q - w p‖ < ‖w p‖ ∧ w q ≠ 0 := by
    intro r hr q hq
    have h2 := hball ⟨self_square_dist hq.2 (hr.trans_lt (by linarith)), hq.1⟩
    have h3 : ‖w q - w p‖ < ‖w p‖ := by
      rw [← dist_eq_norm]
      exact h2
    refine ⟨h3, fun h4 => ?_⟩
    rw [h4, zero_sub, norm_neg] at h3
    exact lt_irrefl _ h3
  refine ⟨ε / 2, by linarith, fun r hr hr' => ?_,
    fun q => (w q / w p).arg + (w p).arg, ?_, fun q hq hne => ?_⟩
  · have e : {q | q ∈ Q ∩ selfSquare p r ∧ w q ≠ 0} = Q ∩ selfSquare p r :=
      Set.ext fun q => ⟨fun h => h.1, fun h => ⟨h, (hnear r hr' q h).2⟩⟩
    rw [e]
    exact (hQ.inter ((convex_Icc _ _).prod (convex_Icc _ _))).isConnected
      ⟨p, hp, mem_of_mem_nhds (self_square_nhds p hr)⟩
  · intro q hq
    have hslit : w q / w p ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      have h2 : ‖w q / w p - 1‖ < 1 := by
        rw [div_sub_one h0, norm_div, div_lt_one (norm_pos_iff.2 h0)]
        exact (hnear _ le_rfl q hq.1).1
      have h3 := (abs_le.1 (Complex.abs_re_le_norm (w q / w p - 1))).1
      rw [Complex.sub_re, Complex.one_re] at h3
      linarith
    have h4 : ContinuousWithinAt (fun z => w z / w p) {q | q ∈ Q ∩ selfSquare p (ε / 2) ∧ w q ≠ 0} q :=
      ((hw q hq.1.1).mono fun z hz => hz.1.1).div_const _
    have h5 := ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z => w z / w p)
      (Complex.continuousAt_arg hslit) h4
    exact h5.add continuousWithinAt_const
  · have h2 := self_argOf_mul (div_ne_zero hne h0) h0
    rwa [div_mul_cancel₀ _ h0] at h2

/-- A contact gives the local form on every small rectangle around it. -/
private theorem self_contact {Q : Set (ℝ × ℝ)} {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {u v : ℝ} {e : Side} {D : ℤ}
    (hT : TchF a b Sa Sb u v e D) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ r, 0 < r → r ≤ R → ∃ s1 s2 t1 t2 : ℝ, u - r ≤ s1 ∧ s1 ≤ u ∧ u ≤ s2 ∧ s2 ≤ u + r ∧ s1 < s2 ∧
      v - r ≤ t1 ∧ t1 ≤ v ∧ v ≤ t2 ∧ t2 ≤ v + r ∧ t1 < t2 ∧ Q ∩ selfSquare (u, v) r = Icc s1 s2 ×ˢ Icc t1 t2) :
    SelfLocal Q (fun q => a q.1 - b q.2) (u, v) := by
  obtain ⟨w, hw, hG, F, hF⟩ := hT
  have hr0 : 0 < min w R := lt_min hw hR
  refine ⟨min w R, hr0, fun r hr hr' => ?_, fun q => F q.1 q.2, ?_, ?_⟩
  · have hrw : r ≤ w := hr'.trans (min_le_left _ _)
    obtain ⟨s1, s2, t1, t2, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, he⟩ := hQ r hr (hr'.trans (min_le_right _ _))
    have e' : {q : ℝ × ℝ | q ∈ Q ∩ selfSquare (u, v) r ∧ a q.1 - b q.2 ≠ 0} =
        {q | q ∈ Icc s1 s2 ×ˢ Icc t1 t2 ∧ a q.1 ≠ b q.2} := by
      rw [he]
      simp only [sub_ne_zero]
    rw [e']
    refine ⟨?_, ?_⟩
    · rcases lt_or_ge u s2 with h | h
      · exact ⟨(s2, v), ⟨⟨a5.le, le_rfl⟩, ⟨b2, b3⟩⟩, (hF.right s2 ⟨h, by linarith⟩).1⟩
      · have h' : s1 < u := by linarith
        exact ⟨(s1, v), ⟨⟨le_rfl, a5.le⟩, ⟨b2, b3⟩⟩, (hF.left s1 ⟨by linarith, h'⟩).1⟩
    · exact hG s1 s2 t1 t2 (by linarith) a2 a3 (by linarith) a5 (by linarith) b2 b3 (by linarith) b5
        (subset_univ _)
  · refine hF.lift.1.mono fun q hq => ?_
    obtain ⟨⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩, hne⟩ := hq
    have hm := min_le_left w R
    simp only at h1 h2 h3 h4
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, mem_univ _⟩, sub_ne_zero.1 hne⟩
  · intro q hq hne
    obtain ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq
    have hm := min_le_left w R
    simp only at h1 h2 h3 h4
    exact hF.lift.2 q.1 q.2 ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, mem_univ _⟩
      (sub_ne_zero.1 hne)

/-- The lift of the secants of `x` over the triangle of times in `[a, T]`, starting with the secant lift. -/
theorem self_lift (hP : 0 < P) (h : Line P β x S) {a T : ℝ} (ha : 0 < a) (haT : a < T) :
    ∃ A : ℝ → ℝ → ℝ, LiftOn {p | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} x x A ∧
      ∃ w : ℝ, 0 < w ∧ ∀ u v, a ≤ v → v < u → u ≤ T → u - v < w → A u v = S v u := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : Set (ℝ × ℝ), Q = {p | a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := ⟨_, rfl⟩
  have hmemQ : ∀ p : ℝ × ℝ, p ∈ Q ↔ a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T := fun p => by
    rw [hQdef]
    exact Iff.rfl
  have hconv : Convex ℝ Q := by
    intro p hp q hq c1 c2 hc1 hc2 hsum
    rw [hmemQ] at hp hq ⊢
    have e : ∀ c : ℝ, c1 * c + c2 * c = c := fun c => by rw [← add_mul, hsum, one_mul]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · linarith [e a, mul_le_mul_of_nonneg_left hp.1 hc1, mul_le_mul_of_nonneg_left hq.1 hc2]
    · linarith [mul_le_mul_of_nonneg_left hp.2.1 hc1, mul_le_mul_of_nonneg_left hq.2.1 hc2]
    · linarith [e T, mul_le_mul_of_nonneg_left hp.2.2 hc1, mul_le_mul_of_nonneg_left hq.2.2 hc2]
  have hcomp : IsCompact Q := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a T ×ˢ Icc a T)).of_isClosed_subset ?_ fun p hp => ?_
    · rw [hQdef]
      exact (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const))
    · have h1 := (hmemQ p).1 hp
      exact ⟨⟨h1.1.trans h1.2.1, h1.2.2⟩, ⟨h1.1, h1.2.1.trans h1.2.2⟩⟩
  have hw : Continuous fun p : ℝ × ℝ => x p.1 - x p.2 :=
    (h.cont.comp continuous_fst).sub (h.cont.comp continuous_snd)
  have hlocal : ∀ p ∈ Q, SelfLocal Q (fun p => x p.1 - x p.2) p := by
    rintro ⟨u, v⟩ hp
    have hp' := (hmemQ (u, v)).1 hp
    simp only at hp'
    obtain ⟨hav, hvu, huT⟩ := hp'
    have hu0 : 0 < u := ha.trans_le (hav.trans hvu)
    have hv0 : 0 < v := ha.trans_le hav
    by_cases hz : x u - x v = 0
    swap
    · exact self_regular hconv hw.continuousOn hp hz
    rcases hvu.lt_or_eq with hlt | heq
    · have hst : deck 0 (x u) = x v := by
        rw [self_deck_zero]
        exact sub_eq_zero.1 hz
      obtain ⟨e, D, hT, _⟩ := self_touch hP h (m := 0) (Or.inl rfl) hu0 hv0 (Or.inr hlt.ne') hst
      rw [up_zero] at hT
      refine self_contact (a := x) (b := x) hT.tch (R := (u - v) / 3) (by linarith) fun r hr hr' => ?_
      have m1 := min_le_left (u + r) T
      have m2 := min_le_right (u + r) T
      have m3 := le_max_left (v - r) a
      have m4 := le_max_right (v - r) a
      have c1 : u ≤ min (u + r) T := le_min (by linarith) huT
      have c2 : max (v - r) a ≤ v := max_le (by linarith) hav
      refine ⟨u - r, min (u + r) T, max (v - r) a, v + r, le_rfl, by linarith, c1, m1, by linarith, m3, c2,
        by linarith, le_rfl, by linarith, ?_⟩
      ext q
      simp only [selfSquare, mem_inter_iff, hmemQ, mem_prod, mem_Icc, le_min_iff, max_le_iff]
      constructor
      · rintro ⟨⟨h1, _, h3⟩, ⟨h4, h5⟩, h6, h7⟩
        exact ⟨⟨h4, h5, h3⟩, ⟨h6, h1⟩, h7⟩
      · rintro ⟨⟨h4, h5, h3⟩, ⟨h6, h1⟩, h7⟩
        exact ⟨⟨h1, by linarith, h3⟩, ⟨h4, h5⟩, h6, h7⟩
    · have huv : u = v := heq.symm
      rw [huv] at hp huT hu0 ⊢
      obtain ⟨δ, hδ, _, hinj, hSc, hS⟩ := h.sec v hv0
      have hwin : ∀ r, r ≤ δ → ∀ q ∈ Q ∩ selfSquare (v, v) r,
          (v - δ ≤ q.2 ∧ q.1 ≤ v + δ) ∧ (x q.1 - x q.2 ≠ 0 ↔ q.2 < q.1) := by
        intro r hr q hq
        obtain ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩⟩ := hq
        simp only at h2 h3 h4 h5
        have h6 := ((hmemQ q).1 h1).2.1
        refine ⟨⟨by linarith, by linarith⟩, fun hne => ?_, fun hlt h0 => ?_⟩
        · exact h6.lt_of_ne fun e => hne (by rw [e, sub_self])
        · have i1 : q.1 ∈ Icc (v - δ) (v + δ) := ⟨by linarith, by linarith⟩
          have i2 : q.2 ∈ Icc (v - δ) (v + δ) := ⟨by linarith, by linarith⟩
          exact hlt.ne' (hinj i1 i2 (sub_eq_zero.1 h0))
      refine ⟨δ, hδ, fun r hr hr' => ?_, fun q => S q.2 q.1, ?_, ?_⟩
      · have e' : {q : ℝ × ℝ | q ∈ Q ∩ selfSquare (v, v) r ∧ x q.1 - x q.2 ≠ 0} =
            (Q ∩ selfSquare (v, v) r) ∩ (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioi 0 := by
          ext q
          simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, LinearMap.sub_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, mem_Ioi, sub_pos]
          exact and_congr_right fun hq => (hwin r hr' q hq).2
        rw [e']
        refine ((hconv.inter ((convex_Icc _ _).prod (convex_Icc _ _))).inter
          ((convex_Ioi _).linear_preimage _)).isConnected ?_
        have key : ∀ q : ℝ × ℝ, q ∈ Q → q ∈ selfSquare (v, v) r → q.2 < q.1 →
            ((Q ∩ selfSquare (v, v) r) ∩ (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioi 0).Nonempty := by
          intro q h1 h2 h3
          exact ⟨q, ⟨h1, h2⟩, by simpa [sub_pos] using h3⟩
        rcases huT.lt_or_eq with h1 | h1
        · have m1 := min_le_left T (v + r)
          have m2 := min_le_right T (v + r)
          have c1 : v < min T (v + r) := lt_min h1 (by linarith)
          refine key (min T (v + r), v) ((hmemQ _).2 ⟨hav, c1.le, m1⟩) ?_ c1
          exact ⟨⟨show v - r ≤ min T (v + r) by linarith, m2⟩,
            ⟨show v - r ≤ v by linarith, show v ≤ v + r by linarith⟩⟩
        · have m3 := le_max_left a (v - r)
          have m4 := le_max_right a (v - r)
          have c1 : max a (v - r) < v := max_lt (by rw [h1]; exact haT) (by linarith)
          refine key (v, max a (v - r)) ((hmemQ _).2 ⟨m3, c1.le, huT⟩) ?_ c1
          exact ⟨⟨show v - r ≤ v by linarith, show v ≤ v + r by linarith⟩,
            ⟨m4, show max a (v - r) ≤ v + r by linarith⟩⟩
      · refine hSc.comp (continuous_snd.prodMk continuous_fst).continuousOn fun q hq => ?_
        obtain ⟨h1, h2⟩ := hwin δ le_rfl q hq.1
        exact ⟨h1.1, h2.1 hq.2, h1.2⟩
      · intro q hq hne
        obtain ⟨h1, h2⟩ := hwin δ le_rfl q hq
        exact hS q.2 q.1 h1.1 (h2.1 hne) h1.2
  obtain ⟨F, hF, hFa⟩ := self_patch hconv hcomp hw.continuousOn hlocal
  -- the strip along the diagonal
  choose ws hws using fun s : Icc a T => h.sec s.1 (ha.trans_le s.2.1)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := T))
    (c := fun s : Icc a T => Ioo (s.1 - ws s) (s.1 + ws s)) (fun _ => isOpen_Ioo)
    (fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩,
      show s - ws ⟨s, hs⟩ < s by linarith [(hws ⟨s, hs⟩).1],
      show s < s + ws ⟨s, hs⟩ by linarith [(hws ⟨s, hs⟩).1]⟩)
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set (ℝ × ℝ), Z = {q | a ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T ∧ q.1 - q.2 < δ} := ⟨_, rfl⟩
  have hmemZ : ∀ q : ℝ × ℝ, q ∈ Z ↔ a ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T ∧ q.1 - q.2 < δ := fun q => by
    rw [hZdef]
    exact Iff.rfl
  have hZconv : Convex ℝ Z := by
    intro p hp q hq c1 c2 hc1 hc2 hsum
    rw [hmemZ] at hp hq ⊢
    have e : ∀ c : ℝ, c1 * c + c2 * c = c := fun c => by rw [← add_mul, hsum, one_mul]
    have h0 := convex_Ioo (0 : ℝ) δ (show p.1 - p.2 ∈ Ioo (0 : ℝ) δ from ⟨sub_pos.2 hp.2.1, hp.2.2.2⟩)
      (show q.1 - q.2 ∈ Ioo (0 : ℝ) δ from ⟨sub_pos.2 hq.2.1, hq.2.2.2⟩) hc1 hc2 hsum
    simp only [smul_eq_mul, mem_Ioo, mul_sub] at h0
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [e a, mul_le_mul_of_nonneg_left hp.1 hc1, mul_le_mul_of_nonneg_left hq.1 hc2]
    · linarith [h0.1]
    · linarith [e T, mul_le_mul_of_nonneg_left hp.2.2.1 hc1, mul_le_mul_of_nonneg_left hq.2.2.1 hc2]
    · linarith [h0.2]
  have hwindow : ∀ q ∈ Z, ∃ s : Icc a T, (q.1 ∈ Ioo (s.1 - ws s) (s.1 + ws s)) ∧
      q.2 ∈ Ioo (s.1 - ws s) (s.1 + ws s) := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := (hmemZ q).1 hq
    obtain ⟨s, hs⟩ := hleb q.2 ⟨h1, h2.le.trans h3⟩
    refine ⟨s, hs ?_, hs (Metric.mem_ball_self hδ)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 h2)]
    exact h4
  have hZsub : Z ⊆ {q | q ∈ Q ∧ x q.1 - x q.2 ≠ 0} := by
    intro q hq
    obtain ⟨h1, h2, h3, _⟩ := (hmemZ q).1 hq
    obtain ⟨s, w1, w2⟩ := hwindow q hq
    refine ⟨(hmemQ q).2 ⟨h1, h2.le, h3⟩, fun h0 => ?_⟩
    have := (hws s).2.2.1 (Ioo_subset_Icc_self w1) (Ioo_subset_Icc_self w2) (sub_eq_zero.1 h0)
    exact h2.ne' this
  have hZarg : ∀ q ∈ Z, ArgOf (S q.2 q.1) (x q.1 - x q.2) := by
    intro q hq
    obtain ⟨_, h2, _, _⟩ := (hmemZ q).1 hq
    obtain ⟨s, w1, w2⟩ := hwindow q hq
    exact (hws s).2.2.2.2 q.2 q.1 w2.1.le h2 w1.2.le
  have hdc : ContinuousOn (fun q : ℝ × ℝ => F q - S q.2 q.1) Z := by
    refine (hF.mono hZsub).sub fun q hq => ?_
    obtain ⟨s, w1, w2⟩ := hwindow q hq
    have h1 : ContinuousOn (fun q : ℝ × ℝ => S q.2 q.1)
        {q | s.1 - ws s ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ s.1 + ws s} :=
      (hws s).2.2.2.1.comp (continuous_snd.prodMk continuous_fst).continuousOn fun z hz => hz
    refine (h1 q ⟨w2.1.le, ((hmemZ q).1 hq).2.1, w1.2.le⟩).mono_of_mem_nhdsWithin ?_
    have n1 : ∀ᶠ z : ℝ × ℝ in 𝓝 q, z.2 ∈ Ioo (s.1 - ws s) (s.1 + ws s) :=
      continuous_snd.continuousAt.eventually (Ioo_mem_nhds w2.1 w2.2)
    have n2 : ∀ᶠ z : ℝ × ℝ in 𝓝 q, z.1 ∈ Ioo (s.1 - ws s) (s.1 + ws s) :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds w1.1 w1.2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds n1, mem_nhdsWithin_of_mem_nhds n2]
      with z hz h2 h3
    exact ⟨h2.1.le, ((hmemZ z).1 hz).2.1, h3.2.le⟩
  have hdk : ∀ q ∈ Z, ∃ k : ℤ, F q - S q.2 q.1 = k * fullTurn := fun q hq =>
    self_argOf_turns (hFa q (hZsub hq).1 (hZsub hq).2) (hZarg q hq)
  have hbase : (min T (a + δ / 2), a) ∈ Z := by
    have m1 := min_le_left T (a + δ / 2)
    have m2 := min_le_right T (a + δ / 2)
    have c1 : a < min T (a + δ / 2) := lt_min haT (by linarith)
    exact (hmemZ _).2 ⟨le_rfl, c1, m1, show min T (a + δ / 2) - a < δ by linarith⟩
  obtain ⟨k, hk⟩ := hdk _ hbase
  have hAsub : ∀ q : ℝ × ℝ, a ≤ q.2 → q.2 < q.1 → q.1 ≤ T → x q.1 ≠ x q.2 → q ∈ {q | q ∈ Q ∧ x q.1 - x q.2 ≠ 0} :=
    fun q h1 h2 h3 h4 => ⟨(hmemQ q).2 ⟨h1, h2.le, h3⟩, sub_ne_zero.2 h4⟩
  refine ⟨fun u v => F (u, v) - (k : ℝ) * fullTurn, ⟨?_, ?_⟩, δ, hδ, fun u v h1 h2 h3 h4 => ?_⟩
  · exact (hF.mono fun q hq => hAsub q hq.1.1 hq.1.2.1 hq.1.2.2 hq.2).sub continuousOn_const
  · intro s t hst hne
    obtain ⟨h1, h2, h3⟩ := hst
    have h5 := hAsub (s, t) h1 h2 h3 hne
    have h6 := self_argOf_add (hFa _ h5.1 h5.2) (-k)
    rwa [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h6
  · have hmem : (u, v) ∈ Z := (hmemZ _).2 ⟨h1, h2, h3, h4⟩
    have h5 := self_const hZconv.isPreconnected hdc (c := fullTurn) self_turn_pos hdk hmem hbase
    have h6 : F (u, v) - S v u = (k : ℝ) * fullTurn := h5.trans hk
    show F (u, v) - (k : ℝ) * fullTurn = S v u
    linear_combination h6

/-- A continuous branch of the argument of a vector which stays off one half of the real axis. -/
private theorem self_branch {z : ℝ → ℂ} {I : Set ℝ} (hz : ContinuousOn z I) (d : Bool)
    (hd : ∀ v ∈ I, (if d then z v else -z v) ∈ Complex.slitPlane) :
    ContinuousOn (fun v => if d then (z v).arg else π + (-z v).arg) I := by
  intro v hv
  have h1 := hd v hv
  cases d
  · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
    exact continuousWithinAt_const.add (ContinuousAt.comp_continuousWithinAt (g := Complex.arg)
      (f := fun v => -z v) (Complex.continuousAt_arg h1) (hz v hv).neg)
  · simp only [ite_true] at h1 ⊢
    exact (Complex.continuousAt_arg h1).comp_continuousWithinAt (hz v hv)

private theorem self_branch_nrm {z : ℂ} (d : Bool) (h : if d then 0 < z.re else z.re < 0) :
    (if d then z.arg else π + (-z).arg) = nrm z := by
  unfold nrm
  cases d
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    rw [ite_eq_right (not_lt.2 h.le)]
  · simp only [ite_true] at h ⊢
    rw [ite_eq_left h]

/-- The last row of a lift of the secants has the normalised arguments, up to whole turns. -/
theorem self_far {a T : ℝ} {d : Bool} (hT : Far x a T d) (hx : Continuous x) {A : ℝ → ℝ → ℝ}
    (hA : LiftOn {p | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} x x A) :
    ∃ q : ℤ, ∀ v ∈ Ico a T, A T v = nrm (x T - x v) + fullTurn * q := by
  have hsign : ∀ v ∈ Ico a T, if d then 0 < (x T - x v).re else (x T - x v).re < 0 := by
    intro v hv
    have h1 := hT.2 v hv
    cases d
    · simp only [Bool.false_eq_true, ite_false, Complex.sub_re] at h1 ⊢
      linarith
    · simp only [ite_true, Complex.sub_re] at h1 ⊢
      linarith
  have hre : ∀ v ∈ Ico a T, (x T - x v).re ≠ 0 := by
    intro v hv
    have h1 := hsign v hv
    cases d
    · simp only [Bool.false_eq_true, ite_false] at h1
      exact h1.ne
    · simp only [ite_true] at h1
      exact h1.ne'
  have hne : ∀ v ∈ Ico a T, x T ≠ x v := by
    intro v hv e
    exact hre v hv (by rw [e, sub_self, Complex.zero_re])
  have hmem : ∀ v ∈ Ico a T, (T, v) ∈ {p : ℝ × ℝ | p ∈ {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} ∧
      x p.1 ≠ x p.2} := fun v hv => ⟨⟨hv.1, hv.2, le_rfl⟩, hne v hv⟩
  have hc1 : ContinuousOn (fun v => A T v) (Ico a T) :=
    hA.1.comp (continuous_const.prodMk continuous_id).continuousOn hmem
  have hc2 : ContinuousOn (fun v => nrm (x T - x v)) (Ico a T) := by
    refine (self_branch (z := fun v => x T - x v) (continuousOn_const.sub hx.continuousOn) d fun v hv => ?_).congr
      fun v hv => (self_branch_nrm d (hsign v hv)).symm
    have h1 := hsign v hv
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    cases d
    · simp only [Bool.false_eq_true, ite_false, Complex.neg_re] at h1 ⊢
      linarith
    · simpa only [ite_true] using h1
  have hdk : ∀ v ∈ Ico a T, ∃ k : ℤ, A T v - nrm (x T - x v) = k * fullTurn := fun v hv =>
    self_argOf_turns (hA.2 T v ⟨hv.1, hv.2, le_rfl⟩ (hne v hv)) (self_argOf_nrm (hre v hv))
  have haI : a ∈ Ico a T := left_mem_Ico.2 hT.1
  obtain ⟨q, hq⟩ := hdk a haI
  refine ⟨q, fun v hv => ?_⟩
  have h1 := self_const isPreconnected_Ico (hc1.sub hc2) (c := fullTurn) self_turn_pos hdk hv haI
  have h2 : A T v - nrm (x T - x v) = (q : ℝ) * fullTurn := h1.trans hq
  linear_combination h2

/-! ## A line against one of its lifts -/

private theorem self_arg_turn {m : ℤ} (h0 : m ≠ 0) :
    (((fullTurn * m : ℝ) : ℂ) * Complex.I).arg = (m.sign : ℝ) * (π / 2) ∧
      (-(((fullTurn * m : ℝ) : ℂ) * Complex.I)).arg = -((m.sign : ℝ) * (π / 2)) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have hr : 0 < fullTurn * -(m : ℝ) := mul_pos self_turn_pos (neg_pos.2 (Int.cast_lt_zero.2 h))
    have e1 : ((fullTurn * m : ℝ) : ℂ) * Complex.I = ((fullTurn * -(m : ℝ) : ℝ) : ℂ) * -Complex.I := by
      push_cast
      ring
    have e2 : -(((fullTurn * m : ℝ) : ℂ) * Complex.I) = ((fullTurn * -(m : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e2, e1, Complex.arg_real_mul _ hr, Complex.arg_real_mul _ hr, Complex.arg_neg_I, Complex.arg_I,
      Int.sign_eq_neg_one_of_neg h]
    push_cast
    constructor <;> ring
  · have hr : 0 < fullTurn * (m : ℝ) := mul_pos self_turn_pos (Int.cast_pos.2 h)
    have e2 : -(((fullTurn * m : ℝ) : ℂ) * Complex.I) = ((fullTurn * m : ℝ) : ℂ) * -Complex.I := by
      ring
    rw [e2, Complex.arg_real_mul _ hr, Complex.arg_real_mul _ hr, Complex.arg_neg_I, Complex.arg_I,
      Int.sign_eq_one_of_pos h]
    push_cast
    constructor <;> ring

/-- A lift of the argument on an edge of the square of times, from its value at the far end. -/
private theorem self_row {z : ℝ → ℂ} {G : ℝ → ℝ} {a T : ℝ} (haT : a < T) (hz : ContinuousOn z (Icc a T))
    (hG : ContinuousOn G (Icc a T)) (harg : ∀ v ∈ Icc a T, z v ≠ 0 → ArgOf (G v) (z v)) (b : Bool)
    (hb : ∀ v ∈ Ico a T, if b then 0 < (z v).re else (z v).re < 0) (hT : (z T).im ≠ 0) :
    ∀ v ∈ Ico a T, G v = nrm (z v) + (G T - if b then (z T).arg else π + (-z T).arg) := by
  have hslit : ∀ v ∈ Icc a T, (if b then z v else -z v) ∈ Complex.slitPlane := by
    intro v hv
    rcases hv.2.lt_or_eq with h | h
    · have h1 := hb v ⟨hv.1, h⟩
      cases b
      · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
        refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
        rw [Complex.neg_re]
        linarith
      · simp only [ite_true] at h1 ⊢
        exact Complex.mem_slitPlane_iff.2 (Or.inl h1)
    · rw [h]
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
        rw [Complex.neg_im]
        exact neg_ne_zero.2 hT
      · simp only [ite_true]
        exact Complex.mem_slitPlane_iff.2 (Or.inr hT)
  have hdk : ∀ v ∈ Icc a T, ∃ k : ℤ, G v - (if b then (z v).arg else π + (-z v).arg) = k * fullTurn := by
    intro v hv
    have h1 := Complex.slitPlane_ne_zero (hslit v hv)
    cases b
    · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
      have h2 := self_argOf_neg (self_argOf_arg h1)
      rw [neg_neg, add_comm] at h2
      exact self_argOf_turns (harg v hv (neg_ne_zero.1 h1)) h2
    · simp only [ite_true] at h1 ⊢
      exact self_argOf_turns (harg v hv h1) (self_argOf_arg h1)
  intro v hv
  have h1 := self_const isPreconnected_Icc (hG.sub (self_branch hz b hslit)) (c := fullTurn) self_turn_pos hdk
    (Ico_subset_Icc_self hv) (right_mem_Icc.2 haT.le)
  have h2 : G v - (if b then (z v).arg else π + (-z v).arg) =
      G T - (if b then (z T).arg else π + (-z T).arg) := h1
  rw [← self_branch_nrm b (hb v hv)]
  linear_combination h2

/-- The lift of `up m x - x` over a square of times, with its values on the diagonal and on the far edges. -/
theorem deck_lift (hP : 0 < P) (h : Line P β x S) {m : ℤ} (hm : Adm β m) (h0 : m ≠ 0) {a T : ℝ} (ha : 0 < a) {d : Bool}
    (hT : Far x a T d) :
    ∃ F : ℝ → ℝ → ℝ, LiftOn (Icc a T ×ˢ Icc a T) (up m x) x F ∧ (∀ u ∈ Icc a T, F u u = (m.sign : ℝ) * (π / 2)) ∧
      (∀ v ∈ Ico a T, F T v = nrm (up m x T - x v) + if d then 0 else ((m.sign : ℝ) - 1) * π) ∧
      ∀ u ∈ Ico a T, F u T = nrm (up m x u - x T) + if d then ((m.sign : ℝ) - 1) * π else 0 := by
  have haT : a < T := hT.1
  have hTm : T ∈ Icc a T := right_mem_Icc.2 haT.le
  have hc : Continuous (up m x) := self_up_cont h m
  have hw : Continuous fun p : ℝ × ℝ => up m x p.1 - x p.2 :=
    (hc.comp continuous_fst).sub (h.cont.comp continuous_snd)
  have hlocal : ∀ p ∈ Icc a T ×ˢ Icc a T, SelfLocal (Icc a T ×ˢ Icc a T) (fun p => up m x p.1 - x p.2) p := by
    rintro ⟨u, v⟩ hp
    by_cases hz : up m x u - x v = 0
    swap
    · exact self_regular ((convex_Icc _ _).prod (convex_Icc _ _)) hw.continuousOn hp hz
    obtain ⟨⟨hau, huT⟩, ⟨hav, hvT⟩⟩ := hp
    simp only at hau huT hav hvT
    obtain ⟨e, D, hTo, _⟩ := self_touch hP h hm (ha.trans_le hau) (ha.trans_le hav) (Or.inl h0) (sub_eq_zero.1 hz)
    refine self_contact (a := up m x) (b := x) hTo.tch (R := 1) one_pos fun r hr _ => ?_
    have c1 : u ≤ min (u + r) T := le_min (by linarith) huT
    have c2 : max (u - r) a ≤ u := max_le (by linarith) hau
    have c3 : v ≤ min (v + r) T := le_min (by linarith) hvT
    have c4 : max (v - r) a ≤ v := max_le (by linarith) hav
    have s1 : max (u - r) a < min (u + r) T :=
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) haT)
    have s2 : max (v - r) a < min (v + r) T :=
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) haT)
    refine ⟨max (u - r) a, min (u + r) T, max (v - r) a, min (v + r) T, le_max_left _ _, c2, c1, min_le_left _ _, s1,
      le_max_left _ _, c4, c3, min_le_left _ _, s2, ?_⟩
    ext q
    simp only [selfSquare, mem_inter_iff, mem_prod, mem_Icc, le_min_iff, max_le_iff]
    constructor
    · rintro ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7, g8⟩
      exact ⟨⟨⟨g5, g1⟩, g6, g2⟩, ⟨g7, g3⟩, g8, g4⟩
    · rintro ⟨⟨⟨g5, g1⟩, g6, g2⟩, ⟨g7, g3⟩, g8, g4⟩
      exact ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨g5, g6⟩, g7, g8⟩
  obtain ⟨F, hF, hFa⟩ := self_patch ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
    hw.continuousOn hlocal
  have hturn : ∀ u, up m x u - x u = ((fullTurn * m : ℝ) : ℂ) * Complex.I := fun u => self_deck_sub m (x u)
  have him : ∀ u, (up m x u - x u).im ≠ 0 := by
    intro u
    have h1 : (up m x u - x u).im = fullTurn * m := by
      rw [hturn, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [h1]
    exact mul_ne_zero self_turn_pos.ne' (Int.cast_ne_zero.2 h0)
  have hne : ∀ u, up m x u - x u ≠ 0 := fun u e => him u (by rw [e, Complex.zero_im])
  have hdiag : ∀ u ∈ Icc a T, (u, u) ∈ {q | q ∈ Icc a T ×ˢ Icc a T ∧ up m x q.1 - x q.2 ≠ 0} :=
    fun u hu => ⟨⟨hu, hu⟩, hne u⟩
  have harg : ∀ u, ArgOf ((m.sign : ℝ) * (π / 2)) (up m x u - x u) := by
    intro u
    have h1 := self_argOf_arg (hne u)
    have h2 : (up m x u - x u).arg = (m.sign : ℝ) * (π / 2) := by
      rw [hturn]
      exact (self_arg_turn h0).1
    rwa [h2] at h1
  have hdk : ∀ u ∈ Icc a T, ∃ k : ℤ, F (u, u) - (m.sign : ℝ) * (π / 2) = k * fullTurn := fun u hu =>
    self_argOf_turns (hFa (u, u) ⟨hu, hu⟩ (hne u)) (harg u)
  have hdc : ContinuousOn (fun u => F (u, u) - (m.sign : ℝ) * (π / 2)) (Icc a T) :=
    (hF.comp (continuous_id.prodMk continuous_id).continuousOn hdiag).sub continuousOn_const
  have haI : a ∈ Icc a T := left_mem_Icc.2 haT.le
  obtain ⟨k, hk⟩ := hdk a haI
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ, G = fun u v => F (u, v) - (k : ℝ) * fullTurn := ⟨_, rfl⟩
  have hGc : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) {q | q ∈ Icc a T ×ˢ Icc a T ∧ up m x q.1 - x q.2 ≠ 0} := by
    rw [hG]
    exact hF.sub continuousOn_const
  have hGa : ∀ u v, u ∈ Icc a T → v ∈ Icc a T → up m x u - x v ≠ 0 → ArgOf (G u v) (up m x u - x v) := by
    intro u v hu hv h1
    have h2 := self_argOf_add (hFa (u, v) ⟨hu, hv⟩ h1) (-k)
    rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h2
    rw [hG]
    exact h2
  have hGd : ∀ u ∈ Icc a T, G u u = (m.sign : ℝ) * (π / 2) := by
    intro u hu
    have h1 := self_const isPreconnected_Icc hdc (c := fullTurn) self_turn_pos hdk hu haI
    have h2 : F (u, u) - (m.sign : ℝ) * (π / 2) = (k : ℝ) * fullTurn := h1.trans hk
    rw [hG]
    show F (u, u) - (k : ℝ) * fullTurn = (m.sign : ℝ) * (π / 2)
    linear_combination h2
  have hz1 : ContinuousOn (fun v => up m x T - x v) (Icc a T) := continuousOn_const.sub h.cont.continuousOn
  have hz2 : ContinuousOn (fun u => up m x u - x T) (Icc a T) := hc.continuousOn.sub continuousOn_const
  refine ⟨G, ⟨?_, ?_⟩, hGd, ?_, ?_⟩
  · refine hGc.mono fun q hq => ?_
    exact ⟨hq.1, sub_ne_zero.2 hq.2⟩
  · intro s t hst h1
    exact hGa s t hst.1 hst.2 (sub_ne_zero.2 h1)
  · have hb : ∀ v ∈ Ico a T, if d then 0 < (up m x T - x v).re else (up m x T - x v).re < 0 := by
      intro v hv
      have h1 := hT.2 v hv
      have e : (up m x T - x v).re = (x T).re - (x v).re := by
        rw [Complex.sub_re]
        simp only [up, self_deck_re]
      rw [e]
      cases d
      · simp only [Bool.false_eq_true, ite_false] at h1 ⊢
        linarith
      · simp only [ite_true] at h1 ⊢
        linarith
    have h1 := self_row (z := fun v => up m x T - x v) (G := fun v => G T v) haT hz1
      (hGc.comp (continuous_const.prodMk continuous_id).continuousOn (s := Icc a T) (by
        intro v hv
        refine ⟨⟨hTm, hv⟩, ?_⟩
        rcases hv.2.lt_or_eq with g | g
        · have g1 := hb v ⟨hv.1, g⟩
          intro e
          have g2 : (up m x T - x v).re = 0 := by
            have e' : up m x T - x v = 0 := e
            rw [e', Complex.zero_re]
          cases d
          · simp only [Bool.false_eq_true, ite_false] at g1
            exact g1.ne g2
          · simp only [ite_true] at g1
            exact g1.ne' g2
        · show up m x T - x v ≠ 0
          rw [g]
          exact hne T))
      (fun v hv g => hGa T v hTm hv g) d hb (him T)
    intro v hv
    have h2 : G T v = nrm (up m x T - x v) +
        (G T T - if d then (up m x T - x T).arg else π + (-(up m x T - x T)).arg) := h1 v hv
    rw [h2, hGd T hTm, hturn, (self_arg_turn h0).1, (self_arg_turn h0).2]
    cases d
    · simp only [Bool.false_eq_true, ite_false]
      ring
    · simp only [ite_true]
      ring
  · have hb : ∀ u ∈ Ico a T, if !d then 0 < (up m x u - x T).re else (up m x u - x T).re < 0 := by
      intro u hu
      have h1 := hT.2 u hu
      have e : (up m x u - x T).re = (x u).re - (x T).re := by
        rw [Complex.sub_re]
        simp only [up, self_deck_re]
      rw [e]
      cases d
      · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true] at h1 ⊢
        linarith
      · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false] at h1 ⊢
        linarith
    have h1 := self_row (z := fun u => up m x u - x T) (G := fun u => G u T) haT hz2
      (hGc.comp (continuous_id.prodMk continuous_const).continuousOn (s := Icc a T) (by
        intro u hu
        refine ⟨⟨hu, hTm⟩, ?_⟩
        rcases hu.2.lt_or_eq with g | g
        · have g1 := hb u ⟨hu.1, g⟩
          intro e
          have g2 : (up m x u - x T).re = 0 := by
            have e' : up m x u - x T = 0 := e
            rw [e', Complex.zero_re]
          cases d
          · simp only [Bool.not_false, ite_true] at g1
            exact g1.ne' g2
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at g1
            exact g1.ne g2
        · show up m x u - x T ≠ 0
          rw [g]
          exact hne T))
      (fun u hu g => hGa u T hu hTm g) (!d) hb (him T)
    intro u hu
    have h2 : G u T = nrm (up m x u - x T) +
        (G T T - if !d then (up m x T - x T).arg else π + (-(up m x T - x T)).arg) := h1 u hu
    rw [h2, hGd T hTm, hturn, (self_arg_turn h0).1, (self_arg_turn h0).2]
    cases d
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      ring

/-! ## The size of the gap -/

private theorem self_side_sign (e : Side) : e.sign = -1 ∨ e.sign = 1 := by
  cases e
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem self_int_gap (hP : 0 < P) (e : Side) (D : ℤ) (h : 0 < e.sign * (P * D)) : P ≤ e.sign * (P * D) := by
  rcases self_side_sign e with he | he <;> rw [he] at h ⊢
  · have h1 : D < 0 := by
      by_contra hc
      have : (0 : ℝ) ≤ D := by exact_mod_cast not_lt.1 hc
      nlinarith
    have h2 : (D : ℝ) ≤ -1 := by exact_mod_cast (show D ≤ -1 by omega)
    nlinarith
  · have h1 : 0 < D := by
      by_contra hc
      have : (D : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
      nlinarith
    have h2 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    nlinarith

private theorem self_far_ex (hx : Continuous x) (hesc : Tendsto (fun s => |(x s).re|) atTop atTop) {s1 s2 : ℝ}
    (h12 : s1 ≤ s2) : ∃ (T : ℝ) (d : Bool), s2 < T ∧ Far x s1 T d := by
  have hc : Continuous fun r => |(x r).re| := (Complex.continuous_re.comp hx).abs
  obtain ⟨ρ0, hρ0⟩ := (isCompact_Icc (a := s1) (b := s2)).exists_bound_of_continuousOn
    (Complex.continuous_re.comp hx).continuousOn
  have hb : ∀ r ∈ Icc s1 s2, |(x r).re| < ρ0 + 1 := by
    intro r hr
    have h1 := hρ0 r hr
    simp only [Function.comp_apply, Real.norm_eq_abs] at h1
    linarith
  obtain ⟨T', h1, h2⟩ := ((hesc.eventually_gt_atTop (ρ0 + 1)).and (eventually_gt_atTop s2)).exists
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = Icc s2 T' ∩ {r | ρ0 + 1 ≤ |(x r).re|} := ⟨_, rfl⟩
  have hZc : IsClosed Z := hZ ▸ isClosed_Icc.inter (isClosed_le continuous_const hc)
  have hZne : Z.Nonempty := ⟨T', by
    rw [hZ]
    exact ⟨⟨h2.le, le_rfl⟩, h1.le⟩⟩
  have hZb : BddBelow Z := ⟨s2, fun r hr => by
    rw [hZ] at hr
    exact hr.1.1⟩
  obtain ⟨T, hT⟩ : ∃ T, T = sInf Z := ⟨_, rfl⟩
  have hTZ : T ∈ Z := hT ▸ hZc.csInf_mem hZne hZb
  have hTZ' : T ∈ Icc s2 T' ∩ {r | ρ0 + 1 ≤ |(x r).re|} := hZ ▸ hTZ
  have hs2T : s2 < T := by
    refine hTZ'.1.1.lt_of_ne fun e => ?_
    have h3 : ρ0 + 1 ≤ |(x T).re| := hTZ'.2
    rw [← e] at h3
    exact absurd (hb s2 ⟨h12, le_rfl⟩) (not_lt.2 h3)
  have hbefore : ∀ r ∈ Ico s1 T, |(x r).re| < ρ0 + 1 := by
    intro r hr
    rcases le_or_gt r s2 with h | h
    · exact hb r ⟨hr.1, h⟩
    · by_contra hc'
      have h3 : r ∈ Z := by
        rw [hZ]
        exact ⟨⟨h.le, hr.2.le.trans hTZ'.1.2⟩, not_lt.1 hc'⟩
      have h4 := csInf_le hZb h3
      rw [← hT] at h4
      exact absurd h4 (not_le.2 hr.2)
  have hTbig : ρ0 + 1 ≤ |(x T).re| := hTZ'.2
  have hs1T : s1 < T := h12.trans_lt hs2T
  rcases lt_or_ge 0 (x T).re with hp | hp
  · rw [abs_of_pos hp] at hTbig
    refine ⟨T, true, hs2T, hs1T, fun r hr => ?_⟩
    simp only [ite_true]
    exact ((le_abs_self _).trans_lt (hbefore r hr)).trans_le hTbig
  · rw [abs_of_nonpos hp] at hTbig
    refine ⟨T, false, hs2T, hs1T, fun r hr => ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    have h3 := (neg_le_abs (x r).re).trans_lt (hbefore r hr)
    linarith

private theorem self_val_mono {c : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {Tc σ u0 v : ℝ} {I J : Set ℝ} {ℓ : ℝ → ℝ} {p : ℂ}
    (h : Val c S Tc J ℓ σ p u0 v) {ρ : ℝ} (hρ : 0 < ρ) (hIJ : ∀ u ∈ I, |u - u0| < ρ → u ∈ J) :
    Val c S Tc I ℓ σ p u0 v := by
  rcases h with h | ⟨h0, w, k, hw, h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨h0, min w ρ, k, lt_min hw hρ, fun u hu a b => ?_, fun u hu a b => ?_, h3⟩
    · have m1 := min_le_left w ρ
      have m2 := min_le_right w ρ
      refine h1 u (hIJ u hu ?_) a (by linarith)
      rw [abs_of_pos (sub_pos.2 a)]
      linarith
    · have m1 := min_le_left w ρ
      have m2 := min_le_right w ρ
      refine h2 u (hIJ u hu ?_) (by linarith) b
      rw [abs_of_neg (sub_neg.2 b)]
      linarith

private theorem self_nrm_neg {z : ℂ} (hz : z.re ≠ 0) : nrm z - nrm (-z) = if 0 < z.re then -π else π := by
  unfold nrm
  rcases lt_or_gt_of_ne hz with h | h
  · have h' : 0 < (-z).re := by
      rw [Complex.neg_re]
      linarith
    rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le), ite_eq_left h']
    ring
  · have h' : ¬0 < (-z).re := by
      rw [Complex.neg_re]
      linarith
    rw [ite_eq_left h, ite_eq_left h, ite_eq_right h', neg_neg]
    ring

/-- Lemma S: every arrival between two different strands of one line has a gap of at least `P`. -/
theorem self_gap (hP : 0 < P) (h : Line P β x S) {m : ℤ} (hm : Adm β m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hne : m ≠ 0 ∨ s ≠ t) (hst : deck m (x s) = x t) {e : Side} {D : ℤ} (hA : Arr (up m x) x S S s t e D) :
    P ≤ e.sign * (m * (P + β) + P * D) := by
  have hm' : Adm β (m - 0) := by rwa [sub_zero]
  have hst' : up m x s = up 0 x t := by
    rw [up_zero]
    exact hst
  have hA' : Arr (up m x) (up 0 x) S S s t e D := by rwa [up_zero]
  have hne' : m ≠ 0 ∨ s ≠ t := hne
  have hpos := self_strand_pos hP h hm' hs ht hne' hst' hA'
  rw [sub_zero] at hpos
  by_cases h0 : m = 0
  · rw [h0, Int.cast_zero, zero_mul, zero_add] at hpos ⊢
    exact self_int_gap hP e D hpos
  have hβ : 0 ≤ β := hm.resolve_left h0
  have hadm : ∀ n : ℤ, Adm β n := fun _ => Or.inr hβ
  by_contra hcon
  have hlt := not_le.1 hcon
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, σ0 = min s t := ⟨_, rfl⟩
  have hσpos : 0 < σ0 := hσ0 ▸ lt_min hs ht
  have hσs : σ0 ≤ s := hσ0 ▸ min_le_left _ _
  have hσt : σ0 ≤ t := hσ0 ▸ min_le_right _ _
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 = x t := ⟨_, rfl⟩
  let V : Set ℝ := {r | r < P ∧ ∃ k l : ℤ, ∃ u v : ℝ, σ0 ≤ u ∧ σ0 ≤ v ∧ u ≠ v ∧ up k x u = q0 ∧ up l x v = q0 ∧
    ∃ (e : Side) (D : ℤ), Arr (up k x) (up l x) S S u v e D ∧ r = e.sign * (((k - l : ℤ) : ℝ) * (P + β) + P * D)}
  have hVne : V.Nonempty := by
    have hst1 : s ≠ t := by
      intro e1
      rw [← e1] at hst
      exact self_deck_ne h0 _ hst
    refine ⟨e.sign * (m * (P + β) + P * D), hlt, m, 0, s, t, hσs, hσt, hst1, ?_, ?_, e, D, hA', ?_⟩
    · rw [hq0]
      exact hst
    · rw [up_zero, hq0]
    · rw [sub_zero]
  have hVfin : V.Finite := by
    obtain ⟨R, hR⟩ := eventually_atTop.1 (h.esc.eventually_gt_atTop |q0.re|)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := σ0) (b := R)).exists_bound_of_continuousOn
      (Complex.continuous_im.comp h.cont).continuousOn
    obtain ⟨N, hN⟩ := exists_int_ge ((|q0.im| + M) / fullTurn)
    obtain ⟨M', hM'⟩ := exists_int_ge (1 + 2 * N * (P + β) / P)
    have htime : ∀ (k : ℤ) (u : ℝ), σ0 ≤ u → up k x u = q0 → -N ≤ k ∧ k ≤ N := by
      intro k u hu hku
      have hre : (x u).re = q0.re := by
        rw [← hku]
        simp only [up, self_deck_re]
      have huR : u ≤ R := by
        by_contra hc
        have h1 := hR u (not_le.1 hc).le
        rw [hre] at h1
        exact lt_irrefl _ h1
      have h2 := hM u ⟨hu, huR⟩
      simp only [Function.comp_apply, Real.norm_eq_abs] at h2
      have h3 : (fullTurn : ℝ) * k = q0.im - (x u).im := by
        have h4 := congrArg Complex.im (self_deck_sub k (x u))
        rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h4
        have h5 : deck k (x u) = q0 := hku
        rw [h5] at h4
        linarith
      have h6 : |(k : ℝ)| ≤ N := by
        refine le_trans ?_ hN
        rw [le_div_iff₀ self_turn_pos, ← abs_of_pos self_turn_pos, ← abs_mul, mul_comm, h3]
        exact (abs_sub _ _).trans (by linarith)
      obtain ⟨g1, g2⟩ := abs_le.1 h6
      exact ⟨by exact_mod_cast g1, by exact_mod_cast g2⟩
    refine (((Set.finite_singleton Side.right).insert Side.left).prod
      ((Set.finite_Icc (-(2 * N)) (2 * N)).prod (Set.finite_Icc (-M') M'))).image
      (fun z : Side × ℤ × ℤ => z.1.sign * ((z.2.1 : ℝ) * (P + β) + P * z.2.2)) |>.subset ?_
    rintro r ⟨hrP, k, l, u, v, hu, hv, huv, hku, hlv, e1, D1, hA1, hr⟩
    have hk := htime k u hu hku
    have hl := htime l v hv hlv
    have hn1 : -(2 * N) ≤ k - l := by omega
    have hn2 : k - l ≤ 2 * N := by omega
    have hr0 : 0 < r := by
      rw [hr]
      exact self_strand_pos hP h (hadm _) (hσpos.trans_le hu) (hσpos.trans_le hv) (Or.inr huv)
        (hku.trans hlv.symm) hA1
    have habs : |((k - l : ℤ) : ℝ) * (P + β) + P * D1| < P := by
      have h1 : |r| < P := by rwa [abs_of_pos hr0]
      rw [hr, abs_mul] at h1
      have h2 : |e1.sign| = 1 := by
        rcases self_side_sign e1 with g | g <;> rw [g] <;> simp
      rwa [h2, one_mul] at h1
    have hD : |(D1 : ℝ)| ≤ M' := by
      refine le_trans ?_ hM'
      have h1 : |((k - l : ℤ) : ℝ)| ≤ 2 * N := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hn1, by exact_mod_cast hn2⟩
      have h2 : |P * (D1 : ℝ)| ≤ P + 2 * N * (P + β) := by
        have h3 : P * (D1 : ℝ) =
            (((k - l : ℤ) : ℝ) * (P + β) + P * D1) - ((k - l : ℤ) : ℝ) * (P + β) := by ring
        rw [h3]
        refine (abs_sub _ _).trans (add_le_add habs.le ?_)
        rw [abs_mul, abs_of_pos (show 0 < P + β by linarith)]
        exact mul_le_mul_of_nonneg_right h1 (by linarith)
      rw [abs_mul, abs_of_pos hP] at h2
      have h4 : 1 + 2 * N * (P + β) / P = (P + 2 * N * (P + β)) / P := by
        rw [add_div, div_self hP.ne']
      rw [h4, le_div_iff₀ hP, mul_comm]
      exact h2
    obtain ⟨g1, g2⟩ := abs_le.1 hD
    have hD1 : -M' ≤ D1 := by exact_mod_cast g1
    have hD2 : D1 ≤ M' := by exact_mod_cast g2
    refine ⟨(e1, k - l, D1), ⟨?_, ⟨hn1, hn2⟩, hD1, hD2⟩, hr.symm⟩
    cases e1
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨V0, hV0, hmin⟩ := Set.exists_min_image V id hVfin hVne
  have hV0P : V0 < P := hV0.1
  -- the minimal value, with the earlier time first
  have hord : ∃ (k l : ℤ) (u v : ℝ) (e : Side) (D : ℤ), σ0 ≤ u ∧ u < v ∧ up k x u = q0 ∧ up l x v = q0 ∧
      Arr (up k x) (up l x) S S u v e D ∧ V0 = e.sign * (((k - l : ℤ) : ℝ) * (P + β) + P * D) := by
    obtain ⟨_, k, l, u, v, hu, hv, huv, hku, hlv, e1, D1, hA1, hr⟩ := hV0
    rcases lt_or_gt_of_ne huv with g | g
    · exact ⟨k, l, u, v, e1, D1, hu, g, hku, hlv, hA1, hr⟩
    · have hT1 := self_strand_touch hP h (hadm (k - l)) (hσpos.trans_le hu) (hσpos.trans_le hv) (Or.inr huv)
        (hku.trans hlv.symm) hA1
      refine ⟨l, k, v, u, e1.opp, -D1, hv, g, hlv, hku, hT1.symm.arr, ?_⟩
      rw [hr, opp_sign]
      push_cast
      ring
  obtain ⟨k, l, s1, s2, e0, D0, hσ1, h12, hk1, hl2, hA0, hV0e⟩ := hord
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤ, μ = l - k := ⟨_, rfl⟩
  have hs1 : 0 < s1 := hσpos.trans_le hσ1
  have hs2 : 0 < s2 := hs1.trans h12
  have hσ2 : σ0 ≤ s2 := hσ1.trans h12.le
  have hbase : ∀ (j : ℤ) (r : ℝ), up j x r = x s1 → up (j + k) x r = q0 := by
    intro j r hj
    rw [← up_up, ← hk1]
    show deck k (up j x r) = deck k (x s1)
    rw [hj]
  have hq : x s1 = up μ x s2 := by
    apply (self_deck_inj k).1
    show up k x s1 = deck k (up μ x s2)
    have e1 : deck k (up μ x s2) = up (μ + k) x s2 := by
      rw [← up_up]
      rfl
    rw [e1, hμ, sub_add_cancel, hk1, hl2]
  have hq' : deck μ (x s2) = x s1 := hq.symm
  have hA2 : Arr x (up μ x) S S s1 s2 e0 D0 := by
    have h1 := self_arr_up (-k) hA0
    rwa [up_up, up_up, add_neg_cancel, up_zero, ← sub_eq_add_neg, ← hμ] at h1
  have hV0μ : V0 = e0.sign * (-(μ : ℝ) * (P + β) + P * D0) := by
    rw [hV0e, hμ]
    push_cast
    ring
  have hV0pos : 0 < V0 := by
    rw [hV0e]
    exact self_strand_pos hP h (hadm _) hs1 hs2 (Or.inr h12.ne) (hk1.trans hl2.symm) hA0
  have hμ0 : μ ≠ 0 := by
    intro g
    rw [hV0μ, g, Int.cast_zero, neg_zero, zero_mul, zero_add] at hV0P hV0pos
    exact absurd hV0P (not_lt.2 (self_int_gap hP e0 D0 hV0pos))
  have hmin' : ∀ (j j' : ℤ) (r r' : ℝ), σ0 ≤ r → σ0 ≤ r' → r ≠ r' → up j x r = x s1 → up j' x r' = x s1 →
      ∀ (e : Side) (D : ℤ), Arr (up j x) (up j' x) S S r r' e D →
        V0 ≤ e.sign * (((j - j' : ℤ) : ℝ) * (P + β) + P * D) := by
    intro j j' r r' hr hr' hrr hj hj' e1 D1 hA1
    rcases lt_or_ge (e1.sign * (((j - j' : ℤ) : ℝ) * (P + β) + P * D1)) P with g | g
    swap
    · exact hV0P.le.trans g
    refine hmin (e1.sign * (((j - j' : ℤ) : ℝ) * (P + β) + P * D1)) ⟨g, j + k, j' + k, r, r', hr, hr', hrr, hbase j r hj, hbase j' r' hj', e1, D1, ?_, ?_⟩
    · have h1 := self_arr_up k hA1
      rwa [up_up, up_up] at h1
    · rw [add_sub_add_right_eq_sub]
  have hstrand : ∀ (j j' : ℤ) (r r' : ℝ), 0 < r → 0 < r' → r ≠ r' → up j x r = up j' x r' →
      ∃ (e : Side) (D : ℤ), Touch (up j x) (up j' x) S S r r' e D := by
    intro j j' r r' hr hr' hrr e1
    obtain ⟨ea, Da, g⟩ := self_strand_arr hP h (hadm (j - j')) hr hr' (Or.inr hrr) e1
    exact ⟨ea, Da, self_strand_touch hP h (hadm (j - j')) hr hr' (Or.inr hrr) e1 g⟩
  have h00 : up 0 x s1 = up μ x s2 := by
    rw [up_zero]
    exact hq
  have hA3 : Arr (up 0 x) (up μ x) S S s1 s2 e0 D0 := by rwa [up_zero]
  have hTab : Touch x (up μ x) S S s1 s2 e0 D0 := by
    have h1 := self_strand_touch hP h (hadm (0 - μ)) hs1 hs2 (Or.inr h12.ne) h00 hA3
    rwa [up_zero] at h1
  -- the two other times at the same point arrive from the same side
  have hside : ∀ (j : ℤ) (r : ℝ), σ0 ≤ r → up j x r = x s1 → r ≠ s1 → r ≠ s2 → ∀ (ea : Side) (Da : ℤ) (eb : Side) (Db : ℤ),
      Arr x (up j x) S S s1 r ea Da → Arr (up μ x) (up j x) S S s2 r eb Db → ea = eb := by
    intro j r hr hj hr1 hr2 ea Da eb Db ha1 hb1
    have hr0 : 0 < r := hσpos.trans_le hr
    have g1 : up 0 x s1 = up j x r := by
      rw [up_zero, hj]
    have g2 : up μ x s2 = up j x r := by rw [← hq, hj]
    have ha2 : Arr (up 0 x) (up j x) S S s1 r ea Da := by rwa [up_zero]
    have hTac : Touch x (up j x) S S s1 r ea Da := by
      have h1 := self_strand_touch hP h (hadm (0 - j)) hs1 hr0 (Or.inr hr1.symm) g1 ha2
      rwa [up_zero] at h1
    have hTbc : Touch (up μ x) (up j x) S S s2 r eb Db :=
      self_strand_touch hP h (hadm (μ - j)) hs2 hr0 (Or.inr hr2.symm) g2 hb1
    have h3 := (three (h.sec s1 hs1) (sec_up j (h.sec r hr0)) (sec_up μ (h.sec s2 hs2)) hTac.toMeet hTbc.toMeet.symm
      hTab.toMeet (Or.inl hTac)).1
    have p1 : 0 < ea.sign * (((0 - j : ℤ) : ℝ) * (P + β) + P * Da) :=
      self_strand_pos hP h (hadm _) hs1 hr0 (Or.inr hr1.symm) g1 ha2
    have p2 : 0 < eb.sign * (((μ - j : ℤ) : ℝ) * (P + β) + P * Db) :=
      self_strand_pos hP h (hadm _) hs2 hr0 (Or.inr hr2.symm) g2 hb1
    have m1 := hmin' 0 j s1 r hσ1 hr hr1.symm (by rw [up_zero]) hj ea Da ha2
    have hsum : -(μ : ℝ) * (P + β) + P * D0 =
        (((0 - j : ℤ) : ℝ) * (P + β) + P * Da) - (((μ - j : ℤ) : ℝ) * (P + β) + P * Db) := by
      rw [h3]
      push_cast
      ring
    rw [hV0μ, hsum] at hV0pos m1
    generalize (((0 - j : ℤ) : ℝ) * (P + β) + P * Da) = g1' at p1 m1 hV0pos
    generalize (((μ - j : ℤ) : ℝ) * (P + β) + P * Db) = g2' at p2 m1 hV0pos
    cases ea <;> cases eb <;> first
      | rfl
      | (exfalso
         rcases self_side_sign e0 with ge | ge <;> rw [ge] at hV0pos m1 <;> simp only [Side.sign] at p1 p2 m1 <;>
           linarith)
  obtain ⟨T, d, h2T, hFar⟩ := self_far_ex h.cont h.esc h12.le
  have h1T : s1 < T := h12.trans h2T
  obtain ⟨A0, hA0l, wA, hwA, hA0d⟩ := self_lift hP h hs1 h1T
  obtain ⟨qA, hqA⟩ := self_far hFar h.cont hA0l
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ → ℝ, A = fun u v => A0 u v - fullTurn * qA := ⟨_, rfl⟩
  have hAlift : LiftOn {p | s1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} x x A := by
    refine ⟨?_, fun a b hab hne1 => ?_⟩
    · rw [hAdef]
      exact hA0l.1.sub continuousOn_const
    · have h1 := self_argOf_add (hA0l.2 a b hab hne1) (-qA)
      rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg, mul_comm (qA : ℝ)] at h1
      rw [hAdef]
      exact h1
  have hAfar : ∀ v ∈ Ico s1 T, A T v = nrm (x T - x v) := by
    intro v hv
    rw [hAdef]
    show A0 T v - fullTurn * qA = nrm (x T - x v)
    rw [hqA v hv, add_sub_cancel_right]
  have hAd : ∀ u v, s1 ≤ v → v < u → u ≤ T → u - v < wA → A u v = S v u - fullTurn * qA := by
    intro u v a b c d'
    rw [hAdef]
    show A0 u v - fullTurn * qA = S v u - fullTurn * qA
    rw [hA0d u v a b c d']
  obtain ⟨F, hFl, _, hFrow, hFcol⟩ := deck_lift hP h (hadm μ) hμ0 hs1 hFar
  have hs1I : s1 ∈ Icc s1 T := left_mem_Icc.2 h1T.le
  have hs2I : s2 ∈ Icc s1 T := ⟨h12.le, h2T.le⟩
  have hxne : x s2 ≠ x s1 := fun g => self_deck_ne hμ0 (x s2) (hq'.trans g.symm)
  -- the row of `s1`
  have hex1 : ∀ u0, ∃ (eb : Side) (Db : ℤ), u0 ∈ Ioc s1 T → x u0 = x s1 → Touch (up μ x) x S S s2 u0 eb Db := by
    intro u0
    by_cases hu : u0 ∈ Ioc s1 T ∧ x u0 = x s1
    · have hu0 : 0 < u0 := hs1.trans hu.1.1
      have hne1 : s2 ≠ u0 := fun g => hxne (by rw [g]; exact hu.2)
      have g1 : up μ x s2 = up 0 x u0 := by rw [up_zero, hu.2, ← hq]
      obtain ⟨eb, Db, hTb⟩ := hstrand μ 0 s2 u0 hs2 hu0 hne1 g1
      rw [up_zero] at hTb
      exact ⟨eb, Db, fun _ _ => hTb⟩
    · exact ⟨Side.left, 0, fun a b => absurd ⟨a, b⟩ hu⟩
  choose eB DB hTB using hex1
  have hsub1 : Ioc s1 T ⊆ Icc s1 T := Ioc_subset_Icc_self
  have row1 : ∃ K : ℝ, ∀ u ∈ Ioc s1 T, ∀ v v',
      Val x S (fullTurn * DB u) (Ioc s1 T) (fun u => F s2 u) (-(eB u).sign) (x s1) u v →
      Val x S (fullTurn * DB u) (Ioc s1 T) (fun u => A u s1) (-(eB u).sign) (x s1) u v' → v - v' = K := by
    have hnt : (Ioc s1 T).Nontrivial :=
      ⟨T, ⟨h1T, le_rfl⟩, (s1 + T) / 2, ⟨by linarith, by linarith⟩, by
        intro g
        linarith⟩
    refine row_same Set.ordConnected_Ioc hnt h.cont.continuousOn ?_ ?_ ?_ ?_
    · refine hFl.1.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu => ?_
      refine ⟨⟨hs2I, hsub1 hu.1⟩, fun g => hu.2 ?_⟩
      have g' : up μ x s2 = x u := g
      rw [← g', ← hq]
    · refine hAlift.1.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ?_
      exact ⟨⟨le_rfl, hu.1.1, hu.1.2⟩, hu.2⟩
    · intro u hu hne1
      have g1 : up μ x s2 ≠ x u := fun g => hne1 (by rw [← g, ← hq])
      have a1 := hFl.2 s2 u ⟨hs2I, hsub1 hu⟩ g1
      rw [← hq] at a1
      have a2 := self_argOf_neg (hAlift.2 u s1 ⟨le_rfl, hu.1, hu.2⟩ hne1)
      rw [neg_sub] at a2
      obtain ⟨n, hn⟩ := self_argOf_turns a1 a2
      refine ⟨2 * n + 1, ?_⟩
      have hft : (fullTurn : ℝ) = 2 * π := rfl
      rw [hft] at hn
      push_cast
      linear_combination hn
    · intro u0 hu0 hx0
      have hu00 : 0 < u0 := hs1.trans hu0.1
      have hTb := hTB u0 hu0 hx0
      constructor
      · obtain ⟨v, _, hv⟩ := val_ex (a := up μ x) (b := x) (Sa := S) (Sb := S) (F := F) (s1 := s1) (s2 := T)
          (t1 := s1) (t2 := T) (s := s2) (t := u0) (Ta := 0) (Tb := fullTurn * DB u0) (σ := (eB u0).sign)
          h1T h1T hs2I (hsub1 hu0) (sec_up μ (h.sec s2 hs2)) (h.sec u0 hu00) hFl
          (fun _ => ⟨eB u0, DB u0, rfl, by ring, Or.inr hTb⟩)
        rw [show up μ x s2 = x s1 from hq.symm] at hv
        exact ⟨v, self_val_mono hv one_pos fun u hu _ => hsub1 hu⟩
      · have hu1 := hu0.1
        have hu2 := hu0.2
        have hne1 : u0 ≠ s1 := hu1.ne'
        have g1 : up 0 x u0 = up 0 x s1 := by rw [up_zero, hx0]
        obtain ⟨e2, D2, hT2⟩ := hstrand 0 0 u0 s1 hu00 hs1 hne1 g1
        rw [up_zero] at hT2
        have he : e2.opp = eB u0 := by
          have hne2 : u0 ≠ s2 := fun g => hxne (by rw [← g]; exact hx0)
          refine hside 0 u0 (hσ1.trans hu1.le) (by rw [up_zero, hx0]) hne1 hne2 e2.opp (-D2) (eB u0) (DB u0) ?_ ?_
          · rw [up_zero]
            exact hT2.symm.arr
          · rw [up_zero]
            exact hTb.arr
        have hσe : -(eB u0).sign = e2.sign := by
          rw [← he, opp_sign, neg_neg]
        obtain ⟨m1, hm1⟩ : ∃ m1, m1 = s1 + 2 * (u0 - s1) / 3 := ⟨_, rfl⟩
        obtain ⟨n1, hn1⟩ : ∃ n1, n1 = s1 + (u0 - s1) / 3 := ⟨_, rfl⟩
        have hsubA : Icc m1 T ×ˢ Icc s1 n1 ⊆ {p : ℝ × ℝ | s1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} := by
          rintro p ⟨⟨c1, c2⟩, c3, c4⟩
          exact ⟨c3, show p.2 < p.1 by linarith, c2⟩
        have hAr : LiftOn (Icc m1 T ×ˢ Icc s1 n1) x x A :=
          ⟨hAlift.1.mono fun p hp => ⟨hsubA hp.1, hp.2⟩, fun a b hab g => hAlift.2 a b (hsubA hab) g⟩
        obtain ⟨v, hv, _⟩ := val_ex (a := x) (b := x) (Sa := S) (Sb := S) (F := A) (s1 := m1) (s2 := T)
          (t1 := s1) (t2 := n1) (s := u0) (t := s1) (Ta := fullTurn * DB u0)
          (Tb := fullTurn * DB u0 + fullTurn * D2) (σ := e2.sign) (show m1 < T by linarith)
          (show s1 < n1 by linarith) ⟨by linarith, hu2⟩ ⟨le_rfl, by linarith⟩ (h.sec u0 hu00) (h.sec s1 hs1) hAr
          (fun _ => ⟨e2, D2, rfl, by ring, Or.inr hT2⟩)
        rw [hσe]
        refine ⟨v, self_val_mono hv (ρ := (u0 - s1) / 3) (by linarith) fun u hu hd => ⟨?_, hu.2⟩⟩
        have := (abs_lt.1 hd).1
        linarith
  -- the row of `s2`
  have hex2 : ∀ u0, ∃ (e1 : Side) (D1 : ℤ), u0 ∈ Ioc s2 T → x u0 = x s2 → Touch (up μ x) x S S u0 s1 e1 D1 := by
    intro u0
    by_cases hu : u0 ∈ Ioc s2 T ∧ x u0 = x s2
    · have hu0 : 0 < u0 := hs2.trans hu.1.1
      have hne1 : u0 ≠ s1 := (h12.trans hu.1.1).ne'
      have g1 : up μ x u0 = up 0 x s1 := by
        rw [up_zero]
        show deck μ (x u0) = x s1
        rw [hu.2, hq']
      obtain ⟨e1, D1, hT1⟩ := hstrand μ 0 u0 s1 hu0 hs1 hne1 g1
      rw [up_zero] at hT1
      exact ⟨e1, D1, fun _ _ => hT1⟩
    · exact ⟨Side.left, 0, fun a b => absurd ⟨a, b⟩ hu⟩
  choose eC DC hTC using hex2
  have hsub2 : Ioc s2 T ⊆ Icc s1 T := fun u hu => ⟨h12.le.trans hu.1.le, hu.2⟩
  have row2 : ∃ K : ℝ, ∀ u ∈ Ioc s2 T, ∀ v v',
      Val x S 0 (Ioc s2 T) (fun u => F u s1) (eC u).sign (x s2) u v →
      Val x S 0 (Ioc s2 T) (fun u => A u s2) (eC u).sign (x s2) u v' → v - v' = K := by
    have hnt : (Ioc s2 T).Nontrivial :=
      ⟨T, ⟨h2T, le_rfl⟩, (s2 + T) / 2, ⟨by linarith, by linarith⟩, by
        intro g
        linarith⟩
    have hdk : ∀ u, up μ x u - x s1 = x u - x s2 := by
      intro u
      rw [← hq']
      show deck μ (x u) - deck μ (x s2) = x u - x s2
      simp only [deck]
      ring
    have hiff : ∀ u, x u ≠ x s2 → up μ x u ≠ x s1 := by
      intro u g g'
      refine g (sub_eq_zero.1 ?_)
      rw [← hdk, g', sub_self]
    refine row_same Set.ordConnected_Ioc hnt h.cont.continuousOn ?_ ?_ ?_ ?_
    · refine hFl.1.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ?_
      exact ⟨⟨hsub2 hu.1, hs1I⟩, hiff u hu.2⟩
    · refine hAlift.1.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ?_
      exact ⟨⟨h12.le, hu.1.1, hu.1.2⟩, hu.2⟩
    · intro u hu hne1
      have a1 := hFl.2 u s1 ⟨hsub2 hu, hs1I⟩ (hiff u hne1)
      rw [hdk] at a1
      have a2 := hAlift.2 u s2 ⟨h12.le, hu.1, hu.2⟩ hne1
      obtain ⟨n, hn⟩ := self_argOf_turns a1 a2
      refine ⟨2 * n, ?_⟩
      have hft : (fullTurn : ℝ) = 2 * π := rfl
      rw [hft] at hn
      push_cast
      linear_combination hn
    · intro u0 hu0 hx0
      have hu00 : 0 < u0 := hs2.trans hu0.1
      have hTc := hTC u0 hu0 hx0
      constructor
      · obtain ⟨v, hv, _⟩ := val_ex (a := up μ x) (b := x) (Sa := S) (Sb := S) (F := F) (s1 := s1) (s2 := T)
          (t1 := s1) (t2 := T) (s := u0) (t := s1) (Ta := 0) (Tb := fullTurn * DC u0) (σ := (eC u0).sign)
          h1T h1T (hsub2 hu0) hs1I (sec_up μ (h.sec u0 hu00)) (h.sec s1 hs1) hFl
          (fun _ => ⟨eC u0, DC u0, rfl, by ring, Or.inr hTc⟩)
        rw [← hq'] at hv
        have hv' : Val x S 0 (Icc s1 T) (fun u => F u s1) (eC u0).sign (x s2) u0 v := by
          simpa only [Val, up, ne_eq, self_deck_inj] using hv
        exact ⟨v, self_val_mono hv' one_pos fun u hu _ => hsub2 hu⟩
      · have hu1 := hu0.1
        have hu2 := hu0.2
        have hne1 : u0 ≠ s2 := hu1.ne'
        have g1 : up 0 x u0 = up 0 x s2 := by rw [up_zero, hx0]
        obtain ⟨e2, D2, hT2⟩ := hstrand 0 0 u0 s2 hu00 hs2 hne1 g1
        rw [up_zero] at hT2
        have he : eC u0 = e2 := by
          have hne2 : u0 ≠ s1 := (h12.trans hu1).ne'
          have g2 : up μ x u0 = x s1 := by
            show deck μ (x u0) = x s1
            rw [hx0, hq']
          have h3 := hside μ u0 (hσ2.trans hu1.le) g2 hne2 hne1 (eC u0).opp (-DC u0) e2.opp (-D2) hTc.symm.arr
            (self_arr_up μ hT2.symm.arr)
          have h4 := congrArg Side.opp h3
          have h5 : ∀ e : Side, e.opp.opp = e := fun e => by cases e <;> rfl
          rwa [h5, h5] at h4
        obtain ⟨m1, hm1⟩ : ∃ m1, m1 = s2 + 2 * (u0 - s2) / 3 := ⟨_, rfl⟩
        obtain ⟨n1, hn1⟩ : ∃ n1, n1 = s2 + (u0 - s2) / 3 := ⟨_, rfl⟩
        have hsubA : Icc m1 T ×ˢ Icc s2 n1 ⊆ {p : ℝ × ℝ | s1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} := by
          rintro p ⟨⟨c1, c2⟩, c3, c4⟩
          exact ⟨h12.le.trans c3, show p.2 < p.1 by linarith, c2⟩
        have hAr : LiftOn (Icc m1 T ×ˢ Icc s2 n1) x x A :=
          ⟨hAlift.1.mono fun p hp => ⟨hsubA hp.1, hp.2⟩, fun a b hab g => hAlift.2 a b (hsubA hab) g⟩
        obtain ⟨v, hv, _⟩ := val_ex (a := x) (b := x) (Sa := S) (Sb := S) (F := A) (s1 := m1) (s2 := T)
          (t1 := s2) (t2 := n1) (s := u0) (t := s2) (Ta := 0) (Tb := fullTurn * D2) (σ := e2.sign)
          (show m1 < T by linarith) (show s2 < n1 by linarith) ⟨by linarith, hu2⟩ ⟨le_rfl, by linarith⟩
          (h.sec u0 hu00) (h.sec s2 hs2) hAr (fun _ => ⟨e2, D2, rfl, by ring, Or.inr hT2⟩)
        rw [he]
        refine ⟨v, self_val_mono hv (ρ := (u0 - s2) / 3) (by linarith) fun u hu hd => ⟨?_, hu.2⟩⟩
        have := (abs_lt.1 hd).1
        linarith
  obtain ⟨K1, hK1⟩ := row1
  obtain ⟨K2, hK2⟩ := row2
  -- the two rows near the meeting of `s1` and `s2`
  have hrel : K1 - K2 = fullTurn * D0 - e0.sign * π := by
    obtain ⟨wF, hwF, hG, F', hF'⟩ := hTab.tch
    obtain ⟨r, hr, r1, r2, r3, r4⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ wF ∧ r < wA ∧ r ≤ T - s2 ∧ r < s2 - s1 := by
      have a1 := min_le_left (min wF (wA / 2)) (min (T - s2) ((s2 - s1) / 2))
      have a2 := min_le_right (min wF (wA / 2)) (min (T - s2) ((s2 - s1) / 2))
      have a3 := min_le_left wF (wA / 2)
      have a4 := min_le_right wF (wA / 2)
      have a5 := min_le_left (T - s2) ((s2 - s1) / 2)
      have a6 := min_le_right (T - s2) ((s2 - s1) / 2)
      refine ⟨min (min wF (wA / 2)) (min (T - s2) ((s2 - s1) / 2)),
        lt_min (lt_min hwF (by linarith)) (lt_min (by linarith) (by linarith)), by linarith, by linarith,
        by linarith, by linarith⟩
    obtain ⟨N, hN⟩ : ∃ N : Set (ℝ × ℝ),
        N = {p | p ∈ Icc s1 (s1 + r) ×ˢ Icc s2 (s2 + r) ∧ x p.1 ≠ up μ x p.2} := ⟨_, rfl⟩
    have hNpre : IsPreconnected N := hN ▸ hG s1 (s1 + r) s2 (s2 + r) (by linarith) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (subset_univ _)
    have hNmem : ∀ p ∈ N, (p.2, p.1) ∈ Icc s1 T ×ˢ Icc s1 T ∧
        p ∈ Icc (s1 - wF) (s1 + wF) ×ˢ (Icc (s2 - wF) (s2 + wF) ∩ univ) ∧ up μ x p.2 ≠ x p.1 ∧ x p.1 ≠ up μ x p.2 := by
      intro p hp
      rw [hN] at hp
      obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, c5⟩ := hp
      exact ⟨⟨⟨show s1 ≤ p.2 by linarith, show p.2 ≤ T by linarith⟩, c1, show p.1 ≤ T by linarith⟩,
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, mem_univ _⟩, c5.symm, c5⟩
    have hgc : ContinuousOn (fun p : ℝ × ℝ => F p.2 p.1 - F' p.1 p.2 - π) N := by
      refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) continuousOn_const
      · refine hFl.1.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp => ?_
        exact ⟨(hNmem p hp).1, (hNmem p hp).2.2.1⟩
      · exact hF'.lift.1.mono fun p hp => ⟨(hNmem p hp).2.1, (hNmem p hp).2.2.2⟩
    have hgk : ∀ p ∈ N, ∃ n : ℤ, F p.2 p.1 - F' p.1 p.2 - π = n * fullTurn := by
      intro p hp
      have m := hNmem p hp
      have a1 := hFl.2 p.2 p.1 m.1 m.2.2.1
      have a2 := self_argOf_neg (hF'.lift.2 p.1 p.2 m.2.1 m.2.2.2)
      rw [neg_sub] at a2
      obtain ⟨n, hn⟩ := self_argOf_turns a1 a2
      exact ⟨n, by linear_combination hn⟩
    have hR := hF'.right (s1 + r) ⟨by linarith, by linarith⟩
    have hAf := hF'.after (s2 + r) ⟨by linarith, by linarith⟩ (mem_univ _)
    have p1 : (s1 + r, s2) ∈ N := by
      rw [hN]
      exact ⟨⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩, hR.1⟩
    have p2 : (s1, s2 + r) ∈ N := by
      rw [hN]
      exact ⟨⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩, hAf.1⟩
    have hg := self_const hNpre hgc (c := fullTurn) self_turn_pos hgk p1 p2
    have hg' : F s2 (s1 + r) - F' (s1 + r) s2 - π = F (s2 + r) s1 - F' s1 (s2 + r) - π := hg
    rw [hR.2, hAf.2] at hg'
    have u1 : s1 + r ∈ Ioc s1 T := ⟨by linarith, by linarith⟩
    have u2 : s2 + r ∈ Ioc s2 T := ⟨by linarith, by linarith⟩
    have n1 : x (s1 + r) ≠ x s1 := fun g => hR.1 (by rw [g, hq])
    have n2 : x (s2 + r) ≠ x s2 := fun g => hAf.1 (by
      show x s1 = deck μ (x (s2 + r))
      rw [g, hq'])
    have k1 := hK1 _ u1 _ _ (Or.inl ⟨n1, rfl⟩) (Or.inl ⟨n1, rfl⟩)
    have k2 := hK2 _ u2 _ _ (Or.inl ⟨n2, rfl⟩) (Or.inl ⟨n2, rfl⟩)
    have a1 : A (s1 + r) s1 = S s1 (s1 + r) - fullTurn * qA :=
      hAd _ _ le_rfl (by linarith) (by linarith) (by linarith)
    have a2 : A (s2 + r) s2 = S s2 (s2 + r) - fullTurn * qA :=
      hAd _ _ h12.le (by linarith) (by linarith) (by linarith)
    have k1' : F s2 (s1 + r) - A (s1 + r) s1 = K1 := k1
    have k2' : F (s2 + r) s1 - A (s2 + r) s2 = K2 := k2
    rw [a1] at k1'
    rw [a2] at k2'
    linear_combination -k1' + k2' + hg'
  -- the two rows at the far time
  have s1I : s1 ∈ Ico s1 T := left_mem_Ico.2 h1T
  have s2I : s2 ∈ Ico s1 T := ⟨h12.le, h2T⟩
  have hre : ∀ v ∈ Ico s1 T, (x T).re ≠ (x v).re := by
    intro v hv g
    have h1 := hFar.2 v hv
    rw [g] at h1
    cases d
    · simp only [Bool.false_eq_true, ite_false] at h1
      exact lt_irrefl _ h1
    · simp only [ite_true] at h1
      exact lt_irrefl _ h1
  have nT1 : x T ≠ x s1 := fun g => hre s1 s1I (by rw [g])
  have nT2 : x T ≠ x s2 := fun g => hre s2 s2I (by rw [g])
  have k1 := hK1 T ⟨h1T, le_rfl⟩ _ _ (Or.inl ⟨nT1, rfl⟩) (Or.inl ⟨nT1, rfl⟩)
  have k2 := hK2 T ⟨h2T, le_rfl⟩ _ _ (Or.inl ⟨nT2, rfl⟩) (Or.inl ⟨nT2, rfl⟩)
  have k1' : F s2 T - A T s1 = K1 := k1
  have k2' : F T s1 - A T s2 = K2 := k2
  rw [hFcol s2 s2I, hAfar s1 s1I] at k1'
  rw [hFrow s1 s1I, hAfar s2 s2I] at k2'
  have e1 : up μ x s2 - x T = -(x T - x s1) := by
    rw [← hq]
    ring
  have e2 : up μ x T - x s1 = x T - x s2 := by
    rw [← hq']
    show deck μ (x T) - deck μ (x s2) = x T - x s2
    simp only [deck]
    ring
  rw [e1] at k1'
  rw [e2] at k2'
  have hzre : (x T - x s1).re ≠ 0 := by
    rw [Complex.sub_re]
    exact sub_ne_zero.2 (hre s1 s1I)
  have hnn := self_nrm_neg hzre
  have hfin : 2 * (D0 : ℝ) - e0.sign = if d then (μ.sign : ℝ) else -(μ.sign : ℝ) := by
    have hft : (fullTurn : ℝ) = 2 * π := rfl
    rw [hft] at hrel
    have h1 := hFar.2 s1 s1I
    cases d
    · simp only [Bool.false_eq_true, ite_false] at h1 k1' k2' ⊢
      have g : ¬0 < (x T - x s1).re := by
        rw [Complex.sub_re]
        linarith
      rw [ite_eq_right g] at hnn
      have h2 : π * (2 * (D0 : ℝ) - e0.sign) = π * -(μ.sign : ℝ) := by
        linear_combination -hrel + -k1' + k2' - hnn
      exact mul_left_cancel₀ Real.pi_ne_zero h2
    · simp only [ite_true] at h1 k1' k2' ⊢
      have g : 0 < (x T - x s1).re := by
        rw [Complex.sub_re]
        linarith
      rw [ite_eq_left g] at hnn
      have h2 : π * (2 * (D0 : ℝ) - e0.sign) = π * (μ.sign : ℝ) := by
        linear_combination -hrel + -k1' + k2' - hnn
      exact mul_left_cancel₀ Real.pi_ne_zero h2
  have hμ' : ((μ.sign : ℝ) = 1 ∧ P + β ≤ (μ : ℝ) * (P + β)) ∨
      ((μ.sign : ℝ) = -1 ∧ (μ : ℝ) * (P + β) ≤ -(P + β)) := by
    have hPβ : 0 ≤ P + β := by linarith
    rcases lt_or_gt_of_ne hμ0 with g | g
    · have g' : (μ : ℝ) ≤ -1 := by exact_mod_cast (show μ ≤ -1 by omega)
      refine Or.inr ⟨by rw [Int.sign_eq_neg_one_of_neg g]; norm_num, ?_⟩
      have := mul_le_mul_of_nonneg_right g' hPβ
      rwa [neg_one_mul] at this
    · have g' : (1 : ℝ) ≤ μ := by exact_mod_cast (show 1 ≤ μ by omega)
      refine Or.inl ⟨by rw [Int.sign_eq_one_of_pos g]; norm_num, ?_⟩
      have := mul_le_mul_of_nonneg_right g' hPβ
      rwa [one_mul] at this
  rw [hV0μ] at hV0P hV0pos
  have hmul : ∀ c : ℝ, (D0 : ℝ) = c → False := by
    intro c hc
    rw [hc] at hV0P hV0pos hfin
    rcases self_side_sign e0 with ge | ge <;> rw [ge] at hV0P hV0pos hfin <;>
      rcases hμ' with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [g1] at hfin <;> cases d <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, neg_neg] at hfin
    all_goals
      first
        | (have hc0 : c = 0 := by linarith
           rw [hc0, mul_zero] at hV0P hV0pos
           linarith)
        | (have hc1 : c = 1 := by linarith
           rw [hc1, mul_one] at hV0P hV0pos
           linarith)
        | (have hc2 : c = -1 := by linarith
           rw [hc2, mul_neg_one] at hV0P hV0pos
           linarith)
  exact hmul _ rfl

end IGBlueprint.NoCross
