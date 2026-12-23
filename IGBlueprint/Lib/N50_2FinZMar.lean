import IGBlueprint.Lib.N50_2FinZNea

/-!
# Node 50.2, step `LastStep`: a point with ordered disks has small neighbourhoods

`small_of`: a proper path `f` which covers the plane is once at `p`, at the time `t`. Each component off the past of `t` is away from `p` and is visited in one
block. Then the component of `p` off the past of a time `s < t` is small, if `s` is close to `t`. (Else there are large components close to `p`; the
blocks of these contain one fixed interval of times, so they are one component, and `p` is in its closure.)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib

variable {f : ℝ → ℂ} {p : ℂ} {t : ℝ} {U V : Set ℂ}

/-- A set whose visits after `t` are dense in an interval. -/
def Blk1 (f : ℝ → ℂ) (t : ℝ) (U : Set ℂ) : Prop :=
  ∀ a b, t ≤ a → t ≤ b → f a ∈ U → f b ∈ U → ∀ m ∈ Icc a b, m ∈ closure {r | t ≤ r ∧ f r ∈ U}

/-- **Large components close to `p`**, if the component of `p` is large. -/
theorem big_comp (hf : Continuous f) (h1 : ∀ r, f r = p → r = t) (hp : f t = p) (hc : ∀ r, IsClosed (f '' Iic r)) {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (h : ∀ s < t, ¬ connectedComponentIn (f '' Iic s)ᶜ p ⊆ ball p ε) :
    ∃ U, IsComp (f '' Iic t)ᶜ U ∧ (∃ x ∈ U, dist x p < 2 * δ) ∧ ∃ y ∈ U, ε ≤ dist y p := by
  obtain ⟨η, hη, h2⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := t)) δ hδ
  set s := t - η / 2 with hs
  have hst : s < t := by linarith
  have h3 : ∀ r ∈ Icc s t, f r ∈ ball p δ := fun r hr => by
    have := h2 (x := r) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    rwa [hp] at this
  have hpV : p ∈ (f '' Iic s)ᶜ := by
    rintro ⟨r, hr, e⟩
    rw [h1 r e] at hr
    exact absurd hr (not_le.2 hst)
  obtain ⟨y, hy, hyε⟩ := not_subset.1 (h s hst)
  have hyε : ε ≤ dist y p := not_lt.1 hyε
  have hyn : y ∈ (f '' Iic t)ᶜ := by
    rintro ⟨r, hr, rfl⟩
    rcases le_total r s with h4 | h4
    · exact connectedComponentIn_subset _ _ hy ⟨r, h4, rfl⟩
    · exact absurd (mem_ball.1 (h3 r ⟨h4, hr⟩)) (not_lt.2 (hδε.le.trans hyε))
  have oU : IsOpen (connectedComponentIn (f '' Iic t)ᶜ y) := (hc t).isOpen_compl.connectedComponentIn
  refine ⟨_, ⟨y, hyn, rfl⟩, ?_, y, mem_connectedComponentIn hyn, hyε⟩
  by_contra hno
  push Not at hno
  set U := connectedComponentIn (f '' Iic t)ᶜ y with hU
  have h5 : ∀ z ∈ closure U, 2 * δ ≤ dist z p := fun z hz =>
    closure_minimal (s := U) (t := {z | 2 * δ ≤ dist z p}) hno (isClosed_le continuous_const (continuous_id.dist continuous_const)) hz
  have hVU : connectedComponentIn (f '' Iic s)ᶜ p ⊆ U := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset oU ⟨y, hy, mem_connectedComponentIn hyn⟩ ?_
    rintro z ⟨hz1, hz2⟩
    have hz3 : z ∈ (f '' Iic t)ᶜ := by
      rintro ⟨r, hr, rfl⟩
      rcases le_total r s with h4 | h4
      · exact connectedComponentIn_subset _ _ hz2 ⟨r, h4, rfl⟩
      · linarith [mem_ball.1 (h3 r ⟨h4, hr⟩), h5 _ hz1]
    obtain ⟨w, hw, hwU⟩ := mem_closure_iff.1 hz1 _ ((hc t).isOpen_compl.connectedComponentIn (x := z)) (mem_connectedComponentIn hz3)
    rw [hU, connectedComponentIn_eq hwU, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hz3
  exact connectedComponentIn_subset _ _ (hVU (mem_connectedComponentIn hpV)) ⟨t, self_mem_Iic, hp⟩

/-- **The component of `p` is small** just before the visit. -/
theorem small_of (hf : Continuous f) (hs : ∀ z, ∃ r, f r = z) (hb : ∀ B : Set ℂ, Bornology.IsBounded B → ∃ M, ∀ r, f r ∈ B → |r| ≤ M)
    (h1 : ∀ r, f r = p → r = t) (hp : f t = p) (hc : ∀ r, IsClosed (f '' Iic r))
    (hU : ∀ U, IsComp (f '' Iic t)ᶜ U → p ∉ closure U ∧ Blk1 f t U) {ε : ℝ} (hε : 0 < ε) :
    ∃ s < t, connectedComponentIn (f '' Iic s)ᶜ p ⊆ ball p ε := by
  by_contra hno
  push Not at hno
  have key : ∀ n : ℕ, ∃ U, IsComp (f '' Iic t)ᶜ U ∧ ∃ a b, f a ∈ U ∧ f b ∈ U ∧ dist (f a) p < 2 * (ε / (n + 3)) ∧ dist (f b) p = ε := fun n => by
    have hn : (0:ℝ) < n + 3 := by positivity
    have hd : ε / (n + 3) < ε := div_lt_self hε (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨U, c1, ⟨x, hx, hx1⟩, y, hy, hy1⟩ := big_comp hf h1 hp hc (div_pos hε hn) hd hno
    have h2 : 2 * (ε / (n + 3)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hn]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hpc : IsPreconnected U := by obtain ⟨z, -, rfl⟩ := c1; exact isPreconnected_connectedComponentIn
    obtain ⟨w, hw, hw1⟩ := hpc.intermediate_value hx hy (f := fun z => dist z p) (by fun_prop) ⟨(hx1.trans_le h2).le, hy1⟩
    obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs w
    exact ⟨U, c1, a, b, hx, hw, hx1, hw1⟩
  choose U c1 a b ha hb' ha1 hb1 using key
  have late : ∀ n r, f r ∈ U n → t < r := fun n r hr => not_le.1 fun h => comp_sub (c1 n) hr ⟨r, h, rfl⟩
  obtain ⟨M, hM⟩ := hb (closedBall p ε) isBounded_closedBall
  have aM : ∀ n, a n ∈ Icc t M := fun n => ⟨(late n _ (ha n)).le, (abs_le.1 (hM _ (by
    refine mem_closedBall.2 ((ha1 n).le.trans ?_)
    have hn : (0:ℝ) < n + 3 := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hn]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]))).2⟩
  have bM : ∀ n, b n ∈ Icc t M := fun n => ⟨(late n _ (hb' n)).le, (abs_le.1 (hM _ (mem_closedBall.2 (hb1 n).le))).2⟩
  obtain ⟨⟨a', b'⟩, ⟨-, hb2⟩, φ, hφ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq fun n => (show (a n, b n) ∈ Icc t M ×ˢ Icc t M from ⟨aM n, bM n⟩)
  have la : Tendsto (fun n => a (φ n)) atTop (𝓝 a') := (continuous_fst.tendsto _).comp hlim
  have lb : Tendsto (fun n => b (φ n)) atTop (𝓝 b') := (continuous_snd.tendsto _).comp hlim
  have dl : Tendsto (fun n : ℕ => 2 * (ε / ((n:ℝ) + 3))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (n:ℝ) + 3) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa using (h2.const_div_atTop ε).const_mul 2
  have da : Tendsto (fun n => dist (f (a (φ n))) p) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (ha1 (φ n)).le) (dl.comp hφ.tendsto_atTop)
  have ea : a' = t := h1 _ (tendsto_nhds_unique ((hf.tendsto a').comp la) (tendsto_iff_dist_tendsto_zero.2 da))
  have eb : dist (f b') p = ε :=
    tendsto_nhds_unique (((hf.dist continuous_const).tendsto b').comp lb) (tendsto_const_nhds.congr fun n => (hb1 (φ n)).symm)
  have hb3 : t < b' := lt_of_le_of_ne hb2.1 fun h => by rw [← h, hp, dist_self] at eb; exact hε.ne eb
  rw [ea] at la
  have ev : ∀ᶠ n in atTop, a (φ n) < t + (b' - t) / 4 ∧ t + 3 * (b' - t) / 4 < b (φ n) :=
    (la.eventually (gt_mem_nhds (by linarith))).and (lb.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  have cl : ∀ n ≥ N, ∀ m ∈ Ioo (t + (b' - t) / 4) (t + 3 * (b' - t) / 4), m ∈ closure {r | t ≤ r ∧ f r ∈ U (φ n)} := fun n hn m hm => by
    obtain ⟨h2, h3⟩ := hN n hn
    exact (hU _ (c1 _)).2 _ _ (aM _).1 (bM _).1 (ha _) (hb' _) m ⟨h2.le.trans hm.1.le, hm.2.le.trans h3.le⟩
  have same : ∀ n ≥ N, U (φ n) = U (φ N) := fun n hn => by
    have hO : ∀ n, IsOpen (f ⁻¹' U n) := fun n => (comp_open (hc t).isOpen_compl (c1 n)).preimage hf
    have hmid : t + (b' - t) / 2 ∈ Ioo (t + (b' - t) / 4) (t + 3 * (b' - t) / 4) := ⟨by linarith, by linarith⟩
    obtain ⟨r, r1, r2⟩ := mem_closure_iff.1 (cl N le_rfl _ hmid) _ isOpen_Ioo hmid
    obtain ⟨r', ⟨r3, r4⟩, r5⟩ := mem_closure_iff.1 (cl n hn r r1) _ (isOpen_Ioo.inter (hO (φ N))) ⟨r1, r2.2⟩
    have h2 : f r' ∈ U (φ N) := r4
    have h3 : f r' ∈ U (φ n) := r5.2
    obtain ⟨z, -, e⟩ := c1 (φ N)
    obtain ⟨z', -, e'⟩ := c1 (φ n)
    rw [e] at h2 ⊢; rw [e'] at h3 ⊢
    rw [connectedComponentIn_eq h2, connectedComponentIn_eq h3]
  refine (hU _ (c1 (φ N))).1 (mem_closure_of_tendsto ((hf.tendsto t).comp la |>.trans (by rw [hp])) ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← same n hn]; exact ha _

end IGBlueprint.Lib.N50_2Fin.LastZ
