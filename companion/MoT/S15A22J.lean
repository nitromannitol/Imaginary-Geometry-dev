import MoT.S15A22I
import MoT.S15A22H

/-!
# 15.A22, part J: the limits

`lower`: Fatou's lemma, first in the mesh of the labels, then in the mesh of the cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

attribute [-instance] IGBlueprint.curveTopology

variable {a b : Stage} {t : ℝ≥0} {q x β k r C : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} {v s : ℝ≥0} {n M j : ℕ} {g : Curve → ℝ≥0∞} {A : Set ℝ}

/-! ## Lebesgue measure on the labels -/

instance sfinite_leb : SFinite Lev.leb := by unfold Lev.leb; infer_instance

theorem leb_countable {S : Set ℝ≥0} (hS : S.Countable) : ∀ᵐ s ∂Lev.leb, s ∉ S := by
  unfold Lev.leb
  rw [ae_map_iff measurable_real_toNNReal.aemeasurable hS.measurableSet.compl, ae_restrict_iff' measurableSet_Ici]
  have h : ((fun s : ℝ≥0 => (s : ℝ)) '' S).Countable := hS.image _
  filter_upwards [h.ae_notMem volume] with u hu hu0 hm
  exact hu ⟨_, hm, Real.coe_toNNReal u hu0⟩

/-! ## The labels -/

theorem ell_cont_near (h : Gd β ℓ a) (h0 : 0 < t) (hv : v < ℓ a t) : ∃ u < t, v < ℓ a u := by
  have h1 : ∀ᶠ u in 𝓝[<] t, v < ℓ a u := nhdsWithin_le_nhds (h.clock.cont.continuousAt.eventually_const_lt hv)
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  obtain ⟨u, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨u, h3, h2⟩

theorem abv_iff (h : Gd β ℓ a) (h0 : 0 < sw q (drv a)) : Abv β q v (drv a) ↔ v < ℓ a (sw q (drv a)) := by
  constructor
  · rintro ⟨m, h1, h2⟩
    rw [lcl_eq h] at h2
    exact lt_of_lt_of_le (by exact_mod_cast h2) (h.clock.mono h1.le)
  · intro h1
    obtain ⟨u, h2, h3⟩ := ell_cont_near h h0 h1
    obtain ⟨m, h4, h5⟩ := exists_pt h2
    exact ⟨m, h5, by rw [lcl_eq h]; exact_mod_cast lt_of_lt_of_le h3 (h.clock.mono h4.le)⟩

theorem gr_succ (M j : ℕ) : gr M (j + 1) = gr M j + 1 / ((M : ℝ≥0) + 1) := by unfold gr; rw [Nat.cast_add, Nat.cast_one, add_div]

/-- For a fine mesh there is a label between the swallowing of `q` and `s`. -/
theorem exists_lab (h : Gd β ℓ a) (h0 : 0 < sw q (drv a)) (hs : ℓ a (sw q (drv a)) < s) : ∀ᶠ M : ℕ in atTop, ∃ j, Lab β q M j (drv a) ∧ gr M j < s := by
  set L := ℓ a (sw q (drv a)) with hL
  have h1 : Tendsto (fun M : ℕ => L + 1 / ((M : ℝ≥0) + 1)) atTop (𝓝 L) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h2.const_add L
  filter_upwards [h1.eventually_lt_const hs] with M hM
  have hex : ∃ j, L ≤ gr M j := by
    obtain ⟨m, h2, -⟩ := gr_near M L
    exact ⟨m, h2.le⟩
  refine ⟨Nat.find hex, ⟨fun h2 => ?_, fun i hi => (abv_iff h h0).2 (not_le.1 (Nat.find_min hex hi))⟩, ?_⟩
  · exact ((abv_iff h h0).1 h2).not_ge (Nat.find_spec hex)
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h2 | h2
    · rw [h2]; unfold gr; rw [Nat.cast_zero, zero_div]; exact bot_le.trans_lt hs
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
      have h3 := not_le.1 (Nat.find_min hex (show i < Nat.find hex by rw [hi]; exact Nat.lt_succ_self i))
      rw [hi, Nat.succ_eq_add_one, gr_succ]
      exact (add_le_add_left h3.le _).trans_lt hM

/-! ## The two approximations -/

/-- The functional of the path up to the swallowing of the grid point below `x_s`. -/
def F1 (g : Curve → ℝ≥0∞) (β : ℝ) (A : Set ℝ) (n : ℕ) (a : Stage) (s : ℝ≥0) : ℝ≥0∞ := ∑' i : ℕ, cel A n i (xi β a s) * Fq g (i / ((n : ℝ) + 1)) a

/-- The same with labels. -/
def F2 (g : Curve → ℝ≥0∞) (β : ℝ) (A : Set ℝ) (n M : ℕ) (a : Stage) (s : ℝ≥0) : ℝ≥0∞ :=
  ∑' i : ℕ, ∑' j, Fj g β (i / ((n : ℝ) + 1)) M j a * (Ioi (gr M j)).indicator (fun s => cel A n i (xi β a s)) s

theorem measurable_F1 (hg : Measurable g) (hA : MeasurableSet A) (n : ℕ) : Measurable fun p : Stage × ℝ≥0 => F1 g β A n p.1 p.2 :=
  Measurable.tsum fun i => ((measurable_cel hA n i).comp (measurable_xi β)).mul ((measurable_Fq hg _).comp measurable_fst)

theorem measurable_F2t (hg : Measurable g) (hA : MeasurableSet A) (n M i j : ℕ) : Measurable fun p : Stage × ℝ≥0 =>
    Fj g β (i / ((n : ℝ) + 1)) M j p.1 * (Ioi (gr M j)).indicator (fun s => cel A n i (xi β p.1 s)) p.2 := by
  refine ((measurable_Fj hg β _ M j).comp measurable_fst).mul ?_
  have h : Measurable fun p : Stage × ℝ≥0 => if gr M j < p.2 then cel A n i (xi β p.1 p.2) else 0 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) ((measurable_cel hA n i).comp (measurable_xi β)) measurable_const
  exact h

theorem measurable_F2 (hg : Measurable g) (hA : MeasurableSet A) (n M : ℕ) : Measurable fun p : Stage × ℝ≥0 => F2 g β A n M p.1 p.2 :=
  Measurable.tsum fun i => Measurable.tsum fun j => measurable_F2t hg hA n M i j

theorem cX_pos (h : Gd β ℓ a) (hs : 0 < s) : 0 < cX ℓ a s := (cX_nonneg h 0).trans_lt (cX_lt h hs)

/-- The first limit: the mesh of the labels tends to `0`. -/
theorem F1_le (h : Gd β ℓ a) (hs : 0 < s) (n : ℕ) (hne : ∀ i : ℕ, s ≠ ℓ a (sw (i / ((n : ℝ) + 1)) (drv a))) :
    F1 g β A n a s ≤ liminf (fun M => F2 g β A n M a s) atTop := by
  set i := idx n (cX ℓ a s) with hi
  have hx := cX_pos h hs
  by_cases hc : cX ℓ a s ∈ A ∧ idx n (cX ℓ a s) = i ∧ 0 < i
  · have h1 : cel A n i (xi β a s) = 1 := by rw [xi_eq h]; exact ite_eq_left hc
    have e : F1 g β A n a s = Fq g (i / ((n : ℝ) + 1)) a := by
      unfold F1
      rw [tsum_eq_single i fun i' hi' => ?_, h1, one_mul]
      rw [xi_eq h, show cel A n i' (cX ℓ a s) = 0 from ite_eq_right fun h' => hi' h'.2.1.symm, zero_mul]
    have hq : (0 : ℝ) < i / ((n : ℝ) + 1) := div_pos (by exact_mod_cast hc.2.2) (by positivity)
    have hqx : (i : ℝ) / ((n : ℝ) + 1) ≤ cX ℓ a s := (pl_lt n hx).1.le
    have h2 := (sw_hit h hq hqx).2
    have h3 : ℓ a (sw (i / ((n : ℝ) + 1)) (drv a)) < s := by
      refine lt_of_le_of_ne ?_ (hne i).symm
      rw [← ell_cT h s]; exact h.clock.mono h2
    rw [e]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [exists_lab h (sw_pos h hq hqx) h3] with M ⟨j, hj, hjs⟩
    have h4 := (ENNReal.le_tsum (f := fun j => Fj g β (i / ((n : ℝ) + 1)) M j a * (Ioi (gr M j)).indicator (fun s => cel A n i (xi β a s)) s) j).trans
      (ENNReal.le_tsum (f := fun i : ℕ => ∑' j, Fj g β (i / ((n : ℝ) + 1)) M j a * (Ioi (gr M j)).indicator (fun s => cel A n i (xi β a s)) s) i)
    refine le_trans (le_of_eq ?_) h4
    show _ = Fj g β (i / ((n : ℝ) + 1)) M j a * (Ioi (gr M j)).indicator (fun s => cel A n i (xi β a s)) s
    rw [Fj_eq hj, indicator_of_mem (show s ∈ Ioi (gr M j) from hjs), h1, mul_one]
  · have e : F1 g β A n a s = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun i' => ?_
      rw [xi_eq h, show cel A n i' (cX ℓ a s) = 0 from ite_eq_right fun h' => hc ⟨h'.1, rfl, by rw [hi, h'.2.1]; exact h'.2.2⟩, zero_mul]
    rw [e]; exact zero_le

/-- The second limit: the mesh of the cells tends to `0`. -/
theorem le_F1 (h : Gd β ℓ a) (hs : 0 < s) (hns : Lev.invL (ℓ a) s = Lev.invR (ℓ a) s) (hg : Continuous g) :
    A.indicator 1 (xi β a s) * g (seg a (tau β a s)) ≤ liminf (fun n => F1 g β A n a s) atTop := by
  have hx := cX_pos h hs
  by_cases hxA : cX ℓ a s ∈ A
  · have h1 : Tendsto (fun n => sw (pl n (cX ℓ a s)) (drv a)) atTop (𝓝 (cT ℓ a s)) := by
      have hpos := (tendsto_pl hx).eventually_const_lt hx
      refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨y, hy, hy'⟩ := sw_near h hns ht
        filter_upwards [(tendsto_pl hx).eventually_const_lt hy] with n hn using hy' _ hn (pl_lt n hx).1.le
      · filter_upwards [hpos] with n hn using (sw_hit h hn (pl_lt n hx).1.le).2.trans_lt ht
    have h2 := ((hg.comp (continuous_seg a)).tendsto (cT ℓ a s)).comp h1
    rw [xi_eq h, tau_eq h, indicator_of_mem hxA, Pi.one_apply, one_mul]
    refine h2.liminf_eq.symm.le.trans (liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault))
    filter_upwards [(tendsto_pl hx).eventually_const_lt hx] with n hn
    have hid : 0 < idx n (cX ℓ a s) := by
      refine Nat.pos_of_ne_zero fun e => hn.ne' ?_
      unfold pl; rw [e, Nat.cast_zero, zero_div]
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (idx n (cX ℓ a s)))
    rw [xi_eq h, show cel A n (idx n (cX ℓ a s)) (cX ℓ a s) = 1 from ite_eq_left ⟨hxA, rfl, hid⟩, one_mul]
    exact (ite_eq_left ⟨(sw_hit h hn (pl_lt n hx).1.le).1, h.chord.shore.lt _⟩).symm
  · rw [xi_eq h, indicator_of_notMem hxA, zero_mul]; exact zero_le

/-! ## Fatou -/

/-- Two sums and two integrals of a positive function change places. -/
theorem sum_int {α γ' : Type*} [MeasurableSpace α] [MeasurableSpace γ'] (μ : Measure α) (ν : Measure γ') [SFinite ν] {f : ℕ → ℕ → α × γ' → ℝ≥0∞}
    (hf : ∀ i j, Measurable (f i j)) : ∫⁻ a, ∫⁻ s, ∑' i, ∑' j, f i j (a, s) ∂ν ∂μ = ∑' i, ∑' j, ∫⁻ a, ∫⁻ s, f i j (a, s) ∂ν ∂μ := by
  have h1 : ∀ a, ∫⁻ s, ∑' i, ∑' j, f i j (a, s) ∂ν = ∑' i, ∑' j, ∫⁻ s, f i j (a, s) ∂ν := fun a => by
    have h : ∀ i j, Measurable fun s => f i j (a, s) := fun i j => (hf i j).comp measurable_prodMk_left
    rw [lintegral_tsum fun i => (Measurable.tsum fun j => h i j).aemeasurable]
    exact tsum_congr fun i => lintegral_tsum fun j => (h i j).aemeasurable
  have h2 : ∀ i j, Measurable fun a => ∫⁻ s, f i j (a, s) ∂ν := fun i j => (hf i j).lintegral_prod_right'
  rw [lintegral_congr h1, lintegral_tsum fun i => (Measurable.tsum fun j => h2 i j).aemeasurable]
  exact tsum_congr fun i => lintegral_tsum fun j => (h2 i j).aemeasurable

/-- One term of `F2`, as a function of the pair. -/
def tF2 (g : Curve → ℝ≥0∞) (β : ℝ) (A : Set ℝ) (n M i j : ℕ) (p : Stage × ℝ≥0) : ℝ≥0∞ :=
  Fj g β (i / ((n : ℝ) + 1)) M j p.1 * (Ioi (gr M j)).indicator (fun s => cel A n i (xi β p.1 s)) p.2

theorem int_tF2 (hA : MeasurableSet A) (n M i j : ℕ) (a : Stage) :
    ∫⁻ s, tF2 g β A n M i j (a, s) ∂Lev.leb = Fj g β (i / ((n : ℝ) + 1)) M j a * ∫⁻ s in Ioi (gr M j), cel A n i (xi β a s) ∂Lev.leb := by
  have hx : Measurable fun s => xi β a s := Measurable.of_uncurry_left (f := fun a s => xi β a s) (measurable_xi β)
  have hm : Measurable fun s => cel A n i (xi β a s) := (measurable_cel hA n i).comp hx
  show ∫⁻ s, Fj g β (i / ((n : ℝ) + 1)) M j a * (Ioi (gr M j)).indicator (fun s => cel A n i (xi β a s)) s ∂Lev.leb = _
  rw [lintegral_const_mul _ (hm.indicator measurableSet_Ioi), lintegral_indicator measurableSet_Ioi]

theorem int_F2 (hg : Measurable g) (hA : MeasurableSet A) (μ : Measure Stage) (n M : ℕ) :
    ∫⁻ a, ∫⁻ s, F2 g β A n M a s ∂Lev.leb ∂μ =
      ∑' i : ℕ, ∑' j, ∫⁻ a, Fj g β (i / ((n : ℝ) + 1)) M j a * ∫⁻ s in Ioi (gr M j), cel A n i (xi β a s) ∂Lev.leb ∂μ := by
  have h := sum_int μ Lev.leb (f := tF2 g β A n M) fun i j => measurable_F2t hg hA n M i j
  have e : ∀ i j, ∫⁻ a, ∫⁻ s, tF2 g β A n M i j (a, s) ∂Lev.leb ∂μ =
      ∫⁻ a, Fj g β (i / ((n : ℝ) + 1)) M j a * ∫⁻ s in Ioi (gr M j), cel A n i (xi β a s) ∂Lev.leb ∂μ := fun i j =>
    lintegral_congr fun a => int_tF2 hA n M i j a
  exact h.trans (tsum_congr fun i => tsum_congr fun j => e i j)

/-- Fatou's lemma for two integrals. -/
theorem fatou2 {α γ' : Type*} [MeasurableSpace α] [MeasurableSpace γ'] (μ : Measure α) (ν : Measure γ') [SFinite ν] {f : ℕ → α × γ' → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) {h : α → γ' → ℝ≥0∞} (H : ∀ᵐ a ∂μ, ∀ᵐ s ∂ν, h a s ≤ liminf (fun n => f n (a, s)) atTop) :
    ∫⁻ a, ∫⁻ s, h a s ∂ν ∂μ ≤ liminf (fun n => ∫⁻ a, ∫⁻ s, f n (a, s) ∂ν ∂μ) atTop :=
  (lintegral_mono_ae (H.mono fun _ ha => (lintegral_mono_ae ha).trans
    (lintegral_liminf_le fun n => (hf n).comp measurable_prodMk_left))).trans (lintegral_liminf_le fun n => (hf n).lintegral_prod_right')

theorem lower (hk : 0 < k) (hr : -2 < r) (hC : 0 ≤ C) (hO : Occ k r C ℓ (stageLaw k (fw r))) (hae : ∀ᵐ a ∂stageLaw k (fw r), Gd β ℓ a)
    (hcn : ∀ᵐ a ∂stageLaw k (fw r), {v | Lev.invL (ℓ a) v ≠ Lev.invR (ℓ a) v}.Countable)
    (hP : SFinite (stageLaw k (fw r))) (hg : Continuous g) (hgm : Measurable g) (hA : MeasurableSet A) :
    ∫⁻ a, ∫⁻ s, A.indicator 1 (xi β a s) * g (seg a (tau β a s)) ∂Lev.leb ∂stageLaw k (fw r) ≤
      liminf (fun n => ∫⁻ x in Ioi (0 : ℝ) ∩ A, Kx g k r C n x) atTop := by
  have hpos : ∀ᵐ s ∂Lev.leb, 0 < s := (leb_countable (countable_singleton 0)).mono fun s hs => pos_iff_ne_zero.2 hs
  have h1 : ∀ n, ∫⁻ a, ∫⁻ s, F1 g β A n a s ∂Lev.leb ∂stageLaw k (fw r) ≤ ∫⁻ x in Ioi (0 : ℝ) ∩ A, Kx g k r C n x := fun n => by
    refine (fatou2 (stageLaw k (fw r)) Lev.leb (f := fun M p => F2 g β A n M p.1 p.2) (fun M => measurable_F2 hgm hA n M)
      (h := fun a s => F1 g β A n a s) ?_).trans ?_
    · filter_upwards [hae] with a h
      filter_upwards [hpos, leb_countable (countable_range fun i : ℕ => ℓ a (sw (i / ((n : ℝ) + 1)) (drv a)))] with s hs hs'
      exact F1_le h hs n fun i e => hs' ⟨i, e.symm⟩
    · refine liminf_le_of_frequently_le' (Eventually.of_forall fun M => ?_).frequently
      exact (int_F2 hgm hA _ n M).le.trans (cells hk hr hC hO hae hP hgm hA n M)
  refine (fatou2 (stageLaw k (fw r)) Lev.leb (f := fun n p => F1 g β A n p.1 p.2) (fun n => measurable_F1 hgm hA n)
      (h := fun a s => A.indicator 1 (xi β a s) * g (seg a (tau β a s))) ?_).trans
    (liminf_le_liminf (Eventually.of_forall h1) (by isBoundedDefault) (by isBoundedDefault))
  filter_upwards [hae, hcn] with a h h2
  filter_upwards [hpos, leb_countable h2] with s hs hs'
  exact le_F1 h hs (not_not.1 hs') hg

end MoT.S15A22
