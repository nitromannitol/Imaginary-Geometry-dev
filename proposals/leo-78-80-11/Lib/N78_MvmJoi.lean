import IGBlueprint.Lib.N78_MvmTxt
import IGBlueprint.Lib.N78_MvkCut

/-!
# Node 78.1, `MergeTieStep`: the two lines go on as one

`inv_cont`: the inverse of a simple curve. `run_on`: a run along `Y` up to the merge point, and then along `L`, is a run along `Y` a little beyond the point.
`joinTie_of`: so there is no jump of the value at the merge point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mvm

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvk

local notation "I" => unitInterval

/-- The inverse of a simple curve is continuous on the trace. -/
theorem inv_cont {Y : Curve} (hY : Y.Simple) : ∃ G : Sph → ℝ, ContinuousOn G Y.trace ∧ ∀ v ∈ I, G (Y.run v) = v := by
  have hl : ∀ v ∈ I, Function.invFunOn Y.run I (Y.run v) = v := fun v hv => hY.leftInvOn_invFunOn hv
  refine ⟨Function.invFunOn Y.run I, continuousOn_iff_isClosed.2 fun B hB => ⟨Y.run '' (I ∩ B), ?_, ?_⟩, hl⟩
  · exact ((isCompact_Icc.inter_right hB).image_of_continuousOn ((N1_2.continuousOn_run Y).mono inter_subset_left)).isClosed
  · ext x
    constructor
    · rintro ⟨h1, v, hv, rfl⟩
      exact ⟨⟨v, ⟨hv, by rw [mem_preimage, hl v hv] at h1; exact h1⟩, rfl⟩, ⟨v, hv, rfl⟩⟩
    · rintro ⟨⟨v, hv, rfl⟩, h2⟩
      exact ⟨by rw [mem_preimage, hl v hv.1]; exact hv.2, h2⟩

variable {Y L : Curve} {u t : ℝ}

theorem Merge.mem (M : Merge Y L u t) : u ∈ I := ⟨M.hu.1.le, M.hu.2.le⟩

theorem part_at (M : Merge Y L u t) {v : ℝ} (hv : v ∈ I) : (Y.part 0 u).run v = Y.run (u * v) := N17_1Fin.part_run Y M.mem hv

/-- **A run along `Y` and then `L` is a run along `Y`.** -/
theorem run_on (M : Merge Y L u t) {f : ℝ → Sph} {s x0 e : ℝ} (h1 : s < x0) (h2 : x0 < e) (hf : ContinuousOn f (Ioo s e)) (hx : f x0 = Y.run u)
    {τ τ' : ℝ → ℝ} (m1 : StrictMonoOn τ (Ioo s x0)) (o1 : ∀ x ∈ Ioo s x0, τ x ∈ I ∧ f x = (Y.part 0 u).run (τ x))
    (m2 : StrictMonoOn τ' (Ioo x0 e)) (o2 : ∀ x ∈ Ioo x0 e, τ' x ∈ I ∧ f x = L.run (τ' x)) :
    ∃ x1 ∈ Ioo x0 e, ∃ T : ℝ → ℝ, ContinuousOn T (Ioo s x1) ∧ StrictMonoOn T (Ioo s x1) ∧ ∀ x ∈ Ioo s x1, T x ∈ I ∧ f x = Y.run (T x) := by
  -- the time of `L` tends to `t`
  have hb : BddBelow (τ' '' Ioo x0 e) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (o2 x hx).1.1⟩
  have l1 := m2.monotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 h2) hb
  set l := sInf (τ' '' Ioo x0 e) with hld
  have hev : ∀ᶠ x in 𝓝[>] x0, x ∈ Ioo x0 e := Ioo_mem_nhdsGT h2
  have hl : l ∈ I := isClosed_Icc.mem_of_tendsto l1 (hev.mono fun x hx => (o2 x hx).1)
  have hfx : Tendsto f (𝓝[>] x0) (𝓝 (Y.run u)) := hx ▸ ((hf.continuousAt (Ioo_mem_nhds h1 h2)).tendsto.mono_left nhdsWithin_le_nhds)
  have hlt : l = t := by
    refine M.once l hl (tendsto_nhds_unique ?_ (M.hit ▸ hfx))
    have h3 : Tendsto (fun x => L.run (τ' x)) (𝓝[>] x0) (𝓝 (L.run l)) :=
      ((N1_2.continuousOn_run L) l hl).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨l1, hev.mono fun x hx => (o2 x hx).1⟩)
    exact h3.congr' (hev.mono fun x hx => ((o2 x hx).2).symm)
  have hgt : ∀ x ∈ Ioo x0 e, t < τ' x := fun x hx => by
    obtain ⟨y, hy1, hy2⟩ := exists_between hx.1
    have hy : y ∈ Ioo x0 e := ⟨hy1, hy2.trans hx.2⟩
    exact hlt ▸ (csInf_le hb ⟨y, hy, rfl⟩).trans_lt (m2 hy hx hy2)
  obtain ⟨t₁, ht₁, hn⟩ := M.near
  obtain ⟨x1, hx1, hx1'⟩ := ((l1.eventually (gt_mem_nhds (show l < t₁ from hlt ▸ ht₁.1))).and hev).exists
  -- on the right the points are later points of `Y`
  have hr : ∀ x ∈ Ico x0 x1, ∃ v ∈ Icc u 1, Y.run v = f x := fun x hxx => by
    rcases hxx.1.eq_or_lt with h | h
    · exact ⟨u, ⟨le_rfl, M.hu.2.le⟩, by rw [← h, hx]⟩
    · have hxe : x ∈ Ioo x0 e := ⟨h, hxx.2.trans hx1'.2⟩
      obtain ⟨v, hv, e1⟩ := hn ⟨τ' x, ⟨(hgt x hxe).le, ((m2 hxe hx1' hxx.2).trans hx1).le⟩, rfl⟩
      exact ⟨v, hv, by rw [e1, (o2 x hxe).2]⟩
  obtain ⟨G, hG, hGv⟩ := inv_cont M.simple
  have hsub : Icc u 1 ⊆ I := Icc_subset_Icc_left M.hu.1.le
  have left : ∀ x ∈ Ioo s x0, G (f x) = u * τ x ∧ u * τ x ∈ I ∧ f x = Y.run (u * τ x) := fun x hx => by
    obtain ⟨a, b⟩ := o1 x hx
    have hm := unitInterval.mul_mem M.mem a
    rw [part_at M a] at b
    exact ⟨by rw [b, hGv _ hm], hm, b⟩
  have right : ∀ x ∈ Ico x0 x1, G (f x) ∈ Icc u 1 ∧ f x = Y.run (G (f x)) := fun x hx => by
    obtain ⟨v, hv, e1⟩ := hr x hx
    rw [← e1, hGv v (hsub hv)]
    exact ⟨hv, rfl⟩
  have all : ∀ x ∈ Ioo s x1, G (f x) ∈ I ∧ f x = Y.run (G (f x)) := fun x hx => by
    rcases lt_or_ge x x0 with h | h
    · obtain ⟨a, b, c⟩ := left x ⟨hx.1, h⟩
      rw [a]; exact ⟨b, c⟩
    · obtain ⟨a, b⟩ := right x ⟨h, hx.2⟩
      exact ⟨hsub a, b⟩
  have hc : ContinuousOn (fun x => G (f x)) (Ioo s x1) :=
    hG.comp (hf.mono (Ioo_subset_Ioo_right hx1'.2.le)) fun x hx => ⟨_, (all x hx).1, (all x hx).2.symm⟩
  have hu0 : G (f x0) = u := by rw [hx, hGv u M.mem]
  have hx0 := hx
  have inj : InjOn (fun x => G (f x)) (Ico x0 x1) := by
    intro x hx y hy hxy
    have e1 : f x = f y := by rw [(right x hx).2, (right y hy).2]; exact congrArg Y.run hxy
    have key : ∀ y ∈ Ioo x0 x1, f y ≠ f x0 := fun y hy h => by
      have hye : y ∈ Ioo x0 e := ⟨hy.1, hy.2.trans hx1'.2⟩
      rw [hx0, (o2 y hye).2, M.hit] at h
      exact (hgt y hye).ne' (M.once _ (o2 y hye).1 h)
    rcases hx.1.eq_or_lt with h | h <;> rcases hy.1.eq_or_lt with h' | h'
    · exact h.symm.trans h'
    · exact absurd (by rw [← e1, ← h]) (key y ⟨h', hy.2⟩)
    · exact absurd (by rw [e1, ← h']) (key x ⟨h, hx.2⟩)
    · have hxe : x ∈ Ioo x0 e := ⟨h, hx.2.trans hx1'.2⟩
      have hye : y ∈ Ioo x0 e := ⟨h', hy.2.trans hx1'.2⟩
      rw [(o2 x hxe).2, (o2 y hye).2] at e1
      exact m2.injOn hxe hye (M.inj ⟨(hgt x hxe).le, (o2 x hxe).1.2⟩ ⟨(hgt y hye).le, (o2 y hye).1.2⟩ e1)
  have mR : StrictMonoOn (fun x => G (f x)) (Ico x0 x1) := by
    intro x hx y hy hxy
    have h3 : Icc x0 y ⊆ Ico x0 x1 := fun v hv => ⟨hv.1, hv.2.trans_lt hy.2⟩
    exact ContinuousOn.strictMonoOn_of_injOn_Icc hy.1 (by rw [hu0]; exact (right y hy).1.1)
      (hc.mono fun v hv => ⟨h1.trans_le hv.1, hv.2.trans_lt hy.2⟩) (inj.mono h3) ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy
  have mL : StrictMonoOn (fun x => G (f x)) (Ioo s x0) := fun x hx y hy hxy => by
    show G (f x) < G (f y)
    rw [(left x hx).1, (left y hy).1]
    exact mul_lt_mul_of_pos_left (m1 hx hy hxy) M.hu.1
  have hLu : ∀ x ∈ Ioo s x0, G (f x) < u := fun x hx => by
    obtain ⟨y, hy1, hy2⟩ := exists_between hx.2
    have hy : y ∈ Ioo s x0 := ⟨hx.1.trans hy1, hy2⟩
    refine (mL hx hy hy1).trans_le ?_
    show G (f y) ≤ u
    rw [(left y hy).1]
    exact mul_le_of_le_one_right M.hu.1.le (o1 y hy).1.2
  refine ⟨x1, hx1', fun x => G (f x), hc, fun x hx y hy hxy => ?_, all⟩
  rcases lt_or_ge y x0 with h | h
  · exact mL ⟨hx.1, hxy.trans h⟩ ⟨hy.1, h⟩ hxy
  · rcases lt_or_ge x x0 with h' | h'
    · exact (hLu x ⟨hx.1, h'⟩).trans_le (right y ⟨h, hy.2⟩).1.1
    · exact mR ⟨h', hx.2⟩ ⟨h, hy.2⟩ hxy

theorem merge_half (M : Merge Y L u t) {x : ℂ} (h : pt x = Y.run u) : x ∈ H := N6_6.mem_of_pt_mem_half (h ▸ M.inside u ⟨le_rfl, M.hu.2.le⟩)

variable {q : ℝ} {T : Set ℂ} {g : ℂ → ℝ}

/-- **No jump at the merge point.** -/
theorem joinTie_of (M : Merge Y L u t) (hY : SideValues q T g Y 0) (hL : SideValues q T g L 0) : JoinTie q T g (Y.part 0 u) L (Y.run u) := by
  intro φ a hch s x0 e h1 h2 hφ hx
  obtain ⟨z₀, hz, hd, hi, him, hl⟩ := hch
  have hf : ContinuousOn (fun x : ℝ => pt (φ (x : ℂ))) (Ioo s e) :=
    OnePoint.continuous_coe.comp_continuousOn (hφ.comp Complex.continuous_ofReal.continuousOn fun x hx => .inr ⟨x, hx, rfl⟩)
  have cont : ∀ {s' e'}, s ≤ s' → e' ≤ e → ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s' e') := fun a b =>
    hφ.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo a b)))
  have nb : ∀ x : ℝ, (𝓝[H] (x : ℂ)).NeBot := fun x => InteractingSLE.Exist.StagedLaw.neBot_nhdsWithin_H_real x
  constructor
  · rintro ⟨τ, o1, m1⟩ ⟨τ', o2, m2⟩
    obtain ⟨x1, hx1, S, c1, c2, c3⟩ := run_on M h1 h2 hf hx m1 (fun x hx => (o1.2 x hx).2) m2 fun x hx => (o2.2 x hx).2
    have hin : ∀ x ∈ Ioo s x1, φ (x : ℂ) ∈ H := fun x hxx => by
      rcases lt_trichotomy x x0 with h | h | h
      · exact (o1.2 x ⟨hxx.1, h⟩).1
      · exact h ▸ merge_half M hx
      · exact (o2.2 x ⟨h, hxx.2.trans hx1.2⟩).1
    obtain ⟨k, hk⟩ := (hY z₀ hz φ hd hi him a hl s x1 (h1.trans hx1.1) (cont le_rfl hx1.2.le) S (fun x hx => ⟨hin x hx, c3 x hx⟩) c1).1 c2
    obtain ⟨k', hk'⟩ := (hL z₀ hz φ hd hi him a hl x0 e h2 (cont h1.le le_rfl) τ' o2.2 o2.1).1 m2
    obtain ⟨y, hy⟩ := exists_between hx1.1
    have := nb y
    have e1 := tendsto_nhds_unique (hk y ⟨h1.trans hy.1, hy.2⟩) (hk' y ⟨hy.1, hy.2.trans hx1.2⟩)
    have e2 : -lam q - 0 * chi q + 2 * π * chi q * (k : ℝ) = -lam q - 2 * π * chi q * ((-k : ℤ) : ℝ) := by push_cast; ring
    refine ⟨-k, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← e2]; exact hk x ⟨hx.1, hx.2.trans hx1.1⟩
    · rw [← e2, e1]; exact hk' x hx
  · rintro ⟨τ', o2, m2⟩ ⟨τ, o1, m1⟩
    have ng : ∀ {p r x : ℝ}, x ∈ Ioo (-r) (-p) → -x ∈ Ioo p r := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
    obtain ⟨x1, hx1, S, c1, c2, c3⟩ := run_on (f := fun x : ℝ => pt (φ ((-x : ℝ) : ℂ))) (s := -e) (x0 := -x0) (e := -s)
      (τ := fun x => τ (-x)) (τ' := fun x => τ' (-x)) M (neg_lt_neg h2) (neg_lt_neg h1)
      (hf.comp continuous_neg.continuousOn fun x hx => ng hx) (by rw [neg_neg]; exact hx)
      (fun x hx y hy hxy => m1 (ng hy) (ng hx) (neg_lt_neg hxy)) (fun x hx => (o1.2 _ (ng hx)).2)
      (fun x hx y hy hxy => m2 (ng hy) (ng hx) (neg_lt_neg hxy)) fun x hx => (o2.2 _ (ng hx)).2
    have b1 : s < -x1 := by linarith [hx1.2]
    have b2 : -x1 < x0 := by linarith [hx1.1]
    have ng' : ∀ {x : ℝ}, x ∈ Ioo (-x1) e → -x ∈ Ioo (-e) x1 := fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
    have hin : ∀ x ∈ Ioo (-x1) e, φ (x : ℂ) ∈ H := fun x hxx => by
      rcases lt_trichotomy x x0 with h | h | h
      · exact (o2.2 x ⟨b1.trans hxx.1, h⟩).1
      · exact h ▸ merge_half M hx
      · exact (o1.2 x ⟨h, hxx.2⟩).1
    obtain ⟨k, hk⟩ := (hY z₀ hz φ hd hi him a hl (-x1) e (b2.trans h2) (cont b1.le le_rfl) (fun x => S (-x))
      (fun x hx => ⟨hin x hx, (c3 _ (ng' hx)).1, by have := (c3 _ (ng' hx)).2; simp only [neg_neg] at this; exact this⟩)
      (c1.comp continuous_neg.continuousOn fun x hx => ng' hx)).2 fun x hx y hy hxy => c2 (ng' hy) (ng' hx) (neg_lt_neg hxy)
    obtain ⟨k', hk'⟩ := (hL z₀ hz φ hd hi him a hl s x0 h1 (cont le_rfl h2.le) τ' o2.2 o2.1).2 m2
    obtain ⟨y, hy⟩ := exists_between b2
    have := nb y
    have e1 := tendsto_nhds_unique (hk y ⟨hy.1, hy.2.trans h2⟩) (hk' y ⟨b1.trans hy.1, hy.2⟩)
    have e2 : lam q - 0 * chi q + 2 * π * chi q * (k : ℝ) = lam q - 2 * π * chi q * ((-k : ℤ) : ℝ) := by push_cast; ring
    refine ⟨-k, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← e2, e1]; exact hk' x hx
    · rw [← e2]; exact hk x ⟨b2.trans hx.1, hx.2⟩

end IGBlueprint.Lib.N78_Mvm
