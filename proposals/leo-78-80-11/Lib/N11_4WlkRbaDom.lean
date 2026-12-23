import IGBlueprint.Lib.N11_4RbaTop
import IGBlueprint.Lib.S2_N11_4FrDRoot
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `BaseStep`: the fixed cut, with its points described

`domain_kinds`: the domain of `N11_4FrD.domainStep`, with four facts of that construction which `FreeDomain` does not tell:
the hull lies in the window of `5L`; a point of the cut in the window lies in the box or on the central arc `b`; one follower
joins the end to the box, and each of its points lies beyond `7L` or in a patch of the broad tube which is not the last.

Copy of `N11_4RbaDom` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`. Changed: the arc `c` of `Way` in place of a member of `midK`, `Fed` for the follower, `Through` with any `n ≥ 8` (`followers_offN`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Wlk.Rba

open IGBlueprint.Lib.N11_4Rba

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4FrD

/-- **The followers stay off the cut**, with their limits. -/
theorem followers_offN {B : EndBox} (hB : B.valid) {e : End} {L : ℝ} (hL : 0 < L) {T : Tube} {n : ℝ} (hn : 8 ≤ n)
    (hT : Through T e L n) (hstart : closure (T.patch 0) ⊆ B.F '' {z ∈ EndBox.frame | |z.im| ≤ 2})
    {c : Curve} (htube : OffTube e 0 T 1 c) (hstage : Disjoint c.trace (closure (e.near (5 * L))))
    {r₀ : ℝ} {K : Set Sph} (hK : IsCut B e (12 * L) c r₀ K) {E : Set Curve}
    (hE : ∀ d ∈ E, T.follows d ∧ d.trace ⊆ closure half ∧
      Disjoint d.trace (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2})) :
    Disjoint (closure (⋃ d ∈ E, d.trace)) K := by
  have hTv := hT.ends.1
  have h1 : closure (⋃ d ∈ E, d.trace) ⊆ e.near (-(12 * L)) := by
    refine (closure_mono (iUnion₂_subset fun d hd q hq => ?_)).trans
      (closure_near e (show 4 * L < 12 * L by linarith))
    obtain ⟨i, hi, hqi⟩ := (follows_patch hTv (hE d hd).1).2 q hq
    exact hT.banks i hi ⟨hqi, (hE d hd).2.1 hq⟩
  -- off the open far part of the box
  set O : Set ℂ := {z : ℂ | (1 / 2 < z.re ∧ z.re < 5) ∧ |z.im| < 2} with hO
  have hOo : IsOpen O := ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)).inter (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)
  have hOi : O ⊆ ins := fun w hw => ⟨⟨by linarith [hw.1.1], hw.1.2⟩,
    by linarith [(abs_lt.1 hw.2).1], by linarith [(abs_lt.1 hw.2).2]⟩
  have h2 : closure (⋃ d ∈ E, d.trace) ⊆ (B.F '' O)ᶜ := by
    refine closure_minimal (iUnion₂_subset fun d hd q hq hqO => ?_) (box_isOpen hB hOo hOi).isClosed_compl
    obtain ⟨w, hw, rfl⟩ := hqO
    exact disjoint_left.1 (hE d hd).2.2 hq ⟨w, ⟨ins_sub (hOi hw), hw.1.1.le, hw.2.le⟩, rfl⟩
  -- patch by patch
  set A₀ : Set ℂ := {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} with hA₀
  have cA : IsClosed (B.F '' A₀) := (box_compact hB (N11_3Fin.frame_compact.isClosed.inter
    ((isClosed_le continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const))) fun _ h => h.1).isClosed
  have h3 : closure (⋃ d ∈ E, d.trace) ⊆
      (B.F '' A₀ ∪ ⋃ i ∈ {i | 1 ≤ i ∧ i + 1 < T.n}, closure (T.patch i)) ∪ closure (e.near (5 * L)) := by
    have hfin : {i | 1 ≤ i ∧ i + 1 < T.n}.Finite := (finite_lt_nat T.n).subset fun i hi => by
      have := hi.2
      show i < T.n
      omega
    refine closure_minimal (iUnion₂_subset fun d hd q hq => ?_)
      ((cA.union (hfin.isClosed_biUnion fun i _ => isClosed_closure)).union isClosed_closure)
    obtain ⟨i, hi, hqi⟩ := (follows_patch hTv (hE d hd).1).2 q hq
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨z, hz, rfl⟩ := hstart (subset_closure hqi)
      refine Or.inl (Or.inl ⟨z, ⟨hz.1, ?_, hz.2⟩, rfl⟩)
      by_contra k
      exact disjoint_left.1 (hE d hd).2.2 hq ⟨z, ⟨hz.1, by linarith [not_le.1 k], hz.2⟩, rfl⟩
    · by_cases h : i + 1 < T.n
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, ⟨hi0, h⟩, subset_closure hqi⟩))
      · have : i = T.n - 1 := by omega
        subst this
        exact Or.inr (subset_closure (near_sub e (by nlinarith) (hT.ends.2.2.1 ⟨hqi, (hE d hd).2.1 hq⟩)))
  rw [disjoint_left]
  intro p hp hk
  rcases hK.kinds p hk with h | ⟨w, hw, rfl⟩ | ⟨hpc, hpn⟩
  · exact h (h1 hp)
  · exact h2 hp ⟨w, ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2]⟩, rfl⟩
  · rcases h3 hp with (h | h) | h
    · exact hpn h
    · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
      have h4 := htube i hi.1 hi.2
      have e1 : patchAt e 0 T i = T.patch i := by
        unfold patchAt
        rw [mul_zero, Real.exp_zero]
        have : dilation 1 = id := by
          funext q
          induction q using OnePoint.rec with
          | infty => rfl
          | coe z => show OnePoint.some (((1 : ℝ) : ℂ) * z) = OnePoint.some z; rw [ofReal_one, one_mul]
        rw [this, image_id]
      rw [e1] at h4
      exact disjoint_left.1 h4 hpi hpc
    · exact disjoint_left.1 hstage hpc h

/-- **The fixed cut.** The construction of `N11_4FrD.domainStep`, repeated for its by-products. -/
theorem domain_kinds {J : Junction} (hJ : Fit J) (hd : Fed J) {P : Set Sph} {c : Curve} (hc : Way J P c) :
    ∃ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S ∧ S ⊆ J.e.near (-(6 * J.L)) ∧
      (∀ p ∈ K₁, p ∉ Win J ∨ p ∈ (J.box .free).F.box.area ∨ p ∈ c.trace) ∧
      ∃ R ⊆ S, IsPreconnected R ∧ R ⊆ J.e.near (-(4 * J.L)) ∧ J.e.turn (pt 0) ∈ R ∧
        (J.box .free).F.box.F ⟨1, 0⟩ ∈ R ∧
        ∀ q ∈ R, q ∈ (J.box .free).F.box.area ∨ q ∈ J.e.near (7 * J.L) ∨
          ∃ k, k + 1 < (J.A.mid J.i).broad.n ∧ q ∈ (J.A.mid J.i).broad.patch k := by
  have hL := hJ.pos
  have hbox := hJ.box
  have hin := hJ.inner
  obtain ⟨n, hn, hthr⟩ := hJ.thr
  have hval := hJ.vband
  obtain ⟨r₀, hr, hfl, hfg, hfr⟩ := hin.fixed
  have hBe : (J.mid J.i).box = (J.A.mid J.i).B := hbox.box
  have hOe : (J.mid J.i).outer = (J.A.mid J.i).broad := hbox.outer
  set F := J.mid J.i with hF
  set B := (J.A.mid J.i).B with hBd
  have hB : B.valid := hval.1
  have hstart := hin.start
  rw [hBe, hOe] at hstart
  have hBW : B.area ⊆ J.e.near (-(12 * J.L)) := fun p hp =>
    near_sub _ (by linarith) (Front.band_near J.e hL (hB.2.2 hp) (hval.2.1 hp))
  obtain ⟨K, hK⟩ := exists_cut hB hr hBW hc.straight hc.start hc.half hc.far
  -- the followers
  set E : Set Curve := {d | (J.A.mid J.i).broad.follows d ∧ d.start ∈ B.v ∧ d.trace ⊆ closure half} with hEd
  have hE1 : ∀ d ∈ E, (J.A.mid J.i).broad.follows d ∧ d.trace ⊆ closure half ∧
      Disjoint d.trace (B.F '' {z ∈ EndBox.frame | 1 / 2 ≤ z.re ∧ |z.im| ≤ 2}) := by
    rintro d ⟨h1, h2, h3⟩
    have h := (hbox.valid.2.2.2.2.2.2.2.2.2.2.2.2.1 d (hOe ▸ h1) (by rw [hBe]; exact h2)).2
    rw [hBe, N14_1.trace_rev_eq] at h
    exact ⟨h1, h3, h⟩
  have hoff := followers_offN hB hL hn hthr hstart hc.tube hc.stage hK hE1
  have hE2 : ∀ d ∈ E, d.start ∈ B.F '' fore ∧ d.trace ⊆ closure half := by
    rintro d ⟨h1, ⟨w, hw, h2⟩, h3⟩
    refine ⟨?_, h3⟩
    obtain ⟨w', hw', h4⟩ := hstart (subset_closure (follows_patch hthr.ends.1 h1).1)
    have : w' = w := hB.2.1 hw'.1 hw.1 (h4.trans h2.symm)
    subst this
    exact ⟨w', ⟨⟨by rw [hw.2]; norm_num, by rw [hw.2]; norm_num⟩, hw'.2⟩, h4⟩
  set p₀ := J.e.turn (pt 0) with hp₀d
  have hp₀ : p₀ ∉ half := fun h => by
    obtain ⟨w, hw, e1⟩ := (turn_mem_half J.e _).1 h
    rw [OnePoint.coe_injective e1] at hw
    exact lt_irrefl _ (show (0 : ℂ).im > 0 from hw)
  have hd : ∃ d ∈ E, p₀ ∈ d.trace := by
    obtain ⟨d, h1, h2, h3, h4⟩ := hd
    exact ⟨d, ⟨h1, h2, h3⟩, h4⟩
  obtain ⟨U, hU, u1, u2, u3, u4⟩ := exists_domain hB hBW hr hK hE2 hoff hp₀ hd
  have hX : {z : ℂ | z.re ∈ Icc 0 2 ∧ |z.im| ≤ 1} ⊆ fore := fun w hw =>
    ⟨⟨by linarith [hw.1.1], hw.1.2⟩, by linarith [hw.2]⟩
  have hXc : IsClosed (B.F '' fore) := (box_compact hB
    (((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const)).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)) fore_sub).isClosed
  have hEc : closure (⋃ d ∈ E, d.trace) ⊆ closure half :=
    closure_minimal (iUnion₂_subset fun d hd => hd.2.2) isClosed_closure
  obtain ⟨d₀, hd₀, hpd⟩ := hd
  have hEsub : ∀ d ∈ E, d.trace ⊆ closure (⋃ d ∈ E, d.trace) := fun d hdE =>
    (subset_biUnion_of_mem (u := fun d : Curve => d.trace) hdE).trans subset_closure
  have hT4 : ∀ d ∈ E, d.trace ⊆ J.e.near (-(4 * J.L)) := by
    rintro d ⟨h1, -, h3⟩ q hq
    obtain ⟨i, hi, h⟩ := (follows_patch hthr.ends.1 h1).2 q hq
    exact hthr.banks i hi ⟨h, h3 hq⟩
  have hXa : B.F '' fore ⊆ B.area := image_mono fore_sub
  have h10 : (⟨1, 0⟩ : ℂ) ∈ fore := ⟨by constructor <;> norm_num, by norm_num⟩
  have hsf : d₀.start ∈ d₀.trace ∩ B.F '' fore := ⟨mem_image_of_mem _ N11_3Fin.I0, (hE2 d₀ hd₀).1⟩
  have hfc : IsPreconnected (B.F '' fore) := by
    have e : fore = {z : ℂ | z.re ∈ Icc (-1) 2 ∧ |z.im| ≤ 2} := rfl
    rw [e]
    exact (convex_box _ _ _).isPreconnected.image _ (hB.1.mono fore_sub)
  refine ⟨r₀, K, U, closure (⋃ d ∈ E, d.trace) ∪ B.F '' fore, ?_, union_subset ?_ ?_, fun p hp => ?_, d₀.trace ∪ B.F '' fore,
    union_subset_union_left _ (hEsub d₀ hd₀), IsPreconnected.union _ hsf.1 hsf.2 (trace_conn d₀) hfc,
    union_subset (hT4 d₀ hd₀) (fun p hp => near_sub _ (by linarith) (Front.band_near J.e hL (hB.2.2 (hXa hp)) (hval.2.1 (hXa hp)))), Or.inl hpd, ?_, fun q hq => ?_⟩
  · exact {
      range := hr
      launch := hfl
      goal := hfg
      region := hfr
      closed := hK.closed
      conn := hK.conn
      loc := hK.loc
      far := hK.far
      low := hK.low
      block := by show F.box.F '' _ ⊆ K; rw [hBe]; exact hK.block
      comp := hU
      inner := by show F.box.F '' _ ⊆ U; rw [hBe]; exact u1
      shore := u3
      hull := (isClosed_closure.union hXc).isCompact
      hull_half := union_subset hEc (((image_mono fore_sub).trans hB.2.2).trans subset_closure)
      hull_off := disjoint_union_left.2 ⟨hoff, fore_off hB hBW hK⟩
      hull_in := by
        rintro p ⟨h | h, hp⟩
        exacts [u4 ⟨h, hp⟩, u2 h]
      base := Or.inl (hEsub d₀ hd₀ hpd)
      crossing := by show F.box.F '' _ ⊆ _; rw [hBe]; exact (image_mono hX).trans subset_union_right
      outer := by
        intro d h1 h2 h3
        have h1' : (J.A.mid J.i).broad.follows d := hOe ▸ h1
        have h2' : d.start ∈ B.v := hBe ▸ h2
        exact (hEsub d ⟨h1', h2', h3⟩).trans subset_union_left }
  · exact (closure_mono (iUnion₂_subset hT4)).trans (N11_4Fre.closure_near J.e (by linarith))
  · exact fun p hp => near_sub _ (by linarith) (Front.band_near J.e hL (hB.2.2 (hXa hp)) (hval.2.1 (hXa hp)))
  · show p ∉ Win J ∨ p ∈ F.box.area ∨ _
    rw [hBe]
    rcases hK.kinds p hp with h | ⟨w, hw, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨w, ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, by linarith [hw.2]⟩, h⟩)
    · exact Or.inr (Or.inr h)
  · show F.box.F _ ∈ _
    rw [hBe]
    exact Or.inr (mem_image_of_mem _ h10)
  · rcases hq with hq | hq
    swap
    · refine Or.inl ?_
      show q ∈ F.box.area
      rw [hBe]
      exact hXa hq
    refine Or.inr ?_
    obtain ⟨i, hi, h⟩ := (follows_patch hthr.ends.1 hd₀.1).2 q hq
    by_cases k : i + 1 < (J.A.mid J.i).broad.n
    · exact Or.inr ⟨i, k, h⟩
    · have h4 : i = (J.A.mid J.i).broad.n - 1 := by omega
      have h5 := hthr.ends.2.2.1 ⟨h4 ▸ h, hd₀.2.2 hq⟩
      exact Or.inl (near_sub _ (by nlinarith) h5)

end IGBlueprint.Lib.N11_4Wlk.Rba
