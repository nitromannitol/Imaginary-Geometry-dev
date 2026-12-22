import IGBlueprint.Lib.N57_2FinCev

/-!
# Node 57.2: the data of a cell are unique

`cell_uniq`: two valid data of one disk have the same chart (the two marks and the label fix it) and the same field (the secants from the target fix
the lift of the angle).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N47_2FinLaw (isOpen_H cl_iff)

local notation "I" => unitInterval

/-- The secants from the target are unique. -/
theorem start_uniq {c : Curve} (h : Arc0 c) {a a' : ℝ → ℝ → ℝ} (ha : startingSecants c a) (ha' : startingSecants c a') {t u : ℝ} (ht : 0 ≤ t) (htu : t < u)
    (hu : u < 1) : a t u = a' t u := by
  have hc : IsPreconnected (secantDomain (Ico (0:ℝ) 1)) := by
    have h1 : Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1} := convex_halfSpace_ge ⟨fun a b => rfl, fun a b => rfl⟩ 0
    have h2 : Convex ℝ {p : ℝ × ℝ | 0 < p.2 - p.1} := convex_halfSpace_gt ⟨fun a b => by simp; ring, fun a b => by simp; ring⟩ 0
    have h3 : Convex ℝ {p : ℝ × ℝ | p.2 < 1} := convex_halfSpace_lt ⟨fun a b => rfl, fun a b => rfl⟩ 1
    have : secantDomain (Ico (0:ℝ) 1) = {p : ℝ × ℝ | 0 ≤ p.1} ∩ {p : ℝ × ℝ | 0 < p.2 - p.1} ∩ {p : ℝ × ℝ | p.2 < 1} := by
      ext p
      simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_Ico, sub_pos]
      constructor
      · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩; exact ⟨⟨a1, a5⟩, a4⟩
      · rintro ⟨⟨a1, a5⟩, a4⟩; exact ⟨⟨a1, a5.trans a4⟩, ⟨a1.trans a5.le, a4⟩, a5⟩
    rw [this]; exact ((h1.inter h2).inter h3).isPreconnected
  have hp : (t, u) ∈ secantDomain (Ico (0:ℝ) 1) := ⟨⟨ht, htu.trans hu⟩, ⟨ht.trans htu.le, hu⟩, htu⟩
  have hu0 : 0 < u := ht.trans_lt htu
  have hq : ((0:ℝ), u) ∈ secantDomain (Ico (0:ℝ) 1) := ⟨⟨le_rfl, zero_lt_one⟩, ⟨hu0.le, hu⟩, hu0⟩
  have key := N29_1.connected_turn_constant hc (d := fun p : ℝ × ℝ => a p.1 p.2 - a' p.1 p.2) (ha.1.1.sub ha'.1.1)
    (fun p hp => N27_1Fin.argOf_diff (ha.1.2 p hp) (ha'.1.2 p hp)) hp hq
  simp only at key
  rw [ha.2 u ⟨hu0, hu⟩, ha'.2 u ⟨hu0, hu⟩, sub_self] at key
  exact sub_eq_zero.1 key

variable {K : ℝ} {v : ℂ} {Z : BankPair} {C : Chamber}

/-- **The data of a cell are unique.** -/
theorem cell_uniq {d e : RoundCell} {w w' : Word} (hd : d.coverValid K w v Z C) (he : e.coverValid K w' v Z C) (hU : C.U ⊆ half) (hA : ∀ s, Arc0 (Z s))
    (hC : C ∈ Z.disks) : EqOn d.f e.f (closure half) ∧ ∀ g, d.coverField K v g = e.coverField K v g := by
  obtain ⟨⟨f1, b1⟩, ⟨z, hz, hz1, ez⟩, ⟨T1, -, G1⟩, -, -⟩ := hd
  obtain ⟨⟨f2, b2⟩, ⟨w, hw, hw1, ew⟩, ⟨T2, -, G2⟩, -, -⟩ := he
  obtain ⟨a, ha, hE⟩ := N17_2Chart.stripChart_unique (fun hp => N17_2Comp.pole_not_mem_half (hU hp)) f1 f2
  have ea : (a:ℂ) * z = w := by
    have h1 := hE (subset_closure ⟨z, hz, rfl⟩ : pt z ∈ closure half)
    rw [ez, ← ew] at h1
    exact (OnePoint.coe_injective (f2.2 (subset_closure ⟨w, hw, rfl⟩) (subset_closure ⟨_, N47_2FinLaw.dil_memH ha hz, rfl⟩) h1)).symm
  have ha1 : a = 1 := by
    have := congrArg norm ea
    rwa [norm_mul, hz1, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le] at this
  have hf : EqOn d.f e.f (closure half) := fun x hx => by
    rw [hE hx, ha1]
    show e.f (dilation 1 x) = _
    congr 1
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt _ = pt z; simp
  have hF : EqOn (localCoord d.f) (localCoord e.f) (closure H) := fun z hz => congrArg value (hf (clH_half hz))
  have T1' : PairLift (closure H) (localCoord e.f) d.turn := pair_congr T1 hF
  -- the constant is zero
  have hb0 : ∃ x ∈ Side.right.ray, ∃ y ∈ Side.right.ray, x ≠ y ∧ d.turn x y = e.turn x y := by
    obtain ⟨l, hl, m, hm, hlm, -, -, e3⟩ := edge_times (hA .right).simple hC
    have key : ∀ x : ℝ, x ∈ Side.right.ray → ∃ t ∈ Ioo l m, (Z .right).run t = d.f (realPt x) := fun x hx => by
      have : d.f (realPt x) ∈ (Z.across C .right).openTrace := by rw [← b1 .right]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [e3] at this; exact this
    have r1 : (1:ℝ) ∈ Side.right.ray := show (0:ℝ) < 1 * 1 by norm_num
    have r2 : (2:ℝ) ∈ Side.right.ray := show (0:ℝ) < 1 * 2 by norm_num
    obtain ⟨t, ht, et⟩ := key 1 r1
    obtain ⟨u, hu, eu⟩ := key 2 r2
    obtain ⟨a₁, s1, g1⟩ := G1 .right
    obtain ⟨a₂, s2, g2⟩ := G2 .right
    have fin : ∀ x ∈ Side.right.ray, ∀ y ∈ Side.right.ray, ∀ t ∈ Ioo l m, ∀ u ∈ Ioo l m, t < u → (Z .right).run t = d.f (realPt x) →
        (Z .right).run u = d.f (realPt y) → d.turn x y = e.turn x y := fun x hx y hy t ht u hu htu et eu => by
      have t0 : 0 ≤ t := hl.1.trans ht.1.le
      have u1 : u < 1 := hu.2.trans_le hm.2
      have k1 := g1 t ⟨t0, htu.trans u1⟩ u ⟨htu, u1⟩ x hx y hy et eu
      have k2 := g2 t ⟨t0, htu.trans u1⟩ u ⟨htu, u1⟩ x hx y hy (et.trans (hf (real_cl x))) (eu.trans (hf (real_cl y)))
      have k3 := start_uniq (hA .right) s1 s2 t0 htu u1
      linarith
    rcases lt_trichotomy t u with h | h | h
    · exact ⟨1, r1, 2, r2, by norm_num, fin 1 r1 2 r2 t ht u hu h et eu⟩
    · exfalso
      rw [h, eu] at et
      have := OnePoint.coe_injective (f1.2 (real_cl 2) (real_cl 1) et)
      norm_num at this
    · exact ⟨2, r2, 1, r1, by norm_num, fin 2 r2 1 r1 u hu t ht h eu et⟩
  obtain ⟨x, -, y, -, hxy, exy⟩ := hb0
  have hr : ∀ x : ℝ, (x:ℂ) ∈ closure H := fun x => cl_iff.2 (by simp)
  have hturn : ∀ z ∈ H, ∀ w ∈ H, z ≠ w → d.turn z w = e.turn z w := fun z hz w hw hzw => by
    have := N47_2FinLaw.pair_const T1' T2 (subset_closure hz) (subset_closure hw) hzw (hr x) (hr y) fun e => hxy (Complex.ofReal_injective e)
    rw [exy, sub_self] at this
    exact sub_eq_zero.1 this
  have harg : ∀ z ∈ H, (d.projected v).arg z = (e.projected v).arg z := fun z hz => by
    show limUnder _ _ = limUnder _ _
    unfold limUnder
    congr 1
    refine Filter.map_congr ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_H.mem_nhds hz)] with w hw hw'
    show d.turn z w + coverArgument (localCoord d.f z) = e.turn z w + coverArgument (localCoord e.f z)
    rw [hturn z hz w hw' (Ne.symm hw), hF (subset_closure hz)]
  refine ⟨hf, fun g => ?_⟩
  show signedIn (dual K) (pullAdd hWin _ _ _) = signedIn (dual K) (pullAdd hWin _ _ _)
  congr 1
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) _
  · show value (coverOut v (d.f (pt z))) = value (coverOut v (e.f (pt z)))
    rw [hf (subset_closure ⟨z, hz, rfl⟩)]
  · show -chi (dual K) * (d.projected v).arg z = -chi (dual K) * (e.projected v).arg z
    rw [harg z hz]

end IGBlueprint.Lib.N57_2Fin
