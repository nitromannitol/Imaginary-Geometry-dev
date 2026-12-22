import IGBlueprint.Lib.N40_3FinPerMrk
import IGBlueprint.Lib.N40_3FinPerNul
import IGBlueprint.Lib.N40_3FinPerRun

/-!
# Node 40.3: the places of the marks of a run

`run_marks`: almost surely, for every time `s` after the last change there are a time `r < s` and a finite set `Q` without the
point of the ray at the time `s`, such that at every collision in `(r, s]` the marks away from the tip are at points of `Q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem radC_mem)
open IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N23_1Fin (ForceEq)
open IGBlueprint.Lib.N28_2P10 (Zero)
open IGBlueprint.Lib.N20_0 (exteriorTipM)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ} {g : PlaneField}
  {c : HeldRay} {x : St × DiskField}

/-- The triples with a mark which stays at the tip or has no integral. -/
def colZ (S : List (ℝ × ℤ)) : Set (St × DiskPair) :=
  ⋃ i : Fin S.length, ⋃ n : ℕ, {x | noCollisionTime (gpd S (radC x.2.1) i) n}ᶜ

theorem nul_col (hp : p.sector K) (hs : N40_2Rep.Stage p S j θ) : Nul3 p S j (colZ S) := by
  refine ⟨MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun n => MeasurableSet.compl ?_, fun y ⟨e, hy⟩ => ?_⟩
  · have m0 : Measurable fun z : (St × DiskPair) × ℝ≥0 => gpd S (radC z.1.2.1) i z.2 :=
      ((measurable_atRV (d := fun z : (St × DiskPair) × ℝ≥0 => z.1.2.1) measurable_fst.snd.fst
        measurable_snd i).add_const _).sub
        (measurable_atRW (d := fun z : (St × DiskPair) × ℝ≥0 => z.1.2.1) measurable_fst.snd.fst measurable_snd)
    exact measurableSet_setOfPred.2 (N21_1Pair.measurable_noCollisionTime_at
      (g := fun x : St × DiskPair => gpd S (radC x.2.1) i) m0 measurable_const)
  · filter_upwards [ae_sol hp hs hy] with x ⟨h1, B, h2⟩ hx
    simp only [colZ, mem_iUnion] at hx
    obtain ⟨i, n, hx⟩ := hx
    refine hx ?_
    show noCollisionTime (gpd S (radC x.1) i) n
    rw [radC_of_mem h1.reg.cont]
    obtain ⟨k, hk, -⟩ := gap_wd hy x.1 0 i
    have hkg : x.1.gap y.2.2.2.2 k = gpd S x.1 i := funext fun u => by
      obtain ⟨k', hk', hg⟩ := gap_wd hy x.1 u i
      rw [show k = k' from Fin.ext (hk.trans hk'.symm)]; exact hg
    rw [← hkg]
    exact ((h2.2 (n : ℝ≥0) (by rw [h1.reg.life]; exact le_top)).2.2.1 k).1

/-- The marks at a later time are ordered. -/
theorem gpd_ord (h : Inv F p g S j θ c x) (hs : N40_2Rep.Stage p S j θ) (t : ℝ≥0) :
    (∀ i i' : Fin S.length, i ≤ i' → gpd S (rd F x) i t ≤ gpd S (rd F x) i' t) ∧
      ∀ i, gpd S (rd F x) i t ∈ Icc 0 (2 * π) := by
  have h1 := (ordered_wd_iff _ _).1 (N40_3Fin.Inv.later h hs t).ord
  exact ⟨fun i i' hi => h1.1 (i, i') hi, h1.2⟩

/-- **All marks follow the equation of the forces.** -/
theorem Inv.force (h : Inv F p g S j θ c x) (hs : N40_2Rep.Stage p S j θ)
    (h1 : ((x.1, ((rd F x, x.2) : DiskPair)) : St × DiskPair) ∉ eqnZ S)
    (h2 : ((x.1, ((rd F x, x.2) : DiskPair)) : St × DiskPair) ∉ colZ S) (i : Fin S.length) :
    ForceEq (c.e.inward x.1.2.2.1).W (gpd S (rd F x) i) := by
  set d := rd F x with hd
  have hc : d ∈ N21_3.Cset := h.ok.frm.reg.cont
  have hr : radC d = d := radC_of_mem hc
  have hgc : Continuous (gpd S d i) := ((hc.2 i).add continuous_const).sub hc.1
  have hn : ∀ t, noCollisionTime (gpd S d i) t := fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    refine noCollision_mono hn ?_
    by_contra h3
    refine h2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨n, ?_⟩⟩)
    show ¬ noCollisionTime (gpd S (radC d) i) n
    rwa [hr]
  have hci := OneRad.continuous_cotInt hgc hn
  have hF : ForceEq d.W (gpd S d i) := by
    refine ⟨hgc, fun t => (gpd_ord h hs t).2 i, hn, fun t => ?_⟩
    have h3 : d.V i t = d.V i 0 + cotInt (gpd S d i) t := by
      refine dense_rat.induction_on (p := fun t => d.V i t = d.V i 0 + cotInt (gpd S d i) t) t
        (isClosed_eq (hc.2 i) (continuous_const.add hci)) fun s => ?_
      by_cases hs0 : 0 ≤ s
      · by_contra h4
        refine h1 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨(0, s), le_rfl, hs0⟩, ?_⟩⟩)
        show ¬ ((radC d).V i (s : ℝ).toNNReal - (radC d).V i ((0 : ℚ) : ℝ).toNNReal =
          ∫ u in ((0 : ℚ) : ℝ)..s, Real.cot (gpd S (radC d) i u.toNNReal / 2))
        rw [hr, Rat.cast_zero, Real.toNNReal_zero]
        intro h5
        refine h4 ?_
        unfold cotInt
        rw [Real.coe_toNNReal _ (by exact_mod_cast hs0)]
        linarith
      · rw [Real.toNNReal_of_nonpos (by exact_mod_cast (not_le.1 hs0).le)]
        simp [cotInt]
    unfold gpd at h3 ⊢
    linarith
  refine forceEq_const hF (c := (c.e.inward x.1.2.2.1).W 0 - d.W 0) fun t => ?_
  have h4 := h.driver t
  have h5 := h.driver 0
  rw [NNReal.coe_zero, add_zero] at h5
  simp only [PlaneRay.inward, NNReal.coe_zero, add_zero, sub_self, sub_zero]
  rw [h4, h5]; ring

/-- The gap of the source. -/
theorem gpd_src (h : Inv F p g S j θ c x) (hs : N40_2Rep.Stage p S j θ) :
    ∃ i₀ : Fin S.length, gpd S (rd F x) i₀ = gapOf c.e x.1.2.2.1 := by
  obtain ⟨hj, h1⟩ := List.getElem?_eq_some_iff.1 hs.shp.src
  refine ⟨⟨j, hj⟩, funext fun t => ?_⟩
  have h2 : S.get ⟨j, hj⟩ = (p.ρ, 1) := h1
  unfold gpd gapOf
  rw [N40_3Fin.Inv.gapX h t, h2]
  push_cast; ring

/-- **The marks away from the tip are at finitely many old points.** -/
theorem run_marks (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).stages ≠ [] → ∀ s, (∀ i ∈ (runF F u p x.rep).stages, i.2 < s) →
      ∃ r < s, ∃ Q : Set ℂ, Q.Finite ∧ (runF F u p x.rep).e.η s ∉ Q ∧ ∀ τ ∈ Ioc r s, Zero (runF F u p x.rep).e τ →
        ∀ k, ((runF F u p x.rep).marks τ).gap k ∈ Ioo 0 (2 * π) →
          N24_3Fin.F ((runF F u p x.rep).e.trace τ) (cis (((runF F u p x.rep).marks τ).v k)) ∈ Q := by
  obtain ⟨κ, hκ, W, hW, hE⟩ := run_ends hp hF hu
  let C (k : κ) (q : ℚ) := fun x : St × DiskPair =>
    ((ctS (W k).S (W k).j (st q x.1) x.1 (radC x.2.1), ctD p (st q x.1) x.2) : St × DiskPair)
  have k1 : ∀ᵐ x ∂wpField p.r, ∀ (k : κ), (∀ q : ℚ,
      C k q (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ locZ (W k).S (W k).j) ∧
      (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ eqnZ (W k).S ∧
      (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ colZ (W k).S := by
    refine ae_all_iff.2 fun k => (ae_all_iff.2 fun q => ?_).and (?_ : ∀ᵐ x ∂wpField p.r, _ ∧ _)
    · exact hW k _ (read_null hF hp (W k).stage ((cutm_time hp (W k).stage (measurable_st q)).null _
        (nul_loc hp (W k).stage)))
    · exact (hW k _ (read_null hF hp (W k).stage (nul_eqn hp (W k).stage))).and
        (hW k _ (read_null hF hp (W k).stage (nul_col hp (W k).stage)))
  filter_upwards [k1, hE, ae_fl hp hF hu] with x a1 a3 a5 hne s hs
  obtain ⟨⟨k, hkE⟩, a3⟩ := a3
  obtain ⟨hI, hL⟩ := a3 k hkE
  obtain ⟨b1, b2, b3⟩ := a1 k
  set c := runF F u p x.rep with hc
  have hgp := goodPlane_of_nice a5.gen a5.ne a5.nice
  have hst := (W k).stage
  set S := (W k).S
  set j := (W k).j
  set y := ((W k).X x).1 with hy
  set d := rd F ((W k).X x) with hd
  have hdc : d ∈ N21_3.Cset := hI.ok.frm.reg.cont
  obtain ⟨i₀, hi₀, hi₀'⟩ := hL (hI.stages ▸ hne)
  have hys : y.2.2.1 < s := by rw [← hi₀']; exact hs i₀ (hI.stages ▸ hi₀)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hys
  set v : ℝ≥0 := st q y with hv
  have hvq : y.2.2.1 + (v : ℝ) = q := by
    rw [hv]; unfold st; rw [Real.coe_toNNReal _ (by linarith)]; ring
  have hv0 : 0 < v := by rw [← NNReal.coe_pos]; linarith
  have hlat := N40_3Fin.Inv.later hI hst v
  set z := ctS S j v y d with hz
  have hzq : z.2.2.1 = q := hvq
  have hzw : z.2.2.2.2 = wd S (d.W v) fun i => d.V i v := rfl
  have hzg : ∀ i, gpS S z.2.2.2.2 i = gpd S d i v := fun i => gpS_wd _ _ i
  have hzp : ∀ i : Fin S.length, pl z.2.2.2.2 i = d.V i v := fun i => pl_wd _ _ i.2
  refine ⟨q, hq2, (fun i : Fin S.length => ploc c.e q (d.V i v)) '' {i | gpd S d i v ∈ Ioo 0 (2 * π)}, toFinite _, ?_, ?_⟩
  · rintro ⟨i, hi, he⟩
    refine b1 q (mem_iUnion.2 ⟨i, ?_, fun M => ?_, fun h0 => ?_⟩)
    · show gpS S (ctS S j v y (radC d)).2.2.2.2 i ∈ Ioo 0 (2 * π)
      rw [radC_of_mem hdc, hzg]; exact hi
    · show avo ((ctS S j v y (radC d)).2.2.1 - (M + 1)) (ctS S j v y (radC d)).2.2.1 (exteriorTipM (ctS S j v y (radC d)).1)
      rw [radC_of_mem hdc]
      rw [avo_congr fun t ht => hlat.tip_eq ht, avo_iff (continuous_eta hgp) (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])]
      exact fun t _ => hgp.ne t
    · obtain ⟨M, hM⟩ := exists_nat_ge (s - q)
      have h1 : avo z.2.2.1 (z.2.2.1 + (M + 1)) fun t => (extC j z (radC (d.rest v))).2.2 t - locR z i := by
        have := h0 M
        change avo (ctS S j v y (radC d)).2.2.1 ((ctS S j v y (radC d)).2.2.1 + (M + 1))
          (fun t => (extC j (ctS S j v y (radC d)) (radC ((radC d).rest v))).2.2 t - locR (ctS S j v y (radC d)) i) at this
        rwa [radC_of_mem hdc] at this
      have hrc : d.rest v ∈ N21_3.Cset :=
        ⟨hdc.1.comp (continuous_const.add continuous_id), fun i => (hdc.2 i).comp (continuous_const.add continuous_id)⟩
      have hU : extU z (d.rest v) = c.e.U := by
        funext t
        unfold extU
        split_ifs with ht
        · rw [hlat.U, min_eq_left ht.le]
        · have h2 : ((t - z.2.2.1).toNNReal : ℝ) = t - z.2.2.1 := Real.coe_toNNReal _ (by linarith)
          show -d.W (v + (t - z.2.2.1).toNNReal) = _
          rw [← hI.driver, NNReal.coe_add, h2, ← add_assoc, show y.2.2.1 + (v : ℝ) = z.2.2.1 from rfl, add_sub_cancel]
      have hη : (extC j z (radC (d.rest v))).2.2 = c.e.η := by
        rw [radC_of_mem hrc]
        show exteriorTipM (extU z (d.rest v)) = _
        rw [hU]
        exact N20_0.exteriorTipM_eq_generated hgp.gen
      rw [hη, avo_iff (show Continuous fun t => c.e.η t - locR z i from (continuous_eta hgp).sub continuous_const) (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])] at h1
      refine h1 s ⟨by rw [hzq]; exact hq2.le, by rw [hzq]; linarith⟩ ?_
      rw [locR_eq hlat i, hzp, hzq, sub_eq_zero]
      exact he.symm
  · intro τ hτ hZ k' hk'
    obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, y.2.2.1 + (t : ℝ) = τ := ⟨(τ - y.2.2.1).toNNReal, by
      rw [Real.coe_toNNReal _ (by linarith [hτ.1])]; ring⟩
    subst ht
    have hvt : v ≤ t := by rw [← NNReal.coe_le_coe]; linarith [hτ.1]
    have hmk : c.marks (y.2.2.1 + t) = wd S (d.W t) fun i => d.V i t := by
      rw [hI.marks, atCut_eq_wd hI.held.shp]
    obtain ⟨i, -, h2, h3⟩ := gap_gpS (S := S) (a := c.marks (y.2.2.1 + t)) (by rw [hmk]; exact shape_wd _ _) k'
    rw [h2, hmk, gpS_wd] at hk'
    have h3 : (c.marks (y.2.2.1 + t)).v k' = d.V i t := h3.trans (by rw [hmk]; exact pl_wd _ _ i.2)
    have hF1 := N40_3Fin.Inv.force hI hst b2 b3 i
    obtain ⟨i₁, hi₁⟩ := gpd_src hI hst
    have hord : (∀ t, gapOf c.e y.2.2.1 t ≤ gpd S d i t) ∨ ∀ t, gpd S d i t ≤ gapOf c.e y.2.2.1 t := by
      rw [← hi₁]
      rcases le_total i₁ i with h4 | h4
      · exact Or.inl fun t => (gpd_ord hI hst t).1 _ _ h4
      · exact Or.inr fun t => (gpd_ord hI hst t).1 _ _ h4
    have hin := unmerged hgp hF1 hord hZ hk'
    have hloc := loc_const hgp.gen hF1 hvt fun u hu => hin u ⟨hv0.trans_le hu.1, hu.2⟩
    have hcis : ∀ u : ℝ≥0, cis ((c.e.inward y.2.2.1).W u + gpd S d i u) = cis (d.V i u) := fun u => by
      have h5 := N40_2Rep.cis_inward (y := y) (e := c.e) (d := d) hI.driver u
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
      have h6 : (c.e.inward y.2.2.1).W u = d.W u - 2 * π * m := by
        have h7 : (d.W u : ℂ) = (c.e.inward y.2.2.1).W u + 2 * π * m :=
          mul_right_cancel₀ Complex.I_ne_zero (hm.trans (by ring))
        have h8 : d.W u = (c.e.inward y.2.2.1).W u + 2 * π * m := by exact_mod_cast h7
        linarith
      rw [h6, show d.W u - 2 * π * m + gpd S d i u = d.V i u + 2 * π * (((S.get i).2 - m : ℤ) : ℝ) by
        unfold gpd; push_cast; ring, cis_add_turn]
    rw [hcis, hcis, hvq] at hloc
    refine ⟨i, hin v ⟨hv0, hvt⟩, ?_⟩
    rw [h3, ← N27_3Fin.inv_eq (hgp.gen _) le_rfl]
    exact congrArg value hloc.symm

end IGBlueprint.Lib.N40_3Fin
