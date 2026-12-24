import IGBlueprint.Lib.N78_XoneDetGap
import IGBlueprint.Lib.N77_2FinMea

/-!
# What determines the tip (78.1, single tips): `DetStep`

`detStep`: the pasts of the two lines at the end of the first part of the traversal of `l` have the same image (`past_sub`, twice), so each earlier point of
one line is a point of the other with the same past (`first_part`), and the capacity is a function of the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_XoneFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (lineArc pk)
open IGBlueprint.Lib.N42_4Fin (Crs Gam crs_of ck ck_mem ck_arc ck_lt ck_of)

variable {B A A' : Curve}

theorem ray_gen (h : Good B A) : (coordinateRay' A).generated := by
  obtain ⟨-, -, hg, -⟩ := Lined.kap (A := A) ⟨_, (cuts_of_ordered h.1).2, h.1.2.1⟩
  exact hg

/-- The trace of the ray is read on the arc of the line. -/
theorem trace_arc (h : Good B A) (h' : Good B A') {s r : ℝ} {x x' : ℝ} (hx : x = ck (clk B A s)) (hx' : x' = ck (clk B A' r))
    (e : lineArc (bl B A).pos '' Icc 0 x ⊆ lineArc (bl B A').pos '' Icc 0 x') :
    (coordinateRay' A).trace s ⊆ (coordinateRay' A').trace r := by
  have pb := (core_of_ordered h.1).lg
  rintro z (rfl | ⟨t, ht, rfl⟩)
  · exact mem_insert _ _
  have h1 : ck (clk B A t) ∈ Icc 0 x := ⟨(ck_mem _).1.le, hx ▸ ck_lt.2.monotone ((clk B A).monotone ht)⟩
  obtain ⟨w, hw, ew⟩ := e (mem_image_of_mem _ h1)
  have hw0 : 0 < w := by
    refine lt_of_le_of_ne hw.1 fun h0 => ?_
    rw [← h0, N29_5Fin.lineArc_zero, ← N29_5Fin.lineArc_zero (f := (bl B A).pos)] at ew
    exact (ck_mem _).1.ne (N29_5Fin.lineArc_injOn pb ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self (ck_mem _)) ew)
  have hw1 : w ∈ Ioo (0 : ℝ) 1 := ⟨hw0, hw.2.trans_lt (hx' ▸ (ck_mem _).2)⟩
  rw [← ck_of hw1, ck_arc, ck_arc] at ew
  refine mem_insert_of_mem _ ⟨(clk B A').symm (N29_5Fin.lt w), ?_, ?_⟩
  · show (clk B A').symm (N29_5Fin.lt w) ≤ r
    refine (clk B A').symm_apply_le.2 (ck_lt.2.le_iff_le.1 ?_)
    rw [ck_of hw1, ← hx']; exact hw.2
  · rw [clk_spec h' _, OrderIso.apply_symm_apply, N29_5Fin.pk_injective ew, ← clk_spec h t]

/-- **What determines the tip.** -/
theorem detStep : DetStep := by
  intro B C hC l hl d A A' h h' hj ht s ⟨u, hsu, hu⟩
  have hv := (hC.1 hl).1.1
  have pb := (core_of_ordered h.1).lg
  have pb' := (core_of_ordered h'.1).lg
  obtain ⟨S, S', K⟩ := crs_of hv pb (h.2.1 l (hC.1 hl))
  obtain ⟨S₁, S₁', K'⟩ := crs_of hv pb' (h'.2.1 l (hC.1 hl))
  obtain ⟨V, hV, f1, t1⟩ := through_gam hv pb K (bal d)
  obtain ⟨V', hV', f1', t1'⟩ := through_gam hv pb' K' (bal d)
  have hfin : ((trv B l A).through (bal d)).finish = Gam l (bl B A).pos V := f1
  have hfin' : ((trv B l A').through (bal d)).finish = Gam l (bl B A').pos V' := f1'
  have htr : Gam l (bl B A).pos '' Icc S V = Gam l (bl B A').pos '' Icc S₁ V' :=
    t1.symm.trans ((congrArg Curve.trace ht).trans t1')
  have hP : pt (pk ((bl B A).pos u)) = pt (lineArc (bl B A).pos V) := by
    rw [hfin, (K.spec hv hV).2] at hu; exact hu
  have hP' : pt (pk ((bl B A).pos u)) = pt (lineArc (bl B A').pos V') := by
    have h1 := hu
    rw [ht, hfin', (K'.spec hv hV').2] at h1; exact h1
  have eV : lineArc (bl B A).pos V = pk ((bl B A).pos u) := (OnePoint.coe_injective hP).symm
  have eV' : lineArc (bl B A').pos V' = pk ((bl B A).pos u) := (OnePoint.coe_injective hP').symm
  have iV : V ∈ Ioo (0 : ℝ) 1 := N29_5Fin.mem_Ioo_of_Diam (K.sub hV) (eV ▸ N29_5Fin.pk_mem _)
  have iV' : V' ∈ Ioo (0 : ℝ) 1 := N29_5Fin.mem_Ioo_of_Diam (K'.sub hV') (eV' ▸ N29_5Fin.pk_mem _)
  have hVu : V = ck u := N29_5Fin.lineArc_injOn pb (K.sub hV) (Ioo_subset_Icc_self (ck_mem u)) (eV.trans (ck_arc _ _).symm)
  have himg : lineArc (bl B A).pos '' Icc 0 V = lineArc (bl B A').pos '' Icc 0 V' :=
    (past_sub hC hl h h' hj K K' hV hV' iV.1 htr).antisymm
      (past_sub hC hl h' h (fun j a b => (hj j a b).symm) K' K hV' hV iV'.1 htr.symm)
  have hx : ck (clk B A s) ∈ Icc 0 V := ⟨(ck_mem _).1.le, hVu ▸ ck_lt.2.monotone hsu⟩
  obtain ⟨w, hw, ew, iw⟩ := first_part iV.1.le iV'.1.le ((N29_5Fin.lineArc_continuousOn pb).mono (Icc_subset_Icc_right iV.2.le))
    ((N29_5Fin.lineArc_continuousOn pb').mono (Icc_subset_Icc_right iV'.2.le))
    ((N29_5Fin.lineArc_injOn pb).mono (Icc_subset_Icc_right iV.2.le))
    ((N29_5Fin.lineArc_injOn pb').mono (Icc_subset_Icc_right iV'.2.le)) himg
    (by rw [N29_5Fin.lineArc_zero, N29_5Fin.lineArc_zero]) hx
  rw [ck_arc] at ew
  have hw1 : w ∈ Ioo (0 : ℝ) 1 := N29_5Fin.mem_Ioo_of_Diam ⟨hw.1, hw.2.trans iV'.2.le⟩ (ew ▸ N29_5Fin.pk_mem _)
  set r := (clk B A').symm (N29_5Fin.lt w) with hr
  have hrw : w = ck (clk B A' r) := by rw [hr, OrderIso.apply_symm_apply, ck_of hw1]
  have hsr : s = r := N27_1.PrefixPath.time_eq_of_trace_eq (ray_gen h) (ray_gen h')
    ((trace_arc h h' rfl hrw iw.symm.subset).antisymm (trace_arc h' h hrw rfl iw.subset))
  rw [← hsr] at hrw
  refine ⟨⟨N29_5Fin.lt V', ?_, ?_⟩, ?_⟩
  · rw [← ck_lt.2.le_iff_le, ← hrw, ck_of iV']; exact hw.2
  · rw [hfin', (K'.spec hv hV').2, N77_5Second.arc_mid iV']
  · rw [hrw, ck_arc] at ew
    exact N29_5Fin.pk_injective ew

end IGBlueprint.Lib.N78_XoneFin
