import IGBlueprint.Lib.N78_MvoExt
import IGBlueprint.Lib.N78_MvpTip
import InteractingSLE.Spec.ZhanGT4.A2ImgEndTrace

/-!
# Node 78.1, `TipStep`: the last piece of a path and its two banks

The path `η` of a stage is in the half plane from the time `S > 0` to the time `T`. Seen from the time `S`, the piece after `S` is a simple slit (`arc_hull`).
`tail_banks`: the map at the time `T` shows this piece on two real intervals which meet at the tip.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mvo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N27_4Fin (zipMap zip_eq zip_plate)
open IGBlueprint.Lib.N78_Kmv (drv conn_open)
open IGBlueprint.Lib.N78_Mvp (drv_c drv_z zip_fwd tip_zero)
open QuantumZipper (fwdHull fwdMap fwdMapInv Hbar)
open QuantumZipper.RS (shiftDrive)

local notation "QH" => QuantumZipper.H

variable {w : Word} {a : Stage} {S T : ℝ≥0} {y : ℝ → ℂ}

/-- The last piece `y` of the path of `a`, from the time `S` to the time `T`. -/
structure Tail (w : Word) (a : Stage) (S T : ℝ≥0) (y : ℝ → ℂ) : Prop where
  facts : Facts w a
  reg : Reg w a
  pos : 0 < S
  lt : S < T
  life : (T : ℝ≥0∞) < a.life
  cont : ContinuousOn y (Icc 0 1)
  inj : InjOn y (Icc 0 1)
  zero : y 0 = a.η S
  img : y '' Icc 0 1 = a.η '' Icc S T
  up : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ QH

namespace Tail

variable (P : Tail w a S T y)
include P

theorem lifeS : (S : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 P.lt).trans P.life

theorem time {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : ∃ v ∈ Ioc S T, y u = a.η v := by
  have hu' := Ioc_subset_Icc_self hu
  obtain ⟨v, hv, he⟩ := P.img.subset (mem_image_of_mem y hu')
  refine ⟨v, ⟨lt_of_le_of_ne hv.1 fun h => ?_, hv.2⟩, he.symm⟩
  rw [← h, ← P.zero] at he
  exact hu.1.ne (P.inj (by simp) hu' he)

theorem back {v : ℝ≥0} (hv : v ∈ Ioc S T) : ∃ u ∈ Ioc (0 : ℝ) 1, y u = a.η v := by
  obtain ⟨u, hu, he⟩ := P.img.symm.subset (mem_image_of_mem a.η (Ioc_subset_Icc_self hv))
  refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun h => ?_, hu.2⟩, he⟩
  rw [← h, P.zero] at he
  exact hv.1.ne (P.reg.inj P.lifeS.le ((ENNReal.coe_le_coe.2 hv.2).trans P.life.le) he)

/-- After the time `S` the path is off the hull of `S`. -/
theorem off {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : y u ∈ QH \ fwdHull (drv a) S := by
  obtain ⟨v, hv, he⟩ := P.time hu
  have h := P.up u (Ioc_subset_Icc_self hu)
  refine ⟨h, ?_⟩
  rw [he] at h ⊢
  exact N79_1Rul.Lau.later_off P.reg hv.1 ((ENNReal.coe_le_coe.2 hv.2).trans P.life.le) h

omit P in
/-- The path up to a time is in the hull. -/
theorem in_hull (hF : Facts w a) {t v : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hv : v ≤ t) (h : a.η v ∈ QH) : a.η v ∈ fwdHull (drv a) t := by
  have h1 := N10_4Fin.hull_fill hF.gen ht
  exact h1.symm.subset ⟨h, .inl (subset_closure ⟨v, ⟨bot_le, hv⟩, rfl⟩)⟩

/-- The piece seen from the time `S`. -/
def arc (a : Stage) (S : ℝ≥0) (y : ℝ → ℂ) (u : ℝ) : ℂ := if u = 0 then 0 else fwdMap (drv a) S (y u)

omit P in
theorem arc_zero : arc a S y 0 = 0 := by unfold arc; rw [ite_eq_left rfl]

omit P in
theorem arc_pos {u : ℝ} (hu : 0 < u) : arc a S y u = fwdMap (drv a) S (y u) := by unfold arc; rw [ite_eq_right hu.ne']

theorem arc_up : ∀ u ∈ Ioc (0 : ℝ) 1, arc a S y u ∈ QH := fun u hu => by
  rw [arc_pos hu.1]
  exact QuantumZipper.FwdHolo.mapsTo_fwdMap (drv_c P.reg) S.coe_nonneg (P.off hu)

/-- The map of the time `S` brings the piece back. -/
theorem zip_arc : ∀ u ∈ Icc (0 : ℝ) 1, zipMap a S (arc a S y u) = y u := fun u hu => by
  rcases hu.1.eq_or_lt with h | h
  · rw [← h, arc_zero, N79_1Rul.Lau.zip_tip P.reg P.pos P.lifeS.le, P.zero]
  · rw [arc_pos h, zip_fwd P.reg P.lifeS.le (P.off ⟨h, hu.2⟩)]

theorem arc_inj : InjOn (arc a S y) (Icc 0 1) := fun u hu v hv h => P.inj hu hv (by rw [← P.zip_arc u hu, ← P.zip_arc v hv, h])

theorem arc_cont : ContinuousOn (arc a S y) (Icc 0 1) := by
  have hW := drv_c P.reg
  intro u hu
  rcases hu.1.eq_or_lt with h | h
  · subst h
    rw [← Ioc_insert_left (zero_le_one' ℝ), continuousWithinAt_insert_self]
    show Tendsto _ _ _
    rw [arc_zero]
    have h1 : Tendsto y (𝓝[Ioc 0 1] 0) (𝓝[QH \ fwdHull (drv a) S] (a.η S)) :=
      tendsto_nhdsWithin_iff.2 ⟨by rw [← P.zero]; exact (P.cont 0 (by simp)).tendsto.mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self),
        eventually_mem_nhdsWithin.mono fun v hv => P.off hv⟩
    exact ((tip_zero P.reg P.pos P.lifeS.le).comp h1).congr' (eventually_mem_nhdsWithin.mono fun v hv => (arc_pos hv.1).symm)
  · have h1 := (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW S.coe_nonneg).continuousOn.continuousAt
      ((QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW S.coe_nonneg).mem_nhds (P.off ⟨h, hu.2⟩))
    refine (h1.comp_continuousWithinAt (P.cont u hu)).congr_of_eventuallyEq ?_ (arc_pos h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with v hv using arc_pos hv

/-- **The hull of the last piece, seen from the time `S`, is the arc.** -/
theorem arc_hull : fwdHull (shiftDrive (drv a) S) (T - S : ℝ) = arc a S y '' Ioc 0 1 := by
  have hW := drv_c P.reg
  have hW0 := drv_z P.reg
  have hr : (0 : ℝ) ≤ T - S := sub_nonneg.2 (NNReal.coe_le_coe.2 P.lt.le)
  have key : ∀ {v : ℂ}, v ∈ QH → (fwdMapInv (drv a) S v ∈ fwdHull (drv a) T ↔ v ∈ fwdHull (shiftDrive (drv a) S) (T - S : ℝ)) := fun {v} hv => by
    have h := InteractingSLE.ZhanGT4.A2ImgEnd.mem_fwdHull_add_iff hW hW0 S.coe_nonneg hr hv
    rwa [add_sub_cancel] at h
  have hz : ∀ {v : ℂ}, v ∈ QH → zipMap a S v = fwdMapInv (drv a) S v := fun {v} hv => zip_eq P.reg P.lifeS.le hv
  refine Subset.antisymm (fun v hv => ?_) ?_
  · by_contra hn
    have hvH : v ∈ QH := hv.1
    have hc := slit_conn P.arc_cont P.arc_inj arc_zero P.arc_up
    have hK : IsPreconnected (fwdMapInv (drv a) S '' (QH \ arc a S y '' Ioc 0 1)) :=
      hc.image _ ((QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 S.coe_nonneg).continuousOn.mono sdiff_subset)
    have hoff : fwdMapInv (drv a) S '' (QH \ arc a S y '' Ioc 0 1) ⊆ N4_5L.offAt a T := by
      rw [N4_5ZP.offAt_eq, ENNReal.toNNReal_coe]
      rintro _ ⟨z, hz1, rfl⟩
      have h1 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 S.coe_nonneg hz1.1
      refine ⟨h1.1, ?_⟩
      rintro ⟨r, hr1, he⟩
      rcases le_or_gt r S with h2 | h2
      · exact h1.2 (he ▸ in_hull P.facts P.lifeS h2 (he.symm ▸ h1.1))
      · obtain ⟨u, hu, hu'⟩ := P.back ⟨h2, hr1.2⟩
        refine hz1.2 ⟨u, hu, ?_⟩
        rw [arc_pos hu.1, hu', he]
        exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 S.coe_nonneg hz1.1
    have hI : Complex.I ∈ QH := by show 0 < Complex.I.im; simp
    have h2 := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 T.coe_nonneg hI
    have h3 : fwdMapInv (drv a) T Complex.I ∈ fwdMapInv (drv a) S '' (QH \ arc a S y '' Ioc 0 1) := by
      have h4 := QuantumZipper.RS.fwdMapInv_add_shift hW hW0 S.coe_nonneg hr hI
      rw [add_sub_cancel] at h4
      refine ⟨_, ⟨QuantumZipper.RS.fwdMapInv_mem_H (QuantumZipper.RS.continuous_shiftDrive hW S) (QuantumZipper.RS.shiftDrive_zero _ _) hr hI, ?_⟩, h4.symm⟩
      rintro ⟨u, hu, he⟩
      obtain ⟨r, hr1, hr2⟩ := P.time hu
      have h5 := P.zip_arc u (Ioc_subset_Icc_self hu)
      rw [hz (P.arc_up u hu), he, ← h4, hr2] at h5
      exact h2.2 (h5 ▸ in_hull P.facts P.life hr1.2 (h5 ▸ h2.1))
    exact conn_open P.facts P.life hK hoff h3 h2.2 (mem_image_of_mem _ ⟨hvH, hn⟩) ((key hvH).2 hv)
  · rintro _ ⟨u, hu, rfl⟩
    refine (key (P.arc_up u hu)).1 ?_
    rw [← hz (P.arc_up u hu), P.zip_arc u (Ioc_subset_Icc_self hu)]
    obtain ⟨r, hr1, hr2⟩ := P.time hu
    have h := P.up u (Ioc_subset_Icc_self hu)
    rw [hr2] at h ⊢
    exact in_hull P.facts P.life hr1.2 h

/-- **The two banks of the last piece**, in the map of the time `T`. -/
theorem tail_banks : ∃ l m : ℝ → ℝ, ContinuousOn l (Icc 0 1) ∧ ContinuousOn m (Icc 0 1) ∧ StrictMonoOn l (Icc 0 1) ∧ StrictAntiOn m (Icc 0 1) ∧
    l 1 = 0 ∧ m 1 = 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1, zipMap a T (l u) = y u ∧ zipMap a T (m u) = y u := by
  have hW := drv_c P.reg
  have hW0 := drv_z P.reg
  have hWs := QuantumZipper.RS.continuous_shiftDrive hW S
  have hWs0 := QuantumZipper.RS.shiftDrive_zero (drv a) S
  have hr : (0 : ℝ) < T - S := sub_pos.2 (NNReal.coe_lt_coe.2 P.lt)
  obtain ⟨F, l, m, f1, f2, l1, m1, l2, m2, l3, m3, h⟩ := banks hWs hWs0 hr P.arc_cont P.arc_inj arc_zero P.arc_up P.arc_hull
  have hP := zip_plate P.reg (P.pos.trans P.lt) P.life.le
  have hQ := zip_plate P.reg P.pos P.lifeS.le
  have hcl : closure QH = Hbar := Complex.closure_setOfPred_lt_im 0
  have hFH : MapsTo F QH QH := fun z hz => by rw [f2 hz]; exact QuantumZipper.RS.fwdMapInv_mem_H hWs hWs0 hr.le hz
  have hFb : MapsTo F Hbar Hbar := by
    rw [← hcl]; exact hFH.closure_of_continuousOn (by rw [hcl]; exact f1)
  have e : EqOn (zipMap a T) (fun z => zipMap a S (F z)) Hbar := by
    refine EqOn.of_subset_closure (s := QH) (fun z hz => ?_) hP.cont (hQ.cont.comp f1 hFb) QuantumZipper.H_subset_Hbar hcl.symm.subset
    have h4 := QuantumZipper.RS.fwdMapInv_add_shift hW hW0 S.coe_nonneg hr.le hz
    rw [add_sub_cancel] at h4
    show _ = zipMap a S (F z)
    rw [zip_eq P.reg P.life.le hz, zip_eq P.reg P.lifeS.le (hFH hz), f2 hz]
    exact h4
  have hre : ∀ x : ℝ, (x : ℂ) ∈ Hbar := fun x => by show 0 ≤ (x : ℂ).im; simp
  exact ⟨l, m, l1, m1, l2, m2, l3, m3, fun u hu => ⟨by rw [e (hre _)]; show zipMap a S (F (l u)) = _; rw [(h u hu).1, P.zip_arc u hu],
    by rw [e (hre _)]; show zipMap a S (F (m u)) = _; rw [(h u hu).2, P.zip_arc u hu]⟩⟩

end Tail

end IGBlueprint.Lib.N78_Mvo
