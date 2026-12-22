import IGBlueprint.Lib.N49_2FinCvd

/-!
# Node 49.2, step `CovStep`: the branches do not depend on the chart at the root

The branch to `bk x v`, turned by its start angle, has with its turned field the law of the kernel at the word `os s 0 0 K` for each `x`
(`law_norm`), the turned field does not depend on `x` (`nd_eq`), and under this kernel the path is a function of the field (`rd_norm`).
So the turned paths for `x` and for `0` are equal.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open _root_.IGBlueprint.Lib.N21_3 (Cset measurableSet_Cset)
open IGBlueprint.Lib.N36_2Fin.Rad (rot meas_rot rot_rot ds)
open IGBlueprint.Lib.N49_1Fin (ow)

variable {K x α : ℝ} {s : Side} {v : ℂ}

theorem os_norm (s : Side) (α K : ℝ) : os s α (-(2 * α)) K = os s 0 0 K := by
  unfold os ow vs; congr 1 <;> ring

/-- The turned pair. -/
def ph (K : ℝ) (s : Side) (α : ℝ) (z : DiskPair) : DiskPair :=
  (km' (ix s) (-(2 * α)) z.1, rot (- -(2 * α)) (chi K * -(2 * α)) z.2)

theorem meas_ph (K : ℝ) (s : Side) (α : ℝ) : Measurable (ph K s α) :=
  ((measurable_km' _ _).comp measurable_fst).prodMk ((meas_rot _ _).comp measurable_snd)

/-- The turned path read from the turned field. -/
def rdp (K : ℝ) (s : Side) (α : ℝ) (h : DiskField) : Radial :=
  km' (ix s) (-(2 * α)) (jointDisk K 0 ((rK K, rc α K s), rot (-(2 * α)) (-(chi K * -(2 * α))) h))

theorem meas_rdp (hK : 0 < K) (s : Side) (α : ℝ) : Measurable (rdp K s α) :=
  (measurable_km' _ _).comp ((jointDisk_spec (K := K) (b := 0) hK).1.comp (measurable_const.prodMk (meas_rot _ _)))

/-- The path is the one which is read from the field. -/
def Rdn (K : ℝ) (s : Side) (α : ℝ) (z : DiskPair) : Prop := z.1 ∈ Cset ∧ rdp K s α z.2 ∈ Cset ∧
  ∀ n, z.1.W (ds n) = (rdp K s α z.2).W (ds n) ∧ z.1.V 0 (ds n) = (rdp K s α z.2).V 0 (ds n)

theorem Rdn.all {z : DiskPair} (h : Rdn K s α z) (t : ℝ≥0) : z.1.W t = (rdp K s α z.2).W t ∧ z.1.V 0 t = (rdp K s α z.2).V 0 t := by
  obtain ⟨h1, h2, h3⟩ := h
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  exact ⟨congrFun (Continuous.ext_on hd h1.1 h2.1 (by rintro _ ⟨n, rfl⟩; exact (h3 n).1)) t,
    congrFun (Continuous.ext_on hd (h1.2 0) (h2.2 0) (by rintro _ ⟨n, rfl⟩; exact (h3 n).2)) t⟩

theorem meas_rdn (hK : 0 < K) (s : Side) (α : ℝ) : MeasurableSet {z | Rdn K s α z} := by
  have h1 : Measurable fun z : DiskPair => rdp K s α z.2 := (meas_rdp hK s α).comp measurable_snd
  have h2 : Measurable fun z : DiskPair => z.1 := measurable_fst
  refine (h2 measurableSet_Cset).inter ((h1 measurableSet_Cset).inter ?_)
  have : {z : DiskPair | ∀ n, z.1.W (ds n) = (rdp K s α z.2).W (ds n) ∧ z.1.V 0 (ds n) = (rdp K s α z.2).V 0 (ds n)} =
      ⋂ n, {z | z.1.W (ds n) = (rdp K s α z.2).W (ds n) ∧ z.1.V 0 (ds n) = (rdp K s α z.2).V 0 (ds n)} := by
    ext z; simp only [mem_iInter]; rfl
  show MeasurableSet {z : DiskPair | ∀ n, _ ∧ _}
  rw [this]
  exact MeasurableSet.iInter fun n => (measurableSet_eq_fun ((N35_2Fin.measurable_W _).comp h2) ((N35_2Fin.measurable_W _).comp h1)).inter
    (measurableSet_eq_fun ((N35_2Fin.measurable_V 0 _).comp h2) ((N35_2Fin.measurable_V 0 _).comp h1))

/-- **The path is a function of the field** under the kernel at the word with one mark. -/
theorem rd_norm (hK : narrow K) (h : (rc α K s).legal) : ∀ᵐ z ∂diskK K 0 (oK K) (os s 0 0 K), Rdn K s α z := by
  have hK0 : 0 < K := by linarith [hK.1]
  rw [← os_norm s α K, ker_rc hK h.1]
  refine (ae_map_iff (meas_ph K s α).aemeasurable (meas_rdn hK0 s α)).2 ?_
  have h1 := ((jointDisk_spec (K := K) (b := 0) hK0).2 (rK K) (rc α K s) h).2
  have h2 : ∀ᵐ z ∂diskK K 0 (rK K) (rc α K s), z.1 ∈ Cset := by
    have h3 := ((RepDisk.diskKernels_diskK (b := 0) (C := rK K) hK0).2 _ h.1).1.1
    have h4 := RepDisk.ae_cont (q := K) (μ := 0 / Real.sqrt K) hK0 h.1
    rw [← h3] at h4
    exact ae_of_ae_map measurable_fst.aemeasurable h4
  filter_upwards [h1, h2] with z hz hc
  have e : rdp K s α (ph K s α z).2 = km' (ix s) (-(2 * α)) z.1 := by
    show km' _ _ (jointDisk K 0 (_, rot (-(2 * α)) (-(chi K * -(2 * α))) (rot (- -(2 * α)) (chi K * -(2 * α)) z.2))) = _
    rw [rot_rot]; exact congrArg _ hz
  have hc' : km' (ix s) (-(2 * α)) z.1 ∈ Cset := by rw [km'_eq hc]; exact cont_km hc
  show km' (ix s) (-(2 * α)) z.1 ∈ Cset ∧ rdp K s α (ph K s α z).2 ∈ Cset ∧ _
  rw [e]
  exact ⟨hc', hc', fun n => ⟨rfl, rfl⟩⟩

theorem nd_ph (K x : ℝ) (v : ℂ) (h : HField) : rot (- -(2 * (bk x v).arg)) (chi K * -(2 * (bk x v).arg))
    (diskTargetField K (bk x v) (rootSigned K x h)) = nd K x v h := by unfold nd; rw [neg_neg]

/-- **The law of the turned pair.** -/
theorem law_norm (h35 : Open35_3) (hK : narrow K) (x : ℝ) (hv : v ∈ H) : HasLawOn (s.rootLaw K)
    (fun h => ph K s (bk x v).arg (RR K s (bk x v) (rootSigned K x h), diskTargetField K (bk x v) (rootSigned K x h)))
    (diskK K 0 (oK K) (os s 0 0 K)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hq := bk_mem hv x
  have h1 := pairR_law h35 hK s hq
  have h2 := law_root (s := s) hK0 x
  rw [rk_const hK s hq] at h1
  rw [← h2.2] at h1
  have h3 := h1.1.comp_aemeasurable h2.1
  refine ⟨(meas_ph K s _).comp_aemeasurable h3, ?_⟩
  have e1 : (s.rootLaw K).map (fun h => (RR K s (bk x v) (rootSigned K x h), diskTargetField K (bk x v) (rootSigned K x h))) =
      diskK K 0 (rK K) (rc (bk x v).arg K s) := by
    rw [← h1.2, AEMeasurable.map_map_of_aemeasurable h1.1 h2.1]; rfl
  rw [← os_norm s (bk x v).arg K, ker_rc hK (legalR h35 hK s hq).1, ← e1]
  exact (AEMeasurable.map_map_of_aemeasurable (meas_ph K s (bk x v).arg).aemeasurable h3).symm

/-- **The turned paths are equal.** -/
theorem tn_ae (h35 : Open35_3) (hK : narrow K) (x : ℝ) (hv : v ∈ H) : ∀ᵐ h ∂s.rootLaw K,
    Tn (ix s) (2 * (bk x v).arg) (2 * (bk 0 v).arg) (RR K s (bk x v) (rootSigned K x h)) (RR K s (bk 0 v) (rootSigned K 0 h)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hq := bk_mem hv x
  have hq0 := bk_mem hv 0
  have h1 := rd_norm (α := (bk 0 v).arg) hK (legalR h35 hK s hq0)
  have hl := law_norm (s := s) h35 hK x hv
  rw [← hl.2] at h1
  have F : ∀ y, ∀ᵐ h ∂s.rootLaw K, FineR s (bk y v) (RR K s (bk y v) (rootSigned K y h)) := fun y => by
    have h2 := fineRStep h35 K s hK _ (bk_mem hv y)
    rw [← (law_root hK0 y).2] at h2
    exact ae_of_ae_map (law_root hK0 y).1 h2
  filter_upwards [ae_of_ae_map hl.1 h1, F x, F 0] with h a b c
  have cb : RR K s (bk x v) (rootSigned K x h) ∈ Cset := ⟨b.cW, b.cV⟩
  have cc : RR K s (bk 0 v) (rootSigned K 0 h) ∈ Cset := ⟨c.cW, c.cV⟩
  have e : rdp K s (bk 0 v).arg (rot (- -(2 * (bk x v).arg)) (chi K * -(2 * (bk x v).arg)) (diskTargetField K (bk x v) (rootSigned K x h))) =
      km (ix s) (-(2 * (bk 0 v).arg)) (RR K s (bk 0 v) (rootSigned K 0 h)) := by
    rw [nd_ph, nd_eq hK0 x hv, ← nd_eq hK0 0 hv, ← nd_ph, ← km'_eq cc]
    unfold rdp
    rw [rot_rot, RR_eq hK s (bk 0 v), rk_const hK s hq0]
  have key : ∀ t, (km (ix s) (-(2 * (bk x v).arg)) (RR K s (bk x v) (rootSigned K x h))).W t =
      (km (ix s) (-(2 * (bk 0 v).arg)) (RR K s (bk 0 v) (rootSigned K 0 h))).W t ∧
      (km (ix s) (-(2 * (bk x v).arg)) (RR K s (bk x v) (rootSigned K x h))).V 0 t =
      (km (ix s) (-(2 * (bk 0 v).arg)) (RR K s (bk 0 v) (rootSigned K 0 h))).V 0 t := fun t => by
    rw [← e, ← km'_eq cb]; exact a.all t
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h2 : (RR K s (bk x v) (rootSigned K x h)).W t + -(2 * (bk x v).arg) = (RR K s (bk 0 v) (rootSigned K 0 h)).W t + -(2 * (bk 0 v).arg) := (key t).1
    linarith
  · have h2 : (RR K s (bk x v) (rootSigned K x h)).V (ix s) t + (-(2 * (bk x v).arg) - 2 * π) =
      (RR K s (bk 0 v) (rootSigned K 0 h)).V (ix s) t + (-(2 * (bk 0 v).arg) - 2 * π) := (key t).2
    linarith

/-- **The step `CovStep`.** -/
theorem covStep (h35 : Open35_3) : CovStep := fun K s hK x v hv => by
  have hK0 : 0 < K := by linarith [hK.1]
  have F : ∀ y, ∀ᵐ h ∂s.rootLaw K, FineR s (bk y v) (RR K s (bk y v) (rootSigned K y h)) := fun y => by
    have h2 := fineRStep h35 K s hK _ (bk_mem hv y)
    rw [← (law_root hK0 y).2] at h2
    exact ae_of_ae_map (law_root hK0 y).1 h2
  filter_upwards [tn_ae h35 hK x hv, F x, F 0] with h a b c
  refine ⟨fun w hw => rule_turn hv hw a, ?_⟩
  unfold rootBranch
  rw [rootBack_pt x hv, rootBack_pt 0 hv]
  exact curve_turn hv b c a

end IGBlueprint.Lib.N49_2Fin
