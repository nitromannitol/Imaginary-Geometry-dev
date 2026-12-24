import IGBlueprint.S78AnnulusData
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N78_LshFinCrv

/-!
# `LiftShift` of 78.1: the strip of a cut

`banks`: the chart of a cut on the closed strip, with the times of the two banks, is a `Banks`; the two facts on the stub and on the
inner edge (no retracing, no arc carried to one point) are assumptions here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_LshFin

theorem turn_pos : (0:ℝ) < fullTurn := by unfold fullTurn; positivity

theorem logPoint_per (I : AnnularCut) (n : ℤ) (z : ℂ) : I.logPoint (z + (n * fullTurn : ℝ) * Complex.I) = I.logPoint z := by
  unfold AnnularCut.logPoint
  congr 2
  rw [show z + ((n * fullTurn : ℝ) : ℂ) * Complex.I - (I.modulus : ℂ) = (z - (I.modulus : ℂ)) + (n : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by
    unfold fullTurn; push_cast; ring]
  exact Complex.exp_periodic.int_mul _ _

theorem ring_of {I : AnnularCut} {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < I.modulus) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
  have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by rw [Complex.norm_exp]; simp
  refine ⟨?_, ?_⟩
  · rw [e]; exact Real.exp_lt_exp.2 (by linarith)
  · rw [e, Real.exp_lt_one_iff]; linarith

theorem logPoint_region {I : AnnularCut} (hI : I.marked) {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < I.modulus) : I.logPoint w ∈ I.region :=
  hI.2.2.2.2.1.1.2.2.1.mapsTo ⟨_, ring_of h0 h1, rfl⟩

/-- The chart of the cut on the closed strip; taken over from `GaLines79`, which imports a node file. -/
theorem logPoint_cont (I : AnnularCut) (hI : I.marked) :
    ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcl := hI.2.2.2.2.1.2
  have hin : MapsTo (fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) {w : ℂ | w.re ∈ Ioo 0 I.modulus}
      (pt '' AnnularCut.ring I.modulus) := by
    intro w hw
    refine ⟨_, ?_, rfl⟩
    have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [e, Real.exp_lt_one_iff]; linarith [hw.2]
  have hc : Continuous fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ))) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have hclos : closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} = {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
    change closure (Complex.re ⁻¹' Ioo 0 I.modulus) = Complex.re ⁻¹' Icc 0 I.modulus
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  have h2 := hin.closure hc
  rw [hclos] at h2
  exact hcl.comp hc.continuousOn h2

theorem region_stub {I : AnnularCut} {p : Sph} (h : p ∈ I.region) : p ∉ I.stub.trace :=
  connectedComponentIn_subset _ _ (not_not.1 h.2)

/-- **The strip of a cut.** -/
theorem banks {I : AnnularCut} (hI : I.marked) (hs : I.separated) (hm : I.stubMark)
    (arc : ∀ u v : ℝ, u < v → ¬ ∀ w ∈ Icc u v, I.logPoint (w * Complex.I) = I.logPoint (u * Complex.I))
    (ret : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ I.stub.run '' Icc a b ⊆ I.stub.run '' Icc 0 a) :
    ∃ μ : ℝ → ℝ, Banks I.logPoint I.stub.run μ fullTurn I.driver I.force I.modulus := by
  obtain ⟨m₁, m₂, ⟨c1, a1, t1, v1⟩, ⟨c2, a2, t2, v2⟩, hk⟩ := hm
  have hT := turn_pos
  have hdf : I.driver < I.force := by linarith [hs.1]
  have hfd : I.force - fullTurn < I.driver := by linarith [hs.2]
  set μ : ℝ → ℝ := fun u => if u ≤ I.driver then m₂ (u + fullTurn) else m₁ u with hμ
  have e2 : ∀ u ∈ Icc (I.force - fullTurn) I.driver, μ u = m₂ (u + fullTurn) := fun u hu => ite_eq_left hu.2
  have e1 : ∀ u ∈ Icc I.driver I.force, μ u = m₁ u := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, t1, e2 _ ⟨hfd.le, le_rfl⟩, t2]
    · exact ite_eq_right (not_le.2 h)
  have sh : ∀ u ∈ Icc (I.force - fullTurn) I.driver, u + fullTurn ∈ Icc I.force (I.driver + fullTurn) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have un : Icc (I.force - fullTurn) I.force = Icc (I.force - fullTurn) I.driver ∪ Icc I.driver I.force :=
    (Icc_union_Icc_eq_Icc hfd.le hdf.le).symm
  have mem : ∀ u ∈ Icc (I.force - fullTurn) I.force, μ u ∈ Icc (0 : ℝ) 1 ∧ I.logPoint (u * Complex.I) = I.stub.run (μ u) := by
    intro u hu
    rw [un] at hu
    rcases hu with hu | hu
    · rw [e2 u hu]
      refine ⟨(v2 _ (sh u hu)).1, ?_⟩
      rw [← (v2 _ (sh u hu)).2, ← logPoint_per I 1 (u * Complex.I)]
      congr 1; push_cast; ring
    · rw [e1 u hu]; exact v1 u hu
  have edge : ∀ y : ℝ, I.logPoint (y * Complex.I) ∈ I.stub.trace := by
    intro y
    have h := toIocMod_mem_Ioc hT (I.force - fullTurn) y
    have h' : toIocMod hT (I.force - fullTurn) y ∈ Icc (I.force - fullTurn) I.force := ⟨h.1.le, by linarith [h.2]⟩
    have e : (y : ℂ) * Complex.I = (toIocMod hT (I.force - fullTurn) y : ℝ) * Complex.I
        + ((toIocDiv hT (I.force - fullTurn) y : ℤ) * fullTurn : ℝ) * Complex.I := by
      have := toIocMod_add_toIocDiv_zsmul hT (I.force - fullTurn) y
      rw [zsmul_eq_mul] at this
      conv_lhs => rw [← this]
      push_cast; ring
    rw [e, logPoint_per, (mem _ h').2]
    exact ⟨_, (mem _ h').1, rfl⟩
  refine ⟨μ, hT, hfd, hdf, logPoint_per I, ?_, ?_, ?_, ?_, ?_, mem, ?_, arc, ret⟩
  · intro z w hz0 hz1 hw0 hw1 he
    rcases hw0.eq_or_lt with h | h
    · have hw : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [← h]
      have := edge w.im
      rw [← hw, ← he] at this
      exact absurd this (region_stub (logPoint_region hI hz0 hz1))
    · have hinj := hI.2.2.2.2.1.1.2.2.1.injOn ⟨_, ring_of hz0 hz1, rfl⟩ ⟨_, ring_of h hw1, rfl⟩ he
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective hinj).symm
      refine ⟨n, ?_⟩
      have : w = z + n * (2 * Real.pi * Complex.I) := by linear_combination hn
      rw [this]; unfold fullTurn; push_cast; ring
  · rw [un]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (c2.comp (by fun_prop) sh).congr e2
    · exact c1.congr e1
  · intro u hu v hv huv
    rw [e2 u hu, e2 v hv]
    exact a2 (sh u hu) (sh v hv) (by linarith)
  · intro u hu v hv huv
    rw [e1 u hu, e1 v hv]
    exact a1 hu hv huv
  · rw [e1 _ ⟨le_rfl, hdf.le⟩, t1]
  · rw [e1 _ ⟨hdf.le, le_rfl⟩, e2 _ ⟨le_rfl, hfd.le⟩, sub_add_cancel]
    intro h
    rcases hk with hk | hk
    · exact absurd h hk
    · exact hk.1

theorem firstTime_le {c : Curve} {K : Set Sph} {t : ℝ} (ht : t ∈ unitInterval) (hK : c.run t ∈ K) : c.firstTime K ≤ t := by
  refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, hK⟩)
  rintro s (rfl | hs)
  · exact zero_le_one
  · exact hs.1.1

/-- The conditions of `ordered` on one path of a crossing pair, and no `pole`. -/
structure Good (I : AnnularCut) (B : Curve) : Prop where
  simple : B.Simple
  finish : B.finish ∈ I.oneEdge
  strip : B.trace ⊆ closure I.strip
  first : B.firstTime I.oneEdge = 1
  fin : pole ∉ B.trace
  turned : ∀ j : ℤ, pt (deck j (value (I.start false))) ∉ B.openTrace

namespace Good
variable {I : AnnularCut} {B : Curve} (hB : Good I B)
include hB

theorem pt_value {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : pt (value (B.run t)) = B.run t := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : B.run t = pole => hB.fin (h ▸ ⟨t, ht, rfl⟩))
  rw [← hz]; rfl

theorem cont : ContinuousOn (fun t => value (B.run t)) (Icc 0 1) := by
  intro t ht
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : B.run t = pole => hB.fin (h ▸ ⟨t, ht, rfl⟩))
  have h : ContinuousAt value (B.run t) := by
    rw [← hz, ContinuousAt, OnePoint.nhds_coe_eq, tendsto_map'_iff]
    exact tendsto_id
  exact (h.comp (N17_2Window.continuous_run B).continuousAt).continuousWithinAt

theorem inj : InjOn (fun t => value (B.run t)) (Icc 0 1) := fun s hs t ht h =>
  hB.simple hs ht (by rw [← hB.pt_value hs, ← hB.pt_value ht]; exact congrArg pt h)

theorem re_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (value (B.run t)).re ∈ Icc 0 I.modulus := by
  have h := hB.strip ⟨t, ht, rfl⟩
  rw [← hB.pt_value ht] at h
  have h2 : value (B.run t) ∈ closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
    exact h
  have h3 : closure {z : ℂ | z.re ∈ Ioo 0 I.modulus} ⊆ Complex.re ⁻¹' Icc 0 I.modulus :=
    closure_minimal (fun z hz => Ioo_subset_Icc_self hz) (isClosed_Icc.preimage Complex.continuous_re)
  exact h3 h2

theorem re_lt {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : (value (B.run t)).re ∈ Ico 0 I.modulus := by
  have hI := Ico_subset_Icc_self ht
  have h := hB.re_mem hI
  refine ⟨h.1, lt_of_le_of_ne h.2 fun e => ?_⟩
  have := hB.first.symm.trans_le (firstTime_le hI ⟨_, e, hB.pt_value hI⟩)
  exact absurd ht.2 (not_lt.2 this)

theorem re_one : (value (B.run 1)).re = I.modulus := by
  obtain ⟨z, hz, h⟩ := hB.finish
  change pt z = B.run 1 at h
  rw [← h]; exact hz

theorem tip_free {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (m : ℤ) : value (B.run t) ≠ (I.driver + m * fullTurn : ℝ) * Complex.I := fun h => by
  refine hB.turned m ⟨t, ht, ?_⟩
  rw [← hB.pt_value (Ioo_subset_Icc_self ht), h]
  show pt _ = pt (deck m ((I.driver : ℂ) * Complex.I))
  unfold deck
  congr 1; push_cast; ring

theorem image_cont (hI : I.marked) : ContinuousOn (fun t => I.logPoint (value (B.run t))) (Icc 0 1) :=
  (logPoint_cont I hI).comp hB.cont fun _ ht => hB.re_mem ht

end Good

end IGBlueprint.Lib.N78_LshFin
