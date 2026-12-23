import IGBlueprint.Lib.N53_1FinLft
import IGBlueprint.Lib.N49_5FinCut

/-!
# Node 53.1: the past of a label in all sections

The interpolation in the section `n` and the path in the plane are read from one path `S`. A label in the band is on both at the same parameters
(`Lay.sec`). So the image of the past in the section is the past in the plane (`Lay.past`), and the order of two visits is the same (`Lay.order`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_congr map_ofFun)

/-! ### First times of a function -/

/-- The first parameter at a point. -/
def fst (F : ℝ → Sph) (z : Sph) : ℝ := sInf {u ∈ Icc (0:ℝ) 1 | F u = z}

variable {F F' : ℝ → Sph} {φ : ℝ → ℝ} {x y : Sph}

theorem fst_mem (hF : ContinuousOn F (Icc 0 1)) (h : ∃ u ∈ Icc (0:ℝ) 1, F u = x) : fst F x ∈ Icc (0:ℝ) 1 ∧ F (fst F x) = x := by
  have h1 : IsClosed {u ∈ Icc (0:ℝ) 1 | F u = x} := hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨u, hu, e⟩ := h
  exact h1.csInf_mem ⟨u, hu, e⟩ ⟨0, fun t ht => ht.1.1⟩

theorem fst_le {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (e : F u = x) : fst F x ≤ u := csInf_le ⟨0, fun _ ht => ht.1.1⟩ ⟨hu, e⟩

theorem first_eq (h : Clocked F φ) (hF : ContinuousOn F (Icc 0 1)) (hx : ∃ u ∈ Icc (0:ℝ) 1, F u = x) :
    (Curve.ofFun F).firstTime {x} = φ (fst F x) := by
  obtain ⟨h1, h2⟩ := fst_mem hF hx
  have h3 : (Curve.ofFun F).run (φ (fst F x)) = x := (h.run _ h1).trans h2
  obtain ⟨h4, h5⟩ := N17_2Step.firstTime_spec (c := Curve.ofFun F) (z := x) ⟨_, h.maps h1, h3⟩
  obtain ⟨u, hu, e⟩ := h.surj h4
  refine le_antisymm (N49_5Fin.first_le (h.maps h1) h3) ?_
  rw [← e]
  exact h.mono h1 hu (fst_le hu (by rw [← h.run u hu, e, h5]))

theorem first_order (hF : ContinuousOn F (Icc 0 1)) (hx : ∃ u ∈ Icc (0:ℝ) 1, F u = x) (hy : ∃ u ∈ Icc (0:ℝ) 1, F u = y) :
    (Curve.ofFun F).firstTime {x} ≤ (Curve.ofFun F).firstTime {y} ↔ fst F x ≤ fst F y := by
  obtain ⟨φ, h⟩ := exists_clocked hF
  rw [first_eq h hF hx, first_eq h hF hy]
  obtain ⟨a1, a2⟩ := fst_mem hF hx
  obtain ⟨b1, b2⟩ := fst_mem hF hy
  refine ⟨fun h1 => not_lt.1 fun h2 => ?_, fun h1 => h.mono a1 b1 h1⟩
  have h3 := le_antisymm h1 (h.mono b1 a1 h2.le)
  have h4 : x = y := by rw [← a2, ← b2, ← h.run _ a1, ← h.run _ b1, h3]
  rw [h4] at h2; exact lt_irrefl _ h2

/-- **The curve up to its first visit.** -/
theorem through_eq (hF : ContinuousOn F (Icc 0 1)) (hx : ∃ u ∈ Icc (0:ℝ) 1, F u = x) (h0 : F 0 ≠ x) :
    (Curve.ofFun F).through {x} = Curve.ofFun fun s => F (fst F x * s) := by
  obtain ⟨φ, h⟩ := exists_clocked hF
  obtain ⟨a1, a2⟩ := fst_mem hF hx
  unfold Curve.through
  rw [first_eq h hF hx]
  set T := fst F x with hT
  have hφ : 0 < φ T := (h.maps a1).1.lt_of_ne fun e => h0 (by
    rw [← h.run 0 ⟨le_rfl, zero_le_one⟩, h.toClk.zero, e, h.run _ a1, a2])
  have hm : ∀ s ∈ Icc (0:ℝ) 1, T * s ∈ Icc (0:ℝ) 1 := fun s hs => ⟨mul_nonneg a1.1 hs.1, (mul_le_of_le_one_right a1.1 hs.2).trans a1.2⟩
  have hle : ∀ s ∈ Icc (0:ℝ) 1, T * s ≤ T := fun s hs => mul_le_of_le_one_right a1.1 hs.2
  symm
  show Curve.ofFun _ = Curve.ofFun fun s => (Curve.ofFun F).run (0 + (φ T - 0) * s)
  refine ofFun_reparam (φ := fun s => φ (T * s) / φ T) ?_ ⟨?_, ?_, ?_⟩ fun s hs => ?_
  · exact ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  · intro s hs s' hs' hss
    exact div_le_div_of_nonneg_right (h.mono (hm s hs) (hm s' hs') (mul_le_mul_of_nonneg_left hss a1.1)) hφ.le
  · intro s hs
    exact ⟨div_nonneg (h.maps (hm s hs)).1 hφ.le, (div_le_one hφ).2 (h.mono (hm s hs) a1 (hle s hs))⟩
  · intro r hr
    have hT0 : 0 < T := a1.1.lt_of_ne fun e => hφ.ne' (by rw [← e]; exact h.toClk.zero)
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc hT0.le (h.toClk.cont.mono (Icc_subset_Icc le_rfl a1.2))
      (show φ T * r ∈ Icc (φ 0) (φ T) by rw [h.toClk.zero]; exact ⟨mul_nonneg hφ.le hr.1, mul_le_of_le_one_right hφ.le hr.2⟩)
    refine ⟨u / T, ⟨div_nonneg hu.1 hT0.le, (div_le_one hT0).2 hu.2⟩, ?_⟩
    show φ (T * (u / T)) / φ T = r
    rw [mul_div_cancel₀ _ hT0.ne', e, mul_div_cancel_left₀ _ hφ.ne']
  · show (Curve.ofFun F).run (0 + (φ T - 0) * (φ (T * s) / φ T)) = F (T * s)
    rw [zero_add, sub_zero, mul_div_cancel₀ _ hφ.ne']; exact h.run _ (hm s hs)

/-! ### The sections of the interpolation -/

variable {K : ℝ} {G : HGraph} {p : Seed} {g : PlaneField} {S : ℝ → ℂ} {v w : ℂ} {n i j : ℤ}

theorem estp_deck (S : ℝ → ℂ) (n : ℤ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : estp (fun s => deck n (S s)) t = estp S t := by
  rcases Icc_cases ht with rfl | rfl | h
  · rw [estp_zero, estp_zero]
  · rw [estp_one, estp_one]
  · rw [estp_mid _ h, estp_mid _ h, exp_deck']

namespace Lay

variable (H : Lay K G p g S)
include H

theorem sheet (n : ℤ) : Continuous (fun s => deck n (S s)) ∧ Tendsto (Complex.re ∘ fun s => deck n (S s)) atBot atTop ∧
    Tendsto (Complex.re ∘ fun s => deck n (S s)) atTop atBot := by
  have hre : Complex.re ∘ (fun s => deck n (S s)) = Complex.re ∘ S := funext fun s => deck_reE n _
  exact ⟨(deck_cont n).comp H.cont, hre ▸ H.top, hre ▸ H.bot⟩

theorem spec (n : ℤ) : interpolates K G p (shift g (n * p.r)) (lowInterpolation K G p (shift g (n * p.r))) :=
  Classical.epsilon_spec ⟨_, (H.low n).1⟩

theorem low_eq (n : ℤ) : lowInterpolation K G p (shift g (n * p.r)) = strip fun s => deck n (S s) := (H.low n).2 _ (H.spec n)

theorem cF (n : ℤ) : ContinuousOn (fun u => pt (stp (fun s => deck n (S s)) u)) (Icc 0 1) :=
  OnePoint.continuous_coe.comp_continuousOn (stp_cont (H.sheet n).1 (H.sheet n).2.1 (H.sheet n).2.2)

theorem cE : ContinuousOn (estp S) (Icc 0 1) := estp_cont H.cont H.top H.bot

/-- **The path in the plane is the same for all sections.** -/
theorem map_eq (n : ℤ) : (lowInterpolation K G p (shift g (n * p.r))).map expPacked = Curve.ofFun (estp S) := by
  rw [H.low_eq n, N48_6Fin.strip_exp (H.sheet n).1 (H.sheet n).2.1 (H.sheet n).2.2]
  exact ofFun_congr H.cE fun u hu => (estp_deck S n hu).symm

theorem closed (n : ℤ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : deck n (S (lt t)) ∈ sectorClosed p (sectorWalls p (shift g (n * p.r))) := by
  have h1 : pt (stp (fun s => deck n (S s)) t) ∈ packedSector p (sectorWalls p (shift g (n * p.r))) := by
    rw [← (H.low n).1.2.2.1, N48_6Fin.strip_trace (H.sheet n).1 (H.sheet n).2.1 (H.sheet n).2.2]
    exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  rw [stp_mid _ ht] at h1
  rcases h1 with h1 | h1 | ⟨z, hz, e⟩
  · exact absurd (OnePoint.coe_injective h1 ▸ pk_mem _) neg_one_notMem_Diam
  · exact absurd (OnePoint.coe_injective h1 ▸ pk_mem _) one_notMem_Diam
  · have := pk_injective (OnePoint.coe_injective e)
    exact this ▸ hz

/-- **A label in the band is on both curves at the same parameters.** -/
theorem sec (hv : v ≠ 0) (ho : Off p v (sectorWalls p (shift g (n * p.r)))) (hj : deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r))))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : pt (stp (fun s => deck n (S s)) t) = packed (deck j v.log) ↔ estp S t = pt v := by
  rw [← estp_deck S n ht]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold estp
    rw [h, N29_5Fin.packed_eq, N34_5FinPrj.expPacked_pk, exp_deck', Complex.exp_log hv]
  · rcases Icc_cases ht with rfl | rfl | h1
    · rw [estp_zero] at h; exact absurd h.symm (OnePoint.coe_ne_infty v)
    · rw [estp_one] at h; exact absurd (OnePoint.coe_injective h).symm hv
    · rw [estp_mid _ h1] at h
      have h2 := OnePoint.coe_injective h
      have h3 := ho.band (H.closed n h1) h2
      have h4 := ho.inj h3 hj (h2.trans (by rw [exp_deck', Complex.exp_log hv]))
      rw [stp_mid _ h1, h4]; rfl

theorem on_path (hv : v ≠ 0) (ho : Off p v (sectorWalls p (shift g (n * p.r))))
    (hj : deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r)))) : ∃ t ∈ Icc (0:ℝ) 1, estp S t = pt v := by
  have h1 : packed (deck j v.log) ∈ (strip fun s => deck n (S s)).trace := by
    rw [(H.low n).1.2.2.1]
    exact .inr (.inr ⟨_, ⟨subset_closure hj.1, subset_closure hj.2⟩, rfl⟩)
  rw [N48_6Fin.strip_trace (H.sheet n).1 (H.sheet n).2.1 (H.sheet n).2.2] at h1
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t, ht, (H.sec hv ho hj ht).1 e⟩

theorem fst_eq (hv : v ≠ 0) (ho : Off p v (sectorWalls p (shift g (n * p.r))))
    (hj : deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r)))) :
    fst (fun u => pt (stp (fun s => deck n (S s)) u)) (packed (deck j v.log)) = fst (estp S) (pt v) := by
  unfold fst
  congr 1
  ext t
  exact and_congr_right fun ht => H.sec hv ho hj ht

/-- **The image of the past in a section is the past in the plane.** -/
theorem past (hv : v ≠ 0) (ho : Off p v (sectorWalls p (shift g (n * p.r))))
    (hj : deck j v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r)))) :
    ((lowInterpolation K G p (shift g (n * p.r))).through {packed (deck j v.log)}).map expPacked =
      (Curve.ofFun (estp S)).through {pt v} := by
  obtain ⟨t, ht, e⟩ := H.on_path hv ho hj
  have h0 : ∃ u ∈ Icc (0:ℝ) 1, pt (stp (fun s => deck n (S s)) u) = packed (deck j v.log) := ⟨t, ht, (H.sec hv ho hj ht).2 e⟩
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : estp S 0 ≠ pt v := by rw [estp_zero]; exact fun h => OnePoint.coe_ne_infty v h.symm
  have h2 := fun h => h1 ((H.sec hv ho hj i0).1 h)
  rw [H.low_eq n, strip, through_eq (H.cF n) h0 h2, through_eq H.cE ⟨t, ht, e⟩ h1, H.fst_eq hv ho hj]
  have a1 := (fst_mem H.cE ⟨t, ht, e⟩).1
  have hm : MapsTo (fun s : ℝ => fst (estp S) (pt v) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨mul_nonneg a1.1 hs.1, (mul_le_of_le_one_right a1.1 hs.2).trans a1.2⟩
  have hc : ContinuousOn (fun s : ℝ => fst (estp S) (pt v) * s) (Icc 0 1) := by fun_prop
  have h3 : ContinuousOn (fun s => estp (fun s => deck n (S s)) (fst (estp S) (pt v) * s)) (Icc 0 1) :=
    (estp_cont (H.sheet n).1 (H.sheet n).2.1 (H.sheet n).2.2).comp hc hm
  rw [map_ofFun (F := fun s => pt (stp (fun s => deck n (S s)) (fst (estp S) (pt v) * s))) (P := expPacked) ((H.cF n).comp hc hm) h3]
  exact ofFun_congr (H.cE.comp hc hm) fun u hu => (estp_deck S n (hm hu)).symm

/-- **The order of two visits is the same in the section and in the plane.** -/
theorem order (hv : v ≠ 0) (hw : w ≠ 0) (ho : Off p v (sectorWalls p (shift g (n * p.r)))) (ho' : Off p w (sectorWalls p (shift g (n * p.r))))
    (hi : deck i v.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r)))) (hj : deck j w.log ∈ sectorInterior p (sectorWalls p (shift g (n * p.r)))) :
    (lowInterpolation K G p (shift g (n * p.r))).firstTime {packed (deck i v.log)} ≤
        (lowInterpolation K G p (shift g (n * p.r))).firstTime {packed (deck j w.log)} ↔
      (Curve.ofFun (estp S)).firstTime {pt v} ≤ (Curve.ofFun (estp S)).firstTime {pt w} := by
  obtain ⟨t, ht, e⟩ := H.on_path hv ho hi
  obtain ⟨t', ht', e'⟩ := H.on_path hw ho' hj
  rw [H.low_eq n, strip, first_order (H.cF n) ⟨t, ht, (H.sec hv ho hi ht).2 e⟩ ⟨t', ht', (H.sec hw ho' hj ht').2 e'⟩,
    first_order H.cE ⟨t, ht, e⟩ ⟨t', ht', e'⟩, H.fst_eq hv ho hi, H.fst_eq hw ho' hj]

end Lay

end IGBlueprint.Lib.N53_1Fin
