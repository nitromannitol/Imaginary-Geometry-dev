import IGBlueprint.Lib.N72_5FinLap
import IGBlueprint.Lib.N72_4FinRec
import IGBlueprint.Lib.N72_4FinAsm
import IGBlueprint.Lib.N72_6FinText

/-!
# Node 72.6, `CritStep`: a disk after the joining one, at a record

`no_arc`: a continuous injective curve over an interval cannot take values in `E (realPt y)`, `y` in a null set, when `E` is an embedding of the closed half-plane.
`crit_record`: at a record a disk after the joining one lies under the embedding of the current domain, so its traced points are images of the turns which go to the
circle; these are null (72.5), and the embedding is injective (72.3), so there is no traced interval. No condition on `p.c` is used here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good)
open IGBlueprint.ConeCollision (raw)

/-- **An injective curve has no interval in the image of a null set of the real line.** -/
theorem no_arc {E f : SphereMap} (hE : ContinuousOn E (closure half)) (hi : InjOn E (closure half)) {N : Set ℝ} (hN : volume N = 0)
    (hf : ContinuousOn f (closure half)) (hfi : InjOn f (closure half)) {S : Set ℝ}
    (h : ∀ t ∈ S, ∃ y ∈ N, E (realPt y) = f (realPt t)) : interior S = ∅ := by
  by_contra hne
  obtain ⟨t₀, ht⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior t₀ ht
  have hR : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  set G := InverseOn E (closure half)
  have hG : ContinuousOn G (E '' closure half) := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hE hi
  have hS : ∀ t ∈ Icc t₀ (t₀ + ε / 2), t ∈ S := fun t ht => interior_subset (hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]))
  have key : ∀ t ∈ Icc t₀ (t₀ + ε / 2), ∃ y ∈ N, G (f (realPt t)) = realPt y ∧ E (realPt y) = f (realPt t) := fun t ht => by
    obtain ⟨y, hy, e⟩ := h t (hS t ht)
    have hm := N9_8.realPt_mem_closure_half y
    have h1 := N14_1.inverseOn_spec (f := E) (K := closure half) (y := f (realPt t)) ⟨_, hm, e⟩
    exact ⟨y, hy, hi h1.1 hm (h1.2.trans e.symm), e⟩
  set φ : ℝ → ℝ := fun t => (value (G (f (realPt t)))).re with hφ
  have hv : ∀ {t y : ℝ}, G (f (realPt t)) = realPt y → φ t = y := fun {t y} e => by
    show (value (G (f (realPt t)))).re = y
    rw [e]; rfl
  have hc : ContinuousOn φ (Icc t₀ (t₀ + ε / 2)) := by
    have h1 : ContinuousOn (fun t => G (f (realPt t))) (Icc t₀ (t₀ + ε / 2)) := by
      refine hG.comp (hf.comp hR.continuousOn fun t _ => N9_8.realPt_mem_closure_half t) fun t ht => ?_
      obtain ⟨y, -, -, e⟩ := key t ht
      exact ⟨_, N9_8.realPt_mem_closure_half y, e⟩
    intro t ht
    obtain ⟨y, -, e, -⟩ := key t ht
    have hp : G (f (realPt t)) ≠ pole := by rw [e]; exact OnePoint.coe_ne_infty _
    exact ContinuousAt.comp_continuousWithinAt (f := fun t => G (f (realPt t))) (g := fun w : Sph => (value w).re)
      (Complex.continuous_re.continuousAt.comp (N59_2Fin.continuousAt_value' hp)) (h1 t ht)
  have h0 : t₀ ∈ Icc t₀ (t₀ + ε / 2) := ⟨le_rfl, by linarith⟩
  have h1 : t₀ + ε / 2 ∈ Icc t₀ (t₀ + ε / 2) := ⟨by linarith, le_rfl⟩
  have hsub : uIcc (φ t₀) (φ (t₀ + ε / 2)) ⊆ N := by
    refine (intermediate_value_uIcc (by rw [uIcc_of_le h1.1]; exact hc)).trans ?_
    rw [uIcc_of_le h1.1]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨y, hy, e, -⟩ := key t ht
    rw [hv e]; exact hy
  obtain ⟨y, -, e1, e2⟩ := key _ h0
  obtain ⟨z, -, e3, e4⟩ := key _ h1
  have hyz : φ t₀ ≠ φ (t₀ + ε / 2) := fun e => by
    rw [hv e1, hv e3] at e
    rw [e] at e2
    have h2 := hfi (N9_8.realPt_mem_closure_half _) (N9_8.realPt_mem_closure_half _) (e2.symm.trans e4)
    have h3 : t₀ = t₀ + ε / 2 := Complex.ofReal_injective (OnePoint.coe_injective h2)
    linarith
  have h2 := measure_mono_null hsub hN
  rw [uIcc, Real.volume_Icc, ENNReal.ofReal_eq_zero, max_sub_min_eq_abs] at h2
  exact hyz (by have := abs_nonpos_iff.1 h2; linarith)

variable {p : ConeProfile} {x : DiskPair} {d : ConeCollision}

/-- **The embedding of a record is injective on the closed half-plane.** -/
theorem emb_inj (h : Good p x.1) (hd : d.record p x) : InjOn d.embed (closure half) := by
  obtain ⟨hW, -⟩ := N72_5Fin.rec_old h hd
  obtain ⟨E, R, hE⟩ := N72_3Fin.lapStep p x.1 d.old h hW
  exact hE.inj.congr (N72_5Fin.emb_eq h hd hE).symm

/-- A point of the closed half-plane which the embedding takes over the circle is a turn which the chart takes to the circle. -/
theorem over_circle (hd : d.record p x) {z : Sph} (hz : z ∈ closure half) (hc : coneProjection (d.embed z) ∈ frontier disc) :
    ∃ y : ℝ, N72_3Fin.chartAt x.1 (N72_3Fin.T p x.1) (raw (realPt y)) ∈ frontier disc ∧ z = realPt y := by
  have hch := (N72_5Fin.rec_cut hd).2
  obtain ⟨-, -, -, -, -, h5, -, -, -, -, h6, -, h8, -, h9, -⟩ := hd.1
  rw [N72_5Fin.frontier_disc_eq] at hc
  have hp : z ≠ pole := fun e => by
    obtain ⟨w, hw, e1⟩ := hc
    rw [e, h8, N72_5Fin.cone_zero] at e1
    have := mem_sphere_zero_iff_norm.1 hw
    rw [OnePoint.coe_injective e1, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨w, hw, rfl⟩ := N72_3Fin.Lap.cl_im hz hp
  have e : coneProjection (d.embed (pt w)) = d.chart (raw (pt w)) := by
    have := h9 hz; rw [h6] at this; exact this
  rcases hw.eq_or_lt with h0 | h0
  · have e1 : (pt w : Sph) = realPt w.re := congrArg pt (Complex.ext rfl h0.symm)
    refine ⟨w.re, ?_, e1⟩
    rw [← e1, ← hch, ← e, N72_5Fin.frontier_disc_eq]; exact hc
  · exfalso
    have h1 := h5.1.2.2.1.mapsTo (N72_3Fin.Pair.raw_disc (x := pt w) ⟨w, h0, rfl⟩)
    rw [← e] at h1
    obtain ⟨a, ha, e1⟩ := h1
    obtain ⟨b, hb, e2⟩ := hc
    have e3 : a = b := OnePoint.coe_injective (e1.trans e2.symm)
    have h2 : ‖a‖ < 1 := mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D ha)
    rw [e3, mem_sphere_zero_iff_norm.1 hb] at h2
    exact lt_irrefl _ h2

/-- **At a record a disk after the joining one has no traced interval.** -/
theorem crit_record (h : Good p x.1) (hn : N72_5Fin.harmonicNullIn (N72_3Fin.chartAt x.1 (N72_3Fin.T p x.1)) (frontier disc)) (hd : d.record p x) (hR : N72_3Fin.Rec4.Rt p d)
    {C : Chamber} (hC : C ∈ (banks p x).disks) (hpr : d.disk.prior C (p.lift x)) {f : SphereMap} {a b : Sph} (hf : StripChart f C.U a b) :
    interior {y : ℝ | coneProjection (f (realPt y)) ∈ frontier disc} = ∅ := by
  obtain ⟨C', hC', e⟩ := hd.2.2.2 C hC hpr
  have hbef : d.before = d.walls.disks := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.2.1; exact h1
  have hhalf : C'.U ⊆ half := hR.disks C' (by rw [hR.split]; exact mem_insert_of_mem _ (hbef ▸ hC'))
  have hEc : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h7, -⟩ := hd.1; exact h7.2
  have hcl : closure C.U ⊆ d.embed '' closure half := by
    rw [e]
    exact closure_minimal (image_mono (hhalf.trans subset_closure)) (isClosed_closure.isCompact.image_of_continuousOn hEc).isClosed
  refine no_arc hEc (emb_inj h hd) (N72_4Fin.null_turns hn) hf.1.1.2 hf.2 fun t ht => ?_
  have h1 : f (realPt t) ∈ closure C.U := by
    rw [← hf.1.1.1.2.2.1.image_eq]
    exact hf.1.1.2.image_closure (mem_image_of_mem _ (N9_8.realPt_mem_closure_half t))
  obtain ⟨z, hz, e1⟩ := hcl h1
  obtain ⟨y, hy, rfl⟩ := over_circle hd hz (by rw [e1]; exact ht)
  exact ⟨y, hy, e1⟩

end IGBlueprint.Lib.N72_6Fin
