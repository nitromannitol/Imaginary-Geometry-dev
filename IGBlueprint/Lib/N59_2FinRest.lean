import IGBlueprint.Lib.N59_2FinFree
import IGBlueprint.Lib.N59_2FinIncoming
import IGBlueprint.S59Deck

/-!
# Node 59.2: the remainder of a joined word and its image under the cover

`A.joinedWord B Y u`: the remainder `Y` runs from the tip of `A` to `∞` in the closed half-plane and
its image under the cover is a simple curve off `B`. `Rest.of` records what is used: the cover is
injective on a neighbourhood of `Y`, the points of `Y` are free for `A` and their images for `B`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE InteractingSLE.HalfPlaneSep

/-- What the remainder gives. -/
structure Rest (A B : Curve) (u : ℂ) (Y : Curve) : Prop where
  start : Y.start = A.finish
  ne_pole : ∀ t ∈ Ico (0:ℝ) 1, Y.run t ≠ pole
  fin : Y.run 1 = pole
  im : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ (value (Y.run t)).im
  nbhd : ∃ N : Set Sph, IsOpen N ∧ InjOn (coverOut u) N ∧ pt 0 ∉ N ∧ ∀ t ∈ Icc (0:ℝ) 1, Y.run t ∈ N
  tip : coverOut u A.finish = B.finish
  img : ∀ t ∈ Ico (0:ℝ) 1, coverOut u (Y.run t) ≠ pole
  freeA : ∀ t ∈ Ioo (0:ℝ) 1, IsFreeAt A.finiteTrace (value (Y.run t))
  freeB : ∀ t ∈ Ioo (0:ℝ) 1, IsFreeAt B.finiteTrace (value (coverOut u (Y.run t)))

theorem Rest.of {A B Y : Curve} {u : ℂ} (hu : u ∈ H) (h : A.joinedWord B Y u)
    (hB : B.trace ⊆ closure half \ {pole}) : Rest A B u Y := by
  obtain ⟨⟨-, hA0, hAt, -⟩, -, -, hBT, hTs, hTf, hTB, -, hYs, hYh, hY0, hY1, hPY, hYA⟩ := h
  set T := Y.map (coverOut u) with hT
  have hA0t : A.start ∈ A.trace := run_mem A le_rfl zero_le_one
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : pt 0 ∉ Y.trace := fun h => by
    have h1 : pt 0 ∈ Y.trace ∩ A.trace := ⟨h, hA0 ▸ hA0t⟩
    rw [hYA, mem_singleton_iff] at h1
    have h2 := hAt.2.1
    rw [← h1, mem_half] at h2
    simp at h2
  have hz : ∀ t ∈ Icc (0:ℝ) 1, Y.run t ≠ pt 0 := fun t ht e => hzero (e ▸ ⟨t, ht, rfl⟩)
  obtain ⟨φ, p1, p2, p3, p4, p5⟩ := exists_clock (F := coverOut u ∘ Y.run)
    (hPY.comp (continuous_run Y).continuousOn fun t ht => ⟨t, ht, rfl⟩)
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, T.run (φ t) = coverOut u (Y.run t) := p5
  have hstr : StrictMonoOn φ (Icc 0 1) := strict_clock hu (E := T) le_rfl p1 hrun hYs hz
  have hφ0 : φ 0 = 0 := by
    obtain ⟨s, hs, hs'⟩ := p3 h01
    exact le_antisymm (hs' ▸ p1 h01 hs hs.1) (p2 h01).1
  have hinj : InjOn (coverOut u) Y.trace := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ e
    rw [← hrun t ht, ← hrun t' ht'] at e
    rw [hstr.injOn ht ht' (hTs (p2 ht) (p2 ht') e)]
  have hφI : ∀ t ∈ Ioo (0:ℝ) 1, φ t ∈ Ioo (0:ℝ) 1 := fun t ht =>
    ⟨by have := hstr h01 ⟨ht.1.le, ht.2.le⟩ ht.1; rwa [hφ0] at this,
      by have := hstr ⟨ht.1.le, ht.2.le⟩ h11 ht.2; rwa [p4] at this⟩
  have hTh : T.trace ⊆ closure half := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := p3 hs
    rw [hrun t ht]
    exact coverOut_half hu (hYh ⟨t, ht, rfl⟩) (hz t ht)
  have hTst : T.start = coverOut u A.finish := by
    have := hrun 0 h01
    rw [hφ0] at this
    rw [← hY0]; exact this
  have hYne : ∀ t ∈ Ico (0:ℝ) 1, Y.run t ≠ pole := fun t ht => run_ne_finish hYs hY1 ht
  have hAc : A.trace ⊆ closure half \ {pole} := hAt.1
  refine ⟨hY0, hYne, hY1, fun t ht => ?_, ?_, ?_, fun t ht e => ?_, ?_, fun t ht => ?_⟩
  · refine closure_half_im ?_
    rw [pt_value (hYne t ht)]; exact hYh ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  · have hK : IsCompact Y.trace := isCompact_Icc.image (continuous_run Y)
    obtain ⟨N, hN, hNi⟩ := hinj.exists_mem_nhdsSet hK
      (fun x hx => continuousAt_coverOut hu fun e => hzero (e ▸ hx))
      (fun x hx => loc_inj hu fun e => hzero (e ▸ hx))
    obtain ⟨O, hO, hYO, hON⟩ := mem_nhdsSet_iff_exists.1 hN
    refine ⟨O \ {pt 0}, hO.sdiff isClosed_singleton, hNi.mono (diff_subset.trans hON), fun h => h.2 rfl,
      fun t ht => ⟨hYO ⟨t, ht, rfl⟩, hz t ht⟩⟩
  · rw [← hTst, hBT]
  · have h1 := hrun t ⟨ht.1, ht.2.le⟩
    rw [e, ← hTf] at h1
    have h2 := hTs (p2 ⟨ht.1, ht.2.le⟩) h11 h1
    rw [← p4] at h2
    exact ht.2.ne (hstr.injOn ⟨ht.1, ht.2.le⟩ h11 h2)
  · refine free_of_curve (isCompact_slit hAc) hYs hY1 hYh fun z hz hz' => ?_
    have h1 : pt z ∈ Y.trace ∩ A.trace := ⟨hz', hz⟩
    rw [hYA] at h1
    rw [hY0]; exact h1
  · have h1 := free_of_curve (isCompact_slit hB) hTs hTf hTh (fun z hz hz' => by
      have h1 : pt z ∈ T.trace ∩ B.trace := ⟨hz', hz⟩
      rw [hTB] at h1
      rw [← hBT]; exact h1) (φ t) (hφI t ht)
    rwa [hrun t ⟨ht.1.le, ht.2.le⟩] at h1

/-- The tip is a limit of the exterior. -/
theorem tip_closure_of {A Y : Curve} (hY0 : Y.start = A.finish) (hA : A.finish ∈ half)
    (hf : ∀ t ∈ Ioo (0:ℝ) 1, value (Y.run t) ∈ closure (ext A)) : value A.finish ∈ closure (ext A) := by
  have hne : Y.run 0 ≠ pole := by
    obtain ⟨w, -, hw⟩ := hA
    show Y.start ≠ pole
    rw [hY0, ← hw]; exact OnePoint.coe_ne_infty w
  have h1 : Tendsto (fun t => value (Y.run t)) (𝓝[>] 0) (𝓝 (value (Y.run 0))) :=
    ((continuousAt_value' hne).tendsto.comp (continuous_run Y).continuousAt).mono_left nhdsWithin_le_nhds
  have h2 : value A.finish = value (Y.run 0) := by rw [← hY0]; rfl
  rw [h2]
  refine isClosed_closure.mem_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using hf t ht

theorem Rest.closureA {A B Y : Curve} {u : ℂ} (h : Rest A B u Y) (hA : A.finish ∈ half) :
    value A.finish ∈ closure (ext A) :=
  tip_closure_of h.start hA fun t ht => IsFreeAt.mem_closure (h.freeA t ht) (h.im t ⟨ht.1.le, ht.2⟩)

theorem Rest.closureB {A B Y : Curve} {u : ℂ} (hu : u ∈ H) (h : Rest A B u Y) :
    value B.finish ∈ closure (ext B) := by
  obtain ⟨N, -, -, hN0, hN⟩ := h.nbhd
  have hne : coverOut u (Y.run 0) ≠ pole := h.img 0 ⟨le_rfl, one_pos⟩
  have h0 : Y.run 0 ≠ pt 0 := fun e => hN0 (e ▸ hN 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : Tendsto (fun t => value (coverOut u (Y.run t))) (𝓝[>] 0) (𝓝 (value (coverOut u (Y.run 0)))) :=
    ((continuousAt_value' hne).tendsto.comp ((continuousAt_coverOut hu h0).tendsto.comp
      (continuous_run Y).continuousAt)).mono_left nhdsWithin_le_nhds
  have h2 : value B.finish = value (coverOut u (Y.run 0)) := by
    rw [← h.tip, ← h.start]; rfl
  rw [h2]
  refine isClosed_closure.mem_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  refine IsFreeAt.mem_closure (h.freeB t ht) (closure_half_im ?_)
  rw [pt_value (h.img t ht')]
  refine coverOut_half hu ?_ fun e => hN0 (e ▸ hN t ⟨ht.1.le, ht.2.le⟩)
  rw [← pt_value (h.ne_pole t ht')]
  exact pt_mem_closure (h.im t ht')

/-- **All points near the tip off the slit are in the exterior.** -/
theorem tip_full {A : Curve} (hA : A.exposedTip) (hcl : value A.finish ∈ closure (ext A)) :
    ∃ δ > 0, ball (value A.finish) δ \ A.finiteTrace ⊆ ext A := by
  obtain ⟨γ, R, hT⟩ := tipArc_of hA
  have hS := isCompact_slit hA.1
  obtain ⟨δ, hδ, hδH⟩ := Metric.isOpen_iff.1 isOpen_uh _ (tip_mem hA)
  obtain ⟨δ', hδ', -, h1⟩ := hT.local_conn hδ
  obtain ⟨p, hp, hp'⟩ := Metric.mem_closure_iff.1 hcl δ' hδ'
  refine ⟨δ', hδ', fun q hq => ?_⟩
  have h2 := h1 p ⟨mem_ball'.2 hp', (ext_sub hA.1 hp).2⟩ q hq
  have h3 : ball (value A.finish) δ \ A.finiteTrace ⊆ H \ A.finiteTrace := sdiff_subset_sdiff_left hδH
  exact connectedComponentIn_subset_H_diff_fillH hS.isClosed hp
    (connectedComponentIn_mono _ h3 h2)

end IGBlueprint.Lib.N59_2Fin
