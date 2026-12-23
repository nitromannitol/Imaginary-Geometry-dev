import IGBlueprint.Lib.N72_8FinTsdPkt
import IGBlueprint.Lib.N66_1FinRSid
import IGBlueprint.Lib.N17_2Window

/-!
# Node 72.8, `SideStep`: the change of clock between a path and its branch in the pocket

`tick_of`: two simple paths with the same trace up to a one to one map have a common clock. `Rgt.clocks`: the clocks of a chord `Y` in the closed pocket and of its branch.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Ttl (Tick)

theorem tick_of {A B : ℝ → Sph} (hA : ContinuousOn A (Icc 0 1)) (iA : InjOn A (Icc 0 1)) (hB : ContinuousOn B (Icc 0 1)) (iB : InjOn B (Icc 0 1)) {G : Sph → Sph}
    (hG : ContinuousOn G (B '' Icc 0 1)) (iG : InjOn G (B '' Icc 0 1)) (m : ∀ s ∈ Icc (0 : ℝ) 1, G (B s) ∈ A '' Icc 0 1) (h0 : G (B 0) = A 0) (h1 : G (B 1) = A 1) :
    ∃ c : ℝ → ℝ, Tick c ∧ ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Icc 0 1 ∧ A (c s) = G (B s) := by
  set c : ℝ → ℝ := fun s => Function.invFunOn A (Icc 0 1) (G (B s)) with hc
  have k1 : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Icc 0 1 ∧ A (c s) = G (B s) := fun s hs => ⟨Function.invFunOn_mem (m s hs), Function.invFunOn_eq (m s hs)⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have c0 : c 0 = 0 := iA (k1 0 i0).1 i0 ((k1 0 i0).2.trans h0)
  have c1 : c 1 = 1 := iA (k1 1 i1).1 i1 ((k1 1 i1).2.trans h1)
  have cc : ContinuousOn c (Icc 0 1) := (N66_1Fin.cont_inv isCompact_Icc hA iA).comp (hG.comp hB (mapsTo_image _ _)) m
  have ci : InjOn c (Icc 0 1) := fun s hs t ht e => iB hs ht (iG ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ (by rw [← (k1 s hs).2, ← (k1 t ht).2, e]))
  have cm : StrictMonoOn c (Icc 0 1) := cc.strictMonoOn_of_injOn_Icc zero_le_one (by rw [c0, c1]; exact zero_le_one) ci
  refine ⟨c, ⟨cc.mono Ico_subset_Icc_self, cm.mono Ico_subset_Icc_self, fun s hs => ⟨(k1 s ⟨hs.1, hs.2.le⟩).1.1, ?_⟩, c0⟩, k1⟩
  rw [← c1]; exact cm ⟨hs.1, hs.2.le⟩ i1 hs.2

/-- **The clocks of a chord in the pocket and of its branch.** -/
theorem Rgt.clocks {p : Pocket} {C : Curve} (K : Rgt p C) {Y : Curve} (hY : Y.Simple) (hY' : halfChord Y) (hf : p.follows Y) :
    ∃ c c' : ℝ → ℝ, Tick c ∧ Tick c' ∧ (∀ s ∈ Ico (0 : ℝ) 1, c (c' s) = s ∧ c' (c s) = s) ∧ ∀ s ∈ Ico (0 : ℝ) 1, (p.branch Y).run s ∈ closure half ∧
      Y.run (c s) = p.chart ((p.branch Y).run s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := N6_6Branch.branch_geometry K.hp hY hf
  rw [(N3_2.free_between K.miss K.simple K.chord K.hp K.side hY hY').2] at h5
  set X := p.branch Y with hX
  have cX : ContinuousOn X.run (Icc 0 1) := (N17_2Window.continuous_run X).continuousOn
  have cY : ContinuousOn Y.run (Icc 0 1) := (N17_2Window.continuous_run Y).continuousOn
  have mX : ∀ s ∈ Icc (0 : ℝ) 1, X.run s ∈ X.trace := fun s hs => ⟨s, hs, rfl⟩
  have mY : ∀ s ∈ Icc (0 : ℝ) 1, Y.run s ∈ p.chart '' X.trace := fun s hs => by rw [h5]; exact ⟨s, hs, rfl⟩
  have back : ∀ q ∈ X.trace, InverseOn p.chart (closure half) (p.chart q) = q := fun q hq => N6_6Branch.inverse_at K.hp (h4 hq)
  have e0 : p.chart (X.run 0) = Y.run 0 := by rw [show X.run 0 = pt 0 from h2, K.ends.1]; exact hY'.1.symm
  have e1 : p.chart (X.run 1) = Y.run 1 := by rw [show X.run 1 = pole from h3, K.ends.2]; exact hY'.2.1.symm
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨c, hc, hc'⟩ := tick_of cY hY cX h1 (G := p.chart) (K.cont.mono h4) (K.inj.mono h4) (fun s hs => by
    have h6 : p.chart (X.run s) ∈ Y.trace := by rw [← h5]; exact mem_image_of_mem _ (mX s hs)
    exact h6) e0 e1
  have sY : Y.run '' Icc 0 1 ⊆ p.chart '' X.trace := by rintro _ ⟨s, hs, rfl⟩; exact mY s hs
  obtain ⟨d, hd, hd'⟩ := tick_of cX h1 cY hY (G := InverseOn p.chart (closure half))
    ((N6_6Branch.inverse_continuous K.hp).mono (sY.trans (by rw [← N6_6Branch.closed_image K.hp]; exact image_mono h4)))
    (fun q hq q' hq' e => by
      obtain ⟨x, hx, rfl⟩ := sY hq
      obtain ⟨x', hx', rfl⟩ := sY hq'
      rw [back x hx, back x' hx'] at e; rw [e])
    (fun s hs => by
      obtain ⟨x, hx, e⟩ := mY s hs
      rw [← e, back x hx]; exact hx)
    (by rw [← e0, back _ (mX 0 i0)]) (by rw [← e1, back _ (mX 1 i1)])
  refine ⟨c, d, hc, hd, fun s hs => ?_, fun s hs => ⟨h4 (mX s ⟨hs.1, hs.2.le⟩), (hc' s ⟨hs.1, hs.2.le⟩).2⟩⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  constructor
  · refine hY (hc' _ (hd' s hs').1).1 hs' ?_
    obtain ⟨x, hx, e⟩ := mY s hs'
    rw [(hc' _ (hd' s hs').1).2, (hd' s hs').2, ← e, back x hx]
  · refine h1 (hd' _ (hc' s hs').1).1 hs' ?_
    rw [(hd' _ (hc' s hs').1).2, (hc' s hs').2, back _ (mX s hs')]

end IGBlueprint.Lib.N72_8Fin.Tsd
