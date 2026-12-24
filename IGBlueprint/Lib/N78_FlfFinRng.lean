import IGBlueprint.Lib.N78_FlfFinWay
import IGBlueprint.Lib.N78_StubHull
import IGBlueprint.Lib.N78_FirstAccess
import IGBlueprint.Lib.N78_RingLift
import IGBlueprint.Lib.N80_3FinGrwCom

/-!
# 78.1, the lift of the first path: the ring map of a given cut, and the lift

`ring_data`: a marked cut at a single tip has the ring data of `N78_CutMap` with its own modulus (the modulus is a function of the outer observation
and the stub). `exists_way`: the piece of the path from the tip to its exit has a lift to the closed strip (`lift_closed`, `first_access`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_FlfFin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_CutMap IGBlueprint.Lib.N77_2Fin

theorem ring_data {I : AnnularCut} (hI : I.marked) {A : Curve} (hg : stubGeometry A) {s : ℝ} (hst : singleTip A s)
    (hs : I.stub = orderedPrefix A s) :
    ∃ f : ℂ → ℂ, RingData (chartSet I.outer I.stub) I.modulus f ∧ I.map = cutMap I.outer I.modulus f := by
  set e := coordinateRay A with he
  obtain ⟨h0, h1, -⟩ := N78_TipFacts.tip_facts A hg s hst
  have hgen : e.generated := hg.2.1
  have hb : e.banksAt s := hg.2.2.2.2.2.2.2 s hst
  have hs' : I.stub = e.prefixTo s := hs
  have hM := hI.1
  have hFF : stubFill (e.prefixTo s) ⊆ I.outer.region := hs' ▸ hI.2.1
  have hstart : (e.prefixTo s).start = pt 0 := N27_1.PrefixState.start_prefixTo hgen s
  have hfin : (e.prefixTo s).finish = pt (e.η s) := N27_1.PrefixState.finish_prefixTo hgen s
  have hne : (e.prefixTo s).finish ≠ pt 0 := by rw [hfin]; exact fun h => h0 (OnePoint.coe_injective h)
  obtain ⟨hK, hKc, hnt, hsub, hD, hl⟩ := N78_StubHull.stub_hull hM hstart hne hFF
  obtain ⟨L, hL, f, f1, f2, f3, f4, f5, f6⟩ :=
    N78_RingMap.ring_uniformization (chartSet I.outer (e.prefixTo s)) hK hKc hsub hnt hD hl
  have hR : RingData (chartSet I.outer (e.prefixTo s)) L f := ⟨hL, f1, f2, f3, f4, f5, f6⟩
  obtain ⟨d, φ, hJ, -⟩ := N78_StubBanks.exists_cut hM hgen hb h0 h1 hFF hR
  set J : AnnularCut := ⟨I.outer, e.prefixTo s, s, L, d, φ⟩ with hJd
  have hfill : J.fill = I.fill := by unfold AnnularCut.fill; rw [hs']
  have hLI : L = I.modulus := le_antisymm (N80_3Fin.Grw.modulus_mono hI hJ rfl hfill.ge) (N80_3Fin.Grw.modulus_mono hJ hI rfl hfill.le)
  rw [← hs'] at hR hFF
  rw [hLI] at hR
  exact ⟨f, hR, (cut_map hM hFF hR I rfl rfl rfl).1⟩

/-- **The lift** of the piece of the path from the tip to its exit. -/
theorem exists_way {I : AnnularCut} (hI : I.marked) {a : Passage} {A : Curve} (hc : Cuts a.pos) (hA : a.lifts A)
    (hg : stubGeometry A) {s : ℝ} (hst : singleTip A s) (hs : I.stub = orderedPrefix A s) {t₂ : ℝ}
    (h12 : (coordinateRay A).capTime A s < t₂) (h2 : t₂ < 1) (hin : ∀ t ∈ Ico ((coordinateRay A).capTime A s) t₂, A.run t ∈ I.outer.region)
    (hout : A.run t₂ ∉ I.outer.region) :
    ∃ β : ℝ → ℂ, Way I A ((coordinateRay A).capTime A s) t₂ β ∧ (∀ t ∈ Ico (0:ℝ) 1, (β t).re < I.modulus) ∧ (β 1).re = I.modulus := by
  obtain ⟨f, hR, hmap⟩ := ring_data hI hg hst hs
  set t₁ := (coordinateRay A).capTime A s with ht₁
  set γ : ℝ → Sph := fun t => A.run (t₁ + (t₂ - t₁) * t) with hγ
  have hd := sub_pos.2 h12
  have hin' : ∀ t ∈ Ico (0:ℝ) 1, γ t ∈ I.outer.region := fun t ht => by
    have h3 : (t₂ - t₁) * t < t₂ - t₁ := mul_lt_of_lt_one_right hd ht.2
    exact hin _ ⟨le_add_of_nonneg_right (mul_nonneg hd.le ht.1), by linarith⟩
  have hγ1 : γ 1 ∉ I.outer.region := by
    show A.run (t₁ + (t₂ - t₁) * 1) ∉ _
    rwa [mul_one, add_sub_cancel]
  have hcont : Continuous γ := (N17_2Window.continuous_run A).comp (by fun_prop)
  obtain ⟨g1, g2⟩ := N78_FirstAccess.first_access hc hA hg s (chart_extended hI.1).1.2.1.1 rfl h12 h2.le (γ := γ) (fun _ => rfl) hin'
  rw [← hs] at g1 g2
  obtain ⟨β, b1, b2, b3, b4, b5, b6, b7⟩ := N78_RingLift.lift_closed hI.1 hI.2.1 hR hcont.continuousOn hin' hγ1 g1 fun u hu _ => g2 u hu
  have hreads : ∀ t ∈ Icc (0:ℝ) 1, I.logPoint (β t) = γ t := fun t ht => by
    unfold AnnularCut.logPoint; rw [hmap]; exact b2 t ht
  have hsub : N78_RingLift.freeTimes I.outer I.stub γ ⊆ {t | t ∈ Icc (0:ℝ) 1 ∧ β t ∈ I.openStrip} := fun t ht => ⟨ht.1, b6 t ht⟩
  refine ⟨β, ⟨h12, h2, b1.continuousOn, b3, b7 0 ⟨le_rfl, zero_le_one⟩ ?_, hreads, fun u hu => closure_mono hsub (g1 hu)⟩, b4, b5⟩
  -- the tip is on the stub
  have h3 : γ 0 = I.stub.finish := by
    show A.run (t₁ + (t₂ - t₁) * 0) = _
    rw [mul_zero, add_zero, hs, ht₁, N78_TipFacts.run_capTime hg]
    exact (N27_1.PrefixState.finish_prefixTo hg.2.1 s).symm
  rw [h3]
  exact fun hcp => connectedComponentIn_subset _ _ hcp ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

end IGBlueprint.Lib.N78_FlfFin
