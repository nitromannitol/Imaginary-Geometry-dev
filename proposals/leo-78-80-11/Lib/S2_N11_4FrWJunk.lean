import IGBlueprint.Lib.N11_4FrWRoom
import IGBlueprint.Lib.N14_1FinTrcRomDefs
import IGBlueprint.Lib.S2_N11_4FreDefs
import IGBlueprint.Lib.S2_N11_4FrVRev

/-!
# Node 11.4: `Tube.beyond` for words with marks

`Tube.beyond` asks for room for ALL stages with a slit up to `t`. The driver of a stage may jump after `t`. Then the
images of the marks are the unspecified number `junk t` (`junk_image`), so that `Tube.beyond` for a word with a mark says
something about this number (`beyond_junk`). `RearRoomStep` has such words, so it cannot be proved as it is written
(`rear_junk`). `beyondC` is the clause for continuous drivers; it gives `beyondU`, with which node 11.3 is proved
(`N14_1FinTrcRomMkv`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4 InteractingSLE InteractingSLE.MartChar.RealFlow
open QuantumZipper (H fwdHull fwdMap fwdMapInv IsForwardSol)

/-- The unspecified function which `Stage.imageOf` gives for a driver which is not continuous. -/
def junk : ℝ≥0 → ℝ := Classical.epsilon fun _ : ℝ≥0 → ℝ => False

/-- Every slit is also a slit of a stage whose driver is NOT continuous. -/
theorem stage_jump {a : Stage} {t : ℝ≥0} (h : SlitMap a t) :
    ∃ b : Stage, SlitMap b t ∧ b.segment t = a.segment t ∧ b.W t = a.W t ∧ ¬ Continuous b.W := by
  obtain ⟨hg, ht, ht0, hs⟩ := h
  obtain ⟨T, htT, hT⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have htT' : t < T := ENNReal.coe_lt_coe.1 htT
  set b : Stage := ⟨⟨fun s => if s ≤ T then a.W s else a.W T + 1, a.V, T⟩, fun s => a.η (min s T)⟩ with hb
  have hrd : ∀ r ∈ Icc (0 : ℝ) T, b.toDrive.realDriver r = a.toDrive.realDriver r := fun r hr => by
    show (if r.toNNReal ≤ T then a.W r.toNNReal else a.W T + 1) = a.W r.toNNReal
    rw [ite_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  have hη : ∀ s ≤ T, b.η s = a.η s := fun s hs => by
    show a.η (min s T) = a.η s
    rw [min_eq_left hs]
  have hgb : b.generated := by
    refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun s hs => ?_, fun s hs => ?_, fun e => ?_⟩
    · rw [hη 0 zero_le]; exact hg.1.1
    · refine (hg.1.2.1.mono fun s (hs : (s : ℝ≥0∞) ≤ T) => hs.trans hT.le).congr fun s hs => ?_
      exact hη s (ENNReal.coe_le_coe.1 hs)
    · have hsT : s < T := ENNReal.coe_lt_coe.1 hs
      have h1 := hg.1.2.2 s ((ENNReal.coe_lt_coe.2 hsT).trans hT)
      have e1 : fwdHull (fun x : ℝ => b.W x.toNNReal) s = fwdHull (fun x : ℝ => a.W x.toNNReal) s :=
        fwdHull_eq_of_eqOn s.coe_nonneg (NNReal.coe_lt_coe.2 hsT) hrd
      have e2 : b.η '' Icc 0 s = a.η '' Icc 0 s := image_congr fun r hr => hη r (hr.2.trans hsT.le)
      rw [e1, e2]
      exact h1
    · rw [hη s (ENNReal.coe_le_coe.1 hs)]
      exact hg.2.1 s (hs.trans hT.le)
    · have h1 : T ≤ s := ENNReal.coe_le_coe.1 hs
      show a.η (min s T) = a.η (min (T : ℝ≥0∞).toNNReal T)
      rw [min_eq_right h1, ENNReal.toNNReal_coe, min_self]
    · exact absurd e ENNReal.coe_ne_top
  have hseg : b.segment t = a.segment t := by
    unfold Stage.segment Curve.ofFun
    refine congrArg _ (congrArg _ (funext fun p => propext (forall_congr' fun u => ?_)))
    dsimp only
    rw [hη _ ((Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2)).trans htT'.le)]
  refine ⟨b, ⟨hgb, htT, ht0, hseg ▸ hs⟩, hseg, ite_eq_left htT'.le, fun hc => ?_⟩
  have h1 : Tendsto b.W (𝓝[>] T) (𝓝 (a.W T)) := by
    have := (hc.tendsto T).mono_left (nhdsWithin_le_nhds (s := Ioi T))
    rwa [show b.W T = a.W T from ite_eq_left le_rfl] at this
  have h2 : Tendsto b.W (𝓝[>] T) (𝓝 (a.W T + 1)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (ite_eq_right (not_le.2 hs)).symm)
  have := tendsto_nhds_unique h1 h2
  linarith

/-- **`Tube.beyond` for a word with one mark speaks about the unspecified number `junk t`.** -/
theorem beyond_junk {T : Tube} {d : ChordData} {r : Side → ℝ} {δ m q : ℝ} {c : Curve} {s : Side} (hδ : 0 < δ)
    (hw : d.w.atSide s = [(0, 0), (s.sign * m, q)]) (hq : q ≠ 0) (h : T.beyond d r δ c)
    {a : Stage} {t : ℝ≥0} (ha : SlitMap a t) (hc : (a.segment t).map d.f = c) : junk t ≠ a.W t := by
  obtain ⟨b, hb, hseg, hWt, hbc⟩ := stage_jump ha
  obtain ⟨β, hβ, hcum, -⟩ := h b t hb (hseg ▸ hc)
  intro e
  have h1 := (hcum s 0 le_rfl).1 (mul_pos hδ hβ)
  have h2 : b.imageOf s (s.sign * m) t = b.W t := by
    rw [junk_image hbc, hWt]
    exact e
  rw [after_cum hw, h2, sub_self, abs_zero, ite_eq_left le_rfl, ite_self, zero_add] at h1
  exact hq h1

/-- **Room after the cut `c`, for the stages with a continuous driver.** -/
def beyondC (T : Tube) (d : ChordData) (r : Side → ℝ) (δ : ℝ) (c : Curve) : Prop :=
  ∀ (a : Stage) (t : ℝ≥0), Continuous a.W → SlitMap a t → (a.segment t).map d.f = c → T.room (d.after a t) r δ

theorem beyondC_of_beyond {T : Tube} {d : ChordData} {r : Side → ℝ} {δ : ℝ} {c : Curve}
    (h : T.beyond d r δ c) : beyondC T d r δ c := fun a t _ => h a t

/-- For words of weight zero nothing changes: `beyondC` is what node 11.3 needs. -/
theorem beyondU_of_beyondC {T : Tube} {d : ChordData} {r : Side → ℝ} {δ : ℝ} {c : Curve}
    (h : beyondC T d r δ c) : N14_1FinTrcRom.beyondU T d r δ c := fun a t hu hs hc => h a t hu.good.2.2.1.1 hs hc

open IGBlueprint.Lib.N11_4Fre in
/-- **P6 with the clause for continuous drivers.** -/
def RearRoomStepC : Prop := ∀ (J : Junction), J.OK → ∀ (r₀ : ℝ) (K₁ U S : Set Sph), FreeDomain J r₀ K₁ U S →
  ∀ (r : Side → ℝ) (a : ChordData) (b ℓ : Side → ℝ), FreeChart J r r₀ K₁ U a b ℓ →
    (∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ (J.box .free).F.K, ∀ u, (J.box .free).F.rear u →
      (J.box .free).F.segment u = c →
      beyondC (J.box .free).X.longer a.reverse (r ∘ Side.opp) δ u

open IGBlueprint.Lib.N11_4Fre in
/-- **What P6 as it is written says about the unspecified number**: `junk t` is not the end of the driver, for every
slit over a rear segment and every weight `r`. Nothing is known about `junk t`. -/
theorem rear_junk (h : RearRoomStep) {J : Junction} (hJ : J.OK) {r₀ : ℝ} {K₁ U S : Set Sph}
    (D : FreeDomain J r₀ K₁ U S) {r : Side → ℝ} {a : ChordData} {b ℓ : Side → ℝ} (C : FreeChart J r r₀ K₁ U a b ℓ)
    (hu : ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c) {s : Side} (hr : r s ≠ 0)
    {st : Stage} {t : ℝ≥0} (hs : SlitMap st t) (hrear : (J.box .free).F.rear ((st.segment t).map a.reverse.f))
    (hK : (J.box .free).F.segment ((st.segment t).map a.reverse.f) ∈ (J.box .free).F.K) : junk t ≠ st.W t := by
  obtain ⟨δ, hδ, h1⟩ := h J hJ r₀ K₁ U S D r a b ℓ C hu
  have h2 := h1 _ hK _ hrear rfl
  have hw := N11_4FrV.check_word C s.opp
  refine beyond_junk (q := r s.opp.opp) hδ hw ?_ h2 hs rfl
  cases s <;> exact hr

end IGBlueprint.Lib.N11_4FrW
