import IGBlueprint.Lib.N11_3FinAft
import IGBlueprint.Lib.N11_3FinGeo
import IGBlueprint.Lib.N11_3FinMar
import IGBlueprint.Lib.N6_4FinStage

/-! # Node 11.3: the rest of the path after a fixed part, in the chart of that part

`follow_low`: if the tube has room beyond an arc, then a chord with the reworded word, read in the chart after the arc,
follows the tube with a probability which is at least the constant of 11.2. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_3Fin

open IGBlueprint IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N11_1FinFin InteractingSLE.MartChar.RealFlow

local notation "I" => unitInterval

variable {d : ChordData} {a : Stage} {t : ℝ≥0} {w : Word} {k δ p : ℝ} {T : Tube} {r : Side → ℝ} {Z : Set Sph}

theorem wordM_of_fine (h : N6_4Fin.Fine w a) : a ∈ wordM w := by
  intro q
  have hW := continuous_realDriver h.good
  rw [InteractingSLE.Theorem14.GW2Bh.imgStateRead_eq _ _ h.good.2.2.1.1.continuousOn]
  unfold imgSt InteractingSLE.Theorem14.GW2Sdg.imgState
  have he : EqOn (InteractingSLE.frozenDrive a.W ((q : ℝ).toNNReal : ℝ)) a.toDrive.realDriver
      (Icc (0 : ℝ) ((q : ℝ).toNNReal : ℝ)) := fun r hr => InteractingSLE.frozenDrive_eq hr
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · exact (h.left i _).trans (congrArg Neg.neg (InteractingSLE.Sec7.Lemma71B.rightImg_congr
      (w := fun s => -InteractingSLE.frozenDrive a.W ((q : ℝ).toNNReal : ℝ) s) hW.neg (NNReal.coe_nonneg _)
      (fun r hr => congrArg Neg.neg (he hr)) (-w.xL i)).symm)
  · exact (h.right j _).trans (InteractingSLE.Sec7.Lemma71B.rightImg_congr hW (NNReal.coe_nonneg _) he (w.xR j)).symm

/-- What is used of almost every stage of a legal word. -/
structure Usable (w : Word) (a : Stage) : Prop where
  good : a ∈ GoodSt
  word : a ∈ wordM w
  inj : Function.Injective a.η
  legal : ∀ t : ℝ≥0, (a.reword w t).legal

theorem ae_usable (hk : ordinary k) (hw : w.legal) (hr : w.ready) : ∀ᵐ a ∂stageLaw k w, Usable w a := by
  have h1 := N6_4Fin.ae_fine hk.1 hw
  filter_upwards [h1, N7_2Fin.ae_facts hk hr, N15_4Fin.ae_legal_all hk.1 hw (h1.mono fun a h => h.good.2.1)
    (h1.mono fun a h => h.good.2.2.1)] with a a1 a2 a3
  refine ⟨a1.good, wordM_of_fine a1, fun s t e => ?_, a3⟩
  have h2 := a2.2.2.1.1
  rw [a1.good.2.1] at h2
  exact h2 ENNReal.coe_lt_top ENNReal.coe_lt_top e

theorem segment_simple (hg : a.generated) (hl : a.life = ⊤) (hi : Function.Injective a.η) (ht : 0 < t) :
    (a.segment t).Simple := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated (by simpa [hl] using hg)
  refine simple_ofFun (F := fun u : ℝ => pt (a.η ((t : ℝ) * u).toNNReal)) ?_ fun u hu v hv e => ?_
  · exact (OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (by fun_prop)))).continuousOn
  · have h1 := hi (OnePoint.coe_injective e)
    have ht' : (0 : ℝ) < t := ht
    rw [Real.toNNReal_eq_toNNReal_iff (mul_nonneg ht'.le hu.1) (mul_nonneg ht'.le hv.1)] at h1
    exact mul_left_cancel₀ ht'.ne' h1

/-! ### The first hit and a chart -/

theorem seg_map {F : ℝ → Sph} {g : SphereMap} (hF : ContinuousOn F I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hFh : MapsTo F I (closure half)) (hg : ContinuousOn g (closure half)) : (seg F x y).map g = seg (g ∘ F) x y :=
  map_path (seg_cont hF hx hy) (hg.mono (by rintro _ ⟨v, hv, rfl⟩; exact hFh (mid_mem hx hy hv)))

/-- **The first hit and the rest, read in a chart.** -/
theorem through_map {c : Curve} {f : SphereMap} (hc : c.trace ⊆ closure half) (hf : ContinuousOn f (closure half))
    (hZ : IsClosed Z) : let K := closure half ∩ f ⁻¹' Z
    (c.map f).through Z = (c.through K).map f ∧ (c.map f).after ((c.map f).through Z) = (c.after (c.through K)).map f ∧
      (((c.map f).through Z).finish ∈ Z → ∃ t : unitInterval, c.rep t ∈ K) := by
  intro K
  have hK : IsClosed K := hf.preimage_isClosed_of_isClosed isClosed_closure hZ
  have hz := run_cont c
  have hm : MapsTo c.run I (closure half) := fun s hs => hc ⟨s, hs, rfl⟩
  have hG : ContinuousOn (f ∘ c.run) I := hf.comp hz hm
  have e0 : c.map f = seg (f ∘ c.run) 0 1 := by rw [seg_all]; rfl
  have hKZ : ∀ s ∈ I, c.run s ∈ K ↔ (f ∘ c.run) s ∈ Z := fun s hs => ⟨fun h => h.2, fun h => ⟨hm hs, h⟩⟩
  obtain ⟨x, hx, a1, a2, a3⟩ := seg_through hz I0 I1 hK
  obtain ⟨y, hy, b1, b2, b3⟩ := seg_through hG I0 I1 hZ
  simp only [sub_zero, one_mul, zero_add] at a1 a2 a3 b1 b2 b3
  have hxy : y = x := by
    rcases lt_trichotomy y x with h | h | h
    · exact absurd ((hKZ y hy).2 (b2 (h.trans_le hx.2))) (a1 y hy h)
    · exact h
    · exact absurd ((hKZ x hx).1 (a2 (h.trans_le hy.2))) (b1 x hx h)
  subst hxy
  have t1 : c.through K = seg c.run 0 y := by conv_lhs => rw [seg_run c]
                                              exact a3
  have t2 : (c.map f).through Z = seg (f ∘ c.run) 0 y := by rw [e0]; exact b3
  have u1 : c.after (c.through K) = seg c.run y 1 := by
    have h := seg_after hz I0 I1 hy
    simp only [sub_zero, one_mul, zero_add] at h
    rw [t1]
    exact (congrArg (fun z : Curve => z.after (seg c.run 0 y)) (seg_run c)).trans h
  have u2 : (c.map f).after ((c.map f).through Z) = seg (f ∘ c.run) y 1 := by
    have h := seg_after hG I0 I1 hy
    simp only [sub_zero, one_mul, zero_add] at h
    rw [t2, e0]; exact h
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [t1, t2, seg_map hz I0 hy hm hf]
  · rw [u1, u2, seg_map hz hy I1 hm hf]
  · rw [t2, (seg_ends hG I0 hy).2] at h
    exact mem_trace_rep.2 ⟨c.run y, ⟨y, hy, rfl⟩, (hKZ y hy).2 h⟩

theorem through_start (z : Curve) (hZ : IsClosed Z) : (z.through Z).start = z.start := by
  have hz := run_cont z
  obtain ⟨x, hx, -, -, a3⟩ := seg_through hz I0 I1 hZ
  simp only [sub_zero, one_mul, zero_add] at a3
  have h : z.through Z = seg z.run 0 x := by conv_lhs => rw [seg_run z]
                                             exact a3
  rw [h, (seg_ends hz I0 hx).1]; rfl

/-! ### The lower bound after a part -/

/-- **The lower bound for the rest after a fixed arc.** -/
theorem follow_low (hk : ordinary k) (hd : d.good) (hl : d.w.legal) (hu : Usable d.w a) (ht : 0 < t)
    (h2 : (d.after a t).good → T.room (d.after a t) r δ → p ≤ (T.complete (d.after a t) k).real univ)
    (hb : T.beyond d r δ ((a.segment t).map d.f)) :
    ENNReal.ofReal p ≤ chordal k (a.reword d.w t) {e | e.trace ⊆ closure half ∧
      T.follows ((e.map (segChart (a.segment t))).map d.f)} := by
  have ha := hu.good
  have hw : (d.after a t).w = a.reword d.w t := after_word hd.1.1 ha hu.word t
  have hrd : (a.reword d.w t).ready := N5_2.ready_of_legal (hu.legal t)
  have hg : (d.after a t).good := after_good hd ha ht (hw ▸ hrd)
  have hroom := hb a t ⟨ha.1, by rw [ha.2.1]; exact ENNReal.coe_lt_top, ht, segment_simple ha.1 ha.2.1 hu.inj ht⟩ rfl
  have h3 := h2 hg hroom
  obtain ⟨m1, m2⟩ := zip_maps ha ht
  have := N11_3Fin.law_prob hk hg
  refine (ENNReal.ofReal_le_ofReal h3).trans (ENNReal.ofReal_toReal_le.trans ?_)
  have hae := ae_trace_half hk hrd
  unfold Tube.complete inChart
  rw [hw, Measure.map_apply_of_aemeasurable (N17_2Chart.aemeasurable_map half_compact hg.2.1.2
    (ae_restrict_of_ae hae)) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  refine measure_mono_ae ?_
  filter_upwards [hae] with e he
  rintro ⟨-, h4⟩
  refine ⟨he, ?_⟩
  rw [N17_2Chart.map_congr he (segChart_spec ha ht), N17_2Chart.map_map half_compact half_compact he m2 m1 hd.2.1.2]
  exact h4

end IGBlueprint.Lib.N11_3Fin
