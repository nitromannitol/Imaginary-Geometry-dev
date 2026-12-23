import IGBlueprint.Lib.N44_2FinIdt
import IGBlueprint.Lib.N44_2FinTrl
import IGBlueprint.Lib.N44_2FinVal
import IGBlueprint.Lib.N44_2FinArc
import IGBlueprint.Lib.N43_5FinArmA
import IGBlueprint.Lib.N43_5FinGro
import IGBlueprint.Lib.N43_5FinJoi
import IGBlueprint.Lib.N43_5FinOddP
import IGBlueprint.Lib.N43_3Fin
import IGBlueprint.Lib.N43_4Fin

/-!
# Node 44.2, step `EdgeStep`: the record of a seed

`rec_of`: a measurable record of the two arms from a seed and of the mean given both, with the values `Sta` of this mean which do not depend on a
chart. `ae_link`: on a part `V` seen by the record, the mean and the mean of the first arc of another seed have the same boundary values on this arc.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd)
open IGBlueprint.Lib.N29_8Fin (Fi)

/-- The two arms and the mean. -/
abbrev Rc := (MatchedArm × MatchedArm) × HField

/-- The arms of a record. -/
def Rc.arm (y : Rc) (s : Side) : Curve := (s.select y.1.1 y.1.2).path

/-- The set removed by a record. -/
def Rs (y : Rc) : Set ℂ := tr y.1.1 ∪ tr y.1.2

theorem off_rs (y : Rc) : H \ Rs y = off2 (y.arm .left) (y.arm .right) := rfl

/-- **The values of the mean given the two arms** which do not depend on a chart. -/
structure Sta (K : ℝ) (w : Word) (L R : Curve) (M : HField) : Prop where
  harm : HarmonicDist M (off2 L R)
  grows : Grows (L.finiteTrace ∪ R.finiteTrace) M
  pieces : ∀ s, ∃ T : HField, poissonPieces K (off (Frame.armS s L R)) T ∧ inheritsOn (off (Frame.armS s L R)) (off2 L R) T M
  line : inheritsOn H (off2 L R) (regular hWin (w.mean K)) M

variable {P : Measure HField} {m : ℂ → ℝ} {Y : Type} [MeasurableSpace Y] {F F' : HField → Y} {S : Y → Set ℂ} {T T' : HField → HField}

/-- A kernel for a record which is almost surely the same. -/
theorem kern_congr (k : Kern P F S T) (hF : ∀ᵐ h ∂P, F' h = F h) (hT : ∀ᵐ h ∂P, T' h = T h) : Kern P F' S T' := by
  have e : readSigma P F' = readSigma P F := N42_1Fin.readSigma_congr hF
  refine ⟨k.meas.congr (hF.mono fun _ h => h.symm), k.sets, ?_, ⟨k.green.1.congr (hT.mono fun _ h => h.symm), fun B hB => ?_, fun φ => ?_⟩, ?_⟩
  · filter_upwards [k.isOpen, hF] with h h1 h2; rwa [h2]
  · rw [e]
    obtain ⟨C, hC, h1⟩ := k.green.2.1 B hB
    refine ⟨C, hC, ?_⟩
    filter_upwards [h1, hT] with h h2 h3
    rw [← h2]; show T' h ∈ B ↔ T h ∈ B; rw [h3]
  · rw [e]
    filter_upwards [k.green.2.2 φ, hF, hT] with h h1 h2 h3
    rw [h1, h2, h3]
  · filter_upwards [k.harm, hF, hT] with h h1 h2 h3
    rwa [h2, h3]

theorem ray_off {s : Side} {c : Curve} (h : c.finish ∈ s.physicalRay) : c.finish ∉ half := by
  obtain ⟨x, -, hx⟩ := h
  rintro ⟨y, hy, hxy⟩
  have : y = (x : ℂ) := OnePoint.coe_injective (hxy.trans hx.symm)
  rw [this] at hy
  exact lt_irrefl (0 : ℝ) (by simpa using (show 0 < ((x : ℝ) : ℂ).im from hy))

/-- **The record of a seed.** -/
theorem rec_of (h25 : R25.Repaired25_6) (h27 : type_of% @IGBlueprint.n27_6) {K : ℝ} {w : Word} {z : ℂ} (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) :
    ∃ W : HField → Rc, Measurable W ∧ Kern (w.field K) W Rs (fun h => (W h).2) ∧
      ∀ᵐ h ∂w.field K, (W h).1 = (armOf K w z .left h, armOf K w z .right h) ∧ Sta K w ((W h).arm .left) ((W h).arm .right) (W h).2 := by
  have h3 := N43_3Fin.n43_3_of h25 h27
  have h4 := N43_4Fin.n43_4
  have hA := armStep h25 h27
  have hm := mean_word K w
  have hfd := N11_1FinCap.gff_field w K
  have arcs := arcs_of h3 h4 hK hw hz
  obtain ⟨T₁, g₁, p₁⟩ := hA K w z .left hK hw hz
  obtain ⟨T₂, g₂, p₂⟩ := hA K w z .right hK hw hz
  have k₁ := kern_arm h3 hK hw hz .left g₁ (p₁.mono fun h hh => hh.1.1)
  have k₂ := kern_arm h3 hK hw hz .right g₂ (p₂.mono fun h hh => hh.1.1)
  obtain ⟨M, hM, k⟩ := joinStep _ _ _ _ tr tr T₁ T₂ hm hfd k₁ k₂
  have o₁ := oddStep _ _ _ (fun h => ((armOf K w z .left h, armOf K w z .right h), M h)) tr Rs T₁ M hm hfd k₁ k
    (N30_2Ker.readSigma_mono (f := fun y => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl))
    (arcs.mono fun h hh => ⟨subset_union_left, connected_off (ray_off hh.endL)⟩)
  have o₂ := oddStep _ _ _ (fun h => ((armOf K w z .left h, armOf K w z .right h), M h)) tr Rs T₂ M hm hfd k₂ k
    (N30_2Ker.readSigma_mono (f := fun y => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl))
    (arcs.mono fun h hh => ⟨subset_union_right, connected_off (ray_off hh.endR)⟩)
  obtain ⟨-, f, hf, he⟩ := (shape_of h3 hK hw hz).1
  have hfe : ∀ᵐ h ∂w.field K, f h = (armOf K w z .left h, armOf K w z .right h) := he
  have e : ∀ᵐ h ∂w.field K, (f h, M h) = ((armOf K w z .left h, armOf K w z .right h), M h) := hfe.mono fun h h1 => by rw [h1]
  refine ⟨fun h => (f h, M h), hf.prodMk hM, kern_congr k e (ae_of_all _ fun _ => rfl), ?_⟩
  filter_upwards [hfe, p₁, p₂, k.harm, k.isOpen, o₁, o₂, growStep _ _ _ _ M hm hfd k] with h a p q d o r s g
  refine ⟨a, ?_⟩
  have e1 : (f h).1 = armOf K w z .left h := by rw [a]
  have e2 : (f h).2 = armOf K w z .right h := by rw [a]
  show Sta K w (f h).1.path (f h).2.path (M h)
  rw [e1, e2]
  refine ⟨d, g, fun c => ?_, inherits_trans hm o sdiff_subset (sdiff_subset_sdiff_right subset_union_left) p.1.1 d p.2 r⟩
  cases c
  exacts [⟨_, p.1, r⟩, ⟨_, q.1, s⟩]

theorem rm_eq (y : RayStd × Curve) : H \ rm y = off y.2 := rfl

variable {W : HField → Rc} {F₀ : HField → RayStd × Curve} {T₀ : HField → HField}

/-- **The boundary values on the first arc of another seed.** -/
theorem ae_link (hm : Mean m) (hfd : GFF P id m) (k : Kern P W Rs T) (k₀ : Kern P F₀ rm T₀) (hc : ∀ᵐ h ∂P, (F₀ h).2.finish ∉ half) {V : HField → Set ℂ}
    (part : ∀ C, IsCompact C → MeasurableSet[readSigma P W] {h | C ⊆ V h}) (sub : ∀ h, V h ⊆ H)
    (comp : ∀ᵐ h ∂P, (V h).Nonempty → IsComp (H \ Rs (W h)) (V h)) (away : ∀ᵐ h ∂P, (V h).Nonempty → Disjoint (rm (F₀ h)) (V h)) :
    ∀ᵐ h ∂P, ∀ (X : HalfPath) (t : ℝ≥0) (e : ℝ), X.valid → e ≠ 0 → Ve X t e = V h → ∀ u : ℝ,
      (∀ᶠ y : ℝ in 𝓝 u, Fi X t y ≠ -e ∧ pt (Fe X t e y) ∈ (F₀ h).2.trace) →
        Tendsto (fun v => hvalue (T h) (Fe X t e v) - hvalue (T₀ h) (Fe X t e v)) (𝓝[H] (u : ℂ)) (𝓝 0) := by
  obtain ⟨N, -, kJ⟩ := joinStep _ _ _ _ Rs rm T T₀ hm hfd k k₀
  have l1 : readSigma P W ≤ readSigma P fun h => ((W h, F₀ h), N h) :=
    N30_2Ker.readSigma_mono (f := fun y => y.1.1) (measurable_fst.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have l2 : readSigma P F₀ ≤ readSigma P fun h => ((W h, F₀ h), N h) :=
    N30_2Ker.readSigma_mono (f := fun y => y.1.2) (measurable_snd.comp measurable_fst) (ae_of_all _ fun _ => rfl)
  have cJ : ∀ᵐ h ∂P, (V h).Nonempty → IsComp (H \ (Rs (W h) ∪ rm (F₀ h))) (V h) := by
    filter_upwards [comp, away] with h h1 h2 hn
    refine comp_less (h1 hn) (sdiff_subset_sdiff_right subset_union_left) fun v hv => ⟨sub h hv, fun h3 => ?_⟩
    rcases h3 with h3 | h3
    · exact (SphereTopology.isComp_subset (h1 hn) hv).2 h3
    · exact disjoint_left.1 (h2 hn) h3 hv
  have hv := loc_val hfd k kJ ⟨l1, part, sub, comp, cJ⟩
  have ho := oddStep _ _ _ (fun h => ((W h, F₀ h), N h)) rm (fun y => Rs y.1.1 ∪ rm y.1.2) T₀ N hm hfd k₀ kJ l2
    (hc.mono fun h hh => ⟨subset_union_right, connected_off hh⟩)
  filter_upwards [hv, ho, k₀.harm, kJ.harm, kJ.isOpen, cJ] with h a1 a2 a3 a4 a5 a6 X t e hX he hVe u hu
  have hcf := Fe_conf (X := X) (t := t) hX he
  have hne : (V h).Nonempty := ⟨_, by rw [← hVe]; exact hcf.2.mapsTo (show Complex.I ∈ H by show 0 < Complex.I.im; simp)⟩
  have hVB : V h ⊆ H \ (Rs (W h) ∪ rm (F₀ h)) := SphereTopology.isComp_subset (a6 hne)
  have hBA : H \ (Rs (W h) ∪ rm (F₀ h)) ⊆ H \ rm (F₀ h) := sdiff_subset_sdiff_right subset_union_right
  rw [hVe] at hcf
  obtain ⟨r, hr⟩ := arc_bank (c := (F₀ h).2) hX he (hVe.subset.trans (hVB.trans hBA)) hu
  refine (same_bank sdiff_subset a5 hBA a3 a4 a2 hVB hcf hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv'
  rw [a1 (hcf.2.mapsTo hv')]

end IGBlueprint.Lib.N44_2Fin
