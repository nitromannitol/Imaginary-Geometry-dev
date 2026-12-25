import MoT.S13XA
import MoT.Sk13Def

/-!
# 13.X, part C: readings of area and length, regular chains in the mirror
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S13X

open MoT.Anc MoT.Sk13

variable {γ : ℝ}

theorem neg_map_apply (ν : Measure ℝ) (B : Set ℝ) : ν.map Neg.neg B = ν (Neg.neg ⁻¹' B) := (MeasurableEquiv.neg ℝ).map_apply B

theorem qArea_flip (h : HField) : qArea γ (flip h) = (qArea γ h).map sg := qArea_mir mi_half (mir_flip h)
theorem qLen_flip (h : HField) : qLen γ (flip h) = (qLen γ h).map Neg.neg := qLen_mir (mir_flip h)

theorem bankLen_flip (h : HField) (s : Side) : bankLen γ (flip h) s = bankLen γ h s.opp := by
  unfold bankLen
  rw [qLen_flip, Measure.map_map (measurable_const_mul _) measurable_neg]
  congr 2
  funext x
  cases s <;> simp [Side.sign, Side.opp]

theorem bankTotal_flip (h : HField) (s : Side) : bankTotal γ (flip h) s = bankTotal γ h s.opp := by
  unfold bankTotal; rw [bankLen_flip]

/-! ## Readings -/

theorem diffuse_map {X : Type} [TopologicalSpace X] [MeasurableSpace X] {e : X → X} (hc : Continuous e) (hi : ∀ x, e (e x) = x)
    {μ : Measure X} (hm : ∀ B, μ.map e B = μ (e ⁻¹' B)) {S S' : Set X} (hS : ∀ x ∈ S, e x ∈ S') (h : diffuseSupport S' μ) :
    diffuseSupport S (μ.map e) := by
  have hp : ∀ x, e ⁻¹' {x} = {e x} := fun x => by
    ext y; exact ⟨fun hy => by rw [← (hy : e y = x), hi]; rfl, fun hy => by rw [(hy : y = e x)]; exact hi x⟩
  refine ⟨fun x => by rw [hm, hp]; exact h.1 _, fun B hB ho hn => ?_⟩
  rw [hm]
  refine h.2 _ (fun x hx => ?_) (ho.preimage hc) ?_
  · rw [← hi x]; exact hS _ (hB hx)
  · obtain ⟨x, hx⟩ := hn
    exact ⟨e x, by rwa [mem_preimage, hi]⟩

theorem withDensity_map {X : Type} [MeasurableSpace X] (e : X ≃ᵐ X) (_ : ∀ x, e (e x) = x) (μ : Measure X) (f : X → ℝ≥0∞) :
    (μ.withDensity fun x => f (e x)).map e = (μ.map e).withDensity f := by
  refine Measure.ext fun B hB => ?_
  rw [e.map_apply, withDensity_apply _ (e.measurable hB), withDensity_apply _ hB, ← lintegral_indicator (e.measurable hB), ← lintegral_indicator hB,
    lintegral_map_equiv]
  rfl

/-- **Area in the mirror.** -/
theorem area_flip {h : HField} (H : AreaReadings γ h) : AreaReadings γ (flip h) where
  limit := by
    rw [qArea_flip]
    exact vague_mir mi_half (mir_flip h) H.limit
  diffuse := by
    rw [qArea_flip]
    exact diffuse_map sg_cont sg_sg (sg_map_apply _) (fun z hz => (mi_half _).2 (by rwa [sg_sg])) H.diffuse
  add u hu := by
    have hu' : ContinuousOn (fun z => u (sg z)) (points hWin) := hu.comp sg_cont.continuousOn fun z hz => (mi_half z).1 hz
    have h1 := (mir_flip h).add (hu.locallyIntegrableOn hWin.isOpen.measurableSet) (hu'.locallyIntegrableOn hWin.isOpen.measurableSet)
    rw [qArea_mir mi_half h1, H.add _ hu', qArea_flip]
    exact withDensity_map sgH.toMeasurableEquiv sg_sg _ fun z => ENNReal.ofReal (Real.exp (γ * u z))
  chart V ψ hψ B hB hBm := by
    have h1 := Mir.chg (γ := γ) (mi_mW V) mi_half (mir_flip h) hψ
    have hψ' := mC_conf (mi_mW V) mi_half hψ
    rw [qArea_mir (mi_mW V) h1, sg_map_apply, H.chart _ _ hψ' _ (show sg ⁻¹' B ⊆ points (mW V) from fun z hz => hB hz) (sg_meas hBm), qArea_flip, sg_map_apply]
    congr 1
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨sg z, hz, by simp only [mC, sg_sg]⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨sg z, by rwa [mem_preimage, sg_sg], by simp only [mC, sg_sg, e]⟩

/-- **Length in the mirror.** -/
theorem length_flip {h : HField} (H : LengthReadings γ h) : LengthReadings γ (flip h) where
  limit := by
    rw [qLen_flip]
    exact vagueR_mir (mir_flip h) (by rw [neg_zero_compl]; exact H.limit)
  diffuse := by
    rw [qLen_flip]
    exact diffuse_map continuous_neg neg_neg (neg_map_apply _) (fun z hz => by simpa using hz) H.diffuse
  add u hu := by
    have hu' : ContinuousOn (fun z => u (sg z)) {z | 0 ≤ z.im ∧ z ≠ 0} := hu.comp sg_cont.continuousOn fun z hz => by
      refine ⟨by rw [sg_im]; exact hz.1, fun e => hz.2 ?_⟩
      rw [← norm_eq_zero, ← norm_sg, e, norm_zero]
    have hsub : points hWin ⊆ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun z hz => by
      have hz' : 0 < z.im := hz
      exact ⟨hz'.le, fun e => by simp [e] at hz'⟩
    have h1 := (mir_flip h).add ((hu.mono hsub).locallyIntegrableOn hWin.isOpen.measurableSet)
      ((hu'.mono hsub).locallyIntegrableOn hWin.isOpen.measurableSet)
    rw [qLen_mir h1, H.add _ hu', qLen_flip]
    simp only [sg_real]
    exact withDensity_map (MeasurableEquiv.neg ℝ) neg_neg _ fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x))
  chart ψ hψ I hI g hg B hB hBm := by
    have h1 := Mir.chg (γ := γ) mi_half mi_half (mir_flip h) hψ
    have hψ' := mC_conf mi_half mi_half hψ
    have hg' : ∀ x ∈ -I, (fun y => -g (-y)) x ≠ 0 ∧ Tendsto (mC ψ) (𝓝[points hWin] (x : ℂ)) (𝓝 (((fun y => -g (-y)) x : ℝ) : ℂ)) := fun x hx => by
      obtain ⟨a1, a2⟩ := hg (-x) hx
      refine ⟨neg_ne_zero.2 a1, ?_⟩
      have a3 : Tendsto sg (𝓝[points hWin] (x : ℂ)) (𝓝[points hWin] ((-x : ℝ) : ℂ)) := by
        rw [← sg_real]
        exact sg_cont.continuousWithinAt.tendsto_nhdsWithin fun z hz => (mi_half z).1 hz
      have a4 := (sg_cont.tendsto _).comp (a2.comp a3)
      rw [sg_real] at a4
      exact a4
    rw [qLenOn_mir hI h1, neg_map_apply, H.chart _ hψ' _ hI.neg _ hg' _ (show Neg.neg ⁻¹' B ⊆ -I from fun x hx => hB hx) (measurable_neg hBm), qLen_flip, neg_map_apply]
    congr 1
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨-z, hz, by simp⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨-z, by simpa using hz, by simp [e]⟩

/-! ## Chains -/

theorem flip_some {r : RawChain HField} {i : ℕ} {l : ℝ} {g : HField} (h : r.map flip i = some (l, g)) : ∃ h', r i = some (l, h') ∧ g = flip h' := by
  simp only [RawChain.map, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨⟨l', x⟩, h1, rfl, h2⟩ := h
  exact ⟨x, h1, h2.symm⟩

theorem flip_isSome (r : RawChain HField) (i : ℕ) : (r.map flip i).isSome = (r i).isSome := by simp [RawChain.map]

theorem flip_lab (r : RawChain HField) (i : ℕ) : lab (r.map flip) i = lab r i := by
  show (((r i).map _).map _).getD 0 = ((r i).map _).getD 0
  cases r i <;> rfl

theorem flip_fieldAt {r : RawChain HField} {i : ℕ} (h : (r i).isSome) : fieldAt (r.map flip) i = flip (fieldAt r i) := by
  obtain ⟨⟨l, x⟩, hx⟩ := Option.isSome_iff_exists.1 h
  simp [fieldAt, RawChain.map, hx]

/-- The length of the earlier beads. -/
theorem prefix_flip (r : RawChain HField) (s : Side) (m : ℕ) :
    (∑' j, if (r.map flip j).isSome ∧ lab (r.map flip) j < lab (r.map flip) m then bankTotal γ (fieldAt (r.map flip) j) s else 0) =
      ∑' j, if (r j).isSome ∧ lab r j < lab r m then bankTotal γ (fieldAt r j) s.opp else 0 := by
  refine tsum_congr fun j => ?_
  rw [flip_isSome, flip_lab, flip_lab]
  split_ifs with h
  · rw [flip_fieldAt h.1, bankTotal_flip]
  · rfl

/-- **A regular chain stays regular.** -/
theorem reg_flip {r : RawChain HField} (h : RegChain γ r) : RegChain γ (r.map flip) where
  labels i j hi hj e := by
    rw [flip_isSome] at hi hj
    rw [flip_lab, flip_lab] at e
    exact h.labels i j hi hj e
  area i l g e := by
    obtain ⟨g', h1, rfl⟩ := flip_some e
    obtain ⟨h2, h3⟩ := h.area i l g' h1
    refine ⟨area_flip h2, fun x => ?_⟩
    rw [qArea_flip, sg_map_apply]
    convert h3 x using 3
    ext z; simp [norm_sg]
  length i l g e := by
    obtain ⟨g', h1, rfl⟩ := flip_some e
    obtain ⟨h2, h3⟩ := h.length i l g' h1
    exact ⟨length_flip h2, fun s x => by rw [bankLen_flip]; exact h3 _ x⟩
  prefix_area i hi := by
    rw [flip_isSome] at hi
    refine lt_of_eq_of_lt (tsum_congr fun j => ?_) (h.prefix_area i hi)
    rw [flip_isSome, flip_lab, flip_lab]
    split_ifs with h'
    · rw [flip_fieldAt h'.1, qArea_flip, sg_map_apply, preimage_univ]
    · rfl
  prefix_length i s hi := by
    rw [flip_isSome] at hi
    have := h.prefix_length i s.opp hi
    unfold prefixLen at this ⊢
    rwa [prefix_flip]

end MoT.S13X
