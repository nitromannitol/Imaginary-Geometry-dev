import IGBlueprint.Lib.N63_3FinCov
import IGBlueprint.Lib.N62_5Fin
import IGBlueprint.Lib.N40_4FinQLoc
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1RestartJoin

/-!
# Node 63.3: the charts of the copies

`nin a j`: the inner map of `nmap a j`, a homeomorphism of the sphere. `nmap_cont`, `nmap_maps`, `nmap_pt`: the chart on the closed half-plane.
`nmap_place`: the chart through the place of the corner. `nmap_meas`: for random arrivals it is measurable at each point. `copy_aem`, `nrun_aem`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos place_facts)
open IGBlueprint.Lib.N47_2Fin (Turn turn_target turn_translate)

variable {a a' : Arrival} {j : ℕ}

/-- The inner map of the chart of a copy. -/
def nin (a : Arrival) (j : ℕ) : SphereMap :=
  translate (a.port a.chosen) ∘ (if j < a.turns then targetMap (-(a.chosen.sign*a.width)) else id)

theorem nmap_nin (a : Arrival) (j : ℕ) : nmap a j = a.stem.hydroChart ∘ nin a j := rfl

theorem sign_ne (s : Side) : s.sign ≠ 0 := by cases s <;> simp [Side.sign]

theorem nin_turn (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : Turn (nin a j) := by
  refine (turn_translate _).comp ?_
  split_ifs
  · exact turn_target (neg_ne_zero.2 (mul_ne_zero (sign_ne _) (width_pos S).ne'))
  · exact ⟨continuous_id, Function.injective_id, image_id _⟩

theorem nmap_cont (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : ContinuousOn (nmap a j) (closure half) :=
  S.contF.comp (nin_turn S j).cont.continuousOn (nin_turn S j).maps'

theorem nmap_maps (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) : MapsTo (nmap a j) (closure half) (closure half) :=
  S.mapsTo.comp (nin_turn S j).maps'

theorem nmap_pt (S : Slit a.stem a.z a.x a.port a.seam) (j : ℕ) {z : ℂ} (hz : z ∈ H) :
    nmap a j (pt z) = pt (localCoord (nmap a j) z) ∧ localCoord (nmap a j) z ∈ H := by
  obtain ⟨v, hv, e⟩ := (nin_turn S j).maps ⟨z, hz, rfl⟩
  have h1 : nmap a j (pt z) = pt (N59_2Fin.hf a.stem v) := by
    show a.stem.hydroChart (nin a j (pt z)) = _
    rw [← e]; exact S.f_pt (le_of_lt hv)
  have h2 : localCoord (nmap a j) z = N59_2Fin.hf a.stem v := by show value (nmap a j (pt z)) = _; rw [h1]; rfl
  rw [h2]
  exact ⟨h1, (S.ext_sub_H (S.bij.mapsTo hv)).1⟩

theorem nmap_same (h : SameRecord.sameSetting a a') (j : ℕ) : nmap a j = nmap a' j := by
  unfold nmap
  rw [SameRecord.stem_eq h, SameRecord.chosen_eq h, SameRecord.port_eq h, SameRecord.turns_eq h, SameRecord.width_eq h]

/-- The change of target in the mirror. -/
theorem target_mirror (s : Side) (e : ℝ) (p : Sph) : targetMap (-(s.sign * e)) p = s.toRight (targetMap (-e) (s.toRight p)) := by
  cases s with
  | right => simp [Side.sign, Side.toRight, Side.select]
  | left =>
    show targetMap (-(-1 * e)) p = mirror (targetMap (-e) (mirror p))
    rw [neg_one_mul, neg_neg]
    induction p using OnePoint.rec with
    | infty =>
      show realPt e = mirror (pt ((-e : ℝ) : ℂ))
      rw [N1_1.mirror_pt]; simp [realPt]
    | coe z =>
      show (if z = -(e : ℂ) then pole else pt (e * z / (e + z))) = mirror (if -(star z) = -((-e : ℝ) : ℂ) then pole else
        pt (((-e : ℝ) : ℂ) * (-(star z)) / (((-e : ℝ) : ℂ) + -(star z))))
      by_cases h : z = -(e : ℂ)
      · have h' : -(star z) = -((-e : ℝ) : ℂ) := by rw [h]; simp
        rw [ite_eq_left h, ite_eq_left h']; rfl
      · have h' : ¬ -(star z) = -((-e : ℝ) : ℂ) := fun h2 => h (by
          have h3 := congrArg star (neg_injective h2)
          rw [star_star] at h3; rw [h3]; simp)
        rw [ite_eq_right h, ite_eq_right h', N1_1.mirror_pt]
        congr 1
        rw [star_div₀, star_mul', star_add, star_neg, star_star]
        simp only [Complex.star_def, Complex.conj_ofReal]
        push_cast
        rw [neg_mul_neg, ← neg_add, div_neg, neg_neg]

/-- **The chart through the place of the corner.** -/
theorem nmap_place (a : Arrival) (j : ℕ) (p : Sph) :
    nmap a j p = a.place a.chosen ((if j < a.turns then targetMap (-a.width) else id) (a.chosen.toRight p)) := by
  show a.stem.hydroChart (translate _ _) = a.stem.hydroChart (translate _ (a.chosen.toRight _))
  congr 2
  split_ifs
  · exact target_mirror _ _ _
  · exact (N1_1.toRight_invol _ _).symm

/-- The image of a constant curve. -/
theorem map_const (F : SphereMap) (p : Sph) : (Curve.const p).map F = Curve.const (F p) := by
  unfold Curve.map Curve.const
  refine N5_2.ofFun_congr fun t ht => ?_
  exact congrArg F (N5_2Fin.run_const (F := fun _ => p) (fun _ => rfl) t ht)

section Meas

variable {k θ : ℝ} {b : Steps} {z : ℂ} {P : Measure HField} {h : HField → HField}

/-- A function is measurable when it is so for each landing index. -/
theorem aem_idx {X : Type} [MeasurableSpace X] {I : HField → ℤ} (_hI : AEMeasurable I P) {f : HField → X}
    (hf : ∀ m : ℤ, AEMeasurable f (P.restrict (I ⁻¹' {m}))) : AEMeasurable f P := by
  have h1 : (⋃ m : ℤ, I ⁻¹' {m}) = univ := by ext g; simp
  rw [← Measure.restrict_univ (μ := P), ← h1, aemeasurable_iUnion_iff]
  exact hf

theorem idx_rec {a a' : Arrival} (h : a.index = a'.index) : a.chosen = a'.chosen ∧ a.turns = a'.turns := by
  constructor
  · unfold Arrival.chosen; rw [h]
  · unfold Arrival.turns; rw [h]

/-- **The chart of a copy is measurable at each point.** -/
theorem nmap_meas (hrec : AEMeasurable (fun g => (⟨k,θ,b,z,h g⟩ : Arrival).record) P)
    (hS : ∀ᵐ g ∂P, let a : Arrival := ⟨k,θ,b,z,h g⟩
      Slit a.stem z a.x a.port a.seam) (j : ℕ) {p : Sph} (hp : p ∈ closure half) :
    AEMeasurable (fun g => nmap ⟨k,θ,b,z,h g⟩ j p) P := by
  set A : HField → Arrival := fun g => ⟨k,θ,b,z,h g⟩ with hA
  have hidx : AEMeasurable (fun g => (A g).index) P := (measurable_fst.comp measurable_snd).comp_aemeasurable hrec
  refine aem_idx hidx fun m => ?_
  set Q := P.restrict ((fun g => (A g).index) ⁻¹' {m})
  have hm : ∀ᵐ g ∂Q, (A g).index = m :=
    (ae_restrict_iff'₀ (hidx.nullMeasurableSet_preimage (measurableSet_singleton m))).2 (ae_of_all _ fun g hg => hg)
  by_cases hQ : Q = 0
  · rw [hQ]; exact aemeasurable_zero_measure
  have : (ae Q).NeBot := ae_neBot.2 hQ
  obtain ⟨g₀, h0⟩ := hm.exists
  have hS' := ae_restrict_of_ae (s := (fun g => (A g).index) ⁻¹' {m}) hS
  obtain ⟨hw, hpl⟩ := N62_5Fin.place_meas (h := h) hrec.restrict hS'
  have hT : ∀ s : Side, s.toRight p ∈ closure half := fun s => N63_6Fin.toRight_cl s hp
  -- the place at a random point
  have h1 : AEMeasurable (fun g => (A g).place (A g₀).chosen ((if j < (A g₀).turns then targetMap (-(A g).width) else id) ((A g₀).chosen.toRight p))) Q := by
    split_ifs with hj
    · have h3 : ∀ᵐ g ∂Q, targetMap (-(A g).width) ((A g₀).chosen.toRight p) ∈ closure half := hS'.mono fun g h1 =>
        (turn_target (neg_ne_zero.2 (width_pos (a := A g) h1).ne')).maps' (hT _)
      have h2 : AEMeasurable (fun g => (Curve.const (targetMap (-(A g).width) ((A g₀).chosen.toRight p))).map ((A g).place (A g₀).chosen)) Q :=
        N42_1Fin.aemeasurable_mapCurve (hS'.mono fun g h1 => (place_facts (a := A g) h1 _).1) (hpl _)
          (CurveMeas.measurable_const_curve.comp_aemeasurable (N62_5Fin.target_meas hw _))
          (h3.mono fun g h4 => by rw [N40_4Fin.const_trace]; exact singleton_subset_iff.2 h4)
      refine (IGBlueprint.Lib.N1_1.measurable_start.comp_aemeasurable h2).congr (ae_of_all _ fun g => ?_)
      show ((Curve.const _).map _).start = _
      rw [map_const]; exact N17_2Big.start_const _
    · exact hpl _ _ (hT _)
  refine h1.congr (hm.mono fun g hg => ?_)
  obtain ⟨e1, e2⟩ := idx_rec (a := A g) (a' := A g₀) (hg.trans h0.symm)
  show _ = nmap (A g) j p
  rw [nmap_place, e1, e2]

end Meas

end IGBlueprint.Lib.N63_3Fin
