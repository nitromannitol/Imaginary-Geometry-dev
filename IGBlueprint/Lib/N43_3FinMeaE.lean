import IGBlueprint.Lib.N43_3FinMeaD
import IGBlueprint.Lib.N43_3FinMeaA
import IGBlueprint.Lib.N42_1FinMOStep

/-!
# Node 43.3: the marks of the slit chart are measurable

`marks_unique`: the marks of a valid slit chart are determined by its boundary values. `exists_slit`: the marks and the
values of the slit chart are measurable functions of the first arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **The marks are determined by the boundary values.** -/
theorem marks_unique {a : ArmInput} {l : ArmSlit} (h : Arc a) (hl : l.valid a) :
    (∀ r, l.f (realPt r) = pt 0 → r = l.opening) ∧ (∀ r, l.f (realPt r) = pt a.z → r = l.seed) ∧
      (∀ r, l.f (realPt r) = realPt a.x → r = 0 ∨ r = l.other) ∧
      ∀ y, y ≠ a.x → ∀ r r', l.f (realPt r) = realPt y → l.f (realPt r') = realPt y → r = r' := by
  obtain ⟨Φ, τ, hP, hf⟩ := pln_of_valid h hl
  have hv : ∀ {r : ℝ} {p : ℂ}, l.f (realPt r) = pt p → Φ r = p := fun {r p} e =>
    OnePoint.coe_injective ((hf r (ofReal_Hbar r)).symm.trans e)
  have hx : (0 : ℂ) ≠ a.x := by exact_mod_cast h.pos.ne
  refine ⟨fun r e => hP.injO 0 rfl hx r _ (hv e) hP.atO, fun r e => hP.tip h (hv e), fun r e => ?_, fun y hy r r' e e' =>
    hP.injO y (Complex.ofReal_im y) (by exact_mod_cast hy) r r' (hv e) (hv e')⟩
  have e1 : Φ r = a.x := hv e
  refine hP.foot e1 ?_ ?_
  · by_contra hn
    have := hP.ltL r (not_le.1 hn); rw [e1] at this; simp at this
  · by_contra hn
    have := hP.ltR r (not_le.1 hn); rw [e1] at this; simp at this

theorem translate_back (b : ℂ) (p : Sph) : translate (-b) (translate b p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (z + b + -b) = pt z; congr 1; ring

theorem maps_translate (b : ℝ) : MapsTo (translate (b : ℂ)) (closure half) (closure half) := by
  have h1 : MapsTo (translate (b : ℂ)) half half := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z + (b : ℂ), by show 0 < (z + (b : ℂ)).im; simpa using (show 0 < z.im from hz), rfl⟩
  exact h1.closure (continuous_translate _)

section Marks

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} {a : Ω → ArmInput} {l : Ω → ArmSlit}
  {z₀ : ℂ}

omit [StandardBorelSpace Ω] in
/-- A continuous random map of the closed half-plane at a random point. -/
theorem mea_joint {X : Type} [MeasurableSpace X] {G : Ω → closure half → Sph} (hc : ∀ ω, Continuous (G ω))
    (hm : ∀ p, Measurable fun ω => G ω p) {f : X → Ω} (hf : Measurable f) {p : X → Sph} (hp : Measurable p)
    (hh : ∀ x, p x ∈ closure half) : Measurable fun x => G (f x) ⟨p x, hh x⟩ := by
  have hu : Measurable (Function.uncurry fun (p : closure half) (ω : Ω) => G ω p) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  exact hu.comp ((hp.subtype_mk (h := hh)).prodMk hf)

/-- **The slit chart of a random first arc is measurable**, with its marks. -/
theorem exists_slit (hz : ∀ ω, (a ω).z = z₀) (hc : AEMeasurable (fun ω => (a ω).first) P)
    (hA : ∀ᵐ ω ∂P, Arc (a ω) ∧ (l ω).valid (a ω)) :
    ∃ (N : Set Ω) (o s t : Ω → ℝ) (G : Ω → closure half → Sph), N ∈ ae P ∧ MeasurableSet N ∧ Measurable o ∧
      Measurable s ∧ Measurable t ∧ (∀ ω, Continuous (G ω)) ∧ (∀ p, Measurable fun ω => G ω p) ∧
      ∀ ω ∈ N, (Arc (a ω) ∧ (l ω).valid (a ω)) ∧ (l ω).opening = o ω ∧ (l ω).seed = s ω ∧ (l ω).other = t ω ∧
        ∀ p : closure half, G ω p = (l ω).f p := by
  obtain ⟨β, h1, h2⟩ := exists_shift hc hA
  obtain ⟨G₀, hG, hGm, he⟩ := N42_1Fin.exists_version ⟨pole, N1_1.pole_mem_closure_half⟩ h1 h2
  obtain ⟨N, hN, hNm, hNs⟩ := ((hA.and hc.ae_eq_mk).and he).exists_measurable_mem
  set c := hc.mk _
  have hfin : Measurable fun ω => (c ω).finish := measurable_finish.comp hc.measurable_mk
  let Γ : Ω × ℝ → Sph := fun x => G₀ x.1 ⟨realPt x.2, N13_1Fin.realPt_mem x.2⟩
  have hΓ : Measurable Γ := mea_joint hG hGm measurable_fst (continuous_realPt.measurable.comp measurable_snd) _
  have hΓe : ∀ ω ∈ N, ∀ r, Γ (ω, r) = (l ω).f (realPt (r - β ω)) := fun ω hω r => by
    show G₀ ω _ = _
    rw [(hNs ω hω).2 ⟨realPt r, N13_1Fin.realPt_mem r⟩]
    show (l ω).f (pt ((r : ℂ) + -(β ω : ℂ))) = (l ω).f (pt ((r - β ω : ℝ) : ℂ))
    congr 2; push_cast; ring
  let S : Set (Ω × ℝ × ℝ × ℝ × ℝ) := {x | x.1 ∈ N ∧ x.2.1 < x.2.2.2.2 ∧ Γ (x.1, x.2.1) = (c x.1).finish ∧
    Γ (x.1, x.2.2.2.2) = (c x.1).finish ∧ Γ (x.1, x.2.2.1) = pt 0 ∧ Γ (x.1, x.2.2.2.1) = pt z₀}
  have hS : MeasurableSet S := by
    have m0 : Measurable fun x : Ω × ℝ × ℝ × ℝ × ℝ => (c x.1).finish := hfin.comp measurable_fst
    have m1 : Measurable fun x : Ω × ℝ × ℝ × ℝ × ℝ => Γ (x.1, x.2.1) := hΓ.comp (by fun_prop)
    have m2 : Measurable fun x : Ω × ℝ × ℝ × ℝ × ℝ => Γ (x.1, x.2.2.2.2) := hΓ.comp (by fun_prop)
    have m3 : Measurable fun x : Ω × ℝ × ℝ × ℝ × ℝ => Γ (x.1, x.2.2.1) := hΓ.comp (by fun_prop)
    have m4 : Measurable fun x : Ω × ℝ × ℝ × ℝ × ℝ => Γ (x.1, x.2.2.2.1) := hΓ.comp (by fun_prop)
    have s1 : MeasurableSet {x : Ω × ℝ × ℝ × ℝ × ℝ | x.1 ∈ N} := hNm.preimage measurable_fst
    have s2 : MeasurableSet {x : Ω × ℝ × ℝ × ℝ × ℝ | x.2.1 < x.2.2.2.2} := measurableSet_lt (by fun_prop) (by fun_prop)
    have s3 := measurableSet_eq_fun m1 m0
    have s4 := measurableSet_eq_fun m2 m0
    have s5 := measurableSet_eq_fun m3 (measurable_const (a := (pt 0 : Sph)))
    have s6 := measurableSet_eq_fun m4 (measurable_const (a := (pt z₀ : Sph)))
    exact s1.inter (s2.inter (s3.inter (s4.inter (s5.inter s6))))
  have hmem : ∀ ω y, (ω, y) ∈ S → y = (β ω, (l ω).opening + β ω, (l ω).seed + β ω, (l ω).other + β ω) := by
    rintro ω ⟨r₀, ro, rs, rt⟩ ⟨k1, k2, k3, k4, k5, k6⟩
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, -⟩ := hNs ω k1
    obtain ⟨u1, u2, u3, -⟩ := marks_unique g1 g2
    have hf : (c ω).finish = realPt (a ω).x := by rw [← g1.finish]; exact congrArg Curve.finish g3.symm
    have l1 : r₀ < rt := k2
    have l3 : Γ (ω, r₀) = _ := k3
    have l4 : Γ (ω, rt) = _ := k4
    have l5 : Γ (ω, ro) = _ := k5
    have l6 : Γ (ω, rs) = _ := k6
    rw [hΓe ω k1] at l3 l4 l5 l6
    have e5 := u1 _ l5
    have e6 := u2 _ (l6.trans (by rw [hz]))
    have h0 : 0 < (l ω).other := g2.2.2.2.2.2.2.1.trans g2.2.2.2.2.2.2.2.1
    have e3 : r₀ - β ω = 0 := by
      rcases u3 _ (l3.trans hf) with e | e
      · exact e
      · rcases u3 _ (l4.trans hf) with e' | e' <;> linarith
    have e4 : rt - β ω = (l ω).other := by
      rcases u3 _ (l4.trans hf) with e' | e'
      · linarith
      · exact e'
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> linarith
  obtain ⟨g, hg, hgS⟩ := N7_3Fin.exists_of_graph hS fun ω y y' h h' => (hmem ω y h).trans (hmem ω y' h').symm
  have hgN : ∀ ω ∈ N, g ω = (β ω, (l ω).opening + β ω, (l ω).seed + β ω, (l ω).other + β ω) := fun ω hω => by
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, -⟩ := hNs ω hω
    have hf : (c ω).finish = realPt (a ω).x := by rw [← g1.finish]; exact congrArg Curve.finish g3.symm
    obtain ⟨Φ, τ, hP, hf'⟩ := pln_of_valid g1 g2
    have hv : ∀ (r : ℝ) (p : ℂ), Φ r = p → (l ω).f (realPt r) = pt p := fun r p e => by
      rw [← e]; exact hf' r (ofReal_Hbar r)
    refine (hgS ω _ ⟨hω, ?_, ?_, ?_, ?_, ?_⟩).symm
    · show β ω < (l ω).other + β ω
      have := g2.2.2.2.2.2.2.1.trans g2.2.2.2.2.2.2.2.1
      linarith
    · show Γ (ω, β ω) = _
      rw [hΓe ω hω, sub_self, hf]; exact hv _ _ hP.at0
    · show Γ (ω, _ + β ω) = _
      rw [hΓe ω hω, add_sub_cancel_right, hf]; exact hv _ _ hP.atT
    · show Γ (ω, _ + β ω) = _
      rw [hΓe ω hω, add_sub_cancel_right]; exact hv _ _ hP.atO
    · show Γ (ω, _ + β ω) = _
      rw [hΓe ω hω, add_sub_cancel_right, ← hz ω]; exact hv _ _ hP.atS
  have hb : Measurable fun ω => (g ω).1 := measurable_fst.comp hg
  refine ⟨N, fun ω => (g ω).2.1 - (g ω).1, fun ω => (g ω).2.2.1 - (g ω).1, fun ω => (g ω).2.2.2 - (g ω).1,
    fun ω p => G₀ ω ⟨translate ((g ω).1 : ℂ) p, maps_translate _ p.2⟩, hN, hNm, ?_, ?_, ?_, fun ω => ?_, fun p => ?_,
    fun ω hω => ⟨(hNs ω hω).1.1, ?_, ?_, ?_, fun p => ?_⟩⟩
  · exact (measurable_fst.comp (measurable_snd.comp hg)).sub hb
  · exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hg))).sub hb
  · exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hg))).sub hb
  · exact (hG ω).comp (((continuous_translate _).comp continuous_subtype_val).subtype_mk _)
  · exact mea_joint hG hGm measurable_id ((N42_1Fin.measurable_translate_pt (p : Sph)).comp hb) _
  · show _ = (g ω).2.1 - (g ω).1
    rw [hgN ω hω]; simp
  · show _ = (g ω).2.2.1 - (g ω).1
    rw [hgN ω hω]; simp
  · show _ = (g ω).2.2.2 - (g ω).1
    rw [hgN ω hω]; simp
  · refine ((hNs ω hω).2 ⟨translate ((g ω).1 : ℂ) p, maps_translate (g ω).1 p.2⟩).trans ?_
    show (l ω).f (translate (-(β ω : ℂ)) (translate ((g ω).1 : ℂ) p)) = _
    rw [show (g ω).1 = β ω by rw [hgN ω hω], translate_back]

end Marks

end IGBlueprint.Lib.N43_3Fin
