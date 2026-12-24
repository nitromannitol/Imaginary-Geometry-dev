import IGBlueprint.Lib.N29_1LineArgSide

/-!
# Node 72.9: the sides of a line far to the left depend only on its beginning

`side_same`: two proper lines which are equal up to a time `T`, and are to the right of `z` afterwards, have the point `z` on the same side.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Sid
open IGBlueprint IGBlueprint.Lib.N29_1

variable {f g : ℝ → ℂ} {z : ℂ} {T : ℝ}

theorem parg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z := ⟨h, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem npi {z : ℂ} (h : z ≠ 0) : ArgOf (π + z.arg) (-z) := by
  have he := argOf_product (z := (-1 : ℂ)) (w := z) (x := π) (y := z.arg)
    (by simpa only [Complex.arg_neg_one] using parg (z := (-1 : ℂ)) (by norm_num)) (parg h)
  simpa only [neg_one_mul] using he

/-- The lift at the time after which the line is to the right of the point. -/
theorem lift_right (hf : ProperLine f) {a : ℝ → ℝ} {j : ℤ} (ha : Continuous a) (hA : ∀ t, ArgOf (a t) (z - f t))
    (hr : ∀ᶠ t in atTop, a t = π + (f t - z).arg + j * fullTurn) (hT : ∀ t ≥ T, z.re < (f t).re) :
    a T = π + (f T - z).arg + j * fullTurn := by
  have hc : ContinuousOn (fun t => π + (f t - z).arg + j * fullTurn) (Ici T) :=
    (continuousOn_const.add (Complex.continuousOn_arg.comp (hf.cont.sub continuous_const).continuousOn fun t ht =>
      Complex.mem_slitPlane_iff.2 (Or.inl (show 0 < (f t - z).re by rw [Complex.sub_re]; exact sub_pos.2 (hT t ht))))).add continuousOn_const
  obtain ⟨t, h1, h2⟩ := (hr.and (eventually_ge_atTop T)).exists
  have h3 := arg_lifts_sub_const isPreconnected_Ici ha.continuousOn hc (v := fun t => z - f t)
    (fun t _ => ⟨hA t, by
      have h4 : f t - z ≠ 0 := fun h => (hA t).1 (by rw [← neg_sub, h, neg_zero])
      have := (argOf_add_int_mul j).2 (npi h4)
      rwa [neg_sub] at this⟩) (mem_Ici.2 h2) (mem_Ici.2 le_rfl)
  simp only [h1, sub_self] at h3
  linarith

theorem side_arg (hf : ProperLine f) (hg : ProperLine g) (he : ∀ t ≤ T, f t = g t) (h1 : ∀ t ≥ T, z.re < (f t).re)
    (h2 : ∀ t ≥ T, z.re < (g t).re) {j : ℤ} (h : LineArg f z j) : LineArg g z j := by
  obtain ⟨a, ha, hA, hal, har⟩ := h
  have hz : z ∉ range g := by
    rintro ⟨t, rfl⟩
    rcases le_total t T with ht | ht
    · exact (hA t).1 (by rw [he t ht, sub_self])
    · exact lt_irrefl _ (h2 t ht)
  obtain ⟨i, b, hb, hB, hbl, hbr⟩ := exists_lineArg hg hz
  obtain ⟨t, h3, h4, h5⟩ := (hal.and (hbl.and (eventually_le_atBot T))).exists
  have h6 := arg_lifts_sub_const isPreconnected_Iic ha.continuousOn hb.continuousOn (v := fun t => z - f t)
    (fun t ht => ⟨hA t, by rw [he t ht]; exact hB t⟩) (mem_Iic.2 h5) (mem_Iic.2 (le_refl T))
  rw [h3, h4, he t h5, sub_self, lift_right hf ha hA har h1, lift_right hg hb hB hbr h2, he T le_rfl] at h6
  have hp : 0 < fullTurn := by unfold fullTurn; positivity
  have h7 : (j : ℝ) = i := by nlinarith
  have h8 : j = i := by exact_mod_cast h7
  rw [h8]
  exact ⟨b, hb, hB, hbl, hbr⟩

theorem arg_off {j : ℤ} (h : LineArg f z j) : z ∉ range f := by
  obtain ⟨a, -, hA, -⟩ := h
  rintro ⟨t, rfl⟩
  exact (hA t).1 (sub_self _)

/-- **The sides far to the left.** -/
theorem side_same (hf : ProperLine f) (hg : ProperLine g) (he : ∀ t ≤ T, f t = g t) (h1 : ∀ t ≥ T, z.re < (f t).re)
    (h2 : ∀ t ≥ T, z.re < (g t).re) : (z ∈ upSet f → z ∈ upSet g) ∧ (z ∈ downSet f → z ∈ downSet g) := by
  have key : ∀ {j : ℤ}, LineArg f z j → LineArg g z j := side_arg hf hg he h1 h2
  have hs := lineArg_sides hg
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 := key ((lineArg_sides hf).1 z h)
    refine (hg.sides'.2.2.2.1.symm.subset (arg_off h3)).resolve_right fun h4 => ?_
    have := lineArg_unique h3 (hs.2 z h4)
    omega
  · have h3 := key ((lineArg_sides hf).2 z h)
    refine (hg.sides'.2.2.2.1.symm.subset (arg_off h3)).resolve_left fun h4 => ?_
    have := lineArg_unique h3 (hs.1 z h4)
    omega

end IGBlueprint.Lib.N72_9Fin.Sid
