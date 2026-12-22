import IGBlueprint.Lib.N29_4FinLast

/-! # Node 29.4: a path with the force means of `SLE_q(ρ)` collapses to its stage -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

/-- **Node 29.4.** -/
theorem n29_4 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (hF : F.IsRightContinuous)
    (X : Ω → HalfPath) (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    (q : ℝ) (hq : 0 < q) (hq' : q ≠ 4) (w : Word) (hw : w.legal)
    (d : Steps) (hd : d.valid) (b : ℝ) (hb : ∀ᶠ r in atTop, d.value r = b)
    (h : Ω → HField) (hh : GFF P h d.mean)
    (M : ChordMeans Ω) (hm : IsMeanProcess P F X h M)
    (S : Ω → Set ℝ≥0) (W : Ω → ℝ≥0 → ℝ) (n : Ω → ℝ≥0 → ℤ) (p : ℝ)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t * p) (M x t))
    (hp : AllowedShifts P F X w S W n p)
    (hc : GreenBrackets P F X M ∨
      (p = 0 ∧ ExteriorCovariance P F X h M ∧
        ∀ᵐ x ∂P, Function.Injective (X x).η ∧ (X x).driven (W x) ∧ S x = univ)) :
    ∃ Y : Ω → Stage, HasLawOn P Y (stageLaw q w) ∧
      ∃ N : ChordMeans Ω, IsMeanProcess P F X h N ∧
        ∀ᵐ x ∂P, (X x).collapse (Y x) ∧
          (∀ t ∈ S x, W x t = (Y x).W ((X x).cap t) ∧
            (0 < (X x).cap t → n x t = 0)) ∧
          ∀ t, (X x).formula q w b t ((Y x).W ((X x).cap t)) 0 (N x t) := by
  have hP : IsProbabilityMeasure P := hh.1
  obtain ⟨G₀, Wb, e, hcore, hfl, hR₀⟩ := exists_core hX hA hw hq hs hh hm hp hc
  obtain ⟨G, hsub, hG, he⟩ := exists_glob hcore hfl hR₀ hw hq hF hp
  have hR : ∀ x ∈ G, Rd (X x) q w b p (M x) (S x) (W x) (n x) (Wb x) 0 := fun x hx => by
    have := hR₀ x (hsub hx); rwa [he x hx] at this
  have hWc : ∀ x ∈ G, Continuous (Wb x) := hG.core.Wc
  have hFl : Flat X G Wb := fun x hx => hG.flat x hx
  obtain ⟨Y, hY, hYp⟩ := hG.stage hWc hw hq hF
  refine ⟨Y, hY, fun x t φ => ∫ z, (X x).forceMean q w b t (Wb x t) 0 z * φ z, fun t φ => ?_, ?_⟩
  · -- the driven mean is the mean process
    rcases hc with hg | ⟨hp0, -, hd⟩
    · filter_upwards [hG.core.ae, hm t φ, (hg.1 φ).1] with x hx h1 h2 h3
      rw [← h1 h3]
      exact mean_eq (fun T => hG.drv hx hWc T) hw (hR x hx) h2 h3
    · filter_upwards [hG.core.ae, hm t φ, hd] with x hx h1 h2 h3
      have h4 : t ∈ S x := by rw [h2.2.2]; exact mem_univ t
      have h5 := ((hR x hx).form t h4).2 φ h3
      rw [← h1 h3, h5, (hR x hx).eq t h4, hp0, mul_zero]
  · filter_upwards [hG.core.ae, hYp] with x hx h1
    obtain ⟨hlife, hYW, hgen⟩ := h1
    have ha := hG.core.val x hx
    have hr := hR x hx
    have hW : ∀ t, (Y x).W ((X x).cap t) = Wb x t := fun t => by rw [hYW, hG.Qp_cap hx hFl]
    have hvc : Continuous (Y x).W := by
      have : (Y x).W = fun t => Qp X G Wb t x := funext hYW
      rw [this]; exact hG.Qp_cont hFl hWc x
    have hv0 : (Y x).W 0 = 0 := by
      have h2 := hW 0
      rwa [cap_zero ha, hG.core.toPre.W0 hx] at h2
    have hK : ∀ t, Kf (X x) t = QuantumZipper.fwdHull (fun r : ℝ => (Y x).W r.toNNReal) ((X x).cap t) :=
      fun t => by
        rw [(hG.drv hx hWc t).hullE t le_rfl]
        congr 1
        funext r
        rw [hYW]; rfl
    refine ⟨⟨hlife, ?_, fun t => ?_, fun t ht => ?_⟩, fun t ht => ⟨by rw [hW, hr.eq t ht], fun hcap => ?_⟩,
      fun t => ⟨?_, fun φ _ => ?_⟩⟩
    · refine tendsto_atTop_atTop_of_monotone (fun _ _ h => cap_mono ha h) fun u => ?_
      obtain ⟨t, h2⟩ := hG.ends.2 x hx u
      exact ⟨t, (h2.resolve_right (notMem_empty _)).le⟩
    · rw [ext_eq ha, hK t]; rfl
    · refine tip_active ha hvc hv0 hK ?_ ht
      rw [← hlife]; exact hgen.1
    · by_cases hp0 : p = 0
      · exact hr.p0 hp0 t ht
      · have h2 := hr.hs t ht hcap
        exact_mod_cast (mul_eq_zero.1 h2).resolve_right hp0
    · rw [hW]; exact hG.core.Wi x hx t
    · rw [hW]

end IGBlueprint.Lib.N29_4Fin
