import IGBlueprint.Lib.N50_2FinMain

/-!
# Node 50.2: its first clause, without the last step

`early_free`: the assembly of the first clause of 50.2 (`early_all` in N50_2FinAsm) does not use `LastStep`. Two steps are hypotheses here: `LawStep`, and
`stem`, the first part of the banks for a target which is held fixed and almost every field. `stem` replaces `StemStep`, which reads `halfRay` (an epsilon
choice for each start point) at the random pair `(d.q, d.g)` and can neither be proved nor refuted. `used50_2_from`: the first clause from these two steps
and the inputs 34.2, 34.3, 34.4, 35.3.

The result is conditional: `N57_2Fin.Used50_2` is proved only when both steps are.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Two)

variable {K : ℝ} {u : ℂ}

/-- What the proved steps give for one host. -/
theorem hst_free (I : Inp) : Every Hst := by
  intro K z L R hK hR
  filter_upwards [siteStep I K z L R hK hR, resStep I K z L R hK hR, pathStep I K z L R hK hR, bandStep I K z L R hK hR] with h a b c e i j hc
  obtain ⟨F, C, hF⟩ := covStep _ hK hc (a i j hc) (b i j hc)
  exact ⟨a i j hc, b i j hc, F, C, hF, c i j hc F C hF, e i j hc F C hF (c i j hc F C hF)⟩

/-- **The geometry of the banks at the targets of the hosts.** -/
theorem geo_free (I : Inp) : Every fun d => liftedGeometry d.K .bare d.q := by
  intro K z L R hK hR
  have h0 : Cln K z L R fun d => ∀ᵐ g ∂Word.bare.field K, ∃ Z, properShape K .bare d.q g Z := by
    refine typStep I K (fun q g => ∃ Z, properShape K .bare q g Z) hK (fun z L R hR => ?_) z L R hR
    filter_upwards [hst_free I K z L R hK hR] with h a i j hc
    obtain ⟨-, -, F, C, hF, hP, Z, hZ⟩ := a i j hc
    exact ⟨Z, hZ.shape⟩
  filter_upwards [h0, siteStep I K z L R hK hR] with h a b i j hc
  exact measStep I.h353 K _ hK (b i j hc).q_mem (a i j hc)

/-- **The first clause of 50.2**, from the two steps. -/
theorem early_free (stem : Inp → Every fun d => ∀ᵐ g ∂Word.bare.field d.K, ∀ Z, properShape d.K .bare d.q g Z → Stems d.K d.q g)
    (law : LawStep) (I : Inp) (h49 : Dev49_5) (hK : narrow K) (hu : u ∈ H) : earlyBanks K .bare u := by
  have hae : ∀ z L R, Rays K z L R → Cln K z L R fun d => earlyBanks K .bare d.q := fun z L R hR => by
    filter_upwards [stem I K z L R hK hR, geo_free I K z L R hK hR, law I (geo_free I) K z L R hK hR] with h a b c i j hc
    refine ⟨b i j hc, c i j hc, ?_⟩
    filter_upwards [a i j hc, (b i j hc).2.2] with g hs hZ
    exact ⟨hZ.1.2.2.2.2.1.1, backStep _ _ hZ.1.2.2.2.2.1.1, hs _ hZ.1⟩
  obtain ⟨z, hz, h6⟩ := exStep I K (earlyBanks K .bare) hK hae
  by_cases h : u ∈ range z
  · obtain ⟨i, rfl⟩ := h; exact h6 i
  · obtain ⟨A, hA⟩ := tailStep I K z u hK hz hu h h6
    exact (h49 K .bare z u hK (Or.inl rfl) hz hu A h6 (Or.inr hA)).1

/-- **The part of 50.2 which 57.2 uses**, from the two steps and the inputs. -/
theorem used50_2_from (stem : Inp → Every fun d => ∀ᵐ g ∂Word.bare.field d.K, ∀ Z, properShape d.K .bare d.q g Z → Stems d.K d.q g)
    (law : LawStep) (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : N57_2Fin.Used50_2 :=
  fun _ _ hK hu => early_free stem law (inps_of (by intro _ _ _ _ _ P; exact h2 P) h3 h4 h35) (N49_5Fin.n49_5_of h35) hK hu

end IGBlueprint.Lib.N50_2Fin
