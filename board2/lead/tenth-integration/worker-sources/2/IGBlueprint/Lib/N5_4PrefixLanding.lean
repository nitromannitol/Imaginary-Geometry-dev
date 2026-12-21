import IGBlueprint.Lib.N5_4MappedLanding
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_1Stop

/-! Proper prefix agreement determines terminal direct landing by
continuity of the canonical curve cuts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open IGBlueprint.Lib.N4_3Rep

namespace IGBlueprint.Lib.N5_4

local notation "I" => unitInterval

theorem continuous_prefix (c : Curve) : Continuous (fun t : ℝ => c.part 0 t) := by
  have h : Continuous (fun t : ℝ => Curve.ofRaw (CurveMeas.partOf c.rep 0 t)) :=
    CurveBorel.continuous_ofRaw.comp (CurveMeas.continuous_partOf.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  simpa only [← CurveMeas.part_eq_partOf] using h

theorem prefix_limit {c d : Curve} {t : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 t))
    (h : ∀ n, (c.part 0 (u n)).Prefix d) :
    (c.part 0 t).Prefix d := by
  choose s hs he using h
  obtain ⟨v,hv,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hs
  refine ⟨v,hv,?_⟩
  have h₁ := (continuous_prefix d).continuousAt.tendsto.comp hlim
  have h₂ := (continuous_prefix c).continuousAt.tendsto.comp (hu.comp hφ.tendsto_atTop)
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n => (he (φ n)).symm))

/-- Equality of the whole terminal prefixes carries the direct landing
to the other canonical path. No assertion about the subsequent trace is needed. -/
theorem direct_of_prefix_eq {c d : Curve} {t s : ℝ} {J : Set ℝ} {T : Region}
    (ht : t ∈ Ioc (0 : ℝ) 1) (hs : s ∈ I)
    (h : d.part 0 s = c.part 0 t)
    (hne : c.run 0 ≠ c.run t)
    (hland : c.run t ∈ realPt '' J) (hT : c.run '' Icc 0 t ⊆ T)
    (hdir : c.run '' Ioo 0 t ⊆ half) : ConfinedLanding d J T ∅ True := by
  have htI : t ∈ I := ⟨ht.1.le,ht.2⟩
  have he := congrArg Curve.rep h
  rw [N1_1.rep_part d hs,N1_1.rep_part c htI] at he
  have hscaled (v : I) : d.run (s*(v:ℝ)) = c.run (t*(v:ℝ)) := by
    change d.run (N1_1.scaleI ⟨s,hs⟩ v) = c.run (N1_1.scaleI ⟨t,htI⟩ v)
    rw [N1_2.run_eq_rep d (N1_1.scaleI ⟨s,hs⟩ v),
      N1_2.run_eq_rep c (N1_1.scaleI ⟨t,htI⟩ v)]
    exact congrArg (fun p : RawCurve => p v) he
  have hstart : d.run 0 = c.run 0 := by simpa using hscaled 0
  have hend : d.run s = c.run t := by simpa using hscaled 1
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (fun e => hne (hstart.symm.trans (by rw [← e] at hend; exact hend)))
  have hearlier (v : ℝ) (hv : v ∈ Ioo 0 s) : d.run v ∈ half := by
    let V : I := ⟨v/s,⟨div_nonneg hv.1.le hs0.le,(div_le_one hs0).2 hv.2.le⟩⟩
    have hV0 : 0 < (V:ℝ) := div_pos hv.1 hs0
    have hV1 : (V:ℝ) < 1 := (div_lt_one hs0).2 hv.2
    have hval := hscaled V
    rw [show s*(V:ℝ) = v by dsimp [V]; field_simp] at hval
    rw [hval]
    exact hdir ⟨t*(V:ℝ),⟨mul_pos ht.1 hV0,by nlinarith [ht.1,hV1]⟩,rfl⟩
  refine ⟨s,⟨hs0,hs.2⟩,hend.symm ▸ hland,?_,fun v hv hn => (hn (hearlier v hv)).elim,?_⟩
  · rw [← N15_1.trace_part d le_rfl hs.1 hs.2,h,N15_1.trace_part c le_rfl ht.1.le ht.2]
    exact hT
  · rintro - _ ⟨v,hv,rfl⟩
    exact hearlier v hv

theorem direct_of_prefix_limits {c d : Curve} {t : ℝ} {J : Set ℝ} {T : Region}
    {u : ℕ → ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hu : Tendsto u atTop (𝓝 t)) (h : ∀ n, (c.part 0 (u n)).Prefix d)
    (hne : c.run 0 ≠ c.run t)
    (hland : c.run t ∈ realPt '' J) (hT : c.run '' Icc 0 t ⊆ T)
    (hdir : c.run '' Ioo 0 t ⊆ half) : ConfinedLanding d J T ∅ True := by
  obtain ⟨s,hs,he⟩ := prefix_limit hu h
  exact direct_of_prefix_eq ht hs he hne hland hT hdir

end IGBlueprint.Lib.N5_4
