import IGBlueprint.Lib.N30_2FinB1Rec

/-!
# Node 30.2, step B1: one request in a proper window

`one_request_proper`: the Prop `OneRequest d` for a proper window. The mean is `G (Z, j)`, `Z` the stopped
trace and `j` the index of the request, and `f` reads `G (Z, 0)` in the geometric record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_2FinB1

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K1 IGBlueprint.Lib.N25_1Fin

variable {n : ℕ} {p : Seed} {U W : Window} {m : ℂ → ℝ} {z : Fin n → ℂ} {k : ℕ} {o : Option ℝ} {i : Fin n}

/-- What the request sees is the recorded past. -/
theorem outside_eq {g : Fin n → Ray} (h : Rg p (around U (z i)) (g i))
    (hT : stp o W (g i k) ≤ Ray.endTime (around U (z i)) (g i) k)
    (hP : Past U (z i) k (stp o W) (g i k)) :
    points (Schedule.outside U z g (oneCut i o W k g)) =
      points U \ hul (z i) (rcdAt (stp o W) (g i k)) := by
  have hl : N30_2Cpl.clockLevel (around U (z i)) (g i) (stp o W (g i k)) ≤ k := Nat.sInf_le hT
  have e1 : (⋃ j, (oneCut i o W k g j).seen U z g) = hul (z i) (rcdAt (stp o W) (g i k)) := by
    refine (iUnion_const (ι := Fin 1) (Ray.front U (z i) (g i) (stp o W (g i k))).finiteTrace).trans ?_
    show (Ray.front U (z i) (g i) (stp o W (g i k))).finiteTrace = _
    rw [N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto, hul_rcd]
    congr 1
    refine (rcd_trace (g i (N30_2Cpl.clockLevel (around U (z i)) (g i) (stp o W (g i k)))) _).symm.trans ?_
    rw [h.level_absolute hl (N25_1Fin.Rg.clock_le ⟨k, hT⟩), rcd_trace]
  rw [N25_1Fin.points_outside, e1, hP.hul_closed.closure_eq]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U} {γ : Ω → Fin n → Ray} {θ : Fin n → ℝ}

theorem cut_of [IsProbabilityMeasure P] (hp : p.good) (hD : Dom U m)
    (hs : RaySample (.proper U m) p P (z i) (θ i) h fun x => γ x i) (hW : (0 : ℂ) ∈ points W)
    (hWk : points W ⊆ points (exhauster (around U (z i)) k)) (o : Option ℝ) :
    Cut P p (around U (z i)) (fun x => γ x i) k (stp o W) := by
  have hE := laws hp hD hs.1 (θ i * p.σ)
  have h1 := stage_law hp hD hs k
  have h2 := ray_stop hp hD hs hW hWk o
  have e : (P.map fun x => (γ x i k, moveField (around U (z i)) (z i) (θ i * p.σ) (h x))).map Prod.fst =
      P.map fun x => γ x i k := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1.1]; rfl
  refine ⟨rg_proper hE (sample_law hD.2.2.1 hs), measurable_fst.comp_aemeasurable h1.1, ?_,
    ae_of_ae_map h1.1 h2.2, (ray_past hp hD hs hW hWk o).1⟩
  rw [← e]; exact h2.1

/-- **One request in a proper window.** -/
theorem one_proper [IsProbabilityMeasure P] (hp : p.good) (hD : Dom U m) (hh : AEMeasurable h P)
    (hs : RaySample (.proper U m) p P (z i) (θ i) h fun x => γ x i) (hW : (0 : ℂ) ∈ points W)
    (hWk : points W ⊆ points (exhauster (around U (z i)) k)) (o : Option ℝ) :
    let s := fun x => oneCut i o W k (γ x)
    let A := fun x => Schedule.outside U z (γ x) (s x)
    let Z := fun x => Schedule.record U z (γ x) (s x) .geometric
    let R := fun x => Schedule.record U z (γ x) (s x) .all
    let j := fun x => (s x 0).index U z (γ x)
    ∃ (M : Ω → Fld U) (f : Reports n → Fld U), Measurable f ∧
      SplitMean (.proper U m) P (readSigma P R) h A M ∧
      ∀ᵐ x ∂P, ∀ g, plateau ((Background.proper U m).wall (A x)) U g 1 →
        M x = f (Z x) + ((j x : ℝ) * p.r) • plateU U ((Background.proper U m).wall (A x)) g := by
  intro s A Z R j
  have H := cut_of hp hD hs hW hWk o
  obtain ⟨hR, hpast⟩ := ray_past hp hD hs hW hWk o
  obtain ⟨G, hGm, hG, hGh, hGt⟩ := one_ray hp hD hs hW hWk o
  have hA : ∀ᵐ x ∂P, points (A x) = points U \ hul (z i) (rcdAt (stp o W) (γ x i k)) := by
    filter_upwards [H.rg, H.le, hpast] with x a b c
    exact outside_eq a b c.1
  have hAo : ∀ᵐ x ∂P, oneR U (z i) (rcdAt (stp o W) (γ x i k)) = A x := by
    filter_upwards [hA, hpast] with x a b
    refine SetLike.coe_injective ?_
    show points (oneR U (z i) _) = points (A x)
    rw [a, oneR_eq b.1]
  have hσ : readSigma P R = readSigma P fun x => rcdAt (stp o W) (γ x i k) := sigma_eq hD.2.2.1 H
  refine ⟨fun x => G (pre (rcdAt (stp o W) (γ x i k)), lab o W (exhauster (around U (z i)) 0) (γ x i k)),
    fun L => G (pre (rd i k L), 0), hGm.comp ((meas_pre.comp (meas_rd i k)).prodMk measurable_const), ?_, ?_⟩
  · rw [hσ]
    refine split_of_green (N21_3.readSigma_le _ _) hh ?_ ?_ ?_
    · have hm : Measurable (oneR U (z i)) :=
        (meas_restR U fun _ => z i).comp (measurable_pi_iff.2 fun _ => measurable_id)
      refine ⟨(hm.comp_aemeasurable hR).congr hAo, fun B hB => ?_⟩
      refine ⟨(fun x => oneR U (z i) (hR.mk _ x)) ⁻¹' B,
        (hm.comp (N30_2Ker.measurable_mk_readSigma hR)) hB, ?_⟩
      filter_upwards [hR.ae_eq_mk, hAo] with x hx hx'
      rw [mem_preimage, mem_preimage, ← hx, hx']
    · filter_upwards [hA, hGh] with x a b
      rw [a]; exact b
    · exact N26_1Fin.greenGiven_congr hG (ae_of_all _ fun _ => rfl) (hA.mono fun x hx => hx.symm)
  · filter_upwards [H.rg, hA, hpast, hGt] with x a b c d g hg
    have hw : (Background.proper U m).wall (A x) = hul (z i) (rcdAt (stp o W) (γ x i k)) := by
      show points U \ points (A x) = _
      rw [b, Set.sdiff_sdiff_right_self]
      exact inter_eq_self_of_subset_right c.1.hul_sub
    rw [hw] at hg ⊢
    have hj : j x = lab o W (exhauster (around U (z i)) 0) (γ x i k) := index_lab a
    have hZ : pre (rd i k (Z x)) = pre (rcdAt (stp o W) (γ x i k)) := by
      show pre (rd i k (Schedule.record U z (γ x) (oneCut i o W k (γ x)) .geometric)) = _
      rw [record_geo, rd_one, pre_rcd c.1.good c.2 c.1.geo]
      exact pre_record c.1.good c.2 c.1.geo _
    have h1 := d (-j x) g hg
    rw [← hj, add_neg_cancel] at h1
    show G (_, lab o W (exhauster (around U (z i)) 0) (γ x i k)) = G (pre (rd i k (Z x)), 0) + _
    rw [hZ, h1, ← hj, add_assoc, ← add_smul]
    push_cast
    rw [neg_mul, neg_add_cancel, zero_smul, add_zero]

/-- **Step B1 of node 30.2: one request in a proper window.** -/
theorem one_request_proper {n : ℕ} (d : Survey n) (hU : d.b.U ≠ ⊤) : OneRequest d := by
  obtain ⟨b, p, z, θ⟩ := d
  intro Ω _ P h γ hd i o W k hW hWk
  obtain ⟨hp, -, -, hf⟩ := hd
  rcases bg_cases hf.1 with ⟨-, U, m, hb, h1, h2, h3⟩ | ⟨hU', -⟩
  swap
  · exact absurd hU' hU
  change b = .proper U m at hb
  subst hb
  have := hf.2.1
  have hD : Dom U m := ⟨h1, h3, hU, h2⟩
  have hs := hf.2.2.2.1 i
  refine ⟨adapted hU (cut_of hp hD hs hW.1 hWk o), ?_⟩
  obtain ⟨M, f, hfm, hM, hr⟩ := one_proper hp hD hf.2.2.1.1 hs hW.1 hWk o
  refine ⟨M, f, hfm, hM, hr.mono fun x hx g hg => ?_⟩
  have e : turnMean U ((Background.proper U m).wall (Schedule.outside U z (γ x) (oneCut i o W k (γ x)))) g =
      plateU U ((Background.proper U m).wall (Schedule.outside U z (γ x) (oneCut i o W k (γ x)))) g :=
    ite_eq_right hU
  exact (hx g (hg hU)).trans (by rw [← e]; rfl)

end IGBlueprint.Lib.N30_2FinB1
