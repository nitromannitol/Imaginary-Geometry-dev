import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N47_4FinTls
import IGBlueprint.Lib.N38_1FinDn
import IGBlueprint.Lib.N1_1LiftCut

/-!
# Node 78.1, `TwinStep`: two curves with the same tail

`first_tail`: a point which both curves visit in the common tail only is met for the first time at the same place, with the same rest.
`tail_time`: a time of the common tail of one curve has a time of the other one with the same rest.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mwd
open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

variable {M M' : Curve} {σ σ' : ℝ}

theorem firstTime_spec {M : Curve} {p : Sph} (h : p ∈ M.trace) :
    M.firstTime {p} ∈ I ∧ M.run (M.firstTime {p}) = p ∧ ∀ t ∈ I, M.run t = p → M.firstTime {p} ≤ t := by
  have hS : IsClosed {t : ℝ | t ∈ I ∧ M.run t ∈ ({p} : Set Sph)} :=
    isClosed_Icc.inter (isClosed_singleton.preimage (N17_2Window.continuous_run M))
  have hne : {t : ℝ | t ∈ I ∧ M.run t ∈ ({p} : Set Sph)}.Nonempty := by
    obtain ⟨t, ht, e⟩ := h
    exact ⟨t, ht, e⟩
  have hb : BddBelow {t : ℝ | t ∈ I ∧ M.run t ∈ ({p} : Set Sph)} := ⟨0, fun t ht => ht.1.1⟩
  have h1 := hS.csInf_mem hne hb
  have e : M.firstTime {p} = sInf {t : ℝ | t ∈ I ∧ M.run t ∈ ({p} : Set Sph)} := (csInf_insert hb hne).trans (inf_eq_right.2 h1.1.2)
  rw [e]
  exact ⟨h1.1, h1.2, fun t ht hp => csInf_le hb ⟨ht, hp⟩⟩

theorem nontrivial_part {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : M.run s ≠ M.run t) :
    (M.part a b).Nontrivial := by
  show (M.part a b).trace.Nontrivial
  rw [N47_3Fin.trace_part M ha hab hb]
  exact ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, h⟩

/-- A time of the common tail of `M'` is a time of the common tail of `M`. -/
theorem tail_time (hσ : σ ∈ I) (hσ' : σ' ∈ I) (h : M'.part σ' 1 = M.part σ 1) (hn : M.run σ ≠ M.run 1) {t : ℝ} (ht : t ∈ Icc σ' 1) :
    ∃ s ∈ Icc σ 1, M.run s = M'.run t ∧ M.part σ s = M'.part σ' t ∧ M.part s 1 = M'.part t 1 := by
  have hnt : (M'.part σ' 1).Nontrivial := by
    rw [h]; exact nontrivial_part hσ.1 hσ.2 le_rfl ⟨le_rfl, hσ.2⟩ ⟨hσ.2, le_rfl⟩ hn
  obtain ⟨s, hs, h1, h2, h3⟩ := N47_3Fin.cut_common hσ'.2 hσ.2 h.symm hnt ht
  exact ⟨s, hs, h3, h1, h2⟩

/-- **The first visit of a point of the common tail.** -/
theorem first_tail (hσ : σ ∈ I) (hσ' : σ' ∈ I) (h : M'.part σ' 1 = M.part σ 1) (hne : M'.start ≠ M'.finish) {p : Sph}
    (hp : p ∈ M.trace) (h0 : p ∉ M.run '' Icc 0 σ) (h0' : p ∉ M'.run '' Icc 0 σ') :
    p ∈ M'.trace ∧ σ < M.firstTime {p} ∧ σ' < M'.firstTime {p} ∧ M'.part (M'.firstTime {p}) 1 = M.part (M.firstTime {p}) 1 ∧
      M'.part σ' (M'.firstTime {p}) = M.part σ (M.firstTime {p}) := by
  obtain ⟨hθ, eθ, minθ⟩ := firstTime_spec hp
  set θ := M.firstTime {p}
  have lt1 : σ < θ := not_le.1 fun hle => h0 ⟨θ, ⟨hθ.1, hle⟩, eθ⟩
  have e0 : M.run σ = M'.run σ' := by
    have := congrArg Curve.start h
    rwa [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero, eq_comm] at this
  have e1 : M.run 1 = M'.run 1 := by
    have := congrArg Curve.finish h
    rwa [N47_3Fin.run_part_one, N47_3Fin.run_part_one, eq_comm] at this
  have hσp : M.run σ ≠ p := fun e => h0 ⟨σ, ⟨hσ.1, le_rfl⟩, e⟩
  obtain ⟨t, ht, h1, h2, h3⟩ := N47_3Fin.cut_common hσ.2 hσ'.2 h
    (nontrivial_part hσ.1 hσ.2 le_rfl ⟨le_rfl, hσ.2⟩ ⟨lt1.le, hθ.2⟩ (by rwa [eθ])) (c := θ) ⟨lt1.le, hθ.2⟩
  have htI : t ∈ I := ⟨hσ'.1.trans ht.1, ht.2⟩
  have hp' : p ∈ M'.trace := ⟨t, htI, h3.trans eθ⟩
  obtain ⟨hτ, eτ, minτ⟩ := firstTime_spec hp'
  set τ := M'.firstTime {p}
  have lt2 : σ' < τ := not_le.1 fun hle => h0' ⟨τ, ⟨hτ.1, hle⟩, eτ⟩
  have hτt : τ ≤ t := minτ t htI (h3.trans eθ)
  have key : τ = t := by
    refine hτt.eq_of_not_lt fun hlt => ?_
    have hnt : (M'.part σ' t).Nontrivial :=
      nontrivial_part hσ'.1 ht.1 ht.2 ⟨le_rfl, ht.1⟩ ⟨lt2.le, hτt⟩ (by rw [← e0, eτ]; exact hσp)
    obtain ⟨c, hc, -, h5, h6⟩ := N47_3Fin.cut_common ht.1 lt1.le h1.symm hnt (c := τ) ⟨lt2.le, hτt⟩
    have hcθ : c = θ := le_antisymm hc.2 (minθ c ⟨hσ.1.trans hc.1, hc.2.trans hθ.2⟩ (h6.trans eτ))
    rw [hcθ] at h5
    have hconst : ∀ v ∈ Icc τ t, M'.run v = p := fun v hv => by
      have h7 : M'.run v ∈ (M'.part τ t).trace := by rw [N47_3Fin.trace_part M' hτ.1 hτt ht.2]; exact ⟨v, hv, rfl⟩
      rw [← h5, N47_3Fin.trace_part M hθ.1 le_rfl hθ.2, Icc_self, image_singleton] at h7
      exact h7.trans eθ
    obtain ⟨v, hv1, hv2, hv⟩ := N38_1Fin.no_pause hne (s := ⟨τ, hτ⟩) (t := ⟨t, htI⟩) hlt
    refine hv ?_
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
    exact (hconst v ⟨hv1, hv2⟩).trans eτ.symm
  exact ⟨hp', lt1, lt2, by rw [key]; exact h2, by rw [key]; exact h1⟩

end IGBlueprint.Lib.N78_Mwd
