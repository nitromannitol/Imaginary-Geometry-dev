import IGBlueprint.Lib.N49_1FinRgt

/-!
# Node 49.1: the stop as a stop of the radial path

`exists_stop`: a stop of the branch in the sense of the statement (known a little later, from the driver and the closing mark) is almost
surely a function `τ` of the path, and `τ` is a stop of the completed past of the radial law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N36_2Fin (Open35_3)
open IGBlueprint.Lib.N36_2Fin.Rad (cw legal_cw live_cw)

/-- A dense sequence of times. -/
def qs : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

theorem qs_ex {s t : ℝ≥0} (h : s < t) : ∃ n, qs n ∈ Ioo s t :=
  (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (exists_between h)

/-- The infimum over a sequence of events. -/
def inf' {X : Type} (E : ℕ → Set X) (x : X) : ℝ≥0 := sInf {t | ∃ n, x ∈ E n ∧ t = qs n}

theorem inf_le {X : Type} {E : ℕ → Set X} {x : X} {n : ℕ} (h : x ∈ E n) : inf' E x ≤ qs n :=
  csInf_le (OrderBot.bddBelow {t | ∃ n, x ∈ E n ∧ t = qs n}) ⟨n, h, rfl⟩

theorem meas_inf {X : Type} [MeasurableSpace X] {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) : Measurable (inf' E) := by
  refine measurable_of_Iio fun a => ?_
  have e : inf' E ⁻¹' Iio a = (⋃ n, E n ∩ {_x | qs n < a}) ∪ (⋂ n, (E n)ᶜ) ∩ {_x | 0 < a} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff]
    by_cases hx : ∃ n, x ∈ E n
    · obtain ⟨n₀, h₀⟩ := hx
      constructor
      · intro h
        obtain ⟨t, ⟨n, hn, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (s := {t | ∃ n, x ∈ E n ∧ t = qs n}) ⟨_, n₀, h₀, rfl⟩ h
        exact .inl ⟨n, hn, ht⟩
      · rintro (⟨n, hn, ht⟩ | h)
        · exact (inf_le hn).trans_lt ht
        · exact absurd h₀ (h.1 n₀)
    · have h2 : inf' E x = 0 := by
        have : {t | ∃ n, x ∈ E n ∧ t = qs n} = ∅ := eq_empty_iff_forall_notMem.2 fun t ⟨n, hn, _⟩ => hx ⟨n, hn⟩
        unfold inf'; rw [this]; exact NNReal.sInf_empty
      rw [h2]
      constructor
      · exact fun h => .inr ⟨fun n hn => hx ⟨n, hn⟩, h⟩
      · rintro (⟨n, hn, _⟩ | h)
        · exact absurd ⟨n, hn⟩ hx
        · exact h.2
  rw [e]
  exact (MeasurableSet.iUnion fun n => (hE n).inter (MeasurableSet.const _)).union
    ((MeasurableSet.iInter fun n => (hE n).compl).inter (MeasurableSet.const _))

/-- The driver and the closing mark, read from the past. -/
def ob (p : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) : ℝ≥0 → ℝ × ℝ := fun s => (p.1 s, p.2.1 1 s)

theorem meas_ob : Measurable ob := Measurable.of_eval fun s =>
  ((measurable_pi_apply s).comp measurable_fst).prodMk ((measurable_pi_apply s).comp ((measurable_pi_apply 1).comp measurable_snd.fst))

theorem ob_past (r : Radial) (t : ℝ≥0) : ob (r.past t) = oneMark r 1 t := rfl

variable {K : ℝ} {v : ℂ}

theorem exists_stop (h35 : Open35_3) (hK : 4 < K) (hv : v ∈ H) {T : HField → ℝ≥0} (hT : radialStop (J K) (RT K v) 1 T) :
    ∃ τ : Radial → ℝ≥0, Measurable τ ∧ RecordStop (radial K (0 / Real.sqrt K) (cw v.arg K)) Radial.past τ ∧ ∀ᵐ g ∂J K, T g = τ (RT K v g) := by
  have hK0 : 0 < K := by linarith
  have hm : ∀ s, Measurable fun r : Radial => r.past s := N20_1Z.measurable_past
  have hR := measurable_RT hK0 hv
  have key : ∀ t s : ℝ≥0, t < s → ∃ D, MeasurableSet D ∧ ∀ᵐ g ∂J K, T g ≤ t ↔ (RT K v g).past s ∈ ob ⁻¹' D := fun t s hts => by
    obtain ⟨_, ⟨D, hD, rfl⟩, h⟩ := hT.2 t s hts
    exact ⟨D, hD, h⟩
  choose D hD hDe using fun n => key (qs n) (qs n + 1) (lt_add_of_pos_right _ one_pos)
  let E : ℕ → Set Radial := fun n => (fun r : Radial => r.past (qs n + 1)) ⁻¹' (ob ⁻¹' D n)
  have hE : ∀ n, MeasurableSet (E n) := fun n => hm _ (meas_ob (hD n))
  have hτ := meas_inf hE
  have hTe : ∀ᵐ g ∂J K, T g = inf' E (RT K v g) := by
    filter_upwards [ae_all_iff.2 hDe] with g hg
    have e : {t | ∃ n, RT K v g ∈ E n ∧ t = qs n} = {t | ∃ n, T g ≤ qs n ∧ t = qs n} := by
      ext t; exact exists_congr fun n => and_congr_left fun _ => (hg n).symm
    unfold inf'
    rw [e]
    refine le_antisymm ?_ ?_
    · obtain ⟨n, hn⟩ := qs_ex (lt_add_of_pos_right (T g) one_pos)
      refine le_csInf ⟨_, n, hn.1.le, rfl⟩ ?_
      rintro _ ⟨n, hn, rfl⟩; exact hn
    · refine le_of_forall_gt fun a ha => ?_
      obtain ⟨n, hn⟩ := qs_ex ha
      exact (csInf_le (OrderBot.bddBelow {t | ∃ n, T g ≤ qs n ∧ t = qs n}) ⟨n, hn.1.le, rfl⟩).trans_lt hn.2
  refine ⟨inf' E, hτ, ⟨hτ.aemeasurable, fun t => ?_⟩, hTe⟩
  have hα := arg_mem' hv
  have hl : ∀ᵐ r ∂radial K (0 / Real.sqrt K) (cw v.arg K), r.life = ⊤ := by
    obtain ⟨ε, h0, hc⟩ := N35_2Fin.exists_cls (legal_cw hK hα)
    exact (N35_2Fin.ae_good hK0 h0 hc).mono fun r h => h.1.life
  refine known_right (b := 0) hK0 (legal_cw hK hα).1 (live_cw hK) hl fun s hs => ?_
  obtain ⟨D', hD', h⟩ := key t s hs
  refine ⟨(fun r : Radial => r.past s) ⁻¹' (ob ⁻¹' D'), ⟨_, meas_ob hD', rfl⟩, ?_⟩
  have hM : MeasurableSet {r : Radial | r ∈ {r | inf' E r ≤ t} ↔ r ∈ (fun r : Radial => r.past s) ⁻¹' (ob ⁻¹' D')} := by
    have a1 : MeasurableSet {r | inf' E r ≤ t} := hτ measurableSet_Iic
    have a2 : MeasurableSet ((fun r : Radial => r.past s) ⁻¹' (ob ⁻¹' D')) := hm s (meas_ob hD')
    exact a1.iff a2
  rw [← radial_law h35 hK hv]
  refine (ae_map_iff hR.aemeasurable hM).2 ?_
  filter_upwards [h, hTe] with g h1 h2
  show inf' E (RT K v g) ≤ t ↔ _
  rw [← h2]; exact h1

end IGBlueprint.Lib.N49_1Fin
