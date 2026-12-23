import IGBlueprint.Lib.N30_2FinAsm
import IGBlueprint.Lib.N30_2FinProp
import IGBlueprint.Lib.N30_2FinPln
import IGBlueprint.Lib.N42_1FinRead

/-!
# Node 30.2: the mean is read from the record
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N22_1Fin N25_1Fin

variable {n m : ℕ}

/-- The read-off for a mean which is compared with the means of further requests. -/
theorem read_core {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [NeZero n] {d : Survey n}
    (hB : OneRequest d) (hE : ObservedThin d) (hD : SeedsRemovable) (h30 : Input30_1) (hPM : PlaneMean)
    (hPU : PlaneUnique) {h M : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {s : Ω → Schedule n m} (hP : StdAe P)
    (hs : d.samples P h γ) (ha : Schedule.adapted d.b.U d.z P γ s .all) (hc : ∀ᵐ x ∂P, Schedule.noFull (s x))
    (hpos : ∀ᵐ x ∂P, Schedule.positive (s x))
    (hC : Compares (mΩ := mΩ) d.b P h d.z γ (fun x => Schedule.outside d.b.U d.z (γ x) (s x)) M) (hG : G ≤ mΩ)
    (hRG : (letI := mΩ; readSigma P fun x => Schedule.record d.b.U d.z (γ x) (s x) .all) ≤ G)
    (hM : letI := mΩ; SplitMean d.b P G h (fun x => Schedule.outside d.b.U d.z (γ x) (s x)) M) :
    letI := mΩ; Recovers P (fun x => Schedule.record d.b.U d.z (γ x) (s x) .all) fun x => rel d (γ x) (s x) (M x) := by
  have hf := hs.2.2.2
  have : IsProbabilityMeasure P := hf.2.1
  obtain ⟨f, μ, hF⟩ := ae_fine (mΩ := mΩ) hB hE hD h30 hPM hs hpos hc (ae_valid ha) hC hG hM
  have hR := aemeasurable_record_all ha
  have hreg := reg_outside (mΩ := mΩ) h21 h22 hs.1 hf hpos
  obtain ⟨b, p, z, θ⟩ := d
  rcases bg_cases hf.1 with ⟨hU, U, m', hb, h1, h2, h3⟩ | ⟨hU, hb⟩
  · have hb' : b = .proper U m' := hb
    subst hb'
    have key := read_proper (mΩ := mΩ) hP rfl h1 hU h2 h3 hf.2.2.1 hG hR hRG hM hreg.le hF
    have e : (fun x => rel ⟨.proper U m', p, z, θ⟩ (γ x) (s x) (M x)) = M := by
      funext x
      have h0 : ref ⟨.proper U m', p, z, θ⟩ (γ x) (s x) = 0 := by simp only [ref, Request.origin, hU, ite_false]
      simp only [rel, h0, Int.cast_zero, neg_zero, zero_mul, N30_2Ker.shift_zero]
    rw [e]
    exact key
  · have hb' : b = .plane p.r := hb
    subst hb'
    exact read_plane (mΩ := mΩ) hP hPM hPU (N21_3Fin.r_pos hs.1) hs ha.1 hG hR hM hreg.adm hF

/-- **The read-off of the mean.** -/
theorem readOff_of {d : Survey n} (hB : OneRequest d) (hE : ObservedThin d) (hD : SeedsRemovable) (h30 : Input30_1)
    (hPM : PlaneMean) (hPU : PlaneUnique) : ReadOff d m := by
  intro Ω mΩ P r hP hs ha hc hpos
  have hf := hs.2.2.2
  have : IsProbabilityMeasure P := hf.2.1
  have : NeZero n := by
    obtain ⟨x, i, -⟩ := hpos.exists
    exact ⟨fun h => by subst h; exact (r.s x i).label.elim0⟩
  match compare hs.1 hf ha hpos with
  | ⟨M, ⟨_, hM⟩, hC⟩ =>
    exact ⟨M, hM, read_core hB hE hD h30 hPM hPU hP hs ha hc hpos (fun s₁ => hC s₁) (N42_1Fin.readSigma_le _)
      (N42_1Fin.readSigma_mono_of (F := fun x => (Schedule.record d.b.U d.z (r.γ x) (r.s x) .all, d.b.gauge.pin (M x)))
        measurable_fst (ae_of_all _ fun _ => rfl)) hM⟩

end IGBlueprint.Lib.N30_2Fin
