import IGBlueprint.Lib.N43_2FinLand
import IGBlueprint.Lib.N27_3K9Rec
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N72_8FinWryEvt

/-!
# Node 72.8, `ChartRay`: the position of a ray at a fixed time is measurable

`ray_data`: measurable versions `L t`, `Y t` of the live times and of the positions of the ray from `z`; they are right for each field for which the ray is fine.
`meas_near`, `meas_injq`: the conditions of `Runq` are measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Wry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

variable {k : ℝ} {b : Steps} {z : ℂ}

/-- **The live times and the positions of a ray are measurable in the field.** -/
theorem ray_data (hk : flowing k) (hb : b.valid) (hz : z ∈ H) (θ : ℝ) : ∃ (L : ℝ → Set HField) (Y : ℝ → HField → ℂ),
    (∀ t, MeasurableSet (L t)) ∧ (∀ t, Measurable (Y t)) ∧ ∀ g, N28_2Fin.Fine (around hWin z) (halfRay k θ b z g) → ∀ t,
      (t ∈ Lv k θ b z g ↔ g ∈ L t) ∧ (t ∈ Lv k θ b z g → Xr k θ b z g t = Y t g) := by
  set V := around hWin z with hV
  have hm : ∀ (n : ℕ) (t : ℝ), Measurable fun g => (halfRay k θ b z g n).η t := fun n t =>
    (measurable_pi_apply t).comp (N20_0.measurable_planeη.comp ((measurable_pi_apply n).comp (N43_2Fin.version (θ := θ) hk hb hz).1))
  let A : ℝ → ℕ → Set HField := fun t n => {g | (halfRay k θ b z g n).η t ∈ points (exhauster V n)}
  have hA : ∀ t n, MeasurableSet (A t n) := fun t n => (exhauster V n).isOpen.measurableSet.preimage (hm n t)
  have hex : ∀ t g, ∃ n, g ∈ A t n ∨ ∀ m, g ∉ A t m := fun t g => by
    by_cases h : ∃ m, g ∈ A t m
    · obtain ⟨m, hm⟩ := h; exact ⟨m, .inl hm⟩
    · exact ⟨0, .inr fun m hm => h ⟨m, hm⟩⟩
  have hidx : ∀ t, Measurable fun g => Nat.find (hex t g) := fun t => measurable_find (hex t) fun n =>
    (hA t n).union (by
      have : {g | ∀ m, g ∉ A t m} = ⋂ m, (A t m)ᶜ := by ext g; simp
      exact (this ▸ MeasurableSet.iInter fun m => (hA t m).compl : MeasurableSet {g | ∀ m, g ∉ A t m}))
  have hY : ∀ t, Measurable fun q : ℕ × HField => (halfRay k θ b z q.2 q.1).η t + z := fun t =>
    measurable_from_prod_countable_right fun n => (hm n t).add_const z
  refine ⟨fun t => ⋃ n, A t n, fun t g => (halfRay k θ b z g (Nat.find (hex t g))).η t + z, fun t => MeasurableSet.iUnion (hA t),
    fun t => (hY t).comp ((hidx t).prodMk measurable_id), fun g hf t => ?_⟩
  have hw := hf.walks
  have h1 : ∀ n, g ∈ A t n ↔ t < Ray.endTime V (halfRay k θ b z g) n := fun n => by
    have := N27_3K9.endTime_le_iff hw n t
    rw [← not_le, this, not_not]; rfl
  have h2 : t ∈ Lv k θ b z g ↔ g ∈ ⋃ n, A t n := by
    rw [mem_iUnion]
    constructor
    · intro h; obtain ⟨n, hn⟩ := hw.level h; exact ⟨n, (h1 n).2 hn⟩
    · rintro ⟨n, hn⟩; exact ⟨n, ((h1 n).1 hn).le⟩
  refine ⟨h2, fun h => ?_⟩
  have h3 := (Nat.find_spec (hex t g)).resolve_right fun h4 => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (h2.1 h); exact h4 m hm
  exact congrArg (· + z) (hw.read ((h1 _).1 h3).le).2

section
variable {Ω : Type} [MeasurableSpace Ω]

theorem meas_near {Y : ℝ → Ω → ℂ} {w : Ω → ℂ} (hY : ∀ t, Measurable (Y t)) (hw : Measurable w) (p q : ℚ) : MeasurableSet {ω | Near (fun t => Y t ω) p q (w ω)} := by
  unfold Near
  simp only [ofPred_forall, ofPred_exists, ofPred_and]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_lt ((hY s).dist hw) measurable_const))

theorem meas_injq {Y : ℝ → Ω → ℂ} (hY : ∀ t, Measurable (Y t)) (p q : ℚ) : MeasurableSet {ω | Injq (fun t => Y t ω) p q} := by
  unfold Injq
  simp only [ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((hY s).dist (hY t))
end

end IGBlueprint.Lib.N72_8Fin.Wry
