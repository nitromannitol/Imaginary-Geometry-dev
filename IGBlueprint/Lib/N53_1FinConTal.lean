import IGBlueprint.Lib.N29_12FinSep
import IGBlueprint.Lib.N29_9Fin

/-!
# Node 53.1: a path which runs along a line for ever

`Runs x f t`: from the time `t` on the path `x` runs along `f`. `run_of_co`: under the contact rule a common piece at `t` gives `Runs`. `first_run`: when `x`
starts off the line `f` and runs along `f` from some time on, there is a first time of this kind.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc Fol)
open IGBlueprint.Lib.N28_4Fin (CR)
open IGBlueprint.Lib.N29_12Fin (follow)

variable {x f : ℝ → ℂ} {t : ℝ}

/-- From the time `t` on the path `x` runs along `f`. -/
def Runs (x f : ℝ → ℂ) (t : ℝ) : Prop := ∃ σ : ℝ → ℝ, ContinuousOn σ (Ici t) ∧ StrictMonoOn σ (Ici t) ∧ ∀ r ≥ t, x r = f (σ r)

theorem Runs.later (h : Runs x f t) {s : ℝ} (hs : t ≤ s) : Runs x f s := by
  obtain ⟨σ, h1, h2, h3⟩ := h
  exact ⟨σ, h1.mono (Ici_subset_Ici.2 hs), h2.mono (Ici_subset_Ici.2 hs), fun r hr => h3 r (hs.trans hr)⟩

theorem Runs.co (h : Runs x f t) : ∃ τ, x t = f τ ∧ Co x f t τ := by
  obtain ⟨σ, h1, h2, h3⟩ := h
  exact ⟨σ t, h3 t le_rfl, t + 1, by show t < t + 1; linarith, σ, rfl, h1.mono Icc_subset_Ici_self, h2.mono Icc_subset_Ici_self, fun r hr => (h3 r hr.1).symm⟩

/-- The clock of a line. -/
theorem line_clk (hf : ProperLine f) : ∃ R : ℂ → ℝ, ContinuousOn R (range f) ∧ ∀ r, R (f r) = r := by
  have he := (N29_9Fin.line_embedding hf).isEmbedding
  refine ⟨Function.invFun f, ?_, Function.leftInverse_invFun hf.inj⟩
  rintro _ ⟨r, rfl⟩
  have h1 : Function.invFun f (f r) = r := Function.leftInverse_invFun hf.inj r
  show Tendsto _ (𝓝[range f] (f r)) (𝓝 (Function.invFun f (f r)))
  rw [h1, ← he.map_nhds_eq, tendsto_map'_iff]
  exact tendsto_id.congr fun s => (Function.leftInverse_invFun hf.inj s).symm

/-- **A common piece goes on for ever.** -/
theorem run_of_co (hf : ProperLine f) (hx : Continuous x) (hc : ∀ s ≥ t, ∀ τ, x s = f τ → CR (fun r => Complex.exp (x r)) (fun r => Complex.exp (f r)) s τ)
    {τ : ℝ} (h : Co x f t τ) : Runs x f t := by
  obtain ⟨R, hR, hR'⟩ := line_clk hf
  have hla : ∀ q, LocArc f q := fun q => ⟨1, one_pos, hf.cont.continuousOn, hf.inj.injOn⟩
  have hnl : ∀ q : ℂ, ¬ Tendsto f atTop (𝓝 q) := fun q hq => not_tendsto_nhds_of_tendsto_atTop hf.hi q.re ((Complex.continuous_re.tendsto q).comp hq)
  have key : ∀ B, ∃ σ, Fol x f t B σ := fun B => by
    obtain ⟨σ, -, hσ⟩ := follow (B := B) hx.continuousOn hf.cont (fun q _ => hla q) (fun q _ => hnl _) (fun a ha β _ hab hrev =>
      N29_12Fin.Co.log hx.continuousAt hf.cont.continuousAt hab ((hc a ha.1.le β hab).keep (N29_12Fin.Co.exp hrev))) h
    exact ⟨σ, hσ⟩
  have e : ∀ {B σ}, Fol x f t B σ → EqOn (R ∘ x) σ (Icc t B) := fun {B σ} hσ r hr => by
    show R (x r) = _
    rw [← hσ.pos r hr, hR']
  have hr : ∀ r ≥ t, x r = f (R (x r)) := fun r hr => by
    obtain ⟨σ, hσ⟩ := key r
    have h1 := hσ.pos r ⟨hr, le_rfl⟩
    rw [← h1, hR']
  refine ⟨R ∘ x, hR.comp hx.continuousOn fun r h => ⟨_, (hr r h).symm⟩, fun a ha b hb hab => ?_, hr⟩
  obtain ⟨σ, hσ⟩ := key b
  rw [e hσ ⟨ha, hab.le⟩, e hσ ⟨hb, le_rfl⟩]
  exact hσ.mono ⟨ha, hab.le⟩ ⟨hb, le_rfl⟩ hab

theorem mono_Ici {g : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn g (Ici T)) (hm : StrictMonoOn g (Ioi T)) : StrictMonoOn g (Ici T) := by
  intro a ha b hb hab
  rcases (show T ≤ a from ha).eq_or_lt with rfl | h
  · set m := (T + b) / 2 with hm'
    have h1 : T < m := by linarith
    have h2 : m < b := by linarith
    refine lt_of_le_of_lt ?_ (hm h1 hab h2)
    have h3 : Tendsto g (𝓝[>] T) (𝓝 (g T)) := (hc T self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine le_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsGT h1] with r hr using (hm hr.1 h1 hr.2).le
  · exact hm h (h.trans hab) hab

/-- **The first time.** -/
theorem first_run (hf : ProperLine f) (hx : Continuous x) (h0 : x 0 ∉ range f) (h : ∃ t ≥ 0, Runs x f t) :
    ∃ T > 0, Runs x f T ∧ ∀ t > 0, Runs x f t → T ≤ t := by
  obtain ⟨R, hR, hR'⟩ := line_clk hf
  set M := {t | 0 ≤ t ∧ Runs x f t} with hM
  have hne : M.Nonempty := h
  have hbd : BddBelow M := ⟨0, fun t ht => ht.1⟩
  set T := sInf M with hT
  have hT0 : 0 ≤ T := le_csInf hne fun t ht => ht.1
  have hlt : ∀ r > T, Runs x f r := fun r hr => by
    obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt hne hr
    exact ht.2.later htr.le
  have hcl : IsClosed (x ⁻¹' range f) := (N29_9Fin.line_embedding hf).isClosed_range.preimage hx
  have hmem : ∀ r ≥ T, x r ∈ range f := by
    have h1 : closure (Ioi T) ⊆ x ⁻¹' range f := closure_minimal (fun r hr => by
      obtain ⟨σ, -, -, h3⟩ := hlt r hr
      exact ⟨_, (h3 r le_rfl).symm⟩) hcl
    rw [closure_Ioi] at h1
    exact h1
  have hr : ∀ r ≥ T, x r = f (R (x r)) := fun r h => by
    obtain ⟨s, hs⟩ := hmem r h
    rw [← hs, hR']
  have hRx : ContinuousOn (R ∘ x) (Ici T) := hR.comp hx.continuousOn hmem
  have hmo : StrictMonoOn (R ∘ x) (Ioi T) := fun a ha b hb hab => by
    obtain ⟨σ, -, h2, h3⟩ := hlt a ha
    show R (x a) < R (x b)
    rw [h3 a le_rfl, h3 b hab.le, hR', hR']
    exact h2 (self_mem_Ici) hab.le hab
  have hrun : Runs x f T := by
    refine ⟨R ∘ x, hRx, ?_, hr⟩
    exact mono_Ici hRx hmo
  have hpos : 0 < T := hT0.lt_of_ne fun h1 => h0 (hmem 0 h1.symm.le)
  exact ⟨T, hpos, hrun, fun t ht h1 => csInf_le hbd ⟨ht.le, h1⟩⟩

end IGBlueprint.Lib.N53_1Fin
