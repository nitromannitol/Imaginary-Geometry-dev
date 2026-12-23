import IGBlueprint.Lib.N46_3FinGdXInv
import IGBlueprint.Lib.N46_3FinGdXMes
import IGBlueprint.Lib.N46_3FinRed

/-!
# Node 46.3, `GoodStep`: the record is measurable; assembly

`rcd_meas`: the record of a visit is measurable. `dom_rec`: the domain of zero is read from it. **`goodStep_of`**: `GoodStep` from 46.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_2Fin IGBlueprint.Lib.N2_3
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N34_5Fin (rec_map)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans)

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i j : ℕ}

theorem law_of {S : WPField p.r → Prop} (M : Mz K p z i) (h : ∀ᵐ g ∂wpField p.r, g ∈ act K p z i → S g) : ∀ᵐ g ∂(sight K p z).law i, S g :=
  (ae_restrict_iff'₀ (act_null M)).2 h

theorem pin_mz (hr : 0 < p.r) (M : Mz K p z i) {g : WPField p.r} (h : N46_2Fin.Site (dom K p z i g)) (e : dom K p z i g = M.U g) :
    pin K p z i g = idx p.r (M.U g) g.rep := by
  show exteriorIndex g (out (dom K p z i g)) = pinInt p.r (pinIx (out (M.U g))) g.rep
  rw [← e]; exact index_eq hr h g

theorem idx_meas {Ω : Type} [MeasurableSpace Ω] (r : ℝ) {U : Ω → Window} (mU : Measurable U) {h : Ω → PlaneField} (mh : Measurable h) :
    Measurable fun g => idx r (U g) (h g) := by
  have h2 : Measurable fun g => (U g, h g) := mU.prodMk mh
  have h3 := (meas_idx r).comp h2
  exact h3

/-- A path stopped at a measurable time, in a measurable section. -/
theorem stop_meas {Ω : Type} [MeasurableSpace Ω] {G : Ω × ℝ → ℂ} (mG : Measurable G) {n : Ω → ℤ} (mn : Measurable n) {T : Ω → ℝ} (mT : Measurable T) :
    Measurable fun g : Ω => fun t : ℝ => pt (deck (n g) (G (g, min t (T g)))) := by
  refine measurable_pi_iff.2 fun t => OnePoint.continuous_coe.measurable.comp ?_
  unfold deck
  have h1 : Measurable fun g => G (g, min t (T g)) := mG.comp (measurable_id.prodMk (measurable_const.min mT))
  have h2 : Measurable fun g => ((n g : ℤ) : ℂ) := (measurable_from_top (f := fun n : ℤ => (n : ℂ))).comp mn
  exact h1.add ((measurable_const.mul h2).mul_const _)

theorem path_meas (hr : 0 < p.r) (hg : ∀ᵐ g ∂wpField p.r, Geo K p z g) (Mb : Mbl K p) (M : Mz K p z i)
    (hs : ∀ᵐ g ∂wpField p.r, g ∈ act K p z i → N46_2Fin.Site (dom K p z i g)) :
    AEMeasurable (fun g : WPField p.r => fun t : ℝ => pt (deck (pin K p z i g) ((strp K p g).liftAt (min t (tm K p z i g))))) ((sight K p z).law i) := by
  obtain ⟨G, mG, hG⟩ := joint_cont Mb.lift (hg.mono fun g h => h.lift_cont)
  have mn : Measurable fun g : WPField p.r => idx p.r (M.U g) g.rep := idx_meas p.r M.mU (N21_2.measurable_rep hr)
  refine ⟨_, stop_meas mG mn M.mT, law_of M ?_⟩
  filter_upwards [hG, M.eq, hs] with g h1 h2 h3 ha
  obtain ⟨a1, -, a3, -⟩ := h2 ha
  funext t
  have e := pin_mz hr M (h3 ha) a3
  show pt (deck (pin K p z i g) ((strp K p g).liftAt (min t (tm K p z i g)))) = pt (deck (idx p.r (M.U g) g.rep) (G (g, min t (M.T g))))
  rw [e, h1, a1]

theorem kept_meas (M : ∀ i, Mz K p z i) (i : ℕ) : AEMeasurable (kept K p z i) ((sight K p z).law i) := by
  refine ⟨fun g => fun j => @ite _ (g ∈ (M j).A ∧ (M j).T g ≤ (M i).T g) (Classical.propDecidable _) (some ((M j).P g)) none,
    measurable_pi_iff.2 fun j => meas_ifsome (q := fun g => g ∈ (M j).A ∧ (M j).T g ≤ (M i).T g) ((M j).mA.inter (measurableSet_le (M j).mT (M i).mT)) (M j).mP, law_of (M i) ?_⟩
  filter_upwards [ae_all_iff.2 fun j => (M j).eA, ae_all_iff.2 fun j => (M j).eq] with g h2 h3 ha
  have a1 := (h3 i ha).1
  funext j
  show (if g ∈ act K p z j ∧ tm K p z j g ≤ tm K p z i g then some (pr K p z j g) else none) = _
  by_cases hj : g ∈ act K p z j
  · obtain ⟨b1, -, -, b4⟩ := h3 j hj
    rw [b1, a1, b4]
    have hj' := (h2 j).1 hj
    by_cases hle : (M j).T g ≤ (M i).T g
    · rw [ite_eq_left ⟨hj, hle⟩, ite_eq_left ⟨hj', hle⟩]
    · rw [ite_eq_right fun h => hle h.2, ite_eq_right fun h => hle h.2]
  · rw [ite_eq_right fun h => hj h.1, ite_eq_right fun h => hj ((h2 j).2 h.1)]

theorem outer_meas (hr : 0 < p.r) (M : Mz K p z i) (hs : ∀ᵐ g ∂wpField p.r, g ∈ act K p z i → N46_2Fin.Site (dom K p z i g)) :
    AEMeasurable (fun g : WPField p.r => outer g (out (dom K p z i g))) ((sight K p z).law i) := by
  refine ⟨_, (meas_outer (r := p.r)).comp (M.mU.prodMk (N21_2.measurable_rep hr)), law_of M ?_⟩
  filter_upwards [M.eq, hs] with g h2 h3 ha
  have a3 := (h2 ha).2.2.1
  have h4 := h3 ha
  rw [a3] at h4
  show outer g (out (dom K p z i g)) = (⟨out (M.U g), restrictField (out (M.U g)) (pinnedOf p.r (M.U g, g.rep))⟩ : Patch)
  rw [a3]
  unfold outer
  congr 1
  have h5 := pinned_eq hr h4 g
  show restrictField _ (pinned (M.U g) g) = restrictField _ (pinnedAt p.r (pinIx (out (M.U g))) g.rep)
  rw [← h5]

/-- **The record is measurable.** -/
theorem rcd_meas (hr : 0 < p.r) (hg : ∀ᵐ g ∂wpField p.r, Geo K p z g) (Mb : Mbl K p) (M : ∀ i, Mz K p z i)
    (hs : ∀ᵐ g ∂wpField p.r, ∀ i, g ∈ act K p z i → N46_2Fin.Site (dom K p z i g)) (i : ℕ) :
    AEMeasurable (rcd K p z i) ((sight K p z).law i) := by
  have h1 : AEMeasurable (tm K p z i) ((sight K p z).law i) := ⟨(M i).T, (M i).mT, law_of (M i) ((M i).eq.mono fun g h ha => (h ha).1)⟩
  have hs' := hs.mono fun g h => h i
  exact h1.prodMk ((path_meas hr hg Mb (M i) hs').prodMk ((kept_meas M i).prodMk (outer_meas hr (M i) hs')))

/-- A window as a patch. -/
def wpt (U : Window) : Patch := ⟨U, 0⟩

theorem meas_wpt : Measurable wpt := by
  refine measurable_patch_iff.2 ⟨measurable_id, fun φ => ?_⟩
  have e : (fun U : Window => (wpt U).read φ) = fun _ => 0 := funext fun U => by
    show (if tsupport φ ⊆ points U then (0 : Fld U) (asTest U φ) else 0) = 0
    split_ifs <;> rfl
  rw [e]; exact measurable_const

/-- **The domain is read from the record.** -/
theorem dom_rec (hr : 0 < p.r) (hP : IsProbabilityMeasure (wpField p.r)) (hg : ∀ᵐ g ∂wpField p.r, Geo K p z g) (M : Mz K p z i)
    (hR : AEMeasurable (rcd K p z i) ((sight K p z).law i)) : Recovers ((sight K p z).law i) (rcd K p z i) (dom K p z i) := by
  have hF : IsFiniteMeasure ((sight K p z).law i) := by unfold Sight.law; infer_instance
  have hU : AEMeasurable (dom K p z i) ((sight K p z).law i) := ⟨M.U, M.mU, law_of M (M.eq.mono fun g h ha => (h ha).2.2.1)⟩
  have hD : ∀ᵐ g ∂(sight K p z).law i, g ∈ {g | Geo K p z g} := ae_restrict_of_ae hg
  refine Recovers.trans (rec_map hR meas_cod) (N32_3Fin.recovers_inj (measurable_pcode.comp meas_wpt) (measurable_patch_dom.comp measurable_pdec)
    (fun U => by show (pdec (pcode (wpt U))).dom = U; rw [pdec_pcode]; rfl) (std_wp hr _) (meas_cod.comp_aemeasurable hR) hU hD ?_)
  intro g h g' h' e
  obtain ⟨e1, e2, -⟩ := cod_eq e
  have W := tw_of (i := i) h h' e1 e2
  show (chn K p g).U (tm K p z i g) = (chn K p g').U (tm K p z i g')
  rw [W.time]; exact (W.U _ le_rfl).symm

/-- **The field in the domain of zero is not seen**, from 46.1. -/
theorem goodStep_of (H : Open46_1) : GoodStep := by
  intro K p z hK hp hz hg Mb
  have hG := hp.2.2.1
  have hr := N21_2.seed_r_pos hG
  have hq := sector_q_lt hp
  have M := fun i => Classical.choice (exists_mz (z := z) hG hq hg Mb i)
  have hs : ∀ᵐ g ∂wpField p.r, ∀ i, g ∈ act K p z i → N46_2Fin.Site (dom K p z i g) := by
    filter_upwards [seen_ae H hK hp hz hg] with g h i ha
    obtain ⟨m, hm⟩ := (h i).1 ha
    exact ((h i).2 m hm).site
  exact ⟨fun i => act_null (M i), fun i => dom_rec hr (isProb_wp hG) hg (M i) (rcd_meas hr hg Mb M hs i),
    fun i => law_of (M i) (hs.mono fun g h => h i), inv_ae H hK hp hz hg⟩

end IGBlueprint.Lib.N46_3Fin

