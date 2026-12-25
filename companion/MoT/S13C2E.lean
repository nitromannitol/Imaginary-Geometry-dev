import MoT.S13C2B
import MoT.S13C2D
import MoT.S05M6

/-!
# 13.C2: the piece at a given point is a Borel function of the walls (Lusin and Souslin)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib.CurveBorel

namespace MoT.S13C2

attribute [local instance] sphMetric sph_secondCountable

local instance : BorelSpace Sph := ⟨rfl⟩

variable {S : Type} [MeasurableSpace S] {V : Window} {A : S → Side → Curve} {G : Set S}

/-- **The code of the piece at `z` is a Borel function of the walls**, on the Borel set `D` on which there is one. -/
theorem exists_sel [StandardBorelSpace S] (hA : ∀ s, Measurable fun c => A c s) (hG : MeasurableSet G)
    (hgood : ∀ c ∈ G, S13C0.GoodWalls (A c)) (z : ℂ) :
    ∃ (D : Set S) (σ : S → Code), MeasurableSet D ∧ Measurable σ ∧ (∀ c ∈ D, IsCode V (A c) z (σ c)) ∧
      ∀ c ∈ G, (∃ q, IsCode V (A c) z q) → c ∈ D := by
  have : Countable Side := countable_side
  have i1 : StandardBorelSpace C(closure half, Sph) := inferInstance
  have i2 : StandardBorelSpace C(unitInterval, ℝ) := inferInstance
  have i3 : StandardBorelSpace (Side → C(unitInterval, ℝ)) := StandardBorelSpace.pi_countable
  have i4 : StandardBorelSpace Code := StandardBorelSpace.prod
  have : Nonempty Code := ⟨(0, 0, ContinuousMap.const _ pole, fun _ => 0)⟩
  have hR : MeasurableSet ({p : S × Code | p.1 ∈ G} ∩ {p | IsCode V (A p.1) z p.2}) :=
    (measurable_fst hG).inter (meas_isCode hA z)
  obtain ⟨σ, hσ, h⟩ := QuantumZipper.Thm14Determination.exists_measurable_of_partialGraph hR
    fun c q q' h h' => code_unique (hgood c h.1) h.2 h'.2
  refine ⟨{c | (c, σ c) ∈ {p : S × Code | p.1 ∈ G} ∩ {p | IsCode V (A p.1) z p.2}}, σ,
    (measurable_id.prodMk hσ) hR, hσ, fun c hc => hc.2, fun c hc ⟨q, hq⟩ => ?_⟩
  have e : σ c = q := h (c, q) ⟨hc, hq⟩
  exact ⟨hc, e.symm ▸ hq⟩

/-- **The field in the chart of the piece is a Borel function of the field and the walls.** -/
theorem exists_field (γ : ℝ) {D : Set S} {σ : S → Code} {z : ℂ} (hD : MeasurableSet D) (hσ : Measurable σ)
    (h : ∀ c ∈ D, IsCode V (A c) z (σ c)) :
    ∃ Φ : Fld V × S → HField, Measurable Φ ∧ ∀ g, ∀ c ∈ D, Φ (g, c) = chg γ hWin (localCoord (σ c).map) g := by
  have h1 : Measurable fun q : Fld V × D => chg γ hWin (localCoord (σ q.2).map) q.1 := by
    refine S05M6.measurable_chg_family (F := fun c : D => localCoord (σ c).map) γ (fun c => ?_) fun v hv => ?_
    · have hc := (h c c.2).conf
      exact ⟨hc.1, hc.2.injOn, fun v hv => (S05M2.cpt_sub _ _ (hc.2.mapsTo hv)).1⟩
    · have e : (fun c : D => localCoord (σ c).map v) = fun c : D => value ((σ c).2.2.1 ⟨pt v, pt_mem_cl hv⟩) :=
        funext fun c => congrArg value ((σ c).map_eq (pt_mem_cl hv))
      rw [e]
      exact Lib.N34_4.OfChordMeas.measurable_value.comp ((continuous_eval_const _).measurable.comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (hσ.comp measurable_subtype_coe)))))
  have emb : MeasurableEmbedding (Prod.map id Subtype.val : Fld V × D → Fld V × S) :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hD)
  obtain ⟨Φ, hΦ, e⟩ := emb.exists_measurable_extend h1 fun _ => ⟨0⟩
  exact ⟨Φ, hΦ, fun g c hc => congrFun e (g, ⟨c, hc⟩)⟩

end MoT.S13C2
