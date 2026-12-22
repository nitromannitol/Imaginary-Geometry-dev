import IGBlueprint.Lib.N27_1CapChainIdx

/-! Node 27.1 (board draft, igc-c2): **map-back codes jointly measurable in the stop datum.**

`N4_6ChartCode.exists_continuous_code` selects over any measurable parameter space, so the
map-back code of `MapBack.exists_mapBack_code` can be chosen jointly measurable in (parameter,
prefix) for a parametrized opening whose maps `θ ↦ (o θ).f w` are measurable
(`exists_mapBack_code_param`, `exists_capBox_code_param`). For the cover openings
(`CapOpening.measurable_f`) this gives `ae_cap_chain_joint`: the cover cap chain with codes
`Fi (ι x) (x, ·)`, each `Fi i` measurable in (stop datum, prefix). This closes item 1 of the
DESIGN 17:5xZ remaining list (joint measurability of the step code in the stop datum). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

namespace CodeJoint

open CapChainBare

/-- **The map-back code, jointly measurable in a parameter of the opening.** -/
theorem exists_mapBack_code_param {Θ : Type} [MeasurableSpace Θ] (o : Θ → Opening)
    (hz : ∀ θ, 0 < (o θ).z.im) (hof : ∀ w, Measurable fun θ => (o θ).f w) {K : Set Sph}
    (hK : IsCompact K) (a : K) (hKH : ∀ x ∈ K, ∃ w : ℂ, x = pt w ∧ 0 ≤ w.im) :
    ∃ F : Θ × Curve → C(K, Sph), Measurable F ∧
      ∀ (θ : Θ) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ x : K, F (θ, c) x = e.inv s (pt ((o θ).f (value (x : Sph)))) := by
  obtain ⟨G, hG, hGe⟩ := exists_prefix_chart_read
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  haveI : Nonempty K := ⟨a⟩
  have hFr : ∀ x : K, Measurable fun q : Θ × Curve => G (q.2, (o q.1).f (value (x : Sph))) :=
    fun x => hG.comp (measurable_snd.prodMk ((hof _).comp measurable_fst))
  obtain ⟨F, hF, hFe⟩ := N4_6ChartCode.exists_continuous_code (X := K) (Y := Sph)
    (F := fun (q : Θ × Curve) (x : K) => G (q.2, (o q.1).f (value (x : Sph)))) hFr
  refine ⟨F, hF, fun θ e hg s c hc h0 x => ?_⟩
  obtain ⟨hcont, hmem⟩ := MapBack.continuousOn_fvalue (o θ) (hz θ) hKH
  have heq : ∀ y : K, G (c, (o θ).f (value (y : Sph))) =
      e.inv s (pt ((o θ).f (value (y : Sph)))) :=
    fun y => hGe e hg s c hc h0 _ (hmem y y.2)
  have hext : ContinuousOn (e.inv s) (closure disc) := (N74_1Ray.atTip_of_generated hg s).1.1.2
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hsub : pt '' closure D ⊆ closure (pt '' D) := image_closure_subset_closure_image hpt
  have hmaps : MapsTo (fun x : Sph => pt ((o θ).f (value x))) K (closure disc) := fun y hy => by
    have h1 : pt ((o θ).f (value y)) ∈ pt '' closure D := mem_image_of_mem pt (hmem y hy)
    exact hsub h1
  have hc1 : Continuous fun y : K => e.inv s (pt ((o θ).f (value (y : Sph)))) :=
    (hext.comp hcont hmaps).restrict
  have hc2 : Continuous fun y : K => G (c, (o θ).f (value (y : Sph))) := by
    have e2 : (fun y : K => G (c, (o θ).f (value (y : Sph)))) =
        fun y : K => e.inv s (pt ((o θ).f (value (y : Sph)))) := funext heq
    rw [e2]
    exact hc1
  have h3 := hFe (θ, c) hc2 x
  rw [h3]
  exact heq x

/-- The jointly measurable map-back code on the closed half box of radius `R`. -/
theorem exists_capBox_code_param {Θ : Type} [MeasurableSpace Θ] (o : Θ → Opening)
    (hz : ∀ θ, 0 < (o θ).z.im) (hof : ∀ w, Measurable fun θ => (o θ).f w) {R : ℝ} (hR0 : 0 ≤ R) :
    ∃ F : Θ × Curve → C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}, Sph), Measurable F ∧
      ∀ (θ : Θ) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ x : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R},
          F (θ, c) x = e.inv s (pt ((o θ).f (value (x : Sph)))) := by
  have hK : IsCompact (pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R}) :=
    (CapChain.isCompact_halfBox R).image OnePoint.continuous_coe
  have h0K : pt 0 ∈ pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ R} :=
    ⟨0, ⟨by simp, by simpa using hR0⟩, rfl⟩
  refine exists_mapBack_code_param o hz hof hK ⟨pt 0, h0K⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, rfl, hw.1⟩

/-- **The cover cap chain for a given bare opening graph `Gb`** (any `Gb` with
`atOpening N k .bare Gb`), so that the same graph can serve the chordal side. -/
theorem ae_cap_chain_joint_of (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {N : Nest} (hN : N.valid) {cv : CapSelect.Cover} (hc : cv.Valid N V U)
    (hG : ∀ i, cv.G i ⊆ CoverWords.wordSet (cv.T i) ∩ farSet N (cv.T i))
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (hGc : FieldRead.PrefixChartRead Gc)
    {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι)
    (hsel : ∀ x ∈ cv.event Gc p.ρ, x ∈ cv.sel Gc p.ρ (ι x))
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V)
    {Gb : Fld N.middle.inside → Curve} (hGb : atOpening N k .bare Gb) :
    ∃ Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
        C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph),
      (∀ i, Measurable (Fi i)) ∧
      (∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
          Fi i (θ, c) w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T i) θ).f (value (w : Sph))))) ∧
      ∀ (n : ℕ) (c0 : Curve × Fld N.middle.inside), ∀ᵐ y ∂exitJoint p m V U,
        stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
          (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y ∈ cv.event Gc p.ρ →
        CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) (n + 1) =
          capStepDecoder (U := U)
            (CapRead.capChart Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
            (CapRead.capTerm Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)) N p)
            Gb
            (fun c => Fi (ι (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y, c))
            (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) n) := by
  have h41 := launch41_of hk
  have hex : ∀ i : ℕ, ∃ F : (ℝ × PlaneRay) × Curve →
      C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph), Measurable F ∧
      ∀ (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
          F (θ, c) w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T i) θ).f (value (w : Sph)))) :=
    fun i => exists_capBox_code_param (fun θ => CapOpening.opening p.ρ (cv.T i) θ)
      (fun _ => CapSelect.z_pos_of_small (hc.small i))
      (fun w => by
        have h := CapOpening.measurable_f (ρ := p.ρ) (T := cv.T) (ι := fun _ => i)
          measurable_const w
        exact h)
      (by linarith [(hc.small i).1])
  choose Fi hFim hFie using hex
  refine ⟨Fi, hFim, hFie, fun n c0 => ?_⟩
  have hw := CoverWords.words_of_subset hp.2 hc fun i _ hx => (hG i hx).1
  refine CapChainCover.ae_cap_chain_cover h22 hk hIT hU hV hp hpk hrep hV0 hb hN hc hw hGcm hGc
    hι hsel (Dc := fun _ => Gb) (hGb.1.comp measurable_snd)
    (F := fun x c => Fi (ι x) (x, c)) ?_ (fun x _ => hFie (ι x) x) hσ0 h0 n c0
  intro x hx
  have hgx := hG (ι x) (hsel x hx).2
  obtain ⟨-, -, hrdy⟩ := CoverWords.words_of_mem hp.2 (hc.small (ι x)) hgx.1
  refine hDmod_bare hk h41 hN hrdy (OpeningWord.word_locations_outside fun j => ?_) hGb
  rw [location_opening (hc.small (ι x)) hgx.1.1 j]
  exact hgx.2

theorem ae_cap_chain_joint (h22 : H22) {k : ℝ} (hk : 0 < k) (hIT : InteriorTests k)
    {U V : Window} {m : ℂ → ℝ} (hU : properData U m) (hV : exitWindow V U) {p : Seed}
    (hp : p.good) (hpk : p.q = k) (hrep : ExitPassive.CandidateRep p m V U)
    (hV0 : 0 ∈ points V) (hb : Bornology.IsBounded (points V))
    {N : Nest} (hN : N.valid) {cv : CapSelect.Cover} (hc : cv.Valid N V U)
    (hG : ∀ i, cv.G i ⊆ CoverWords.wordSet (cv.T i) ∩ farSet N (cv.T i))
    {Gc : Curve × ℂ → Sph} (hGcm : Measurable Gc) (hGc : FieldRead.PrefixChartRead Gc)
    {ι : ℝ × PlaneRay → ℕ} (hι : Measurable ι)
    (hsel : ∀ x ∈ cv.event Gc p.ρ, x ∈ cv.sel Gc p.ρ (ι x))
    {σ0 : PlaneRay → ℝ} (hσ0 : RadStop.ChainStop ((exitJoint p m V U).map Prod.fst) σ0)
    (h0 : ∀ᵐ a ∂(exitJoint p m V U).map Prod.fst, σ0 a ≤ a.exitTime V) :
    ∃ Gb : Fld N.middle.inside → Curve, Measurable Gb ∧
    ∃ Fi : (i : ℕ) → (ℝ × PlaneRay) × Curve →
        C(pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R}, Sph),
      (∀ i, Measurable (Fi i)) ∧
      (∀ i (θ : ℝ × PlaneRay) (e : PlaneRay), e.generated → ∀ (s : ℝ) (c : Curve),
        c.trace = pt '' e.trace s → c.run 0 = pt 0 →
        ∀ w : pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ 3 * (cv.T i).R},
          Fi i (θ, c) w = e.inv s (pt ((CapOpening.opening p.ρ (cv.T i) θ).f (value (w : Sph))))) ∧
      ∀ (n : ℕ) (c0 : Curve × Fld N.middle.inside), ∀ᵐ y ∂exitJoint p m V U,
        stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
          (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y ∈ cv.event Gc p.ρ →
        CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
            (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) (n + 1) =
          capStepDecoder (U := U)
            (CapRead.capChart Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
            (CapRead.capTerm Gc (CapOpening.opening p.ρ (cv.T (ι (stopData (RadCap.capSeq σ0
              (cv.event Gc p.ρ) (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y)) N p)
            Gb
            (fun c => Fi (ι (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y))
              (stopData (RadCap.capSeq σ0 (cv.event Gc p.ρ)
                (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N n) y, c))
            (y.2, CapStepState.chainState y.1 (fun j => RadCap.capSeq σ0 (cv.event Gc p.ρ)
              (fun x => CapOpening.opening p.ρ (cv.T (ι x)) x) N j y.1) n) := by
  obtain ⟨Gb, hGb⟩ := N4_6.exists_atOpening hk (launch41_of hk) N4_6.ready_bare hN
  obtain ⟨Fi, h1, h2, h3⟩ := ae_cap_chain_joint_of h22 hk hIT hU hV hp hpk hrep hV0 hb hN hc hG
    hGcm hGc hι hsel hσ0 h0 hGb
  exact ⟨Gb, hGb.1, Fi, h1, h2, h3⟩

end CodeJoint

end IGBlueprint.Lib.N27_1
