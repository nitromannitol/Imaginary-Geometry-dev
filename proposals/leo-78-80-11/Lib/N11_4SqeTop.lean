import IGBlueprint.Lib.N11_4SqeOff
import IGBlueprint.Lib.N11_4ShkStg
import IGBlueprint.Lib.N11_4SdyFin
import IGBlueprint.Lib.N11_4SdjRoot
import IGBlueprint.Lib.N11_4SdjFin
import IGBlueprint.Lib.N11_1RepReadRec
import IGBlueprint.Lib.N4_6PrefixGeom

/-! # Node 11.4, `LawStep`: the strokes are records of the comparisons

`lawIn_eq`: a chord for which almost every beginning in `Qc` is a stroke has the law of the strokes `arcL`. `own`: the chord of a state is such a chord.
`pass`: the property goes through a comparison, since both laws have the same null sets. `all`: so all chords of the chain have it.
**`lawStep`**: `LawStep AdmUsedK i k p`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sqe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Shk (Cnd Cvs Path ae_path stroke_iff)
open IGBlueprint.Lib.N11_4Sdj (Place place_of Short shortStep)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {Dm : ℝ} {z : Pt} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H : ℝ} {g : Fin 3 → Key × Key → ℂ → Sph}
  {E : Fin 3 → Pt → Comparison 1}

theorem fin_law {k : ℝ} (hk : ordinary k) {d : ChordData} (hd : d.good) : IsFiniteMeasure (d.law k) := by
  have : IsProbabilityMeasure (chordal k d.w) := StageLaw.isProbabilityMeasure_chordal hk.1 hd.1.1
  show IsFiniteMeasure ((chordal k d.w).map fun c : Curve => c.map d.f)
  infer_instance

/-- A stroke is one of the arcs. -/
theorem stroke_mem (T : N11_4Sch.Site Φ Dm) (hg : Gates Φ N₀ B₀ δ H g) (hz : Rdy Φ N₀ B₀ z) (hi : z.μ ≠ .idle) {σ : Curve} (hs : Stroke Φ z σ) :
    σ ∈ Qc Φ g (cvs z) := by
  refine (mem_qc hg hz σ).2 ⟨?_, fun j hj => (hg.fit z hz j hj).off σ (Or.inl hs)⟩
  obtain ⟨a, t, hf, h0, h1, e⟩ := hs.stage
  have hcf : ContinuousOn z.d.f (closure half) := hz.1.good.2.1.2
  have hcl : a.path.trace ⊆ closure half := N4_1.trace_path_subset hf.reg.gen
  have hp : ((a.segment t).map z.d.f).Prefix (a.path.map z.d.f) :=
    N11_1Rep.prefix_map (N4_6PrefixGeom.segment_prefix_path_alive hf.reg.gen (N10_6Fin.Lpos (N11_4Shk.gst hf).1 hf.reg.pos) t) (hcf.mono hcl)
  obtain ⟨s, hs', e1⟩ := hp
  have hP : Path z.d (a.path.map z.d.f) := ⟨a, hf, rfl⟩
  have := (stroke_iff T hz.1 hi hP hs').1 (by rw [e1, e]; exact hs)
  rwa [e1, e] at this

/-- Almost every beginning in `Q` of the chord `d` is a stroke of `z`. -/
def Own (Φ : Strand A) (z : Pt) (Q : Set Curve) (d : ChordData) : Prop :=
  ∀ᵐ c ∂(d.law Φ.k).restrict (stopOf Q).hits, Stroke Φ z ((stopOf Q).cut c)

theorem own (T : N11_4Sch.Site Φ Dm) (hg : Gates Φ N₀ B₀ δ H g) (hz : Rdy Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : Own Φ z (Qc Φ g (cvs z)) z.d := by
  have hv := stopOf_valid (measurable_prodMk_left (meas_sq T hg.meas)) (anti_qc (Φ := Φ) (g := g) (cvs z))
  filter_upwards [ae_restrict_mem hv.1, ae_restrict_of_ae (ae_path T.hk hz.1.good)] with c hc hP
  obtain ⟨h1, t, ht, h2⟩ := cut_spec hc
  rw [← h2] at h1 ⊢
  exact (stroke_iff T hz.1 hi hP ht).2 ((mem_qc hg hz _).1 h1).1

/-- **The law of the strokes for the chord `d`.** -/
theorem lawIn_eq {Q : Set Curve} (mQ : MeasurableSet Q) (hQ : Anti Q) (hs : ∀ σ, Stroke Φ z σ → σ ∈ Q) {d : ChordData} (h : Own Φ z Q d) :
    lawIn Φ d z = arcL Φ.k d Q := by
  have hv := stopOf_valid mQ hQ
  have h' := (ae_restrict_iff' hv.1).1 h
  have e : ({c | ∃ σ, Stroke Φ z σ ∧ σ.Prefix c} : Set Curve) =ᵐ[d.law Φ.k] (stopOf Q).hits := by
    filter_upwards [h'] with c hc
    refine propext ⟨fun ⟨σ, h1, h2⟩ => ⟨σ, hs σ h1, h2⟩, fun h1 => ⟨_, hc h1, (cut_spec h1).2⟩⟩
  unfold lawIn arcL
  rw [Measure.restrict_congr_set e]
  refine Measure.map_congr ?_
  filter_upwards [h, ae_restrict_mem hv.1] with c h1 h2
  have h3 : ∃ σ, Stroke Φ z σ ∧ σ.Prefix c := ⟨_, h1, (cut_spec h2).2⟩
  have h4 : pick Φ z c = h3.choose := dite_eq_left h3
  rw [h4]
  exact (cut_eq hQ (hs _ h3.choose_spec.1) h3.choose_spec.2).symm

/-- **The property goes through a comparison.** -/
theorem pass (hk : ordinary Φ.k) (hδ : 0 < δ) (hB : 0 < B) {Q : Set Curve} {C : Comparison 1} (hC : Comparison.validW C N B δ) (hQ : Arr C Q)
    {t t' : Bool} (h : Own Φ z Q (C.A t').d) : Own Φ z Q (C.A t).d := by
  have := N56_3Fin.borel_curve
  have hv := stopOf_valid hQ.meas hQ.anti
  have := fin_law hk (hC.2.2.2.1 t').1
  have h1 : ∀ᵐ σ ∂arcL Φ.k (C.A t').d Q, Stroke Φ z σ := by
    filter_upwards [N11_1Rep.rd_fib hv.2.1.aemeasurable h] with σ hσ
    obtain ⟨c, h2, rfl⟩ := hσ
    exact h2
  exact ae_of_ae_map hv.2.1.aemeasurable ((arcs_ac hk hδ hB hC hQ t t').ae_le h1)

/-- **All chords of the chain have it.** -/
theorem all (T : N11_4Sch.Site Φ Dm) (hδ : 0 < δ) (hB : 0 < B) (hg : Gates Φ N₀ B₀ δ H g) (c : N11_4Scw.Chain Φ N₀ B₀ N B δ g E) (hz : Rdy Φ N₀ B₀ z)
    (hi : z.μ ≠ .idle) (j : Fin 3) (hj : Act j z) (t : Bool) : Own Φ z (Qc Φ g (cvs z)) ((E j z).A t).d := by
  have st : ∀ j, Act j z → ∀ t t', Own Φ z (Qc Φ g (cvs z)) ((E j z).A t').d → Own Φ z (Qc Φ g (cvs z)) ((E j z).A t).d := fun j hj t t' h =>
    pass T.hk hδ hB (c.valid z hz j hj) (arr_qc T hg c hz hj) h
  have h0 := own T hg hz hi
  have hd := c.dom z hz
  have h1 : Own Φ z (Qc Φ g (cvs z)) (E 1 z).before.d := by
    by_cases hf : z.μ = .fresh
    · rw [ite_eq_left hf] at hd
      have h2 := st 0 (fun _ => hf) true false (show Own Φ z _ (E 0 z).before.d by rw [hd]; exact h0)
      rw [← c.next₀ z hz hf]; exact h2
    · rw [ite_eq_right hf] at hd
      rw [hd]; exact h0
  have h2 : Own Φ z (Qc Φ g (cvs z)) (E 2 z).before.d := by
    rw [← c.next₁ z hz]; exact st 1 (act_one z) true false h1
  fin_cases j
  · have hf : z.μ = .fresh := hj rfl
    rw [ite_eq_left hf] at hd
    exact st 0 hj t false (show Own Φ z _ (E 0 z).before.d by rw [hd]; exact h0)
  · exact st 1 hj t false h1
  · exact st 2 hj t false h2

/-- **The strokes are records of the comparisons**, for one copy. -/
theorem lawAt (T : N11_4Sch.Site Φ Dm) (hB : 0 < B) (hδ : 0 < δ) : LawAt Φ N₀ B₀ N B δ H := by
  intro g E hg c
  refine ⟨fun j z => stopOf (Kq (E j z).before (Qc Φ g (cvs z))), fun j z => Kq (E j z).before (Qc Φ g (cvs z)), fun z hz j hj => ?_,
    fun z hz hi j hj t => ?_, ?_⟩
  · have h := atArcs_valid hδ (c.valid z hz j hj) (arr_qc T hg c hz hj)
    exact ⟨h.1, h.2.1⟩
  · have hQ := arr_qc T hg c hz hj
    rw [lawIn_eq hQ.meas hQ.anti (fun σ => stroke_mem T hg hz hi) (all T hδ hB hg c hz hi j hj t)]
    exact arc_law_cmp T.hk hδ (c.valid z hz j hj) hQ t
  · intro Z _ _ V s hV hs hq j hj hF
    obtain ⟨cu, mc, ec⟩ := hs.curves
    let W : Set (Z × Curve) := {x | (cu x.1, x.2) ∈ SQ Φ g}
    have mW : MeasurableSet W := ((mc.comp measurable_fst).prodMk measurable_snd) (meas_sq T hg.meas)
    have eW : ∀ q ∈ V, Wq W q = Qc Φ g (cvs (s q)) := fun q h => by
      show Qc Φ g (cu q) = _
      rw [← ec q h]; rfl
    obtain ⟨⟨Lw, h1, h2⟩, ph, rd, h3, h4, h5⟩ := fam_cmp T.hk hδ hV hF (fun q h => c.valid _ (hq q h).1 j (hj q h)) mW (fun q => anti_qc (cu q))
      (fun q h => by rw [eW q h]; exact arr_qc T hg c (hq q h).1 (hj q h))
    refine ⟨⟨Lw, h1, fun q h t => ?_⟩, ph, rd, h3, h4, fun q h => ⟨(h5 q h).1, ?_⟩⟩
    · have := h2 q h t
      rwa [eW q h] at this
    · have := (h5 q h).2 false
      rwa [eW q h] at this

/-- **`LawStep`.** -/
theorem lawStep {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : LawStep N11_4Gek.AdmUsedK i k p := by
  refine Eventually.of_forall fun L A hA J₀ J₁ B₀ B₁ s N₀ b₀ N B δ H hB hδ => ?_
  have hv : ∀ e, (A e).valid p e L := hA.1.1.redraw.1
  have sh : ∀ {e : End} {J : Junction}, Based p L A e J → ∃ M, e.wallValue (p.wall s) ≠ 0 → Short J s M := fun {e J} B => by
    by_cases h : e.wallValue (p.wall s) = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨M, hM⟩ := shortStep J B.ok s (by rw [B.at_, B.prof]; exact h)
      exact ⟨M, fun _ => hM⟩
  obtain ⟨M₀, m₀⟩ := sh B₀
  obtain ⟨M₁, m₁⟩ := sh B₁
  refine ⟨80 * L + |M₀| + |M₁|, fun C D D₀ D₁ => ?_⟩
  intro Φ ok
  have P : Place Φ := place_of (Φ := Φ) hv B₀ B₁ m₀ m₁ le_rfl ok
  have L0 : 0 < L := P.geo.pos
  have big : 40 * L < D := by
    have := ok.deep
    have h2 : 80 * L + |M₀| + |M₁| ≤ D := this
    linarith [abs_nonneg M₀, abs_nonneg M₁]
  exact lawAt (Dm := 80 * L + |M₀| + |M₁|) ⟨hk, hp, h1, P.geo, big, B₀, B₁, ok⟩ hB hδ

end IGBlueprint.Lib.N11_4Sqe
