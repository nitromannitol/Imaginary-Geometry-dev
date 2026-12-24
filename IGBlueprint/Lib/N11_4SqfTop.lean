import IGBlueprint.Lib.N11_4SqfLaw
import IGBlueprint.Lib.N11_4SqfDsc
import IGBlueprint.Lib.N11_4SqeTop
import IGBlueprint.Lib.N11_4SqdFam

/-! # Node 11.4, the middle of a walk, `RecStep`: the assembly

`recAt`: for one copy, from `EdgeAt`, `OnceAt` and `CodeAt`. `recStep_of`: **`RecStep` from `EdgeStep`, `OnceStep` and `CodeStep`.** -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Rdm2 (Fam)
open IGBlueprint.Lib.N11_4Sqe (cvs SQ Qc Wq Kq meas_sq anti_qc arr_qc fam_cmp valid_of atArcs_valid arc_law_cmp lawIn_eq stroke_mem all atArcs)
open IGBlueprint.Lib.N11_4Gate (inner_closed)
open IGBlueprint.Lib.N11_4Rdd2 (Ana)
open IGBlueprint.Lib.N11_4Sdj (Place place_of Short shortStep)
open Strand (Based)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {N : ℕ} {B δ H Dm : ℝ}

/-- What the reference sees is a Borel function of the parameter of a Borel family. -/
theorem meas_rf (T : N11_4Sch.Site Φ Dm) {Z : Type} [MeasurableSpace Z] {V : Set Z} {s : Z → Pt} (hs : BorelPt V s) (hq : ∀ q ∈ V, Rdy Φ N₀ B₀ (s q)) :
    ∃ ρ : Z → Ref × Curve, Measurable ρ ∧ ∀ q ∈ V, ρ q = (s q).rf Φ := by
  obtain ⟨c, mc, ec⟩ := hs.curves
  have m1 := N11_4.measurable_read₁ (Φ.C.mCut Φ.L Φ.D false) fun e => N11_4Sdp.mCut_closed T.geo.val e
  have m2 := N11_4Sdj.meas_seen T.geo.val
  refine ⟨fun q => ((((read₁ (Φ.C.mCut Φ.L Φ.D false) (c q).1.1).1, (Φ.seen (c q).1.2).1), (c q).2.1.1), (c q).2.2),
    (((m1.comp mc.fst.fst).fst.prodMk (m2.comp mc.fst.snd).fst).prodMk mc.snd.fst.fst).prodMk mc.snd.snd, fun q h => ?_⟩
  have e := congrArg Prod.fst (N11_4Sdp.read_mid (Φ := Φ) (hq q h).1.around.mid.1.2.1)
  show ((((read₁ (Φ.C.mCut Φ.L Φ.D false) (c q).1.1).1, (Φ.seen (c q).1.2).1), (c q).2.1.1), (c q).2.2) = _
  rw [← ec q h]
  show ((((read₁ (Φ.C.mCut Φ.L Φ.D false) (s q).x).1, (Φ.seen (s q).y).1), (s q).u.1), (s q).m) = _
  rw [e]
  rfl

/-- **The laws of the strokes of a Borel family of states are a kernel.** -/
theorem lawIn_ker (T : N11_4Sch.Site Φ Dm) (hB : 0 < B) (hδ : 0 < δ) {g : Fin 3 → Key × Key → ℂ → Sph} {E : Fin 3 → Pt → Comparison 1}
    (hg : Gates Φ N₀ B₀ δ H g) (c : N11_4Scw.Chain Φ N₀ B₀ N B δ g E) {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] {V : Set Z} {s : Z → Pt} (aV : Ana V)
    (hs : BorelPt V s) (hr : ∀ q ∈ V, Rdy Φ N₀ B₀ (s q) ∧ (s q).μ ≠ .idle) :
    ∃ M : Kernel Z Curve, IsFiniteKernel M ∧ ∀ q ∈ V, M q = lawIn Φ (E 2 (s q)).alt.d (s q) := by
  have hF : Fam V fun q => E 2 (s q) := N11_4Scw.Chain.fam N11_4Sqd.famStep hδ hg c aV hs (fun q h => (hr q h).1) 2 fun _ _ => act_two _
  obtain ⟨cu, mc, ec⟩ := hs.curves
  let W : Set (Z × Curve) := {x | (cu x.1, x.2) ∈ SQ Φ g}
  have mW : MeasurableSet W := ((mc.comp measurable_fst).prodMk measurable_snd) (meas_sq T hg.meas)
  have eW : ∀ q ∈ V, Wq W q = Qc Φ g (cvs (s q)) := fun q h => by
    show Qc Φ g (cu q) = _
    rw [← ec q h]; rfl
  have val := fun q (h : q ∈ V) => c.valid _ (hr q h).1 2 (act_two _)
  have arr := fun q (h : q ∈ V) => arr_qc T hg c (hr q h).1 (act_two (s q))
  obtain ⟨⟨Lw, h1, h2⟩, ph, _, h3, -, h5⟩ := fam_cmp T.hk hδ aV hF val mW (fun q => anti_qc (cu q)) (fun q h => by rw [eW q h]; exact arr q h)
  have := h1 true
  refine ⟨(Kernel.id ×ₖ Lw true).map ph, inferInstance, fun q h => ?_⟩
  have e1 := h2 q h true
  rw [eW q h] at e1
  have hh : ∀ᵐ e ∂(atArcs (E 2 (s q)) (Qc Φ g (cvs (s q)))).law Φ.k true, e.trace ⊆ closure half := by
    filter_upwards [ae_restrict_mem (atArcs_valid hδ (val q h) (arr q h)).2.1] with e he using inner_closed he.1
  show _ = lawIn Φ ((E 2 (s q)).A true).d (s q)
  rw [lawIn_eq (arr q h).meas (arr q h).anti (fun σ => stroke_mem T hg (hr q h).1 (hr q h).2) (all T hδ hB hg c (hr q h).1 (hr q h).2 2 (act_two _) true),
    ← arc_law_cmp T.hk hδ (val q h) (arr q h) true, Kernel.map_apply _ h3, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map h3 measurable_prodMk_left, ← e1]
  exact Measure.map_congr (hh.mono fun e he => (h5 q h).1 e he)

theorem recAt (T : N11_4Sch.Site Φ Dm) (hB : 0 < B) (hδ : 0 < δ) (he : EdgeAt Φ N₀ B₀ N B δ H) (ho : OnceAt Φ N₀ B₀ N B δ H) (hc : CodeAt Φ N₀ B₀ N B δ H) : RecAt Φ N₀ B₀ N B δ H := by
  intro g E hg c
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : Nonempty Curve := ⟨Curve.ofFun fun _ => pt 0⟩
  obtain ⟨Z, i1, i2, V, s, aV, hs, hr, hall⟩ := hc
  have hr' : ∀ q ∈ V, Rdy Φ N₀ B₀ (s q) := fun q h => (hr q h).1
  obtain ⟨M, fM, hM⟩ := lawIn_ker T hB hδ hg c aV hs hr
  obtain ⟨ρ, mρ, eρ⟩ := meas_rf T hs hr'
  obtain ⟨R, fR, hR⟩ := exists_ref aV mρ M fun q h q' h' e => by
    rw [hM q h, hM q' h']
    exact lawIn_same T hδ hg c he ho (hr q h).1 (hr q h).2 (hr q' h').1 (hr q' h').2 (by rw [← eρ q h, ← eρ q' h', e])
  refine ⟨R, fR, fun z hz hi => ?_⟩
  obtain ⟨q, h, e⟩ := hall z hz hi
  rw [← e, ← eρ q h, hR q h, hM q h]
  exact lawIn_same T hδ hg c he ho hz hi (hr q h).1 (hr q h).2 e.symm

/-- **`RecStep`** from its three parts. -/
theorem recStep_of {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (h₁ : EdgeStep N11_4Gek.AdmUsedK i k p)
    (h₂ : OnceStep N11_4Gek.AdmUsedK i k p) (h₃ : CodeStep N11_4Gek.AdmUsedK i k p) : RecStep N11_4Gek.AdmUsedK i k p := by
  filter_upwards [h₁, h₂, h₃] with L u₁ u₂ u₃ A hA J₀ J₁ B₀ B₁ s N₀ b₀ N B δ H hB hδ
  obtain ⟨E₁, v₁⟩ := u₁ A hA J₀ J₁ B₀ B₁ s N₀ b₀ N B δ H hB hδ
  obtain ⟨E₂, v₂⟩ := u₂ A hA J₀ J₁ B₀ B₁ s N₀ b₀ N B δ H hB hδ
  obtain ⟨E₃, v₃⟩ := u₃ A hA J₀ J₁ B₀ B₁ s N₀ b₀ N B δ H hB hδ
  have hv : ∀ e, (A e).valid p e L := hA.1.1.redraw.1
  have sh : ∀ {e : End} {J : Junction}, Based p L A e J → ∃ M, e.wallValue (p.wall s) ≠ 0 → Short J s M := fun {e J} B => by
    by_cases h : e.wallValue (p.wall s) = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨M, hM⟩ := shortStep J B.ok s (by rw [B.at_, B.prof]; exact h)
      exact ⟨M, fun _ => hM⟩
  obtain ⟨M₀, m₀⟩ := sh B₀
  obtain ⟨M₁, m₁⟩ := sh B₁
  refine ⟨max (80 * L + |M₀| + |M₁|) (max E₁ (max E₂ E₃)), fun C D D₀ D₁ => ?_⟩
  intro Φ ok
  have ok0 := ok_le (le_max_left _ _) ok
  have P : Place Φ := place_of (Φ := Φ) hv B₀ B₁ m₀ m₁ le_rfl ok0
  have L0 : 0 < L := P.geo.pos
  have big : 40 * L < D := by
    have h2 : 80 * L + |M₀| + |M₁| ≤ D := ok0.deep
    linarith [abs_nonneg M₀, abs_nonneg M₁]
  exact recAt (Dm := 80 * L + |M₀| + |M₁|) ⟨hk, hp, h1, P.geo, big, B₀, B₁, ok0⟩ hB hδ
    (v₁ C D D₀ D₁ (ok_le ((le_max_left _ _).trans (le_max_right _ _)) ok))
    (v₂ C D D₀ D₁ (ok_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) ok))
    (v₃ C D D₀ D₁ (ok_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) ok))

end IGBlueprint.Lib.N11_4Sqf
