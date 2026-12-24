import IGBlueprint.Lib.N11_4SdpCmp
import IGBlueprint.Lib.N9_4FinBuf
import IGBlueprint.Lib.N7_3Fin

/-!
# Node 11.4, the departure of a walk at a boxed end: one environment

`box_of`: the box of the strand. `up_half`: a pass stays in the closed half-plane. `pass_front`: the fronts of the walk are those of its
first chord. `live_ok`: if there is a front at all, the chord is one of `DepChord.OK`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Strokes IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.Lib.N11_4ProtectedStroke (meas_zoom cont_zoom good_zoom)
open IGBlueprint.R11w

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {n : ℕ} {B : ℝ} {μ : Measure Curve} {w : Wall} {φ : SphereMap} {V : Region} {Dm : ℝ}

section
attribute [-instance] IGBlueprint.curveTopology

/-- A pass stays in the closed half-plane. -/
theorem up_half {k : ℝ} (hk : ordinary k) (t : Side) {w : Wall} (hw : w.valid) : ∀ᵐ c ∂upLaw k t w, c.trace ⊆ closure half := by
  have hcl := (N17_2Chart.isClosed_traceIn (K := closure half) isClosed_closure).measurableSet
  unfold upLaw
  exact (ae_map_iff measurable_fst.aemeasurable hcl).2 ((N9_4Fin.dwl_sub (N8_1Fin.base_of N7_3Fin.n7_3_of hk hw)).mono fun _ h => h.1)

end

/-- The standing facts at a boxed end. -/
structure AtBox (Φ : Strand A) (Dm : ℝ) : Prop where
  ord : ordinary Φ.k
  based : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀
  ok : Φ.OK Dm
  geo : Geo Φ
  boxed : N11_4Sde.Boxed Φ.i Φ.a Φ.u

theorem AtBox.active (S : AtBox Φ Dm) : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by
  rw [S.based.at_, S.based.prof]; exact (act_box S.boxed).2

theorem AtBox.boxv (S : AtBox Φ Dm) : ∃ N H, N11_4R.boxValid Φ.F₀.F N H :=
  ⟨_, _, (S.based.ok.models.edgeBox Φ.J₀.h Φ.s S.active).valid⟩

theorem box_of (S : AtBox Φ Dm) : BoxOf Φ Φ.F₀.F := by
  have b := S.based.ok.models.edgeBox Φ.J₀.h Φ.s S.active
  have e1 : lbl Φ Φ.a = Φ.J₀.A.edge Φ.J₀.h Φ.s := S.ok.tied₀.edges Φ.s
  have e2 : Φ.F₀.F.box = (lbl Φ Φ.a).B := by rw [e1]; exact b.box
  obtain ⟨v1, v2⟩ := V_act (act_box S.boxed).1
  obtain ⟨N, H, hv⟩ := S.boxv
  refine ⟨hv.1, fun q => ?_, fun q => ?_⟩
  · rw [v1, e2]
    unfold ArcLabel.gate
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [zm_dil]; exact hr
    · intro hq
      exact ⟨_, hq, zm_inj _ _ (zm_dil _ _ _)⟩
  · rw [v2, e2]; exact mem_gateW

/-- The first chord in the coordinates of the box. -/
theorem chd_zoomed (S : AtBox Φ Dm) : (chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s) = zoomData Φ.a (Φ.h Φ.a) (datD Φ w φ) := by
  unfold DepChord.zoomed
  rw [height_eq S.ok w φ, S.based.at_]; rfl

theorem lane_maps (K : Lane Φ.a Φ.s (eta Φ.i Φ.s y) x (chartSide Φ.i Φ.s) φ V) : MapsTo φ (closure half) (closure half) := fun p hp => by
  have h1 := K.chart.2.image_closure (mem_image_of_mem φ hp)
  rw [region_dat K] at h1
  exact closure_mono K.sub h1

/-- Near a boxed end the wall of the pass is constant and without marks. -/
theorem val_near (S : AtBox Φ Dm) (K : Carry Φ n B μ x y w φ V) :
    (∀ r : ℝ, 0 < r → φ (realPt ((chartSide Φ.i Φ.s).sign * r)) ∈ Φ.a.near (Φ.h Φ.a - 20 * Φ.L) → w.val r = wv Φ.i Φ.a Φ.u) := by
  have L0 := S.geo.pos
  exact (K.val _ (clear_mono S.ok.clear (by linarith [deep_le S.geo Φ.a])) fun _ => eta_flat S.boxed K.test (by linarith)).1

/-- **The fronts of the walk are those of its first chord.** -/
theorem pass_front (hFr : FrontStep) (S : AtBox Φ Dm) (K : Carry Φ n B μ x y w φ V) :
    ((μ.map (zoomEnd Φ.a (Φ.h Φ.a))).restrict Φ.F₀.F.startEvent).map Φ.F₀.F.box.toW =
      frontLaw Φ.F₀.F Φ.k ((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)) := by
  have L0 := S.geo.pos
  set δ : SphereMap := dilation (Real.exp (-(Φ.a.sign * Φ.h Φ.a))) with hδ
  have cδ : Continuous δ := cont_zoom _ _
  have mφ := lane_maps K.lane
  have mδ : MapsTo δ (closure half) (closure half) := N7_4.mapsTo_dilation (Real.exp_pos _)
  have hK : IsCompact (closure half) := N11_1FinFin.half_compact
  obtain ⟨N, H, hv⟩ := S.boxv
  have hvF := N11_3Rmu.valid_of_boxValid hv
  have e1 : μ.map (zoomEnd Φ.a (Φ.h Φ.a)) = (upLaw Φ.k (chartSide Φ.i Φ.s) w).map fun c => c.map (δ ∘ φ) := by
    rw [K.law, AEMeasurable.map_map_of_aemeasurable (meas_zoom _ _).aemeasurable K.aem]
    refine Measure.map_congr ((up_half S.ord _ K.valid).mono fun c hc => ?_)
    exact N17_2Chart.map_map hK hK hc K.lane.chart.2 mφ cδ.continuousOn
  have near0 : ∀ p, δ p ∈ Φ.J₀.e.near (-(4 * Φ.J₀.L)) → p ∈ Φ.a.near (Φ.h Φ.a - 20 * Φ.L) := fun p hp => by
    rw [S.based.at_, S.based.len] at hp
    have := (zoom_mem_near Φ.a (Φ.h Φ.a) (-(4 * Φ.L)) p).1 hp
    exact near_mono (by linarith) this
  rw [e1, chd_zoomed S]
  refine hFr Φ.k S.ord _ w K.valid (K.start ▸ wv_pos S.boxed) (δ ∘ φ) (cδ.comp_continuousOn K.lane.chart.2) (mδ.comp mφ) _ N H hvF
    (Φ.J₀.e.near (-(4 * Φ.J₀.L))) (fun c hc hf => N11_4F.front_window Φ.J₀ S.based.ok (.walk Φ.s) S.active c (Or.inl hf) hc) ?_ ?_
  · intro h
    have h1 : δ (φ pole) ∈ Φ.J₀.e.near (-(4 * Φ.J₀.L)) := h
    rw [K.lane.goal, hδ, (dil_turn Φ.a _).2, S.based.at_, S.based.len] at h1
    have h2 : Φ.a.turn pole = N12_2Fin.tip (oth Φ.a) := by
      cases Φ.a
      · rfl
      · show exchange pole = pt 0
        rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
    rw [h2] at h1
    exact disjoint_left.1 (N11_4Sdc.near_apart Φ.a (-(4 * Φ.L))) h1 (N12_2Fin.tip_near _ _)
  · intro r hr h0 h
    have := val_near S K r hr (near0 _ h)
    linarith [wv_pos S.boxed]

theorem zoomed_good (S : AtBox Φ Dm) (K : Carry Φ n B μ x y w φ V) : ((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)).good := by
  rw [chd_zoomed S]; exact good_zoom (dat_good S.ord S.boxed K) _ _

/-- **If the walk has a front at all, its first chord is one of `DepChord.OK`.** -/
theorem live_ok (S : AtBox Φ Dm) (hx : x ∈ Φ.mids false) (K : Carry Φ n B μ x y w φ V)
    (h : frontLaw Φ.F₀.F Φ.k ((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)) ≠ 0) :
    (chdD Φ x y w φ).OK Φ.J₀ (.walk Φ.s) (rdg Φ.k Φ.i Φ.s Φ.u) (n + 1) (2 + |B| + |avoid Φ.k|) := by
  obtain ⟨N, H, hv⟩ := S.boxv
  refine chd_ok S.based S.ok S.ord S.geo S.boxed hx K (Crl.meets_of_front S.ord (zoomed_good S K) (S.based.ok.models.edgeInner _ _ S.active) hv
    fun h0 => h ?_)
  have h1 : ((chdD Φ x y w φ).zoomed Φ.J₀ (.walk Φ.s)).law Φ.k Φ.F₀.F.startEvent = 0 := h0
  unfold frontLaw
  rw [Measure.restrict_eq_zero.2 h1, Measure.map_zero]

end IGBlueprint.Lib.N11_4Sdp
