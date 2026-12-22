import IGBlueprint.Lib.N27_3GeoDefs
import IGBlueprint.Lib.N27_3ShoreNests
import IGBlueprint.Lib.N27_4GateReady
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N59_2MapSimple
import IGBlueprint.Lib.N5_2P

/-! The initial arcs of the incoming curve are the initial arcs of the second line
(node 27.3). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory

namespace IGBlueprint.Lib.N27_3

/-- Two injective parametrizations of one arc with the same start have the same initial arcs. -/
theorem initial_arc_eq {X : Type*} [TopologicalSpace X] [T2Space X] {a b : ℝ → X}
    (hac : ContinuousOn a (Icc 0 1)) (hai : InjOn a (Icc 0 1))
    (hbc : ContinuousOn b (Icc 0 1)) (hbi : InjOn b (Icc 0 1))
    (himg : b '' Icc 0 1 = a '' Icc 0 1) (h0 : a 0 = b 0) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h : b v = a u) :
    b '' Icc 0 v = a '' Icc 0 u := by
  set e : ℝ → ℝ := fun s => Function.invFunOn a (Icc 0 1) (b s) with he
  have hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, a r = b s := fun s hs => by
    have h1 : b s ∈ a '' Icc 0 1 := himg ▸ mem_image_of_mem b hs
    exact h1
  have hem : ∀ s ∈ Icc (0 : ℝ) 1, e s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    Function.invFunOn_mem (hex s hs)
  have hea : ∀ s ∈ Icc (0 : ℝ) 1, a (e s) = b s := fun s hs => Function.invFunOn_eq (hex s hs)
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hec : ContinuousOn e (Icc 0 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨Icc 0 1 ∩ b ⁻¹' (a '' (C ∩ Icc 0 1)), ?_, ?_⟩
    · refine hbc.preimage_isClosed_of_isClosed isClosed_Icc ?_
      exact ((isCompact_Icc.inter_left hC).image_of_continuousOn
        (hac.mono inter_subset_right)).isClosed
    ext s
    constructor
    · rintro ⟨hsC, hs⟩
      exact ⟨⟨hs, e s, ⟨hsC, hem s hs⟩, hea s hs⟩, hs⟩
    · rintro ⟨⟨hs, r, ⟨hrC, hr⟩, hre⟩, -⟩
      have : r = e s := hai hr (hem s hs) (hre.trans (hea s hs).symm)
      exact ⟨show e s ∈ C from this ▸ hrC, hs⟩
  have hei : InjOn e (Icc 0 1) := fun s hs s' hs' hh =>
    hbi hs hs' (by rw [← hea s hs, ← hea s' hs', hh])
  have he0 : e 0 = 0 := hai (hem 0 h00) h00 ((hea 0 h00).trans h0.symm)
  have hev : e v = u := hai (hem v hv) hu ((hea v hv).trans h)
  have he01 : e 0 < e 1 := by
    rw [he0]
    refine lt_of_le_of_ne (hem 1 h11).1 fun hh => ?_
    exact zero_ne_one (hei h00 h11 (he0.trans hh))
  have hmono : StrictMonoOn e (Icc 0 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one he01.le hec hei
  have hsub : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hv.2
  have himage : e '' Icc 0 v = Icc 0 u := by
    rw [(hec.mono hsub).image_Icc_of_monotoneOn hv.1 (hmono.monotoneOn.mono hsub), he0, hev]
  rw [← himage, image_image]
  exact image_congr fun s hs => (hea s (hsub hs)).symm

theorem initial_arcs {k : ℝ} (hk : flowing k) (g : GatePair) (hg : g.valid k) :
    ∀ᵐ h ∂g.steps.law, ∀ (φ : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ), t < 1 →
      (∀ u ∈ Ioo 0 t, φ (γ u) = (g.second k h).pos u - (g.y : ℂ)) →
      InitialArcs (incCurve k g h) φ γ t := by
  filter_upwards [N27_4.ae_steps_line_simple hk hg.1 hg.2.2.2, inc_closed hk g hg]
    with h hline hinc
  intro φ γ t ht1 hpos u hu
  set d := incCurve k g h with hd
  set c := g.steps.line k g.y g.β h with hc
  obtain ⟨hsimp, hstart, htr, hfin⟩ := hline
  have hcd : c = d.map (translate (g.y : ℂ)) := rfl
  set T : SphereMap := translate (-(g.y : ℂ)) with hT
  have hTc : Continuous T := N5_2.continuous_translate _
  have hTi : Function.Injective T := Option.map_injective (add_left_injective _)
  have hcomp : T ∘ translate (g.y : ℂ) = id := by
    funext p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change ((z + (g.y : ℂ) + -(g.y : ℂ) : ℂ) : Sph) = (z : Sph)
      rw [add_neg_cancel_right]
  have hdc : c.map T = d := by
    rw [hcd, N17_2Chart.map_map (K := closure half) (L := univ) isClosed_closure.isCompact
      isCompact_univ hinc (N5_2.continuous_translate _).continuousOn (mapsTo_univ _ _)
      hTc.continuousOn, hcomp, N1_1.map_id]
  obtain ⟨hds, hdt⟩ := N27_4.map_simple_trace isClosed_closure.isCompact htr
    hTc.continuousOn hTi.injOn hsimp
  have hd0 := N27_4.start_map_eq (g := T) isClosed_closure.isCompact htr hTc.continuousOn
  rw [hdc] at hds hdt hd0
  have hTpt : ∀ z : ℂ, T (pt z) = pt (z - (g.y : ℂ)) := fun z => by
    change ((z + -(g.y : ℂ) : ℂ) : Sph) = ((z - (g.y : ℂ) : ℂ) : Sph)
    rw [sub_eq_add_neg]
  have hd00 : d.run 0 = pt 0 := by
    change d.start = pt 0
    rw [hd0, hstart]
    exact (hTpt _).trans (by rw [sub_self])
  set a : ℝ → Sph := fun s => T (c.run s) with ha
  have hI : unitInterval = Icc (0 : ℝ) 1 := rfl
  have hac : ContinuousOn a (Icc 0 1) := hTc.comp_continuousOn (N1_2.continuousOn_run c)
  have hai : InjOn a (Icc 0 1) := fun s hs s' hs' hh => hsimp hs hs' (hTi hh)
  have himg : d.run '' Icc 0 1 = a '' Icc 0 1 := by
    change d.trace = _
    rw [hdt]
    exact image_image T c.run _
  have hrun : ∀ s ∈ Ico (0 : ℝ) 1, a s = pt ((g.second k h).pos s - (g.y : ℂ)) := by
    intro s hs
    have h1 : c.run s ≠ pole := hfin s hs
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h1
    have h2 : (g.second k h).pos s = z := by
      change value (c.run s) = z
      rw [← hz]
      rfl
    change T (c.run s) = _
    rw [← hz, h2]
    exact hTpt z
  have ha0 : a 0 = d.run 0 := by
    change T c.start = d.start
    exact hd0.symm
  have hu1 : u < 1 := hu.2.trans ht1
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu1.le⟩
  have hmem : a u ∈ d.run '' Icc 0 1 := himg ▸ mem_image_of_mem a huI
  obtain ⟨v, hv, hdv⟩ := hmem
  have hv0 : v ≠ 0 := by
    rintro rfl
    have h1 := hai huI ⟨le_rfl, zero_le_one⟩ (hdv.symm.trans ha0.symm)
    exact hu.1.ne' h1
  have hval : ∀ s ∈ Ioc 0 u, a s = pt (φ (γ s)) := fun s hs => by
    rw [hrun s ⟨hs.1.le, hs.2.trans_lt hu1⟩, hpos s ⟨hs.1, hs.2.trans_lt hu.2⟩]
  refine ⟨v, ⟨lt_of_le_of_ne hv.1 (Ne.symm hv0), hv.2⟩, hd00, ?_,
    hds.mono (Icc_subset_Icc le_rfl hv.2), ?_⟩
  · rw [hdv, hval u ⟨hu.1, le_rfl⟩]
  have hdc' : ContinuousOn d.run (Icc 0 1) := N1_2.continuousOn_run d
  rw [initial_arc_eq hac hai hdc' hds himg ha0 huI hv hdv,
    ← Ioc_insert_left hu.1.le, image_insert_eq, image_insert_eq, image_image]
  congr 1
  · rw [ha0, hd00]
  exact image_congr hval

end IGBlueprint.Lib.N27_3
