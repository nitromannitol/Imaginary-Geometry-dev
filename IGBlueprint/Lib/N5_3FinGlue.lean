import IGBlueprint.Lib.N5_3FinGap
import IGBlueprint.Lib.N3_2PasteSimple

/-! Gluing chords in the pockets on one side of a chord: small disks, continuity and
injectivity. The two-sided form of the gluing files of node 3.2. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N4_5D N6_6Region
open N3_2 (compact_coordinate disk_estimate disks_eq_off_trace heightOf height_cont)

variable {σ : Side} {c : Curve} {t : ℝ} {y : ℝ → Sph} {p q : Pocket} {x : ℝ}

theorem small_disk (hc : Good c) (ht : t ∈ contacts σ c)
    {U : Set Sph} (hu : U ∈ 𝓝 (c.run t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Pocket, p.ofChord c → p.side = σ →
      t-δ < p.first → p.last < t+δ → closure (onSphere p.dom) ⊆ U := by
  have ht' := shore_subset ht.2
  have htc : ContinuousOn Tsph (closure half) := fun _ h => (continuousAt_Tsph h).continuousWithinAt
  obtain ⟨r,hr,hball⟩ := compact_coordinate isClosed_closure.isCompact htc Tsph_inj ht' hu
  have hr' : Tsph ⁻¹' ball (Tsph (c.run t)) r ∈ 𝓝 (c.run t) :=
    (continuousAt_Tsph ht').preimage_mem_nhds (ball_mem_nhds _ hr)
  obtain ⟨s,hs,hout⟩ := compact_coordinate isClosed_closure.isCompact
    (height_cont.mono shore_subset) height_inj ht.2 hr'
  have hc' : ContinuousAt c.run t := (N17_2Window.continuous_run c).continuousAt
  have hh : ContinuousAt (heightOf ∘ c.run) t :=
    (continuousAt_const.add (Complex.continuous_im.continuousAt.comp (continuousAt_Tsph ht'))).comp hc'
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (hc'.preimage_mem_nhds hr') (hh.preimage_mem_nhds (ball_mem_nhds _ hs)))
  refine ⟨δ,hδ,fun p hp hp' ha hb z hz => ?_⟩
  have hcl := closure_mono ((dom_in hp).trans sdiff_subset)
  apply hball z (hcl hz)
  have hmem {u : ℝ} (h : u ∈ Icc p.first p.last) : u ∈ ball t δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1,h.2]
  refine disk_estimate hp ?_ (fun u h => (hnear (hmem h)).1) z hz
  intro w hw
  apply hout w (left_base hp hp' hw)
  have h := mem_image_of_mem heightOf hw
  rw [height_base hc hp hp'] at h
  have he {u : ℝ} (h : u ∈ Icc p.first p.last) :
      -s < heightOf (c.run u) - heightOf (c.run t) ∧
      heightOf (c.run u) - heightOf (c.run t) < s := by
    rw [← abs_lt,← Real.dist_eq]
    exact (hnear (hmem h)).2
  have hf := he (left_mem_Icc.mpr hp.2.1.le)
  have hl := he (right_mem_Icc.mpr hp.2.1.le)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hf.1,hl.2,h.1,h.2]

theorem control_one (hc : Good c)
    (hpiece : ∀ p : Pocket, p.ofChord c → p.side = σ → ContinuousOn y (Icc p.first p.last))
    {t : ℝ} {U : Set Sph} (hu : U ∈ 𝓝 (y t)) (a : ℝ) :
    ∀ᶠ x in 𝓝 t, ∀ p : Pocket, p.ofChord c → p.side = σ →
      a ∈ Ioo p.first p.last → x ∈ Icc p.first p.last → y x ∈ U := by
  by_cases h : ∃ p : Pocket, p.ofChord c ∧ p.side = σ ∧ a ∈ Ioo p.first p.last
  swap
  · exact Eventually.of_forall fun _ p hp hs ha => (h ⟨p,hp,hs,ha⟩).elim
  obtain ⟨q,hq,ht,ha⟩ := h
  have hq' : ∀ᶠ x in 𝓝 t, x ∈ Icc q.first q.last → y x ∈ U := by
    by_cases hm : t ∈ Icc q.first q.last
    · exact eventually_nhdsWithin_iff.mp ((hpiece q hq ht t hm).eventually hu)
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with x hx h'
    exact (hx h').elim
  filter_upwards [hq'] with x hx p hp hs hmem
  obtain ⟨hf,hl⟩ := times_of_dom hc hp hq (dom_of_overlap hc hp hs hq ht hmem ha)
  rwa [hf,hl]

theorem continuous_pieces (hc : Good c)
    (he : EqOn y c.run (contacts σ c))
    (hpiece : ∀ p : Pocket, p.ofChord c → p.side = σ → ContinuousOn y (Icc p.first p.last))
    (himage : ∀ p : Pocket, p.ofChord c → p.side = σ →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom))) :
    ContinuousOn y unitInterval := by
  intro t ht
  by_cases hn : t ∈ contacts σ c
  swap
  · obtain ⟨p,hp,hs,h⟩ := interval_exists hc ht hn
    exact ((hpiece p hp hs).continuousAt (Icc_mem_nhds h.1 h.2)).continuousWithinAt
  intro U hu
  have hu' : U ∈ 𝓝 (c.run t) := he hn ▸ hu
  obtain ⟨δ,hδ,hsmall⟩ := small_disk hc hn hu'
  have hnear : Ioo (t-δ/2) (t+δ/2) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  change ∀ᶠ x in 𝓝[unitInterval] t, y x ∈ U
  rw [eventually_nhdsWithin_iff]
  have hct : ContinuousAt c.run t := (N17_2Window.continuous_run c).continuousAt
  filter_upwards [hnear,hct.preimage_mem_nhds hu',control_one hc hpiece hu (t-δ/2),
      control_one hc hpiece hu (t+δ/2)] with x hx hcx hleft hright hx'
  by_cases hn' : x ∈ contacts σ c
  · rw [he hn'];exact hcx
  obtain ⟨p,hp,hs,h⟩ := interval_exists hc hx' hn'
  have hm := Ioo_subset_Icc_self h
  by_cases hlo : t-δ < p.first
  · by_cases hhi : p.last < t+δ
    · exact hsmall p hp hs hlo hhi (himage p hp hs hm)
    exact hright p hp hs ⟨h.1.trans hx.2,by linarith⟩ hm
  exact hleft p hp hs ⟨by linarith,hx.1.trans h.2⟩ hm

theorem membership_time (hc : Good c) (he : EqOn y c.run (contacts σ c))
    (hi : ∀ p : Pocket, p.ofChord c → p.side = σ → InjOn y (Icc p.first p.last))
    (hm : ∀ p : Pocket, p.ofChord c → p.side = σ →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom)))
    (hq : q.ofChord c) (ht : q.side = σ) (hx : x ∈ unitInterval)
    (hz : y x ∈ closure (onSphere q.dom)) : x ∈ Icc q.first q.last := by
  by_cases hh : x ∈ contacts σ c
  · rw [he hh] at hz
    exact (run_mem hq hc.1 hx).mp hz
  obtain ⟨p,hp,hs,hxp⟩ := interval_exists hc hx hh
  have hx' := Ioo_subset_Icc_self hxp
  have hu := hm p hp hs hx'
  suffices h : p.dom = q.dom by
    obtain ⟨e,e'⟩ := times_of_dom hc hp hq h
    rwa [← e,← e']
  by_cases h : y x ∈ c.trace
  swap
  · exact disks_eq_off_trace hp hq h hu hz
  obtain ⟨u,hu',heu⟩ := h
  rw [← heu] at hu hz
  have hup := (run_mem hp hc.1 hu').mp hu
  have huq := (run_mem hq hc.1 hu').mp hz
  have hn : u ∉ contacts σ c := by
    intro huc
    have e := hi p hp hs hup hx' ((he huc).trans heu)
    exact hh (e ▸ huc)
  have hmem {r : Pocket} (hr : r.ofChord c) (hr' : r.side = σ)
      (hru : u ∈ Icc r.first r.last) : u ∈ Ioo r.first r.last := by
    obtain ⟨ha,hb⟩ := left_contacts hr hr'
    exact ⟨lt_of_le_of_ne hru.1 (fun e => hn (e ▸ ha)),
      lt_of_le_of_ne hru.2 (fun e => hn (e.symm ▸ hb))⟩
  exact dom_of_overlap hc hp hs hq ht (hmem hp hs hup) (hmem hq ht huq)

theorem pieces_inj (hc : Good c) (he : EqOn y c.run (contacts σ c))
    (hi : ∀ p : Pocket, p.ofChord c → p.side = σ → InjOn y (Icc p.first p.last))
    (hm : ∀ p : Pocket, p.ofChord c → p.side = σ →
      MapsTo y (Icc p.first p.last) (closure (onSphere p.dom))) :
    InjOn y unitInterval := by
  have h {t u : ℝ} (ht : t ∈ unitInterval) (hu : u ∈ unitInterval)
      (e : y t = y u) (hn : t ∉ contacts σ c) : t = u := by
    obtain ⟨p,hp,hs,h⟩ := interval_exists hc ht hn
    have ht' := Ioo_subset_Icc_self h
    exact hi p hp hs ht' (membership_time hc he hi hm hp hs hu (e ▸ hm p hp hs ht')) e
  intro t ht u hu e
  by_cases ht' : t ∈ contacts σ c
  · by_cases hu' : u ∈ contacts σ c
    · exact hc.1 ht hu ((he ht').symm.trans (e.trans (he hu')))
    · exact (h hu ht e.symm hu').symm
  · exact h ht hu e ht'

end IGBlueprint.Lib.N5_3Fin
