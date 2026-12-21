import IGBlueprint.Lib.N37_3EdgeBase
import IGBlueprint.Lib.N37_3KillK
import IGBlueprint.Lib.N37_3ME
import IGBlueprint.Lib.N6_1Curve

/-!
# Node 37.3: the edge clause for the reference mean

* `through_eq_segment`: for a good stage, the path stopped on its first visit of `U` at the time
  `s` is the segment of the stage up to `s` (the two raw curves differ by the increasing
  reparametrization `v ↦ v / (1 + s (1 − v))` of `[0, 1]`).
* `edge_kill`: for a stage whose killed stage has the trace clause, the edge of the killed stage at
  a cap is the path of the stage stopped on the edge of the cap.
* `core_u0`: the construction `Core d u₀` for the mean `u₀ = d.word.mean d.k`, with the opening
  graph of node 4.1 (`exists_atOpening`); `graph_u0`: clause one of 37.3 for the mean `u₀`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_3Ed

open IGBlueprint IGBlueprint.RootData IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N37_3Kl

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

/-! ### The edge of the killed stage -/

/-- **The edge of the killed stage is the stopped path of the stage.** -/
theorem edge_kill {d : RootData} {a : Stage} (hc : AllCont a) (ha : a ∈ good)
    (ht : d.trace (killK d.I a)) {B : Cap} (hB : B.valid) (hBI : B.flat ⊆ d.I) :
    d.edge (killK d.I a) B = a.path.through B.edge.trace := by
  set b := killK d.I a with hb
  set T := B.edge.trace with hTdef
  have hT : IsClosed T := (N37_3.isCompact_trace _).isClosed
  obtain ⟨t, htL, hthit⟩ := ht.2.2.2.2.2 B hB hBI
  have hbc : Continuous b.η := (allCont_kill d.I hc).2
  set S := {s : ℝ≥0 | pt (b.η s) ∈ T} with hSdef
  have hSc : IsClosed S := hT.preimage ((OnePoint.continuous_coe (X := ℂ)).comp hbc)
  have hsS : sInf S ∈ S := hSc.csInf_mem ⟨t, hthit⟩ (OrderBot.bddBelow S)
  have hst : sInf S ≤ t := csInf_le (OrderBot.bddBelow S) hthit
  have hsL : ((sInf S : ℝ≥0) : ℝ≥0∞) < b.life :=
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hst) htL
  have heq : ∀ r ≤ sInf S, b.η r = a.η r := fun r hr =>
    (kill_eq_at d.I a (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) hsL)).2.2
  have hex : exit b B = sInf S := rfl
  show b.segment (exit b B) = _
  rw [hex, through_eq_segment ha (U := T) (s := sInf S) ?_ ?_]
  · unfold Stage.segment
    refine N1_2.ofFun_congr fun u hu => ?_
    rw [heq]
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right (sInf S).2 hu.2
  · rw [← heq _ le_rfl]
    exact hsS
  · intro r hr
    rw [← heq r hr.le]
    exact fun hm => notMem_of_lt_csInf hr (OrderBot.bddBelow S) (show r ∈ S from hm)

/-! ### The construction for the reference mean -/

theorem inner_flat_subset {d : RootData} {N : Nest} (hN : N.valid) (hNI : N.outer.flat ⊆ d.I) :
    N.inner.flat ⊆ d.I := by
  have hin : N.inner.flat ⊆ N.outer.flat := by
    obtain ⟨-, -, -, ⟨h1, h2, -, -⟩, ⟨h3, h4, -, -⟩⟩ := hN
    exact Icc_subset_Icc (h3.trans h1).le (h2.trans h4).le
  exact hin.trans hNI

/-- **The graph for the mean `u₀`**, with the opening graph of node 4.1. -/
theorem exists_graph_ref {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) :
    ∃ G : HField → Stage, Measurable G ∧ (∀ g, AllCont (G g)) ∧
      (∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h)) ∧
      (∀ g, (G g).W 0 = 0) ∧ RefLaw d G ∧
      d.kernel (d.word.mean d.k) G ∧
      ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
        ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k),
          d.edge (G h) N.inner = f (restrictField N.middle.inside h) := by
  have hk : 0 < d.k := hd.1.1
  have hdl : -2 < d.l := hd.2.2.2.2.1
  have hdr : -2 < d.r := hd.2.2.2.2.2.1
  have hI : IsOpen d.I := hd.2.1
  have h0 : (0 : ℝ) ∈ d.I := hd.2.2.2.1
  have hw := N37_3.word_ready hd
  obtain ⟨G, hGm, hc, hW0, hGX⟩ := exists_graph1 hk hw.1
  have hG'm : Measurable fun g => killK d.I (G g) := measurable_kill hI hGm hc
  have htr' := ae_trace_kill' hk hdl hdr hI h0 hGm hGX
  obtain ⟨hker, href⟩ := kernel_kill_ref hk hdl hdr hI h0 hGm hc hW0 hGX
  have hzero : ∀ g, (killK d.I (G g)).W 0 = 0 := by
    intro g
    unfold killK
    split <;> simp [hW0]
  refine ⟨fun g => killK d.I (G g), hG'm, fun g => allCont_kill d.I (hc g), htr',
    hzero, href, hker, fun N hN hNI => ?_⟩
  obtain ⟨f, hf⟩ := N37_3.exists_atOpening hk hw hN
  refine ⟨f, hf, ?_⟩
  have hin := inner_flat_subset hN hNI
  obtain ⟨F, hFm, hFe⟩ := N37_3.aemeasurable_edge_comp hG'm d hN.1 hin htr'
  have hR := N37_3.measurable_restrict_middle hN
  have hA : MeasurableSet {g | F g = f (restrictField N.middle.inside g)} :=
    measurableSet_eq_fun hFm (hf.1.comp hR)
  have hsnd : (coupled d.k d.word).map Prod.snd = gffLaw hWin (d.word.mean d.k) :=
    N37_3.coupled_snd hk hw.1
  have hmk : ∀ᵐ a ∂coupled d.k d.word,
      d.edge (killK d.I (G a.2)) N.inner = F a.2 := by
    have := hFe
    rw [← hsnd] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have hgood : ∀ᵐ a ∂coupled d.k d.word, G a.2 ∈ GoodK := by
    have := ae_goodK hk hdl hdr hGm hGX
    rw [← hsnd] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have hop : ∀ᵐ a ∂coupled d.k d.word,
      f (restrictField N.middle.inside a.2) = a.1.path.through N.inner.edge.trace := by
    have h2 := hf.2
    unfold paired at h2
    exact ae_of_ae_map (N37_3.aemeasurable_pathPair hk hw.1) h2
  have hmain : ∀ᵐ g ∂gffLaw hWin (d.word.mean d.k),
      F g = f (restrictField N.middle.inside g) := by
    rw [← hsnd]
    refine (ae_map_iff measurable_snd.aemeasurable hA).2 ?_
    filter_upwards [hmk, hgood, hop, hGX] with a h1 h2 h3 h4
    show F a.2 = f (restrictField N.middle.inside a.2)
    rw [← h1, h3]
    have hcA : AllCont a.1 := h4 ▸ hc a.2
    rw [h4] at h2 ⊢
    obtain ⟨p1, p2, p3, p4, p5⟩ := props_of_mem (l := d.l) (r := d.r) h2
    exact edge_kill hcA (good_of_generated p1) (trace_kill d hI h0 p1 p2 p3 p4 p5) hN.1 hin
  filter_upwards [hFe, hmain] with g h1 h2
  rw [h1, h2]

theorem exists_graph_u0' {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) :
    ∃ G : HField → Stage, Measurable G ∧ (∀ g, AllCont (G g)) ∧
      (∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h)) ∧
      d.kernel (d.word.mean d.k) G ∧
      ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
        ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k),
          d.edge (G h) N.inner = f (restrictField N.middle.inside h) := by
  obtain ⟨G, hm, hc, ht, -, -, hk, hl⟩ := exists_graph_ref hd
  exact ⟨G, hm, hc, ht, hk, hl⟩

/-- **The construction `Core` for the mean `u₀`.** -/
theorem core_u0 {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) : N37_3.Core d (d.word.mean d.k) := by
  obtain ⟨G, hGm, -, htr, hker, hloc⟩ := exists_graph_u0' hd
  exact ⟨G, hGm, htr, hker, hloc⟩

/-- A valid root datum is valid with its own mean `u₀`. -/
theorem valid_mean {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) : d.valid (d.word.mean d.k) := by
  refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    N37_3A.harmonic_mean _ _, fun x _ => ⟨1, one_pos, fun _ => 0, ?_, fun z _ => ?_, fun w _ => ?_⟩⟩
  · exact InnerProductSpace.harmonicOnNhd_const (0 : ℝ)
  · simp
  · simp

/-- **Clause one of 37.3 for the mean `u₀`.** -/
theorem graph_u0 {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) :
    d.graph (d.word.mean d.k) (d.version (d.word.mean d.k)) :=
  N37_3.G1_of_core (valid_mean hd) (core_u0 hd)

/-! ### The assembly of 37.3 -/

/-- **37.3 from the construction `Core`** for every valid root datum: clause one by
`G1_of_core`, clause two by `clause_two`. -/
theorem n37_3_of_core (hC : ∀ (e : RootData) (v : ℂ → ℝ), e.valid v → N37_3.Core e v)
    (d : RootData) (u : ℂ → ℝ) (hd : d.valid u) :
    d.graph u (d.version u) ∧
    ∀ (N : Nest) (e : RootData) (v : ℂ → ℝ), N.valid →
      N.outer.flat ⊆ d.I → N.outer.flat ⊆ e.I → e.valid v →
      d.k = e.k → d.l = e.l → d.r = e.r →
      ∃ G, atOpening N d.k d.word G ∧
        (∀ᵐ h ∂gffLaw hWin u, G (restrictField N.middle.inside h) =
          d.edge (d.version u h) N.inner) ∧
        ∀ᵐ h ∂gffLaw hWin v, G (restrictField N.middle.inside h) =
          e.edge (e.version v h) N.inner := by
  have G1 : ∀ (e : RootData) (v : ℂ → ℝ), e.valid v → e.graph v (e.version v) :=
    fun e v hv => N37_3.G1_of_core hv (hC e v hv)
  refine ⟨G1 d u hd, fun N e v hN hdI heI hev hk hl hr => ?_⟩
  exact N37_3.clause_two d e u v N hN hdI heI hk hl hr (G1 d u hd) (G1 e v hev)
    (N37_3.MC d.k d.word N hN) (N37_3.ME d u N hN hdI (G1 d u hd))
    (N37_3.ME e v N hN heI (G1 e v hev))

end IGBlueprint.Lib.N37_3Ed
