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

/-! ### The stopped path is the segment -/

/-- The reparametrization `v ↦ v / (1 + s (1 − v))` of `[0, 1]`. -/
def psiE (s : ℝ≥0) (v : I) : I :=
  ⟨(v : ℝ) / (1 + s * (1 - v)), by
    have hv0 := v.2.1
    have hv1 := v.2.2
    have hs := s.2
    have hd : 0 < 1 + (s : ℝ) * (1 - v) := by nlinarith
    refine ⟨div_nonneg hv0 hd.le, (div_le_one hd).2 ?_⟩
    nlinarith⟩

theorem psi_den_pos (s : ℝ≥0) (v : I) : 0 < 1 + (s : ℝ) * (1 - v) := by
  have hv1 := v.2.2
  have hs := s.2
  nlinarith

theorem continuous_psiE (s : ℝ≥0) : Continuous (psiE s) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div continuous_subtype_val
    (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_subtype_val)))
    fun v => (psi_den_pos s v).ne'

theorem monotone_psi (s : ℝ≥0) : Monotone (psiE s) := by
  intro v w hvw
  show (v : ℝ) / (1 + s * (1 - v)) ≤ (w : ℝ) / (1 + s * (1 - w))
  rw [div_le_div_iff₀ (psi_den_pos s v) (psi_den_pos s w)]
  have hvw' : (v : ℝ) ≤ w := hvw
  have hs := s.2
  nlinarith

theorem psi_zero (s : ℝ≥0) : psiE s 0 = 0 := Subtype.ext (by simp [psiE])

theorem psi_one (s : ℝ≥0) : psiE s 1 = 1 := Subtype.ext (by simp [psiE])

/-- The raw curve of the segment of a stage with continuous trace. -/
def segRaw (a : Stage) (hc : Continuous a.η) (s : ℝ≥0) : RawCurve :=
  ⟨fun u => pt (a.η ((s : ℝ) * u).toNNReal), (OnePoint.continuous_coe (X := ℂ)).comp (hc.comp
    (continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)))⟩

/-- **The path stopped on its first visit of `U` is the segment up to that time.** -/
theorem through_eq_segment {a : Stage} (ha : a ∈ good) {U : Set Sph} {s : ℝ≥0}
    (hsU : pt (a.η s) ∈ U) (hbefore : ∀ r < s, pt (a.η r) ∉ U) :
    a.path.through U = a.segment s := by
  have hs0 : (0 : ℝ) ≤ s := s.2
  have h1s : (0 : ℝ) < 1 + s := by linarith
  set τ : I := ⟨(s : ℝ) / (1 + s), div_nonneg hs0 h1s.le,
    (div_le_one h1s).2 (by linarith)⟩ with hτdef
  have hτ1 : (τ : ℝ) < 1 := by
    show (s : ℝ) / (1 + s) < 1
    rw [div_lt_one h1s]; linarith
  have htime : ∀ u : I, (u : ℝ) ≤ τ → (u : ℝ) < 1 ∧
      ((u : ℝ) / (1 - u)).toNNReal ≤ s := by
    intro u hu
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu hτ1
    refine ⟨hu1, ?_⟩
    rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (by linarith)]
    have : (u : ℝ) ≤ s / (1 + s) := hu
    rw [le_div_iff₀ h1s] at this
    linarith
  have hτs : ((τ : ℝ) / (1 - τ)).toNNReal = s := by
    have e : (τ : ℝ) / (1 - τ) = s := by
      show (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s
      field_simp
      ring
    rw [e, Real.toNNReal_coe]
  have hA : ∀ u : I, u < τ → raw a u ∉ U := by
    intro u hu
    obtain ⟨hu1, hus⟩ := htime u hu.le
    rw [raw_apply, if_pos ha, N6_1.fromTime_lt a hu1]
    refine hbefore _ (lt_of_le_of_ne hus fun he => ?_)
    have : (u : ℝ) / (1 - u) = s := by
      rw [← he, Real.coe_toNNReal _ (div_nonneg u.2.1 (by linarith))]
    have hne : (1 : ℝ) - u ≠ 0 := by linarith
    rw [div_eq_iff hne] at this
    have hu' : (u : ℝ) = s / (1 + s) := by
      rw [eq_div_iff h1s.ne']
      linarith
    exact (ne_of_lt hu) (Subtype.ext hu')
  have hB : raw a τ ∈ U := by
    rw [raw_apply, if_pos ha, N6_1.fromTime_lt a hτ1, hτs]
    exact hsU
  rw [path_eq_raw ha, N6_1.through_ofRaw _ hA (Or.inl hB)]
  have hseg : a.segment s = Curve.ofRaw (segRaw a ha.1 s) :=
    N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hcut : N6_1C.cut.curry (raw a, τ) = N6_1.compRaw (segRaw a ha.1 s) (continuous_psiE s) := by
    ext v
    show raw a (N6_1C.tmul τ v) = pt (a.η ((s : ℝ) * (psiE s v : ℝ)).toNNReal)
    have hv := v.2
    have htv : ((N6_1C.tmul τ v : I) : ℝ) = s / (1 + s) * v := rfl
    have htv1 : ((N6_1C.tmul τ v : I) : ℝ) < 1 :=
      lt_of_le_of_lt (N6_1.tmul_le τ v) hτ1
    rw [raw_apply, if_pos ha, N6_1.fromTime_lt a htv1, htv]
    congr 3
    show s / (1 + s) * (v : ℝ) / (1 - s / (1 + s) * v) = s * ((v : ℝ) / (1 + s * (1 - v)))
    have hd := psi_den_pos s v
    have hd' : (1 : ℝ) - s / (1 + s) * v ≠ 0 := by
      rw [div_mul_eq_mul_div, one_sub_div h1s.ne']
      exact div_ne_zero (by nlinarith) h1s.ne'
    have hd2 : (1 : ℝ) + s - s * v ≠ 0 := by nlinarith
    have hd3 : (1 : ℝ) + s * (1 - v) ≠ 0 := hd.ne'
    rw [div_mul_eq_mul_div, one_sub_div h1s.ne', div_div_div_cancel_right₀ h1s.ne',
      mul_div_assoc']
    congr 1
    ring
  rw [hcut, N6_1.ofRaw_compRaw (continuous_psiE s) (monotone_psi s) (psi_zero s) (psi_one s), hseg]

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
