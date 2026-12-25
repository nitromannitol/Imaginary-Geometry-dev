import IGBlueprint.S43Landing
import IGBlueprint.Lib.N36_2FinReaHlf
import IGBlueprint.Lib.N79_1PosInsCov
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N11_4ScaKer
import IGBlueprint.Lib.N36_2FinAsmA
import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N10_7FinVis
import IGBlueprint.Lib.N10_7FinPce
import IGBlueprint.Lib.N6_4FinStage
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N11_4RdlArc
import IGBlueprint.Lib.N11_4ProtectedStroke
import IGBlueprint.Lib.N11_4SqeStp
import IGBlueprint.Lib.N2_3Write
import IGBlueprint.Lib.N5_3FinSide
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.StrongMarkovPrefix

/-!
# Short pieces of the ordinary boundary line are pieces of travel disc launches

Almost surely every short excursion of the boundary line inside a travel disc is, after a ray from
one of the dense points, an initial piece of the curve launched from that point in that disc.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N22_1Fin
  IGBlueprint.Lib.N25_1Fin

/-- The curve of a travel disc is the code read on the collar. The disc need only be compactly
inside the half plane: its centre need not be rational. -/
theorem launch_code_disc {k : ℝ} (hk : flowing k) {m : ℂ → ℝ}
    (hm : Harmonic (points hWin) m) {B : TravelDisk} (hr : 0 < B.r)
    (hO : closure (points B.outer) ⊆ points hWin) {x : ℂ} (hx : x ∈ points B.inside) (θ : ℝ) :
    Pair (points hWin) (B.inside, B.collar) ∧ ∀ᵐ g ∂gffLaw hWin m,
      B.launch k θ x g
        = codeO (sd k) x (θ * (sd k).σ) B.inside B.collar (restrictField B.collar g) := by
  have hF := N36_2Fin.exists_version hk
  obtain ⟨F, hF'⟩ := id hF
  have b1 : ∀ {a b : ℝ}, 0 < a → a < b → insideCompactly (ballWin B.z a) (ballWin B.z b) :=
    fun _ hab => N28_2Fin.inside_disc hab
  have i1 : insideCompactly B.inside B.collar := b1 hr (by linarith)
  have hoh : B.outer ≤ hWin := fun v hv => hO (subset_closure hv)
  have i2 : insideCompactly B.collar hWin := by
    have h := b1 (a := 2 * B.r) (b := 3 * B.r) (by linarith) (by linarith)
    exact ⟨h.1, h.2.trans hoh⟩
  have hch : B.collar ≤ hWin := subset_closure.trans i2.2
  have c1 : ∀ {a : ℝ}, 0 < a → IsConnected (points (ballWin B.z a)) :=
    fun ha => (N28_2Fin.disc_facts ha).2.2
  refine ⟨⟨c1 hr, c1 (by linarith), i1, i2.1, i2.2⟩, ?_⟩
  let G : Fld B.collar → Curve := fun h =>
    (B.graph k x (reduceField (sd k).r
      (moveField (around B.collar x) x (θ * (sd k).σ) h))).map (translate x)
  have hGm : Measurable G := by
    obtain ⟨hP, hW, hO⟩ := N29_12Fin.travel_windows (d := B) hr hx
    have hG : PlaneGraph (sd k) := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
    have hs := (N29_12Fin.spc_graph hk hG B hP hW hO).1
    exact (N61_1.measurable_cmap (N5_2.continuous_translate x)).comp
      (hs.comp ((measurable_reduceField _).comp
        (N28_2Fin.measurable_moveField N28_2Fin.around_maps)))
  have e1 : ∀ᵐ g ∂gffLaw hWin m, restrictField B.collar g ∈
      {h | codeO (sd k) x (θ * (sd k).σ) B.inside B.collar h = G h} := by
    refine N36_2Fin.to_half hk hm i2 ⟨x, i1.2 (subset_closure hx)⟩
      (measurableSet_eq_fun (measurable_codeO (good hk) hF hx i1 _) hGm) (fun h h' H => ?_) ?_
    · simp only [mem_ofPred_eq, N36_2Fin.codeO_congr H]
      have : G h = G h' := by
        show Curve.map _ _ = Curve.map _ _
        rw [N29_12Fin.fc_move (fun v hv => mem_around.1 hv) H]
      rw [this]
    · filter_upwards [N36_2Fin.ae_codeO (θ := θ) hk hF' (w := (B.inside, B.collar))
        ⟨c1 hr, c1 (by linarith), i1, i2.1, subset_univ _⟩ hx,
        N36_2Fin.ae_launch (θ := θ) hk hF' B hr hx] with g h1 h2
      exact h1.trans h2.symm
  filter_upwards [e1] with g g1
  rw [show B.launch k θ x g = G (restrictField B.collar g) from ?_]
  · exact g1.symm
  · show Curve.map _ _ = Curve.map _ _
    rw [N29_11Fin.move_restrict (V := around B.collar x) hch le_rfl
      (fun v hv => hch (mem_around.1 hv)) (fun v hv => mem_around.1 hv)]
    rw [N28_2Fin.restrict_self]
    rfl

/-- The part of a segment after an earlier segment starts at the earlier time and stays on the
line between the two times. -/
theorem after_segment {w : Word} {a : Stage} (ha : N11_3Fin.Usable w a) {s v : ℝ≥0}
    (hs : 0 < s) (hsv : s < v) :
    ((a.segment v).after (a.segment s)).start = pt (a.η s) ∧
      ((a.segment v).after (a.segment s)).trace ⊆ pt '' (a.η '' Icc s v) := by
  have hv : 0 < v := hs.trans hsv
  have hsimp := N11_3Fin.segment_simple ha.good.1 ha.good.2.1 ha.inj hv
  obtain ⟨u, hu, e⟩ := StrongMarkov.exists_part_segment ha.good hsv.le
  have eX : (a.segment v).after (a.segment s) = (a.segment v).part u 1 := by
    rw [← e]; exact N10_7Fin.after_part hsimp hu
  have hus : (a.segment v).run u = pt (a.η s) := by
    rw [← N6_4Fin.finish_segment ha.good hs, ← e, N1_1J.part_finish]
  rw [eX]
  refine ⟨by rw [N31_6.start_part, hus], ?_⟩
  rw [N11_4Rdl.part_trace hu ⟨zero_le_one, le_rfl⟩ hu.2]
  rintro q ⟨t, ht, rfl⟩
  have htI : t ∈ unitInterval := ⟨hu.1.trans ht.1, ht.2⟩
  have hq : (a.segment v).run t ∈ (a.segment v).trace := ⟨t, htI, rfl⟩
  rw [StrongMarkov.trace_segment ha.good hv] at hq
  obtain ⟨_, ⟨τ, hτ, rfl⟩, eτ⟩ := hq
  refine ⟨a.η τ, ⟨τ, ⟨?_, hτ.2⟩, rfl⟩, eτ⟩
  by_contra h
  rw [not_le] at h
  have hq' : pt (a.η τ) ∈ ((a.segment v).part 0 u).trace := by
    rw [e, StrongMarkov.trace_segment ha.good hs]
    exact ⟨a.η τ, ⟨τ, ⟨hτ.1, h.le⟩, rfl⟩, rfl⟩
  rw [N11_4Rdl.part_trace ⟨le_rfl, zero_le_one⟩ hu hu.1] at hq'
  obtain ⟨t', ht', e'⟩ := hq'
  have htt : t' = t := hsimp ⟨ht'.1, ht'.2.trans hu.2⟩ htI (e'.trans eτ)
  have htu : t = u := le_antisymm (htt ▸ ht'.2) ht.1
  rw [htu, hus] at eτ
  exact h.ne (ha.inj (OnePoint.coe_injective eτ))

/-- The ordinary boundary sample of a ready and legal word has a simple line. -/
theorem ae_usable_boundary {k θ : ℝ} {b : Steps} (hk : flowing k) (hb : b.valid)
    (hr : (b.word k 0 θ).ready) (hl : (b.word k 0 θ).legal) :
    ∀ᵐ h ∂b.law, N11_3Fin.Usable (b.word k 0 θ) (boundarySample k θ b h) := by
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  have hoff : N5_3Fin.Off k (θ * chi k) (b.word k 0 0) (b.word k 0 θ) := by
    intro x hx
    rw [mem_union, not_or] at hx
    rw [N5_2Fin.word_heights hk.1 hb 0 θ hx.2, N5_2Fin.word_heights hk.1 hb 0 0 hx.1]
    ring
  have hf : b.law.map (fun u => shift u (θ * chi k)) = (b.word k 0 θ).field k := by
    rw [← N42_1Fin.field_word hk.1 hb]
    exact N5_3Fin.field_shift hoff
  have hS : Sampler sampleStage := N11_4Sca.sampler hko Side.left
  have hSm : Measurable fun g : HField => sampleStage (k, b.word k 0 θ, g) :=
    hS.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have h1 := N11_3Fin.ae_usable hko hl hr
  rw [← N10_7Fin.sample_law hko hr] at h1
  have h2 := ae_of_ae_map hSm.aemeasurable h1
  rw [← hf] at h2
  have : IsProbabilityMeasure b.law := N42_1Fin.prob_law hk hb
  have hshm : Measurable fun u : HField => shift u (θ * chi k) := by
    exact N25_1Fin.measurable_shift.comp (measurable_id.prodMk measurable_const)
  exact ae_of_ae_map hshm.aemeasurable h2

/-- **Short excursions of the boundary line are pieces of travel disc launches.** -/
theorem boundary_pieces (k θ : ℝ) (b : Steps) (z : ℕ → ℂ) (hk : flowing k) (hb : b.valid)
    (hr : (b.word k 0 θ).ready) (hl : (b.word k 0 θ).legal) (hz : denseList hWin z)
    (B : ℕ → TravelDisk) (hBr : ∀ j, 0 < (B j).r)
    (hBo : ∀ j, closure (points (B j).outer) ⊆ points hWin) :
    ∀ᵐ h ∂b.law, ∀ j, ∀ r u v : ℝ≥0, r < u → u < v →
      (v : ℝ≥0∞) < (boundarySample k θ b h).life →
      (boundarySample k θ b h).η '' Icc r v ⊆ points (B j).inside →
      ∃ i, z i ∈ points (B j).inside ∧ ∃ s ∈ Ioo r u, ∃ d : Curve, d.Nontrivial ∧
        d.finish = pt ((boundarySample k θ b h).η s) ∧
        (d.join (((boundarySample k θ b h).segment v).after
          ((boundarySample k θ b h).segment s))).Prefix ((B j).launch k θ (z i) h) := by
  obtain ⟨hv, hae, -⟩ := IGBlueprint.n43_1 k θ b z hk hb hr hz
  have hm := (N25_6Fin.mean_spec hb).1
  have hp : (sd k).good := good hk
  have hfit : (Background.proper hWin b.mean).fits (sd k) := N43_1Fin.half_fits hb
  have hR : ∀ᵐ h ∂b.law, ∀ i,
      Rg (sd k) (around hWin (z i)) (halfRay k θ b (z i) h) :=
    ae_all_iff.2 fun i => N43_1Fin.ae_rg_one hp hfit (hv i).2
  have hC : ∀ᵐ h ∂b.law, ∀ j i, z i ∈ points (B j).inside →
      Reads hWin (z i) (halfRay k θ b (z i) h) (B j).inside ((B j).launch k θ (z i) h) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    by_cases hi : z i ∈ points (B j).inside
    · obtain ⟨pB, e1⟩ := launch_code_disc hk hm (hBr j) (hBo j) hi θ
      have h2 := N43_1Fin.code_sample hp (N36_2Fin.exists_version hk) hfit (hv i).2 (W := (B j).inside)
        (O := (B j).collar) hi pB.c1 pB.c2 pB.ins (pB.inside (subset_refl _))
      filter_upwards [e1, h2] with h a1 a2
      intro _
      exact a1 ▸ a2
    · exact ae_of_all _ fun h h' => absurd h' hi
  filter_upwards [hae, hR, hC, ae_usable_boundary hk hb hr hl] with h h1 h2 h3 h4
  intro j r u v hru huv hvl hsub
  set a := boundarySample k θ b h with ha
  have hO : points (B j).inside ∈ 𝓝 (a.η r) :=
    (B j).inside.isOpen.mem_nhds (hsub ⟨r, ⟨le_rfl, (hru.trans huv).le⟩, rfl⟩)
  obtain ⟨i, n, s, hs, d, hd1, hd2, hd3, hd4⟩ := h1 r u v hru huv hvl (fun w hw =>
    hBo j (subset_closure ((N28_2Fin.inside_disc
      (by linarith [hBr j] : (B j).r < 3 * (B j).r)).2 (subset_closure (hsub hw))))) _ hO
  have hs0 : 0 < s := lt_of_le_of_lt (zero_le : 0 ≤ r) hs.1
  have hsv : s < v := hs.2.trans huv
  obtain ⟨hX1, hX2⟩ := after_segment h4 hs0 hsv
  set X := (a.segment v).after (a.segment s) with hX
  have hXid : X.map id = X := N11_4ProtectedStroke.curve_map_id X
  rw [hXid] at hd4
  have hd3' : d.finish = X.start := by rw [hX1]; exact hd3
  have htr : (d.join X).trace ⊆ pt '' points (B j).inside := by
    rw [N42_1JoinGeometry.trace_join hd3']
    refine union_subset (hd2.trans ?_) (hX2.trans (image_mono ?_))
    · rw [image_id]; exact image_mono inter_subset_left
    · exact (image_mono (Icc_subset_Icc_left hs.1.le)).trans hsub
  have hst : (d.join X).start = pt (z i) := by
    have e0 : (Ray.geometry hWin (z i) (halfRay k θ b (z i) h) n).start = pt (z i) :=
      N79_1Pos.geometry_start (h2 i) n
    obtain ⟨t, ht, e⟩ := hd4
    have := congrArg Curve.start e
    rw [N31_6.start_part] at this
    exact this.symm.trans e0
  have hzi : z i ∈ points (B j).inside := by
    have hmem : (d.join X).start ∈ (d.join X).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h5 := htr hmem
    rw [hst] at h5
    obtain ⟨w, hw, e⟩ := h5
    exact (OnePoint.coe_injective e) ▸ hw
  refine ⟨i, hzi, s, hs, d, hd1, hd3, ?_⟩
  obtain ⟨T, -, -, hT, g2, eL⟩ := h3 j i hzi
  obtain ⟨g1, e1⟩ := trk_level (h2 i) (z i) (n := n) le_rfl
  have hgeo : Ray.geometry hWin (z i) (halfRay k θ b (z i) h) n = g1.crv := e1
  have hc : (d.join X).Prefix g1.crv := hgeo ▸ hd4
  have htot : (d.join X).Prefix ((B j).launch k θ (z i) h) ∨
      ((B j).launch k θ (z i) h).Prefix (d.join X) := by
    rcases le_total T (Ray.endTime (around hWin (z i)) (halfRay k θ b (z i) h) n) with hle | hle
    · have hL : ((B j).launch k θ (z i) h).Prefix g1.crv := by rw [eL]; exact g1.pre hle
      exact N11_4Sqe.prefix_total hc hL
    · have hL : g1.crv.Prefix ((B j).launch k θ (z i) h) := by rw [eL]; exact g2.pre hle
      exact Or.inl (StrongMarkov.prefix_trans hc hL)
  refine htot.resolve_right fun hle => ?_
  have hfin : ((B j).launch k θ (z i) h).finish ∈ (d.join X).trace := by
    refine N2_3.trace_prefix hle ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨w, hw, e⟩ := htr hfin
  rw [eL, N43_2Fin.crv_finish] at e
  exact hT ((OnePoint.coe_injective e) ▸ hw)

end IGBlueprint.PrintedIV.R4A
