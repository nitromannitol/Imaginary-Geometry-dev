import IGBlueprint.Lib.N62_6FinQKKer
import IGBlueprint.Lib.N62_6FinFlw
import IGBlueprint.Lib.N4_1Final

/-!
# Node 62.6, the corner of a pocket: from the estimate to the field

`ae_near`: for constant data, almost surely, for each rational `q` and each closed set `F`: when `q` is on the base of a pocket `p` of the line `c` from `v`, `p.last < 1`, and
`F` is a neighbourhood of the entry of `p`, then the line from some rational `v'` meets `c`, staying in `F` until then, and `c` does not visit the reals between `v'` and `q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin.Qk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin

variable {p : Pocket} {c : Curve} {k c₀ φ v : ℝ}

/-- The law of a line and its field, both seen from the root. -/
theorem law_line {d : Steps} (hk : flowing k) (hd : d.valid) (x φ : ℝ) :
    AEMeasurable (fun h => (chd d k x φ h, mvf k x φ h)) d.law ∧ d.law.map (fun h => (chd d k x φ h, mvf k x φ h)) = paired k (d.word k x φ) := by
  have hP : IsProbabilityMeasure d.law := N42_1Fin.prob_law hk hd
  obtain ⟨Γ, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hd (x := x) (θ := φ) (N27_4Fin.gff_law hd)
  obtain ⟨h', hT, -, hA⟩ := N5_2Fin.flow_path hk.1 hF (A := fun ω => completedTrace (Γ ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have h1 := N6_3Fin.ae_graph hk.1 (N5_2.word_ordered d k x φ) hA
  have h2 : (fun h => (chd d k x φ h, mvf k x φ h)) =ᵐ[d.law] fun h => ((completedTrace (Γ h) (ζ h)).map (translate (-(x : ℂ))), h' h) := by
    filter_upwards [h1] with h h1
    have h3 : mvf k x φ h = h' h := N27_4Fin.translate_eq (hT h)
    unfold chd
    rw [h3, h1]
  exact ⟨hA.1.congr h2.symm, by rw [Measure.map_congr h2]; exact hA.2⟩

/-- The field seen from another root. -/
theorem mvf_shift (k v v' φ : ℝ) (h : HField) : mvf k v' φ h = shiftField (v' - v) (mvf k v φ h) := by
  have h1 := mvf_move k v (v' - v) φ h
  rw [add_sub_cancel] at h1
  rw [← h1]
  unfold moveField shiftField coordField
  simp only [mul_zero]

/-- The law of the field seen from a root. -/
theorem law_mvf {d : Steps} (hk : flowing k) (hd : d.valid) (x φ : ℝ) :
    AEMeasurable (mvf k x φ) d.law ∧ d.law.map (mvf k x φ) = (d.word k x φ).field k := by
  obtain ⟨h1, h2⟩ := law_line hk hd x φ
  refine ⟨measurable_snd.comp_aemeasurable h1, ?_⟩
  rw [← N37_3.paired_snd hk.1 (N5_2.word_ordered d k x φ), ← h2]
  exact (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1).symm

/-- The curve does not visit the reals between `x` and `y`. -/
def Fre (x y : ℝ) (c : Curve) : Prop := Disjoint c.trace (realPt '' uIcc x y)

theorem measurableSet_fre (x y : ℝ) : MeasurableSet {c : Curve | Fre x y c} :=
  N6_3Fin.measurableSet_miss (isCompact_uIcc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed

theorem base_free (hp : p.ofChord c) {x y : ℝ} (hx : realPt x ∈ p.base) (hy : realPt y ∈ p.base) : Fre x y c := by
  obtain ⟨a, ha, hax⟩ := base_point hp hx
  obtain ⟨b, hb, hby⟩ := base_point hp hy
  have hc : ContinuousOn p.atReal p.side.ray := fun t ht => by
    obtain ⟨d, -, hd⟩ := atReal_deriv hp ht
    exact hd.continuousAt.continuousWithinAt
  have ho := ((ray_convex p.side).isPreconnected.image _ hc).ordConnected
  have hsub := ho.uIcc_subset (mem_image_of_mem _ (sign_mem p.side ha)) (mem_image_of_mem _ (sign_mem p.side hb))
  rw [hax, hby] at hsub
  refine (disjoint_left.2 ?_).symm
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨t, ht, rfl⟩ := hsub hz
  exact disjoint_left.1 hp.2.2.2.2.2.2.1 (base_atReal hp ht)

/-- The good event of one point `q` and one set `F`. -/
def Nex (k c₀ φ v q : ℝ) (F : Set Sph) (c : Curve) (h : HField) : Prop :=
  ∃ v' : ℚ, Fre (v' - v) (q - v) c ∧ Nea (v' - v) F c (graphPath k ((two c₀ c₀).word k v' φ) (shiftField (v' - v) h))

theorem measurableSet_nex (hk : 0 < k) (q : ℝ) {F : Set Sph} (hF : IsClosed F) : MeasurableSet {z : Curve × HField | Nex k c₀ φ v q F z.1 z.2} := by
  have e : {z : Curve × HField | Nex k c₀ φ v q F z.1 z.2} = ⋃ v' : ℚ, {z | Fre (v' - v) (q - v) z.1} ∩
      {z | Nea (v' - v) F z.1 (graphPath k ((two c₀ c₀).word k v' φ) (shiftField (v' - v) z.2))} := by
    ext z; simp only [mem_iUnion]; rfl
  rw [e]
  refine MeasurableSet.iUnion fun v' => (measurable_fst (measurableSet_fre _ _)).inter ?_
  have hG := (N15_6.fieldGraph_graphPath hk (N5_2.word_ordered (two c₀ c₀) k v' φ)).1
  exact (measurable_fst.prodMk (hG.comp ((measurable_shiftField (v' - v)).comp measurable_snd))) (measurableSet_nea (v' - v) hF)

/-- **One point and one set.** -/
theorem ae_nex (hk : flowing k) (h41 : Local41 k) (hC : |c₀ + φ * chi k| < lam k) (v q : ℝ) {F : Set Sph} (hF : IsClosed F) :
    ∀ᵐ z ∂paired k ((two c₀ c₀).word k v φ),
      (∃ p : Pocket, p.ofChord z.1 ∧ p.last < 1 ∧ realPt (q - v) ∈ p.base ∧ F ∈ 𝓝 (z.1.run p.first)) → Nex k c₀ φ v q F z.1 z.2 := by
  have hk0 := hk.1
  have hd := two_valid c₀ c₀
  have hwu := N5_2.ready_of_legal (legal_two hk0 hC v)
  have hD : IsProbabilityMeasure (two c₀ c₀).law := N42_1Fin.prob_law hk hd
  have Φ : ∀ v' : ℚ, Fam k ((two c₀ c₀).word k v' φ) := fun v' => (nonempty_fam h41 (N5_2.ready_of_legal (legal_two hk0 hC v'))).some
  obtain ⟨hl1, hl2⟩ := law_line hk hd v φ
  have hπ : IsProbabilityMeasure (paired k ((two c₀ c₀).word k v φ)) := by
    rw [← hl2]; exact (Measure.isProbabilityMeasure_map_iff hl1).2 inferInstance
  have hgood : ∀ᵐ z ∂paired k ((two c₀ c₀).word k v φ), ∀ v' : ℚ, (Φ v').good (shiftField (v' - v) z.2) := by
    refine ae_all_iff.2 fun v' => ?_
    have h1 := (Φ v').ae_good hk0 (N5_2.word_ordered (two c₀ c₀) k v' φ)
    have hshift : (((two c₀ c₀).word k v φ).field k).map (shiftField (v' - v)) = ((two c₀ c₀).word k v' φ).field k := by
      rw [← (law_mvf hk hd v φ).2, ← (law_mvf hk hd v' φ).2,
        AEMeasurable.map_map_of_aemeasurable (measurable_shiftField _).aemeasurable (law_mvf hk hd v φ).1]
      exact congrArg (fun f => (two c₀ c₀).law.map f) (funext fun h => (mvf_shift k v v' φ h).symm)
    rw [← hshift] at h1
    have h2 := ae_of_ae_map (measurable_shiftField _).aemeasurable h1
    rw [← N37_3.paired_snd hk0 hwu.1] at h2
    exact ae_of_ae_map measurable_snd.aemeasurable h2
  obtain ⟨K, hK, hKf⟩ := N4_5ConditionalAll.C2 ⟨hk0, hk.2.le⟩ hwu
  have hKg := ae_kernel_pair hK hgood
  have hSm := measurableSet_nex (c₀ := c₀) (φ := φ) (v := v) hk0 q hF
  refine ae_of_given_on (F := Prod.fst) (G := Prod.snd) hK hSm
    (A := fun c => ∃ p : Pocket, p.ofChord c ∧ p.last < 1 ∧ realPt (q - v) ∈ p.base ∧ F ∈ 𝓝 (c.run p.first)) ?_
  filter_upwards [hKf, hKg, hK.2.2.2.1] with c h1 h2 h3
  rintro ⟨p, hp, hl, hq, hFp⟩
  have := h3
  have hm : MeasurableSet {h | (c, h) ∈ {z : Curve × HField | Nex k c₀ φ v q F z.1 z.2}} := measurable_prodMk_left hSm
  refine (mem_ae_iff_prob_eq_one hm).2 (le_antisymm prob_le_one (le_of_forall_lt fun δ hδ => ?_))
  obtain ⟨v', hb, hv'⟩ := near_kernel hk h41 hC hp hl h1 Φ (ae_all_iff.1 h2) hFp hδ
  exact hv'.trans_le (measure_mono fun h hh => ⟨v', base_free hp hb hq, hh⟩)

/-- **All points and countably many sets**, for the field itself. -/
theorem ae_near (hk : flowing k) (hC : |c₀ + φ * chi k| < lam k) (v : ℝ) {𝓕 : Set (Set Sph)} (h𝓕 : 𝓕.Countable) (hcl : ∀ F ∈ 𝓕, IsClosed F) :
    ∀ᵐ h ∂(two c₀ c₀).law, ∀ q : ℚ, ∀ F ∈ 𝓕, ∀ p : Pocket, p.ofChord (chd (two c₀ c₀) k v φ h) → p.last < 1 → realPt (q - v) ∈ p.base →
      F ∈ 𝓝 ((chd (two c₀ c₀) k v φ h).run p.first) →
        ∃ v' : ℚ, Fre (v' - v) (q - v) (chd (two c₀ c₀) k v φ h) ∧ Nea (v' - v) F (chd (two c₀ c₀) k v φ h) (chd (two c₀ c₀) k v' φ h) := by
  have h41 : Local41 k := (N4_1Final.n4_1 k hk.1).1
  obtain ⟨hl1, hl2⟩ := law_line hk (two_valid c₀ c₀) v φ
  refine ae_all_iff.2 fun q => (ae_ball_iff h𝓕).2 fun F hF => ?_
  have h1 := ae_nex hk h41 hC v q (hcl F hF)
  rw [← hl2] at h1
  filter_upwards [ae_of_ae_map hl1 h1] with h h2 p hp hl hq hFp
  obtain ⟨v', h3, h4⟩ := h2 ⟨p, hp, hl, hq, hFp⟩
  refine ⟨v', h3, ?_⟩
  rw [← mvf_shift] at h4
  exact h4

end IGBlueprint.Lib.N62_6Fin.Qk
